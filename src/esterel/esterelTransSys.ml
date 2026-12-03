(* The conversion boundary between Esterel and Kind 2's native symbolic
   transition systems. *)

module Ast = EsterelAst
module T = Term
module V = Var
module SV = StateVar
module IG = EsterelInvGen

exception Not_implemented of string

let unsupported message = raise (Not_implemented message)

(* ************************************************************************** *)
(*                      Environments and Compilation Context                  *)
(* ************************************************************************** *)

module KSet = Set.Make(Int)
module TMap = Map.Make(String)
module MMap = Map.Make(String)

type equation = {
  lhs : SV.t ;
  rhs : T.t ;
}

type register = {
  state : SV.t ;
  init  : bool ;
  next  : T.t ;
}

type context = {
  scope : Scope.t;
  modules : Ast.module_decl MMap.t ;
  mutable counter : int;
  mutable equations : equation list ;
  mutable registers : register list ;
  mutable wires : SV.t list ;
  mutable invariants : IG.t ;
}

type signal = {
  presence : T.t ;
  is_input : bool ;
  mutable emissions : T.t list ;
}

type env = {
  signals : (string * signal) list ;
  traps   : int TMap.t ;
}

type control = {
  go   : T.t ;
  res  : T.t ;
  susp : T.t ;
  kill : T.t ;
}

type result = {
  sel : T.t ;
  k   : T.t array ;
}

(* ************************************************************************** *)
(*                                 Helpers                                    *)
(* ************************************************************************** *)

let at sv offset = T.mk_var (V.mk_state_var_instance sv offset)
let current sv = at sv Numeral.zero
let next sv = at sv Numeral.one

let fresh_name ctx prefix =
  let n = ctx.counter in
  ctx.counter <- n + 1;
  Printf.sprintf "%s_%d" prefix n

let fresh_wire ctx prefix =
  let state = SV.mk_state_var (fresh_name ctx prefix) ctx.scope Type.t_bool in
  ctx.wires <- state :: ctx.wires;
  state

let find_signal env name =
  match List.assoc_opt name env.signals with
  | Some signal -> signal
  | None -> unsupported ("Undeclared signal: " ^ name)

let find_module modules name =
  match MMap.find_opt name modules with
  | Some m -> m
  | None -> unsupported ("Unknown module: " ^ name)

let add_register ?(init=false) ctx ~state ~next =
  ctx.registers <- { init ; state ; next } :: ctx.registers

let add_equation ctx lhs rhs =
  ctx.equations <- { lhs ; rhs } :: ctx.equations

let emit ~name ~condition env =
  let s = find_signal env name in
  if s.is_input then
    unsupported ("Cannot emit an input signal: " ^ name);
  s.emissions <- condition :: s.emissions

let result ~code ~value ?(size=2) env =
  let size = if code >= size then code + 1 else size in
  let k = Array.make size T.t_false in
  k.(code) <- value;
  { sel = T.t_false ; k = k }

let completion_at result code =
  if code >= 0 && code < Array.length result.k then result.k.(code)
  else T.t_false

let add_mutex ctx p q =
  ctx.invariants <- IG.add_mutex ctx.invariants p q

let add_completion ctx ctrl result =
  let guard = T.mk_not (T.mk_and [ctrl.go; result.sel]) in
  ctx.invariants <- IG.add_completion ~guard ctx.invariants result.k

(* ************************************************************************** *)
(*                            Synchronizer                                    *)
(* ************************************************************************** *)

let parallel_max ~go left right =
  let left_prefix = ref (T.mk_not (T.mk_or [go; left.sel])) in
  let right_prefix = ref (T.mk_not (T.mk_or [go; right.sel])) in
  let k_size = max (Array.length left.k) (Array.length right.k) in
  let k =
    Array.init k_size (fun code ->
        let l = completion_at left code in
        let r = completion_at right code in
        left_prefix := T.mk_or [!left_prefix; l];
        right_prefix := T.mk_or [!right_prefix; r];

        T.mk_and [
          T.mk_or [l; r];
          !left_prefix;
          !right_prefix;
        ])
  in
  {
    sel = T.mk_or [left.sel; right.sel];
    k;
  }

(* TODO: write a synchronizer for integers ? *)

(* ************************************************************************** *)
(*                            Modularity                                      *)
(* ************************************************************************** *)

let interface_names (m : Ast.module_decl) =
  let names = List.concat_map (fun (p : Ast.port_decl) -> p.names) m.ports in
  if List.length names <> List.length (List.sort_uniq String.compare names) then
    unsupported ("Duplicate interface signal in module: " ^ m.name);
  names

let bind_signals env (m : Ast.module_decl) renamings =
  let names = interface_names m in
  let bindings =
    List.fold_left
      (fun bindings (formal, actual) ->
         if not (List.mem formal names) then
           unsupported (Printf.sprintf "Unknown interface signal: %s.%s" m.name formal);
         if List.mem_assoc formal bindings then
           unsupported (Printf.sprintf "Duplicate signal renaming: %s" formal);
         (formal, actual)::bindings
      )
      [] renamings
  in
  List.map
    (fun formal ->
       let actual =
         match List.assoc_opt formal bindings with
         | Some actual -> actual
         | None -> formal
       in
    formal, find_signal env actual)
    names

(* ************************************************************************** *)
(*                           Static Checks                                    *)
(* ************************************************************************** *)

let _up k =
  if k = 0 || k = 1 then k
  else k + 1

let down k =
  if k = 0 || k = 2 then 0
  else if k = 1 then 1
  else k - 1

let parallel ks1 ks2 =
  KSet.fold (fun k1 acc ->
      KSet.fold (fun k2 acc -> KSet.add (Stdlib.max k1 k2) acc) ks2 acc)
    ks1 KSet.empty

let sequence ks1 ks2 =
  if KSet.mem 0 ks1 then KSet.union (KSet.remove 0 ks1) ks2
  else ks1

let enter_trap name tmap =
  TMap.add name 2 (TMap.map (fun k -> k + 1) tmap)

let find_trap name tmap =
  try TMap.find name tmap with _ -> failwith "Unbound trap"

let rec compute_kset (tmap : int TMap.t) stmt : KSet.t =
  match stmt.Ast.desc with
  | Nothing | Emit _ -> KSet.singleton 0
  | Exit t ->
    KSet.singleton @@ find_trap t tmap
  | Pause -> KSet.singleton 1
  | Loop p ->
    KSet.remove 0 @@ compute_kset tmap p
  | Present (_, p, q) ->
    KSet.union (compute_kset tmap p) (compute_kset tmap q)
  | Sequence ps ->
    List.fold_left (fun acc p ->
        sequence acc @@ compute_kset tmap p
      ) (KSet.singleton 0) ps
  | Parallel ps ->
    List.fold_left (fun acc p ->
        parallel acc @@ compute_kset tmap p
      ) (KSet.singleton 0) ps
  | Trap (t, p) ->
    let tmap = enter_trap t tmap in
    KSet.map (fun elt -> down elt) @@ compute_kset tmap p
  | Signal (_, p) | Suspend (p, _) | Abort (p, _) -> compute_kset tmap p
  | Run _ -> (* TODO *) KSet.singleton 1

(* TODO: to factorize *)

let rec has_instantaneous_loop (tmap : int TMap.t) p =
  match p.Ast.desc with
  | Nothing | Emit _ | Exit _ | Pause -> false
  | Present (_, p, q) ->
    (has_instantaneous_loop tmap p) || (has_instantaneous_loop tmap q)
  | Sequence ps | Parallel ps ->
    List.exists (fun p -> has_instantaneous_loop tmap p) ps
  | Trap (t, p) ->
    let tmap = enter_trap t tmap in
    has_instantaneous_loop tmap p
  | Signal (_, p) | Suspend (p, _) | Abort (p, _) ->
    has_instantaneous_loop tmap p
  | Loop p ->
    if has_instantaneous_loop tmap p then true
    else KSet.mem 0 @@ compute_kset tmap p
  | Run _ -> (* TODO *) false

(* ************************************************************************** *)
(*                         Compilation of Properties                          *)
(* ************************************************************************** *)

let rec compile_exclusive env = function
  | [] | [_] -> T.t_true
  | x :: xs ->
    let x = find_signal env x in
    T.mk_and (
      compile_exclusive env xs ::
      List.map (fun y ->
          let y = find_signal env y in
          T.mk_not @@ T.mk_and [ x.presence ; y.presence ])
        xs)

let compile_relation env (rel: Ast.relation_decl) =
  match rel.Ast.expr with
  | Ast.RImplication (lhs, rhs) ->
    let lhs = find_signal env lhs in
    let rhs = find_signal env rhs in
    T.mk_or [ T.mk_not lhs.presence ; rhs.presence ]
  | Ast.RExclusion names ->
    compile_exclusive env names

let rec compile_pre ctx env name =
  (* TODO: not correct in suspension, or schizophrenia scenarios *)
  let signal = find_signal env name in
  let state = SV.mk_state_var (fresh_name ctx "pre") ctx.scope Type.t_bool in
  add_register ctx ~state ~next:signal.presence;
  current state

and compile_bool ctx env = function
  | Ast.BTrue -> T.t_true
  | Ast.BSignal name -> (find_signal env name).presence
  | Ast.BPre (Ast.BSignal name) -> compile_pre ctx env name
  | Ast.BNot p -> T.mk_not (compile_bool ctx env p)
  | Ast.BAnd (p, q) -> T.mk_and [ compile_bool ctx env p; compile_bool ctx env q ]
  | Ast.BOr (p, q) -> T.mk_or [ compile_bool ctx env p; compile_bool ctx env q ]
  | Ast.BPre _ -> failwith "Pre operators is only supported on signals"

let compile_property ctx env (p: Ast.property_decl) =
  Property.{
    prop_name = p.Ast.name;
    prop_source = PropAnnot Lib.dummy_pos;
    prop_kind = Invariant ;
    prop_term = compile_bool ctx env p.Ast.expr;
    prop_status = PropUnknown ;
    prop_expr = None;
  }

(* ************************************************************************** *)
(*                         Compilation of Statements                          *)
(* ************************************************************************** *)

let rec compile (ctx: context) (env: env) (ctrl: control) (p : Ast.statement) : result =
  let res =
    match p.desc with
    | Ast.Nothing ->
      result ~code:0 ~value:ctrl.go env
    | Ast.Emit name ->
      emit ~name ~condition:ctrl.go env;
      result ~code:0 ~value:ctrl.go env
    | Ast.Exit t ->
      let k = find_trap t env.traps in
      result ~code:k ~value:ctrl.go env
    | Ast.Pause ->
      compile_pause ctx env ctrl p
    | Ast.Sequence ps  ->
      compile_sequence ctx env ctrl ps
    | Ast.Present (cond, p1, p2) ->
      compile_present ctx env ctrl (cond, p1, p2)
    | Ast.Loop p ->
      compile_loop ctx env ctrl p
    | Ast.Suspend (p, s) ->
      compile_suspend ctx env ctrl (p, s)
    | Ast.Abort (p, s) ->
      compile_abort ctx env ctrl (p, s)
    | Ast.Signal (sigs, p) ->
      compile_signal ctx env ctrl (sigs, p)
    | Ast.Parallel ps ->
      compile_parallel ctx env ctrl ps
    | Ast.Trap (t, p) -> compile_trap ctx env ctrl (t, p)
    | Ast.Run instance -> compile_run ctx env ctrl instance
  in
  add_completion ctx ctrl res; res

and compile_pause (ctx: context) (env: env) (ctrl: control) p : result =
  let name = fresh_name ctx "r" in
  let state = SV.mk_state_var name ctx.scope Type.t_bool in
  let sel = current state in
  let next =
    T.mk_and [
      T.mk_not ctrl.kill ;
      T.mk_or [
        ctrl.go ;
        T.mk_and [ ctrl.susp ; sel ]
      ]
    ]
  in
  add_register ctx ~state ~next;
  let r = result env ~code:1 ~value:ctrl.go in
  r.k.(0) <- T.mk_and [ ctrl.res ; sel ];
  { r with sel }

and compile_trap (ctx: context) (env: env) (ctrl: control) (t, p) : result =
  let trap_wire = fresh_wire ctx "trap" in
  let env = { env with traps = enter_trap t env.traps } in
  let res = compile ctx env {
      ctrl with kill = T.mk_or [ current trap_wire ; ctrl.kill ]
    }  p
  in
  add_equation ctx trap_wire @@ completion_at res 2;
  let k_size = Stdlib.max 2 @@ Array.length res.k - 1 in
  let k =
    Array.init k_size (fun i ->
        if i = 0 then T.mk_or [ completion_at res 0 ; completion_at res 2 ]
        else if i = 1 then completion_at res 1
        else completion_at res @@ i + 1
      )
  in
  { res with k }

and compile_suspend (ctx: context) (env: env) (ctrl: control) (p, s) : result =
  let s = compile_bool ctx env s in
  let sel_wire = fresh_wire ctx "sel" in
  let sel = current sel_wire in
  let res =
    compile ctx env
      {
        ctrl with
        res = T.mk_and [ ctrl.res ; sel ;  T.mk_not s ];
        susp = T.mk_or [ T.mk_and [ ctrl.res ; sel ;  s ] ; ctrl.susp ];
      }
      p
  in
  add_equation ctx sel_wire (res.sel);
  let k = Array.mapi
      (fun i x ->
         if i = 1 then T.mk_or [ x ; T.mk_and [ ctrl.res ; sel ; s ] ]
         else x) res.k
  in
  { res with k }

and compile_abort (ctx: context) (env: env) (ctrl: control) (p, s) : result =
  let s = compile_bool ctx env s in
  let sel_wire = fresh_wire ctx "sel" in
  let sel = current sel_wire in
  let res =
    compile ctx env
      { ctrl with res = T.mk_and [ ctrl.res ; sel ;  T.mk_not s ] } p
  in
  add_equation ctx sel_wire (res.sel);
  let k = Array.mapi
      (fun i x ->
         if i = 0 then T.mk_or [ x ; T.mk_and [ ctrl.res ; sel ; s ] ]
         else x) res.k
  in
  { res with k }

and compile_signal (ctx: context) (env: env) (ctrl: control) (names, p) : result =
  if List.length names <> List.length (List.sort_uniq String.compare names) then
    unsupported "Duplicate local signal declaration";

  let local_signals =
    List.map
      (fun name ->
         let state = fresh_wire ctx "sig" in
         name, (state, {
             presence = current state;
             is_input = false;
             emissions = []
           })
      )
      names
  in
  let local_env = {
    env with
    signals =
      List.map (fun (name, (_, signal)) -> name, signal) local_signals
      @ env.signals
  } in
  let res = compile ctx local_env ctrl p in
  List.iter
    (fun (_, (state, signal)) ->
       add_equation ctx state (T.mk_or signal.emissions))
    local_signals;
  res

and compile_loop (ctx: context) (env: env) (ctrl: control) p : result =
  let go_wire = fresh_wire ctx "loop" in
  let go = current go_wire in
  let res = compile ctx env { ctrl with go } p in
  (* TODO: unroll loop, then compile with depth/surface *)
  add_equation ctx go_wire (T.mk_or [ctrl.go ; completion_at res 0]);
  let k =
    Array.mapi
      (fun i x -> if i = 0 then T.t_false else x)
      res.k
  in
  { res with k }

and compile_sequence (ctx: context) (env: env) (ctrl: control) ps : result =
  match ps with
  | [] ->
    result ~code:0 ~value:ctrl.go env
  | [p] ->
    compile ctx env ctrl p
  | p :: rest ->
    let left = compile ctx env ctrl p in
    let right =
      compile_sequence ctx env
        { ctrl with go = left.k.(0) }
        rest
    in
    let k_size = Stdlib.max (Array.length left.k) (Array.length right.k) in
    let k =
      Array.init
        k_size
        (fun i ->
           if i = 0 then completion_at right 0
           else T.mk_or [ completion_at left i ; completion_at right i ])
    in
    let sel = T.mk_or [ left.sel ; right.sel ] in
    add_mutex ctx left.sel right.sel;
    { sel ; k }

and compile_present (ctx: context) (env: env) (ctrl: control) (s, p1, p2) : result =
  let cond = compile_bool ctx env s in
  let res_then =
    compile ctx env
      { ctrl with go = T.mk_and [ ctrl.go ; cond ] }
      p1
  in
  let res_else =
    compile ctx env
      { ctrl with go = T.mk_and [ ctrl.go ; T.mk_not cond ] }
      p2
  in
  let sel = T.mk_or [ res_then.sel ; res_else.sel ] in
  let k_size = Stdlib.max (Array.length res_then.k) (Array.length res_else.k) in
  let k =
    Array.init
      k_size
      (fun i -> T.mk_or [ completion_at res_then i ; completion_at res_else i ])
  in
  add_mutex ctx res_then.sel res_else.sel;
  { sel ; k }

and compile_parallel (ctx: context) (env: env) (ctrl: control) ps : result =
  match ps with
  | [] ->
    result ~code:0 ~value:ctrl.go env
  | [p] ->
    compile ctx env ctrl p
  | p::ps ->
    let left = compile ctx env ctrl p in
    List.fold_left
      (fun acc branch ->
         let right = compile ctx env ctrl branch in
         parallel_max ~go:ctrl.go acc right) left ps

and compile_run (ctx: context) (env: env) (ctrl: control) inst : result =
  let m = find_module ctx.modules inst.Ast.name in
  let signals = bind_signals env m inst.Ast.renamings in
  let env = { signals ; traps = TMap.empty } in
  compile ctx env ctrl m.Ast.body

(* ************************************************************************** *)
(*                             Build Transition System                        *)
(* ************************************************************************** *)

let combinatorial_equations ctx env outputs =
  List.map
    (fun { lhs ; rhs } ->
      T.mk_eq [current lhs ;  rhs ])
    ctx.equations
  @
  List.map
    (fun (name, _) ->
    let signal = find_signal env name in
    T.mk_eq [signal.presence ; T.mk_or signal.emissions ])
    outputs

let initial_registers ctx =
  List.map
    (fun { init ; state ; _} ->
       if init then current state
       else T.mk_not @@ current state)
    ctx.registers

let update_registers ctx =
  List.map
    (fun sv ->
       T.mk_eq [ next sv.state ; sv.next ])
    ctx.registers

let collect_modules (prog : Ast.program) =
  List.fold_left
    (fun modules (m : Ast.module_decl) ->
       if MMap.mem m.name modules then unsupported ("Duplicate module: " ^ m.name);
       MMap.add m.name m modules
    )
    TMap.empty prog

let rec mk_subsystem map sys =
  let scope = TransSys.scope_of_trans_sys sys in
  let subsystems = TransSys.get_subsystems sys in
  let sub = {
    SubSystem.scope = scope;
    source = sys;
    opacity = Opacity.Transparent;
    has_contract = false;
    has_impl = true;
    has_props = false;
    rec_group = None;
    is_internal = false;
    has_modes = false;
    map;
    subsystems = subsystems |> List.map TransSys.scope_of_trans_sys;
  } in
  Scope.Hashtbl.add map scope sub;
  (* Assume no cycles between subsystems *)
  List.map (mk_subsystem map) subsystems |> ignore;
  sub

(* State variable at instant k. *)
let at sv k =
  Term.mk_var (Var.mk_state_var_instance sv k)

let mk_predicate args =
  UfSymbol.mk_fresh_uf_symbol
    (List.map V.type_of_var args)
    Type.t_bool

(* For now, only select last module *)
let rec select_main = function
  | [m] -> m
  | m::ms -> select_main ms
  | _ -> unsupported "Expected exactly one Esterel module"

let of_program (program : EsterelAst.program) : TransSys.t SubSystem.t =
  let m = select_main program in
  if has_instantaneous_loop TMap.empty m.body then
    unsupported "Program contains a potentially instantaneous loop";

  let scope = [m.name] in
  let io_scope = scope @ LustreIdent.user_scope in

  let port_names kind =
    m.ports
    |> List.filter (fun p -> p.Ast.kind = kind)
    |> List.concat_map (fun p -> p.Ast.names)
  in

  let input_names = port_names Input in
  let output_names = port_names Output in
  let all_port_names = input_names @ output_names in
  if List.length all_port_names <>
     List.length (List.sort_uniq String.compare all_port_names) then
    unsupported "Duplicate input/output signal declaration";

  let mk_port ~is_input name =
    name, SV.mk_state_var ~is_input name io_scope Type.t_bool
  in
  let inputs = List.map (mk_port ~is_input:true) input_names in
  let outputs = List.map (mk_port ~is_input:false) output_names in
  let init_flag = SV.mk_init_flag scope in
  let modules = collect_modules program in

  let ctxt = {
    scope;
    counter = 0;
    modules = modules;
    equations = [];
    registers = [];
    wires = [];
    invariants = IG.empty;
  } in
  let signals =
    List.map
      (fun (name, state) ->
         name, { presence = current state; is_input = true; emissions = []})
      inputs
    @
    List.map
      (fun (name, state) ->
         name, { presence = current state; is_input = false; emissions = []})
      outputs
  in
  let env = { signals; traps = TMap.empty; } in

  let ctrl = {
    go = at init_flag Numeral.zero;

    (* Previously suspended statements may resume. *)
    res = T.t_true; (* TODO: why ??? *)

    susp = T.t_false;
    kill = T.t_false;
  }
  in

  let result = compile ctxt env ctrl m.body in
  ctxt.invariants <- IG.add_completion ctxt.invariants result.k;

  let state_vars =
    init_flag ::
    (List.map snd inputs
     @ List.map snd outputs
     @ List.map (fun r -> r.state) ctxt.registers
     @ ctxt.wires)
  in

  let relations = List.map (compile_relation env) m.relations in
  let properties = List.map (compile_property ctxt env) m.properties in


  let current_equations = (combinatorial_equations ctxt env outputs) @ relations in
  let next_equations = List.map (T.bump_state Numeral.one) current_equations in

  let init =
    T.mk_and (current init_flag :: (initial_registers ctxt @ current_equations))
  in

  let trans =
    Term.mk_and (
      (Term.mk_not @@ next init_flag)::(update_registers ctxt @ next_equations))
  in

  let init_args =
    List.map
      (fun sv -> V.mk_state_var_instance sv Numeral.zero) state_vars
  in
  let trans_args =
    List.map
      (fun sv -> V.mk_state_var_instance sv Numeral.one) state_vars @ init_args
  in

  let init_uf = mk_predicate init_args in
  let trans_uf = mk_predicate trans_args in
  let invariant_properties = IG.properties ctxt.invariants in

  let sys, _ =
    TransSys.mk_trans_sys
      scope
      None
      init_flag
      state_vars
      StateVar.StateVarSet.empty
      (StateVar.StateVarHashtbl.create 7)
      []   (* global constants *)
      []   (* global constraints *)
      []   (* uninterpreted functions *)
      init_uf
      init_args
      init
      trans_uf
      trans_args
      trans
      []                                  (* subsystem *)
      (properties @ invariant_properties) (* properties *)
      (None, [])
      (Invs.empty ())
      true (* visible*)
  in
  mk_subsystem
    (Scope.Hashtbl.create 7)
    sys
