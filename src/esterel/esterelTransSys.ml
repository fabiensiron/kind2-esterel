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
  init  : T.t option ;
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

type signal_value = {
  ty       : Ast.data_type ;
  term     : T.t ;
  previous : T.t ;
}

type emission = {
  condition : T.t ;
  payload : T.t option ;
}

type signal = {
  presence : T.t ;
  value : signal_value option ;
  is_input : bool ;
  emissions : emission list ref ;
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
(*                              Typing                                        *)
(* ************************************************************************** *)

let compile_type = function
  | Ast.TInt -> Type.t_int
  | Ast.TBool -> Type.t_bool

let string_of_data_type = function
  | Ast.TInt -> "integer"
  | Ast.TBool -> "boolean"

let expect_type expected actual =
  if expected <> actual then
    unsupported (
      Printf.sprintf "Expected type %s, got %s"
        (string_of_data_type expected)
        (string_of_data_type actual)
    )

let signal_kind (s : signal) =
  match s.value with
  | None -> Ast.Pure
  | Some v -> Ast.Valued v.ty

let emission_conditions (s : signal) =
  List.map (fun e -> e.condition) !(s.emissions)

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

let fresh_wire ?(ty=Type.t_bool) ctx prefix =
  let state = SV.mk_state_var (fresh_name ctx prefix) ctx.scope ty in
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

let add_register ctx ~init ~state ~next =
  ctx.registers <- { init ; state ; next } :: ctx.registers

let add_equation ctx lhs rhs =
  ctx.equations <- { lhs ; rhs } :: ctx.equations

let emit ~name ~condition ?payload env =
  let s = find_signal env name in
  if s.is_input then
    unsupported ("Cannot emit an input signal: " ^ name);
  let payload =
    match s.value, payload with
    | None, None -> None
    | Some expected, Some (ty, value) -> expect_type expected.ty ty; Some value
    | None, Some _ -> unsupported ("Cannot emit a value on pure signal: " ^ name)
    | Some _, None -> unsupported ("missing value for valued signal: " ^ name)
  in
  s.emissions := { condition ; payload } :: !(s.emissions)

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

let add_emission_exclusion ctx name conditions =
  let invs, term = IG.add_emission_exclusion ctx.invariants ~name conditions in
  ctx.invariants <- invs; term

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

let interface_signals (m : Ast.module_decl) =
  let ports =
    List.concat_map
      (fun (p : Ast.port_decl) ->
      List.map (fun s -> p.kind, s) p.signals)
      m.ports
  in
  let names =
    List.map (fun (_, (s : Ast.signal_decl)) -> s.name)
      ports
  in
  if List.length names <> List.length (List.sort_uniq String.compare names) then
    unsupported ("Duplicate interface signal in module: " ^ m.name);
  ports

let bind_signals env (m : Ast.module_decl) renamings =
  let ports = interface_signals m in
  let names =
    List.map
      (fun (_, (s : Ast.signal_decl)) -> s.name)
      ports
  in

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
    (fun (kind, (formal : Ast.signal_decl)) ->
       let actual_name =
         match List.assoc_opt formal.name bindings with
         | Some actual -> actual
         | None -> formal.name
       in
       let actual = find_signal env actual_name in
       if formal.kind <> signal_kind actual then
         unsupported (
           Printf.sprintf
             "Incompatible signal types: %s.%s and %s"
             m.name formal.name actual_name);
       if Option.is_some formal.init then
         unsupported (
           Printf.sprintf
             "Initializers in instantiated module interfaces \
              are not yet supported: %s.%s"
             m.name formal.name);
       if kind = Ast.Output && actual.is_input then
         unsupported (
           "Cannot bind output to input signal: " ^ actual_name);
       let bound_signal = {
         actual with is_input = actual.is_input || kind = Ast.Input
       }
       in
       formal.name, bound_signal)
    ports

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
  | Nothing | Emit _ | EmitValue _ -> KSet.singleton 0
  | Exit t ->
    KSet.singleton @@ find_trap t tmap
  | Pause -> KSet.singleton 1
  | Loop p ->
    KSet.remove 0 @@ compute_kset tmap p
  | Present (_, p, q) | If (_, p, q) ->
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
  | Nothing | Emit _ | EmitValue _ | Exit _ | Pause -> false
  | Present (_, p, q) | If (_, p, q) ->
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
(*                         Compilation of Data Expressions                    *)
(* ************************************************************************** *)

let rec is_constant_data = function
  | Ast.EInt _ | Ast.EBool _ -> true
  | Ast.EValue _ -> false
  | Ast.EUnary (_, e) -> is_constant_data e
  | Ast.EBinary (_, lhs, rhs) -> is_constant_data lhs && is_constant_data rhs

let rec compile_data_value env name =
  let s = find_signal env name in
  match s.value with
  | Some v -> v.ty, v.term
  | None -> unsupported ("Not a valued signal: " ^ name)

and compile_data_unop env op e =
  let ty, term = compile_data env e in
  match op with
  | Ast.Neg -> expect_type TInt ty; Ast.TInt, T.mk_minus [term]
  | Ast.Not -> expect_type TBool ty; Ast.TBool, T.mk_not term

and compile_data_binop env op lhs rhs =
    let lhs_ty, lhs = compile_data env lhs in
    let rhs_ty, rhs = compile_data env rhs in
    let integer_op f =
      expect_type Ast.TInt lhs_ty; expect_type Ast.TInt rhs_ty;
      Ast.TInt, f [ lhs ; rhs ]
    in
    let comparison f =
      expect_type Ast.TInt lhs_ty ; expect_type Ast.TInt rhs_ty ;
      Ast.TBool, f [ lhs ; rhs ]
    in
    let boolean_op f =
      expect_type Ast.TBool lhs_ty ; expect_type Ast.TBool rhs_ty ;
      Ast.TBool, f [ lhs ; rhs ]
    in
    match op with
    | Ast.Add -> integer_op T.mk_plus
    | Ast.Sub -> integer_op T.mk_minus
    | Ast.Lt -> comparison T.mk_lt
    | Ast.Le -> comparison T.mk_leq
    | Ast.Gt -> comparison T.mk_gt
    | Ast.Ge -> comparison T.mk_geq
    | Ast.And -> boolean_op T.mk_and
    | Ast.Or -> boolean_op T.mk_or
    | Ast.Eq ->
      expect_type lhs_ty rhs_ty ; Ast.TBool, T.mk_eq [ lhs ; rhs ]
    | Ast.Neq ->
      expect_type lhs_ty rhs_ty ; Ast.TBool, T.mk_not @@ T.mk_eq [ lhs ; rhs ]

and compile_data env expr =
  match expr with
  | Ast.EInt n -> Ast.TInt, T.mk_num_of_int n
  | Ast.EBool b -> Ast.TBool, (if b then T.t_true else T.t_false)
  | Ast.EValue name -> compile_data_value env name
  | Ast.EUnary (op, e) -> compile_data_unop env op e
  | Ast.EBinary (op, lhs, rhs) -> compile_data_binop env op lhs rhs

let compile_data_bool env expr =
  let ty, term = compile_data env expr in
  expect_type Ast.TBool ty;
  term

let compile_initializer name ty = function
  | None -> None
  | Some expr ->
    if not (is_constant_data expr) then
      unsupported ("Non-constant initializer for signal: " ^ name);
    let env = { signals = [] ; traps = TMap.empty ; } in
    let actual_ty, term = compile_data env expr in
    expect_type ty actual_ty;
    Some term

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
  add_register ctx ~init:(Some T.t_false) ~state ~next:signal.presence;
  current state

and compile_bool ctx env = function
  | Ast.BTrue -> T.t_true
  | Ast.BSignal name -> (find_signal env name).presence
  | Ast.BPre (Ast.BSignal name) -> compile_pre ctx env name
  | Ast.BNot p -> T.mk_not (compile_bool ctx env p)
  | Ast.BAnd (p, q) -> T.mk_and [ compile_bool ctx env p; compile_bool ctx env q ]
  | Ast.BOr (p, q) -> T.mk_or [ compile_bool ctx env p; compile_bool ctx env q ]
  | Ast.BData expr -> compile_data_bool env expr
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
    | Ast.EmitValue (name, expr) ->
      let payload = compile_data env expr in
      emit ~name ~condition:ctrl.go ~payload env;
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
    | Ast.If (cond, p1, p2) ->
      compile_if ctx env ctrl (cond, p1, p2)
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
  add_register ctx ~init:(Some T.t_false) ~state ~next;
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
         name,
         (state,
          {
            presence = current state;
            value = None ;
            is_input = false;
            emissions = ref []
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
       add_equation ctx state (T.mk_or @@ emission_conditions signal))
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

and compile_if (ctx: context) (env: env) (ctrl: control) (s, p1, p2) : result =
  let cond = compile_data_bool env s in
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

let compile_output ctx env name =
  let signal = find_signal env name in
  let emissions = !(signal.emissions) in
  let conditions = List.map (fun e -> e.condition) emissions in
  let presence_eq = T.mk_eq [ signal.presence ; T.mk_or conditions ] in
  match signal.value with
  | None -> [presence_eq]
  | Some value ->
    let single = add_emission_exclusion ctx name conditions in
    (* TODO: add invariant check over valued emission uniqueness *)
    let retention = T.mk_implies [
        T.mk_not signal.presence ;
        T.mk_eq [ value.term ; value.previous ]
      ]
    in
    let value_constraints =
      List.map
        (fun emission ->
           match emission.payload with
           | None -> unsupported ("Internal error: missing emission payload for " ^ name)
           | Some payload -> T.mk_implies [
               T.mk_and [ single ; emission.condition ] ;
               T.mk_eq [ value.term ; payload ]
             ])
        emissions
    in
    presence_eq :: retention :: value_constraints

let combinatorial_equations ctx env outputs =
  let equations =
    List.map
      (fun { lhs ; rhs } ->
         T.mk_eq [current lhs ;  rhs ])
      ctx.equations
  in
  let signal_equations =
    outputs
    |> List.map (fun (name, _) -> compile_output ctx env name)
  in
  equations @ List.concat signal_equations

let initial_registers ctx =
  List.filter_map
    (fun { init ; state ; _} ->
       Option.map
         (fun term -> T.mk_eq [ current state ; term]) init)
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

let mk_signal_value ctx ~ty ~init ~term =
  let state =
    SV.mk_state_var (fresh_name ctx "memory") ctx.scope (compile_type ty)
  in
  add_register ctx ~init ~state ~next:term;
  { ty ; term ; previous = current state }

let mk_port ctx ~is_input ~io_scope (decl : Ast.signal_decl) =
  let presence = SV.mk_state_var ~is_input decl.name io_scope Type.t_bool in
  let value, vars =
    match decl.kind with
    | Ast.Pure -> None, [presence]
    | Ast.Valued ty ->
      let state = SV.mk_state_var ~is_input:false decl.name
          (io_scope @ ["value"])
          (compile_type ty)
      in
      let init = compile_initializer decl.name ty decl.init in
      let value = mk_signal_value ctx ~ty ~term:(current state) ~init in
      let vars =
        if is_input then
          let payload = SV.mk_state_var ~is_input:true decl.name
              (io_scope @ ["payload"])
              (compile_type ty)
          in
          add_equation ctx state @@ T.mk_ite (current presence) (current payload) value.previous;
          [presence ; state ; payload]
        else
          [presence ; state ]
      in
      Some value, vars
  in
  let signal = {
    presence = current presence ;
    value ;
    is_input ;
    emissions = ref []
  }
  in
  decl.name, (signal, vars)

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

  let port_decls kind =
    m.ports
    |> List.filter (fun p -> p.Ast.kind = kind)
    |> List.concat_map (fun p -> p.Ast.signals)
  in

  let input_decls = port_decls Input in
  let output_decls = port_decls Output in

  let all_port_names =
    List.map
      (fun (d: Ast.signal_decl) -> d.name)
      (input_decls @ output_decls)
  in
  if List.length all_port_names <>
     List.length (List.sort_uniq String.compare all_port_names) then
    unsupported "Duplicate input/output signal declaration";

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
  let inputs = List.map (mk_port ctxt ~is_input:true ~io_scope) input_decls in
  let outputs = List.map (mk_port ctxt ~is_input:false ~io_scope) output_decls in
  let signals =
    List.map (fun (name,  (signal, _)) -> name, signal) (inputs @ outputs)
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

  let relations = List.map (compile_relation env) m.relations in
  let properties = List.map (compile_property ctxt env) m.properties in

  let state_vars =
    init_flag ::
    (List.concat_map
       (fun (_, (_, vars)) -> vars) (inputs @ outputs)
     @ List.map (fun r -> r.state) ctxt.registers
     @ ctxt.wires)
  in

  let signal_equations = combinatorial_equations ctxt env outputs in
  let current_equations = signal_equations @ relations in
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
