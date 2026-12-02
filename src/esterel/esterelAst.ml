(* A syntactic AST for the pure Esterel kernel, extended with strong abort.
   No constructiveness, binding or other semantic checks are performed here. *)

type span = {
  start_pos : Lexing.position;
  end_pos : Lexing.position;
}

type module_instance = {
  instance : string option ;
  name : string ;
  renamings : (string * string) list ;
}

type statement = {
  desc : statement_desc;
  span : span;
}

and bool_expr =
  | BTrue
  | BPre of bool_expr
  | BSignal of string
  | BNot of bool_expr
  | BAnd of bool_expr * bool_expr
  | BOr of bool_expr * bool_expr

and statement_desc =                              (*  Process Calculus *)
  | Nothing                                       (*  0  *)
  | Pause                                         (*  1  *)
  | Emit of string                                (*  !s *)
  | Present of bool_expr * statement * statement  (*  s ? p, q *)
  | Sequence of statement list                    (*  p ; q *)
  | Parallel of statement list                    (*  p | q *)
  | Loop of statement                             (*  p*  *)
  | Signal of string list * statement             (*  p\s *)
  | Trap of string * statement                    (*  {p} and ^p for sub-statements *)
  | Exit of string                                (*  k (k >= 2) *)
  | Suspend of statement * bool_expr              (*  s > p  *)
  | Abort of statement * bool_expr                (*  s >> p *)
  | Run of module_instance                        (*  not part of the kernel *)

and relation_expr =
  | RImplication of string * string
  | RExclusion of string list

type port_kind = Input | Output

type port_decl = {
  kind : port_kind;
  names : string list;
}

type relation_decl = {
  expr : relation_expr ;
  span : span ;
}

type property_decl = {
  name : string ;
  expr : bool_expr ;
  span : span ;
}

type module_decl = {
  name : string;
  ports : port_decl list;
  relations : relation_decl list ;
  properties : property_decl list ;
  body : statement;
  span : span;
}

type program = module_decl list

type await_case = {
  immediate : bool;
  count : int;
  guard : bool_expr;
  action : statement option;
}

let fresh_trap =
  let counter = ref 0 in
  fun () ->
    let n = !counter in
    incr counter;
    Printf.sprintf "$trap_%d" n

let span start_pos end_pos = { start_pos; end_pos }

exception Unsupported_feature of string * span

let unsupported_feature name start_pos end_pos =
  raise (Unsupported_feature (name, span start_pos end_pos))

(******************************************************************************)
(*                               Basic Constructors                           *)
(******************************************************************************)

let statement start_pos end_pos desc =
  { desc; span = span start_pos end_pos }

let sequence start_pos end_pos = function
  | [single] -> single
  | statements -> statement start_pos end_pos (Sequence statements)

let parallel start_pos end_pos = function
  | [single] -> single
  | statements -> statement start_pos end_pos (Parallel statements)

let halt start_pos end_pos =
  let pause = statement start_pos end_pos Pause in
  statement start_pos end_pos (Loop pause)

let await start_pos end_pos s =
  let halt = halt start_pos end_pos in
  statement start_pos end_pos (Abort (halt, s))

let await_do start_pos end_pos s p =
  sequence start_pos end_pos [
    await start_pos end_pos s;
    p
  ]

(* TODO: need better solution to avoid schizophrenia problems for now *)
let loop start_pos end_pos p =
  let body = sequence start_pos end_pos [ p ; p ] in
  statement start_pos end_pos (Loop body)

let sustain start_pos end_pos s =
  let body = sequence start_pos end_pos [
      statement start_pos end_pos (Emit s) ;
      statement start_pos end_pos Pause
    ]
  in
  loop start_pos end_pos body

let await_immediate start_pos end_pos s =
  let nothing = statement start_pos end_pos Nothing in
  let await = await start_pos end_pos s in
  statement start_pos end_pos (Present (s, nothing, await))

let await_immediate_do start_pos end_pos s p =
  sequence start_pos end_pos [
    await_immediate start_pos end_pos s;
    p
  ]

(******************************************************************************)
(*                               Temporal Loops                               *)
(******************************************************************************)

let loop_each start_pos end_pos p s =
  let abort_body =
    sequence start_pos end_pos
      [ p ; halt start_pos end_pos ]
  in
  let body = statement start_pos end_pos (Abort (abort_body, s)) in
  loop start_pos end_pos body

let every start_pos end_pos s p =
  sequence start_pos end_pos [
    await start_pos end_pos s ;
    loop_each start_pos end_pos p s
  ]

(******************************************************************************)
(*                             Immediate Control                              *)
(******************************************************************************)

let every_immediate start_pos end_pos s p =
  sequence start_pos end_pos [
    await_immediate start_pos end_pos s;
    loop_each start_pos end_pos p s
  ]

let abort_immediate start_pos end_pos p s =
  let nothing = statement start_pos end_pos Nothing in
  let abort = statement start_pos end_pos (Abort (p, s)) in
  statement start_pos end_pos (Present (s, nothing, abort))

let suspend_immediate start_pos end_pos p s =
  let pause = statement start_pos end_pos Pause in
  let nothing = statement start_pos end_pos Nothing in
  let guard =
    statement start_pos end_pos
      (Present (s, pause, nothing))
  in
  let body = sequence start_pos end_pos [guard; p] in
  statement start_pos end_pos (Suspend (body, s))

(******************************************************************************)
(*                             Weak Control                                   *)
(******************************************************************************)

let weak_abort_gen start_pos end_pos immediate p s =
  let name = fresh_trap () in
  let exit = statement start_pos end_pos (Exit name) in
  let wait =
    if immediate then
      await_immediate start_pos end_pos s
    else
      await start_pos end_pos s
  in
  let body =
    parallel start_pos end_pos [
      sequence start_pos end_pos [p; exit];
      sequence start_pos end_pos [wait; exit]
    ]
  in
  statement start_pos end_pos (Trap (name, body))

let weak_abort start_pos end_pos p s =
  weak_abort_gen start_pos end_pos false p s

let weak_abort_immediate start_pos end_pos p s =
  weak_abort_gen start_pos end_pos true p s

(******************************************************************************)
(*                                Handlers and Cases                          *)
(******************************************************************************)

let trap_handle start_pos end_pos name name2 p q =
  if name <> name2 then
    failwith "In trap statements with handler, signals have to match";
  let normal = fresh_trap () in
  let body =
    sequence start_pos end_pos [
      p;
      statement start_pos end_pos (Exit normal)
    ]
  in
  let inner = statement start_pos end_pos (Trap (name, body)) in
  let outer = sequence start_pos end_pos [inner; q] in
  statement start_pos end_pos (Trap (normal, outer))

let choose start_pos end_pos cases default =
  let default =
    Option.value ~default:(statement start_pos end_pos Nothing) default
  in
  List.fold_right
    (fun (guard, action) rest ->
       let action =
         Option.value ~default:(statement start_pos end_pos Nothing) action
       in
       statement start_pos end_pos (Present (guard, action, rest)))
    cases default

let disjunction = function
  | [] -> invalid_arg "Empty list of guards"
  | h :: t ->
    List.fold_left (fun acc g -> BOr (acc, g)) h t

let await_cases start_pos end_pos cases =
  let all_guards =
    disjunction (List.map (fun c -> c.guard) cases)
  in

  let delayed_statement =
    sequence start_pos end_pos [
      await start_pos end_pos all_guards;
      choose start_pos end_pos (List.map (fun c -> c.guard, c.action) cases) None
    ]
  in
  let initial_cases = List.filter (fun c -> c.immediate) cases in

  match initial_cases with
  | [] -> delayed_statement
  | _ ->
    let initial_guard =
      disjunction (List.map (fun c -> c.guard) initial_cases)
    in
    let initial_statement =
      choose start_pos end_pos
        (List.map (fun c -> c.guard, c.action) initial_cases)
        None
    in
    statement start_pos end_pos
      (Present (
          initial_guard,
          initial_statement, (* compiled immediate cases *)
          delayed_statement  (* compiled delayed and immediate cases *)
        ))

let abort_cases start_pos end_pos p cases =
  let normal = fresh_trap () in
  let all_guards = disjunction (List.map (fun c -> c.guard) cases) in
  let select cases =
    choose start_pos end_pos
      (List.map (fun c -> c.guard, c.action) cases)
      None
  in
  let abort_body =
    sequence start_pos end_pos [
      p;
      statement start_pos end_pos (Exit normal)
    ]
  in
  let delayed_statement =
    sequence start_pos end_pos [
      statement start_pos end_pos
        (Abort (abort_body, all_guards));
      select cases
    ]
  in
  let initial_cases = List.filter (fun c -> c.immediate) cases in
  let body =
    match initial_cases with
    | [] -> delayed_statement
    | _ ->
      let initial_guard =
        disjunction
          (List.map (fun c -> c.guard) initial_cases)
      in
      statement start_pos end_pos
        (Present (
          initial_guard,
          select initial_cases,
          delayed_statement
        ))
  in

  statement start_pos end_pos (Trap (normal, body))

let weak_abort_cases start_pos end_pos p cases =
  let normal = fresh_trap () in
  let exit name = statement start_pos end_pos (Exit name) in
  let cases, handlers =
    List.split (
      List.map
        (fun c ->
           match c.action with
           | None ->
             { c with action = Some (exit normal) },
             None

           | Some action ->
             let name = fresh_trap () in
             { c with action = Some (exit name) },
             Some (name, action))
        cases
    )
  in
  let handlers = List.filter_map Fun.id handlers in
  let body =
    parallel start_pos end_pos [
      sequence start_pos end_pos [p; exit normal];
      await_cases start_pos end_pos cases
    ]
  in
  let body = statement start_pos end_pos (Trap (normal, body)) in
  List.fold_right
    (fun (name, action) body ->
       trap_handle start_pos end_pos name name body action)
    handlers
    body

(******************************************************************************)
(*                           Statements with Counted Delays                   *)
(******************************************************************************)

let await_count start_pos end_pos n s =
  match s with
  | BTrue ->
    sequence start_pos end_pos (
      List.init (max 1 n)
        (fun _ -> statement start_pos end_pos Pause)
    )
  | _ ->
    sequence start_pos end_pos (
      List.init (max 1 n)
        (fun _ -> await start_pos end_pos s)
    )

let with_counted_cases start_pos end_pos build cases =
  let mk = statement start_pos end_pos in
  let seq = sequence start_pos end_pos in
  let par = parallel start_pos end_pos in

  let cases, monitors =
    List.split @@
      List.map
        (fun c ->
           if c.count <= 1 then { c with count = 1 }, None
           else
             let name = fresh_trap () in
             let monitor = seq [
                 await_count start_pos end_pos c.count c.guard;
                 mk (Emit name)
               ]
             in
             { c with count = 1; guard = BSignal name }, Some (name, monitor))
        cases
  in
  let monitors = List.filter_map Fun.id monitors in
  match monitors with
  | [] -> build cases
  | _ ->
    let finished = fresh_trap () in
    let cases, handlers =
      List.split @@
        List.map
          (fun c ->
             match c.action with
             | None -> c, None
             | Some action ->
               let name = fresh_trap () in
               { c with action = Some (mk (Exit name)) }, Some (name, action))
          cases
    in
    let main = seq [ build cases; mk (Exit finished) ] in
    let body =
      mk @@
      Signal (List.map fst monitors,
              mk @@ Trap (finished, par (main :: List.map snd monitors)))
    in
    List.fold_right
      (fun (name, action) body ->
         trap_handle start_pos end_pos name name body action)
      (List.filter_map Fun.id handlers) body

let await_do_count start_pos end_pos n s p =
  sequence start_pos end_pos [
    await_count start_pos end_pos n s;
    p
  ]

let await_count_cases start_pos end_pos cases =
  with_counted_cases start_pos end_pos
    (await_cases start_pos end_pos)
    cases

let abort_count_cases start_pos end_pos p cases =
  with_counted_cases start_pos end_pos
    (abort_cases start_pos end_pos p)
    cases

let weak_abort_count_cases start_pos end_pos p cases =
  with_counted_cases start_pos end_pos
    (weak_abort_cases start_pos end_pos p)
    cases

let loop_each_count start_pos end_pos p n s =
  let abort_body =
    sequence start_pos end_pos [ p; halt start_pos end_pos ]
  in
  let body =
    abort_count_cases start_pos end_pos abort_body [
      {
        immediate = false;
        count = n;
        guard = s;
        action = None;
      }
    ]
  in
  loop start_pos end_pos body

let every_count start_pos end_pos n s p =
  sequence start_pos end_pos [
    await_count start_pos end_pos n s;
    loop_each_count start_pos end_pos p n s
  ]

let repeat_gen start_pos end_pos positive n p =
  let n = max (if positive then 1 else 0) n in
  if n = 0 then
    statement start_pos end_pos Nothing
  else
    sequence start_pos end_pos (
      List.init n (fun _ -> p)
    )

let repeat start_pos end_pos n p =
  repeat_gen start_pos end_pos false n p

let positive_repeat start_pos end_pos n p =
  repeat_gen start_pos end_pos true n p
