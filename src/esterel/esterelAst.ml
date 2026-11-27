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
  guard : bool_expr;
  action : statement option;
}

let span start_pos end_pos = { start_pos; end_pos }

exception Unsupported_feature of string * span

let unsupported_feature name start_pos end_pos =
  raise (Unsupported_feature (name, span start_pos end_pos))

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
