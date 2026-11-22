(* A syntactic AST for the pure Esterel kernel, extended with strong abort.
   No constructiveness, binding or other semantic checks are performed here. *)

type span = {
  start_pos : Lexing.position;
  end_pos : Lexing.position;
}

type statement = {
  desc : statement_desc;
  span : span;
}

and statement_desc =
  | Nothing
  | Pause
  | Emit of string
  | Present of string * statement * statement
  | Sequence of statement list
  | Parallel of statement list
  | Loop of statement
  | Signal of string list * statement
  | Trap of string * statement
  | Exit of string
  | Suspend of statement * string
  | Abort of statement * string

type port_kind = Input | Output

type port_decl = {
  kind : port_kind;
  names : string list;
}

type bool_expr =
  | BSignal of string
  | BNot of bool_expr
  | BAnd of bool_expr * bool_expr
  | BOr of bool_expr * bool_expr

type property_decl = {
  name : string ;
  expr : bool_expr ;
  span : span ;
}

type module_decl = {
  name : string;
  ports : port_decl list;
  properties : property_decl list ;
  body : statement;
  span : span;
}

type program = module_decl list

let span start_pos end_pos = { start_pos; end_pos }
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

(* to avoid schizophrenia problems for now *)
let loop start_pos end_pos p =
  let body = sequence start_pos end_pos [ p ; p ] in
  statement start_pos end_pos (Loop body)
