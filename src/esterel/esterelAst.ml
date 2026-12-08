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

type data_type =
  | TInt
  | TBool

type unary_op =
  | Neg
  | Not

type binary_op =
  | Add
  | Sub
  | Eq
  | Neq
  | Lt
  | Le
  | Gt
  | Ge
  | And
  | Or

type data_expr =
  | EInt of int
  | EBool of bool
  | EValue of string
  | EUnary of unary_op * data_expr
  | EBinary of binary_op * data_expr * data_expr

type bool_expr =
  | BTrue
  | BPre of bool_expr
  | BSignal of string
  | BNot of bool_expr
  | BAnd of bool_expr * bool_expr
  | BOr of bool_expr * bool_expr
  | BData of data_expr

type statement = {
  desc : statement_desc;
  span : span;
}

and statement_desc =                              (*  Process Calculus *)
  | Nothing                                       (*  0  *)
  | Pause                                         (*  1  *)
  | Emit of string                                (*  !s *)
  | EmitValue of string * data_expr               (*  !s(e) *)
  | Present of bool_expr * statement * statement  (*  s ? p, q *)
  | If of data_expr * statement * statement       (*  e ? p, q *)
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

type signal_kind =
  | Pure
  | Valued of data_type

type signal_decl = {
  name : string ;
  kind : signal_kind ;
  init : data_expr option ;
}

type port_kind = Input | Output

type port_decl = {
  kind : port_kind;
  signals : signal_decl list;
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

let span start_pos end_pos = { start_pos; end_pos }

exception Unsupported_feature of string * span

let unsupported_feature name start_pos end_pos =
  raise (Unsupported_feature (name, span start_pos end_pos))

let statement start_pos end_pos desc =
  { desc; span = span start_pos end_pos }

