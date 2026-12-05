module Ast = EsterelAst

type await_case = {
  immediate : bool;
  count : int;
  guard : Ast.bool_expr;
  action : Ast.statement option;
}

(******************************************************************************)
(*                            Basic Constructors                              *)
(******************************************************************************)

(** P1 ; ... ; Pn
    => Sequence [P1; ...; Pn] *)
val sequence :
  Lexing.position -> Lexing.position ->
  Ast.statement list -> Ast.statement

(** P1 || ... || Pn
    => Parallel [P1; ...; Pn] *)
val parallel :
  Lexing.position -> Lexing.position ->
  Ast.statement list -> Ast.statement

(** halt
    => loop pause end loop *)
val halt :
  Lexing.position -> Lexing.position ->
  Ast.statement

(** loop P end loop
    => Loop (Sequence [P; P])

    The duplication is an implementation-specific workaround
    for reincarnation, rather than a standard kernel expansion. *)
val loop :
  Lexing.position -> Lexing.position ->
  Ast.statement -> Ast.statement

(** sustain S
    => loop emit S; pause end loop *)
val sustain :
  Lexing.position -> Lexing.position ->
  string -> Ast.statement

(******************************************************************************)
(*                              Await Statements                              *)
(******************************************************************************)

(** await S
    => abort halt when S *)
val await :
  Lexing.position -> Lexing.position ->
  Ast.bool_expr -> Ast.statement

(** await S do P end await
    => await S; P *)
val await_do :
  Lexing.position -> Lexing.position ->
  Ast.bool_expr -> Ast.statement -> Ast.statement

(** await immediate S
    => present S then nothing else await S end present *)
val await_immediate :
  Lexing.position -> Lexing.position ->
  Ast.bool_expr -> Ast.statement

(** await immediate S do P end await
    => await immediate S; P *)
val await_immediate_do :
  Lexing.position -> Lexing.position ->
  Ast.bool_expr -> Ast.statement -> Ast.statement

(** await N S
    => await S; ...; await S

    The delay is unrolled max(1, N) times. *)
val await_count :
  Lexing.position -> Lexing.position ->
  int -> Ast.bool_expr -> Ast.statement

(** await N S do P end await
    => await N S; P *)
val await_do_count :
  Lexing.position -> Lexing.position ->
  int -> Ast.bool_expr -> Ast.statement -> Ast.statement

(** await
      case N1 S1 do P1
      ...
      case Nn Sn do Pn
    end await

    => Counted delays are replaced by fresh timeout signals
       emitted by parallel counting monitors.

    The first eligible case is selected in source order.
    Immediate cases are eligible in the entry instant.
    Counting monitors terminate before the selected handler. *)
val await_count_cases :
  Lexing.position -> Lexing.position ->
  await_case list -> Ast.statement

(******************************************************************************)
(*                             Present Statements                             *)
(******************************************************************************)

(** present
      case S1 do P1
      ...
      case Sn do Pn
    else Q
    end present

    => present S1 then P1
       else
         ...
           present Sn then Pn else Q end present
         ...
       end present

    Missing actions and default branches become nothing. *)
val choose :
  Lexing.position -> Lexing.position ->
  (Ast.bool_expr * Ast.statement option) list ->
  Ast.statement option -> Ast.statement

(******************************************************************************)
(*                               Temporal Loops                               *)
(******************************************************************************)

(** loop P each S
    => loop
         abort P; halt when S
       end loop *)
val loop_each :
  Lexing.position -> Lexing.position ->
  Ast.statement -> Ast.bool_expr -> Ast.statement

(** loop P each N S
    => loop
         abort P; halt when N S
       end loop *)
val loop_each_count :
  Lexing.position -> Lexing.position ->
  Ast.statement -> int -> Ast.bool_expr -> Ast.statement

(** every S do P end every
    => await S;
       loop P each S *)
val every :
  Lexing.position -> Lexing.position ->
  Ast.bool_expr -> Ast.statement -> Ast.statement

(** every immediate S do P end every
    => await immediate S;
       loop P each S *)
val every_immediate :
  Lexing.position -> Lexing.position ->
  Ast.bool_expr -> Ast.statement -> Ast.statement

(** every N S do P end every
    => await N S;
       loop P each N S *)
val every_count :
  Lexing.position -> Lexing.position ->
  int -> Ast.bool_expr -> Ast.statement -> Ast.statement

(******************************************************************************)
(*                               Finite Loops                                 *)
(******************************************************************************)

(** repeat N times P end repeat
    => P; ...; P

    The body is unrolled max(0, N) times.
    Zero iterations are equivalent to nothing. *)
val repeat :
  Lexing.position -> Lexing.position ->
  int -> Ast.statement -> Ast.statement

(** positive repeat N times P end repeat
    => P; ...; P

    The body is unrolled max(1, N) times. *)
val positive_repeat :
  Lexing.position -> Lexing.position ->
  int -> Ast.statement -> Ast.statement

(******************************************************************************)
(*                             Immediate Control                              *)
(******************************************************************************)

(** abort P when immediate S
    => present S then
         nothing
       else
         abort P when S
       end present *)
val abort_immediate :
  Lexing.position -> Lexing.position ->
  Ast.statement -> Ast.bool_expr -> Ast.statement

(** suspend P when immediate S
    => suspend
         present S then pause end present;
         P
       when S *)
val suspend_immediate :
  Lexing.position -> Lexing.position ->
  Ast.statement -> Ast.bool_expr -> Ast.statement

(******************************************************************************)
(*                               Weak Control                                 *)
(******************************************************************************)

(** weak abort P when S
    => trap T in
         [ P; exit T ]
         ||
         [ await S; exit T ]
       end trap

    T is a fresh trap identifier. *)
val weak_abort :
  Lexing.position -> Lexing.position ->
  Ast.statement -> Ast.bool_expr -> Ast.statement

(** weak abort P when immediate S
    => trap T in
         [ P; exit T ]
         ||
         [ await immediate S; exit T ]
       end trap

    T is a fresh trap identifier. *)
val weak_abort_immediate :
  Lexing.position -> Lexing.position ->
  Ast.statement -> Ast.bool_expr -> Ast.statement

(******************************************************************************)
(*                            Handlers and Cases                              *)
(******************************************************************************)

(** trap T in P handle T do Q end trap
    => trap Normal in
         trap T in
           P;
           exit Normal
         end trap;
         Q
       end trap

    Normal is a fresh trap identifier.
    Both supplied exception identifiers must match. *)
val trap_handle :
  Lexing.position -> Lexing.position ->
  string -> string -> Ast.statement -> Ast.statement -> Ast.statement

(** abort P when
      case S1 do Q1
      ...
      case Sn do Qn
    end abort

    => trap Normal in
         abort
           P;
           exit Normal
         when [S1 or ... or Sn];

         present
           case S1 do Q1
           ...
           case Sn do Qn
         end present
       end trap

    Immediate cases additionally introduce an entry-instant
    selection restricted to immediate guards. *)
val abort_cases :
  Lexing.position -> Lexing.position ->
  Ast.statement -> await_case list -> Ast.statement

(** weak abort P when
      case S1 do Q1
      ...
      case Sn do Qn
    end abort

    => Parallel execution of P and a case-selection monitor.

    Normal termination and handler selection are encoded using
    nested traps. Handler traps have higher priority than the
    normal-termination trap, ensuring that an eligible handler
    executes upon simultaneous normal termination and abortion. *)
val weak_abort_cases :
  Lexing.position -> Lexing.position ->
  Ast.statement -> await_case list -> Ast.statement

(******************************************************************************)
(*                         Counted Abortion Statements                        *)
(******************************************************************************)

(** abort P when N S

    => signal Timeout in
         trap Finished in
           [ abort P when Timeout; exit Finished ]
           ||
           [ await N S; emit Timeout ]
         end trap
       end signal

    Generalized to multiple counted cases, with independent
    counting monitors and source-order handler selection. *)
val abort_count_cases :
  Lexing.position -> Lexing.position ->
  Ast.statement -> await_case list -> Ast.statement

(** weak abort P when N S

    => signal Timeout in
         trap Finished in
           [ weak abort P when Timeout; exit Finished ]
           ||
           [ await N S; emit Timeout ]
         end trap
       end signal

    Generalized to multiple counted cases.
    Counting monitors terminate before handler execution. *)
val weak_abort_count_cases :
  Lexing.position -> Lexing.position ->
  Ast.statement -> await_case list -> Ast.statement
