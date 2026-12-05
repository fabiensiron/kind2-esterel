module Ast = EsterelAst

type await_case = {
  immediate : bool;
  count : int;
  guard : Ast.bool_expr;
  action : Ast.statement option;
}

let fresh_trap =
  let counter = ref 0 in
  fun () ->
    let n = !counter in
    incr counter;
    Printf.sprintf "$trap_%d" n

(******************************************************************************)
(*                               Basic Constructors                           *)
(******************************************************************************)

let sequence start_pos end_pos = function
  | [single] -> single
  | statements -> Ast.statement start_pos end_pos @@ Ast.Sequence statements

let parallel start_pos end_pos = function
  | [single] -> single
  | statements -> Ast.statement start_pos end_pos @@ Ast.Parallel statements

(* TODO: need better solution to avoid schizophrenia problems for now *)
let loop start_pos end_pos p =
  let body = sequence start_pos end_pos [ p ; p ] in
  Ast.statement start_pos end_pos (Ast.Loop body)

(** halt
    => loop pause end loop *)
let halt start_pos end_pos =
  let pause = Ast.statement start_pos end_pos Ast.Pause in
  Ast.statement start_pos end_pos (Ast.Loop pause)

(** sustain S
    => loop emit S; pause end loop *)
let sustain start_pos end_pos s =
  let body = sequence start_pos end_pos [
      Ast.statement start_pos end_pos (Ast.Emit s) ;
      Ast.statement start_pos end_pos Ast.Pause
    ]
  in
  loop start_pos end_pos body

(******************************************************************************)
(*                              Await Statements                              *)
(******************************************************************************)

(** await S
    => abort halt when S *)
let await start_pos end_pos s =
  let halt = halt start_pos end_pos in
  Ast.statement start_pos end_pos (Ast.Abort (halt, s))

(** await S do P end await
    => await S; P *)
let await_do start_pos end_pos s p =
  sequence start_pos end_pos [
    await start_pos end_pos s;
    p
  ]

(** await immediate S
    => present S then nothing else await S end present *)
let await_immediate start_pos end_pos s =
  let nothing = Ast.statement start_pos end_pos Ast.Nothing in
  let await = await start_pos end_pos s in
  Ast.statement start_pos end_pos (Ast.Present (s, nothing, await))

(** await immediate S do P end await
    => await immediate S; P *)
let await_immediate_do start_pos end_pos s p =
  sequence start_pos end_pos [
    await_immediate start_pos end_pos s;
    p
  ]

(******************************************************************************)
(*                               Temporal Loops                               *)
(******************************************************************************)

(** loop P each S
    => loop
         abort P; halt when S
       end loop *)
let loop_each start_pos end_pos p s =
  let abort_body =
    sequence start_pos end_pos
      [ p ; halt start_pos end_pos ]
  in
  let body = Ast.statement start_pos end_pos @@ Ast.Abort (abort_body, s) in
  loop start_pos end_pos body

(** every S do P end every
    => await S;
       loop P each S *)
let every start_pos end_pos s p =
  sequence start_pos end_pos [
    await start_pos end_pos s ;
    loop_each start_pos end_pos p s
  ]

(******************************************************************************)
(*                             Immediate Control                              *)
(******************************************************************************)

(** every immediate S do P end every
    => await immediate S;
       loop P each S *)
let every_immediate start_pos end_pos s p =
  sequence start_pos end_pos [
    await_immediate start_pos end_pos s;
    loop_each start_pos end_pos p s
  ]

(** abort P when immediate S
    => present S then
         nothing
       else
         abort P when S
       end present *)
let abort_immediate start_pos end_pos p s =
  let nothing = Ast.statement start_pos end_pos Ast.Nothing in
  let abort = Ast.statement start_pos end_pos (Ast.Abort (p, s)) in
  Ast.statement start_pos end_pos (Ast.Present (s, nothing, abort))

(** suspend P when immediate S
    => suspend
         present S then pause end present;
         P
       when S *)
let suspend_immediate start_pos end_pos p s =
  let pause = Ast.statement start_pos end_pos Ast.Pause in
  let nothing = Ast.statement start_pos end_pos Ast.Nothing in
  let guard =
    Ast.statement start_pos end_pos
      (Ast.Present (s, pause, nothing))
  in
  let body = sequence start_pos end_pos [guard; p] in
  Ast.statement start_pos end_pos (Ast.Suspend (body, s))

(******************************************************************************)
(*                             Weak Control                                   *)
(******************************************************************************)

let weak_abort_gen start_pos end_pos immediate p s =
  let name = fresh_trap () in
  let exit = Ast.statement start_pos end_pos (Ast.Exit name) in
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
  Ast.statement start_pos end_pos (Ast.Trap (name, body))

(** weak abort P when S
    => trap T in
         [ P; exit T ]
         ||
         [ await S; exit T ]
       end trap

    T is a fresh trap identifier. *)
let weak_abort start_pos end_pos p s =
  weak_abort_gen start_pos end_pos false p s

(** weak abort P when immediate S
    => trap T in
         [ P; exit T ]
         ||
         [ await immediate S; exit T ]
       end trap

    T is a fresh trap identifier. *)
let weak_abort_immediate start_pos end_pos p s =
  weak_abort_gen start_pos end_pos true p s

(******************************************************************************)
(*                                Handlers and Cases                          *)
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
let trap_handle start_pos end_pos name name2 p q =
  if name <> name2 then
    failwith "In trap statements with handler, signals have to match";
  let normal = fresh_trap () in
  let body =
    sequence start_pos end_pos [
      p;
      Ast.statement start_pos end_pos (Ast.Exit normal)
    ]
  in
  let inner = Ast.statement start_pos end_pos (Ast.Trap (name, body)) in
  let outer = sequence start_pos end_pos [inner; q] in
  Ast.statement start_pos end_pos (Ast.Trap (normal, outer))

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
let choose start_pos end_pos cases default =
  let default =
    Option.value ~default:(Ast.statement start_pos end_pos Ast.Nothing) default
  in
  List.fold_right
    (fun (guard, action) rest ->
       let action =
         Option.value ~default:(Ast.statement start_pos end_pos Ast.Nothing) action
       in
       Ast.statement start_pos end_pos (Ast.Present (guard, action, rest)))
    cases default

let disjunction = function
  | [] -> invalid_arg "Empty list of guards"
  | h :: t ->
    List.fold_left (fun acc g -> Ast.BOr (acc, g)) h t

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
    Ast.statement start_pos end_pos
      (Ast.Present (
          initial_guard,
          initial_statement, (* compiled immediate cases *)
          delayed_statement  (* compiled delayed and immediate cases *)
        ))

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
      Ast.statement start_pos end_pos (Ast.Exit normal)
    ]
  in
  let delayed_statement =
    sequence start_pos end_pos [
      Ast.statement start_pos end_pos
        (Ast.Abort (abort_body, all_guards));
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
      Ast.statement start_pos end_pos
        (Ast.Present (
          initial_guard,
          select initial_cases,
          delayed_statement
        ))
  in

  Ast.statement start_pos end_pos (Ast.Trap (normal, body))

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
let weak_abort_cases start_pos end_pos p cases =
  let normal = fresh_trap () in
  let exit name = Ast.statement start_pos end_pos (Ast.Exit name) in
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
  let body = Ast.statement start_pos end_pos (Ast.Trap (normal, body)) in
  List.fold_right
    (fun (name, action) body ->
       trap_handle start_pos end_pos name name body action)
    handlers
    body

(******************************************************************************)
(*                           Statements with Counted Delays                   *)
(******************************************************************************)

(** await N S
    => await S; ...; await S

    The delay is unrolled max(1, N) times. *)
let await_count start_pos end_pos n s =
  match s with
  | Ast.BTrue ->
    sequence start_pos end_pos (
      List.init (max 1 n)
        (fun _ -> Ast.statement start_pos end_pos Ast.Pause)
    )
  | _ ->
    sequence start_pos end_pos (
      List.init (max 1 n)
        (fun _ -> await start_pos end_pos s)
    )

let with_counted_cases start_pos end_pos build cases =
  let mk = Ast.statement start_pos end_pos in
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

(** await N S do P end await
    => await N S; P *)
let await_do_count start_pos end_pos n s p =
  sequence start_pos end_pos [
    await_count start_pos end_pos n s;
    p
  ]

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
let await_count_cases start_pos end_pos cases =
  with_counted_cases start_pos end_pos
    (await_cases start_pos end_pos)
    cases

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
let abort_count_cases start_pos end_pos p cases =
  with_counted_cases start_pos end_pos
    (abort_cases start_pos end_pos p)
    cases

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
let weak_abort_count_cases start_pos end_pos p cases =
  with_counted_cases start_pos end_pos
    (weak_abort_cases start_pos end_pos p)
    cases

(** loop P each N S
    => loop
         abort P; halt when N S
       end loop *)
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

(** every N S do P end every
    => await N S;
       loop P each N S *)
let every_count start_pos end_pos n s p =
  sequence start_pos end_pos [
    await_count start_pos end_pos n s;
    loop_each_count start_pos end_pos p n s
  ]

let repeat_gen start_pos end_pos positive n p =
  let n = max (if positive then 1 else 0) n in
  if n = 0 then
    Ast.statement start_pos end_pos Ast.Nothing
  else
    sequence start_pos end_pos (
      List.init n (fun _ -> p)
    )

(** repeat N times P end repeat
    => P; ...; P

    The body is unrolled max(0, N) times.
    Zero iterations are equivalent to nothing. *)
let repeat start_pos end_pos n p =
  repeat_gen start_pos end_pos false n p

(** positive repeat N times P end repeat
    => P; ...; P

    The body is unrolled max(1, N) times. *)
let positive_repeat start_pos end_pos n p =
  repeat_gen start_pos end_pos true n p
