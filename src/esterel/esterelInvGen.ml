module T = Term

type t = T.TermSet.t

let empty = T.TermSet.empty

let add invs term =
  if T.equal term T.t_true then invs
  else T.TermSet.add term invs

(* ************************************************************************** *)
(*                      Mutual Exclusion (sequence, conditional)              *)
(* ************************************************************************** *)

let add_mutex ?(guard = T.t_true) invs p q =
  if T.equal p T.t_false || T.equal q T.t_false || T.equal guard T.t_false
  then invs
  else
    let term =
      if T.equal guard T.t_true then
        T.mk_not (T.mk_and [p; q])
      else
        T.mk_not (T.mk_and [guard; p; q])
    in
    add invs term

(* ************************************************************************** *)
(*                       One-Hot Encoding (k-completion code)                 *)
(* ************************************************************************** *)

let add_at_most_one ?(guard = T.t_true) invs terms =
  let terms =
    List.filter
      (fun t -> not (T.equal t T.t_false))
      terms
  in
  let invs, _ =
    List.fold_right
      (fun term (invs, rest) ->
         let invs = add_mutex ~guard invs term rest in
         let rest =
           if T.equal rest T.t_false then term
           else T.mk_or [term; rest]
         in
         invs, rest)
      terms
      (invs, T.t_false)
  in
  invs

let add_completion ?(guard = T.t_true) invs k =
  add_at_most_one ~guard invs (Array.to_list k)

(* ************************************************************************** *)
(*                         Property Generation                                *)
(* ************************************************************************** *)

let properties invs =
  T.TermSet.elements invs
  |> List.mapi
    (fun i term ->
       Property.{
         prop_name = Printf.sprintf "$esterel_inv_%d" i;
         prop_source = Property.Candidate { source = None ; report = true };
         prop_kind = Invariant;
         prop_term = term;
         prop_status = PropUnknown;
         prop_expr = None;
       })
