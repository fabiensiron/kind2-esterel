module T = Term

type t = {
  candidates : T.TermSet.t ;
  obligations : (string * T.t) list ;
}

let empty = {
  candidates = T.TermSet.empty ;
  obligations = [] ;
}

let add invs term =
  if T.equal term T.t_true then invs
  else {
    invs with
    candidates = T.TermSet.add term invs.candidates
  }

let add_obligation invs ~name term =
  if T.equal term T.t_true then invs
  else {
    invs with
    obligations = (name, term) :: invs.obligations
  }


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
(*                         Valued Signal Emissions                            *)
(* ************************************************************************** *)

let at_most_one ?(guard = T.t_true) terms =
  let invs = add_at_most_one ~guard empty terms in
  match T.TermSet.elements invs.candidates with
  | [] -> T.t_true
  | [term] -> term
  | terms -> T.mk_and terms

let add_emission_exclusion invs ~name conditions =
  let term = at_most_one conditions in
  let name = Printf.sprintf "$esterel_emit_excl_%s" name in
  let invs = add_obligation invs ~name term in
  invs, term

(* ************************************************************************** *)
(*                         Property Generation                                *)
(* ************************************************************************** *)

let properties invs =
  let candidates =
    T.TermSet.elements invs.candidates
    |> List.mapi
      (fun i term ->
         Property.{
           prop_name = Printf.sprintf "$esterel_inv_%d" i ;
           prop_source = Property.Candidate { source = None ; report = true } ;
           prop_kind = Invariant ;
           prop_term = term ;
           prop_status = PropUnknown ;
           prop_expr = None ;
         })
  in
  let obligations =
    List.rev invs.obligations
    |> List.map
      (fun (name, term) ->
         Property.{
           prop_name = name ;
           prop_source = PropAnnot Lib.dummy_pos ;
           prop_kind = Invariant ;
           prop_term = term ;
           prop_status = PropUnknown ;
           prop_expr = None ;
         })
  in
  candidates @ obligations
