(* The conversion boundary between Esterel and Kind 2's native symbolic
   transition systems. No semantics is implemented by this scaffold. *)

exception Not_implemented of string

let of_program (_program : EsterelAst.program) : TransSys.t SubSystem.t =
  (* TODO: Resolve module names and signals, check constructiveness,
     compile the instantaneous reaction and paused control state, then
     build Init/Trans/Properties using TransSys and SubSystem. Never
     substitute a trivially true relation for missing translation. *)
  raise (Not_implemented
    "Esterel-to-STS translation is not implemented; use --only_parse true")
