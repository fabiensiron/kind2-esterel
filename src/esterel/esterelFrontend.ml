(* Entry point for Esterel programs. Future semantic passes can be inserted
   between parsing and EsterelTransSys.of_program without changing Kind 2. *)

let of_file ~only_parse filename =
  let program = EsterelInput.of_file filename in
  if only_parse then None
  else Some (EsterelTransSys.of_program program)
