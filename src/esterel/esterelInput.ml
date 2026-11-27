(* Esterel source parsing. The AST is intentionally syntactic for now. *)

exception Error of Lexing.position * string

let parse_lexbuf lexbuf =
  try EsterelParser.program (EsterelLexer.make_token ()) lexbuf with
  | EsterelLexer.Lexer_error (pos, message) -> raise (Error (pos, message))
  | EsterelParser.Error ->
    raise (Error (Lexing.lexeme_start_p lexbuf, "syntax error"))
  | EsterelAst.Unsupported_feature (feature, loc) ->
    Format.eprintf "Statement %s is unsupported" feature;
    raise (Error (Lexing.lexeme_start_p lexbuf, "unsupported feature"))

let of_channel ?(filename = "") channel =
  let lexbuf = Lexing.from_channel channel in
  lexbuf.lex_curr_p <- { lexbuf.lex_curr_p with pos_fname = filename };
  parse_lexbuf lexbuf

let of_file filename =
  if filename = "" then of_channel ~filename:"<stdin>" stdin
  else
    let channel = open_in filename in
    Fun.protect ~finally:(fun () -> close_in channel)
      (fun () -> of_channel ~filename channel)

let format_error (pos, message) =
  Printf.sprintf "%s:%d:%d: %s"
    pos.Lexing.pos_fname pos.Lexing.pos_lnum
    (pos.Lexing.pos_cnum - pos.Lexing.pos_bol + 1) message
