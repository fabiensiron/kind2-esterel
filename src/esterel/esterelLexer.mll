{
open EsterelParser

exception Lexer_error of Lexing.position * string

let keyword = function
  | "module" -> MODULE
  | "input" -> INPUT
  | "output" -> OUTPUT
  | "tick" -> TICK
  | "nothing" -> NOTHING
  | "pause" -> PAUSE
  | "emit" -> EMIT
  | "present" -> PRESENT
  | "if" -> IF
  | "then" -> THEN
  | "else" -> ELSE
  | "case" -> CASE
  | "end" -> END
  | "loop" -> LOOP
  | "repeat" -> REPEAT
  | "positive" -> POSITIVE
  | "times" -> TIMES
  | "signal" -> SIGNAL
  | "run" -> RUN
  | "pre" -> PRE
  | "in" -> IN
  | "handle" -> HANDLE
  | "trap" -> TRAP
  | "exit" -> EXIT
  | "suspend" -> SUSPEND
  | "when" -> WHEN
  | "abort" -> ABORT
  | "await" -> AWAIT
  | "sustain" -> SUSTAIN
  | "halt" -> HALT
  | "immediate" -> IMMEDIATE
  | "each" -> EACH
  | "every" -> EVERY
  | "do" -> DO
  | "weak" -> WEAK
  | "ensures" -> ENSURES
  | "relation" -> RELATION
  | "not" -> NOT
  | "or" -> OR
  | "and" -> AND
  | "true" -> TRUE
  | "false" -> FALSE
  | "integer" -> TY_INTEGER
  | "boolean" -> TY_BOOLEAN
  | name -> IDENT name
}

let identifier = ['a'-'z' 'A'-'Z' '_'] ['a'-'z' 'A'-'Z' '0'-'9' '_']*
let space = [' ' '\t' '\r']+
let integer = [ '0'-'9' ]+

rule raw_token = parse
  | space { raw_token lexbuf }
  | integer as n {
      try INTEGER (int_of_string n) with
      | _ -> raise (Lexer_error (Lexing.lexeme_start_p lexbuf, "Integer literal error"))
    }
  | '\n' { Lexing.new_line lexbuf; raw_token lexbuf }
  | "--" [^ '\n']* { raw_token lexbuf }
  | "/*" { comment lexbuf; raw_token lexbuf }
  | "||" { PARALLEL }
  | "=>" { IMPLIES }
  | ":=" { ASSIGN }
  | "#"  { HASH }
  | "/"  { SLASH }
  | "+"  { PLUS }
  | "-"  { MINUS }
  | "="  { EQ }
  | "<>" { NEQ }
  | "<"  { LT }
  | "<=" { LE }
  | ">"  { GT }
  | ">=" { GE }
  | "?" { QUESTION }
  | ':' { COLON }
  | ';' { SEMICOLON }
  | ',' { COMMA }
  | '(' { LPAREN }
  | ')' { RPAREN }
  | '[' { LBRACKET }
  | ']' { RBRACKET }
  | identifier as name { keyword name }
  | eof { EOF }
  | _ as c {
      raise (Lexer_error (Lexing.lexeme_start_p lexbuf,
        Printf.sprintf "unexpected character %C" c))
    }

and comment = parse
  | "*/" { () }
  | "/*" { comment lexbuf; comment lexbuf }
  | '\n' { Lexing.new_line lexbuf; comment lexbuf }
  | eof {
      raise (Lexer_error (Lexing.lexeme_start_p lexbuf,
        "unterminated comment"))
    }
  | _ { comment lexbuf }

{
type located_token = {
  token : EsterelParser.token;
  start_pos : Lexing.position;
  end_pos : Lexing.position;
}

let read_token lexbuf =
  let token = raw_token lexbuf in
  {
    token;
    start_pos = Lexing.lexeme_start_p lexbuf;
    end_pos = Lexing.lexeme_end_p lexbuf;
  }

let restore_position lexbuf t =
  lexbuf.Lexing.lex_start_p <- t.start_pos;
  lexbuf.Lexing.lex_curr_p <- t.end_pos

let make_token () =
  let pending = ref None in
  let next lexbuf =
    match !pending with
    | None -> read_token lexbuf
    | Some t ->
      pending := None;
      restore_position lexbuf t;
      t
  in
  fun lexbuf ->
    let current = next lexbuf in
    let token =
      match current.token with
      | MODULE ->
          let lookahead = read_token lexbuf in
          pending := Some lookahead;
          begin match lookahead.token with
          | IDENT _ -> MODULE
          | _ -> END_MODULE
          end
      | token -> token
    in

    restore_position lexbuf current;
    token
}
