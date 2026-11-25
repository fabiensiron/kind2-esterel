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
  | "then" -> THEN
  | "else" -> ELSE
  | "case" -> CASE
  | "end" -> END
  | "loop" -> LOOP
  | "signal" -> SIGNAL
  | "in" -> IN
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
  | "not" -> NOT
  | "or" -> OR
  | "and" -> AND
  | name -> IDENT name
}

let identifier = ['a'-'z' 'A'-'Z' '_'] ['a'-'z' 'A'-'Z' '0'-'9' '_']*
let space = [' ' '\t' '\r']+

rule token = parse
  | space { token lexbuf }
  | '\n' { Lexing.new_line lexbuf; token lexbuf }
  | "--" [^ '\n']* { token lexbuf }
  | "/*" { comment lexbuf; token lexbuf }
  | "||" { PARALLEL }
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
