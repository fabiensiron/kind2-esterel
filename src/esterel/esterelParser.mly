%{
open EsterelAst

let mk start_pos end_pos desc = statement start_pos end_pos desc
%}

%token MODULE INPUT OUTPUT
%token NOTHING PAUSE EMIT PRESENT THEN ELSE END
%token LOOP SIGNAL IN TRAP EXIT SUSPEND WHEN ABORT
%token COLON SEMICOLON COMMA LPAREN RPAREN PARALLEL
%token <string> IDENT
%token EOF

%start <EsterelAst.program> program

%%

program:
  | modules = nonempty_list(module_decl); EOF { modules }

module_decl:
  | MODULE; name = IDENT; COLON;
    ports = list(port_decl);
    body = statement;
    END; MODULE
    { { name; ports; body; span = span $startpos $endpos } }

port_decl:
  | INPUT; names = separated_nonempty_list(COMMA, IDENT); SEMICOLON
    { { kind = Input; names } }
  | OUTPUT; names = separated_nonempty_list(COMMA, IDENT); SEMICOLON
    { { kind = Output; names } }

(* Semicolon binds more tightly than parallel composition. *)
statement:
  | branches = separated_nonempty_list(PARALLEL, sequential)
    { parallel $startpos $endpos branches }

sequential:
  | parts = separated_nonempty_list(SEMICOLON, atomic)
    { sequence $startpos $endpos parts }

atomic:
  | NOTHING
    { mk $startpos $endpos Nothing }
  | PAUSE
    { mk $startpos $endpos Pause }
  | EMIT; signal = IDENT
    { mk $startpos $endpos (Emit signal) }
  | PRESENT; signal = IDENT; THEN; yes = statement; END
    { mk $startpos $endpos
        (Present (signal, yes, mk $endpos $endpos Nothing)) }
  | PRESENT; signal = IDENT; THEN; yes = statement;
    ELSE; no = statement; END
    { mk $startpos $endpos (Present (signal, yes, no)) }
  | LOOP; body = statement; END
    { mk $startpos $endpos (Loop body) }
  | SIGNAL; names = separated_nonempty_list(COMMA, IDENT);
    IN; body = statement; END
    { mk $startpos $endpos (Signal (names, body)) }
  | TRAP; name = IDENT; IN; body = statement; END
    { mk $startpos $endpos (Trap (name, body)) }
  | EXIT; name = IDENT
    { mk $startpos $endpos (Exit name) }
  | SUSPEND; body = statement; WHEN; signal = IDENT
    { mk $startpos $endpos (Suspend (body, signal)) }
  | ABORT; body = statement; WHEN; signal = IDENT
    { mk $startpos $endpos (Abort (body, signal)) }
  | LPAREN; body = statement; RPAREN
    { body }
