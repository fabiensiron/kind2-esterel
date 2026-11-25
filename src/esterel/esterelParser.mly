%{
open EsterelAst

let mk start_pos end_pos desc = statement start_pos end_pos desc
%}

%token MODULE INPUT OUTPUT
%token NOTHING PAUSE EMIT PRESENT THEN ELSE END AWAIT HALT SUSTAIN
%token IMMEDIATE EACH EVERY DO WEAK TICK
%token LOOP SIGNAL IN TRAP EXIT SUSPEND WHEN ABORT CASE
%token COLON SEMICOLON COMMA LPAREN RPAREN PARALLEL LBRACKET RBRACKET
%token ENSURES NOT AND OR
%token <string> IDENT
%token EOF

%start <EsterelAst.program> program

%%

program:
  | modules = nonempty_list(module_decl); EOF { modules }

module_decl:
  | MODULE; name = IDENT; COLON;
    ports = list(port_decl);
    properties = list(property_decl);
    body = statement;
    END; MODULE
    { { name; ports; properties ; body ; span = span $startpos $endpos } }

property_decl:
  | ENSURES; name = IDENT; COLON;
    expr = bool_expr;
    SEMICOLON
    { { name; expr; span = span $startpos $endpos; } }

port_decl:
  | INPUT; names = separated_nonempty_list(COMMA, IDENT); SEMICOLON
    { { kind = Input; names } }
  | OUTPUT; names = separated_nonempty_list(COMMA, IDENT); SEMICOLON
    { { kind = Output; names } }

bool_expr:
  | e = bool_or { e }

bool_or:
  | lhs = bool_or; OR; rhs = bool_and { BOr (lhs, rhs) }
  | e = bool_and { e }

bool_and:
  | lhs = bool_and; AND; rhs = bool_unary { BAnd (lhs, rhs) }
  | e = bool_unary { e }

bool_unary:
  | TICK { BTrue }
  | NOT; e = bool_unary { BNot e }
  | LPAREN; e = bool_expr; RPAREN { e }
  | name = IDENT { BSignal name }

signal_expr:
  | TICK { BTrue }
  | name = IDENT { BSignal name }
  | LBRACKET; e = bool_expr; RBRACKET { e }

case_action:
  | DO; body = statement { body }

present_case:
  | CASE; guard = signal_expr; action = option(case_action)
    { (guard, action) }

present_else:
  | ELSE; body = statement { body }

await_case:
  | CASE; signal = signal_expr; action = option(case_action)
    { { immediate = false; guard = signal; action} }
  | CASE; IMMEDIATE; signal = signal_expr; action = option(case_action)
    { { immediate = true; guard = signal; action} }

(* Semicolon binds more tightly than parallel composition. *)
statement:
  | branches = separated_nonempty_list(PARALLEL, sequential)
    { parallel $startpos $endpos branches }

sequential:
  | parts = separated_nonempty_list(SEMICOLON, atomic)
    { sequence $startpos $endpos parts }

atomic:
  (* Basic statements *)
  | NOTHING
    { mk $startpos $endpos Nothing }
  | PAUSE
    { mk $startpos $endpos Pause }
  | HALT
    { halt $startpos $endpos }
  | EMIT; signal = IDENT
    { mk $startpos $endpos (Emit signal) }
  | SUSTAIN; signal = IDENT
    { sustain $startpos $endpos signal }

  (* Await statements *)
  | AWAIT; signal = signal_expr
    { await $startpos $endpos signal }
  | AWAIT; IMMEDIATE; signal = signal_expr
    { await_immediate $startpos $endpos signal }
  | AWAIT; signal = signal_expr; DO; body = statement; END
    { await_do $startpos $endpos signal body }
  | AWAIT; IMMEDIATE; signal = signal_expr; DO; body = statement; END
    { await_immediate_do $startpos $endpos signal body }
  | AWAIT; cases = nonempty_list(await_case); END
    { await_cases $startpos $endpos cases }

  (* Present statements *)
  | PRESENT; signal = signal_expr; THEN; yes = statement; END
    { mk $startpos $endpos
        (Present (signal, yes, mk $endpos $endpos Nothing)) }
  | PRESENT; signal = signal_expr; ELSE; no = statement; END
    { mk $startpos $endpos
        (Present (signal, mk $endpos $endpos Nothing, no)) }
  | PRESENT; signal = signal_expr; THEN; yes = statement;
    ELSE; no = statement; END
    { mk $startpos $endpos (Present (signal, yes, no)) }
  | PRESENT; cases = nonempty_list(present_case);
    default = option(present_else); END
    { choose $startpos $endpos cases default }

  (* Loop statements *)
  | LOOP; body = statement; END
    { loop $startpos $endpos body }
  | LOOP; body = statement; EACH; signal = signal_expr
    { loop_each $startpos $endpos body signal }
  | EVERY; signal = signal_expr; DO; body=statement; END
    { every $startpos $endpos signal body }
  | EVERY; IMMEDIATE; signal = signal_expr; DO; body=statement; END
    { every_immediate $startpos $endpos signal body }

  (* Declaration statements *)
  | SIGNAL; names = separated_nonempty_list(COMMA, IDENT);
    IN; body = statement; END
    { mk $startpos $endpos (Signal (names, body)) }

  (* Traps statements *)
  | TRAP; name = IDENT; IN; body = statement; END
    { mk $startpos $endpos (Trap (name, body)) }
  | EXIT; name = IDENT
    { mk $startpos $endpos (Exit name) }

  (* Suspension statements *)
  | WEAK; SUSPEND; body = statement; WHEN; signal_expr
    { unsupported_feature "weak suspend" $startpos $endpos }
  | WEAK; SUSPEND; body = statement; WHEN; IMMEDIATE; signal_expr
    { unsupported_feature "weak immediate suspend" $startpos $endpos }
  | SUSPEND; body = statement; WHEN; signal = signal_expr
    { mk $startpos $endpos (Suspend (body, signal)) }
  | SUSPEND; body = statement; WHEN; IMMEDIATE; signal = signal_expr
    { suspend_immediate $startpos $endpos body signal }

  (* Abortion statements *)
  | WEAK; ABORT; body = statement; WHEN; signal_expr
    { unsupported_feature "weak abort" $startpos $endpos }
  | WEAK; ABORT; body = statement; WHEN; IMMEDIATE; signal_expr
    { unsupported_feature "weak immediate abort" $startpos $endpos }
  | ABORT; body = statement; WHEN; signal = signal_expr
    { mk $startpos $endpos (Abort (body, signal)) }
  | ABORT; body = statement; WHEN; IMMEDIATE; signal = signal_expr
    { abort_immediate $startpos $endpos body signal }

  (* Misc *)
  | LPAREN; body = statement; RPAREN
    { body }
  | LBRACKET; body = statement; RBRACKET
    { body }
