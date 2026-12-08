%{
open EsterelAst
open EsterelDesugar

let mk start_pos end_pos desc = statement start_pos end_pos desc
%}

%token MODULE END_MODULE INPUT OUTPUT RELATION
%token REPEAT POSITIVE TIMES
%token NOTHING PAUSE EMIT PRESENT THEN ELSE END AWAIT HALT SUSTAIN
%token IMMEDIATE EACH EVERY DO WEAK TICK HASH IMPLIES SLASH
%token LOOP SIGNAL IN TRAP EXIT SUSPEND WHEN ABORT CASE RUN HANDLE
%token COLON SEMICOLON COMMA LPAREN RPAREN PARALLEL LBRACKET RBRACKET
%token ENSURES NOT AND OR PRE
%token IF ASSIGN
%token TY_INTEGER TY_BOOLEAN
%token TRUE FALSE
%token QUESTION
%token PLUS MINUS
%token EQ NEQ LT LE GT GE
%token <string> IDENT
%token <int> INTEGER
%token EOF

%start <EsterelAst.program> program

%%
(* utils *)
%inline separated_or_terminated_nonempty_list(sep, X):
  | xs = separated_nonempty_list(sep, X) { xs }
  | xs = nonempty_list(terminated(X, sep)) { xs }

(* main rule *)
program:
  | modules = nonempty_list(module_decl); EOF { modules }

module_decl:
  | MODULE; name = IDENT; COLON;
    ports = list(port_decl);
    relations = list(relation_decl); (* TODO: allow unordered module interface components *)
    properties = list(property_decl);
    body = statement;
    END; option(END_MODULE)
    {
      {
        name; ports;
        relations = List.concat relations;
        properties ;
        body ;
        span = span $startpos $endpos
      }
    }

relation_decl:
  | RELATION; relations = separated_nonempty_list(COMMA, relation); SEMICOLON
    { relations }

relation:
  | lhs = IDENT; IMPLIES; rhs = IDENT
    { { expr = RImplication (lhs, rhs) ; span = span $startpos $endpos } }
  | first = IDENT; HASH; rest = separated_nonempty_list(HASH, IDENT)
    { { expr = RExclusion (first :: rest) ; span = span $startpos $endpos } }

property_decl:
  | ENSURES; name = IDENT; COLON;
    expr = bool_expr;
    SEMICOLON
    { { name; expr; span = span $startpos $endpos; } }
  | ENSURES; name = IDENT; COLON;
    LBRACKET; expr = data_expr; RBRACKET;
    SEMICOLON
    { { name; expr = BData expr; span = span $startpos $endpos } }

data_type:
  | TY_INTEGER { TInt }
  | TY_BOOLEAN { TBool }

data_expr:
  | e = data_or { e }

data_or:
  | lhs = data_or; OR; rhs = data_and { EBinary (Or, lhs, rhs) }
  | e = data_and { e }

data_and:
  | lhs = data_and; AND; rhs = data_cmp { EBinary (And, lhs, rhs) }
  | e = data_cmp { e }

data_cmp:
  | lhs = data_add; op = comparison_op; rhs = data_add { EBinary (op, lhs, rhs) }
  | e = data_add { e }

%inline comparison_op:
  | EQ  { Eq }
  | NEQ { Neq }
  | LT  { Lt }
  | LE  { Le }
  | GT  { Gt }
  | GE  { Ge }

data_add:
  | lhs = data_add; PLUS; rhs = data_unary { EBinary (Add, lhs, rhs) }
  | lhs = data_add; MINUS; rhs = data_unary { EBinary (Sub, lhs, rhs) }
  | e = data_unary { e }

data_unary:
  | MINUS; e = data_unary { EUnary (Neg, e) }
  | NOT; e = data_unary { EUnary (Not, e) }
  | e = data_atom { e }

data_atom:
  | n = INTEGER { EInt n }
  | TRUE { EBool true }
  | FALSE { EBool false }
  | QUESTION; name = IDENT { EValue name }
  | LPAREN; e = data_expr; RPAREN { e }

signal_decl:
  | name = IDENT { { name ; kind = Pure ; init = None } }
  | name = IDENT; COLON; ty = data_type { { name ; kind = Valued ty ; init = None } }
  | name = IDENT; ASSIGN; e = data_expr; COLON; ty = data_type
  { { name ; kind = Valued ty ; init = Some e } }

port_decl:
  | INPUT; signals = separated_nonempty_list(COMMA, signal_decl); SEMICOLON
    { { kind = Input; signals } }
  | OUTPUT; signals = separated_nonempty_list(COMMA, signal_decl); SEMICOLON
    { { kind = Output; signals } }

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
  | PRE; LPAREN; e = bool_expr; RPAREN { BPre e }
  | name = IDENT { BSignal name }

signal_expr:
  | e = bool_expr { e }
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
    { { immediate = false; count = 1;  guard = signal; action} }
  | CASE; n = INTEGER; signal = signal_expr; action = option(case_action)
    { { immediate = false; count = n;  guard = signal; action} }
  | CASE; IMMEDIATE; signal = signal_expr; action = option(case_action)
    { { immediate = true; count = 1; guard = signal; action} }

abort_case:
  | CASE; signal = signal_expr; action = option(case_action)
    { { immediate = false; count = 1; guard = signal; action} }
  | CASE; n = INTEGER; signal = signal_expr; action = option(case_action)
    { { immediate = false; count = n;  guard = signal; action} }
  | CASE; IMMEDIATE; signal = signal_expr; action = option(case_action)
    { { immediate = true; count = 1; guard = signal; action} }

signal_renaming:
  | actual = IDENT; SLASH; formal = IDENT { (formal, actual) }

renaming_group:
  | SIGNAL; rs = separated_nonempty_list(COMMA, signal_renaming) { rs }

renamings:
  | LBRACKET; groups = separated_nonempty_list(SEMICOLON, renaming_group); RBRACKET
    { List.concat groups }

(* Semicolon binds more tightly than parallel composition. *)
statement:
  | branches = separated_nonempty_list(PARALLEL, sequential)
    { parallel $startpos $endpos branches }

sequential:
  | parts = separated_or_terminated_nonempty_list(SEMICOLON, atomic)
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

  (* Data statements *)
  | EMIT; name = IDENT; LPAREN; e = data_expr; RPAREN
    { mk $startpos $endpos (EmitValue (name, e)) }
  | IF; e = data_expr; THEN; yes = statement; END; option(IF)
    { mk $startpos $endpos (If (e, yes, mk $endpos $endpos Nothing)) }
  |  IF; e = data_expr; THEN; yes = statement; ELSE; no = statement; END; option(IF)
    { mk $startpos $endpos (If (e, yes, no)) }

  (* Await statements *)
  | AWAIT; signal = signal_expr
    { await $startpos $endpos signal }
  | AWAIT; IMMEDIATE; signal = signal_expr
    { await_immediate $startpos $endpos signal }
  | AWAIT; n = INTEGER; signal = signal_expr
    { await_count $startpos $endpos n signal }
  | AWAIT; signal = signal_expr; DO; body = statement; END; option(AWAIT)
    { await_do $startpos $endpos signal body }
  | AWAIT; n = INTEGER; signal = signal_expr; DO; body = statement; END; option(AWAIT)
    { await_do_count $startpos $endpos n signal body }
  | AWAIT; IMMEDIATE; signal = signal_expr; DO; body = statement; END; option(AWAIT)
    { await_immediate_do $startpos $endpos signal body }
  | AWAIT; cases = nonempty_list(await_case); END; option(AWAIT)
    { await_count_cases $startpos $endpos cases }

  (* Present statements *)
  | PRESENT; signal = signal_expr; END; option(PRESENT) { mk $startpos $endpos Nothing }
  | PRESENT; signal = signal_expr; THEN; yes = statement; END; option(PRESENT)
    { mk $startpos $endpos
        (Present (signal, yes, mk $endpos $endpos Nothing)) }
  | PRESENT; signal = signal_expr; ELSE; no = statement; END; option(PRESENT)
    { mk $startpos $endpos
        (Present (signal, mk $endpos $endpos Nothing, no)) }
  | PRESENT; signal = signal_expr; THEN; yes = statement;
    ELSE; no = statement; END; option(PRESENT)
    { mk $startpos $endpos (Present (signal, yes, no)) }
  | PRESENT; cases = nonempty_list(present_case);
    default = option(present_else); END; option(PRESENT)
    { choose $startpos $endpos cases default }

  (* Loop statements *)
  | LOOP; body = statement; END; option(LOOP)
    { loop $startpos $endpos body }
  | LOOP; body = statement; EACH; signal = signal_expr; option(LOOP)
    { loop_each $startpos $endpos body signal }
  | LOOP; body = statement; EACH; n = INTEGER; signal = signal_expr; option(LOOP)
    { loop_each_count $startpos $endpos body n signal }
  | EVERY; signal = signal_expr; DO; body=statement; END; option(EVERY)
    { every $startpos $endpos signal body }
  | EVERY; IMMEDIATE; signal = signal_expr; DO; body=statement; END; option(EVERY)
    { every_immediate $startpos $endpos signal body }
  | EVERY; n = INTEGER; signal = signal_expr;
    DO; body = statement; END; option(EVERY)
    { every_count $startpos $endpos n signal body }
  | REPEAT; n = INTEGER; TIMES;
    body = statement; END; option(REPEAT)
    { repeat $startpos $endpos n body }
  | POSITIVE; REPEAT; n = INTEGER; TIMES;
    body = statement; END; option(REPEAT)
    { positive_repeat $startpos $endpos n body }

  (* Declaration statements *)
  | SIGNAL; names = separated_nonempty_list(COMMA, IDENT);
    IN; body = statement; END; option(SIGNAL)
    { mk $startpos $endpos (Signal (names, body)) }

  (* Traps statements *)
  | TRAP; name = IDENT; IN; body = statement; END; option(TRAP)
    { mk $startpos $endpos (Trap (name, body)) }
  | TRAP; name = IDENT; IN; body = statement;
    HANDLE; name2 = IDENT; DO; handler_body = statement; END; option(TRAP)
    { trap_handle $startpos $endpos name name2 body handler_body }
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
  | WEAK; ABORT; body = statement; WHEN; signal = signal_expr
    { weak_abort $startpos $endpos body signal }
  | WEAK; ABORT; body = statement; WHEN; IMMEDIATE; signal = signal_expr
    { weak_abort_immediate $startpos $endpos body signal }
  | WEAK; ABORT; body = statement; WHEN; n = INTEGER; signal = signal_expr
    {
      weak_abort_count_cases $startpos $endpos body
        [{ immediate = false ; count = n; guard = signal; action = None}]
    }
  | WEAK; ABORT; body = statement; WHEN; signal = signal_expr; DO;
    handler_body = statement; END; option(ABORT)
    {
      weak_abort_cases $startpos $endpos body
        [{ immediate = false ; count = 1 ;  guard = signal ; action = Some handler_body }]
    }
  | WEAK; ABORT; body = statement; WHEN; n = INTEGER; signal = signal_expr; DO;
    handler_body = statement; END; option(ABORT)
    {
      weak_abort_count_cases $startpos $endpos body
        [{ immediate = false ; count = n ;  guard = signal ; action = Some handler_body }]
    }
  | WEAK; ABORT; body = statement; WHEN; IMMEDIATE; signal = signal_expr; DO;
    handler_body = statement; END; option(ABORT)
    {
      weak_abort_cases $startpos $endpos body
        [{ immediate = true ; count = 1 ; guard = signal ; action = Some handler_body }]
    }
  | WEAK; ABORT; body = statement; WHEN; cases = nonempty_list(abort_case);
    END; option(ABORT);
    { weak_abort_count_cases $startpos $endpos body cases }
  | ABORT; body = statement; WHEN; signal = signal_expr
    { mk $startpos $endpos (Abort (body, signal)) }
  | ABORT; body = statement; WHEN; n = INTEGER; signal = signal_expr
    {
      abort_count_cases $startpos $endpos body
        [{ immediate = false ; count = n; guard = signal; action = None}]
    }
  | ABORT; body = statement; WHEN; IMMEDIATE; signal = signal_expr
    { abort_immediate $startpos $endpos body signal }
  | ABORT; body = statement; WHEN; signal = signal_expr; DO;
    handler_body = statement; END; option(ABORT)
    {
      abort_cases $startpos $endpos body
        [{ immediate = false ; count = 1 ; guard = signal ; action = Some handler_body }]
    }
  | ABORT; body = statement; WHEN; n = INTEGER; signal = signal_expr; DO;
    handler_body = statement; END; option(ABORT)
    {
      abort_count_cases $startpos $endpos body
        [{ immediate = false ; count = n ; guard = signal ; action = Some handler_body }]
    }
  | ABORT; body = statement; WHEN; IMMEDIATE; signal = signal_expr; DO;
    handler_body = statement; END; option(ABORT)
    {
      abort_cases $startpos $endpos body
        [{ immediate = true ; count = 1 ; guard = signal ; action = Some handler_body }]
    }
  | ABORT; body = statement; WHEN; cases = nonempty_list(abort_case);
    END; option(ABORT);
    { abort_count_cases $startpos $endpos body cases }

  (* Module run *)
  | RUN; name = IDENT; renamings = loption(renamings)
    { mk $startpos $endpos (Run { instance = None ; name ; renamings}) }
  | RUN; inst = IDENT; SLASH; name = IDENT; renamings = loption(renamings)
    { mk $startpos $endpos (Run { instance = Some inst ; name ; renamings }) }

  (* Misc *)
  | LPAREN; body = statement; RPAREN
    { body }
  | LBRACKET; body = statement; RBRACKET
    { body }
