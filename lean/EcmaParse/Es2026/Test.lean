import Ecma.Meta.Decide
import EcmaParse.Es2026.Parser
import Ecma.Utf16

/-!
# ES2026's parser on small programs

Each case runs in Lean's kernel, on the transcribed grammar, from the source text on (spec 011 FR14).
-/

namespace EcmaParse.Es2026.Test
open Ecma Ecma.Notation

/-- What the parser answers for a |Script|. -/
def script (src : Utf16) : Except ParseFailure ParseNode := edition.parse n%"Script" 0 false src.units

/-- Where the parser reports a syntax error; `none` when it accepts the program or stops for another
reason. -/
def refusedAt (src : Utf16) : Option Nat :=
  match script src with
  | .error (.syntaxError n) => some n
  | _ => none

mutual
/-- What `f` gives for the nodes of a tree, in document order, covers instead of the children of the
nodes that have them. -/
def collect {α : Type} (f : ParseNode → List α) : ParseNode → List α
  | .node id alt args strict start stop kids covers =>
    f (.node id alt args strict start stop kids covers) ++
      match covers with
      | [] => collectAll f kids
      | cs => collectAll f cs
  | n => f n
/-- `collect` for a list of trees. -/
def collectAll {α : Type} (f : ParseNode → List α) : List ParseNode → List α
  | [] => []
  | k :: ks => collect f k ++ collectAll f ks
end

/-- Where semicolons were inserted: the terminals without text. -/
def inserted (src : Utf16) : Option (List Nat) :=
  match script src with
  | .ok n => some <| collect (fun
      | .term s e => if Nat.beq s e then [s] else []
      | _ => []) n
  | .error _ => none

/-- Where the instances of a nonterminal are, and whether they are strict mode code. -/
def spans (nt : Name) (src : Utf16) : Option (List (Nat × Nat × Bool)) :=
  match script src with
  | .ok n => some <| collect (fun n =>
      if Nat.beq n.nonterminal nt then [(n.start, n.stop, n.strict)] else []) n
  | .error _ => none

/-- spec 015 FR1, FR10: a hashbang comment comes before the first token, for a lookahead restriction at the
start of a script too. `#!x⏎function(){};` is no |ExpressionStatement|, and the others are not
ambiguous. -/
theorem hashbang_cases :
    refusedAt u%"#!x\nfunction(){};" = some 12 ∧
    inserted u%"#!x\nfunction f(){};" = some [] ∧
    inserted u%"#!x\n{};" = some [] ∧
    inserted u%"#!x\nlet [a] = b;" = some [] := by
  decide +kernel

/-- spec 015 FR4: the examples of §12.10.2. -/
theorem asi_cases :
    refusedAt u%"{ 1 2 } 3" = some 4 ∧
    inserted u%"{ 1\n2 } 3" = some [3, 5, 9] ∧
    refusedAt u%"for (a; b\n)" = some 10 ∧
    inserted u%"a = b\n++c" = some [5, 9] := by
  decide +kernel

/-- spec 015 FR4: more examples of §12.10.2, and semicolons at the end of a do-while statement. -/
theorem asi_more_cases :
    refusedAt u%"if (a > b)\nelse c = d" = some 11 ∧
    inserted u%"a = b + c\n(d + e).print()" = some [25] ∧
    inserted u%"do x; while(y) z" = some [14, 16] := by
  decide +kernel

/-- spec 015 FR4 (§12, its note): no semicolon is inserted in front of `/` where a division can follow. After `a in b` the token `/=` is not allowed, and it is an error:
the rest is not read as a regular expression behind a semicolon. After the body of a function no division can follow. -/
theorem no_semicolon_before_a_division :
    refusedAt u%"a in b\n/=/" = some 7 ∧
    refusedAt u%"a + b\n/=/.c" = some 6 ∧
    refusedAt u%"a++\n/b/" = some 7 ∧
    inserted u%"a = b\n/c/d" = some [10] ∧
    inserted u%"a => {}\n/=/" = some [7, 11] ∧
    inserted u%"do {} while (a) /=/" = some [15, 19] := by
  decide +kernel

/-- The nonterminals of the syntactic grammar that are right-recursive, so that calls between them are tail calls (`Thread.isTail`), among
those that these texts are parsed with. -/
def tailCalls (nts : List Name) : Option (List Name) :=
  allSome (fun nt => (source.X.instId nt 0).map fun A => (nt, source.C.tail.testBit A)) nts |>.map fun ts =>
    (ts.filter (·.2)).map (·.1)

/-- spec 015 FR17, FR4: the chains of the syntactic grammar are tail calls, as those of the lexical grammar are. Without them Earley's
algorithm keeps an item for each level of a chain and goes through all of them at every token, which costs the square of the length
(`EcmaParse.Engine.Test`, `kept`). A nonterminal that is in last position of itself and can be there, directly or through others, is
one. `MemberExpression` and `VariableDeclarationList` recurse to the left, and a |Block| has a `}` after it: those are not. -/
theorem chains_are_tail_calls :
    let chains := [n%"AssignmentExpression", n%"ConditionalExpression", n%"ArrowFunction", n%"ConciseBody",
      n%"ExpressionBody", n%"ExponentiationExpression", n%"YieldExpression", n%"Statement", n%"IfStatement"]
    tailCalls chains = some chains ∧
    tailCalls [n%"MemberExpression", n%"VariableDeclarationList", n%"Block", n%"ObjectLiteral", n%"ClassBody",
      n%"LogicalORExpression", n%"VariableStatement"] = some [] := by
  decide +kernel

/-- The state after all tokens of a text, which need not be a whole script. -/
def after (src : Utf16) (P : Parser := source) : Option Work :=
  let text := decode 0 src.units
  match P.X.instId n%"Script" 0 with
  | none => none
  | some A => match P.start? A P.goals.hashbang text with
    | .ok w => go P w text
    | _ => none
where
  /-- Read on; every token has a code point. -/
  go (P : Parser) (w : Work) : List Ch → Option Work
    | [] => some w
    | _ :: f => match P.nextToken true w with
      | .ok (.fin _) => some w
      | .ok (.tok _ src m _) => match P.push w (Token.source src m.st.i) (P.tokenTerms P.toks src m.st) with
        | some (.ok w) => go P w f
        | _ => none
      | _ => none

/-- How many items there are after a text: those that wait for a nonterminal, and those that read a token. -/
def items (src : Utf16) : Option (Nat × Nat) := (after src).map fun w => (w.st.cur.wait.length, w.st.cur.scan.length)

/-- spec 015 FR17: where a statement or an expression may begin, their productions are no items: `Col.mask` stands for them. Nested blocks and
long lists of arguments take memory for every item. -/
theorem few_items_where_something_begins :
    items u%"" = some (1, 0) ∧ items u%"{" = some (2, 1) ∧ items u%"{{{{" = some (2, 1) ∧ items u%"function f(){" = some (2, 1) ∧
    items u%"var a=" = some (1, 0) ∧ items u%"f(1," = some (1, 2) ∧ items u%"[" = some (6, 1) := by
  decide +kernel

/-- A text with a chain in it, once and three times as long, and how many items there are at its end: those that wait for a nonterminal, those that
read a token, and those that are finished. -/
def chainItems (P : Parser) : List (Option (Nat × Nat × Nat) × Option (Nat × Nat × Nat)) :=
  [(u%"a=a", u%"a=a=a=a"), (u%"a=>a", u%"a=>a=>a=>a"), (u%"a?b:a", u%"a?b:a?b:a?b:a"), (u%"a**a", u%"a**a**a**a"),
    (u%"if(a);else ;", u%"if(a);else if(a);else if(a);else ;"), (u%"while(a);", u%"while(a)while(a)while(a);")].map
      fun (once, thrice) => (count once, count thrice)
where
  count (src : Utf16) := (after src P).map fun w => (w.st.cur.wait.length, w.st.cur.scan.length, w.st.cur.done.length)

/-- spec 015 FR17, FR4: where a chain ends, no level of it is left: one that is three times as long has as many items there. -/
theorem chains_have_as_many_items : (chainItems source).all fun (once, thrice) => once.isSome && decide (once = thrice) := by
  decide +kernel

/-- spec 015 FR17, spec 005 FR13: without tail calls each of these chains leaves items for every level. -/
theorem chains_without_tail_calls :
    (chainItems { source with C := { source.C with tail := 0 } }).all fun (once, thrice) =>
      once.isSome && thrice.isSome && decide (once ≠ thrice) := by
  decide +kernel

/-- The answers of the lexer to a restriction, after the digits `41` where the source goes on with `}`, `0` or nothing. -/
def after41 (L : Lexer) (k : Check) : Option (List Bool) :=
  let digits : Kid := .raw (.node 0 0 [.leaf 0 1 0x34, .leaf 1 2 0x31])
  (L.X.checks.findIdx? fun k' => decide (k' = k)).map fun c =>
    [u%"}", u%"0", u%""].map fun rest => L.check (decode 2 rest.units) c [digits]

/-- spec 015 FR17: “but only if the MV of |HexDigits| ≤ 0x10FFFF” (§12.9.6) is asked where the digits end. Asked after each of them, it costs the
square of their number, and any number of zeros can be there. -/
theorem value_is_asked_where_the_digits_end :
    after41 lexer (.onlyIf (.valueAtMost n%"HexDigits" 0x10FFFF)) = some [true, false, true] ∧
    after41 lexer (.onlyIf (.valueAbove n%"HexDigits" 0x10FFFF)) = some [false, false, false] ∧
    after41 patternLexer (.onlyIf (.valueAtMost n%"HexDigits" 0x10FFFF)) = some [true, false, true] := by
  decide +kernel

/-- spec 015 FR1, FR10: which goal symbol reads a `/` or a `}` depends on what the grammar permits there, also
after a comment. -/
theorem goal_symbol_cases :
    spans n%"RegularExpressionLiteral" u%"a = b\n/hi/g.exec(c);" = some [] ∧
    spans n%"RegularExpressionLiteral" u%"a = /hi/g / c" = some [(4, 9, false)] ∧
    spans n%"RegularExpressionLiteral" u%"a = /*/*/ /hi/; b = /*/*/ c" = some [(10, 14, false)] ∧
    spans n%"TemplateTail" u%"`a${ {} }b`" = some [(8, 11, false)] := by
  decide +kernel

/-- spec 015 FR4: a cover grammar's node is parsed again as what it has to cover. -/
theorem cover_grammar_cases :
    spans n%"ArrowFormalParameters" u%"(a, [b]) => a" = some [(0, 8, false)] ∧
    spans n%"AssignmentPattern" u%"[a, {b}] = c" = some [(0, 8, false), (4, 7, false)] ∧
    spans n%"AsyncArrowHead" u%"async (a) => a" = some [(0, 9, false)] ∧
    spans n%"CallMemberExpression" u%"async (a)" = some [(0, 9, false)] := by
  decide +kernel

/-- spec 015 FR4: “Otherwise (if the parse fails), it is an early Syntax Error” (§5.1.4). -/
theorem cover_grammar_errors :
    refusedAt u%"(a, ...b)" = some 0 ∧
    refusedAt u%"(a + 1) => a" = some 0 ∧
    refusedAt u%"[a + 1] = c" = some 0 := by
  decide +kernel

/-- spec 010 FR7, spec 015 FR1 (§15.7, `await-in-field-initializers`): the initializer of a field is in a function of its own, so
`await 1` and `yield 1` are errors there, and `await` alone is a name, also when the function around the class is async or a
generator. A computed name of the field is outside of it. ES2026's grammar says otherwise. -/
theorem await_in_a_field :
    refusedAt u%"async function f() { class A { x = await 1; } }" = some 41 ∧
    refusedAt u%"async function f() { class A { static x = await 1; } }" = some 48 ∧
    refusedAt u%"function* f() { class A { x = yield 1; } }" = some 36 ∧
    spans n%"IdentifierReference" u%"async function f() { class A { x = await; } }" = some [(35, 40, true)] ∧
    spans n%"AwaitExpression" u%"async function f() { class A { [await 1] = 2; } }" = some [(32, 39, true)] ∧
    spans n%"YieldExpression" u%"function* f() { class A { [yield] = 2; } }" = some [(27, 32, true)] := by
  kernel_decides

/-- Where the instances of each of some nonterminals are. -/
def ranges (nts : List Name) (src : Utf16) : Option (List (List (Nat × Nat))) :=
  match script src with
  | .ok n => some <| nts.map fun nt =>
      collect (fun n => if Nat.beq n.nonterminal nt then [(n.start, n.stop)] else []) n
  | .error _ => none

/-- spec 015 FR8: ranges count UTF-16 code units, two for a surrogate pair. A node ends with its last
token: the inserted semicolon, the space and the comment after it are not its text. -/
theorem range_cases :
    ranges [n%"VariableStatement", n%"BindingIdentifier", n%"StringLiteral", n%"ExpressionStatement"]
        u%"var 𝒳 = '😀' // c\nx" =
      some [[(0, 13)], [(4, 6)], [(9, 13)], [(19, 20)]] := by
  decide +kernel

/-- spec 015 FR4: the check behind `roles_ok` refuses a role that takes two alternatives with different
right-hand sides, here `( Expression[+In] , )` and `( Expression[+In] )`, for the same. -/
theorem wrong_cover_refused :
    Roles.check Ecma.Gen.Es2026.productions
      (roles.modify (fun r => { r with cover := r.cover.map fun c => { c with same :=
        [(n%"CoverParenthesizedExpressionAndArrowParameterList.2", n%"ParenthesizedExpression.1")] } })
        n%"PrimaryExpression.13") = false := by
  decide +kernel

/-- spec 015 FR13: strict mode code (§11.2.2). A Use Strict Directive makes the name and the parameters of
its function strict too. -/
theorem strict_mode_cases :
    spans n%"BindingIdentifier" u%"function f(a) { 'use strict'; } var b" =
      some [(9, 10, true), (11, 12, true), (36, 37, false)] := by
  decide +kernel

/-- spec 015 FR13: strict mode code outside of functions, and in classes. What looks like a Use Strict
Directive but has an escape or parentheses is none. -/
theorem strict_mode_more_cases :
    spans n%"IdentifierReference" u%"'a'; \"use strict\"; b" = some [(19, 20, true)] ∧
    spans n%"IdentifierReference" u%"('use strict'); b" = some [(16, 17, false)] ∧
    spans n%"IdentifierReference" u%"'use\\x20strict'; b" = some [(17, 18, false)] ∧
    spans n%"IdentifierReference" u%"class A extends b { [c]() { d } } e" =
      some [(16, 17, true), (21, 22, true), (28, 29, true), (34, 35, false)] := by
  decide +kernel

/-- spec 015 FR1, FR10: “The |SourceCharacter| immediately following a |NumericLiteral| must not be an
|IdentifierStart| or |DecimalDigit|” (§12.9.3). The number is the longest one, so `1.a` does not fall back
to `1` and `.a`. -/
theorem number_cases :
    ([u%"3in a", u%"1.a", u%"0x1g", u%"1_0n1", u%"3\\u{61}"].all fun s =>
        script s matches .error (.syntaxError _)) = true ∧
    ([u%"3 in a", u%"1..a", u%"1.0.a", u%"a?.3:1"].all fun s => script s matches .ok _) = true := by
  decide +kernel

/-- spec 015 FR14, FR15, spec 012 FR9: without Annex B, what only the annex allows is refused. -/
theorem without_annex_b_cases :
    ([u%"if (a(b)) function f() {}", u%"if (a) b; else function f() {}", u%"for (var a = 0 in b);",
      u%"<!-- a", u%"a\n--> b"].all fun s =>
        edition.parse n%"Script" 0 false s.units matches .error (.syntaxError _)) = true ∧
    ([u%"a --> b", u%"a <!-- b"].all fun s =>
        edition.parse n%"Script" 0 false s.units matches .ok _) = true := by
  decide +kernel

/-- spec 015 FR9, FR11: numeric strings are parsed by the same machinery, from their own grammar. -/
theorem numeric_string_cases :
    ([(n%"StringNumericLiteral", u%""), (n%"StringNumericLiteral", u%" 12 "), (n%"StringNumericLiteral", u%"0x1F"),
      (n%"StringNumericLiteral", u%"1e"), (n%"StringNumericLiteral", u%"1_0"),
      (n%"StrDecimalLiteral", u%"-1.5e3"), (n%"StrDecimalLiteral", u%"0x1F"),
      (n%"HexDigits", u%"1Fa"), (n%"HexDigits", u%"1G")].map fun (goal, s) =>
        edition.parse goal 0 false s.units matches .ok _) =
      [true, true, true, false, false, true, false, true, false] := by
  decide +kernel

/-- The alternatives of the nonterminals `nts` that the nodes of a pattern match, in the order of the text; `none`
when the parser refuses it, and `some [0]` when it does not say. -/
def matched (mask : Nat) (nts : List Name) (src : Utf16) : Option (List Name) :=
  match edition.parse n%"Pattern" mask false src.units with
  | .ok n => some (collect (fun n => if nts.any (Nat.beq n.nonterminal) then [n.alt] else []) n)
  | .error (.syntaxError _) => none
  | .error _ => some [0]

/-- spec 015 FR9: patterns are parsed by the same machinery, from their own grammar. Two `\u` escapes are one code
point when the second is “associated with the nearest possible `u` |HexLeadSurrogate| that would otherwise have no
corresponding `\u` |HexTrailSurrogate|” (§22.2.1). -/
theorem pattern_cases :
    matched 5 [n%"RegExpUnicodeEscapeSequence"] u%"\\ud83d\\udf12" =
      some [n%"RegExpUnicodeEscapeSequence.1"] ∧
    matched 5 [n%"RegExpUnicodeEscapeSequence"] u%"\\ud83d\\ud83d\\udf12\\udf12" =
      some [n%"RegExpUnicodeEscapeSequence.2", n%"RegExpUnicodeEscapeSequence.1",
        n%"RegExpUnicodeEscapeSequence.3"] ∧
    matched 4 [n%"Term"] u%"^(a|b)*$" =
      some [n%"Term.1", n%"Term.3", n%"Term.2", n%"Term.2", n%"Term.1"] ∧
    matched 5 [n%"Term"] u%"a**" = none ∧ matched 5 [n%"Term"] u%"]" = none ∧
    matched 5 [n%"Term"] u%"a{,1}" = none ∧ matched 7 [n%"ClassUnion"] u%"[a--b" = none := by
  decide +kernel

end EcmaParse.Es2026.Test
