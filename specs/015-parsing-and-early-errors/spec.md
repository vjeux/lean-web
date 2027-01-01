**ID**: `015-parsing-and-early-errors` · **Created**: 2026-12-28 · **Status**: Draft · **Decider**: vjeux · **Owner**: parser · **Builds on**: spec 010, spec 011

# Parsing and early errors

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

The semantics takes source text (spec 001 FR8), so parsing is part of it: a program means what the ECMA-262 grammar says its text means, not what a front end's parser thinks. This spec is the Lean parser over the transcribed grammar (spec 010), the static semantics and early errors that decide whether a program runs at all, and the way a fast external parser can help without being trusted. It names every grammar, every place that a text is parsed, every rule that refuses a program before it runs, every limit of the parser, and what each engine does differently, so that what is missing can be seen.

Section numbers are those of ES2026, and counts are those of its published text and of the pinned test262 of Dec 28 2026.

## Terms

- **Goal symbol**: the nonterminal that a text has to be an instance of. A *lexical* goal symbol says which input elements can come next (clause 12).
- **Input element**: a token, a comment, white space or a line terminator (clause 12).
- **Parse Node**: the spec's parse tree node (§5.1.4), with its production and its children.
- **Derivation**: a tree of productions from the goal symbol to the text. An *ambiguous* text has two.
- **Cover grammar**: a production parsed one way and reparsed as another (§5.1.4), listed under FR4.
- **Restricted production**: one with `[no LineTerminator here]` that §12.10.1 lists.
- **Early error**: an error that is found before any of the program runs (clause 17).
- **Annex B**: what web browsers add to the grammar (§B.1, §B.3). It is on in every profile but `strict-spec` (spec 012 FR9).
- **Parse certificate**: a Parse Node tree given with the source, which Lean checks derives the source (FR6).

## The grammars

| Grammar | Clauses | Productions | Its terminals | Parsed as |
|---|---|---|---|---|
| lexical | §11.1, §12 to §12.9.6 | 105 | code points | the input elements of source text, with five goal symbols: `InputElementDiv`, `InputElementRegExp`, `InputElementRegExpOrTemplateTail`, `InputElementTemplateTail`, `InputElementHashbangOrRegExp` |
| syntactic | §13 to §16 | 196 | tokens | `Script`, `Module`, and the parts of functions made from strings (FR11) |
| patterns | §22.2.1 | 59 | code points; code units without the flags `u` and `v` | `Pattern`, with `UnicodeMode`, `UnicodeSetsMode` and `NamedCaptureGroups` |
| numeric strings | §7.1.4.1, §7.1.14.1 | 8 | code points | `StringNumericLiteral`, `StringIntegerLiteral`; and `StrDecimalLiteral` and `HexDigits` on their own (FR11) |
| offsets of time zones | §21.4.1.33 | 8 | code points | `UTCOffset` |
| text of built-in functions | §20.2.3.5 | 2 | tokens | never as a whole: `toString` makes a text of this form, and asks whether a name can stand in it as a `PropertyName` (FR11, spec 012 FR8) |
| comments of HTML | §B.1.1 | 14 | code points | in the place of the same nonterminals of §12.4, for scripts only |
| patterns of the web | §B.1.2 | 13 | code points or code units | in the place of the same nonterminals of §22.2.1, and more alternatives |
| statements of the web | §B.3.3, §B.3.5 | 2 | tokens | more alternatives of `IfStatement` and `ForInOfStatement`, for code that is not strict |
| JSON | ECMA-404, third edition | 25 | code points | `JSONText` |

These are all 407 productions of ES2026 outside of the examples of clause 5, and all of ECMA-404. Annex A repeats productions and adds none.

Two formats that algorithms read are no grammars: the numbers of `parseInt` (§19.2.5) are read by its steps, and the dates of `Date.parse` (§21.4.1.32) by spec 012.

## Requirements

- **FR1 — Every grammar from its standard's text.** The parser MUST read every grammar above from generated data: those of ES2026 from the transcription (spec 010 FR4), and that of JSON from ECMA-404's own source, which `gen` reads. No production MAY be written by hand. Every construct of §5.1.5 MUST have its meaning: grammatical parameters (`[Yield]`, `[Await]`, `[In]`, `[Return]`, `[Default]`, `[Tagged]`, `[Sep]`, `[UnicodeMode]`, `[UnicodeSetsMode]`, `[NamedCaptureGroups]`) with `+`, `~` and `?`, and as guards of alternatives; optional symbols; `one of`; `[empty]`; the lookahead restrictions `=`, `≠`, `∈` and `∉` for code points, tokens, sequences of them and nonterminals; `[no LineTerminator here]`; `but not`; `but only if`, with its conditions on the value of digits and on the number of groups; and the descriptive phrases, which are sets of code points. Where the text makes a grammar unambiguous by the order of its alternatives (§22.2.1, §B.1.2), the parser MUST follow that order.
- **FR2 — Soundness theorem.** `theorem Parse.sound` MUST state that every Parse Node the parser returns derives exactly the input under the grammar, with the right goal symbols at each token and semicolons inserted only as FR4 says. `theorem Parse.nodes_sound` MUST state that the covered nodes, the blocks of §B.3.3 and strict mode code in it are those of the text. `theorem Parse.refuses` and `theorem Parse.nodes_refused` MUST state that a text that is reported as a syntax error has no such tree. The parsers of the other texts MUST have the same theorems (FR9). `theorem Parse.earlyErrors_checked` MUST state that for a Parse Node that ParseText returns, every early error rule of every production in it was asked and none applied.
- **FR3 — Completeness and unambiguity.** `theorem Parse.complete` MUST state that if the input has a derivation that the spec's disambiguation rules select, the parser returns it or stops with `ambiguous`, which it MUST only say when a nonterminal has two derivations over the same text; for a source of less than 2⁶² code points there is no other outcome (FR17). A theorem MUST say when the parser answers `ambiguous`, for one that always does would satisfy the others. Together with FR2 the parser is a function of the spec's grammar. No theorem says that the grammar of ES2026 has no ambiguous text; until one does, no suite and no comparison (FR7) MAY end in `ambiguous`.
- **FR4 — Automatic semicolon insertion and cover grammars.** Both MUST be handled as the text states them, from the grammar data and by one procedure for each, with no special case for a construct.
  - A semicolon MUST be inserted exactly where §12.10.1 says: in front of a token that no production allows there, when a line terminator stands before it, or it is `}`, or the token before is `)` and the semicolon would end a `do`-`while` statement; at the end of the input, when the text is no instance of its goal symbol without it; and in front of a restricted token that a line terminator stands before. The restricted productions are the 15 that §12.10.1 lists: postfix `++` and `--`; `continue`, `break`, `return` and `throw`; `yield`; the arrow of both kinds of arrow functions; and `async` in each of its declarations, expressions and methods. None MUST be inserted that would be an empty statement or one of the two in the header of a `for` statement, and none at a line terminator in front of `/` where the grammar allows `/` or `/=`, as the note of §12 says it: `a in b⏎/=/` is an error (docs/spec-issues/semicolon-before-division-assignment.md).
  - A node of a covering production MUST be parsed again as what it covers, with the same tokens, and when that fails it is an early error (§5.1.4). The early error rules apply to both parses, but for two rules of an object literal, which do not apply to the first one (§13.2.5.1). These are all the places:

    | What is parsed first | What it covers | Where |
    |---|---|---|
    | `CoverParenthesizedExpressionAndArrowParameterList` | `ParenthesizedExpression` | a primary expression (§13.2.9.1) |
    | `CoverParenthesizedExpressionAndArrowParameterList` | `ArrowFormalParameters` | the parameters of an arrow function (§15.3.1) |
    | `CoverCallExpressionAndAsyncArrowHead` | `CallMemberExpression` | a call (§13.3.6.1) |
    | `CoverCallExpressionAndAsyncArrowHead` | `AsyncArrowHead` | the head of an async arrow function (§15.9.1) |
    | `LeftHandSideExpression` that is an `ObjectLiteral` or an `ArrayLiteral` | `AssignmentPattern` | the target of `=` (§13.15.1), the head of `for`-`in`, `for`-`of` and `for`-`await`-`of` (§14.7.5.1), and inside of another pattern (§13.15.5.1) |

    `{ a = 1 }` (`CoverInitializedName`) is an early error wherever it is not covered by a pattern (§13.2.5.1).
- **FR5 — Early errors.** Every rule of the 41 clauses called “Static Semantics: Early Errors” MUST be applied from the transcription, to every node of its production, by the machine: 213 rules in the text, of which 209 are transcribed as rules of their own, and 4 say that the rules of `UniqueFormalParameters` apply. A program with an early error MUST produce the error the spec names, a *SyntaxError*, at the phase it names (FR12).

    | Clause | Of what | Rules | Clause | Of what | Rules |
    |---|---|---|---|---|---|
    | §12.7.1.1 | escapes in names | 2 | §14.11.1 | `with` | 2 |
    | §12.9.3.1 | octal numbers | 1 | §14.12.1 | `switch` | 2 |
    | §12.9.4.1 | octal escapes in strings | 1 | §14.13.1 | labels | 1 |
    | §13.1.1 | identifiers | 10 | §14.15.1 | `try` | 3 |
    | §13.2.5.1 | object literals | 4 | §15.1.1 | parameters | 2 |
    | §13.2.7.1 | regular expression literals | 1 | §15.2.1 | functions | 13 |
    | §13.2.8.1 | templates | 5 | §15.3.1 | arrow functions | 5 |
    | §13.2.9.1 | parentheses | 1 | §15.4.1 | methods | 5 |
    | §13.3.1.1 | optional chains, `import.meta` | 2 | §15.5.1 | generators | 13 |
    | §13.4.1 | `++` and `--` | 2 | §15.6.1 | async generators | 15 |
    | §13.5.1.1 | `delete` | 2 | §15.7.1 | classes | 20 |
    | §13.15.1 | assignment | 4 | §15.8.1 | async functions | 13 |
    | §13.15.5.1 | patterns of an assignment | 4 | §15.9.1 | async arrow functions | 6 |
    | §14.2.1 | blocks | 2 | §16.1.1 | scripts | 8 |
    | §14.3.1.1 | `let` and `const` | 3 | §16.2.1.1 | modules | 11 |
    | §14.6.1 | `if` | 3 | §16.2.2.1 | imports | 2 |
    | §14.7.2.1 | `do`-`while` | 1 | §16.2.3.1 | exports | 2 |
    | §14.7.3.1 | `while` | 1 | §22.2.1.1 | patterns | 26 |
    | §14.7.4.1 | `for` | 2 | §B.1.2.1 | patterns of the web | 5 |
    | §14.7.5.1 | `for`-`in`, `for`-`of` | 6 | | | |
    | §14.8.1 | `continue` | 1 | | | |
    | §14.9.1 | `break` | 1 | | | |

    The rules ask syntax-directed operations of the text (Contains, BoundNames, LexicallyDeclaredNames, VarDeclaredNames, ContainsUndefinedBreakTarget, AssignmentTargetType, AllPrivateIdentifiersValid and others), which are transcribed and run too (spec 010 FR5). Where the text has no rule for something that it says there is one for, the correction is one of spec 010 FR7, in DIFFERENCES.md.
- **FR6 — Parse certificates.** The front end (spec 040) MAY send, with each module's source, a Parse Node tree produced by a fast external parser. Lean MUST check that the tree derives the source and passes the early error rules before using it (`theorem Parse.check_sound`); a tree that fails the check MUST be ignored and the source parsed by the Lean parser. A certificate never changes a result, only time. So the check MUST also see what makes the tree the only one: that each token is the longest one, read with the lexical goal symbol that the grammar asks for there, that each inserted semicolon stands where FR4 allows one and not where the text could go on without it, and that covered nodes are those of FR4. Where the Lean parser would stop with `ambiguous`, a certificate MUST NOT hide it.
- **FR7 — Testing against engines.** Beyond test262's syntax tests, `cargo xtask differential node --parse` (and `spidermonkey`, `javascriptcore`) MUST compare acceptance and rejection, and the kind of the error when it is no *SyntaxError*, between the Lean parser, with each engine's profile, and V8, SpiderMonkey and JavaScriptCore. Its programs MUST be the files of test262, texts written from the productions of the transcription, in which every nonterminal comes up, and both of them with tokens and line breaks changed, taken out and put in: so also corner cases of semicolon insertion, regular expression literals, template literals, escapes in identifiers and keywords, and every cover grammar. A difference that a program in `tests/profiles/` shows already is counted and not found again.
- **FR8 — Positions.** Every Parse Node MUST carry its source range in code units, from its first token to its last, so traces and errors map back to the source and, through source maps (spec 040 FR8), to the TypeScript; so the text that `Function.prototype.toString` gives (§20.2.3.5) is the program's own. No two nodes MAY be taken for one: each has a number of its own in its parse, and the nodes of two parses of the same text are different (§5.1.4). Template objects are kept by their node (§13.2.8.4).
- **FR9 — JSON, patterns and the other texts.** `JSON.parse` (§25.5.2), the pattern grammar (§22.2.1, §B.1.2), numeric strings (§7.1.4.1, §7.1.14.1) and the offsets of time zones (§21.4.1.33) MUST be parsed from their standards' grammars by the same machinery, with the same theorems, not by separate hand-written parsers. The white space that one sentence of ECMA-404 (§4) adds to its productions is added in Lean, with the sentence beside it. A pattern without the flags `u` and `v` is a sequence of code units, and is parsed first without `NamedCaptureGroups` and again with it when it has a group with a name (§B.1.2.9); the number of its groups, which decides whether `\2` is a reference (§B.1.2), is that of its own tree.
- **FR10 — Input elements.** Source text is a sequence of code points (§11.1), a surrogate that stands alone among them. The parser MUST read input elements as clause 12 says:
  - the longest one each time, read with the lexical goal symbol that the grammar's next tokens ask for, `InputElementHashbangOrRegExp` at the start of a `Script` or a `Module` and nowhere else;
  - white space: U+0009, U+000B, U+000C, U+FEFF and the general category Space_Separator; line terminators: U+000A, U+000D, U+2028 and U+2029, with U+000D U+000A as one;
  - a comment of several lines counts as a line terminator (§12.4), for FR4 and for `[no LineTerminator here]`; the line terminator after a comment of one line is not a part of it;
  - names by ID_Start and ID_Continue with `$`, `_`, U+200C and U+200D, in the version of Unicode of the profile (spec 012 FR6). An escape in a name stands for its code point, which has to be allowed there; two names are the same when their code points are, without normalization; a keyword with an escape in it is no keyword, and as a name it is refused where the keyword is reserved;
  - a number is not followed by a digit or by the start of a name (§12.9.3): `3in a` is an error, and `1.a` too;
  - `_` stands only between digits, and not after a leading zero; a BigInt has no fraction, no exponent and no leading zero; numbers such as `010` and `09`, and the escapes `\1`, `\08` and `\8` in strings, are for code that is not strict;
  - U+2028 and U+2029 are allowed in strings, and U+000A and U+000D only after `\`;
  - a template whose escape is wrong is allowed behind a tag and an error elsewhere (§13.2.8.1), and `}` goes on with a template where the grammar asks for that;
  - `?.` is no token in front of a digit; `//` starts a comment and is never an empty regular expression; the flags of a regular expression literal are the parts of names that follow it.
- **FR11 — What is parsed.** Every text that an algorithm of the edition parses MUST go through this parser, with the goal symbol and the parameters that the algorithm names; `theorem goals_known` MUST say that the parser has all of them. They are:

    | Who asks | Goal symbols |
    |---|---|
    | ParseScript (§16.1.5), and PerformEval (§19.2.1.1) for direct and indirect `eval` | `Script` |
    | ParseModule (§16.2.1.7.1) | `Module` |
    | CreateDynamicFunction (§20.2.1.1.1), for `Function` and the constructors of generators, async functions and async generators | the parameters alone, the body alone, then all of it as an expression: `FormalParameters`, `FunctionBody`, `GeneratorBody`, `AsyncFunctionBody`, `AsyncGeneratorBody`, `FunctionExpression`, `GeneratorExpression`, `AsyncFunctionExpression`, `AsyncGeneratorExpression`, with `Yield` and `Await` by the kind |
    | ParsePattern (§22.2.3.4, §B.1.2.9), for literals when they are parsed and for `RegExp` and `compile` when they run | `Pattern` |
    | ParseJSON (§25.5.2.1), for `JSON.parse` and JSON modules (§16.2.1.8.2) | `JSONText`, then the text between `(` and `);` as a `Script` |
    | StringToNumber (§7.1.4.1.1), StringToBigInt (§7.1.14), `parseFloat` (§19.2.4) | `StringNumericLiteral`, `StringIntegerLiteral`, `StrDecimalLiteral` |
    | ParseHexOctet (§19.2.6.7), for `decodeURI` and `decodeURIComponent`; `unescape` (§B.2.1.2) | `HexDigits`, without `_` |
    | IsTimeZoneOffsetString (§21.4.1.33.1) and ParseTimeZoneOffsetString (§21.4.1.33.2) | `UTCOffset` |
    | `Function.prototype.toString` for a function that is not written in the program (§20.2.3.5): its name, without `get` or `set` in front | `PropertyName` |
    | conditions on one code point that “is matched by” a nonterminal: escapes in names (§12.7.1.1), names of groups (§22.2.1.1), `^` and `$` with the flag `m` (§22.2.2.4), `RegExp.escape` (§22.2.5.1) | `IdentifierStartChar`, `IdentifierPartChar`, `UnicodeIDStart`, `UnicodeIDContinue`, `LineTerminator`, `WhiteSpace`, `SyntaxCharacter`, `DecimalDigit`, `AsciiLetter` |

    Direct `eval` has early errors of its own, by where it is called: `new.target`, `super` and `arguments` (§19.2.1.1). What the host reads from files, and how it makes text of bytes, is the host's part (spec 020, spec 021).
- **FR12 — When an error comes.** An early error of a script or of a function made from strings MUST come before any of it runs, and one of `eval` when `eval` is called; an early error of a module, or of one that it imports, before any module of the graph runs; a name that no module exports, or that two export, when the graph is linked (§16.2.1.7.3.1); a name of a script that is declared already, when the script starts (§16.1.7). An error that is in no list of early errors MUST NOT come early, even when it is certain (clause 17). When a text has several errors, the standard leaves open which are reported (§16.1.5): the semantics MUST report one, and SHOULD say where it is: at the first token that no production allows, or at the node whose rule applies.
- **FR13 — Strict mode code.** Which code is strict MUST be found as §11.2.2 says: a script, a function or eval code whose Directive Prologue has a Use Strict Directive, which is exactly `'use strict'` or `"use strict"` with no escape, no line continuation and no parentheses; modules; all parts of a class, its heritage and its computed names included; what is inside of strict mode code; and eval code that a direct `eval` in strict mode code runs. For a function with such a directive in its body, its name and its parameters are strict too. A function made from strings is strict only by its own body.
- **FR14 — Annex B's syntax.** With the profiles that have the annex (spec 012 FR9) the parser MUST have all of it, and with `strict-spec` none:
  - `<!--`, and `-->` with nothing but white space and comments before it on its line, as comments (§B.1.1), in scripts, `eval` and functions made from strings, and never in a module;
  - the patterns of §B.1.2, without the flags `u` and `v` only;
  - functions with a label (§B.3.1), two functions of one name in a block (§B.3.2), a function as a branch of `if` (§B.3.3), which gets a block of its own in the tree, `var` in a `catch` block with the name of the parameter (§B.3.4), and an initializer in `for (var a = 0 in b)` (§B.3.5): each in code that is not strict only.
- **FR15 — No other syntax.** Nothing outside of these grammars MAY be accepted, and nothing that §17.1 forbids to add: no letter as an IdentityEscape with the flag `u`, no `:` after a binding's name, no octal numbers and escapes and none of FR14's statements in strict mode code, no octal escapes in templates, no HTML comments in modules, nothing in `import(…)`. Syntax of a later edition, or of the draft's finished proposals, is a syntax error in a profile until that profile pins it (spec 010).
- **FR16 — What each engine does differently.** Each engine profile MUST accept and refuse what its engine does (spec 002 FR1). A difference MUST have a program in `tests/profiles/` and a line in `docs/disagreements.md` (spec 004 FR26); one that the profile does not have yet says `not yet` there. Where all three engines differ from the text, all profiles do as they do, by a correction (DIFFERENCES.md). These are the single engines' differences that comparisons have found so far, and none of them is in a profile yet:

    | Engine | Its programs |
    |---|---|
    | V8 | `call-as-a-target-in-strict-code`, `field-named-get-with-an-escape`, `new-of-an-import`, `let-in-a-pattern-of-catch`, `await-in-a-static-field`, `arguments-as-a-label` |
    | SpiderMonkey | `arguments-as-a-label` |
    | JavaScriptCore | `arguments-inside-of-a-field`, `arguments-inside-of-an-arrow-function`, `attribute-that-nobody-knows`, `escaped-word-in-a-pattern`, `comment-before-a-colon`, `new-of-an-await`, `third-private-accessor` |

    What came into the standard's draft after ES2026 is no such difference: `using` and `await using`, also in the heads of `for` statements, are for the engine profiles, each as its engine has them, and for the profile `test262`, by the coordinator's decision of Dec 28 2026 (spec 010). The parser MUST then have them for these profiles, and not for `strict-spec`.
- **FR17 — Limits.** The parser MUST have no limit on the length of a text, on the depth of its nesting or on the number of its tokens that a program could reach before the machine's memory ends, and MUST name the one it stops at, as `limit`, never as a syntax error. There is one: a text of 2⁶² code units or more. `theorem answered` MUST state that any shorter one, whatever it is parsed as, gets a Parse Node or a syntax error, or `ambiguous` (FR3); so the fuel of each loop MUST be computed from the text and proved to be enough. The engines end deep nesting where their stack ends, with a *RangeError* or an *InternalError* that depends on how much of it is in use; no profile has that. What parsing costs is in the plan, and a construct whose cost grows with the square of its length MUST be listed there.

## The suites

They are those of the pinned test262, with the default profile and with Annex B. Of its 54,111 tests, 4,813 have to be refused when they are parsed, 34 when their modules are linked, and 40 when they run.

| What it tests | Directories |
|---|---|
| input elements (FR10) | `language/white-space`, `language/line-terminators`, `language/comments`, `language/identifiers`, `language/keywords`, `language/reserved-words`, `language/future-reserved-words`, `language/punctuators`, `language/literals`, `language/source-text`, `annexB/language/comments`, `annexB/language/literals` |
| semicolons and cover grammars (FR4) | `language/asi`, `language/expressions`, `language/statements`, `language/destructuring`, `language/rest-parameters` |
| early errors (FR5), and that nothing else is one (FR12) | all of `language`, with `language/block-scope`, `language/statementList`, `language/directive-prologue`, `language/arguments-object`, `language/global-code`, `language/function-code`, `language/types`, `annexB/language` |
| texts that algorithms parse (FR11) | `language/eval-code`, `annexB/language/eval-code`, `built-ins/eval`, `built-ins/Function`, `built-ins/GeneratorFunction`, `built-ins/AsyncFunction`, `built-ins/AsyncGeneratorFunction`, `built-ins/Number`, `built-ins/BigInt`, `built-ins/parseFloat`, `built-ins/decodeURI`, `built-ins/decodeURIComponent`, `annexB/built-ins/unescape` |
| modules (FR12) | `language/module-code`, `language/import`, `language/export` |
| patterns (FR9) | `built-ins/RegExp`, `annexB/built-ins/RegExp`, `language/literals/regexp` |
| JSON (FR9) | `built-ins/JSON/parse` |

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `suite test262/language` (all syntax tests); `json_productions_are_read`; `theorem EcmaParse.Syntax.Test.hashbang_cases`, `theorem EcmaParse.Syntax.Test.goal_symbol_cases`, `theorem EcmaParse.Syntax.Test.number_cases`, `theorem EcmaParse.Es2026.goals_agree`; with Annex B `theorem EcmaParse.Es2026.AnnexB.goals_agree`, `theorem EcmaParse.Es2026.AnnexB.Next.Later.goals_agree`, `theorem EcmaParse.Es2026.AnnexB.Test.html_like_comment_cases`, `theorem EcmaParse.Es2026.AnnexB.Test.if_function_cases`, `theorem EcmaParse.Es2026.AnnexB.Test.for_in_initializer_cases`; `theorem EcmaParse.Lex.Test.order_cases`, `theorem EcmaParse.Es2026.AnnexB.PatternTest.pattern_order_cases` | conformance, unit |
| FR2 | `theorem EcmaParse.Parse.sound`, `theorem EcmaParse.Parse.refuses`, both about ES2026's parser by `theorem EcmaParse.Es2026.ok` and `theorem EcmaParse.Es2026.AnnexB.ok`, `theorem EcmaParse.Es2026.AnnexB.Next.Later.ok`; `theorem EcmaParse.Parse.nodes_sound`, `theorem EcmaParse.Parse.nodes_refused`, both by `theorem EcmaParse.Es2026.roles_ok` and `theorem EcmaParse.Es2026.AnnexB.roles_ok`, `theorem EcmaParse.Es2026.AnnexB.Next.Later.roles_ok`; `theorem EcmaParse.Es2026.WrongTest.not_sound`, `theorem EcmaParse.Es2026.WrongTest.not_refuses`; `theorem EcmaParse.Parse.earlyErrors_asked` (every node of a tree is asked for its rules); `TODO theorem Parse.earlyErrors_checked` | proof |
| FR3 | `theorem EcmaParse.Parse.complete`, about ES2026's parser by `theorem EcmaParse.Es2026.ok` and `theorem EcmaParse.Es2026.semicolons_ok`; `theorem EcmaParse.Es2026.WrongTest.not_complete`; `TODO theorem Parse.ambiguous` (what `ambiguous` says is so); `xtask differential node --parse` (no answer is `ambiguous`) | proof, unit, differential |
| FR4 | `suite test262/language/asi`; `theorem EcmaParse.Syntax.Test.semicolon_cases`, `theorem EcmaParse.Es2026.Test.asi_cases`, `theorem EcmaParse.Es2026.Test.asi_more_cases`, `theorem EcmaParse.Es2026.semicolons_never_inserted`, `theorem EcmaParse.Es2026.AnnexB.semicolons_never_inserted`, `theorem EcmaParse.Es2026.AnnexB.Next.Later.semicolons_never_inserted`, `theorem EcmaParse.Es2026.Test.cover_grammar_cases`, `theorem EcmaParse.Es2026.Test.cover_grammar_errors`, `theorem EcmaParse.Es2026.EarlyErrorsTest.both_parses_have_rules`, `theorem EcmaParse.Es2026.EarlyErrorsTest.first_parses_of_object_literals`, `theorem EcmaParse.Es2026.Test.wrong_cover_refused`, `theorem EcmaParse.Syntax.Test.block_cases`; `theorem EcmaParse.Parse.nodes_sound`, `theorem EcmaParse.Parse.nodes_refused`; `theorem EcmaParse.Es2026.CoverTest.every_cover_is_asked_for`, `theorem EcmaParse.Es2026.NextTest.every_cover_is_asked_for` (what came after ES2026) (every "must cover" of the early error rules is one that the parser asks for) | conformance, unit, proof |
| FR5 | `suite test262` negative tests (phase parse); `theorem EcmaParse.Parse.earlyErrors_asked`, `theorem EcmaParse.Es2026.EarlyErrorsTest.both_parses_have_rules`, `theorem EcmaParse.Es2026.EarlyErrorsTest.first_parses_of_object_literals`, `theorem EcmaParse.Es2026.EarlyErrorsTest.excepted_alternatives`; `TODO every_early_error_rule_refuses_a_program` (a program for each of the 213 rules that only this rule refuses); `TODO early_error_rules_are_counted` (the table above against the text) | conformance, proof, unit |
| FR6 | `TODO theorem Parse.check_sound`; `TODO bad_certificate_ignored` | proof, unit |
| FR7 | `xtask differential node --parse` (the cycle tries new texts), `every_nonterminal_comes_up`, `covers_are_read`, `texts_depend_on_the_seed_only`, `changes_depend_on_the_seed_only`, `a_text_is_its_tokens`, `texts_are_made_small`, `shapes_leave_names_out`, `known_programs_are_found_again`, `only_programs_are_taken`, `a_wrong_answer_about_a_text_is_found`, `theorem Run.Test262.Test.parse_cases` | differential, unit |
| FR8 | `theorem EcmaParse.Parse.ranged`, `theorem EcmaParse.Parse.texts`, both about ES2026's parser by `theorem EcmaParse.Es2026.ok`, `theorem EcmaParse.Es2026.roles_ok`, `theorem EcmaParse.Es2026.AnnexB.ok`, `theorem EcmaParse.Es2026.AnnexB.Next.Later.ok` and `theorem EcmaParse.Es2026.AnnexB.roles_ok`, `theorem EcmaParse.Es2026.AnnexB.Next.Later.roles_ok`; `theorem EcmaParse.Parse.numbered` (no two nodes have one number); `theorem EcmaParse.Es2026.Test.range_cases` | proof, unit |
| FR9 | `suite test262/built-ins/JSON/parse`, `suite json`, `suite test262/built-ins/RegExp` (syntax); `xtask differential node` (its programs parse texts that may be JSON), `xtask differential json`, `texts_of_json_depend_on_the_seed_only`; `theorem EcmaParse.GoalsTest.goals_are_found_wherever_they_stand`, `theorem EcmaParse.GoalsTest.every_goal_is_asked_about`; `theorem EcmaParse.Json.isMatchedBy_spec`, `theorem EcmaParse.Json.white_space_cases`, `theorem EcmaParse.Json.json_texts`, `theorem EcmaParse.Json.not_json_texts`, `theorem EcmaParse.Json.tokens_are_those_of_the_tables`, `theorem EcmaParse.Json.white_space_is_insignificant`, `theorem EcmaParse.Json.seven_kinds_of_values`, `theorem EcmaParse.Json.objects_have_pairs`, `theorem EcmaParse.Json.names_are_any_strings`, `theorem EcmaParse.Json.arrays_have_values`, `theorem EcmaParse.Json.numbers_are_what_the_text_says`, `theorem EcmaParse.Json.no_infinity_and_no_nan`, `theorem EcmaParse.Json.strings_have_any_other_character`, `theorem EcmaParse.Json.escapes_are_those_of_the_table`, `theorem EcmaParse.Json.hexadecimal_escapes_have_four_digits`, `theorem EcmaParse.Json.no_property_of_unicode_is_asked_for`, `theorem EcmaParse.Es2026.JsonTest.escapes_represent_their_characters`, `theorem EcmaParse.Es2026.JsonTest.hexadecimal_escapes_encode_a_code_point`, `theorem EcmaParse.Es2026.JsonTest.four_cases_of_a_solidus`, `theorem EcmaParse.Es2026.JsonTest.surrogate_pairs_are_code_points`; `theorem EcmaParse.Es2026.Test.numeric_string_cases`, `theorem EcmaParse.Es2026.Test.pattern_cases`, `theorem EcmaParse.Es2026.AnnexB.PatternTest.pattern_group_cases`, `theorem EcmaParse.Es2026.AnnexB.PatternTest.pattern_mode_cases`; `theorem EcmaParse.PatternParser.sound`, `theorem EcmaParse.PatternParser.refuses`, `theorem EcmaParse.PatternParser.no_limit`, all about ES2026's parser by `theorem EcmaParse.Es2026.edition_ok` and `theorem EcmaParse.Es2026.AnnexB.edition_ok`, `theorem EcmaParse.Es2026.AnnexB.Next.Later.edition_ok`; `TODO theorem offset_cases` | conformance, unit, proof |
| FR10 | `suite test262/language/literals`, `suite test262/language/identifiers`, `suite test262/language/comments`; `theorem EcmaParse.Es2026.Test.goal_symbol_cases`, `theorem EcmaParse.Es2026.Test.number_cases`, `theorem EcmaParse.Es2026.Test.hashbang_cases`; `theorem EcmaParse.Es2026.LexicalTest.format_controls`, `theorem EcmaParse.Es2026.LexicalTest.white_space`, `theorem EcmaParse.Es2026.LexicalTest.line_terminators`, `theorem EcmaParse.Es2026.LexicalTest.comments`, `theorem EcmaParse.Es2026.LexicalTest.hashbang`, `theorem EcmaParse.Es2026.LexicalTest.escapes_in_names`, `theorem EcmaParse.Es2026.LexicalTest.reserved_words`, `theorem EcmaParse.Es2026.LexicalTest.names_that_are_keywords_too` (what §12 says of input elements); `TODO theorem input_element_cases` (each point of FR10) | conformance, unit |
| FR11 | `theorem EcmaParse.Es2026.goals_known`, `theorem EcmaParse.Es2026.AnnexB.goals_known`, `theorem EcmaParse.Es2026.AnnexB.Next.Later.goals_known`; `suite test262/language/eval-code`, `suite test262/built-ins/Function`; `theorem EcmaParse.Es2026.Test.numeric_string_cases` | proof, conformance |
| FR12 | `suite test262` negative tests, whose phase the runner says; `TODO nothing_runs_before_an_early_error`, `TODO syntax_errors_say_where` | conformance, unit |
| FR13 | `theorem EcmaParse.Parse.nodes_sound`, `theorem EcmaParse.Es2026.StrictTest.classes_and_functions`; `theorem EcmaParse.Es2026.Test.strict_mode_cases`, `theorem EcmaParse.Es2026.Test.strict_mode_more_cases`; `suite test262/language/directive-prologue`, `suite test262/language/function-code` | proof, unit, conformance |
| FR14 | `suite test262/annexB/language`; `theorem EcmaParse.Es2026.AnnexB.Test.html_like_comment_cases`, `theorem EcmaParse.Es2026.AnnexB.Test.if_function_cases`, `theorem EcmaParse.Es2026.AnnexB.Test.if_function_block`, `theorem EcmaParse.Es2026.AnnexB.Test.for_in_initializer_cases`, `theorem EcmaParse.Es2026.Test.without_annex_b_cases` | conformance, unit |
| FR15 | `theorem EcmaParse.Parse.sound`, `theorem EcmaParse.Parse.nodes_sound`; `theorem EcmaParse.Es2026.Test.without_annex_b_cases`; `xtask differential node --parse` | proof, unit, differential |
| FR16 | `theorem EcmaParse.Es2026.NextTest.using_cases`, `theorem EcmaParse.Es2026.NextTest.heads_of_loops`, `theorem EcmaParse.Es2026.NextTest.covers_of_await`, `theorem EcmaParse.Es2026.NextTest.modules` (what came after ES2026); `xtask profiles`; `TODO engine_profiles_parse_as_their_engines` | differential |
| FR17 | `theorem EcmaParse.Es2026.answered`, `theorem EcmaParse.Es2026.AnnexB.answered`, `theorem EcmaParse.Es2026.AnnexB.Next.Later.answered`; `theorem EcmaParse.Es2026.semicolons_ok`, `theorem EcmaParse.Es2026.covers_ok`, `theorem EcmaParse.Es2026.AnnexB.semicolons_ok`, `theorem EcmaParse.Es2026.AnnexB.Next.Later.semicolons_ok`, `theorem EcmaParse.Es2026.AnnexB.covers_ok`, `theorem EcmaParse.Es2026.AnnexB.Next.Later.covers_ok`; `theorem EcmaParse.PatternParser.no_limit`; `theorem EcmaParse.Es2026.WrongTest.not_complete`, `theorem EcmaParse.Es2026.WrongTest.not_answered`; `theorem EcmaParse.Es2026.Test.chains_are_tail_calls`, `theorem EcmaParse.Es2026.Test.chains_have_as_many_items`, `theorem EcmaParse.Es2026.Test.chains_without_tail_calls`, `theorem EcmaParse.Es2026.Test.few_items_where_something_begins`; `theorem EcmaParse.Tables.der_atEnd`, `theorem EcmaParse.Lex.Test.digits_have_to_end`, `theorem EcmaParse.Es2026.Test.value_is_asked_where_the_digits_end`; `theorem EcmaParse.St.tidy_right`, `theorem EcmaParse.Kid.made_full`; `TODO deep_texts_parse` | proof, unit, integration |

## Decision log

### DEC-1 — The semantics owns parsing; external parsers only send certificates

A fast Rust parser (oxc or similar) would be quicker to build, but its parse would then be trusted for every program. Owning parsing in Lean keeps the trusted base fixed (spec 005 FR1); certificates recover most of the speed, since checking a tree is linear while finding one is not. ecma-formal parses in Lean with a checked kernel and a memoized search, which shows the approach works on the full grammar. Accepted by vjeux, Dec 28 2026.

### DEC-2 — Every grammar, rule and limit by name

vjeux, Dec 28 2026, 13:08 Paris: "Please make sure that all the specs you are writing are complete and comprehensive. I don't want any shortcuts. Be exhaustive and take all the time you need." So this spec names all grammars of ES2026 and ECMA-404 with their productions counted, every place where an algorithm parses a text, the 213 early error rules by clause, the cover grammars and restricted productions one by one, the parser's limits, and what single engines do differently. The counts were made from the published `spec.html` of ES2026 and compared with the transcription, whose words are checked against that text byte for byte (spec 010 FR3). FR10 to FR17 are new: most of what they ask was built and named nowhere. Coordinator's order, Dec 28 2026.

### DEC-3 — A named outcome where the text is silent about ambiguity

The standard takes for granted that no program has two parse trees. No proof of that is known to us, and to assume it would make every theorem about the parser depend on something that nobody checked. So the parser looks: it stops with `ambiguous` when a second derivation comes up, and its theorems need no assumption about the grammar. What is left open is only that a program could stop there; none did, in all of test262 and in the comparisons with engines. Parser lane's decision, Dec 28 2026.

### DEC-4 — JSON from ECMA-404's own productions

ECMA-262 says that `JSON.parse` takes what is “a valid JSON text as specified in ECMA-404”, and transcribes no grammar for it. The third edition of ECMA-404 (December 2026) has its syntax as productions in the notation of ECMA-262, so they are read from its source and compiled like the others. Before that edition the syntax was in pictures only, and a function written by hand did it. Parser lane's decision, Dec 28 2026.
