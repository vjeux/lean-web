import Web.CssSyntaxRun

/-!
# The tokenizer and the parser of CSS Syntax 3, run

- `cases`: an entry point, a text, and what the sections that are named say of it, in the short form of `CssSyntaxRun.lean`. Nobody but the text was asked for these.
- `asked`: style sheets with errors in them, which Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 2413 were asked about (`tests/profiles/css/syntax`). Here they are read without a context, so a rule or a
  declaration that isn't valid is still there where the browsers leave it out: `b : { … }`, `color : red { … }`, `} e { … }` and `height: 1px !other`. All else is as the three have it.
- `decoded`: style sheets that come as bytes (§3.2).
- `steps`, `serialized`: An+B (§6, §9.1).
-/

namespace Web.CssSyntax

open Ecma Web.InfraTest

def cases : List (Name × String × String) := [
  -- §4.3: numbers, percentages and dimensions, hashes, URLs, escapes, comments and bad strings
  (n%"ParseAListOfComponentValues", "1px 2.5e3 -3% +.5e1 1e", "[<1 px>, _, <2500 number>, _, <-3%>, _, <5 number>, _, <1 e>]"),
  (n%"ParseAListOfComponentValues", "#abc #1 #-", "[<#abc id>, _, <#1 unrestricted>, _, <#- unrestricted>]"),
  (n%"ParseAListOfComponentValues", "url(a b) url( x ) url('y') URL(z)", "[<bad-url-token>, _, <url x>, _, url('y'), _, <url z>]"),
  (n%"ParseAListOfComponentValues", "\\41 b \\0 c", "[Ab, _, \uFFFDc]"), (n%"ParseAListOfComponentValues", "a/* b */c/**//* d", "[a, c]"),
  (n%"ParseAListOfComponentValues", "'x\\\ny' 'a\nb'", "['xy', _, <bad-string-token>, _, b, '']"),
  (n%"ParseAListOfComponentValues", "<!-- --> -a --b @c @1", "[<CDO-token>, _, <CDC-token>, _, -a, _, --b, _, @c, _, @, <1 integer>]"),
  (n%"ParseAListOfComponentValues", "f(1, [2] {3}) )", "[f(<1 integer> , _ [<2 integer>] _ {<3 integer>}), _, <)-token>]"),
  -- §5.4.6 to §5.4.10, and §5.4.5: the entry points
  (n%"ParseARule", "  a{}  ", "a {  |  }"), (n%"ParseARule", "a{} b", "~syntax error~"), (n%"ParseADeclaration", " a : b  ! IMPORTANT  ", "a: b !important;"),
  (n%"ParseADeclaration", "a b", "~syntax error~"), (n%"ParseACommaSeparatedListOfComponentValues", "a, b(c, d), e", "[[a], [_, b(c , _ d)], [_, e]]"),
  (n%"ParseABlocksContents", "a: b; c { d: e } f: g; @h; i: j", "[[a: b;], c _ { d: e; |  }, [f: g;], @h ;, [i: j;]]"),
  (n%"ParseAStylesheet", "<!-- @import 'x'; a{} -->", "@import _ 'x'; a {  |  }"),
  -- §5.5.6: the source of a custom property, also where the text ends inside of it, and a descriptor for ranges of code points
  (n%"ParseADeclaration", "--x: a /* c */ b /* d */ !important", "--x: a /* c */ b !important;"), (n%"ParseADeclaration", "--x:{ a: [ \"b", "--x: { a: [ \"b;"),
  (n%"ParseADeclaration", "--x: url(a", "--x: url(a;"), (n%"ParseADeclaration", "--x:", "--x: ;"),
  (n%"ParseADeclaration", "unicode-range: U+26, u+0-7F, U+4??", "unicode-range: <U+38-38> , _ <U+0-127> , _ <U+1024-1279>;"),
  (n%"ParseADeclaration", "unicode-range: u/**/+0a", "unicode-range: u <0 a>;")]

def asked : List (String × String) := [
  ("a { color: red }", "a _ { color: red; |  }"), ("a { color: red; }", "a _ { color: red; |  }"), ("a { & b { color: blue } color: red }", "a _ {  | & _ b _ { color: blue; |  } & color: red; }"),
  ("a { color: red; & b { color: blue } width: 1px }", "a _ { color: red; | & _ b _ { color: blue; |  } & width: <1 px>; }"), ("a { & b { color: blue } }", "a _ {  | & _ b _ { color: blue; |  } }"),
  ("a { color: red; --x: {a:b}; width: 1px !important } /* c */ @media print { p { margin: 0 } }",
    "a _ { color: red; --x: {a:b}; width: <1 px> !important; |  } @media _ print _ { p _ { margin: <0 integer>; |  } }"),
  ("a{} --> b{color:red;& e{width:1px}height:2px}", "a {  |  } b { color: red; | & _ e { width: <1 px>; |  } & height: <2 px>; }"),
  ("a { b: {c} d; color: red } --x:hover { color: blue } g{width:1px", "a _ {  | b : _ {  |  } & color: red; } g { width: <1 px>; |  }"),
  ("a { --x:hover {b}; color: red } } e { width: 1px }", "a _ { --x: hover {b}; color: red; |  } <}-token> _ e _ { width: <1 px>; |  }"),
  ("a { --x:hover { color: blue } color: red }", "a _ { --x: hover { color: blue } color: red; |  }"),
  ("a { color: red{}; width: 1px }", "a _ {  | color : _ red {  |  } & width: <1 px>; }"), ("a { color: red; ] width: 1px; height: 2px }", "a _ { color: red; height: <2 px>; |  }"),
  ("a { color: red !important; width: 1px ! IMPORTANT; height: 1px !other }", "a _ { color: red !important; width: <1 px> !important; height: <1 px> _ ! other; |  }")]

/-- `before`, the byte or the bytes of é in some encoding, and `after`; with the label that the protocol gives and the environment encoding. -/
def source (before : String) (é : List Nat) (label environment : V) : V :=
  let ascii (s : String) : List Nat := s.toList.map Char.toNat
  .r n%"stylesheet source" [(n%"bytes", .bs (ascii before ++ é ++ ascii "}")), (n%"encoding label", label), (n%"environment encoding", environment)]

def é : List (Name × List Nat) := [(n%"UTF-8", [0xC3, 0xA9]), (n%"windows-1252", [0xE9])]

/-- What stands in front of é, the label and the environment encoding, and the encoding that é has to be in. -/
def decoded : List (String × V × V × Name) := [
  ("a{b:", .null, .null, n%"UTF-8"), ("a{b:", .null, .e n%"windows-1252", n%"windows-1252"), ("@charset \"windows-1252\";a{b:", .null, .null, n%"windows-1252"),
  -- “If the return value was utf-16be or utf-16le, return utf-8”; other quotation marks are no such sequence of bytes, and two spaces aren't either.
  ("@charset \"utf-16le\";a{b:", .null, .null, n%"UTF-8"), ("@charset 'windows-1252';a{b:", .null, .null, n%"UTF-8"), ("@charset  \"windows-1252\";a{b:", .null, .null, n%"UTF-8"),
  ("@charset \"utf-8\";a{b:", .s (Utf16.ofString "latin1"), .null, n%"windows-1252"), ("@charset \"windows-1252\";a{b:", .s (Utf16.ofString "nothing"), .null, n%"windows-1252")]

/-- Whether é comes out, and comes out as something else when its bytes are those of the other encoding. -/
def isDecoded (one : String × V × V × Name) : Bool :=
  let (before, label, environment, encoding) := one
  let hasÉ (bytes : List Nat) : Bool := (shown (Web.CssSyntax.gives n%"ParseAStylesheet" [source before bytes label environment])).endsWith "b: é; |  }"
  é.all fun (name, bytes) => hasÉ bytes == decide (name = encoding)

/-- An <a-n-plus-b>, its step and its offset (§6.2), or `none`. -/
def steps : List (String × Option (Int × Int)) := [
  ("2n+1", some (2, 1)), ("odd", some (2, 1)), ("EVEN", some (2, 0)), ("5", some (0, 5)), ("-5", some (0, -5)), ("+5", some (0, 5)), ("n", some (1, 0)), ("+n", some (1, 0)), ("+ n", none), ("-n", some (-1, 0)),
  ("-n+3", some (-1, 3)), ("3n-1", some (3, -1)), ("3n - 1", some (3, -1)), ("3n -1", some (3, -1)), ("3n- 1", some (3, -1)), ("n-2", some (1, -2)), ("+n-2", some (1, -2)), ("-n-2", some (-1, -2)),
  ("2N+0", some (2, 0)), ("2n + -1", none), ("2n+", none), ("n+ 1", some (1, 1)), ("2.5n", none), ("foo", none), ("3 n", none), ("1n1", none), ("-3n+6", some (-3, 6)), ("+n + 2", some (1, 2))]

/-- §9.1, and the positions up to 9 that the value stands for (§6). -/
def serialized : List ((Int × Int) × String × List Int) := [
  ((0, 0), "0", []), ((0, 5), "5", [5]), ((0, -5), "-5", []), ((1, 0), "n", [1, 2, 3, 4, 5, 6, 7, 8, 9]), ((-1, 3), "-n+3", [1, 2, 3]), ((2, 1), "2n+1", [1, 3, 5, 7, 9]), ((3, -1), "3n-1", [2, 5, 8]),
  ((-2, -1), "-2n-1", []), ((-3, 6), "-3n+6", [3, 6])]

/-- What goes wrong, with what comes out. -/
def wrong : List (String × String) :=
  let gives := Web.CssSyntax.gives
  let differs (css given expected : String) : Option (String × String) := if given == expected then none else some (css, given)
  cases.filterMap (fun (alg, css, expected) => differs css (parsed alg css) expected) ++ asked.filterMap (fun (css, expected) => differs css (parsed n%"ParseAStylesheet" css) expected) ++
  (decoded.filter (!isDecoded ·)).map (fun one => (one.1, "another encoding")) ++
  steps.filterMap (fun (css, expected) =>
    let given := gives n%"ParseAnAnPlusBOf" [.s (.ofString css)]
    if same given (match expected with | some (a, b) => .xs [.n a, .n b] | none => .e n%"failure") then none else some (css, shown given)) ++
  serialized.filterMap fun ((a, b), text, places) =>
    let given := gives n%"SerializeAnAnPlusBValue" [.n a, .n b]
    let isPlace (i : Int) : Bool := same (gives n%"IsRepresentedByAnPlusB" [.n i, .n a, .n b]) (.b true)
    if same given (.s (.ofString text)) && ([1, 2, 3, 4, 5, 6, 7, 8, 9].filter isPlace == places) then none else some (text, shown given)

/-- spec 022 FR2: the tokenizer and the parser give what the sections of the text say, with its recovery from errors. -/
def nothing_is_wrong : Bool := wrong.isEmpty

#guard nothing_is_wrong

end Web.CssSyntax
