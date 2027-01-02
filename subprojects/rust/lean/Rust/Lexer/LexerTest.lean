import Rust.Lexer.Laws
import Rust.Lexer.Values

/-!
# The lexer on the examples of the Reference, and where tokens begin and end

Each block is about the rules that are named in front of it.
-/

namespace Rust.Lexer.Test

open Grammar Grammar.Reference

/-- The tokens of a text, each as its production and its text, or the rule by which it's refused. -/
def lexed (text : String) (edition : Edition := .e2024) : Except String (List (Name × String)) :=
  match charactersOf edition identifiers text.toUTF8 >>= tokens edition identifiers with
  | .ok all => .ok (all.map fun token => (token.is, token.text))
  | .refused why => .error why.rule
  | _ => .error "?"

def texts (text : String) (edition : Edition := .e2024) : Except String (List String) := (lexed text edition).map (·.map (·.2))

instance : BEq (Except String (List String)) where
  beq
    | .ok a, .ok b => a == b
    | .error a, .error b => a == b
    | _, _ => false

-- input.byte-order-mark, input.crlf, input.shebang
#guard texts "\uFEFFa\r\nb" == .ok ["a", "b"]
#guard normalized [] "a\r\r\nb\r".toList == "a\r\nb\r".toList
#guard texts "#!/usr/bin/env rustx\n\nfn main" == .ok ["fn", "main"]
#guard texts "#![allow(x)]" == .ok ["#", "!", "[", "allow", "(", "x", ")", "]"]
#guard texts "#! /* a */ // b\n [x]" == .ok ["#", "!", "[", "x", "]"]
-- shebang.syntax-description
#guard texts "#! /*! */ [allow(unused)]\na" == .ok ["a"]
#guard texts "#!/*\na" == .ok ["a"]
-- input.encoding
#guard (charactersOf .e2024 identifiers ⟨#[0x61, 0xFF]⟩).rule? == some "input.encoding.invalid"

-- comments.syntax, comments.normal.intro: each kind of comment, and comments in comments
#guard texts "a // x\nb /* /* c */ */ d //" == .ok ["a", "b", "d"]
#guard texts "//// x\n/*** x */ /**/ /***/ a" == .ok ["a"]
#guard (lexed "/// Foo\n//!Bar\n/** Foo */ /*! /** x */ */").toOption == some
  [(.OUTER_LINE_DOC, "/// Foo\n"), (.INNER_LINE_DOC, "//!Bar\n"), (.OUTER_BLOCK_DOC, "/** Foo */"), (.INNER_BLOCK_DOC, "/*! /** x */ */")]
-- comments.doc.attributes
#guard (tokens .e2024 identifiers "/// Foo\n/** Bar */ //! Baz".toList).toOption.map (·.map Token.doc?) == some [some (false, " Foo"), some (false, " Bar "), some (true, " Baz")]
-- comments.doc.bare-crs
#guard texts "/// a\rb" == .error "comments.doc.syntax"
#guard texts "// a\rb" == .ok []
#guard texts "/* /* */" == .error "comments.syntax"

-- lex.keywords.strict.edition2018, lex.keywords.reserved.edition2018, lex.keywords.reserved.edition2024
#guard (keywords .e2015).length == 35 + 13
#guard ["async", "await", "dyn", "try"].all fun word => !(keywords .e2015).contains word && (keywords .e2018).contains word
#guard !(keywords .e2021).contains "gen" && (keywords .e2024).contains "gen"
#guard (keywords .e2024).contains "union" == false

/-- Whether a text is one of a production of the lexer. -/
def is (n : Name) (text : String) (edition : Edition := .e2024) : Bool := Token.isOne edition identifiers n ⟨.Token, text, "", 0⟩

-- ident.syntax, ident.unicode, ident.profile, ident.keyword, ident.zero-width-chars
#guard ["foo", "_identifier", "r#true", "Москва", "東京", "_"].map (is .IDENTIFIER) == [true, true, true, true, true, false]
#guard is .IDENTIFIER "async" .e2015 && !is .IDENTIFIER "async" && !is .IDENTIFIER "abstract"
#guard is .IDENTIFIER_OR_KEYWORD "a\u200Cb" && is .IDENTIFIER_OR_KEYWORD "a\u200Db" && !is .IDENTIFIER_OR_KEYWORD "\u200Da" && !is .IDENTIFIER_OR_KEYWORD "1a"
-- ident.normalization, ident.raw.intro
#guard (tokens .e2024 identifiers "e\u0301 r#fn 'r#x 'y".toList).toOption.map (·.map Token.name) == some ["\u00E9", "fn", "x", "y"]
-- ident.raw.allowed, ident.raw.reserved
#guard texts "r#fn r#abstract" == .ok ["r#fn", "r#abstract"]
#guard ["r#_", "r#crate", "r#self", "r#Self", "r#super"].all fun text => texts text == .error "ident.raw.reserved"
#guard texts "r#selfish" == .ok ["r#selfish"]

-- lex.token.literal.suffix
#guard texts "\"string\"suffix 1suffix 'a'_b" == .ok ["\"string\"suffix", "1suffix", "'a'_b"]
#guard texts "\"a\"_" == .error "lex.token.literal.suffix.syntax"

-- lex.token.literal.char, lex.token.literal.char-escape
#guard texts "'a' '\\'' '\\x7F' '\\u{1_F6_00}' '\\0' '\"'" == .ok ["'a'", "'\\''", "'\\x7F'", "'\\u{1_F6_00}'", "'\\0'", "'\"'"]
#guard ["'''", "'\\x80'", "'\\u{D800}'", "'\\u{110000}'", "'\\u{}'", "'\\u{1234567}'", "'\n'", "'\t'", "'ab'", "''"].all fun text => (texts text).toOption.isNone
-- lex.token.literal.str, lex.token.literal.str.linefeed
#guard texts "\"a\nb\\\n  c\"" == .ok ["\"a\nb\\\n  c\""]
#guard (texts "\"a\rb\"").toOption.isNone
-- lex.token.literal.str-raw
#guard texts "r\"\\\" r##\"a\"#b\"## r#\"\n\"#s" == .ok ["r\"\\\"", "r##\"a\"#b\"##", "r#\"\n\"#s"]
#guard texts "r\"a\rb\"" == .error "lex.token.literal.str-raw.syntax"
#guard texts ("r" ++ "".pushn '#' 255 ++ "\"\"" ++ "".pushn '#' 255) == .ok ["r" ++ "".pushn '#' 255 ++ "\"\"" ++ "".pushn '#' 255]
#guard (texts ("r" ++ "".pushn '#' 256 ++ "\"\"" ++ "".pushn '#' 256)).toOption.isNone
-- lex.token.byte, lex.token.str-byte, lex.token.str-byte-raw
#guard texts "b'a' b'\\xFF' b\"a\\xFF\n\" br#\"\\\"#" == .ok ["b'a'", "b'\\xFF'", "b\"a\\xFF\n\"", "br#\"\\\"#"]
#guard [("b'é'", "lex.token.byte.syntax"), ("b\"é\"", "lex.token.str-byte.syntax"), ("br\"é\"", "lex.token.str-byte-raw.syntax"), ("b'\\u{41}'", "lex.token.byte.syntax")].all
  fun (text, rule) => texts text == .error rule
-- lex.token.str-c, lex.token.str-c.null, lex.token.str-c.edition2021
#guard texts "c\"æ\\xC3\\u{E6}\" cr#\"\\\"#" == .ok ["c\"æ\\xC3\\u{E6}\"", "cr#\"\\\"#"]
#guard ["c\"\\0\"", "c\"\\x00\"", "c\"\\u{0}\"", "c\"\\u{0_00}\"", "c\"\x00\""].all fun text => texts text == .error "lex.token.str-c.syntax"
#guard texts "cr\"\x00\"" == .error "lex.token.str-c-raw.syntax"
#guard texts "c\"\" cr\"\" cr#\"\"#" .e2018 == .ok ["c", "\"\"", "cr", "\"\"", "cr", "#", "\"\"", "#"]

-- lex.token.literal.int: the examples of literals that are taken, and of those that are not
#guard ["123", "123i32", "123u32", "123_u32", "0xff", "0xff_u8", "0x01_f32", "0x01_e3", "0o70", "0o70_i16", "0b1111_1111_1001_0000", "0b1111_1111_1001_0000i64", "0b________1", "0usize", "128_i8",
  "5f32", "0invalidSuffix", "123AFB43", "0b010a", "0xAB_CD_EF_GH", "0b1111_f32"].all fun text => (lexed text).toOption == some [(.INTEGER_LITERAL, text)]
#guard ["0b0102", "0o1279", "0x80.0", "0b101e", "0b", "0b_"].all fun text => texts text == .error "lex.token.literal.int.invalid.intro"
#guard texts "2em" == .error "lex.token.literal.float.invalid-exponent" && texts "2.0em" == .error "lex.token.literal.float.invalid-exponent"
#guard texts "-1i8" == .ok ["-", "1i8"]
-- lex.token.literal.int.period: what may follow the period
#guard texts "0x80.foo 0x80..1 0x80._a 1.foo" == .ok ["0x80", ".", "foo", "0x80", "..", "1", "0x80", ".", "_a", "1", ".", "foo"]
-- lex.token.literal.int.tuple-field.syntax
#guard ["0", "01", "0b10", "0_0"].all (is .TUPLE_INDEX) && !is .TUPLE_INDEX "0usize"

-- lex.token.literal.float: the examples of literals that are taken, and of those that are not
#guard ["123.0f64", "0.1f64", "0.1f32", "12E+99_f64", "2.", "2.0f80", "2e5f80", "2e5e6", "2.0e5e6", "1.3e10u64"].all fun text => (lexed text).toOption == some [(.FLOAT_LITERAL, text)]
#guard ["2e", "2.0e"].all fun text => texts text == .error "lex.token.literal.float.invalid-exponent"
#guard texts "2.f64 1..2 1.e5" == .ok ["2", ".", "f64", "1", "..", "2", "1", ".", "e5"]

-- lex.token.life
#guard (lexed "'a 'static '_ 'fn 'r#fn").toOption == some (["'a", "'static", "'_", "'fn", "'r#fn"].map ((.LIFETIME_TOKEN, ·)))
#guard is .LIFETIME_OR_LABEL "'a" && !is .LIFETIME_OR_LABEL "'fn" && is .LIFETIME_OR_LABEL "'r#fn" && is .LIFETIME_TOKEN "'fn"
#guard ["'r#_", "'r#crate", "'r#self", "'r#Self", "'r#super"].all fun text => texts text == .error "lex.token.life.raw.reserved"
#guard texts "'r#lt" .e2018 == .ok ["'r", "#", "lt"]

-- lex.token.punct
#guard texts "a>>=b<-c...d..=e|||f" == .ok ["a", ">>=", "b", "<-", "c", "...", "d", "..=", "e", "||", "|", "f"]
#guard (words (rule .PUNCTUATION)).length == 52 && (words (rule .PUNCTUATION)).all fun sign => texts sign == .ok [sign]

-- lex.token.reserved-prefix: what is taken in all editions, and what only before 2021
#guard texts "a #foo continue 'foo match \"...\" {} r#let#foo 'prefix #lt" == .ok ["a", "#", "foo", "continue", "'foo", "match", "\"...\"", "{", "}", "r#let", "#", "foo", "'prefix", "#", "lt"]
#guard ["a#foo", "continue'foo", "match\"...\" {}"].all fun text => texts text == .error "lex.token.reserved-prefix.id"
#guard texts "'prefix#lt" == .error "lex.token.reserved-prefix.life"
#guard texts "a#foo continue'foo match\"...\" 'prefix#lt" .e2018 == .ok ["a", "#", "foo", "continue", "'foo", "match", "\"...\"", "'prefix", "#", "lt"]
-- lex.token.reserved-guards
#guard texts "#\"foo\"#" == .error "lex.token.reserved-guards.string-literal" && texts "##" == .error "lex.token.reserved-guards.pounds"
#guard texts "#\"foo\"# ##" .e2021 == .ok ["#", "\"foo\"", "#", "#", "#"]

/-- What the one literal of a text stands for. -/
def value (text : String) : Option Literal :=
  match tokens .e2024 identifiers text.toList with
  | .ok [token] => token.literal?.toOption.join
  | _ => none

/-- Whether the one literal of a text stands for this. -/
def means (text : String) (literal : Literal) : Bool := (value text).map reprStr == some (reprStr literal)

-- expr.literal.char, expr.literal.escape
#guard means "'R'" (.char 'R') && means "'\\''" (.char '\'') && means "'\\x52'" (.char 'R') && means "'\\u{00E6}'" (.char 'æ')
#guard [("'\\0'", 0), ("'\\t'", 9), ("'\\n'", 10), ("'\\r'", 13), ("'\\\"'", 0x22), ("'\\''", 0x27), ("'\\\\'", 0x5C)].all fun (text, n) => means text (.char (Char.ofNat n))
-- expr.literal.string, expr.literal.continuation
#guard means "\"foo\"" (.string "foo") && means "r\"foo\"" (.string "foo")
#guard means "\"\\\"foo\\\"\"" (.string "\"foo\"") && means "r#\"\"foo\"\"#" (.string "\"foo\"")
#guard means "\"foo #\\\"# bar\"" (.string "foo #\"# bar") && means "r##\"foo #\"# bar\"##" (.string "foo #\"# bar")
#guard means "\"\\x52\"" (.string "R") && means "\"\\\\x52\"" (.string "\\x52") && means "r\"\\x52\"" (.string "\\x52") && means "\"\\\\x41\"" (.string "\\x41")
#guard means "\"foo\\\n         bar\"" (.string "foobar") && means "\"foo\\\n\n     bar\"" (.string "foobar")
-- expr.literal.byte-char, expr.literal.byte-string
#guard means "b'R'" (.byte 82) && means "b'\\''" (.byte 39) && means "b'\\x52'" (.byte 82) && means "b'\\xA0'" (.byte 160)
#guard means "b\"foo #\\\"# bar\"" (.byteString "foo #\"# bar".toUTF8.toList) && means "br##\"foo #\"# bar\"##" (.byteString "foo #\"# bar".toUTF8.toList)
#guard means "b\"\\x52\"" (.byteString [82]) && means "b\"\\\\x52\"" (.byteString "\\x52".toUTF8.toList) && means "b\"a\\\n b\\n\"" (.byteString [97, 98, 10])
-- expr.literal.c-string
#guard ["c\"æ\"", "c\"\\u{00E6}\"", "c\"\\xC3\\xA6\""].all fun text => means text (.cString [0xC3, 0xA6])
#guard means "c\"\\xE6\"" (.cString [230]) && means "c\"\\u{00E6}\"" (.cString [195, 166]) && means "cr\"\\x52æ\"" (.cString "\\x52æ".toUTF8.toList)
-- expr.literal.int
#guard means "123_u32" (.integer 123 "u32" false) && means "0xff_u8" (.integer 255 "u8" true) && means "0o70_i16" (.integer 56 "i16" true)
#guard means "0b1111_1111_1001_0000" (.integer 0xFF90 "" true) && means "0x01_f32" (.integer 7986 "" true) && means "0x01_e3" (.integer 483 "" true) && means "5f32" (.integer 5 "f32" false)
#guard means "0xffff_ffff_ffff_ffff_ffff_ffff_ffff_ffff" (.integer (2 ^ 128 - 1) "" true)
#guard (tokens .e2024 identifiers "340282366920938463463374607431768211456".toList >>= fun all => (all.headD ⟨.Token, "", "", 0⟩).literal?).rule? == some "expr.literal.int.u128-value"
-- expr.literal.float.value
#guard means "123.0f64" (.float 1230 (-1) "f64") && means "12E+99_f64" (.float 12 99 "f64") && means "2." (.float 2 0 "") && means "1_0.5e-1_0" (.float 105 (-11) "")

end Rust.Lexer.Test
