import Rust.Edition
import Rust.Gen.Reference.Grammar
import Rust.Grammar.Run
import Unicode.Database

/-!
# The lexer's grammar on characters

The productions of the lexer's part of the grammar say what characters a token has. This says what their terms mean for a list of characters, and which of them an edition doesn't have yet.
-/

namespace Rust.Lexer

open Grammar Grammar.Reference

/-- What is left behind these characters, where the input begins with them. -/
def behind : List Char → List Char → Option (List Char)
  | [], input => some input
  | sign :: signs, c :: rest => if sign == c then behind signs rest else none
  | _ :: _, [] => none

/-- The value of a digit in a base of up to 16. -/
def digit (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

/-- "Any underscores are removed from the string", and it is "converted … with the chosen radix" (expr.literal.int). Characters that are no digits count for nothing. -/
def numberOf (radix : Nat) (digits : List Char) : Nat :=
  (digits.filterMap digit).foldl (fun n d => n * radix + d) 0

/-- "Identifiers follow the specification in Unicode Standard Annex #31 for Unicode version 17.0" (ident.unicode), also where the library has the data of a later one. -/
def identifiers : Unicode.Database := Unicode.v17_0_0

/-- "The value must be a valid Unicode scalar value." (lex.token.literal.char-escape.unicode) -/
def isScalarValue (n : Nat) : Bool := n < 0xD800 || 0xDFFF < n && n < 0x110000

/-- The words of a production that only has a list of them. -/
def words : Expr Name → List String
  | .choice ways => ways.filterMap fun
    | .text word => some word
    | _ => none
  | _ => []

/-- The keywords that came with later editions. "The following keywords were added in the 2018 edition: `async`, `await`, `dyn`" (lex.keywords.strict.edition2018), for "beginning in the 2018 edition, `dyn` has
been promoted to a strict keyword" (lex.keywords.weak.dyn.edition2018). "The `try` keyword was added as a reserved keyword in the 2018 edition" (lex.keywords.reserved.edition2018), and "the `gen` keyword
was added as a reserved keyword in the 2024 edition" (lex.keywords.reserved.edition2024). -/
def keywordsFrom : List (String × Edition) :=
  [("async", .e2018), ("await", .e2018), ("dyn", .e2018), ("try", .e2018), ("gen", .e2024)]

/-- The strict and the reserved keywords of an edition, two of the three kinds (lex.keywords.intro). "Strict keywords can only be used in their correct contexts. They cannot be used as the names of: Items,
Variables and function parameters, Fields and variants, Type parameters, Lifetime parameters or loop labels, Macros or attributes, … Crates" (lex.keywords.strict.intro): all of these are an `IDENTIFIER` in
their productions, and a keyword is none. Reserved ones "have the same restrictions as strict keywords" (lex.keywords.reserved.intro). "Identifiers may not be a strict or reserved keyword without the `r#`
prefix" (ident.keyword). Of macro placeholders the text says that, too, and its grammar takes them (`docs/spec-issues/rust-keywords-as-metavariables.md`). -/
def keywords (edition : Edition) : List String :=
  (words (rule .STRICT_KEYWORDS) ++ words (rule .RESERVED_KEYWORDS)).filter fun word =>
    (keywordsFrom.lookup word).all edition.isFrom

/-- The third kind: "Weak keywords have special meaning only in certain contexts. For example, it is possible to declare a variable or method with the name `union`." (lex.keywords.weak.intro) -/
def weakKeywords : List String := words (rule .WEAK_KEYWORDS)

/-- Whether an input can begin with these signs, by their first one. Nearly all that are asked for aren't there. -/
def mayBegin (signs : String) : List Char → Bool
  | c :: _ => signs.front == c
  | [] => false

/-- "Identifiers follow the specification in Unicode Standard Annex #31 for Unicode version 17.0" (ident.unicode). -/
def characters (edition : Edition) (unicode : Unicode.Database) : Reads Char where
  signs signs input := if mayBegin signs input then (behind signs.toList input).map (signs.toList, ·) else none
  isBetween first last c := first ≤ c && c ≤ last
  /- "The profile used from UAX #31 is: Start := `XID_Start`, plus the underscore character (U+005F)", which the production adds, "Continue := `XID_Continue`", "Medial := empty" (ident.profile). -/
  has
    | .xidStart, c => if c.toNat < 128 then c.isAlpha else unicode.isXidStart c.toNat
    /- "Zero width non-joiner (ZWNJ U+200C) and zero width joiner (ZWJ U+200D) characters are not allowed in identifiers." (ident.zero-width-chars) But Unicode has had them in XID_Continue since 15.1, and `rustc`
    takes them like the others there (`docs/spec-issues/rust-lexical-differences.md`). -/
    | .xidContinue, c => if c.toNat < 128 then c.isAlphanum || c == '_' else unicode.isXidContinue c.toNat
  number _ _ _ := none
  endsInBrace items := items.getLast? == some '}'
  isKeyword items := (keywords edition).any (·.toList == items)
  isScalarValue items := isScalarValue (numberOf 16 items)

/-- What an edition has no production for yet: what would be one token is several then. -/
def isThere (edition : Edition) : Name → Bool
  /- "C string literals are accepted in the 2021 edition or later. In earlier editions the token `c""` is lexed as `c ""`." (lex.token.str-c.edition2021), and the same of raw ones
  (lex.token.str-c-raw.edition2021) -/
  | .C_STRING_LITERAL | .RAW_C_STRING_LITERAL
  /- "Raw lifetimes are accepted in the 2021 edition or later. In earlier editions the token `'r#lt` is lexed as `'r # lt`." (lex.token.life.raw.edition2021) -/
  | .RAW_LIFETIME | .RESERVED_RAW_LIFETIME
  /- "Before the 2021 edition, reserved prefixes are accepted by the lexer and interpreted as multiple tokens" (lex.token.reserved-prefix.edition2021) -/
  | .RESERVED_TOKEN_DOUBLE_QUOTE | .RESERVED_TOKEN_SINGLE_QUOTE | .RESERVED_TOKEN_POUND | .RESERVED_TOKEN_LIFETIME => edition.isFrom .e2021
  /- "Before the 2024 edition, reserved guards are accepted by the lexer and interpreted as multiple tokens." (lex.token.reserved-guards.edition2024) -/
  | .RESERVED_GUARDED_STRING_LITERAL | .RESERVED_POUNDS => edition.isFrom .e2024
  | _ => true

/-- What a production says in an edition. The library's own source has `k#offset_of` in it, by the feature `forced_keywords`, and so no such reserved prefix (spec 073 FR18). -/
def ruleOf (edition : Edition) (n : Name) (isLibrary : Bool := false) : Expr Name :=
  if isThere edition n && !(isLibrary && n == .RESERVED_TOKEN_POUND) then rule n else .choice []

end Rust.Lexer
