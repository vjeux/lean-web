import Rust.Lexer.Tokens

/-!
# What a literal stands for (expr.literal)
-/

namespace Rust.Lexer

open Grammar Grammar.Reference

/-- What a literal content has at a place: a character, or an escape with its value. -/
inductive Item where
  | single (c : Char)
  /-- `\n`: "the escaped value is the character given in the corresponding entry in the second column" (expr.literal.escape.simple). -/
  | simple (c : Char)
  /-- `\x41`: "The escaped value is the character whose Unicode scalar value is the result of interpreting the final two characters in the escape sequence as a hexadecimal integer"
  (expr.literal.escape.hex-octet, and expr.literal.escape.hex-ascii where the first digit is an octal one). -/
  | octet (n : Nat)
  /-- `\u{1F600}`: "… the result of interpreting the hexadecimal digits contained in the escape sequence as a hexadecimal integer" (expr.literal.escape.unicode). -/
  | unicode (c : Char)
  /-- "The escape sequence consists of `\` followed immediately by `U+000A` (LF), and all following whitespace characters before the next non-whitespace character." "The escaped value is an
  empty sequence of characters." (expr.literal.continuation) -/
  | continuation
  deriving DecidableEq, Repr

/-- The table of simple escapes (expr.literal.escape.simple), which the overviews of escapes have, too: those of characters and strings, of bytes, and of quotes (tokens.ascii-escapes, tokens.byte-escapes,
tokens.quote-escapes). "A whitespace escape is one of the characters `U+006E` (`n`), `U+0072` (`r`), or `U+0074` (`t`), denoting the Unicode values `U+000A` (LF), `U+000D` (CR) or `U+0009` (HT)
respectively" (lex.token.literal.char-escape.whitespace), "the null escape is the character `U+0030` (`0`) and denotes the Unicode value `U+0000` (NUL)" (lex.token.literal.char-escape.null), and "the
backslash escape is the character `U+005C` (`\`) which must be escaped in order to denote itself" (lex.token.literal.char-escape.slash). Of bytes and of C strings the same is said of the bytes that these
characters have in ASCII (lex.token.str-byte.escape-whitespace, lex.token.str-byte.escape-null, lex.token.str-byte.escape-slash, lex.token.str-c.escape-whitespace, lex.token.str-c.escape-slash). -/
def simpleEscapes : List (Char × Char) :=
  [('0', '\x00'), ('t', '\x09'), ('n', '\x0a'), ('r', '\x0d'), ('"', '"'), ('\'', '\''), ('\\', '\\')]

/-- "For this purpose, the whitespace characters are `U+0009` (HT), `U+000A` (LF), `U+000D` (CR), and `U+0020` (SPACE)." (expr.literal.continuation) -/
def isSkipped (c : Char) : Bool := c == '\x09' || c == '\x0a' || c == '\x0d' || c == '\x20'

/-- The items of a literal content, in the other direction behind `done`: a simple escape, "exactly 2 hex digits" behind `\x`, and "up to 6 hex digits" in `\u{…}` (tokens.ascii-escapes, tokens.byte-escapes,
tokens.unicode-escapes). "These replacements take place in left-to-right order. For example, the token `"\\x41"` is converted to the characters
`\` `x` `4` `1`." (expr.literal.string.escape) `left` is how many there can be. "An escape starts with a `U+005C` (`\`) and continues with one of the following forms" (lex.token.literal.char-escape.intro,
lex.token.str-byte.escape, lex.token.str-c.escape), and "when an unescaped `U+005C` character (`\`) occurs immediately before a line break, the line break does not appear in the string represented by the
token" (lex.token.literal.str.linefeed, lex.token.str-byte.linefeed, lex.token.str-c.linefeed). -/
def itemsOf : (left : Nat) → (done : List Item) → List Char → List Item
  | 0, done, _ | _, done, [] => done.reverse
  | left + 1, done, '\\' :: '\n' :: rest => itemsOf left (.continuation :: done) (rest.dropWhile isSkipped)
  | left + 1, done, '\\' :: 'x' :: high :: low :: rest => itemsOf left (.octet (numberOf 16 [high, low]) :: done) rest
  | left + 1, done, '\\' :: 'u' :: '{' :: rest =>
    itemsOf left (.unicode (Char.ofNat (numberOf 16 (rest.takeWhile (· != '}')))) :: done) ((rest.dropWhile (· != '}')).drop 1)
  | left + 1, done, '\\' :: c :: rest => itemsOf left (.simple ((simpleEscapes.lookup c).getD c) :: done) rest
  | left + 1, done, c :: rest => itemsOf left (.single c :: done) rest

def items (content : List Char) : List Item := itemsOf content.length [] content

/-- The character that an item stands for, if there is one: `\x41` "denotes the ASCII character with value equal to the provided hex value" (lex.token.literal.char-escape.ascii), in bytes "the byte equal to
the provided hex value" (lex.token.str-byte.escape-byte), and `\u{41}` "denotes the Unicode code point equal to the provided hex value" (lex.token.literal.char-escape.unicode). -/
def Item.char? : Item → Option Char
  | .single c | .simple c | .unicode c => some c
  | .octet n => some (Char.ofNat n)
  | .continuation => none

/-- The bytes that an item of a C string contributes. Characters above `U+007F` "will be replaced with the bytes of that character's UTF-8 representation" (lex.token.str-c.char-unicode), and of all kinds
of items the chapter on expressions says it (expr.literal.c-string.escape): "Each single Unicode character contributes its UTF-8 representation. Each simple escape contributes the
Unicode scalar value of its escaped value. Each 8-bit escape contributes a single byte containing the Unicode scalar value of its escaped value. Each unicode escape contributes the UTF-8
representation of its escaped value. Each string continuation escape contributes no bytes." So `\xC3` "denotes the byte equal to the provided hex value" (lex.token.str-c.escape-byte), and `\u{E6}` "denotes
the Unicode code point equal to the provided hex value, encoded as UTF-8" (lex.token.str-c.escape-unicode). -/
def Item.bytes : Item → List UInt8
  | .single c | .unicode c => String.utf8EncodeChar c
  | .simple c => [c.toNat.toUInt8]
  | .octet n => [n.toUInt8]
  | .continuation => []

/-- "The token's literal content is the sequence of characters following the first `U+0022` (`"`) and preceding the last `U+0022` (`"`) in the string representation of the token"
(expr.literal.string.literal-content), and the same with `'` (expr.literal.char.literal-content). -/
def between (mark : Char) (body : List Char) : List Char :=
  (((body.dropWhile (· != mark)).drop 1).reverse.dropWhile (· != mark)).drop 1 |>.reverse

/-- What a literal stands for, without its type. -/
inductive Literal where
  | char (c : Char)
  | string (s : String)
  | byte (b : UInt8)
  | byteString (bytes : List UInt8)
  /-- Its bytes without the null byte at its end. -/
  | cString (bytes : List UInt8)
  /-- An integer, with its suffix, and whether it has an indicator of a radix: without one and with the suffix `f32` it's a floating-point literal (expr.literal.float.intro). -/
  | integer (value : Nat) (suffix : String) (hasRadix : Bool)
  /-- `digits · 10 ^ exponent`, with its suffix. -/
  | float (digits : Nat) (exponent : Int) (suffix : String)
  deriving Repr

/-- "An integer radix is chosen by inspecting the first two characters of the string" (expr.literal.int.radix). -/
def radixOf (body : List Char) : Nat :=
  match body.take 2 with
  | ['0', 'b'] => 2
  | ['0', 'o'] => 8
  | ['0', 'x'] => 16
  | _ => 10

/-- "All number literals allow `_` as a visual separator" (tokens.numbers): "if the radix is not 10, the first two characters are removed from the string", "Any underscores are removed from the string", and it "is converted to a `u128` value as if by
`u128::from_str_radix` with the chosen radix" (expr.literal.int.radix-prefix-stripped, .separators-stripped, .u128-value). -/
def integerOf (body : List Char) : Nat :=
  let radix := radixOf body
  numberOf radix (if radix == 10 then body else body.drop 2)

/-- The number that a floating-point literal writes: its digits without the point, and the power of ten that they are multiplied by. -/
def floatOf (body : List Char) : Nat × Int :=
  let body := body.filter (· != '_')
  let isExponent c := c == 'e' || c == 'E'
  let mantissa := body.takeWhile (!isExponent ·)
  let exponent := (body.dropWhile (!isExponent ·)).drop 1
  let fraction := (mantissa.dropWhile (· != '.')).drop 1
  let size : Int := numberOf 10 exponent
  (numberOf 10 mantissa, (if exponent.head? == some '-' then -size else size) - fraction.length)

/-- What a token stands for, if it's a literal: each row of the overviews has its kind here (tokens.characters-and-strings, tokens.numbers). "If the value does not fit in `u128`, it is a compiler error." (expr.literal.int.u128-value) -/
def Token.literal? (token : Token) : Checked (Option Literal) :=
  let body := token.body.toList
  let characters mark := (items (between mark body)).filterMap Item.char?
  let byte (c : Char) := c.toNat.toUInt8
  match token.is with
  | .CHAR_LITERAL => .ok ((characters '\'').head?.map .char)
  | .STRING_LITERAL => .ok (some (.string (String.ofList (characters '"'))))
  /- "Raw string literals do not process any escapes." (lex.token.literal.str-raw.intro) "All Unicode characters contained in the raw string body represent themselves" (lex.token.literal.str-raw.content). -/
  | .RAW_STRING_LITERAL => .ok (some (.string (String.ofList (between '"' body))))
  | .BYTE_LITERAL => .ok ((characters '\'').head?.map (.byte ∘ byte))
  | .BYTE_STRING_LITERAL => .ok (some (.byteString ((characters '"').map byte)))
  /- "Raw byte string literals do not process any escapes." (lex.token.str-byte-raw.intro) "All characters contained in the raw string body represent their ASCII encoding"
  (lex.token.literal.str-byte-raw.content). -/
  | .RAW_BYTE_STRING_LITERAL => .ok (some (.byteString ((between '"' body).map byte)))
  | .C_STRING_LITERAL => .ok (some (.cString ((items (between '"' body)).flatMap Item.bytes)))
  /- "Raw C string literals do not process any escapes." (lex.token.str-c-raw.intro) "All characters contained in the raw C string body represent themselves in UTF-8 encoding. The characters `U+0022`
  (double-quote) (except when followed by at least as many `U+0023` (`#`) characters as were used to start the raw C string literal) or `U+005C` (`\`) do not have any special meaning."
  (lex.token.str-c-raw.content) -/
  | .RAW_C_STRING_LITERAL => .ok (some (.cString ((between '"' body).flatMap String.utf8EncodeChar)))
  | .INTEGER_LITERAL =>
    if integerOf body < 2 ^ 128 then .ok (some (.integer (integerOf body) token.suffix (radixOf body != 10)))
    else .refuse "expr.literal.int.u128-value" ⟨0, token.offset⟩
  | .FLOAT_LITERAL => .ok (some (.float (floatOf body).1 (floatOf body).2 token.suffix))
  | _ => .ok none

end Rust.Lexer
