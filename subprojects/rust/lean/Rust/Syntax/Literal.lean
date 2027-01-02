import Rust.Syntax.Valid
import Rust.Lexer.Values

/-!
# Literal expressions (expr.literal)

"A literal expression is an expression consisting of a single token, rather than a sequence of tokens, that immediately and directly denotes the value it evaluates to" (expr.literal.intro).
-/

namespace Rust.Syntax

open Grammar Grammar.Reference Lexer

/-- The primitive integer types (type.numeric.int), by their width, which is 0 for that of an address, and whether they have a sign. -/
structure IntKind where
  width : Nat
  isSigned : Bool
  deriving DecidableEq, Repr, Inhabited

/-- "`u8`, `i8`, `u16`, `i16`, `u32`, `i32`, `u64`, `i64`, `u128`, `i128`, `usize`, or `isize`" (expr.literal.int.suffix) -/
def integerKinds : List (String × IntKind) :=
  [("u8", ⟨8, false⟩), ("i8", ⟨8, true⟩), ("u16", ⟨16, false⟩), ("i16", ⟨16, true⟩), ("u32", ⟨32, false⟩), ("i32", ⟨32, true⟩),
   ("u64", ⟨64, false⟩), ("i64", ⟨64, true⟩), ("u128", ⟨128, false⟩), ("i128", ⟨128, true⟩), ("usize", ⟨0, false⟩), ("isize", ⟨0, true⟩)]

/-- "`f32` or `f64`" (expr.literal.float.suffix), by their width. -/
def floatKinds : List (String × Nat) := [("f32", 32), ("f64", 64)]

/-- The library's own source has two more, by the features `f16` and `f128` (spec 073 FR18). -/
def libraryFloatKinds : List (String × Nat) := [("f16", 16), ("f128", 128)]

/-- The type that a literal expression has by itself. -/
inductive LiteralType where
  | bool
  | char
  /-- "the type is `&'static str`" (expr.literal.string.type) -/
  | str
  /-- "the type is `&'static [u8; N]`, where `N` is the number of bytes" (expr.literal.byte-string.type) -/
  | bytes (count : Nat)
  /-- "the type is `&'static core::ffi::CStr`" (expr.literal.c-string.type) -/
  | cStr
  | int (kind : IntKind)
  | float (width : Nat)
  /-- "If the token has no suffix, the expression's type is determined by type inference", and "if the program context under-constrains the type, it defaults to the signed 32-bit integer `i32`"
  (expr.literal.int.infer, expr.literal.int.inference-default) -/
  | someInt
  /-- The same, and "it defaults to `f64`" (expr.literal.float.infer, expr.literal.float.inference-default). -/
  | someFloat
  deriving DecidableEq, Repr

/-- What a literal expression is: its type, and its value before it's brought into that type. -/
inductive LiteralValue where
  | bool (value : Bool)
  | char (value : Char)
  | str (value : String)
  | bytes (value : List UInt8)
  | int (value : Nat)
  /-- `digits · 10 ^ exponent`: "The string is converted to the expression's type as if by `f32::from_str` or `f64::from_str`" (expr.literal.float.value). -/
  | float (digits : Nat) (exponent : Int)
  deriving DecidableEq, Repr

/-- The literal expression that a token is, for "literals are tokens used in literal expressions" (lex.token.literal.intro), or the rule that it breaks: "suffixes on literal tokens which are
interpreted as literal expressions or patterns are restricted. Any suffixes are rejected on non-numeric literal tokens, and numeric literal tokens are accepted only with suffixes from the list"
(lex.token.literal.suffix.parse). -/
def literalOf (token : Token) (isLibrary : Bool := false) : Checked (Option (LiteralType × LiteralValue)) := do
  let plain (rule : String) (own : LiteralType × LiteralValue) : Checked (Option (LiteralType × LiteralValue)) :=
    if token.suffix.isEmpty then .ok (some own) else .refuse rule ⟨0, token.offset⟩
  let floats := if isLibrary then floatKinds ++ libraryFloatKinds else floatKinds
  match ← token.literal? with
  | some (.char value) => plain "expr.literal.char.no-suffix" (.char, .char value)
  | some (.string value) => plain "expr.literal.string.no-suffix" (.str, .str value)
  /- "It is equivalent to a `u8` unsigned 8-bit integer number literal." (lex.token.byte.intro) -/
  | some (.byte value) => plain "expr.literal.byte-char.no-suffix" (.int ⟨8, false⟩, .int value.toNat)
  | some (.byteString value) => plain "expr.literal.byte-string.no-suffix" (.bytes value.length, .bytes value)
  /- "a reference to a statically allocated CStr whose array of bytes contains the represented bytes followed by a null byte" (expr.literal.c-string.result): "C strings are implicitly terminated by byte
  `0x00`, so the C string literal `c""` is equivalent to manually constructing a `&CStr` from the byte string literal `b"\x00"`." (lex.token.str-c.null) -/
  | some (.cString value) => plain "expr.literal.c-string.no-suffix" (.cStr, .bytes (value ++ [0]))
  | some (.integer value suffix hasRadix) =>
    if suffix.isEmpty then return some (.someInt, .int value)
    match integerKinds.lookup suffix, floats.lookup suffix with
    | some kind, _ => return some (.int kind, .int value)
    /- "a single INTEGER_LITERAL token which has a suffix and no radix indicator" (expr.literal.float.intro) -/
    | none, some width => if hasRadix then .refuse "expr.literal.float.intro" ⟨0, token.offset⟩ else return some (.float width, .float value 0)
    | none, none => .refuse "expr.literal.int.suffix" ⟨0, token.offset⟩
  | some (.float digits exponent suffix) =>
    if suffix.isEmpty then return some (.someFloat, .float digits exponent)
    match floats.lookup suffix with
    | some width => return some (.float width, .float digits exponent)
    | none => .refuse "expr.literal.float.suffix" ⟨0, token.offset⟩
  | none =>
    /- "A boolean literal expression consists of one of the keywords `true` or `false`." (expr.literal.bool.intro) -/
    match token.is, token.text with
    | .IDENTIFIER_OR_KEYWORD, "true" => return some (.bool, .bool true)
    | .IDENTIFIER_OR_KEYWORD, "false" => return some (.bool, .bool false)
    | _, _ => return none

section
variable (isLibrary : Bool)

mutual
/-- That every literal expression of a tree has a value and a type: what a macro gets is no expression yet, so "a literal token with any suffix can be passed to a macro without producing an
error" (lex.token.literal.suffix.validity). -/
def checkLiterals : Node → Checked Unit
  | .leaf _ => .ok ()
  | .node .LiteralExpression [.leaf (.token own _ _)] => do discard (literalOf own isLibrary)
  | .node _ parts => checkLiteralsOf parts

def checkLiteralsOf : List Node → Checked Unit
  | [] => .ok ()
  | part :: parts => do
    checkLiterals part
    checkLiteralsOf parts
end
end

end Rust.Syntax
