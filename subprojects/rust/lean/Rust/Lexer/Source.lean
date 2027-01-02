import Rust.Lexer.Characters
import Rust.Results

/-!
# From a file to its characters (input)
-/

namespace Rust.Lexer

open Grammar Grammar.Reference

/-- "If the first character in the sequence is `U+FEFF` (BYTE ORDER MARK), it is removed." (input.byte-order-mark) -/
def withoutMark : List Char → List Char
  | '\uFEFF' :: rest => rest
  | input => input

/-- "Each pair of characters `U+000D` (CR) immediately followed by `U+000A` (LF) is replaced by a single `U+000A` (LF). This happens once, not repeatedly, so after the normalization, there can
still exist `U+000D` (CR) immediately followed by `U+000A` (LF) in the input" (input.crlf). Written behind `done`, in the other direction. -/
def normalized : (done : List Char) → List Char → List Char
  | done, '\r' :: '\n' :: rest => normalized ('\n' :: done) rest
  | done, c :: rest => normalized (c :: done) rest
  | done, [] => done.reverse

/-- How often something can come behind itself in a run over these characters, and how many names can be inside of each other: a name that takes nothing is never inside of itself, and there are
fewer than a thousand. -/
def boundOf (input : List Char) : Nat := input.length + 1000

/-- "If a shebang is present, it is removed from the input sequence (and is therefore ignored)." (input.shebang.removal) "The shebang starts with the characters `#!` and extends through the first
`U+000A` (LF) or through EOF if no LF is present. If the `#!` characters are followed by `[` (ignoring any intervening whitespace or non-doc comments), the line is not considered a shebang"
(shebang.syntax-description), which the production says. -/
def withoutShebang (edition : Edition) (unicode : Unicode.Database) (input : List Char) : List Char :=
  match parse (characters edition unicode) (boundOf input) (fun n => ruleOf edition n) (fun _ _ => true) (boundOf input) .SHEBANG [] input with
  | .ok _ rest => rest
  | _ => input

/-- "Each source file is interpreted as a sequence of Unicode characters encoded in UTF-8." "It is an error if the file is not valid UTF-8." (input.encoding) Then the byte order mark, the
carriage returns and the shebang go, in the order of the chapter: "The shebang may appear immediately at the start of the file or after the optional byte order mark." (shebang.position) Of the macros of the library `include!` does to its file "byte order mark removal", "CRLF normalization" and "shebang removal when
invoked in an item context (as opposed to expression or statement contexts)" (input.tokenization): `hasShebang` says whether one can be there. -/
def charactersOf (edition : Edition) (unicode : Unicode.Database) (file : ByteArray) (hasShebang : Bool := true) : Checked (List Char) :=
  match String.fromUTF8? file with
  | some text =>
    let characters := normalized [] (withoutMark text.toList)
    .ok (if hasShebang then withoutShebang edition unicode characters else characters)
  | none => .refuse "input.encoding.invalid" ⟨0, 0⟩

end Rust.Lexer
