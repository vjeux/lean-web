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

/-- "If a shebang is present, it is removed from the input sequence (and is therefore ignored)." (input.shebang.removal) -/
def withoutShebang (edition : Edition) (unicode : Unicode.Database) (input : List Char) : List Char :=
  match parse (characters edition unicode) (boundOf input) (fun n => ruleOf edition n) (fun _ _ => true) (boundOf input) .SHEBANG [] input with
  | .ok _ rest => rest
  | _ => input

/-- "Each source file is interpreted as a sequence of Unicode characters encoded in UTF-8." "It is an error if the file is not valid UTF-8." (input.encoding) Then the byte order mark, the
carriage returns and the shebang go, in the order of the chapter. -/
def charactersOf (edition : Edition) (unicode : Unicode.Database) (file : ByteArray) : Checked (List Char) :=
  match String.fromUTF8? file with
  | some text => .ok (withoutShebang edition unicode (normalized [] (withoutMark text.toList)))
  | none => .refuse "input.encoding.invalid" ⟨0, 0⟩

end Rust.Lexer
