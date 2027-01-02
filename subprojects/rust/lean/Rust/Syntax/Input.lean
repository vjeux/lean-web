import Rust.Syntax.Valid
import Rust.Syntax.Literal

/-!
# From the tokens of a file to what the grammar reads
-/

namespace Rust.Syntax

open Grammar Grammar.Reference Lexer

/-- A string literal for these characters, as somebody could write it. -/
def quoted (text : String) : String :=
  let signs := text.toList.flatMap fun c => if c == '"' || c == '\\' then ['\\', c] else if c == '\r' then ['\\', 'r'] else [c]
  "\"" ++ String.ofList signs ++ "\""

/-- "They are equivalent to writing `#[doc="..."]` around the body of the comment, i.e., `/// Foo` turns into `#[doc=" Foo"]`" (comments.doc.attributes), and the inner ones to
"`#![doc="..."]`" (comments.doc.inner-attributes). "They must therefore appear before something that accepts an outer attribute" (comments.doc.attributes), for the grammar reads such an attribute
nowhere else. -/
def undocumented (token : Token) : List Token :=
  match token.doc? with
  | none => [token]
  | some (isInner, words) =>
    let sign (text : String) : Token := { is := .PUNCTUATION, body := text, offset := token.offset }
    [sign "#"] ++ (if isInner then [sign "!"] else []) ++
      [sign "[", { is := .IDENTIFIER_OR_KEYWORD, body := "doc", offset := token.offset }, sign "=", { is := .STRING_LITERAL, body := quoted words, offset := token.offset }, sign "]"]

/-- The bracket that closes another one (lex.token.delim). -/
def closing : String → Option String
  | "{" => some "}"
  | "[" => some "]"
  | "(" => some ")"
  | _ => none

/-- "An open bracket must always be paired with a close bracket." (lex.token.delim) `opened` has those that wait, each with what closes it. -/
def paired : (opened : List (String × Nat)) → List Token → Checked Unit
  | [], [] => .ok ()
  | (_, place) :: _, [] => .refuse "lex.token.delim" ⟨0, place⟩
  | opened, token :: rest =>
    if token.is == .PUNCTUATION then
      match closing token.body with
      | some other => paired ((other, token.offset) :: opened) rest
      | none =>
        if ["}", "]", ")"].contains token.body then
          match opened with
          | (own, _) :: opened => if own == token.body then paired opened rest else .refuse "lex.token.delim" ⟨0, token.offset⟩
          | [] => .refuse "lex.token.delim" ⟨0, token.offset⟩
        else paired opened rest
    else paired opened rest

/-- What the grammar reads of a file. -/
def wordsOf (classes : Classes) (all : List Token) : Checked (Array Word) := do
  paired [] all
  return ((all.flatMap undocumented).map fun token => classes.word token).toArray

/-- A file as a crate, or as what a module has in it: its tree. What no production reads is refused at the token where the reading ends. -/
def readFile (grammar : Ready.Grammar) (file : ByteArray) : Checked Node := do
  let characters ← charactersOf grammar.edition identifiers file
  let all ← tokens grammar.edition identifiers characters grammar.isLibrary grammar.begins
  let words ← wordsOf grammar.classes all
  match read grammar .Crate words with
  | .ok tree =>
    checkLiterals grammar.isLibrary tree
    return tree
  | .error i =>
    let place := match words[i]? with
      | some (.token own _ _) => own.offset
      | _ => characters.length
    .refuse (unit .Crate) ⟨0, place⟩

end Rust.Syntax
