import Rust.Syntax.Valid
import Rust.Syntax.Literal

/-!
# From the tokens of a file to what the grammar reads
-/

namespace Rust.Syntax

open Grammar Grammar.Reference Lexer

/-- A raw string literal for these characters, with the fewest `#` that it can have. `"` … "followed by at least as many `U+0023` (`#`) characters as were used to start the raw string literal" would end it
(lex.token.literal.str-raw.content). -/
def quoted (text : String) : String :=
  let most := (text.toList.foldl (fun (most, now) c =>
    let now := if c == '"' then 1 else if c == '#' && now != 0 then now + 1 else 0
    (max most now, now)) (0, 0)).1
  let hashes := String.ofList (List.replicate most '#')
  "r" ++ hashes ++ "\"" ++ text ++ "\"" ++ hashes

/-- "They are equivalent to writing `#[doc="..."]` around the body of the comment, i.e., `/// Foo` turns into `#[doc=" Foo"]`" (comments.doc.attributes), and the inner ones to
"`#![doc="..."]`" (comments.doc.inner-attributes). "The `TokenTree` of the macro invocation has all outer block docs and outer line docs contained within replaced
by their equivalent attribute `doc` representation" (macros.fls_40xq8Ri1OMZZ), and so for each kind of procedural macro (macro.proc.token.doc-comment/1, macros.fls_nNrs4EC3ff5T/1, macros.fls_vqIZaEl4EKu5/1, macros.fls_AJmPrhHfZo6J/1),
which has a raw string (`docs/spec-issues/rust-comments-in-macros.md`). "They must therefore appear before something that accepts an outer attribute" (comments.doc.attributes), for the grammar reads such an attribute
nowhere else. -/
def undocumented (token : Token) : List Token :=
  match token.doc? with
  | none => [token]
  | some (isInner, words) =>
    let sign (text : String) : Token := { is := .PUNCTUATION, body := text, offset := token.offset }
    [sign "#"] ++ (if isInner then [sign "!"] else []) ++
      [sign "[", { is := .IDENTIFIER_OR_KEYWORD, body := "doc", offset := token.offset }, sign "=", { is := .RAW_STRING_LITERAL, body := quoted words, offset := token.offset }, sign "]"]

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
