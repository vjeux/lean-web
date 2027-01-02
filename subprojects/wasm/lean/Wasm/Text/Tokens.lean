import Wasm.Text.Comments

/-!
# The tokens of a text

"The character stream in the source text is divided, from left to right, into a sequence of *tokens*" (`text/lexical.rst`). The grammar has what a token is and what white space is; that the next token is the
longest one, and what separates them, the chapter says in words, and here it is a relation (spec 016 FR2).

A comment begins wherever `;;` or `(;` stands outside of a string. By the grammar alone `nop;;x` would be one reserved token, since such a token can have semicolons, but "all tokens must be separated by either
parentheses, white space, or comments", and the core suite has `(func nop;;bla` with a comment.
-/

namespace Wasm.Text

/-- Whether `;;` stands outside of a string. -/
def hasComment : (inString : Bool) → List Char → Bool
  | _, [] => false
  | true, '\\' :: _ :: cs => hasComment true cs
  | true, '"' :: cs => hasComment false cs
  | true, _ :: cs => hasComment true cs
  | false, '"' :: cs => hasComment true cs
  | false, ';' :: ';' :: _ => true
  | false, _ :: cs => hasComment false cs

/-- A token at the beginning of `t ++ rest` that no comment is in, where `(;` begins a comment and `(@` an annotation. `inside` says that this is in an annotation: there `@` is a sign like others, and what begins
with `(@` is a bracketed sequence of tokens like any other where no id follows. The source derives the empty string as a token, for a number that it leaves out, and that is none. -/
def Fits (inside : Bool) (t rest : List Char) : Prop :=
  t ≠ [] ∧ Spec.Ttoken t ∧ hasComment false (t ++ rest.take 1) = false ∧ (t = ['('] → rest.head? ≠ some ';' ∧ (rest.head? = some '@' → inside = true ∧ ∀ id v, Spec.Tannotid id → rest ≠ '@' :: (id ++ v)))

/-- "Tokens are formed from the input character stream according to the *longest match* rule. That is, the next token always consists of the longest possible sequence of characters that is recognized by the
above lexical grammar." -/
def IsNext (inside : Bool) (t rest : List Char) : Prop := Fits inside t rest ∧ ∀ u v, u ≠ [] → rest = u ++ v → ¬Fits inside (t ++ u) v

/-- "Annotations can contain other parenthesized token sequences (including nested annotations), as long as they are well-nested." -/
def Balanced (ts : List String) : Prop := ts.count "(" = ts.count ")" ∧ ∀ d, d <+: ts → d.count ")" ≤ d.count "("

mutual
/-- What is white space in front of `rest`: "literal space characters, formatting characters, comments, or annotations". -/
inductive Blank : List Char → List Char → Prop where
  | space {rest : List Char} : Blank [' '] rest
  | format {s rest : List Char} : Spec.Tformat s → Blank s rest
  | line {t rest : List Char} : IsLine t rest → Blank (';' :: ';' :: t) rest
  | block {s rest : List Char} : Spec.Tblockcomment s → Blank s rest
  /-- "a bracketed token sequence headed by an *annotation id*": the tokens in it are formed as everywhere, so a string or a comment in it has its end. An id without quotation
  marks is as long as it can be, and one with them ends with the second. -/
  | annotation {id body rest : List Char} {ts : List String} : Spec.Tannotid id → (id.head? ≠ some '"' → ∀ c, body.head? = some c → isIdchar c = false) →
      Tokens true (')' :: rest) body ts → Balanced ts → Blank ("(@".toList ++ id ++ body ++ [')']) rest
/-- The tokens of a text in front of `behind`, which is the end of an annotation, or nothing. "The only relevance of white space is to separate tokens. It is otherwise ignored." -/
inductive Tokens : (inside : Bool) → (behind : List Char) → List Char → List String → Prop where
  | nil {inside : Bool} {behind : List Char} : Tokens inside behind [] []
  | blank {inside : Bool} {behind s rest : List Char} {ts : List String} : Blank s (rest ++ behind) → Tokens inside behind rest ts → Tokens inside behind (s ++ rest) ts
  | token {inside : Bool} {behind t rest : List Char} {ts : List String} : IsNext inside t (rest ++ behind) → Tokens inside behind rest ts → Tokens inside behind (t ++ rest) (String.ofList t :: ts)
end

end Wasm.Text
