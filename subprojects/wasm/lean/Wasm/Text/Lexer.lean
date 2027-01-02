import Wasm.Features
import Wasm.Text.Tokens

/-!
# Reading the tokens of a text

The function for the relation `Tokens`. A token is a bracket, or as many identifier characters, strings and signs as follow each other, up to a comment: that is
the longest match, since every other token is such a sequence, too. What a sequence means is said with it, so that nobody reads it twice (spec 016 FR2).
-/

namespace Wasm.Text

/-- Why a text is no module: a constructor for each condition (spec 016 FR12). -/
inductive Malformed where
  | utf8 | illegalCharacter | unclosedString | controlCharacter | illegalEscape | codePoint | unclosedComment | unclosedAnnotation | emptyAnnotation | emptyId
  /-- A word that stands in no grammar and is no number. -/
  | reserved (word : String)
  | unexpectedToken (word : String)
  | constantRange | indexRange (bits : Nat)
  | alignment
  | laneLiterals | laneIndices
  | mismatchingLabel
  | inlineType
  | importAfter (what : String)
  | duplicate (what : String) (name : String)
  | unknown (what : String) (name : String)
  | starts
  /-- Something of a proposal that is off, which the format of release 3.0 does not have. -/
  | needs (p : Proposal)
  /-- Beside legacy instructions for exceptions, something of a format after release 3.0. -/
  | legacyBeside
  /-- A name annotation without a string. -/
  | nameExpected
  /-- A name annotation where nothing can have one. -/
  | misplacedName
  /-- Two name annotations for one thing. -/
  | severalNames (what : String)
  /-- A name annotation on a declaration of none or several. -/
  | severalDeclared (what : String)
  /-- The name of a parameter in a type use where parameters have none. -/
  | parameterName
  /-- An identifier for all things that one import with one type brings. -/
  | sharedId
  /-- A custom annotation without the name of its section. -/
  | sectionNameExpected
  /-- The place of a custom section is before or after no section. -/
  | sectionKind
  /-- The place of a custom section is neither before nor after something. -/
  | placement
  /-- A custom annotation in something else than a module. -/
  | misplacedCustom
  /-- What a branch hint has is not one of its two bytes. -/
  | hintPayload
  /-- Two hints for one branch. -/
  | severalHints
  /-- A branch hint that stands in no function. -/
  | hintOutside
deriving Repr, DecidableEq

/-- What is wrong, in words. -/
def Malformed.text : Malformed → String
  | .utf8 => "a name is not in UTF-8"
  | .illegalCharacter => "a character that no token has"
  | .unclosedString => "a string does not end on its line"
  | .controlCharacter => "a control character stands in a string"
  | .illegalEscape => "a string has an escape that there is not"
  | .codePoint => "a string has the number of no character"
  | .unclosedComment => "a comment does not end"
  | .unclosedAnnotation => "an annotation does not end"
  | .emptyAnnotation => "an annotation has no name"
  | .emptyId => "an identifier has no characters"
  | .reserved w => s!"the format does not have the word {w}"
  | .unexpectedToken w => if w.isEmpty then "something is missing" else s!"{w} does not come here"
  | .constantRange => "a number does not fit its type"
  | .indexRange n => s!"a number does not fit into {n} bits"
  | .alignment => "an alignment is no power of two"
  | .laneLiterals => "a vector has another number of lanes"
  | .laneIndices => "a shuffle does not name 16 lanes"
  | .mismatchingLabel => "the name at an end is not that of its block"
  | .inlineType => "the parameters and results are not those of the type that is named"
  | .importAfter what => s!"an import stands behind the definition of a {what}"
  | .duplicate what name => s!"there are two {what}s {name}"
  | .unknown what name => s!"there is no {what} {name}"
  | .starts => "there are two start functions"
  | .needs p => s!"the module needs {p.text}"
  | .legacyBeside => "legacy instructions for exceptions stand beside something later than release 3.0"
  | .nameExpected => "a name annotation has no string"
  | .misplacedName => "a name annotation stands where nothing can have one"
  | .severalNames what => s!"a {what} has two name annotations"
  | .severalDeclared what => s!"a name annotation is for exactly one {what}"
  | .parameterName => "a parameter cannot have a name here"
  | .sharedId => "an import of several names with one type has no identifier"
  | .sectionNameExpected => "a custom annotation does not name its section"
  | .sectionKind => "there is no section of this kind"
  | .placement => "a custom section stands before or after another one"
  | .misplacedCustom => "a custom annotation stands in something else than a module"
  | .hintPayload => "a branch hint is the byte 0 or the byte 1"
  | .severalHints => "a branch has two hints"
  | .hintOutside => "a branch hint stands outside of a function"

/-- What is wrong, and at which character. -/
structure Error where
  why : Malformed
  place : Nat

instance : ToString Error := ⟨fun e => s!"{e.why.text} (at character {e.place})"⟩

/-- What is wrong, and the source from there on. Its place is only counted when somebody asks. -/
structure Fault where
  why : Malformed
  source : List Char

/-- What a token is. -/
inductive Kind where
  | opening
  | closing
  | id (name : Name)
  | string (bytes : List Byte)
  /-- The id of an annotation, behind its bracket. Only who asks for annotations gets it. -/
  | annotation (id : Name)
  /-- Anything else: a keyword, a number, or what is neither. -/
  | word

structure Token where
  text : String
  kind : Kind
  /-- The source from the token on. -/
  source : List Char

/-- The signs that a reserved token can have besides identifier characters and strings. -/
def isSign (c : Char) : Bool := c == ',' || c == ';' || c == '[' || c == ']' || c == '{' || c == '}'

/-- What is wrong with a string that does not read. -/
def badString : List Char → Malformed
  | [] => .unclosedString
  | '\n' :: _ => .unclosedString
  | '\\' :: 'u' :: '{' :: cs => match toBrace cs with
    | none => .illegalEscape
    | some (digits, rest) => match number? 16 hexdigit? digits with
      | none => .illegalEscape
      | some n => if n < 0xD800 ∨ 0xE000 ≤ n ∧ n < 0x110000 then badString' rest.length rest else .codePoint
  | cs => badString' cs.length cs
where
  badString' : Nat → List Char → Malformed
    | 0, _ => .unclosedString
    | n + 1, cs => match cs with
      | [] | '\n' :: _ => .unclosedString
      | c :: rest => match element? cs with
        | some (_, rest) => badString' n rest
        | none =>
          if c = '\\' then match rest with
            | 'u' :: '{' :: more => match toBrace more with
              | some (digits, _) => if (number? 16 hexdigit? digits).isSome then .codePoint else .illegalEscape
              | none => .illegalEscape
            | _ => .illegalEscape
          else if c = '"' then .unclosedString
          else .controlCharacter

/-- The identifier characters and signs in front, and what stands behind them. -/
def plainRun : List Char → List Char → List Char × List Char
  | acc, c :: cs => if isIdchar c || (isSign c && !(c == ';' && cs.head? == some ';')) then plainRun (c :: acc) cs else (acc, c :: cs)
  | acc, [] => (acc, [])

/-- A string at the beginning of a text, as far as its end: what stands before the first quotation mark that no backslash is in front of. -/
def cutString : (acc : List Char) → List Char → Option (List Char × List Char)
  | acc, '\\' :: c :: cs => cutString (c :: '\\' :: acc) cs
  | acc, '"' :: cs => some (('"' :: acc).reverse, cs)
  | acc, c :: cs => cutString (c :: acc) cs
  | _, [] => none

/-- The string that a text begins with, with its characters, its bytes and what stands behind it. -/
def quoted (inside : List Char) : Except Malformed (List Char × List Byte × List Char) :=
  match cutString ['"'] inside with
  | none => .error (badString inside)
  | some (text, rest) => match string? text with
    | some (bytes, []) => .ok (text, bytes, rest)
    | _ => .error (badString inside)

/-- A sequence of identifier characters, signs and strings: its characters, the first one last, the bytes of its only string if it is one, and what is behind it. -/
def run : (fuel : Nat) → (acc : List Char) → (alone : Option (List Byte)) → List Char → Except Malformed (List Char × Option (List Byte) × List Char)
  | 0, acc, alone, cs => .ok (acc, alone, cs)
  | n + 1, acc, alone, cs => match cs with
    | '"' :: inside => match quoted inside with
      | .ok (text, bytes, rest) => run n (text.reverseAux acc) (if acc.isEmpty then some bytes else none) rest
      | .error why => .error why
    | c :: _ => if isIdchar c || (isSign c && !(c == ';' && cs.tail.head? == some ';')) then
        let (acc', rest) := plainRun acc cs
        run n acc' none rest
      else .ok (acc, alone, cs)
    | [] => .ok (acc, alone, cs)

/-- The name that bytes spell in UTF-8. -/
def nameOf (bytes : List Byte) : Option Name := (String.fromUTF8? ⟨bytes.toArray⟩).map String.toList

/-- What a sequence is. A `$` with nothing behind it, or with a string that is no name, is no identifier, and nothing else either. -/
def kindOf (text : List Char) (alone : Option (List Byte)) : Kind :=
  match alone with
  | some bytes => .string bytes
  | none => match text with
    | '$' :: cs =>
      if !cs.isEmpty && cs.all isIdchar then .id cs
      else match string? cs with
        | some (bytes, []) => match nameOf bytes with
          | some (c :: name) => .id (c :: name)
          | _ => .word
        | _ => .word
    | _ => .word

/-- The id of an annotation and what stands behind it: an error if there is no id. -/
def behindAnnotationId (cs : List Char) : Except Malformed (Name × List Char) :=
  match cs with
  | '"' :: inside => match quoted inside with
    | .ok (_, bytes, rest) => match nameOf bytes with
      | none => .error .utf8
      | some [] => .error .emptyAnnotation
      | some id => .ok (id, rest)
    | .error why => .error why
  | _ =>
    if (cs.head?.map isIdchar).getD false then .ok (cs.takeWhile isIdchar, cs.dropWhile isIdchar) else .error .emptyAnnotation

/-- Whether somebody asks for the tokens of a place: those outside of annotations, and with `keep` those of an annotation that is in no other. -/
def shown (keep : Bool) : (inside : List Nat) → Bool
  | [] => true
  | [_] => keep
  | _ => false

/-- The tokens of a text. `inside` has for each annotation around a place how many brackets are open in it, the innermost first. An annotation is read and thrown away, unless `keep` says that it stays: then it is in
brackets like everything else, with its id in front, and one in it is white space. In an annotation `@` is a sign like others, where no id follows. -/
def tokensFrom (keep : Bool) : (fuel : Nat) → (inside : List Nat) → (acc : List Token) → List Char → Except Fault (List Token)
  | 0, _, _, cs => .error ⟨.unexpectedToken "", cs⟩
  | n + 1, inside, acc, cs =>
    match cs with
    | [] => match inside with
      | [] => .ok acc.reverse
      | _ => .error ⟨.unclosedAnnotation, cs⟩
    | '(' :: ';' :: rest => match behindBlock 0 rest with
      | some rest => tokensFrom keep n inside acc rest
      | none => .error ⟨.unclosedComment, cs⟩
    | '(' :: '@' :: rest => match behindAnnotationId rest with
      | .ok (id, rest) => tokensFrom keep n (0 :: inside) (if inside.isEmpty && keep then ⟨"@" ++ String.ofList id, .annotation id, cs⟩ :: ⟨"(", .opening, cs⟩ :: acc else acc) rest
      | .error why => match inside with
        | [] => .error ⟨why, cs⟩
        | d :: ds => tokensFrom keep n ((d + 1) :: ds) (if shown keep inside then ⟨"(", .opening, cs⟩ :: acc else acc) ('@' :: rest)
    | ';' :: ';' :: rest => tokensFrom keep n inside acc (behindLine rest)
    | '(' :: rest => match inside with
      | [] => tokensFrom keep n [] (⟨"(", .opening, cs⟩ :: acc) rest
      | d :: ds => tokensFrom keep n ((d + 1) :: ds) (if shown keep inside then ⟨"(", .opening, cs⟩ :: acc else acc) rest
    | ')' :: rest => match inside with
      | [] => tokensFrom keep n [] (⟨")", .closing, cs⟩ :: acc) rest
      | 0 :: ds => tokensFrom keep n ds (if shown keep inside then ⟨")", .closing, cs⟩ :: acc else acc) rest
      | (d + 1) :: ds => tokensFrom keep n (d :: ds) (if shown keep inside then ⟨")", .closing, cs⟩ :: acc else acc) rest
    | c :: rest =>
      if c = ' ' ∨ c = '\n' ∨ c = '\t' ∨ c = '\r' then tokensFrom keep n inside acc rest
      else match run (n + 1) [] none cs with
        | .error why => .error ⟨why, cs⟩
        | .ok ([], _, _) => .error ⟨.illegalCharacter, cs⟩
        | .ok (text, alone, rest) => tokensFrom keep n inside (if shown keep inside then ⟨String.ofList text.reverse, kindOf text.reverse alone, cs⟩ :: acc else acc) rest

/-- The tokens of a text, or what is wrong with it. -/
def tokens (source : List Char) (keep : Bool := false) : Except Fault (List Token) := tokensFrom keep (source.length + 1) [] [] source

end Wasm.Text
