import IsoC.Derive
import IsoC.Gen.Grammar
import IsoC.Implementation
import IsoC.Stop
import Unicode.Normalization.Forms

/-!
# From the bytes of a file to preprocessing tokens

The first three phases of translation (C23 5.2.1.2), and the lexical elements (C23 6.4).
-/

namespace IsoC

open Grammar (Rule)

/-- The characters of a file behind phase 2, each with the number of the line that it stood in. -/
structure Source where
  file : String
  characters : Array Char
  lines : Array Nat
deriving Inhabited

/-- Phase 1: the characters of the bytes, with one new-line character for each end of a line (C23 5.2.1.2p1/2). What is no character is undefined where it stands in a name, a comment, a literal or a header name (C23 5.3.2p2/3), and
everywhere else, too (C23 5.3.1p3/15, 5.3.1p3/13). -/
def charactersOf (profile : Profile) (bytes : List UInt8) : Except Stop (List Char) :=
  match profile.characters.ofSource bytes with
  | some characters => .ok characters
  | none => undefined "5.3.2" 2

/-- Phase 2: a backslash right in front of the end of a line goes, and the end of the line with it. Only the last one of a line can (C23 5.2.1.2p1/3, 5.2.1.2p1/4). -/
def spliced : List Char → (line : Nat) → List (Char × Nat)
  | '\\' :: '\n' :: rest, line => spliced rest (line + 1)
  | '\n' :: rest, line => ('\n', line) :: spliced rest (line + 1)
  | c :: rest, line => (c, line) :: spliced rest line
  | [], _ => []

/-- A file that isn't empty ends in a new-line character without a backslash in front of it (C23 5.2.1.2p1/5). -/
def endsRight (characters : List Char) : Bool :=
  match characters.reverse with
  | [] => true
  | '\n' :: '\\' :: _ => false
  | '\n' :: _ => true
  | _ => false

/-- C23 6.10.6p2 -/
def sourceOf (profile : Profile) (file : String) (bytes : List UInt8) : Except Stop Source := do
  let characters ← charactersOf profile bytes
  if !endsRight characters then
    undefined "5.2.1.2" 1
  let all := spliced characters 1
  return ⟨file, (all.map (·.1)).toArray, (all.map (·.2)).toArray⟩

/-- What a preprocessing token is (C23 6.4.1p3/4, 6.4.1p3/3). -/
inductive TokenKind where
  | headerName
  | identifier
  | number
  | character
  | string
  | punctuator
  /-- A universal character name alone. -/
  | universal
  /-- Any other character that isn't white space. -/
  | other
  /-- The end of a line, which is white space and ends a directive (C23 5.2.1.2p1/9, 6.10.1p3). -/
  | newLine
  /-- What stands for an argument without tokens while `##` is done (C23 6.10.5.4p2). -/
  | placemarker
deriving DecidableEq, Repr, Inhabited, Hashable

structure Token where
  kind : TokenKind
  /-- How it is spelled. -/
  text : String
  file : String := ""
  line : Nat := 0
  /-- Whether white space stands in front of it, a comment too (C23 6.4.1p3/7). -/
  hasSpace : Bool := false
  /-- The pragmas of the standard that stand in front of it, each with its argument (C23 6.10.8p2). -/
  pragmas : List (String × String) := []
  /-- Whether it is the name of a macro that isn't replaced any more (C23 6.10.5.5p2/3). -/
  isSpent : Bool := false
  /-- How it was spelled, where a name has universal character names in it: `text` has the characters that these designate, so that both are the same name (C23 6.4.4p4/1, 6.4.3.1p14/1). -/
  spelling : Option String := none
  /-- On how many more lines its characters stand, or those up to the end of its line. -/
  more : Nat := 0
  /-- Whether a vertical tab or a form feed follows it in its line. -/
  hasOddSpace : Bool := false
deriving DecidableEq, Repr, Inhabited

instance : ToString Token := ⟨(·.text)⟩

/-- A token as the program has it, with the white space in front. -/
def Token.spelled (token : Token) : String := token.spelling.getD token.text

/-- The white-space characters but for the end of a line (C23 6.4.1p3/6). -/
def isBlank (c : Char) : Bool :=
  c = ' ' || c = '\t' || c = '\x0b' || c = '\x0c'

/-- The value of a hexadecimal digit (C23 6.4.5.2p4). -/
def hexadecimalValue (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

/-- The code point of a universal character name that stands here, and how many characters that takes (C23 6.4.4p4/1, 6.4.4p3). -/
def universalAt (characters : Array Char) (at_ : Nat) : Option (Nat × Nat) := do
  guard (characters[at_]? = some '\\')
  let count ← match characters[at_ + 1]? with
    | some 'u' => some 4
    | some 'U' => some 8
    | _ => none
  let digits ← (List.range count).mapM fun i => characters[at_ + 2 + i]?.bind hexadecimalValue
  return (digits.foldl (fun value digit => 16 * value + digit) 0, count + 2)

/-- Whether an identifier can begin with a character, or go on with it: what has the property XID_Start or XID_Continue (C23 6.4.3.1p2, 6.4.3.1p3/1, 6.4.3.1p3/3), and a `$` where the profile has it. -/
def isIdentifierStart (profile : Profile) (code : Nat) : Bool :=
  profile.characters.unicode.isXidStart code || (code = 0x24 && profile.characters.hasDollar)

/-- C23 6.4.3.1p3/2 -/
def isIdentifierContinue (profile : Profile) (code : Nat) : Bool :=
  profile.characters.unicode.isXidContinue code || (code = 0x24 && profile.characters.hasDollar)

/-- The basic character set (C23 5.3.1p3/1 to 5.3.1p3/10): the letters, the digits, 32 graphic characters and three more, the space, and the control characters that are white space. -/
def basicCharacters : List Char :=
  "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789!\"#%&'()*+,-./:;<=>?[\\]^_{|}~@$` \t\x0b\x0c\n".toList

/-- The grammar of tokens, by their characters. -/
def lexicalGrammar : Grammar Rule where
  rules := Rule.all.toArray
  number := Rule.ctorIdx
  ways := Rule.ways
  keyOfWord text := (text.toList.head?.map (·.val.toUInt64)).getD 0

/-- What each rule of it can begin with. -/
def lexicalTables : Tables := lexicalGrammar.tables

/-- Where a word ends that stands here. -/
def matchesHere (characters : Array Char) : List Char → Nat → Option Nat
  | [], at_ => some at_
  | c :: rest, at_ => if characters[at_]? = some c then matchesHere characters rest (at_ + 1) else none

/-- What the productions say in words, by the numbers that `Gen/Grammar.lean` gives them. -/
def lexicalProse (profile : Profile) (characters : Array Char) (number at_ : Nat) : Option Nat := do
  let c ← characters[at_]?
  let other (ends : List Char) : Option Nat := if ends.contains c then none else some (at_ + 1)
  match number with
  -- A universal character name, or a character that isn't white space, that can't be anything else (C23 6.4.1p1).
  | 1 => (universalAt characters at_).map fun (_, length) => at_ + length
  | 2 => if c = '\n' || isBlank c then none else some (at_ + 1)
  -- Those in an identifier (C23 6.4.3.1p1).
  | 3 => if isIdentifierStart profile c.toNat then some (at_ + 1) else none
  | 4 => (universalAt characters at_).bind fun (code, length) => if isIdentifierStart profile code then some (at_ + length) else none
  | 5 => if isIdentifierContinue profile c.toNat then some (at_ + 1) else none
  | 6 => (universalAt characters at_).bind fun (code, length) => if isIdentifierContinue profile code then some (at_ + length) else none
  -- Those in a character constant, a string literal and the two forms of a header name.
  | 7 => other ['\'', '\\', '\n']
  | 8 => other ['"', '\\', '\n']
  | 9 => other ['\n', '>']
  | 10 => other ['\n', '"']
  | _ => none

/-- Characters that are read by the productions for tokens. The context is whether a header name can stand here (C23 6.4.1p4/2). -/
def lexical (profile : Profile) (characters : Array Char) : Reading Rule Bool where
  toGrammar := lexicalGrammar
  tables := lexicalTables
  size := characters.size
  key at_ := (characters[at_]?.map (·.val.toUInt64)).getD 0xFFFFFFFFFFFFFFFF
  word text at_ := matchesHere characters text.toList at_
  prose := lexicalProse profile characters
  enter rule allowsHeader _ := if rule = .headerName ∧ ¬allowsHeader then .refuse else .keep

/-- Where a comment that begins here ends: in front of the end of the line, or behind `*/` (C23 6.4.10). One without an end is undefined (C23 5.2.1.2p1/7, 6.4.10p1/1, 6.4.10p1/2, 6.4.10p2/1, 6.4.10p2/2). -/
def commentAt (characters : Array Char) (at_ : Nat) : Option (Except Stop Nat) :=
  let rec line (fuel at_ : Nat) : Nat :=
    match fuel with
    | 0 => at_
    | fuel + 1 => match characters[at_]? with
      | none | some '\n' => at_
      | some _ => line fuel (at_ + 1)
  let rec block (fuel at_ : Nat) : Except Stop Nat :=
    match fuel with
    | 0 => undefined "5.2.1.2" 1
    | fuel + 1 => match characters[at_]?, characters[at_ + 1]? with
      | some '*', some '/' => .ok (at_ + 2)
      | none, _ => undefined "5.2.1.2" 1
      | _, _ => block fuel (at_ + 1)
  match characters[at_]?, characters[at_ + 1]? with
  | some '/', some '/' => some (.ok (line characters.size at_))
  | some '/', some '*' => some (block (characters.size + 1) (at_ + 2))
  | _, _ => none

/-- Whether a header name can stand behind these tokens of a line, the last one first: behind `#include` and `#embed`, and behind the parenthesis of `__has_include` and `__has_embed` (C23 6.4.1p4/2, 6.4.8p3/3). -/
def allowsHeader : List Token → Bool
  | [name, sharp] => (sharp.text = "#" || sharp.text = "%:") && (name.text = "include" || name.text = "embed")
  | open_ :: name :: _ => open_.text = "(" && (name.text = "__has_include" || name.text = "__has_embed")
  | _ => false

/-- The category that each way of `preprocessing-token` is (C23 6.4.1p1). -/
def kindOfWay : Nat → TokenKind
  | 0 => .headerName
  | 1 => .identifier
  | 2 => .number
  | 3 => .character
  | 4 => .string
  | 5 => .punctuator
  | 6 => .universal
  | _ => .other

/-- C23 6.4.8p3/1, 6.4.8p3/2: characters that must not stand in a header name of either form. -/
def isHeaderNameOpen (text : String) : Bool :=
  let inside := ((text.drop 1).dropEnd 1).toString
  let has (part : String) := (inside.splitOn part).length > 1
  has "'" || has "\\" || has "//" || has "/*" || (text.startsWith "<" && has "\"")

/-- What can be said of a token as soon as it is read (C23 6.4.1p2/2, 6.4.4p2/1 to 6.4.4p2/4). -/
def checkToken (profile : Profile) (token : Token) : Except Stop Unit := do
  match token.kind with
  -- A quotation mark without the other one (C23 6.4.1p3/5).
  | .other => if token.text = "'" || token.text = "\"" then undefined "6.4.1" 3
  | .headerName => if isHeaderNameOpen token.text then undefined "6.4.8" 3
  | .identifier =>
    let codes := codesOf token.text.toList.toArray 0 (token.text.length + 1)
    for (code, isUniversal) in codes do
      if isUniversal then checkUniversal code
    -- Normalization Form C (C23 6.4.3.1p3/4).
    if codes.any (fun (code, _) => 0x7f < code) && !profile.characters.unicode.isNormalized .nfc (codes.map (·.1)) then undefined "6.4.3.1" 3
  | .universal =>
    if let some (code, _) := universalAt token.text.toList.toArray 0 then checkUniversal code
    -- One by itself has to be a token of another kind (C23 6.4.1p2/2).
    refuse "6.4.1" 2
  | _ => pure ()
where
  codesOf (characters : Array Char) (at_ : Nat) : Nat → List (Nat × Bool)
    | 0 => []
    | fuel + 1 =>
      match universalAt characters at_, characters[at_]? with
      | some (code, length), _ => (code, true) :: codesOf characters (at_ + length) fuel
      | none, some c => (c.toNat, false) :: codesOf characters (at_ + 1) fuel
      | none, none => []
  /-- C23 6.4.4p2: no half of a surrogate pair, nothing behind the last code point, and outside of a literal no control character and none of the basic character set. -/
  checkUniversal (code : Nat) : Except Stop Unit := do
    if (0xD800 ≤ code ∧ code ≤ 0xDFFF) ∨ 0x10FFFF < code then refuse "6.4.4" 2
    if code < 0x20 ∨ (0x7f ≤ code ∧ code < 0xa0) ∨ basicCharacters.contains (Char.ofNat code) then refuse "6.4.4" 2

/-- A name with the characters that its universal character names designate (C23 6.4.4p4). -/
def designated (characters : Array Char) : (fuel : Nat) → (at_ : Nat) → List Char
  | 0, _ => []
  | fuel + 1, at_ =>
    match universalAt characters at_, characters[at_]? with
    | some (code, length), _ => Char.ofNat code :: designated characters fuel (at_ + length)
    | none, some c => c :: designated characters fuel (at_ + 1)
    | none, none => []

/-- The same name by its characters (C23 6.4.4p4/1). -/
def Token.named (token : Token) : Token :=
  if token.kind ≠ .identifier || !token.text.toList.contains '\\' then token
  else let characters := token.text.toList.toArray; { token with text := String.ofList (designated characters characters.size 0), spelling := some token.text }

/-- Where a name ends that has only basic letters, digits and underscores. None where the characters behind it can make it longer or another token: a quotation mark, `\`, `$`, and everything that isn't basic. By the productions it is an
identifier then, and nothing else (C23 6.4.1p1, 6.4.3.1p1, 6.4.3.1p2/3), so that they need not be asked for the most frequent of all tokens. -/
def plainNameAt (characters : Array Char) (at_ : Nat) : Option Nat :=
  let isLetter (c : Char) : Bool := ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || c = '_'
  let rec stop (fuel at_ : Nat) : Option Nat :=
    match fuel with
    | 0 => none
    | fuel + 1 => match characters[at_]? with
      | none => some at_
      | some c => if isLetter c || ('0' ≤ c && c ≤ '9') then stop fuel (at_ + 1) else if c.toNat < 128 && c ≠ '\\' && c ≠ '$' && c ≠ '"' && c ≠ '\'' then some at_ else none
  if (characters[at_]?).any isLetter then stop (characters.size + 1) at_ else none

/-- Phase 3: a file as preprocessing tokens, with the end of each line (C23 5.2.1.2p1/6). Each one is the longest that the characters from there on can be (C23 6.4.1p4/1). A comment is white space (C23 5.2.1.2p1/8, 6.4.1p3/8, 6.4.9p2,
6.10.6p7/1 to 6.10.6p7/3). -/
def tokensOf (profile : Profile) (source : Source) : Except Stop (List Token) :=
  let lang := lexical profile source.characters
  let text (start stop : Nat) : String := String.ofList (source.characters.extract start stop).toList
  let rec go (fuel at_ : Nat) (hasSpace : Bool) (line found : List Token) : Except Stop (List Token) :=
    match fuel with
    | 0 => .ok found.reverse
    | fuel + 1 =>
      match source.characters[at_]? with
      | none => .ok found.reverse
      | some '\n' => go fuel (at_ + 1) false [] ({ kind := .newLine, text := "\n", file := source.file, line := source.lines.getD at_ 0, hasSpace } :: found)
      | some c =>
        if isBlank c then
          let isOdd := c = '\x0b' || c = '\x0c'
          go fuel (at_ + 1) true line (if isOdd && !line.isEmpty then (match found with | last :: rest => { last with hasOddSpace := true } :: rest | [] => []) else found)
        else match commentAt source.characters at_ with
          | some (.ok stop) => go fuel stop true line found
          | some (.error why) => .error why
          | none => do
            -- In those places a header name is preferred to a string literal (C23 6.4.1p4/3).
            let header := if allowsHeader line then (lang.parseFrom .headerName at_ true).toOption else none
            let (kind, stop) ← match header with
              | some (_, stop, _) => .ok (TokenKind.headerName, stop)
              | none => match plainNameAt source.characters at_ with
                | some stop => .ok (.identifier, stop)
                | none => match lang.parseFrom .preprocessingToken at_ false with
                  | .ok (.node _ way _, stop, _) => .ok (kindOfWay way, stop)
                  | _ => refuse "6.4.1" 1
            let line_ := source.lines.getD at_ 0
            let token : Token := { kind, text := text at_ stop, file := source.file, line := line_, hasSpace, more := source.lines.getD (stop - 1) line_ - line_ }
            checkToken profile token
            let token := token.named
            go fuel stop false (token :: line) (token :: found)
  go (source.characters.size + 1) 0 false [] []

end IsoC
