import IsoC.Conversions
import IsoC.Lexical

/-!
# Tokens

What a preprocessing token becomes in phase 7 of translation (C23 5.2.1.2p1/19), and what the constants among them are (C23 6.4.5).
-/

namespace IsoC

open Grammar (Rule)

/-- A punctuator by its usual spelling: six have another one, and behave the same (C23 6.4.7p3). -/
def usualSpelling : String → String
  | "<:" => "["
  | ":>" => "]"
  | "<%" => "{"
  | "%>" => "}"
  | "%:" => "#"
  | "%:%:" => "##"
  | own => own

/-- The keywords, and the other spellings that some have (C23 6.4.2p1, 6.4.2p3). -/
def keywords : List String :=
  (Rule.ways .keyword).filterMap fun
    | [.word text] => some text
    | _ => none

def alternateKeywords : List (String × String) :=
  [("_Bool", "bool"), ("_Static_assert", "static_assert"), ("_Thread_local", "thread_local"), ("_Alignof", "alignof"), ("_Alignas", "alignas")]

/-- The keyword that an identifier is, if it is one. They are told apart by case, too (C23 6.4.2p2/1). -/
def keyword? (text : String) : Option String :=
  match alternateKeywords.lookup text with
  | some usual => some usual
  | none => if keywords.contains text then some text else none

/-- What a token is (C23 6.4.1p3/2). -/
inductive Category where
  | keyword
  | identifier
  | constant
  | string
  | punctuator
deriving DecidableEq, Repr, Inhabited, Hashable

/-- A token of phase 7. -/
structure Lexeme where
  category : Category
  /-- Its spelling; that of a keyword or a punctuator is the usual one. -/
  text : String
  file : String
  line : Nat
  /-- The pragmas of the standard that stand in front of it, and their arguments (C23 6.10.8p2). -/
  pragmas : List (String × String) := []
  /-- The string literals right behind a string literal, which are one with it. -/
  more : List String := []
deriving DecidableEq, Repr, Inhabited

/-- All of some characters by a rule for tokens. -/
def readWhole (profile : Profile) (rule : Rule) (text : String) : Option (Array Char × Tree Rule) :=
  let characters := text.toList.toArray
  match (lexical profile characters).parse rule false with
  | .ok (tree, _) => some (characters, tree)
  | .error _ => none

/-- A floating constant without one of the suffixes that Annex H adds (C23 H.5.2p2/1): a letter, a width, and perhaps `x`. -/
def withoutSuffix (text : String) : Option String :=
  let back := text.toList.reverse
  let back := match back with
    | 'x' :: rest => rest
    | other => other
  match back.dropWhile Char.isDigit with
  | c :: rest => if back.head?.any Char.isDigit && ['f', 'F', 'd', 'D'].contains c then some (String.ofList rest.reverse) else none
  | [] => none

/-- Whether a name is that of a type of Annex H that there is (C23 H.5.1p1, H.7p2). -/
def isFurther (profile : Profile) (text : String) : Bool := (text.startsWith "_Float" || text.startsWith "_Decimal") && profile.floating.further.any (·.words = text)

/-- Phase 7 for one preprocessing token: it has to have the form of a token (C23 6.4.1p2/1). `inAttribute` is whether it stands where the name of an attribute does, which no keyword is (C23 6.4.3.1p6). -/
def lexemeOf (profile : Profile) (token : Token) (inAttribute : Bool) : Except Stop Lexeme := do
  let made (category : Category) (text : String) : Lexeme := { category, text, file := token.file, line := token.line, pragmas := token.pragmas }
  match token.kind with
  | .identifier =>
    match keyword? token.text with
    | some usual => return if inAttribute then made .identifier token.text else made .keyword usual
    -- C23 H.5.1p1
    | none => return made (if !inAttribute && isFurther profile token.text then .keyword else .identifier) token.text
  | .number =>
    -- All of it has to be a constant; what it is, is asked when it is used (C23 6.4.9p4).
    if (readWhole profile .constant token.text).isSome then return made .constant token.text
    if ((withoutSuffix token.text).bind (readWhole profile .floatingConstant)).isSome then return made .constant token.text
    refuse "6.4.1" 2
  | .character => return made .constant token.text
  | .string => return made .string token.text
  | .punctuator => return made .punctuator (usualSpelling token.text)
  | _ => refuse "6.4.1" 2

/-- Phase 6: string literals that stand next to each other are one (C23 5.2.1.2p1/17). -/
def joined : List Lexeme → List Lexeme
  | [] => []
  | first :: rest =>
    match first.category, joined rest with
    | .string, second :: others => if second.category = .string then { first with more := second.text :: second.more } :: others else first :: second :: others
    | _, rest => first :: rest

/-- Phase 7 for all of them. The names of attributes stand in two brackets, in front, and behind a comma or `::` that isn't in the argument of one (C23 6.7.13.2p1). -/
def lexemesOf (profile : Profile) (tokens : List Token) : Except Stop (List Lexeme) :=
  let rec go : List Token → (inside : Option Nat) → (before : String) → List Lexeme → Except Stop (List Lexeme)
    | [], _, _, found => .ok found.reverse
    | token :: rest, inside, before, found => do
      let text := usualSpelling token.text
      let isPunctuator := token.kind = .punctuator
      let isName := inside = some 0 && (before = "[" || before = "," || before = "::")
      let own ← lexemeOf profile token isName
      let inside :=
        if !isPunctuator then inside
        else match inside with
          | none => if text = "[" && (rest.head?.map fun next => usualSpelling next.text = "[" && next.kind = .punctuator) = some true then some 0 else none
          | some depth =>
            if text = "(" || text = "{" || (text = "[" && before != "[") then some (depth + 1)
            else if text = ")" || text = "}" then some (depth - 1)
            else if text = "]" then (if depth = 0 then none else some (depth - 1))
            else some depth
      go rest inside (if isPunctuator then text else "") (own :: found)
  (go tokens none "" []).map joined

/-! ## Constants -/

/-- The digits of a number without the separators (C23 6.4.5.2p2/4). -/
def digitsOf (characters : Array Char) (start stop : Nat) : List Nat :=
  (characters.extract start stop).toList.filterMap hexadecimalValue

/-- The first digit is the most significant one (C23 6.4.5.2p5/2). -/
def valueOf (base : Nat) (digits : List Nat) : Nat :=
  digits.foldl (fun value digit => base * value + digit) 0

def Tree.range {Rule : Type} : Tree Rule → Nat × Nat
  | .part start stop => (start, stop)
  | .node _ _ children => children.attach.foldl
      (fun (found : Option (Nat × Nat)) ⟨child, _⟩ =>
        match child with
        | .missing => found
        | child => let (start, stop) := child.range; some ((found.map (·.1)).getD start, stop)) none |>.getD (0, 0)
  | .missing => (0, 0)
termination_by tree => tree
decreasing_by
  all_goals simp_wf
  have := List.sizeOf_lt_of_mem ‹_ ∈ children›
  omega

/-- The integer constant that some text is: its value, whether its digits are decimal, and its suffix. -/
def integerConstant? (profile : Profile) (text : String) : Option (Nat × Bool × String) := do
  let (characters, tree) ← readWhole profile .integerConstant text
  let .node _ way [digits, suffix] := tree | none
  let (start, stop) := digits.range
  let (from_, upTo) := suffix.range
  let suffix := match suffix with
    | .missing => ""
    | _ => String.ofList (characters.extract from_ upTo).toList
  -- C23 6.4.5.2p4, 6.4.5.2p5/1: a prefix says what the base is.
  let (base, skipped) := match way with
    | 0 => (10, 0)
    | 1 => (8, 0)
    | 2 => (16, 2)
    | _ => (2, 2)
  return (valueOf base (digitsOf characters (start + skipped) stop), way = 0, suffix)

/-- How a character constant or a string literal is encoded, by what stands in front of it (C23 6.4.5.5p2, 6.4.6p3). -/
inductive Encoding where
  | ordinary
  | utf8
  | utf16
  | utf32
  | wide
deriving DecidableEq, Repr, Inhabited, Hashable

/-- What stands between the quotation marks: characters, and values that are given by an escape sequence. -/
inductive Element where
  | character (c : Char)
  | value (n : Nat)
  /-- `\a`, `\b`, `\f`, `\n`, `\r`, `\t` and `\v`, by their places in this order. -/
  | alphabetic (number : Nat)
deriving DecidableEq, Repr, Inhabited

/-- The encoding of a literal and what it has between its quotation marks. -/
def literalOf (text : String) : Encoding × List Char :=
  let (encoding, rest) := match text.toList with
    | 'u' :: '8' :: rest => (Encoding.utf8, rest)
    | 'u' :: rest => (.utf16, rest)
    | 'U' :: rest => (.utf32, rest)
    | 'L' :: rest => (.wide, rest)
    | rest => (.ordinary, rest)
  (encoding, rest.tail.dropLast)

/-- The elements of a literal (C23 6.4.5.5p3 to 6.4.5.5p8). Each octal and each hexadecimal escape sequence is as long as it can be (C23 6.4.5.5p7). -/
def elementsOf (fuel : Nat) (characters : List Char) : Except Stop (List Element) := do
  match fuel, characters with
  | 0, _ | _, [] => return []
  | fuel + 1, '\\' :: c :: rest =>
    let simple (own : Element) := do return own :: (← elementsOf fuel rest)
    match "abfnrtv".toList.findIdx? (· = c) with
    | some number => simple (.alphabetic number)
    | none =>
      if c = 'x' then
        let digits := rest.takeWhile fun c => (hexadecimalValue c).isSome
        return .value (valueOf 16 (digits.filterMap hexadecimalValue)) :: (← elementsOf fuel (rest.drop digits.length))
      else if c = 'u' || c = 'U' then
        match universalAt characters.toArray 0 with
        | none => refuse "6.4.1" 1
        | some (code, length) =>
          -- C23 6.4.4p2
          if (0xD800 ≤ code ∧ code ≤ 0xDFFF) ∨ 0x10FFFF < code then refuse "6.4.4" 2
          return .character (Char.ofNat code) :: (← elementsOf fuel (characters.drop length))
      else if '0' ≤ c ∧ c ≤ '7' then
        let digits := (c :: rest).take 3 |>.takeWhile fun c => '0' ≤ c ∧ c ≤ '7'
        return .value (valueOf 8 (digits.filterMap hexadecimalValue)) :: (← elementsOf fuel ((c :: rest).drop digits.length))
      -- `\'`, `\"`, `\?` and `\\`
      else simple (.character c)
  | fuel + 1, c :: rest => return .character c :: (← elementsOf fuel rest)

/-- The numbers that an element is in an encoding: bytes, or code units (C23 6.2.9, 6.4.6p6). -/
def unitsOf (profile : Profile) (encoding : Encoding) (element : Element) : List Nat :=
  match element with
  | .value n => [n]
  | .alphabetic number => [profile.characters.alphabeticEscapes.getD number 0]
  | .character c =>
    let code := c.toNat
    match encoding with
    | .ordinary => (profile.characters.literal c).map (·.toNat)
    | .utf8 => (String.singleton c).toUTF8.toList.map (·.toNat)
    | .utf16 => if code < 0x10000 then [code] else [0xD800 + (code - 0x10000) / 0x400, 0xDC00 + (code - 0x10000) % 0x400]
    | .utf32 => [code]
    | .wide => profile.characters.wide c

/-- The type of the elements of a string literal, and of a character constant with a prefix (C23 6.4.5.5p12 to 6.4.5.5p15, 6.4.6p6). `char8_t` is `unsigned char` (C23 7.30.1p3). -/
def Encoding.type (profile : Profile) : Encoding → IntegerType
  | .ordinary => .char
  | .utf8 => .unsignedChar
  | .utf16 => profile.integers.characters16
  | .utf32 => profile.integers.characters32
  | .wide => profile.integers.wideCharacters

/-- A value that an octal or a hexadecimal escape sequence gives has to fit into the unsigned type that corresponds to the element's (C23 6.4.5.5p9). -/
def checkElement (profile : Profile) (encoding : Encoding) (element : Element) : Except Stop Unit := do
  match element with
  | .value n => if 2 ^ profile.integers.width (encoding.type profile) ≤ n then refuse "6.4.5.5" 9
  | _ => pure ()

/-- The value of a character constant, and its type (C23 6.4.5.5p10 to 6.4.5.5p15). -/
def characterConstant (profile : Profile) (text : String) : Except Stop (Int × IntegerType) := do
  let (encoding, inside) := literalOf text
  let elements ← elementsOf inside.length inside
  for element in elements do checkElement profile encoding element
  let units := elements.map (unitsOf profile encoding)
  match encoding, units with
  | .ordinary, [[unit]] =>
    -- As an object of type `char` has it (C23 6.4.5.5p11/4).
    let width := profile.integers.byteBits
    return (if profile.integers.isCharSigned && 2 ^ (width - 1) ≤ unit then (unit : Int) - 2 ^ width else unit, .int)
  | .ordinary, _ => return (profile.characters.several units.flatten, .int)
  | .wide, [[unit]] => return (wrapped unit, encoding.type profile)
  | .wide, _ => return (wrapped (profile.characters.severalWide units.flatten), encoding.type profile)
  -- One character that is one code unit (C23 6.4.5.5p10).
  | _, [[unit]] => return (unit, encoding.type profile)
  | _, _ => refuse "6.4.5.5" 10
where
  wrapped (unit : Nat) : Int :=
    let type := profile.integers.wideCharacters
    let width := profile.integers.width type
    if profile.integers.isSigned type && 2 ^ (width - 1) ≤ unit then (unit : Int) - 2 ^ width else unit

end IsoC
