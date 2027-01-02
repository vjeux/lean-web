import Unicode.Table

/-!
# UTF-8, UTF-16 and UTF-32 (chapter 3, §3.8 and §3.9)

What a text is as code units of 8, 16 or 32 bits, and back: which sequences are well-formed, what of the others is ill-formed, and one U+FFFD for each maximal subpart of that (§3.9.6), as the Encoding Standard has it too. Code units are numbers, so that the same functions take the units of a string of
JavaScript and the bytes of a file. Definitions are cited by their numbers, `D92`.

There are two ways here to say what is well-formed: `EncodingForm.encode`, by which each scalar value has one sequence (D90 to D92, tables 3-5 and 3-6), and `EncodingForm.follow`, by which of a sequence one unit after the other is taken (table 3-7). That they say the same of every text is in `Unicode.Encoding.Laws`.
-/

namespace Unicode

/-! ## Surrogates (§3.8) and scalar values -/

/-- D71 and D72, a high surrogate, as a code point and as a code unit of 16 bits. [Unicode Standard: 3.8/prose-1, prose-2] -/
def isHighSurrogate (c : Nat) : Bool := Nat.ble 0xD800 c && Nat.ble c 0xDBFF

/-- D73 and D74, a low surrogate. [Unicode Standard: 3.8/prose-3, prose-4] -/
def isLowSurrogate (c : Nat) : Bool := Nat.ble 0xDC00 c && Nat.ble c 0xDFFF

/-- D75, whether two code units are a surrogate pair. [Unicode Standard: 3.8/prose-7] -/
def isSurrogatePair (high low : Nat) : Bool := isHighSurrogate high && isLowSurrogate low

/-- D76, a Unicode scalar value: a code point that is no surrogate. [Unicode Standard: 3.2.1/requirement-1; 3.9/prose-2] -/
def isScalarValue (c : Nat) : Bool := Nat.blt c codePoints && !isHighSurrogate c && !isLowSurrogate c

/-- The three encoding forms, D90 to D92. -/
inductive EncodingForm where
  | utf8
  | utf16
  | utf32
deriving Repr, DecidableEq, Inhabited

namespace EncodingForm

/-! ## Code units of a scalar value -/

/-- How many numbers a code unit can be: it has 8, 16 or 32 bits. -/
def unitCount : EncodingForm → Nat
  | utf8 => 0x100
  | utf16 => 0x10000
  | utf32 => 0x100000000

/-- D80 to D83, a Unicode string of 8, of 16 or of 32 bits: whether each number is a code unit of the form. Nothing is said of what the units are together. [Unicode Standard: 3.9/prose-16, requirement-7/1, 2, prose-17, prose-18, prose-19] -/
def isString (form : EncodingForm) (units : List Nat) : Bool := units.all (Nat.blt · form.unitCount)

/-- The code units of a scalar value, D79: by D90 the value itself; by D91 and table 3-5 itself or a surrogate pair, for which 10000 is taken away and ten bits go into each of the two; by D92 and table 3-6 one to four bytes, with six bits in each but the first one. [Unicode Standard: 3.9/prose-10; 3.9.1/prose-1; 3.9.2/prose-1; 3.9.3/prose-1] -/
def encodeValue (form : EncodingForm) (c : Nat) : List Nat := match form with
  | utf32 => [c]
  | utf16 => if c < 0x10000 then [c] else [0xD800 + (c - 0x10000) / 0x400, 0xDC00 + (c - 0x10000) % 0x400]
  | utf8 =>
    if c < 0x80 then [c]
    else if c < 0x800 then [0xC0 + c / 0x40, 0x80 + c % 0x40]
    else if c < 0x10000 then [0xE0 + c / 0x1000, 0x80 + c / 0x40 % 0x40, 0x80 + c % 0x40]
    else [0xF0 + c / 0x40000, 0x80 + c / 0x1000 % 0x40, 0x80 + c / 0x40 % 0x40, 0x80 + c % 0x40]

/-- The code units of a text of scalar values. What isn't one has no sequence (§3.9/requirement-5), so there is none for a text with a surrogate in it. [Unicode Standard: 3.9/requirement-5/2] -/
def encode? (form : EncodingForm) (text : List Nat) : Option (List Nat) := if text.all isScalarValue then some (text.flatMap form.encodeValue) else none

/-! ## The beginning of a sequence, unit by unit -/

/-- What is known after some units of a well-formed sequence for one scalar value: its value, or what can come next: a unit from `low` to `high`, whose distance from `base` is added to what was there times `factor`, and how many more units with the usual range there are after it. -/
inductive Begun where
  /-- The units were a whole sequence, for this value. -/
  | whole (c : Nat)
  /-- They are a part of one. -/
  | part (found low high base factor more : Nat)
deriving Repr, DecidableEq

/-- What a first code unit begins, if a well-formed sequence can begin with it: table 3-7 for UTF-8, whose second bytes have four ranges of their own; D91 and §3.9.2/prose-3 for UTF-16; D90, §3.9.1/prose-3 and §3.9.1/prose-4 for UTF-32. [Unicode Standard: 3.9.1/prose-3, prose-4; 3.9.2/prose-3; 3.9.3/table-2] -/
def first (form : EncodingForm) (unit : Nat) : Option Begun := match form with
  | utf32 => if isScalarValue unit then some (.whole unit) else none
  | utf16 =>
    if isHighSurrogate unit then some (.part (0x40 + (unit - 0xD800)) 0xDC00 0xDFFF 0xDC00 0x400 0)
    else if isLowSurrogate unit || Nat.ble 0x10000 unit then none else some (.whole unit)
  | utf8 =>
    if unit ≤ 0x7F then some (.whole unit)
    else if unit < 0xC2 then none
    else if unit ≤ 0xDF then some (.part (unit - 0xC0) 0x80 0xBF 0x80 0x40 0)
    else if unit = 0xE0 then some (.part 0 0xA0 0xBF 0x80 0x40 1)
    else if unit = 0xED then some (.part 0xD 0x80 0x9F 0x80 0x40 1)
    else if unit ≤ 0xEF then some (.part (unit - 0xE0) 0x80 0xBF 0x80 0x40 1)
    else if unit = 0xF0 then some (.part 0 0x90 0xBF 0x80 0x40 2)
    else if unit ≤ 0xF3 then some (.part (unit - 0xF0) 0x80 0xBF 0x80 0x40 2)
    else if unit = 0xF4 then some (.part 4 0x80 0x8F 0x80 0x40 2)
    else none

/-- What one unit more makes of a beginning, if it goes on. -/
def Begun.next (unit : Nat) : Begun → Option Begun
  | .whole _ => none
  | .part found low high base factor more =>
    if Nat.ble low unit && Nat.ble unit high then
      let found := found * factor + (unit - base)
      match more with
      | 0 => some (.whole found)
      | more + 1 => some (.part found 0x80 0xBF 0x80 0x40 more)
    else none

/-- What a unit makes of what was there before it, if that was nothing or a part of a sequence. -/
def step (form : EncodingForm) (begun : Option Begun) (unit : Nat) : Option Begun := match begun with
  | none => form.first unit
  | some begun => begun.next unit

/-- How far a text of code units goes along a well-formed sequence: of `count` units what they are, and how many there were. It stops at the end of a sequence (D85a) and before a unit that doesn't go on. -/
def follow (form : EncodingForm) (begun : Option Begun) (count : Nat) : (units : List Nat) → Option Begun × Nat
  | [] => (begun, count)
  | unit :: units => match form.step begun unit with
    | none => (begun, count)
    | some (.whole c) => (some (.whole c), count + 1)
    | some begun => follow form (some begun) (count + 1) units

/-! ## Any sequence -/

/-- What some code units are, from the beginning on: a scalar value with a minimal well-formed sequence (D85a), or a maximal subpart of an ill-formed one (D93b), each with how many units it has. [Unicode Standard: 3.9/prose-26] -/
inductive Piece where
  | value (c length : Nat)
  | illFormed (length : Nat)
deriving Repr, DecidableEq

/-- The value of a piece that is well-formed. -/
def Piece.value? : Piece → Option Nat
  | .value c _ => some c
  | .illFormed _ => none

/-- The piece at the beginning of some units. Where no well-formed sequence begins (D93a), it is as many units as could have been the beginning of one, and one at least (§3.9.6/prose-5 to §3.9.6/prose-7). [Unicode Standard: 3.9/prose-26; 3.9.6/prose-5] -/
def pieceAtStart (form : EncodingForm) (units : List Nat) : Piece := match form.follow none 0 units with
  | (some (.whole c), length) => .value c length
  | (_, length) => .illFormed (max 1 length)

/-- How many units a piece has. -/
def Piece.length : Piece → Nat
  | .value _ length | .illFormed length => length

/-- The pieces of a code unit sequence (§3.9/prose-30), one after the other (§3.9.6/prose-10 to §3.9.6/prose-12). `fuel` is as many steps as there are units. [Unicode Standard: 3.9.6/prose-12/1, 2] -/
def piecesWith (form : EncodingForm) : (fuel : Nat) → (units : List Nat) → List Piece
  | 0, _ | _, [] => []
  | fuel + 1, units => let piece := form.pieceAtStart units; piece :: piecesWith form fuel (units.drop piece.length)

/-- The pieces of a code unit sequence, each time the one at the offset behind the last one. [Unicode Standard: 3.9.6/prose-10] -/
def pieces (form : EncodingForm) (units : List Nat) : List Piece := form.piecesWith units.length units

/-- D84 and D85, whether a sequence is well-formed: no piece of it is ill-formed. D89: then it is in the encoding form. [Unicode Standard: 3.9/prose-20, prose-25, prose-30/3, 4, prose-31, prose-35, prose-36, prose-37, requirement-8, requirement-9] -/
def isWellFormed (form : EncodingForm) (units : List Nat) : Bool := (form.pieces units).all (·.value?.isSome)

/-- The text of a well-formed sequence, and none of an ill-formed one (C10, §3.9/requirement-9). [Unicode Standard: 3.2.4/requirement-1, requirement-3; 3.9/requirement-10/1, 2] -/
def decode? (form : EncodingForm) (units : List Nat) : Option (List Nat) := (form.pieces units).mapM Piece.value?

/-- U+FFFD, which takes the place of what is ill-formed. -/
def replacement : Nat := 0xFFFD

/-- The text of any sequence, with one U+FFFD for each maximal subpart of what is ill-formed in it (§3.9.5 and §3.9.6). [Unicode Standard: 3.2.4/prose-5/1; 3.9.5/requirement-3/1, 2; 3.9.6/prose-11/1, 2] -/
def decode (form : EncodingForm) (units : List Nat) : List Nat := (form.pieces units).map fun piece => piece.value?.getD replacement

/-- D93, a conversion from one encoding form to another one: none of a sequence that is ill-formed (§3.9.4/requirement-1). [Unicode Standard: 3.9.4/prose-1] -/
def convert? (source target : EncodingForm) (units : List Nat) : Option (List Nat) := (source.decode? units).map (·.flatMap target.encodeValue)

end EncodingForm

end Unicode
