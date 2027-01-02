import Codecs.Av1.Decode
import Codecs.Av1.Levels

/-!
# AV1 in a media type (AV1's binding to the ISO base media file format, section 5)

`video/mp4; codecs="av01.0.04M.10.0.112.09.16.09.0"` says of a stream what a program has to know before it asks for it: the profile, the level with its tier, the bits of a sample, and how colors are
coded. `Parameter.of` makes these from the first sequence header of a stream, `write` puts them into the string, and `read` takes one apart. Media types, the file format and WebCodecs have the same string.
-/

namespace Codecs.Av1

/-- What the string says, field by field. -/
structure Parameter where
  profile : Nat
  /-- `seq_level_idx` of the first operating point. -/
  level : Nat
  /-- `H`, and not `M`. -/
  isHigh : Bool := false
  bitDepth : Nat
  isMonochrome : Bool := false
  subX : Nat := 1
  subY : Nat := 1
  /-- `chroma_sample_position`, and 0 where chroma has as many samples in one of the directions as luma. -/
  chromaPlace : Nat := 0
  primaries : Nat := 1
  transfer : Nat := 1
  «matrix» : Nat := 1
  isFull : Bool := false
deriving Repr, DecidableEq, Inhabited

namespace Parameter

/-- The fields for a stream: by its first sequence header, and by the numbers of its `nclx` box, if its file has one. Without the box they are those of the header, and where that says nothing of its colors, those
that a string without these fields has. -/
def of (own : Sequence) (box : Option Signals := none) : Parameter :=
  let place := if own.subX = 1 && own.subY = 1 then own.signals.chromaPlace.getD 0 else 0
  let first : Parameter := { profile := own.profile, level := own.level, isHigh := own.tier = 1, bitDepth := own.bitDepth, isMonochrome := own.isMonochrome, subX := own.subX, subY := own.subY, chromaPlace := place }
  match box with
  | some box => { first with primaries := box.primaries, transfer := box.transfer, «matrix» := box.matrix, isFull := box.isFull }
  | none =>
    let first := { first with isFull := own.signals.isFull }
    if own.hasColors then { first with primaries := own.signals.primaries, transfer := own.signals.transfer, «matrix» := own.signals.matrix } else first

/-- A number with two digits at least. -/
def twoDigits (n : Nat) : String := if n < 10 then s!"0{n}" else toString n

/-- The fields that can be left out, each with its dot. -/
def optional (own : Parameter) : String :=
  -- [codecsparam/data-1/1, 2]
  s!".{if own.isMonochrome then 1 else 0}.{own.subX}{own.subY}{own.chromaPlace}.{twoDigits own.primaries}.{twoDigits own.transfer}.{twoDigits own.matrix}.{if own.isFull then 1 else 0}"

/-- The string. What a string without these fields says is left out at its end. -/
def write (own : Parameter) : String :=
  -- [codecsparam/data-1/1]
  let first := s!"av01.{own.profile}.{twoDigits own.level}{if own.isHigh then "H" else "M"}.{twoDigits own.bitDepth}"
  let last := own.optional
  if last = optional { profile := 0, level := 0, bitDepth := 8 } then first else first ++ last

/-- What of a string counts: everything in front of the first character that is no dot, no digit, not in the four letters at the front, and no tier in its place, behind the level. -/
def counted (own : List Char) : List Char := own.take 4 ++ go (own.drop 4) 0 false
where
  /-- With the dots before a character, and whether the tier was there. -/
  go : List Char → (dots : Nat) → (hasTier : Bool) → List Char
    | [], _, _ => []
    | c :: rest, dots, hasTier =>
      if c = '.' then c :: go rest (dots + 1) hasTier
      else if c.isDigit then c :: go rest dots hasTier
      else if (c = 'M' || c = 'H') && dots = 2 && !hasTier then c :: go rest dots true
      else []

/-- The parts of a list between its dots. -/
def fieldsOf (own : List Char) : List (List Char) := (own.foldr (init := [[]]) fun c all => match c, all with
  | '.', all => [] :: all
  | c, first :: rest => (c :: first) :: rest
  | c, [] => [[c]])

/-- A number that has just so many digits: none of them can be left out. -/
def number? (digits : Nat) (own : List Char) : Option Nat :=
  if own.length = digits && own.all (·.isDigit) then some (own.foldl (fun n c => 10 * n + (c.toNat - '0'.toNat)) 0) else none

/-- Read a string. None where one of the first five fields is missing or outside of its range, or where some of the others are there, and not all. That AV1 has a tier only from the ninth level on is part of the range
(AV1, 5.5.1), and so are the levels that it has (A.3). -/
def read (own : String) : Option Parameter := do
  -- [codecsparam/data-1/1]
  let kind :: profile :: level :: bitDepth :: more := fieldsOf (counted own.toList) | none
  guard (kind = "av01".toList)
  let profile ← (← number? 1 profile) |> fun n => if n ≤ 2 then some n else none
  let isHigh ← match level.drop 2 with | ['M'] => some false | ['H'] => some true | _ => none
  let level ← number? 2 (level.take 2)
  guard (level = 31 || (Levels.name level).isSome)
  guard (!isHigh || 7 < level)
  let bitDepth ← number? 2 bitDepth
  guard (bitDepth = 8 || bitDepth = 10 || bitDepth = 12)
  let first : Parameter := { profile, level, isHigh, bitDepth }
  match more with
  | [] => return first
  -- [codecsparam/data-1/1, 2]
  | [mono, chroma, primaries, transfer, «matrix», range] =>
    let bit (n : Nat) : Option Bool := if n ≤ 1 then some (n = 1) else none
    let chroma ← number? 3 chroma
    let (subX, subY, chromaPlace) := (chroma / 100, chroma / 10 % 10, chroma % 10)
    guard (subX ≤ 1 && subY ≤ 1 && (chromaPlace = 0 || subX = 1 && subY = 1 && chromaPlace ≤ 2))
    return { first with
      isMonochrome := ← bit (← number? 1 mono), subX, subY, chromaPlace, primaries := ← number? 2 primaries, transfer := ← number? 2 transfer, «matrix» := ← number? 2 «matrix»
      isFull := ← bit (← number? 1 range) }
  | _ => none

end Parameter

end Codecs.Av1
