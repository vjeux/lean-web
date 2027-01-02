import Pdf.Gen.Data.Fonts
import Pdf.Gen.Text
import Pdf.Definition
import Pdf.Filter.Decode
import Pdf.Graphics.CodeTable
import Pdf.TextString

/-!
# From bytes to characters (ISO 32000-2, 9.7.5, 9.7.6 and 9.10.3)

A CMap says which bytes of a string are one code, and which character a code means: a number in a collection (0x14c2f4be, 0x0f4e5201; 9.7.2:
0x70f22450, 0xad884742), or in a `ToUnicode` map some text. It is a file with operators of its own (0x96b781f1, 0x491c13ab; 9.10.3,
0xd3cf2313), whose objects are those of PDF, and it names no font (0x8867769b).
-/

namespace Pdf

/-- Codes of the same length between two of them (9.7.6.2, 0x0ef3e0af). -/
structure CodeRange where
  low : List UInt8
  high : List UInt8
deriving Repr, DecidableEq, Inhabited

/-- What a range of codes means, from the first one on. -/
structure CMapEntry where
  range : CodeRange
  /-- The number for the first code, and one more for each after it, or the same for all. -/
  first : Nat
  isSame : Bool := false
deriving Repr, DecidableEq, Inhabited

/-- What codes mean as text. -/
structure TextEntry where
  range : CodeRange
  /-- One text whose last byte counts up, or one for each code. -/
  texts : List (List UInt8)
  counts : Bool
deriving Repr, DecidableEq, Inhabited

structure CMap where
  codespace : List CodeRange := []
  /-- The mappings of characters, those of the map that this one goes on from at the end. -/
  characters : List CMapEntry := []
  /-- Those of a predefined map, behind the others: how many bytes their codes have, and the runs of these, the map that one goes on from at
  the end, too. -/
  tables : List (Nat × CodeTable) := []
  /-- The collection whose characters the numbers are, by its registry and its ordering. `Identity` says none (9.7.3). -/
  collection : Option (String × String) := none
  /-- What stands for characters that a font does not have (9.7.6.3). -/
  undefined : List CMapEntry := []
  texts : List TextEntry := []
  /-- Lines go from top to bottom (0xdc067314, 0x0472c444; table 118, 0x0d0fa212). -/
  isVertical : Bool := false
deriving Repr, Inhabited

def codeNumber (code : List UInt8) : Nat := code.foldl (fun n c => 256 * n + c.toNat) 0

namespace CodeRange

/-- Whether a code is as long as those at the ends, and each of its bytes lies between theirs (9.7.6.2, 0x84dee160). -/
def has (range : CodeRange) (code : List UInt8) : Bool :=
  code.length = range.low.length && ((range.low.zip range.high).zip code).all fun ((low, high), c) => low ≤ c && c ≤ high

/-- Whether a code is as long as those at the ends of a range of a mapping, and is one of the codes from the first to the last, counted as
numbers: such a range has as many codes as the last one is behind the first, and one more (9.10.3, 0x424da2ae). A codespace range is
another matter: `has`. -/
def contains (range : CodeRange) (code : List UInt8) : Bool :=
  code.length = range.low.length && codeNumber range.low ≤ codeNumber code && codeNumber code ≤ codeNumber range.high

/-- How many of the first bytes fit. -/
def fitting (range : CodeRange) (bytes : List UInt8) : Nat :=
  (((range.low.zip range.high).zip bytes).takeWhile fun ((low, high), c) => low ≤ c && c ≤ high).length

end CodeRange

namespace CMap

/-- The code at the beginning of some bytes, and whether it is one (9.7.6.2: 0xc2510832, 0xfb63b674, 0x23cc0e04): first a byte, then two, up
to four, against the ranges of that length. No two of these have the same code (0xfd262547). For bytes that are in none of them the range
that fits best says how many are gone (9.7.6.3: 0x6b49f0e2, 0x41d5dd97, 0xb0d900a4, 0xe162c56b): the one with the most bytes that fit, and
of these the one with the shortest codes. -/
def next (map : CMap) (bytes : List UInt8) : List UInt8 × Bool :=
  match [1, 2, 3, 4].find? fun n => n ≤ bytes.length && map.codespace.any (·.has (bytes.take n)) with
  | some n => (bytes.take n, true)
  | none =>
    let best := map.codespace.foldl (init := (none : Option (Nat × Nat))) fun best range =>
      let own := (range.fitting bytes, range.low.length)
      match best with
      | none => some own
      | some (fits, length) => if fits < own.1 || fits = own.1 && own.2 < length then some own else best
    (bytes.take (max 1 ((best.map (·.2)).getD 1)), false)

/-- The codes of a string, one after the other (9.4.3, 0x80cca097; 9.7.6.2, 0x4513e1d6). One can have several bytes (9.4.3, 0x580c4852), and the map says how many (0x00183c58). -/
def codes (map : CMap) : (fuel : Nat) → List UInt8 → List (List UInt8 × Bool)
  | fuel + 1, c :: bytes =>
    let (code, isKnown) := map.next (c :: bytes)
    (code, isKnown) :: map.codes fuel ((c :: bytes).drop code.length)
  | _, _ => []

def lookup (entries : List CMapEntry) (code : List UInt8) : Option Nat :=
  (entries.find? (·.range.contains code)).map fun entry => if entry.isSame then entry.first
    else entry.first + (codeNumber code - codeNumber entry.range.low)

/-- The same in the tables of a predefined map: only those for codes of its length have it. -/
def lookupIn (tables : List (Nat × CodeTable)) (code : List UInt8) : Option Nat :=
  tables.findSome? fun (length, table) => if length = code.length then table.find? (codeNumber code) else none

/-- The character of a code: that of its mapping, or of one for what is not defined, or 0 (9.7.6.2: 0xa74ae3a4, 0xf299dd7e, 0x2e8743e1;
9.7.6.3: 0x0dc64008, 0x7998e5cb). -/
def character (map : CMap) (code : List UInt8) (isKnown : Bool) : Nat :=
  if isKnown then (lookup map.characters code <|> lookupIn map.tables code <|> lookup map.undefined code).getD 0
  else (lookup map.undefined code).getD 0

/-- The character to show where the font has none for a code (9.7.6.2, 0x52d2bf81; 9.7.6.3: 0x8f4f81ea, 0xe9dc2077, 0x4f60939d; 9.7.5.4,
0xc9e38a21). -/
def substitute (map : CMap) (code : List UInt8) (isThere : Nat → Bool) : Nat :=
  match lookup map.undefined code with
  | some character => if isThere character then character else 0
  | none => 0

/-- Bytes with a number added to the last one. What goes beyond that byte goes to the one before it. By 9.10.3 (0xfe4d25ca, 0xea44b44b) no
range says so much, and what one that does means is undefined; Adobe's own lists of characters have such ranges, and mean this
(`docs/open-points.md`). -/
def raised (bytes : List UInt8) (more : Nat) : List UInt8 :=
  (bytes.foldr (init := (([] : List UInt8), more)) fun byte (done, more) =>
    let sum := byte.toNat + more
    (UInt8.ofNat sum :: done, sum / 256)).1

/-- The text of a code, as bytes of UTF-16 (9.10.3: 0xa486fe67, 0x49c20b04, 0x9b912f7d): the last byte goes up with the code, or each code
has its own. The codes are those of the font, one byte each for a simple one (9.10.3: 0xfe49379a, 0x8ed2f66e, 0xd661f3bf; 9.10.1,
0xe9331f62), and the high byte of a unit comes first (9.7.5.2, 0x2357f99a). -/
def text? (map : CMap) (code : List UInt8) : Option String := do
  let entry ← map.texts.find? (·.range.contains code)
  let place := codeNumber code - codeNumber entry.range.low
  let bytes ← if entry.counts then entry.texts.head?.map (raised · place) else entry.texts[place]?
  return String.ofList (utf16 (units bytes))

/-- The map where a code of two bytes is the number itself (table 116; 9.7.5.2, 0x42ca7fe4). -/
def identity (isVertical : Bool) : CMap :=
  { codespace := [⟨[0, 0], [255, 255]⟩], characters := [{ range := ⟨[0, 0], [255, 255]⟩, first := 0 }], isVertical }

/-- spec 070 FR10: `Identity` gives each code of two bytes as it is. -/
theorem identity_is_the_number (a b : UInt8) (rest : List UInt8) :
    (identity false).next (a :: b :: rest) = ([a, b], true) ∧ (identity false).character [a, b] true = 256 * a.toNat + b.toNat := by
  have ha : a ≤ 255 := UInt8.le_iff_toNat_le.mpr (by have := a.toNat_lt; simpa using by omega)
  have hb : b ≤ 255 := UInt8.le_iff_toNat_le.mpr (by have := b.toNat_lt; simpa using by omega)
  have h₀ (c : UInt8) : (0 : UInt8) ≤ c := UInt8.le_iff_toNat_le.mpr (by simp)
  constructor
  · simp [next, identity, CodeRange.has, List.find?, ha, hb, h₀]
  · have hle : 256 * a.toNat + b.toNat ≤ 65535 := by have := a.toNat_lt; have := b.toNat_lt; omega
    simp [character, lookup, identity, CodeRange.contains, codeNumber, hle]

/-- A map with all of the one that it goes on from, behind what it says itself (`usecmap`; table 118, 0x81515590). Which way its lines go it
says itself. -/
def goingOn (map other : CMap) : CMap :=
  { map with
    codespace := other.codespace ++ map.codespace, characters := map.characters ++ other.characters, tables := map.tables ++ other.tables
    undefined := map.undefined ++ other.undefined, texts := map.texts ++ other.texts, collection := map.collection <|> other.collection }

end CMap

/-! ## Predefined maps (9.7.5.2) -/

/-- One of the maps of table 116 as Adobe has it. Its codes are runs in texts for `CodeTable.read`. -/
structure PredefinedMap where
  name : String
  /-- The collection whose characters it gives. -/
  ordering : String
  isVertical : Bool := false
  /-- The map that it goes on from, with other characters for some codes: a vertical one from that for lines from left to right, for
  instance. -/
  base : Option String := none
  codespace : List CodeRange := []
  undefined : List CMapEntry := []
  tables : List (Nat × String) := []
deriving Inhabited

/-- A collection of characters with its maps, and what its characters are in Unicode. -/
structure CharacterSet where
  ordering : String
  maps : List PredefinedMap
  /-- Runs of characters, each with a code point, or from 110000 (hexadecimal) on with one of `several`. -/
  characters : String
  /-- Texts of several code points, each with a 0 behind it, in letters as the runs are. -/
  several : String
deriving Inhabited

namespace PredefinedMap

def own (map : PredefinedMap) : CMap :=
  { codespace := map.codespace, undefined := map.undefined, isVertical := map.isVertical, collection := some ("Adobe", map.ordering)
    tables := map.tables.map fun (length, text) => (length, .read text) }

/-- A map among others, by its name, with those that it goes on from. None of them goes on from more than all others. -/
def find? (maps : List PredefinedMap) (name : String) : Option CMap :=
  go maps.length name
where
  go : Nat → String → Option CMap
    | 0, _ => none
    | more + 1, name => do
      let map ← maps.find? (·.name == name)
      match map.base with
      | some base => return map.own.goingOn (← go more base)
      | none => return map.own

end PredefinedMap

namespace CMap

/-! ## Reading -/

def wrong : Stop := .wrong ⟨0, .font⟩

/-- Three objects each: the ends of a range of codes, and what they mean. Codes of the same length only, of which only the last byte is
another one for a text (9.10.3: 0xfe4d25ca, 0xea44b44b). -/
def ranges {α : Type} (make : CodeRange → Object → Option α) : List Object → Option (List α)
  | [] => some []
  | .string low :: .string high :: value :: rest => do
    guard (low.size = high.size && 0 < low.size && low.size ≤ 4)
    return (← make ⟨low.toList, high.toList⟩ value) :: (← ranges make rest)
  | _ => none

def singles {α : Type} (make : CodeRange → Object → Option α) : List Object → Option (List α)
  | [] => some []
  | .string code :: value :: rest => do
    guard (0 < code.size && code.size ≤ 4)
    return (← make ⟨code.toList, code.toList⟩ value) :: (← singles make rest)
  | _ => none

def pairs : List Object → Option (List CodeRange)
  | [] => some []
  | .string low :: .string high :: rest => do
    guard (low.size = high.size && 0 < low.size && low.size ≤ 4)
    return ⟨low.toList, high.toList⟩ :: (← pairs rest)
  | _ => none

def number? (isSame : Bool) (range : CodeRange) : Object → Option CMapEntry
  | .integer n => if 0 ≤ n then some { range, first := n.toNat, isSame } else none
  | _ => none

def textEntry? (range : CodeRange) : Object → Option TextEntry
  | .string bytes => some { range, texts := [bytes.toList], counts := true }
  | .array items => do
    let texts ← items.mapM fun | .string bytes => some bytes.toList | _ => none
    return { range, texts, counts := false }
  | _ => none

/-- One operator of a CMap file with the objects before it. What describes the file itself makes no difference. Operators that change the
font or its matrix are refused (0x47683249), and another font than the first (0x351d6e63, 0xf759ac2d). The operators for text say nothing in
an `Encoding` (9.7.5.4, 0x81345a3d). -/
def step (map : CMap) (operands : List Object) (operator : String) (use : String → Except Stop CMap) : Except Stop CMap := do
  -- Behind `begin…` stand only the objects of the block, and before it how many there are.
  let of {α : Type} (found : Option α) : Except Stop α := match found with | some found => pure found | none => throw wrong
  match operator with
  | "endcodespacerange" => return { map with codespace := map.codespace ++ (← of (pairs operands)) }
  | "endcidrange" => return { map with characters := (← of (ranges (number? false) operands)) ++ map.characters }
  | "endcidchar" => return { map with characters := (← of (singles (number? false) operands)) ++ map.characters }
  | "endnotdefrange" => return { map with undefined := (← of (ranges (number? true) operands)) ++ map.undefined }
  | "endnotdefchar" => return { map with undefined := (← of (singles (number? true) operands)) ++ map.undefined }
  | "endbfrange" => return { map with texts := (← of (ranges textEntry? operands)) ++ map.texts }
  | "endbfchar" => return { map with texts := (← of (singles textEntry? operands)) ++ map.texts }
  | "usecmap" => match operands.getLast? with
    | some (.name name) => return map.goingOn (← use name)
    | _ => throw wrong
  | "usefont" => if operands.getLast? == some (.integer 0) then return map else throw wrong
  | "beginrearrangedfont" | "endrearrangedfont" | "beginusematrix" | "endusematrix" => throw wrong
  | "def" => match operands.reverse with
    | .integer mode :: .name "WMode" :: _ => return { map with isVertical := mode == 1 }
    | _ => return map
  | _ => return map

/-- The objects before the next operator of a CMap file, and that one. Such a file is a program in PostScript (9.7.5.4, 0x491c13ab; 9.10.3,
0xd3cf2313), where `<<` and `>>` are operators with others between them, as in `<</Registry (Adobe) def>>`: what they make describes the
file itself, so it is not kept. `above` has what stands before each array that is open. -/
def operandsAt (bytes : ByteArray) (atMost : Nat) : (fuel pos : Nat) → (items : List Object) → (above : List (List Object))
    → Except Stop ((List Object × Ending) × Nat)
  | 0, pos, _, _ => .error (.wrong ⟨pos, .object⟩)
  | fuel + 1, pos, items, above => do
    let pos := skip bytes bytes.size pos
    let operator (word : String) (next : Nat) : Except Stop ((List Object × Ending) × Nat) :=
      if above.isEmpty then .ok ((items.reverse, .word word), next) else .error (.wrong ⟨pos, .word word⟩)
    match ← tokenAt bytes pos with
    | (.string string, next) => operandsAt bytes atMost fuel next (.string string :: items) above
    | (.name name, next) => operandsAt bytes atMost fuel next (.name name :: items) above
    | (.openArray, next) =>
      if above.length < atMost then operandsAt bytes atMost fuel next [] (items :: above)
      else .error (.limit "arrays and dictionaries in each other")
    | (.closeArray, next) => match above with
      | before :: above => operandsAt bytes atMost fuel next (.array items.reverse :: before) above
      | [] => .error (.wrong ⟨pos, .bracket⟩)
    | (.openDictionary, next) => operator "<<" next
    | (.closeDictionary, next) => operator ">>" next
    | (.regular characters, next) => match Object.ofRegular? characters with
      | some object => operandsAt bytes atMost fuel next (object :: items) above
      | none => operator (text characters) next
    | (.dataEnd, next) => if above.isEmpty then .ok ((items.reverse, .dataEnd), next) else .error (.wrong ⟨pos, .openArray⟩)

/-- The collection that a dictionary `CIDSystemInfo` names, by its registry and its ordering (9.7.3: 0xe2db369a, 0xa76159b2; table 114:
0x4c3b2e7c, 0x066ad1e7). Its supplement makes no other one of it (0x05c28fb0). -/
def collectionOf (place : Place) (info : Object) : String × String :=
  let string (entry : Entry) : String := match Gen.CidSystemInfo.get place (place.follow info).entries entry with
    | some (.string bytes) => textOf bytes
    | _ => ""
  (string Gen.CidSystemInfo.Registry, string Gen.CidSystemInfo.Ordering)

/-- The operators of a CMap file, one after the other. -/
def fold (bytes : ByteArray) (limits : Limits) (use : String → Except Stop CMap) : (fuel pos : Nat) → CMap → Except Stop CMap
  | 0, _, _ => .error wrong
  | fuel + 1, pos, map => do
    let ((operands, ending), pos) ← operandsAt bytes limits.depth (bytes.size + 1) pos [] []
    match ending with
    | .dataEnd => return map
    | .word operator => fold bytes limits use fuel pos (← map.step operands operator use)

/-- The CMap in a stream (table 118: 0x397e35c8, 0x57c86010, 0xa1b85beb; 9.7.5.1, 0xdff609a8; 9.7.5.3, 0x8abfb7e6; 9.7.5.4, 0x8b95ac44;
9.7.2, 0xf874b405), or one that a name means, which `predefined` has (0x63a895f1, 0x41bd3939; 9.7.5.2: 0xb6335dfe, 0x4b81454b). With
`UseCMap` it has all of that other one but for what it says itself, whether or not its data name that one, too (0x81515590). Its
dictionary says whose characters its numbers are (table 118, 0xa5a6f471; 9.7.3, 0x97213c61), as its data do (0x57c86010). -/
def read (place : Place) (predefined : String → Option CMap) (limits : Limits) : (depth : Nat) → Object → Except Stop CMap
  | 0, _ => .error (.limit "CMaps that use each other")
  | depth + 1, object => do
    let named (name : String) : Except Stop CMap := match name with
      | "Identity-H" => .ok (identity false)
      | "Identity-V" => .ok (identity true)
      | name => match predefined name with
        | some map => .ok map
        -- A name that table 116 hasn't is none of a map. One that it has is, and whoever reads the file has to have that.
        | none => .error (if Gen.predefinedCmaps.any (·.name == name) then .unsupported s!"the CMap {name} (9.7.5.2)" else wrong)
    match place.follow object with
    | .name name => named name
    | .stream entries data =>
      let base ← (Gen.CMapStream.get place entries Gen.CMapStream.UseCMap).mapM (read place predefined limits depth ·)
      let data ← decoded place entries data limits
      let use (name : String) : Except Stop CMap := match base with | some _ => .ok {} | none => named name
      let collection := ((Gen.CMapStream.get place entries Gen.CMapStream.CIDSystemInfo).map (collectionOf place))
        <|> base.bind (·.collection)
      let map ← fold data limits use (data.size + 1) 0 { base.getD {} with isVertical := false, collection }
      return match Gen.CMapStream.get place entries Gen.CMapStream.WMode with
        | some (.integer 1) => { map with isVertical := true }
        | _ => map
    | _ => throw wrong

end CMap

end Pdf
