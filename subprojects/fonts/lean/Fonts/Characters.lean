import Fonts.Gen.Cmap
import Fonts.Table.Head
import Fonts.Sfnt

/-!
# From characters to glyphs

What the page `cmap` says: how a glyph is found in each format, which mapping of a font is used, and what a variation selector does. A
character without a glyph has glyph 0 (`cmap#table-overview/4`).
-/

namespace Fonts

namespace Cmap

/-- What a mapping is in a format that nobody knows: nothing. -/
private def orUnknown {α : Type} : Read (Option α) → Read (Option α)
  | .error (.version _) => .ok none
  | r => r

/-! ## The formats -/

/-- Format 0: a glyph for each byte.
[`cmap#format-0-byte-encoding-table/2-4`] -/
def SubtableFormat0.find (t : SubtableFormat0) (c : Nat) : Read Nat := if c < 256 then t.glyphIdArray.get c else return 0

/-- Format 2 (`cmap#format-2-high-byte-mapping-through-table`): the first byte of a code says which subheader is used, and the first of them is
for codes of one byte. `idDelta` is added to a glyph that is not 0, modulo 65536 (`cmap#format-2-high-byte-mapping-through-table/18`).
[`cmap#format-2-high-byte-mapping-through-table/6-10,12,13,15-17,19-21`, `cmap#format-4-segment-mapping-to-delta-values/40`] -/
def SubtableFormat2.find (t : SubtableFormat2) (c : Nat) : Read Nat := do
  if c > 0xFFFF then return 0
  let (high, low) := (c / 256, c % 256)
  let key ← t.subHeaderKeys.get (if c < 256 then low else high)
  -- a byte that begins a code of two is none by itself, and the other way round
  if (key = 0) ≠ (c < 256) then return 0
  let k := key / 8
  let h ← t.subHeaders.get k
  if low < h.firstCode ∨ low ≥ h.firstCode + h.entryCount then return 0
  -- `idRangeOffset` counts from its own place, which is 6 bytes behind the start of the subheader
  let place := 8 * k + 6 + h.idRangeOffset + 2 * (low - h.firstCode)
  let first := 8 * t.subHeaders.count
  if place < first then return 0
  let glyph ← t.glyphIdArray.get ((place - first) / 2)
  return if glyph = 0 then 0 else ((glyph + h.idDelta) % 0x10000).toNat

/-- Format 4 (`cmap#format-4-segment-mapping-to-delta-values`): the first segment whose end is not before the character. The three fields that
help to search are not used (`cmap#format-4-segment-mapping-to-delta-values/22`), and a font whose last segment is not the one for 0xFFFF
(`cmap#format-4-segment-mapping-to-delta-values/28,31`) has no glyph for what is behind it.
[`cmap#format-4-segment-mapping-to-delta-values/8,9,24-27,32-35,37-39,41-43,47`] -/
def SubtableFormat4.find (t : SubtableFormat4) (c : Nat) : Read Nat := do
  if c > 0xFFFF then return 0
  let count := t.segCountX2 / 2
  let some k ← t.endCode.first? (c ≤ ·) | return 0
  if c < (← t.startCode.get k) then return 0
  let delta ← t.idDelta.get k
  let offset ← t.idRangeOffset.get k
  if offset = 0 then return ((c + delta) % 0x10000).toNat
  -- the offset counts from its own place in the array before that of the glyphs
  let place := k + offset / 2 + (c - (← t.startCode.get k))
  if place < count then return 0
  let glyph ← t.glyphIdArray.get (place - count)
  return if glyph = 0 then 0 else ((glyph + delta) % 0x10000).toNat

/-- Formats 6 and 10 (`cmap#format-6-trimmed-table-mapping`, `cmap#format-10-trimmed-array`): one range, with a glyph for each character.
[`cmap#format-10-trimmed-array/1-3`, `cmap#format-12-segmented-coverage/6`, `cmap#format-6-trimmed-table-mapping/1-4`] -/
def trimmed (first : Nat) (glyphs : Elems Nat) (c : Nat) : Read Nat :=
  if first ≤ c ∧ c < first + glyphs.count then glyphs.get (c - first) else return 0

/-- Formats 8 and 12 (`cmap#format-12-segmented-coverage`): the group that has the character. Groups are in order and apart from each other
(`cmap#format-12-segmented-coverage/9,10`, `cmap#format-8-mixed-16-bit-and-32-bit-coverage/13,14`), so there is one at most.
[`cmap#format-12-segmented-coverage/5,7,8`, `cmap#format-8-mixed-16-bit-and-32-bit-coverage/9,10`] -/
def ofGroups (groups : Elems SequentialMapGroup) (c : Nat) : Read Nat := do
  let some k ← groups.first? (c ≤ ·.endCharCode) | return 0
  let g ← groups.get k
  return if c < g.startCharCode then 0 else g.startGlyphID + (c - g.startCharCode)

/-- Format 13 (`cmap#format-13-many-to-one-range-mappings`): the glyph of the group is that of all its characters.
[`cmap#format-13-many-to-one-range-mappings/1,4-6`] -/
def ofConstantGroups (groups : Elems ConstantMapGroup) (c : Nat) : Read Nat := do
  let some k ← groups.first? (c ≤ ·.endCharCode) | return 0
  let g ← groups.get k
  return if c < g.startCharCode then 0 else g.glyphID

/-- The glyph of a character, 0 if there is none. Format 14 has no characters of its own.
[`cmap#table-overview/6,8,10,12`] -/
def Subtable.find (t : Subtable) (c : Nat) : Read Nat := match t with
  | .format0 t => t.find c
  | .format2 t => t.find c
  | .format4 t => t.find c
  | .format6 t => trimmed t.firstCode t.glyphIdArray c
  | .format8 t => ofGroups t.groups c
  | .format10 t => trimmed t.startCharCode t.glyphIdArray c
  | .format12 t => ofGroups t.groups c
  | .format13 t => ofConstantGroups t.groups c
  | .format14 _ => return 0

/-- What the field `language` of a mapping says: 0 for one that is for no language, and in one of the Macintosh platform the number of the
language and one more (`cmap#use-of-the-language-field-in-cmap-subtables/2,4,5`).
[`cmap#use-of-the-language-field-in-cmap-subtables/1,3`] -/
def macintoshLanguage? (language : Nat) : Option Nat := if language = 0 then none else some (language - 1)

/-! ## Which mapping is used -/

/-- The mappings for Unicode, the most wanted first (`cmap#encoding-records-and-encodings/6,8-11`): those of all characters before those of the
first 65,536, the Windows platform before that of Unicode, and then a mapping for a font of last resort and the old numbers of the Unicode
platform. It is always the same one for a font. The formats that a font should have for each of them are for who makes it
(`cmap#unicode-platform-platform-id--0/3,4`, `cmap#windows-platform-platform-id--3/2,5-7`), and any of them is read
(`cmap#table-overview/19`).
[`cmap#format-12-segmented-coverage/1`, `cmap#format-4-segment-mapping-to-delta-values/1`, `cmap/Unicode platform (platform ID = 0)/1,2,4`] -/
def unicodeEncodings : List (Nat × Nat) := [(3, 10), (0, 4), (0, 6), (3, 1), (0, 3), (0, 2), (0, 1), (0, 0)]

/-- The mapping of Windows for symbols, whose codes begin with 0xF020 for the character 0x20 (`cmap#windows-platform-platform-id--3`,
`recom#non-standard-symbol-fonts`).
[`cmap#windows-platform-platform-id--3/9`] -/
def symbolEncoding : Nat × Nat := (3, 0)

/-- What a font has to map characters with. -/
structure Mapping where
  subtable? : Option Subtable := none
  isSymbol : Bool := false
  /-- What variation selectors do: only format 14 under platform 0 with encoding 5 (`cmap#unicode-platform-platform-id--0/5,6`,
  `cmap#format-14-unicode-variation-sequences/4`). -/
  variations? : Option SubtableFormat14 := none
deriving Inhabited

/-- The mapping of a font for a platform and one of its encodings, if the font has it in a format that is known.
[`cmap#encoding-records-and-encodings/1-3`, `cmap#table-overview/1-3`] -/
def Header.subtable? (h : Header) (platform encoding : Nat) : Read (Option Subtable) := do
  let records := (← h.encodingRecords.toArray).toList
  let some r := records.find? fun r => r.platformID = platform ∧ r.encodingID = encoding | return none
  orUnknown (some <$> r.subtableOffset.get)

/-- The mapping of a font for Unicode. A record whose mapping has a format that nobody knows is passed over.
[`cmap/Unicode platform (platform ID = 0)/3`] -/
def Header.mapping (h : Header) : Read Mapping := do
  let find := h.subtable?
  let variations? ← match ← find 0 5 with
    | some (.format14 t) => pure (some t)
    | _ => pure none
  let rec first : List (Nat × Nat) → Read (Option Subtable)
    | [] => return none
    | (platform, encoding) :: rest => do
      match ← find platform encoding with
      | some (.format14 _) | none => first rest
      | some t => return some t
  match ← first unicodeEncodings with
  | some t => return { subtable? := some t, variations? }
  -- format 14 adds only to a mapping for Unicode (`cmap#format-14-unicode-variation-sequences`)
  | none => return { subtable? := ← find symbolEncoding.1 symbolEncoding.2, isSymbol := true }

/-- The glyph of a character, or 0. One of a font for symbols is looked for with 0xF000 more, too.
[`cmap#format-2-high-byte-mapping-through-table/14`, `cmap#table-overview/4`, `loca#/7`] -/
def Mapping.glyph (m : Mapping) (c : Nat) : Read Nat := do
  let some t := m.subtable? | return 0
  let glyph ← t.find c
  if glyph = 0 ∧ m.isSymbol ∧ c ≤ 0xFF then t.find (0xF000 + c) else return glyph

/-- What a character with a variation selector behind it is (`cmap#format-14-unicode-variation-sequences`, `cmap#default-uvs-table`,
`cmap#non-default-uvs-table`): nothing if the font does not have the sequence, `some none` if it is the glyph of the character alone, and
otherwise its own glyph. The ranges are in order and apart from each other (`cmap#default-uvs-table/5,7`), and a character of one that has no
glyph by itself has glyph 0 (`cmap#default-uvs-table/8`).
[`cmap#default-uvs-table/1-4,6`, `cmap#encoding-records-and-encodings/7`, `cmap#example/7-15`, `cmap#format-14-unicode-variation-sequences/1-3,5-7,9-15`, `cmap#non-default-uvs-table/1-5`,
`cmap#table-overview/13`] -/
def SubtableFormat14.find (t : SubtableFormat14) (c selector : Nat) : Read (Option (Option Nat)) := do
  let some k ← t.varSelector.first? (selector ≤ ·.varSelector) | return none
  let r ← t.varSelector.get k
  if r.varSelector ≠ selector then return none
  if let some own ← r.nonDefaultUVSOffset.get? then
    if let some k ← own.uvsMappings.first? (c ≤ ·.unicodeValue) then
      let m ← own.uvsMappings.get k
      if m.unicodeValue = c then return some (some m.glyphID)
  if let some own ← r.defaultUVSOffset.get? then
    if let some k ← own.ranges.first? fun r => c ≤ r.startUnicodeValue + r.additionalCount then
      if (← own.ranges.get k).startUnicodeValue ≤ c then return some none
  return none

end Cmap

/-- What a font maps characters with. -/
def Font.mapping (f : Font) : Read Cmap.Mapping := do
  let some (_, h) ← f.known? (.of "cmap") Cmap.Header.read | return {}
  h.mapping

end Fonts
