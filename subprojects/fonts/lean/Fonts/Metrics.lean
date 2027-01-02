import Fonts.Gen.Bitmap
import Fonts.Table.Os2
import Fonts.Table.Head
import Fonts.Variations.Metrics
import Fonts.Gen.Numbers
import Fonts.Rules.Tables
import Fonts.Cff.Charstring

/-!
# The metrics and the classes of a font

What `OS/2`, `hhea`, `MVAR` and `PCLT` say of a whole font (`os2`, `hhea`, `mvar`, `pclt`, `ibmfc`): how far lines are apart, where subscripts and
strokes go, how a font can be put into documents, how bold and how wide it is, and which font is like it.
-/

namespace Fonts

namespace Metrics

/-! ## Values of an instance (`mvar#value-tags`, `os2#os2-table-and-opentype-font-variations`) -/

/-- The value of a field with a tag of `MVAR` at an instance. A tag that the table does not have changes nothing.
[`hhea#hhea-table-and-opentype-font-variations/1,2`, `os2#os2-table-and-opentype-font-variations/4,5,16-18`] -/
def valueAt (v? : Option ValueVariations) (instance_ : Array Int) (tag : String) (stored : Int) : Read Rat := do
  match v? with
  | some v => return stored + (← v.delta (.of tag) instance_)
  | none => return stored

/-- The same as a library has it that adds a whole number: what the deltas come to is rounded, halves up. -/
def wholeAt (v? : Option ValueVariations) (instance_ : Array Int) (tag : String) (rounding : Rounding) (stored : Int) : Read Int := do
  match v? with
  | some v => return stored + ((← v.delta (.of tag) instance_ mostBits rounding) + 1 / 2).floor
  | none => return stored

/-- How far a line reaches: above its baseline, below it (below 0), and the space to the next one. -/
structure LineMetrics where
  ascender : Rat
  descender : Rat
  gap : Rat
deriving Repr, DecidableEq, Inhabited

/-- How far the baselines of two lines are apart (`os2#stypoascender/3`, `os2#stypodescender/3`, `os2#stypolinegap/3`).
[`recom#stypoascender-stypodescender-and-stypolinegap/2,3`] -/
def LineMetrics.spacing (m : LineMetrics) : Rat := m.ascender - m.descender + m.gap

/-- The bit of `fsSelection` that says which metrics a font wants (`os2#fsselection`). Versions before 4 do not have it, and what they have in
bits 7 to 15 says nothing (`os2#fsselection/49,52`).
[`os2#fsselection/16,47`] -/
def usesTypoMetrics (version fsSelection : Nat) : Bool := version ≥ 4 && fsSelection.testBit SelectionBit.USE_TYPO_METRICS

/-- Whose choice among the metrics of `OS/2` and `hhea` counts (spec 064 FR14). -/
inductive LineChoice where
  /-- What the pages say: the flag chooses between the typographic metrics and those for Windows (`os2#stypoascender`, `os2#uswinascent`), and `hhea` is for a font that has none of them. -/
  | openType
  /-- CSS Inline Layout 3, §3.2.1 and §3.2.2: the typographic metrics, or those of `hhea` in a font without them, and a gap of at least 0. The flag says nothing. -/
  | css
  /-- FreeType 2.15.0, which Firefox and WebKit read fonts with: the typographic metrics by the flag, in a table of any version, else those of `hhea`; where these are 0 the typographic ones, and last
  those for Windows; all in 16 bits (`linesOfFreeType`), and none for a font of bitmaps alone. -/
  | freeType
  /-- skrifa 0.49.0, which Chromium reads fonts with: the same as FreeType, but an ascender is above the baseline and a descender below it, whatever their signs are. -/
  | skrifa
  /-- HarfBuzz 15.2.0: the typographic metrics by the flag, in a table of any version, or else those of `hhea`, also where they are 0, and those for Windows never. An ascender is above the baseline and a
  descender below it. A font without `hhea` has lines of an em, four fifths of it above the baseline. -/
  | harfBuzz
deriving Repr, DecidableEq, Inhabited

def LineChoice.isLibrary (choice : LineChoice) : Bool := choice matches .freeType | .skrifa | .harfBuzz

/-- The lines that FreeType keeps for a font: it has 16 bits for the ascender, the descender and how far two lines are apart, and the last one is made a number above 0. The gap is what is left of that.
`moves` are what an instance adds to the ascender, the descender and the gap, in whole units: it counts the gap anew then, and that number can be below 0. -/
def linesOfFreeType (ascender descender gap : Int) (moves? : Option (Int × Int × Int)) : LineMetrics :=
  let (ascender, descender) := (wrap16 ascender, wrap16 descender)
  let height := wrap16 (ascender - descender + gap)
  let height := if height < 0 then wrap16 (-height) else height
  match moves? with
  | none => ⟨ascender, descender, height - ascender + descender⟩
  | some (up, down, apart) =>
    let gap := wrap16 (height - ascender + descender)
    let (ascender, descender) := (wrap16 (ascender + up), wrap16 (descender + down))
    ⟨ascender, descender, wrap16 (ascender - descender + gap + apart) - ascender + descender⟩

/-- The lines of a font by a choice. `hasc`, `hdsc` and `hlgp` are the tags of the typographic metrics, and `hcla` and `hcld` those of the ones for Windows (`mvar#value-tags`): nothing changes what
`hhea` says. The libraries add the first three to whatever they took, FreeType and skrifa as whole numbers. `flag` is bit 7 of `fsSelection`, and `version` that of the table: before version 4 the bit says
nothing (`os2#fsselection/49`), but the libraries look at it all the same.
[`hhea#/6`, `os2#stypoascender/7,8`, `os2#stypodescender/7,8`, `os2#stypolinegap/7,8`, `os2#uswinascent/12-14`, `os2#uswindescent/14-16`] -/
def lines (choice : LineChoice) (unitsPerEm : Nat) (hhea? : Option (Int × Int × Int)) (typo? : Option (Int × Int × Int)) (win? : Option (Nat × Nat)) (version : Nat) (flag : Bool)
    (v? : Option ValueVariations) (instance_ : Array Int) : Read LineMetrics := do
  let at_ (tag : String) (stored : Int) : Read Rat := match choice with
    | .skrifa => wholeAt v? instance_ tag .skrifa stored
    | _ => valueAt v? instance_ tag stored
  let varied (m : Int × Int × Int) : Read LineMetrics := do
    if choice = .freeType then
      let moves? ← v?.mapM fun v => return (← wholeAt (some v) instance_ "hasc" .freeType 0, ← wholeAt (some v) instance_ "hdsc" .freeType 0, ← wholeAt (some v) instance_ "hlgp" .freeType 0)
      return linesOfFreeType m.1 m.2.1 m.2.2 moves?
    return { ascender := ← at_ "hasc" m.1, descender := ← at_ "hdsc" m.2.1, gap := ← at_ "hlgp" m.2.2 }
  let windows (above below : Nat) : Read LineMetrics := do
    if choice.isLibrary then varied (above, -below, 0)
    else return { ascender := ← valueAt v? instance_ "hcla" above, descender := -(← valueAt v? instance_ "hcld" below), gap := 0 }
  let ofHhea (m : Int × Int × Int) : Read LineMetrics := if choice.isLibrary then varied m else return ⟨m.1, m.2.1, m.2.2⟩
  let isThere (m : Int × Int × Int) : Bool := m.1 ≠ 0 || m.2.1 ≠ 0
  match choice with
  | .openType => match typo?, win?, hhea? with
    | some typo, some (above, below), _ => if version ≥ 4 && flag then varied typo else windows above below
    | some typo, none, _ => varied typo
    | none, some (above, below), _ => windows above below
    | none, none, some h => ofHhea h
    | none, none, none => return ⟨0, 0, 0⟩
  | .css =>
    let m ← match typo?, hhea? with
      | some typo, _ => varied typo
      | none, some h => ofHhea h
      | none, none => pure ⟨0, 0, 0⟩
    return { m with gap := max 0 m.gap }
  | .harfBuzz =>
    let m ← match typo?.filter (fun _ => flag), hhea? with
      | some typo, _ => varied typo
      | none, some h => ofHhea h
      | none, none => let above : Int := unitsPerEm * 4 / 5; pure ⟨above, above - unitsPerEm, 0⟩
    return { m with ascender := m.ascender.abs, descender := -m.descender.abs }
  | .freeType | .skrifa =>
    let m ← match typo?.filter fun typo => flag || (!hhea?.any isThere && isThere typo), hhea?.filter isThere, win? with
      | some typo, _, _ => varied typo
      | none, some h, _ => ofHhea h
      | none, none, some (above, below) => windows above below
      | none, none, none => pure ⟨0, 0, 0⟩
    return if choice = .freeType then m else { m with ascender := m.ascender.abs, descender := -m.descender.abs }

/-- The box to which a line of glyphs is cut where something has to be (`os2#uswinascent/3`, `os2#uswindescent/3`): from this far above the
baseline to this far below it.
[`os2#os2-table-and-opentype-font-variations/3`, `os2#uswinascent/7,17,19`, `os2#uswindescent/7,9,19,21`] -/
def clipping (usWinAscent usWinDescent : Nat) (v? : Option ValueVariations) (instance_ : Array Int) : Read (Rat × Rat) := do
  return (← valueAt v? instance_ "hcla" usWinAscent, ← valueAt v? instance_ "hcld" usWinDescent)

/-- A script above or below that a font has no glyphs for (`os2#ysubscriptxsize`, `os2#ysuperscriptysize`, `os2#ysubscriptyoffset`): the glyphs of
the font in the proportion of these sizes to its em, moved by the offsets. Those of a subscript go down.
[`os2#ysubscriptxoffset/1-5`, `os2#ysubscriptxsize/1-3,6-9`, `os2#ysubscriptyoffset/1-6`, `os2#ysubscriptysize/1-3,6-9`, `os2#ysuperscriptxoffset/1-6`, `os2#ysuperscriptxsize/1-3,6-9`,
`os2#ysuperscriptyoffset/1-6`, `os2#ysuperscriptysize/1-3,6-9`] -/
structure ScriptMetrics where
  scaleX : Rat
  scaleY : Rat
  x : Rat
  y : Rat
deriving Repr, DecidableEq, Inhabited

def scripts (unitsPerEm : Nat) (xSize ySize xOffset yOffset : Rat) (isBelow : Bool) : ScriptMetrics :=
  { scaleX := xSize / unitsPerEm, scaleY := ySize / unitsPerEm, x := xOffset, y := if isBelow then -yOffset else yOffset }

/-- The stroke through a text: where its upper edge and its lower edge are (`os2#ystrikeoutsize`, `os2#ystrikeoutposition`).
[`os2#ystrikeoutposition/1-3`, `os2#ystrikeoutsize/1,2`] -/
def strikeout (size position : Rat) : Rat × Rat := (position, position - size)

/-- The mean width of the glyphs that have one (`os2#xavgcharwidth`). It says nothing of a line (`os2#xavgcharwidth/5,8`).
[`os2#xavgcharwidth/1-4`] -/
def averageWidth (widths : List Nat) : Rat :=
  let own := widths.filter (· ≠ 0)
  if own.isEmpty then 0 else ((own.foldl (· + ·) 0 : Nat) : Rat) / own.length

/-- The same as versions 0 to 2 had it: the widths of the letters `a` to `z` and of the space, each with its weight, by 1000.
[`os2#xavgcharwidth/10,12`] -/
def oldWeights : List Nat := [64, 14, 27, 35, 100, 20, 14, 42, 63, 3, 6, 35, 20, 56, 56, 17, 4, 49, 56, 71, 31, 10, 18, 3, 18, 2]
def oldAverageWidth (letters : List Nat) (space : Nat) : Rat :=
  (((letters.zip oldWeights).foldl (fun sum (w, f) => sum + w * f) (space * 166) : Nat) : Rat) / 1000

/-! ## Classes -/

/-- The class of a weight on the axis `wght`, and that of a width on `wdth`, which has nine of them (`os2#usweightclass`,
`os2#uswidthclass`): each width stands for a percentage, and a value between two of them has a class between theirs, which is rounded (`Rules.ofFvar.widthClassOf`).
[`dvaraxistag_wght#additional-information/6`, `os2#os2-table-and-opentype-font-variations/8`, `os2#usweightclass/4`, `os2#uswidthclass/6,7`] -/
def weightOf (wght : Rat) : Nat := (max 1 (min 1000 wght) + 1 / 2).floor.toNat
/-- [`dvaraxistag_wdth#additional-information/8,10`, `os2#os2-table-and-opentype-font-variations/9,10`] -/
def widthOf (wdth : Rat) : Nat := Rules.ofFvar.widthClassOf wdth

/-- The class and the subclass of a family (`os2#sfamilyclass`, `ibmfc#`): the high byte and the low one. A number that is reserved says
nothing of what the family is like.
[`os2#sfamilyclass/1-4,6-8`] -/
def familyClass (sFamilyClass : Int) : Nat × Nat := let n := (sFamilyClass % 0x10000).toNat; (n / 0x100, n % 0x100)

/-- The subclasses that each class of `ibmfc` has. All others are reserved, and so are the classes 6, 11, 13 and 14. -/
def subclasses : List (Nat × List Nat) := [
  (0, [0]), (1, [0, 1, 2, 3, 4, 5, 6, 7, 8, 15]), (2, [0, 1, 2, 15]), (3, [0, 1, 2, 15]), (4, [0, 1, 2, 3, 4, 5, 6, 7, 15]),
  (5, [0, 1, 2, 3, 4, 5, 15]), (7, [0, 1, 15]), (8, [0, 1, 2, 3, 4, 5, 6, 9, 10, 15]), (9, [0, 1, 2, 3, 4, 15]),
  (10, [0, 1, 2, 3, 4, 5, 6, 7, 8, 15]), (12, [0, 3, 6, 7, 15])]
def isReservedClass (sFamilyClass : Int) : Bool :=
  let (class_, subclass) := familyClass sFamilyClass
  !(subclasses.any fun (c, all) => c = class_ && all.contains subclass)

/-- How alike two families are, for a font that takes the place of a missing one (`ibmfc#/5,6`): 2 for the same subclass, 1 for the same class,
and nothing for others and for reserved numbers. The subclasses 0 and 15 say of no family what it is like: they are for one that has none, and for all that fit into no other.
[`os2#sfamilyclass/5`] -/
def likeness (a b : Int) : Nat :=
  if isReservedClass a || isReservedClass b || (familyClass a).1 = 0 then 0
  else if familyClass a = familyClass b && ![0, 15].contains (familyClass a).2 then 2 else if (familyClass a).1 = (familyClass b).1 then 1 else 0

/-- The Unicode ranges that a font says it is for: the numbers of the bits of the four fields (`os2#ulunicoderange`), and the code pages by
those of the two others (`os2#ulcodepagerange`).
[`os2#ulcodepagerange/1-3,5-7,13,14,16-18`, `os2#ulunicoderange/1-6,9,16,17,19,21,23-25,31-36`] -/
def bitsOf (fields : List Nat) : List Nat := fields.zipIdx.flatMap fun (field, k) => ((List.range 32).filter field.testBit).map (32 * k + ·)

/-! ## Documents (`os2#fstype`) -/

/-- What a font lets a document do with it, from the least to the most. -/
inductive Embedding where
  /-- Nothing without the word of its owner. -/
  | restricted
  /-- To be read and printed: the document cannot be changed, and the font is deleted when it is closed. -/
  | preview
  /-- To be changed, too; the font is deleted all the same (`os2#fstype/8`). -/
  | editable
  /-- To be installed for good. -/
  | installable
deriving DecidableEq, Repr, Inhabited

/-- What the first four bits say (`os2#fstype/9`). Of a font of versions 0 to 2 that has several of them the one that lets it do the most
counts (`os2#fstype/22,26`), and the same is done for later ones, which are not to have that. A font is restricted only when its bit stands alone, also beside bit 0, which has no meaning
(`os2#fstype/13`).
[`os2#fstype/1,2,10,19,23,25`, `os2/fsType/3,6,8-10`] -/
def embedding (fsType : Nat) : Embedding :=
  if fsType.testBit 3 then .editable
  else if fsType.testBit 2 then .preview
  else if fsType % 16 = 2 then .restricted
  else .installable

/-- Whether all of the font has to go into the document, and whether only its bitmaps can: bits 8 and 9, which versions 0 and 1 do not have
(`os2#fstype/21`).
[`os2#fstype/20`] -/
def isWhole (version fsType : Nat) : Bool := version ≥ 2 && fsType.testBit 8
/-- [`os2/fsType/14,15`] -/
def isBitmapsOnly (version fsType : Nat) : Bool := version ≥ 2 && fsType.testBit 9

/-- Whether a font can be put into a document (`os2#fstype/6`).
[`os2/fsType/13,16,17`] -/
def canBeEmbedded (version fsType : Nat) (hasBitmaps : Bool) : Bool :=
  embedding fsType ≠ .restricted && (!isBitmapsOnly version fsType || hasBitmaps)

/-! ## Sizes (`os2#usloweropticalpointsize`, `os2#usupperopticalpointsize`) -/

/-- Whether a font is for a size, in twentieths of a point: from the lower one on, and below the upper one, where 0xFFFF has no end.
[`os2#usloweropticalpointsize/1,3-5`, `os2#usupperopticalpointsize/1,3-5,7,11`] -/
def isForSize (lower upper size : Nat) : Bool := lower ≤ size && (upper = 0xFFFF || size < upper)

/-! ## `PCLT` -/

/-- The parts of `fontNumber` (`pclt#fontnumber`): whether the font was converted, its maker, and the number that the maker gave it.
[`pclt#fontnumber/1,2,4,5`] -/
def fontNumber (n : Nat) : Bool × Nat × Nat := (n.testBit 31, n / 2 ^ 24 % 2 ^ 7, n % 2 ^ 24)

/-- The parts of `style`: the structure, the width and the posture, and of `typeFamily`: the maker and the family.
[`pclt#style/1-4`] -/
def pcltStyle (n : Nat) : Nat × Nat × Nat := (n / 2 ^ 5 % 2 ^ 5, n / 2 ^ 2 % 2 ^ 3, n % 2 ^ 2)
/-- [`pclt#typefamily/1-3`] -/
def pcltFamily (n : Nat) : Nat × Nat := (n / 2 ^ 12, n % 2 ^ 12)

/-- A symbol set is a number and a letter (`pclt#symbolset`): the number by 32, and the place of the letter in the alphabet.
[`pclt#symbolset/1,2`] -/
def symbolSet (n : Nat) : Nat × Option Char := (n / 32, if 1 ≤ n % 32 ∧ n % 32 ≤ 26 then some (Char.ofNat (64 + n % 32)) else none)

/-- A string of the table: up to its first zero, without the spaces at its end (`pclt#typeface`, `pclt#filename`).
[`pclt#filename/1`, `pclt#typeface/1`] -/
def pcltString (bytes : List Int) : String :=
  String.ofList (((bytes.takeWhile (· ≠ 0)).map fun b => Char.ofNat (b % 0x100).toNat).reverse.dropWhile (· = ' ')).reverse

/-- Which characters a font has by the bits of `characterComplement` (`pclt#charactercomplement`): one that is 0 says that they are there.
[`pclt#charactercomplement/1`] -/
def isThereInPclt (complement : List Int) (bit : Nat) : Bool :=
  let value := complement.foldl (fun n b => n * 0x100 + (b % 0x100).toNat) 0
  !value.testBit bit

end Metrics

/-- Whether FreeType takes a font for one of bitmaps alone, for which it has no lines: one without outlines, or with `CBLC` or `CBDT`, whose outlines it ignores, and with a strike that has a size across and up. It
looks for strikes in `CBLC`, or else in `EBLC`, or else in `sbix`, as many as the table has room for; those of the first two are none without a table of images. A table without a byte is none for it. -/
def Font.hasBitmapsAlone (f : Font) : Read Bool := do
  let own? (tag : String) : Read (Option Bytes) := return (← f.table? (.of tag)).filter (·.size ≠ 0)
  let isThere (tags : List String) : Read Bool := tags.anyM fun tag => return (← own? tag).isSome
  if (← isThere ["glyf", "CFF ", "CFF2"]) && !(← isThere ["CBLC", "CBDT"]) then return false
  let sized (b : Bytes) (length : Nat) (sizeOf : Nat → Read (Nat × Nat)) : Read Bool := do
    if b.size < 8 then return false
    let count ← b.u32 4
    if count ≥ 0x10000 then return false
    (List.range (min count ((b.size - 8) / length))).anyM fun k => do let (x, y) ← sizeOf k; return x ≠ 0 && y ≠ 0
  match (← own? "CBLC") <|> (← own? "EBLC"), ← own? "sbix" with
  | some b, _ => return (← isThere ["CBDT", "EBDT"]) && (← sized b 48 fun k => return (← b.u8 (52 + 48 * k), ← b.u8 (53 + 48 * k)))
  | none, some b => sized b 4 fun k => do
    let at_ ← b.u32 (8 + 4 * k)
    if at_ + 4 > b.size then return (0, 0)
    let ppem ← b.u16 at_
    return (ppem, ppem)
  | none, none => return false

/-- The lines of a font at an instance, as the pages choose among its metrics or as somebody else does.
[`recom#stypoascender-stypodescender-and-stypolinegap/1`] -/
def Font.lineMetrics (f : Font) (instance_ : Array Int := #[]) (choice : Metrics.LineChoice := .openType) : Read Metrics.LineMetrics := do
  if choice = .freeType then if ← f.hasBitmapsAlone then return ⟨0, 0, 0⟩
  let os2? ← f.os2?
  let hhea? ← if Rules.has f "hhea" then some <$> f.hhea else pure none
  let typo? := os2?.bind (·.typo?)
  Metrics.lines choice (← f.head).unitsPerEm (hhea?.map fun h => (h.ascender, h.descender, h.lineGap)) (typo?.map fun t => (t.sTypoAscender, t.sTypoDescender, t.sTypoLineGap))
    (typo?.map fun t => (t.usWinAscent, t.usWinDescent)) ((os2?.map (·.base.version)).getD 0) (os2?.any (·.base.fsSelection.testBit SelectionBit.USE_TYPO_METRICS))
    (← f.mvar?) instance_

/-! ## Rules -/

namespace Rules

private def typo? (f : Font) : Read (Option (Os2 × Os2Typo)) := return (← f.os2?).bind fun t => t.typo?.map (t, ·)
private def sizes? (f : Font) : Read (Option Os2OpticalSizes) := return (← f.os2?).bind (·.opticalSizes?)
private def subscripts? (f : Font) : Read (Option Os2Base) := os2? f

/-- What `OS/2` asks of a font.
[`os2/fsSelection/12`, `os2/fsType/2`] -/
def ofOs2 : List Rule := [
  needs "os2#/1" (has · "head") ["OS/2"],
  .about os2? "os2#os2-table-formats/2" (fun _ t => return t.version ≥ 4) .should,
  .about os2? "os2#fstype/9" (fun _ t => return [0, 2, 4, 8].contains (t.fsType % 16)) .should,
  .about subscripts? "os2#ysubscriptxsize/4" (fun _ t => return t.ySubscriptXSize > 0) .should,
  .about subscripts? "os2#ysubscriptysize/4" (fun _ t => return t.ySubscriptYSize > 0) .should,
  .about subscripts? "os2#ysuperscriptxsize/4" (fun _ t => return t.ySuperscriptXSize > 0) .should,
  .about subscripts? "os2#ysuperscriptysize/4" (fun _ t => return t.ySuperscriptYSize > 0) .should,
  .about subscripts? "os2#ystrikeoutsize/3" (fun _ t => return t.yStrikeoutSize > 0) .should,
  .about os2? "os2#ulunicoderange/8" fun _ t => return t.ulUnicodeRange4 / 2 ^ 27 = 0,
  .about os2? "os2#fsselection/4" fun _ t => return t.fsSelection / 2 ^ (if t.version ≥ 4 then 10 else 7) = 0,
  .about (fun f => do return (← os2? f).bind fun t => (f.head.toOption).map (t, ·)) "os2#fsselection/7" fun _ (t, h) => return t.fsSelection % 2 = h.macStyle / 2 % 2,
  .about (fun f => do return (← os2? f).bind fun t => (f.head.toOption).map (t, ·)) "os2#fsselection/9" fun _ (t, h) => return t.fsSelection / 32 % 2 = h.macStyle % 2,
  .about os2? "os2#fsselection/11" fun _ t => return !t.fsSelection.testBit SelectionBit.REGULAR || (!t.fsSelection.testBit SelectionBit.ITALIC && !t.fsSelection.testBit SelectionBit.BOLD),
  .about os2? "os2#fsselection/17" (fun _ t => return Metrics.usesTypoMetrics t.version t.fsSelection) .should,
  .about os2? "os2#fsselection/29" (fun f t => do
    let some n ← names? f | return true
    return !(t.version ≥ 4 && t.fsSelection.testBit SelectionBit.WWS) || (← list n.nameRecord).all fun r => ![21, 22].contains r.nameID) .should,
  .about os2? "os2#fsselection/48" fun _ t => return t.version ≥ 4 || t.fsSelection / 2 ^ 7 = 0,
  .about os2? "os2#fsselection/51" fun _ t => return t.version < 4 || t.fsSelection / 2 ^ 10 = 0,
  .about (fun f => if hasTrueType f then typo? f else return none) "os2#uswinascent/8" (fun f (_, t) => return (t.usWinAscent : Int) ≥ (← f.head).yMax) .should,
  .about (fun f => if hasTrueType f then typo? f else return none) "os2#uswindescent/10" (fun f (_, t) => return (t.usWinDescent : Int) ≥ -(← f.head).yMin) .should,
  .about (fun f => return (← f.os2?).bind (·.codePages?)) "os2#ulcodepagerange/12" fun _ t => do
    let reserved := List.range' 9 7 ++ List.range' 22 7 ++ List.range' 32 16
    return (Metrics.bitsOf [t.ulCodePageRange1, t.ulCodePageRange2]).all (!reserved.contains ·),
  .about sizes? "os2#usloweropticalpointsize/9" fun _ t => return t.usLowerOpticalPointSize < t.usUpperOpticalPointSize,
  .about sizes? "os2#usupperopticalpointsize/9" fun _ t => return t.usUpperOpticalPointSize > t.usLowerOpticalPointSize,
  .about (fun f => if isVariable f then typo? f else return none) "os2#os2-table-and-opentype-font-variations/1" (fun _ (t, _) =>
    return Metrics.usesTypoMetrics t.base.version t.base.fsSelection) .should,
  .about (fun f => if isVariable f && has f "hhea" then typo? f else return none) "os2#os2-table-and-opentype-font-variations/2" (fun f (_, t) => do
    let h ← f.hhea
    return (h.ascender, h.descender, h.lineGap) = (t.sTypoAscender, t.sTypoDescender, t.sTypoLineGap)) .should,
  .about (fun f => if hasTrueType f then os2? f else return none) "os2#xavgcharwidth" (fun f t => do
    let metrics ← f.horizontalMetrics
    let widths ← (List.range (← f.numGlyphs)).mapM fun glyph => return (← metrics.get glyph).advance
    return t.version < 3 || ((t.xAvgCharWidth : Rat) - Metrics.averageWidth widths).floor.natAbs ≤ 1) .should]

/-- The sizes for which the recommendations want records in `hdmx`. -/
def hdmxSizes : List Nat := [11, 12, 13, 15, 16, 17, 19, 21, 24, 27, 29, 32, 33, 37, 42, 46, 50, 54, 58, 67, 75, 83, 92, 100]

/-- Whether a font is one of symbols, by its mapping of characters. -/
def isSymbolFont (f : Font) : Read Bool := do
  let some h ← cmap? f | return false
  return (← list h.encodingRecords).any fun r => (r.platformID, r.encodingID) = (3, 0)

/-- What the recommendations ask of a font (`recom`).
[`name#windows-encoding-ids/2`, `recom#name-strings/18,19`] -/
def ofRecom : List Rule :=
  [.about (fun f => return some f.tables.toList) "recom#table-alignment/4" fun _ all => return all.all (·.offset % 4 = 0),
   .about (fun f => do
      if let some g ← f.glyphs? then return some (← g.get 0).isSome
      let some t ← f.cff? | return none
      return some (!(← Cff.exactOutline t (← f.head).unitsPerEm 0 mostOperators).points.isEmpty)) "recom#glyph-0-the-notdef-glyph/3" (fun _ hasOutline => return hasOutline) .should,
   .about (fun f => return if has f "glyf" then some (has f "CFF " || has f "CFF2") else none) "recom#mixing-outline-formats/1" (fun _ both => return !both) .should,
   .about (fun f => if has f "hdmx" then head? f else return none) "recom#hdmx-table/2" (fun _ h => return h.flags.testBit 2 || h.flags.testBit 4) .should,
   .about (fun f => if hasTrueType f then head? f else return none) "recom#hdmx-table/4" (fun f h => return has f "hdmx" || !(h.flags.testBit 2 || h.flags.testBit 4)) .should,
   .about (fun f => f.table? (.of "hdmx")) "recom#hdmx-table/8" (fun f b => do
      let own := (← list (← Hints.HdmxHeader.read (← f.numGlyphs) b).records).map (·.pixelSize)
      return hdmxSizes.all own.contains) .should,
   .about (fun f => if has f "CFF " then some <$> f.hhea else return none) "recom#hmtx-table/3" fun f h => return h.numberOfHMetrics = (← f.numGlyphs),
   .about trueType? "recom#loca-table/1" (fun _ g => return !g.long || (← list g.offsets).all (· % 2 = 0)) .should,
   .about (fun f => if hasTrueType f then head? f else return none) "recom#ltsh-table/2" (fun f h => return has f "LTSH" || !(h.flags.testBit 2 || h.flags.testBit 4)) .should,
   .about (fun f => if has f "CFF " || has f "CFF2" then some <$> f.maxp else return none) "recom#maxp-table/2" fun _ (_, more) => return more.isNone,
   .about names? "recom#name-table/8" fun _ t => return isChain (fun a b => List.le [a.platformID, a.encodingID, a.languageID, a.nameID] [b.platformID, b.encodingID, b.languageID, b.nameID]) (← list t.nameRecord),
   .about names? "recom#name-table/7" (fun _ t => do
      -- each name that a platform has in some language it has in English
      let own ← list t.nameRecord
      let english : List (Nat × Nat) := [(Platform.windows, 0x0409), (Platform.macintosh, 0)]
      return own.all fun r => match english.lookup r.platformID with
        | some language => own.any fun q => q.platformID = r.platformID && q.nameID = r.nameID && q.languageID = language
        | none => true) .should,
   .about names? "recom#name-table/9" fun f t => do
      let some h ← cmap? f | return true
      let ids := (← list h.encodingRecords).map fun r => (r.platformID, r.encodingID)
      return (← list t.nameRecord).all fun r => ids.contains (r.platformID, r.encodingID),
   .about (fun f => if isVariable f then names? f else return none) "recom#name-strings/10" fun _ t => do
      let own := (← list t.nameRecord).map (·.nameID)
      return own.contains 16 && own.contains 17,
   .about names? "recom#name-strings/21" fun _ t => do
      -- the two names for PostScript: the same, printable, and without the ten characters that say something there. Others with this number can be ignored (`recom#name-strings/17`)
      let forbidden := "[](){}<>/%".toList.map Char.toNat
      let named (platform encoding language : Nat) := do
        return (← list t.nameRecord).find? fun r => r.nameID = 6 && r.platformID = platform && r.encodingID = encoding && r.languageID = language
      let macintosh ← (← named Platform.macintosh 0 0).mapM fun r => do (List.range r.length).mapM (← r.stringOffset.bytes).u8
      let windows ← (← named Platform.windows 1 0x409).mapM fun r => do return (← units? r.stringOffset r.length).getD [0]
      let isPlain (codes : List Nat) : Bool := codes.all fun c => 33 ≤ c && c ≤ 126 && !forbidden.contains c
      return macintosh.all isPlain && windows.all isPlain && (macintosh.isNone || windows.isNone || macintosh = windows),
   .about (fun f => do if ← isSymbolFont f then os2? f else return none) "recom#panose-values/2" fun _ t => return (← list t.panose).head? = some 5,
   .about (fun f => do if ← isSymbolFont f then names? f else return none) "recom#non-standard-symbol-fonts/5" fun _ t => return (← list t.nameRecord).all fun r => r.platformID ≠ Platform.windows || r.encodingID = 0,
   .about (fun f => do if ← isSymbolFont f then os2? f else return none) "recom#non-standard-symbol-fonts/7" fun _ t => return (← list t.panose).head? = some 5,
   .about (fun f => do if ← isSymbolFont f then cmap? f else return none) "recom#non-standard-symbol-fonts/8" fun _ h => do
      ((← list h.encodingRecords).filter fun r => (r.platformID, r.encodingID) = (3, 0)).allM fun r => return (← (← r.subtableOffset.bytes).u16 0) = 4,
   needs "recom#opentype-cjk-font-guidelines/7" (fun f => has f "vhea" || has f "vmtx") ["vhea", "vmtx"],
   needs "recom#opentype-cjk-font-guidelines/8" (fun f => has f "vhea" && (has f "CFF " || has f "CFF2")) ["VORG"] .should,
   needs "recom#kern-table/11" (fun f => isVariable f && has f "kern") ["GPOS"] .should,
   needs "recom#embedded-bitmaps/8" (has · "EBDT") ["cmap", "head", "hhea", "hmtx", "maxp", "name", "OS/2", "post"],
   .about (fun f => if isVariable f then (return (← f.fvar?)) else return none) "recom#fvar-table/2" (fun _ t => return t.instanceCount = 0 || t.instanceSize = 4 * t.axisCount + 6) .should]

end Rules

end Fonts
