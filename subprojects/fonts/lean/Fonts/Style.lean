import Fonts.Rules.Variations
import Fonts.Gen.Meta
import Fonts.Gen.Subtags
import Fonts.Gen.Sbix
import Fonts.Gen.Hints
import Fonts.Gen.Dsig
import Fonts.Layout.Lines
import Fonts.Woff.Wire

/-!
# What a font says of itself

Names of styles (`stat`), languages (`meta`), the box of ideographs (`baselinetags`), the
tallest and deepest glyphs by size (`vdmx`), pictures (`sbix`), and what a signature is about (`dsig`).
-/

namespace Fonts

open Rules

/-! ## Names of styles -/

namespace Stat

/-- Whether a label is about an axis with a value, how good it fits if several do, and which one counts where they touch
(`stat#axis-value-table-format-2`):

- A value alone counts before a range that ends there, and before one that begins there, if the range is not meant to have its name for just
  this value.
- Of two ranges that meet the higher one counts, but not when the lower one is meant for this value and the higher one for a larger one
  (`stat#axis-value-table-format-2/14`). That is so for a range of one value, too, which has nothing but that in common with its neighbor. Of two that have more in common the one that lies inside of the other is ignored, and else the
  higher one counts (`stat#axis-value-table-format-2/18,20`); of two that are the same the first one does (`stat#axis-value-table-format-2/19`).
[`stat#axis-value-table-format-2/12,15-17,21`, `stat#axis-value-tables/45`, `stat/Flags/1-3`] -/
def isBetter (value : Int) (a b : AxisLabel) : Bool :=
  let own (x : AxisLabel) : Int := (x.values.head?.map (·.2)).getD 0
  match a.range?, b.range? with
  | none, none => false
  | none, some r => !(value = r.1 && own b = r.1)
  | some r, none => value = r.1 && own a = r.1
  | some r, some q =>
    if r = q then false
    else if r.1 = value && q.2 = value then !(own b = value && own a > value)
    else if q.1 = value && r.2 = value then own a = value && own b > value
    else if q.1 ≤ r.1 && r.2 ≤ q.2 then false
    else if r.1 ≤ q.1 && q.2 ≤ r.2 then true
    else r.1 > q.1

/-- [`stat#axis-value-table-format-2/7-10`] -/
def covers (x : AxisLabel) (value : Int) : Bool := match x.range? with
  -- a range without an end has the least or the largest number that there is, and every value is in it
  | some (low, high) => low ≤ value && value ≤ high
  | none => x.values.any (·.2 = value)

/-- The label for the value of one axis. -/
def labelOf? (all : List AxisLabel) (axis : Nat) (value : Int) : Option AxisLabel :=
  ((all.filter fun x => x.format ≠ 4 && x.values.head?.any (·.1 = axis) && covers x value).foldl (init := none) fun best x => match best with
    | some y => if isBetter value x y then some x else some y
    | none => some x)

/-- The labels that make the name of a style with some values (`stat#alternate-font-family-models`, `stat#axis-value-table-format-4/6-8`): of
those for several axes together the one that has the most of them counts, and the first of two with as many; every axis that it leaves has the
label of its own value. Labels that say something of older fonts are not about this one (`stat#flags/6`). They come in the order of
`axisOrdering`, and one for several axes has the lowest of theirs (`stat#axis-value-table-format-4/11`).
[`stat#alternate-font-family-models/31`, `stat#axis-records/13,15,16`, `stat#axis-value-table-format-1/2`, `stat#axis-value-table-format-3/2`, `stat#axis-value-table-format-4/5,9,10`,
`stat#flags/2,5`] -/
def labelsOf (axes : List AxisRecord) (all : List AxisLabel) (values : List (Nat × Int)) : List AxisLabel :=
  let all := all.filter fun x => x.flags % 2 = 0
  let whole := all.filter fun x => x.format = 4 && x.values.all fun v => values.contains v
  let best := whole.foldl (init := none) fun best x => match best with
    | some (y : AxisLabel) => if x.values.length > y.values.length then some x else some y
    | none => some x
  let there := (best.map fun x => x.values.map (·.1)).getD []
  let others := (values.filter fun (axis, _) => !there.contains axis).filterMap fun (axis, value) => labelOf? all axis value
  let order (x : AxisLabel) : Nat := ((x.values.filterMap fun (axis, _) => (axes[axis]?).map (·.axisOrdering)).min?).getD 0
  (best.toList ++ others).mergeSort fun a b => order a ≤ order b

/-- The numbers of the names of a style: without those that need not be said (`stat#flags/7`), and if that leaves none, the name that the font has for this (`stat#style-attributes-header`), or in a table of version 1.0, which has no such
name, that of the weight (`stat#flags`).
[`stat#flags/9,11`, `stat#style-attributes-header/6-9`, `stat/Flags/4`] -/
def nameOf (h : Header) (axes : List AxisRecord) (own : List AxisLabel) : List Nat :=
  let said := own.filter fun x => x.flags / 2 % 2 = 0
  if !said.isEmpty then said.map (·.name)
  else
    let weight := own.find? fun x => x.values.any fun (axis, _) => (axes[axis]?).any (·.axisTag = .of "wght")
    (h.elidedFallbackNameID <|> weight.map (·.name)).toList

/-- The two names that an application with a smaller model of families needs (`stat#alternate-font-family-models/7,8,18,36`): what is no weight,
width, italic or slant goes to the family, and in a model of four styles also every weight but regular and bold, and every width. Names that need not be said are left out of both, and a style that has none left is called as
in `nameOf`: a light font is the regular one of a light family.
[`stat#alternate-font-family-models/9,11-13,33-35`] -/
def projected (h : Header) (axes : List AxisRecord) (own : List AxisLabel) (isOfFour : Bool) : List Nat × List Nat :=
  let tagsOf (x : AxisLabel) : List Tag := x.values.filterMap fun (axis, _) => (axes[axis]?).map (·.axisTag)
  let isStyle (x : AxisLabel) : Bool :=
    let allowed := if isOfFour then ["ital", "slnt"] else ["wght", "wdth", "ital", "slnt"]
    (tagsOf x).all (allowed.map Tag.of).contains ||
      (isOfFour && tagsOf x = [.of "wght"] && x.values.any fun (_, value) => value = 400 * 0x10000 || value = 700 * 0x10000)
  let (style, family) := own.partition isStyle
  ((family.filter fun x => x.flags / 2 % 2 = 0).map (·.name), nameOf h axes style)

/-- The value that a style is linked to, such as the bold one of a weight (`stat#axis-value-table-format-3/4,6,7`). A label that is about older fonts of the family links none of this one (`stat#flags/6`). -/
def linked? (all : List AxisValueTable) (axis : Nat) (value : Int) : Option Int := all.findSome? fun
  | .format3 t => if t.axisIndex = axis ∧ t.value = value ∧ t.flags % 2 = 0 then some t.linkedValue else none
  | _ => none

end Stat

/-! ## Languages (`meta#dlng-and-slng-design-and-supported-languages`) -/

namespace Meta

/-- What one tag of a list says: a language, a script, a region and other subtags. -/
structure ScriptLangTag where
  language? : Option String := none
  script? : Option String := none
  region? : Option String := none
  others : List String := []
deriving Repr, DecidableEq, Inhabited

private def areLetters (s : String) : Bool := s.all fun c => c.isAlpha && c.val < 0x80
private def areDigits (s : String) : Bool := s.all Char.isDigit
private def areAlphanumeric (s : String) : Bool := s.all fun c => c.isAlphanum && c.val < 0x80

/-- Whether a subtag stands in a list of IANA's registry, as itself or among those for private use. Capitals say nothing. -/
def isRegistered (all subtag : String) : Bool :=
  let s := subtag.toLower
  (all.toLower.splitOn " ").any fun own => own = s || (own.contains '.' && match own.splitOn ".." with
    | [first, last] => s.length = first.length && first ≤ s && s ≤ last
    | _ => false)

/-- A tag by the grammar of the page (`meta#scriptlangtag-values/6,20,24`): a language, a script or both, then a region, variants, extensions and what is for private use, each of the form that BCP 47 has for it (RFC 5646 §2.1). Its
subtags have to be valid, too (`meta#scriptlangtag-values/13`): all but those of extensions and of private use stand in IANA's registry, no variant and no extension is there twice (§2.2.9), and behind a short language there is no more
than one extended one (§2.2.2, rule 4). Another tag is ignored, and so are scripts that say nothing (`meta#scriptlangtag-values/36,37`).
[`meta#dlng-and-slng-design-and-supported-languages/3`, `meta#scriptlangtag-values/5,7-12,35,38,44`] -/
def ScriptLangTag.ofString? (text : String) : Option ScriptLangTag := do
  let parts := text.splitOn "-"
  guard (parts.all fun p => 1 ≤ p.length && p.length ≤ 8 && areAlphanumeric p)
  let isScript (p : String) : Bool := areLetters p && p.length = 4
  let isRegion (p : String) : Bool := (areLetters p && p.length = 2) || (areDigits p && p.length = 3)
  let (languages, parts) := match parts with
    | p :: rest =>
      if isScript p then ([], p :: rest)
      else
        let more := rest.takeWhile fun q => areLetters q && q.length = 3
        (p :: more, rest.drop more.length)
    | [] => ([], [])
  let (script?, parts) := match parts with
    | p :: rest => if isScript p then (some p, rest) else (none, p :: rest)
    | [] => (none, [])
  guard (!script?.any fun s => ["zinh", "zyyy", "zxxx", "zzzz"].contains s.toLower)
  let (region?, parts) := match parts with
    | p :: rest => if isRegion p then (some p, rest) else (none, p :: rest)
    | [] => (none, [])
  let own := parts.takeWhile (·.length ≠ 1)
  guard ((own.map (·.toLower)).Nodup && areExtensions parts.length [] (parts.drop own.length))
  -- what stands in the registry has the form of its kind
  guard (languages.length ≤ 2 && (languages.take 1).all (isRegistered Subtags.languages) && (languages.drop 1).all (isRegistered Subtags.extendedLanguages))
  guard (script?.all (isRegistered Subtags.scripts) && region?.all (isRegistered Subtags.regions) && own.all (isRegistered Subtags.variants))
  return { language? := if languages.isEmpty then none else some ("-".intercalate languages), script?, region?, others := parts }
where
  /-- One letter or digit, and behind it what it is for. `x` is for private use, up to the end. -/
  areExtensions : (left : Nat) → (seen : List String) → List String → Bool
    | _, _, [] => true
    | 0, _, _ => false
    | left + 1, seen, p :: more =>
      if p.toLower = "x" then !more.isEmpty
      else
        let own := more.takeWhile (·.length ≠ 1)
        !own.isEmpty && !seen.contains p.toLower && areExtensions left (p.toLower :: seen) (more.drop own.length)

/-- The script of a tag: its own, or the one that its language is usually written in (`meta#scriptlangtag-values/17`). -/
def ScriptLangTag.usualScript? (t : ScriptLangTag) : Option String :=
  t.script? <|> t.language?.bind fun l => Subtags.usualScripts.lookup ((l.toLower.splitOn "-").headD "")

/-- The tags of a list with commas, after each of which can be spaces.
[`meta#dlng-and-slng-design-and-supported-languages/1,2,4`] -/
def tagsOf (text : String) : List ScriptLangTag :=
  (text.splitOn ",").filterMap fun part => ScriptLangTag.ofString? (part.trimAscii.toString)

/-- What a font says for `dlng` or `slng`: the first record counts. A font that says for which languages it is made and not which ones it can
write says both with that; the other way round it says nothing of the first (`meta#dlng-and-slng-design-and-supported-languages/24`).
[`meta#dlng-and-slng-design-and-supported-languages/23`] -/
def languages (own : List (Tag × String)) (tag : String) : Option (List ScriptLangTag) :=
  let find (tag : String) : Option String := (own.find? (·.1 = .of tag)).map (·.2)
  (find tag <|> if tag = "slng" then find "dlng" else none).map tagsOf

end Meta

/-! ## The box of ideographs -/

namespace Base

/-- The scripts and languages of East Asia, as tags of languages have them (ISO 15924, ISO 639), and the bits of `OS/2` for its letters and its code pages. -/
def eastAsianScripts : List String := ["hani", "hans", "hant", "hanb", "hntl", "hira", "kana", "hrkt", "jpan", "kore", "hang", "jamo", "bopo"]
/-- Chinese, and the languages that the registry has for its kinds: they are written in more than one script, so that the registry has none for them. -/
def chineseLanguages : List String := "zh" :: (Subtags.languagesOfExtended.filter (·.2 = "zh")).map (·.1)
def eastAsianRanges : List Nat :=
  open UnicodeRangeBit in [hangulJamo, hiragana, katakana, bopomofo, hangulCompatibilityJamo, hangulSyllables, cjkUnifiedIdeographs]
def eastAsianCodePages : List Nat :=
  open CodePageBit in [jisJapan, chineseSimplifiedCharsPRCAndSingapore, koreanWansung, chineseTraditionalCharsTaiwanAndHongKongSAR, koreanJohab]

/-- Whether a font is one of East Asia (`baselinetags#ideographic-em-box`): by the languages that it says it is made for, or for a font that says nothing of them by the blocks or the code pages of its `OS/2`. -/
def isEastAsian (made? : Option (List Meta.ScriptLangTag)) (ranges codePages : Nat → Bool) : Bool := match made? with
  | some all => all.any fun t => match t.usualScript? with
    | some s => eastAsianScripts.contains s.toLower
    | none => t.language?.any fun l => chineseLanguages.contains ((l.toLower.splitOn "-").headD "")
  | none => eastAsianRanges.any ranges || eastAsianCodePages.any codePages

/-- A box in design units: where it begins and ends across, and from the bottom to the top. -/
structure EmBox where
  left : Rat
  right : Rat
  bottom : Rat
  top : Rat
deriving Repr, DecidableEq, Inhabited

/-- The box around an ideograph (`baselinetags#ideographic-em-box`): the baselines `ideo` and `idtp` of the horizontal axis, or an em above the first where the second is missing; across from 0 to `idtp` of the vertical axis, or an em;
and for a font of East Asia without `ideo` the typographic ascender and descender (`os2#stypoascender/13`, `os2#stypodescender/13`). A font that is none of these has no such box.
[`baselinetags#example/1-6`, `baselinetags#ideographic-em-box/5-7,9-11,13,16,17,19`, `recom#opentype-cjk-font-guidelines/3`] -/
def ideographicEmBox? (horizontal vertical : List (Tag × Rat)) (unitsPerEm : Nat) (typo? : Option (Rat × Rat)) (isCjk : Bool) : Option EmBox :=
  let find (all : List (Tag × Rat)) (tag : String) : Option Rat := (all.find? (·.1 = .of tag)).map (·.2)
  match find horizontal "ideo" with
  | some bottom => some ⟨0, (find vertical "idtp").getD unitsPerEm, bottom, (find horizontal "idtp").getD (bottom + unitsPerEm)⟩
  | none => if !isCjk then none else typo?.map fun (ascender, descender) => ⟨0, unitsPerEm, descender, ascender⟩

/-- Whether the vertical axis has another place than 0 for `ideo`, of which the page warns (`baselinetags#ideographic-em-box`): the left edge is 0 all the same.
[`baselinetags#ideographic-em-box/14,15`] -/
def hasWrongEdge (vertical : List (Tag × Rat)) : Bool := vertical.any fun (tag, at_) => tag = .of "ideo" && at_ ≠ 0

/-- The nearest integer on the side of 0 (`baselinetags#ideographic-em-box/24`, `baselinetags#ideographic-character-face/38`).
[`baselinetags#ideographic-character-face/37`, `baselinetags#ideographic-em-box/23`] -/
def towardsZero (x : Rat) : Int := if x < 0 then -((-x).floor) else x.floor

/-- The middle of the box, for the baselines in the center.
[`baselinetags#ideographic-character-face/36`, `baselinetags#ideographic-em-box/22`] -/
def EmBox.center (b : EmBox) : Int × Int := (towardsZero ((b.left + b.right) / 2), towardsZero ((b.bottom + b.top) / 2))

/-- The box around the ink of ideographs (`baselinetags#ideographic-character-face`, `baselinetags#ideographic-character-face/18`): each edge from the baselines `icfb` and `icft` of the two axes. Without `icft` the upper edge is as far
inside of the em box as the bottom one is, and so is the left one without `icfb`; without `icft` the right edge is as far inside as the left one. A font without `icfb` in its horizontal axis has no such box.
[`baselinetags#ideographic-character-face/9,17,20-22,24-26,28-30,32,34`] -/
def characterFace? (em : EmBox) (horizontal vertical : List (Tag × Rat)) : Option EmBox :=
  let find (all : List (Tag × Rat)) (tag : String) : Option Rat := (all.find? (·.1 = .of tag)).map (·.2)
  match find horizontal "icfb" with
  | some bottom =>
    let margin := bottom - em.bottom
    let left := (find vertical "icfb").getD margin
    some ⟨left, (find vertical "icft").getD (em.right - left), bottom, (find horizontal "icft").getD (em.top - margin)⟩
  | none => none

end Base

/-! ## The tallest and deepest glyphs by size (`vdmx#`) -/

namespace Hints

/-- Whether the group of a ratio is for a device: all zeros are for every one. A record is `(xRatio, yStartRatio, yEndRatio)`, and that of a
device is reduced with the first of these: 2:2 is the same as 1:1.
[`vdmx#/9,11,12,14,16,17`] -/
def isRatioFor (ratio : Nat × Nat × Nat) (deviceX deviceY : Nat) : Bool :=
  let (x, first, last) := ratio
  if x = 0 ∧ first = 0 ∧ last = 0 then true
  -- `deviceY / deviceX * x` is between the two, without a division
  else first * deviceX ≤ deviceY * x && deviceY * x ≤ last * deviceX

/-- The first group whose ratio is for a device.
[`vdmx#/13,15`] -/
def groupFor? (records : List (Nat × Nat × Nat)) (deviceX deviceY : Nat) : Option Nat := records.findIdx? (isRatioFor · deviceX deviceY)

/-- The highest and the lowest pixel of all glyphs at a height in pixels, where the font says it. Without a record the size is one at which
they are in proportion. -/
def heightsAt? (records : List (Nat × Int × Int)) (yPelHeight : Nat) : Option (Int × Int) := (records.find? (·.1 = yPelHeight)).map (·.2)

/-- What a font asks for at a size (`gasp#gasp-table-formats`): the first range that goes as far as it. The last one goes on without an end, whatever its number says (`gasp#gasp-table-and-opentype-font-variations`).
[`gasp#gasp-table-and-opentype-font-variations/4`, `gasp#gasp-table-formats/2,15`] -/
def behaviorAt? (ranges : List (Rat × Nat)) (ppem : Nat) : Option Nat :=
  ((ranges.dropLast.find? fun (last, _) => (ppem : Rat) ≤ last) <|> ranges.getLast?).map (·.2)

end Hints

/-! ## Pictures (`sbix#`) -/

namespace Sbix

/-- The strike that is used for a size (`sbix#strikes`, `sbix#strikes/11`): of those that have the glyph the smallest that is not smaller, or else
the largest one, and at the same size the one for the pixel density that is nearest. A glyph that some strike has is always drawn with one.
[`sbix#strikes/12,13`] -/
def strikeFor? (strikes : List (Nat × Nat × Bool)) (ppem ppi : Nat) : Option Nat :=
  let there := (strikes.zipIdx.filter (·.1.2.2)).map fun ((size, density, _), k) => (size, density, k)
  let far (a b : Nat) : Nat := max a b - min a b
  let isBetter (a b : Nat × Nat × Nat) : Bool :=
    if a.1 = b.1 then far a.2.1 ppi < far b.2.1 ppi
    else if a.1 ≥ ppem && b.1 ≥ ppem then a.1 < b.1
    else a.1 > b.1
  (there.foldl (init := none) fun best x => match best with
    | some y => if isBetter x y then some x else some y
    | none => some x).map (·.2.2)

/-- Whose picture a glyph has: `dupe` says the number of another glyph (`sbix#glyph-data/11`), whose picture can be that of a third one. `next` gives that number, or nothing for a glyph with a picture of its own; a font whose glyphs lead
around in a circle has none.
[`sbix#glyph-data/10`] -/
def resolve (next : Nat → Read (Option Nat)) : (left glyph : Nat) → Read (Option Nat)
  | 0, _ => return none
  | left + 1, glyph => do match ← next glyph with
    | some other => resolve next left other
    | none => return some glyph

/-- Where the lower left corner of a picture is (`sbix#glyph-data`): from the origin of the glyph, or for one with contours from the lower left
corner of its box.
[`sbix#glyph-data/2-7`] -/
def placeOf (originOffsetX originOffsetY : Int) (box? : Option (Rat × Rat)) : Rat × Rat := match box? with
  | some (xMin, yMin) => (xMin + originOffsetX, yMin + originOffsetY)
  | none => (originOffsetX, originOffsetY)

/-- Whether the outline is drawn, over the picture or in the place of one that is missing (`sbix#header`).
[`sbix#header/3-5`] -/
def drawsOutline (flags : Nat) (hasPicture : Bool) : Bool := !hasPicture || flags / 2 % 2 = 1

end Sbix

/-! ## Signatures (`dsig#table-structure`, `dsig#signatures-for-font-collection-files`) -/

namespace Dsig

/-- Some bytes with others in the place of those from `start` on, as far as there are any. -/
def written (b : ByteArray) (start : Nat) (own : ByteArray) : ByteArray :=
  if start + own.size ≤ b.size then b.extract 0 start ++ own ++ b.extract (start + own.size) b.size else b

/-- What a signature of a collection is about: the whole file with the version, the number of its fonts and their directories as they are, without its `DSIG`, whose three fields in the header are 0, and behind it the flags of the table. No sum is calculated again (`dsig#signatures-for-font-collection-files/9`). `fields` is where these three are, and
`table` where the signature begins: it is the last one in the file (`dsig#signatures-for-font-collection-files/1`).
[`dsig#signatures-for-font-collection-files/4,8`] -/
def signedCollection (file : ByteArray) (fields table flags : Nat) : ByteArray :=
  Woff.put16 (written (file.extract 0 table) fields (.mk (Array.replicate 12 0))) flags

/-- What a signature of format 1 in a font is about (`dsig#table-structure`): the font as it is without the signature, and behind it the flags of the table. Its directory is without `DSIG`, the tables have moved up in the order in which they stand in the file, and `checksumAdjustment` is computed again. The digest is one of PKCS #7.
[`dsig#table-structure/16-18`] -/
def signedContent (tables : List (Tag × ByteArray)) (sfntVersion flags : Nat) : ByteArray :=
  let withAdjustment (n : Nat) : ByteArray := Woff.fontOf sfntVersion ((tables.filter (·.1 ≠ .of "DSIG")).map fun (tag, data) =>
    let data := if tag = .of "head" then written data 8 (Woff.put32 .empty n) else data
    { tag, data, checksum := Woff.checksumOf tag data })
  Woff.put16 (withAdjustment (checksumAdjustment (.ofFile (withAdjustment 0)))) flags

/-- Whether a further signature can be put on a font: bit 0 forbids it.
[`dsig#table-structure/5,6`] -/
def canBeSigned (flags : Nat) : Bool := flags % 2 = 0

end Dsig

end Fonts
