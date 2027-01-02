import Fonts.Gen.Registry
import Fonts.Gen.Common
import Fonts.Table.Device
import Fonts.Layout.Substitute
import Unicode.Gen.Database

/-!
# Which features are on for a text

What the pages of the registered features (`features_ae`, `features_fj`, `features_ko`, `features_pt`, `features_uz`) say of when a feature
is applied: which are always on, by default, or only when somebody asks for them; which turn others off; and what depends on the direction
of the text and on the other features of the font. Script models say where in a word or a syllable the features of their scripts are applied
(`Fonts.Shape.*`).
-/

namespace Fonts.Layout

/-- What the choice of features depends on. -/
structure Occasion where
  isVertical : Bool := false
  isRightToLeft : Bool := false
  /-- Whether glyphs are turned by the client in vertical text, and not by the font (`vrt2`). -/
  turnsGlyphs : Bool := true
  /-- Whether the text is Chinese, Japanese or Korean. -/
  isCjk : Bool := false
  /-- Whether the client itself spaces such text as JLREQ and its like ask, without the font. -/
  spacesCjk : Bool := false
  /-- The features that `GSUB` and `GPOS` have for the text. -/
  there : List String := []
  /-- What the user asks for: a feature with its value, 0 to turn it off. -/
  asked : List (String × Nat) := []
  /-- Which features are on when nobody asks for them, in the place of what the pages say. -/
  default? : Option (String → Bool) := none
deriving Inhabited

/-- What is registered under a tag. `cv01` to `cv99` and `ss01` to `ss20` are one row each. -/
def registered? (tag : String) : Option RegisteredFeature := Registry.features.find? fun f => match f.tags with
  | [first, last] => tag.length = 4 ∧ first ≤ tag ∧ tag ≤ last
  | tags => tags.contains tag

namespace Occasion

def has (o : Occasion) (tag : String) : Bool := o.there.contains tag

/-- The value that a user gave a feature. -/
def says? (o : Occasion) (tag : String) : Option Nat := (o.asked.find? (·.1 = tag)).map (·.2)

/-- Features that make the widths of glyphs fixed: with one of them there is no kerning, unless a user asks for it
(`features_ko#tag-kern/40,41`). -/
def fixedWidths : List String := ["chws", "fwid", "halt", "hwid", "qwid", "twid", "tnum"]
/-- The same for heights in vertical text (`features_uz#tag-vkrn/39,40`). -/
def fixedHeights : List String := ["valt", "vchw", "vhal"]

/-- All features that give glyphs of a horizontal line other widths, by the pages that name every one of them (`features_ae#tag-chws/20`). -/
def ofWidths : List String := ["chws", "fwid", "halt", "hwid", "palt", "pkna", "pnum", "pwid", "qwid", "tnum", "twid"]

/-- Features about one direction of a line. The others hold for both. -/
def horizontalOnly : List String := ["kern", "apkn", "chws", "halt", "palt"]
def verticalOnly : List String := ["vkrn", "vapk", "vchw", "vhal", "vpal", "valt", "vert", "vrt2", "vrtr", "vkna"]

/-- Features that are for some glyphs of a text only: "It should be applied in the appropriate contexts, as determined by script-specific
processing requirements". A model of a script turns them on for these glyphs, and where no model does, nothing has them: the forms of letters
that join (`features_fj#tag-init/18`, `features_fj#tag-fina/18`, `features_fj#tag-isol/22`, `features_ko#tag-medi/15`) and those of Alaph
(`features_fj#tag-fin2/9`, `features_fj#tag-fin3/9`, `features_ko#tag-med2/9`), the parts of a syllable, the jamo, the parts of a
fraction, and what the layout of mathematics applies "to individual glyphs". -/
def ofSomeGlyphs : List String := [
  "init", "medi", "fina", "isol", "fin2", "fin3", "med2", "stch", "ljmo", "vjmo", "tjmo", "numr", "dnom", "dtls", "flac", "ssty",
  "nukt", "akhn", "rphf", "rkrf", "pref", "blwf", "abvf", "half", "pstf", "vatu", "cjct", "cfar", "cpsp", "lfbd", "rtbd", "opbd"]

/-- Whether a feature is on when nobody says anything about it.

- Mirrored and other forms by the direction of the text, with the first features of all.
- `vert` for upright glyphs and `vrtr` for those on their side, or `vrt2` in the place of both when the font turns glyphs
  (`features_uz#tag-vert/10,11,16,17`, `features_uz#tag-vrt2/17`, `features_uz#tag-vrtr/9,10,15,16`): never `vrt2` with one of the others. No glyph has both of the others
  (`features_uz#tag-vert/14`, `features_uz#tag-vrtr/13`): the character says which one is off for it (`verticalOff`).
- `kern`, and `vkrn` in vertical text (`features_ko#tag-kern/25,37`, `features_uz#tag-vkrn/24,36`), but for the glyphs that `palt` or `vpal` changes only when these are on
  (`kernsAlternates`). `apkn` and `vapk` only when `palt` or `vpal` is asked for (`features_ae#tag-apkn/13,14,17,18`, `features_uz#tag-vapk/12,13,16,17`).
- `chws`, `halt`, `vchw` and `valt` in Chinese, Japanese and Korean text that nobody spaces otherwise (`features_ae#tag-chws/18-20,22`,
  `features_fj#tag-halt/10-12,14`, `features_uz#tag-vchw/18-20,22`), and `vhal` where the client spaces it itself (`features_uz#tag-vhal/9,10`). Two of them that exclude each other are not on together, and the
  one for pairs counts (`docs/open-points.md`): `halt` only where the font has no `chws`, and `valt` only where it has no `vchw` (`features_uz#tag-vchw/24`, `features_uz#tag-valt/13`). Elsewhere `valt` is on in
  vertical text (`features_uz#tag-valt/10,11`).
- What is for some glyphs only is not on for a text (`ofSomeGlyphs`). -/
def isDefault (o : Occasion) (tag : String) : Bool :=
  if ["ltra", "ltrm"].contains tag then !o.isVertical && !o.isRightToLeft
  else if ["rtla", "rtlm"].contains tag then !o.isVertical && o.isRightToLeft
  else if o.isVertical ∧ horizontalOnly.contains tag ∨ !o.isVertical ∧ verticalOnly.contains tag then false
  else if ["vert", "vrtr"].contains tag then o.turnsGlyphs || !o.has "vrt2"
  else if tag = "vrt2" then !o.turnsGlyphs
  else if ofSomeGlyphs.contains tag then false
  else if ["kern", "vkrn"].contains tag then true
  else if tag = "valt" then !(o.isCjk && !o.spacesCjk && o.has "vchw")
  else if tag = "apkn" then (o.says? "palt").any (· ≠ 0)
  else if tag = "vapk" then (o.says? "vpal").any (· ≠ 0)
  else if ["chws", "vchw"].contains tag then o.isCjk && !o.spacesCjk
  else if tag = "halt" then o.isCjk && !o.spacesCjk && !o.has "chws"
  else if tag = "vhal" then o.isCjk && o.spacesCjk
  else match (registered? tag).map (·.activation) with
    | some Activation.always | some Activation.on => true
    | _ => false

/-- What a feature turns off when somebody asks for it: the features that its page names, those that name it, and for one that excludes most
others all that are not needed for the script, but for the exceptions of its page (`features_ae#tag-expt/12`, `features_fj#tag-hngl-deprecated/17`, `features_fj#tag-jp78/15`, `features_fj#tag-jp83/10`,
`features_fj#tag-jp90/13`, `features_ko#tag-nalt/13`, `features_pt#tag-smpl/12`). One can exclude the others of `GSUB` alone (`features_ko#tag-ornm/19`), and `cpct` all that are about widths, of which
its page names some (`features_ae#tag-cpct/10`). -/
def excludes (feature other : String) : Bool :=
  let isNeeded (b : String) : Bool := !(registered? b).any (·.activation ≠ .always)
  let names (a b : String) : Bool := (registered? a).any fun f =>
    !f.exceptions.contains b && (f.excludes.contains b || a = "cpct" && ofWidths.contains b ||
      b ≠ a && !isNeeded b && (f.excludes.contains "*" || f.excludes.contains "GSUB" && (registered? b).any (!·.gsub.isEmpty)))
  names feature other || (registered? other).any fun f => f.excludes.contains feature && !f.exceptions.contains feature

/-- Features that need another one: they make the kerning of glyphs that have their own widths only with it (`features_ae#tag-apkn/13,17`, `features_uz#tag-vapk/12,16`). -/
def needs? (tag : String) : Option String := if tag = "apkn" then some "palt" else if tag = "vapk" then some "vpal" else none

/-- The value of a feature for a text, 0 if it is off. What a user says counts first, but for what no text can have: kerning beside a feature that fixes the widths or the heights of glyphs, also when both are
asked for (`features_ko#tag-kern/40,41`, `features_uz#tag-vkrn/39,40`), and a feature without the one that it needs (`needs?`). A feature that is on by default gives way to one that excludes it and that
somebody asked for. An italic text of Chinese, Japanese and Korean asks for `kern`, too (`features_fj#tag-ital/11`), and then the widths that nobody asked for give way to that. -/
def value (o : Occasion) (tag : String) : Nat := match o.default? with
  | some isOn => (o.says? tag).getD (if !isOn tag then 0 else if tag = "rand" then byChance else 1)
  | none =>
  let asked := if o.isCjk && !o.isVertical && (o.says? "ital").any (· ≠ 0) && (o.says? "kern").isNone then ("kern", 1) :: o.asked else o.asked
  let says? (tag : String) : Option Nat := (asked.find? (·.1 = tag)).map (·.2)
  let isExcluded (tag : String) : Bool := asked.any fun (other, value) => value ≠ 0 && other ≠ tag && excludes other tag
  let fixed := if o.isVertical then fixedHeights else fixedWidths
  let isFixed (tag : String) : Bool := ["kern", "apkn", "vkrn", "vapk"].contains tag && fixed.any fun other => match says? other with
    | some value => value ≠ 0
    | none => o.has other && o.isDefault other && !isExcluded other
  match says? tag with
  | some value => if isFixed tag || (needs? tag).any fun other => !(says? other).any (· ≠ 0) then 0 else value
  -- one that chooses by chance needs no number (`features_pt#tag-rand/9`)
  | none => if !o.isDefault tag || isFixed tag || isExcluded tag then 0 else if tag = "rand" then byChance else 1

/-- Whether glyphs that `palt` changes, or `vpal` in vertical text, are kerned by default: only when that feature is on, as their own widths
are fixed (`features_ko#tag-kern/29,36`, `features_pt#tag-palt/18`, `features_uz#tag-vkrn/28,35`, `features_uz#tag-vpal/17`). A font that has
`apkn` or `vapk` for them keeps them out of its other kerning, so nothing has to be left out there (`features_ae#tag-apkn/11`). -/
def kernsAlternates (o : Occasion) : Bool :=
  let (palt, apkn) := if o.isVertical then ("vpal", "vapk") else ("palt", "apkn")
  (o.says? palt).any (· ≠ 0) || !o.has palt || o.has apkn

/-- Which of `vert` and `vrtr` a character does not have in vertical text: those that stand upright have the first one, and those on their side the second one (`features_uz#tag-vert/14`,
`features_uz#tag-vrtr/13`), as Unicode's Vertical_Orientation has it, on which the two pages build. -/
def verticalOff (db : Unicode.Database) (c : Nat) : String := match db.verticalOrientation c with
  | .Rotated => "vert"
  | .Transformed_Rotated | .Transformed_Upright | .Upright => "vrtr"

end Occasion

/-- The features that come before all others (`features_pt#tag-rvrn/24,26,34`): what a variable font puts in the place of glyphs for an
instance, also where no other feature is applied. -/
def firstOfAll : List String := ["rvrn"]

/-- The features that come next, together (`features_ae#tag-ccmp/6,13`, `features_ko#tag-locl/13`, `features_ko#tag-ltra`): forms for the
direction, for the language, and characters that are put together or taken apart. -/
def early : List String := ["ltra", "ltrm", "rtla", "rtlm", "locl", "ccmp"]

/-- The features of single characters, `cv01` to `cv99`. For a script whose forms are needed they are applied before those (`features_ae#tag-cv01--cv99/62`). -/
def ofCharacters (tag : String) : Bool := tag.startsWith "cv" && (registered? tag).any (·.tags.length = 2)

/-- For which end of a line a feature is: `lfbd` and `rtbd` in the place of the old `opbd` (`features_ko#tag-opbd-deprecated/10`). They
change where the glyph is and its width (`features_ko#tag-lfbd/5`, `features_pt#tag-rtbd/5`), and are not applied together with features
that fix the width of glyphs or are for vertical text (`features_ko#tag-lfbd/11`, `features_ko#tag-opbd-deprecated/14`,
`features_pt#tag-rtbd/11`). -/
def bounds (o : Occasion) (isStart isEnd : Bool) : List String :=
  if o.isVertical ∨ Occasion.fixedWidths.any (fun tag => tag ≠ "tnum" && o.has tag && o.value tag ≠ 0) then []
  else
    let (left, right) := if o.isRightToLeft then (isEnd, isStart) else (isStart, isEnd)
    (if left then ["lfbd"] else []) ++ (if right then ["rtbd"] else [])

/-- The words of a text that are all in capitals, whose spaces `cpsp` opens: an application can find them "by its own heuristics" (`features_ae#tag-cpsp`). Here a word is a run of letters and marks,
and one in capitals has at least two letters, all of them capitals (`docs/open-points.md`). -/
def inCapitals (db : Unicode.Database) (text : Array Nat) : Array Bool := Id.run do
  let kind (c : Nat) : Option (Option Bool) := match db.generalCategory c with
    | .Lu => some (some true)
    | .Ll | .Lt | .Lo | .Lm => some (some false)
    | .Mn | .Mc | .Me => some none
    | _ => none
  let mut out := Array.replicate text.size false
  let mut start := 0
  for k in [0 : text.size + 1] do
    if (text[k]?.bind kind).isSome then continue
    let letters := (text.extract start k).filterMap fun c => (kind c).join
    if letters.size ≥ 2 && letters.all id then out := (List.range' start (k - start)).foldl (·.set! · true) out
    start := k + 1
  return out

/-- A letter that encloses others, such as the Syriac mark of an abbreviation (`features_pt#tag-stch`): the last glyph that it was taken
apart into goes behind the others, and the rest before them. -/
def enclose {α : Type} (parts enclosed : List α) : List α := parts.dropLast ++ enclosed ++ parts.getLast?.toList

/-- Where its parts are, over a width: those with an odd number at even distances from the start to the end, and those between them as often
as they fill the space (`features_pt#tag-stch`). A part is its number from 0 on, and its place. `widths` are those of the parts. -/
def stretch (widths : List Rat) (width : Rat) : List (Nat × Rat) :=
  let fixed := (List.range widths.length).filter (· % 2 = 0)
  let total := (fixed.map fun k => widths.getD k 0).foldl (· + ·) 0
  let gaps := fixed.length - 1
  let gap := if gaps = 0 then 0 else (width - total) / gaps
  let (out, _) := fixed.foldl (init := ([], 0)) fun (out, at_) k =>
    let own := widths.getD k 0
    let more := widths.getD (k + 1) 0
    let count := if k + 2 ≥ widths.length ∨ more ≤ 0 ∨ gap ≤ 0 then 0 else (gap / more).ceil.toNat
    let step := if count ≤ 1 then 0 else (gap - more) / (count - 1)
    (out ++ [(k, at_)] ++ (List.range count).map (fun (i : Nat) => (k + 1, at_ + own + (i : Rat) * step)), at_ + own + gap)
  out

/-! ## What a font says of its features -/

/-- For which sizes a font is made, by the parameters of the feature `size`, in tenths of a point (`features_pt#tag-size/20,24,25,30,35`): the size
that it is designed for, which is not 0, and the range that it is recommended for, from above the first number up to the second one. A font
without a range has 0 in all fields after the first. -/
structure SizeRange where
  design : Nat
  range? : Option (Nat × Nat) := none
  /-- The name of the group of fonts that differ only by size, in the table `name`. -/
  subfamily : Nat := 0
  name : Nat := 0
deriving Repr, DecidableEq, Inhabited

/-- What the five numbers say (`features_pt#tag-size/28`): with 0 for the second one those after it are ignored. One that has a range has a name, too, among those of the font's own. -/
def SizeRange.of (design subfamily name start stop : Nat) : Option SizeRange :=
  if design = 0 then none
  else if subfamily = 0 then some { design }
  else if name < 256 ∨ 32767 < name ∨ stop ≤ start then none
  else some { design, range? := some (start, stop), subfamily, name }

/-- Whether a font is the recommended one at a size (`features_pt#tag-size/18`). -/
def SizeRange.isFor (r : SizeRange) (size : Nat) : Bool := r.range?.all fun (start, stop) => start < size ∧ size ≤ stop

end Fonts.Layout
