import Fonts.Apple.Positions

/-!
# Which of Apple's tables a client uses, and with which settings

Apple's features are types with settings (`apple/feat`, `apple/F`), and a client of today is asked for features by the tags of OpenType. The manual joins the two only for `ss01` to `ss20`. It says nothing of a font that has OpenType's tables, too.
-/

namespace Fonts.Apple

open Layout

/-- A setting of Apple's registry that a tag of OpenType stands for: its type, the setting that turns it on, and the one that turns it off. -/
structure Meaning where
  tag : String
  type : Nat
  on : Nat
  off : Nat
deriving Repr, DecidableEq, Inhabited

/-- The sets of `ss01` to `ss20` are feature 35 (`apple/F#37`), whose settings go on in twos from 2. -/
def stylisticSets : List Meaning :=
  (List.range 20).map fun k => { tag := s!"ss{(k + 1) / 10}{(k + 1) % 10}", type := 35, on := 2 * k + 2, off := 2 * k + 3 }

/-- What a client does with Apple's tables where the manual leaves it open or the client does something else. -/
structure Manner where
  morph : MorphManner := {}
  kern : KernManner := {}
  meanings : List Meaning := stylisticSets
  /-- Whether the value of `aalt` is a setting of feature 17, whose settings are sets of glyphs without names (`apple/F#19`). -/
  hasAlternatives : Bool := false
  /-- Whether a language tag is read as loosely as this: it ends at its first character that is no letter, digit, `-` or `_`, `_` is `-` in it, and it has 63 characters at most. -/
  readsLooseTags : Bool := false
  /-- Whether vertical text has the rules of `GSUB` in a font that has these and `morx`. -/
  prefersGsubInColumns : Bool := false
  /-- Whether `trak` counts only in a font with `STAT`, and only for the first glyph of what a reader sees as one character. By the manual every glyph gets it (`apple/trak#1`). -/
  tracksModernFonts : Bool := false
  tracksGraphemes : Bool := false
  /-- Below the first size of `trak` and above its last one the value of that size counts, and values are whole units. By the manual the line goes on (`apple/trak#1`). -/
  holdsTracks : Bool := false
  /-- The size in points of a text that has none. -/
  points : Rat := 12
  /-- Whether glyphs of characters that nobody sees stay unseen when a rule has changed them. -/
  hidesChanged : Bool := false
  /-- Beside `GPOS` only pairs along the line are kerned. -/
  isSimpleBesideGpos : Bool := false
  /-- Whether marks lose their widths in a font with `morx` and without `kerx`, in scripts without rules of their own. Apple's manual cancels no width. -/
  cancelsWidths : Bool := false
  /-- Whether marks keep their widths in a font whose `kern` has a state table. -/
  keepsWidthsForMachines : Bool := false
deriving Repr, DecidableEq, Inhabited

/-- Whether a language is one that a tag of `ltag` names: the tag itself, or what begins with it and goes on behind a hyphen (RFC 4647, 3.3.1), whatever the case of the letters is. -/
def isLanguage (tag language : String) : Bool :=
  let (tag, language) := (tag.toLower, language.toLower)
  tag = language || language.startsWith (tag ++ "-")

/-- The settings for what somebody asks by OpenType's tags, in the order in which it is asked, and for the language of a text. Only features count that the font names in `feat`. Small capitals have a newer feature and an older one, which the manual doesn't want any more (`apple/F#7`, `apple/F#39`): who asks for them gets both. -/
def Manner.settings (m : Manner) (names : List FeatureName) (languages : List String) (language : String) (asked : List (String × Nat)) : List Setting :=
  let has (type : Nat) : Bool := names.any fun n => n.type = type && !n.settings.isEmpty
  let isExclusive (type : Nat) : Bool := names.any fun n => n.type = type && n.isExclusive
  let of (tag : String) (value : Nat) : List Setting :=
    if m.hasAlternatives && tag = "aalt" then (if has 17 then [(17, value)] else [])
    else (m.meanings.filter (·.tag = tag)).filterMap fun own => if has own.type || (own.type = 37 && own.on = 1 && has 3) then some (own.type, if value ≠ 0 then own.on else own.off) else none
  let all := lastSettings isExclusive (asked.flatMap fun (tag, value) => of tag value)
  let all := if all.contains (37, 1) then (3, 3) :: all else all
  let read (tag : String) : String := if !m.readsLooseTags then tag else String.ofList (((tag.toList.takeWhile fun c => c.isAlphanum || c = '-' || c = '_').take 63).map fun c => if c = '_' then '-' else c)
  all ++ languages.zipIdx.filterMap fun (tag, k) => if read tag ≠ "" && isLanguage (read tag) (read language) then some (languageFeature, k + 1) else none

/-- What a font has in `morx`, or in the older `mort`, and which of the two it is. -/
def chainsOf (f : Font) : Read (Option (List Chain × Bool)) := do
  for (tag, isExtended) in [("morx", true), ("mort", false)] do
    if let some b ← f.table? (.of tag) then
      if let .ok all := chains b isExtended then
        if !all.isEmpty then return some (all, isExtended)
  return none

/-- The scalars of the global tuples of `gvar`, as for `gvar` itself (`apple/kerx#9`). -/
def globalScalars (f : Font) (instance_ : List Int) : Read (List Rat) := do
  let some v ← f.glyphVariations? | return []
  (← v.sharedTuples.toArray).toList.mapM fun t => do readScalar ((← t.coordinates.toArray).map RegionAxisCoordinates.ofPeak).toList instance_

/-- The subtables of `kerx`, if a font has it. -/
def kerxOf (f : Font) (m : Manner) (glyphs : Nat) (instance_ : List Int) (outlinePoint? : (glyph point : Nat) → Read (Option (Rat × Rat))) : Read (Option (List Subkern)) := do
  let some b ← f.table? (.of "kerx") | return none
  let ankr? ← f.table? (.of "ankr")
  let outlinePoint? := if m.kern.lacksOutlines then fun _ _ => return none else outlinePoint?
  let scalars ← if m.kern.lacksTuples then pure [] else globalScalars f instance_
  -- the anchor points are those of `ankr`, or in a font without it the points of the outlines (`apple/kerx#11`)
  let anchor? (glyph point : Nat) : Read (Option (Rat × Rat)) := match ankr? with
    | some b => anchorPoint? b glyphs glyph point
    | none => outlinePoint? glyph point
  match kerxSubtables b { glyphs, scalars, anchor?, outlinePoint?, how := m.kern } with
  | .ok all => return some all
  | .error _ => return none

/-- How much wider `trak` makes each glyph of a line at a size in points. -/
def trackOf (f : Font) (m : Manner) (isVertical : Bool) (track : Rat) (points? : Option Rat) : Read Rat := do
  let some b ← f.table? (.of "trak") | return 0
  if m.tracksModernFonts && (← f.table? (.of "STAT")).isNone then return 0
  match tracking b isVertical track (points?.getD m.points) m.holdsTracks (if m.holdsTracks then single else id) with
  | .ok v => return if m.holdsTracks then ((v + 1 / 2).floor : Rat) else v
  | .error _ => return 0

end Fonts.Apple
