import Fonts.Layout.Features
import Fonts.Layout.Select
import Fonts.Script.Cluster

/-!
# Features in stages

The pages about scripts apply the features of a font in stages: some one by one to a cluster, and others all together to it or to the whole
text. Here is what does that, and what the models ask a font before: whether two glyphs become one by a feature.
-/

namespace Fonts.Script

open Layout

/-- What `GSUB` has for a text: its lookups, and its features for the script and the language in this instance. -/
structure Substitutions where
  definitions : Definitions := {}
  steps : Array (Step Gsub.LookupSubtable) := #[]
  choices? : Option Choices := none
  language : Language := {}
  replaced : List (Nat × Common.Feature) := []
  /-- What somebody asks for the whole text, for an engine in which that counts for each glyph, whatever its place says (`Layout.Profile.usersDecide`). -/
  asked? : String → Option Nat := fun _ => none
  /-- The features that somebody has off everywhere: they have no part in how a lookup goes over the text that another feature has too. -/
  isOff : String → Bool := fun _ => false
  /-- For an engine that has one number of some bits for all features of a glyph: which of them have bits of their own there, each with the first one and how many. The others are one bit together, the last one of all
  (`Layout.Profile.bits`). -/
  fields? : Option (List (String × Nat × Nat)) := none
deriving Inhabited

/-- Features that a model gives to single glyphs by their place, so that they are on somewhere also where nobody asks for them. -/
def ofPlaces : List String := ["isol", "fina", "fin2", "fin3", "medi", "med2", "init", "rphf", "pref", "rkrf", "abvf", "blwf", "half", "pstf", "cfar", "ljmo", "vjmo", "tjmo", "numr", "dnom", "frac", "mset", "stch"]

/-- How many bits an engine has for features that need some of their own. -/
def bitsOfFeatures : Nat := 27

/-- The value of a lookup that several features share, by the bits that they have: those of all of them, from the first bit that one of them has. -/
def ofFields (most : Nat) (fields : List (String × Nat × Nat)) (own : List (String × Nat)) : Nat :=
  let places := own.map fun (tag, value) => match fields.find? (·.1 = tag) with
    | some (_, start, size) => (start, value % 2 ^ size)
    | none => (most, if value = 0 then 0 else 1)
  let first := places.foldl (min · ·.1) most
  (places.eraseDups.map fun (start, value) => value * 2 ^ (start - first)).foldl (· + ·) 0

/-- The value of a feature for a glyph: what the glyph has itself, or what the text has. What somebody asks for a part of the text counts beside the first of these. -/
def valueOf (text : String → Nat) (x : Item) (tag : String) (asked? : String → Option Nat := fun _ => none) : Nat :=
  match x.features.find? (·.1 = Tag.of tag), x.asked.find? (·.1 = Tag.of tag) with
  | some (_, own), some (_, value) => max own value
  | none, some (_, value) => value
  | own?, none => (asked? tag).getD ((own?.map (·.2)).getD (text tag))

/-- A glyph for which a feature has a value of its own. -/
def _root_.Fonts.Layout.Item.set (x : Item) (tag : String) (value : Nat) : Item :=
  { x with features := (Tag.of tag, value) :: x.features.filter (·.1 ≠ Tag.of tag) }

namespace Substitutions

/-- Some features together: their lookups in the order of the font, each where one of its features is on, with the value of that, and as `manner` has it for them. `required?` is the manner of the
feature that the language always has, in the stage that it belongs to. -/
def apply (s : Substitutions) (features : List String) (text : String → Nat) (b : Buffer) (manner : String → Manner := fun _ => {}) (required? : Option Manner := none) : Read Buffer := do
  let some c := s.choices? | return b
  let lookups ← c.lookups s.language s.replaced fun
    | none => required?.isSome
    | some tag => features.any (Tag.of · = tag)
  lookups.foldlM (init := b) fun b (lookup, tags) => do
    let own := tags.map fun tag => tag.map (·.toString)
    let values (x : Item) : List (String × Nat) := own.map fun | none => ("", 1) | some tag => (tag, valueOf text x tag s.asked?)
    let value (x : Item) : Nat := match s.fields? with
      | some fields => if own.length > 1 then ofFields bitsOfFeatures fields (values x) else ((values x).map fun (tag, value) => if fields.any fun (other, _, size) => other = tag && size = 0 then 0 else value).foldl max 0
      | none => ((values x).map (·.2)).foldl max 0
    substituteAll s.definitions s.steps value lookup b (.ofAll ((own.filter (·.all fun tag => !s.isOff tag)).map fun | none => required?.getD {} | some tag => manner tag))

/-- The features that come before all others, of which only single substitutions are processed, and "any other lookup types are ignored" (`features_pt#tag-rvrn/30`). An engine can
process all (`Layout.Profile.firstWithAllTypes`). -/
def applyFirst (s : Substitutions) (features : List String) (text : String → Nat) (hasAllTypes : Bool) (b : Buffer) : Read Buffer :=
  let own := if hasAllTypes then s else { s with steps := s.steps.map fun step => { step with subtables := step.subtables.filter fun | .single _ => true | _ => false } }
  own.apply features text b

/-- A feature after which one has to know what it made: those glyphs have its tag among their classes. -/
def applyMarking (s : Substitutions) (tag : String) (text : String → Nat) (b : Buffer) (manner : String → Manner) (required? : Option Manner) : Read Buffer := do
  let before (x : Item) : Item := { x with isMade := false, classes := if x.isMade then "made" :: x.classes else x.classes }
  let after (x : Item) : Item :=
    let own := x.classes.filter (· ≠ "made")
    { x with isMade := x.isMade || x.classes.contains "made", classes := if x.isMade then tag :: own else own }
  let b ← s.apply [tag] text { b with items := b.items.map before } manner required?
  return { b with items := b.items.map after }

/-- Whether some glyphs become one glyph by features, with nothing around them
(`script-bengali#retrieving-dynamic-character-properties-from-indic-fonts`). -/
def makesOne (s : Substitutions) (features : List String) (glyphs : List Nat) : Read Bool := do
  let items := glyphs.toArray.map fun glyph => ({ glyph, class_ := s.definitions.classOf glyph false false } : Item)
  let r ← { s with asked? := fun _ => none }.apply features (fun _ => 1) { items }
  return glyphs.length > 1 && r.items.size = 1

end Substitutions

/-! ## The stages of a model -/

/-- What a model does with `GSUB`, one stage after the other. -/
inductive Stage where
  /-- The next one of the orders that the model has for its glyphs. -/
  | order
  /-- Some features together, on a syllable each time or on the whole text. -/
  | apply (features : List String) (isInside : Bool := false)
  /-- The same, and with them all features of the font that no stage names. -/
  | rest (features : List String := []) (isInside : Bool := false)
deriving Repr, Inhabited

/-- Features one after the other, each with all of its lookups before the next one.
[`script-bengali#feature-examples/5`, `script-buginese#feature-examples/5`, `script-devanagari#feature-examples/6`, `script-gujarati#feature-examples/5`, `script-gurmukhi#feature-examples/5`,
`script-javanese#feature-examples/5`, `script-kannada#feature-examples/5`, `script-malayalam#feature-examples/5`, `script-myanmar#feature-examples/5`, `script-oriya#feature-examples/5`,
`script-sinhala#feature-examples/5`, `script-tamil#feature-examples/5`, `script-telugu#feature-examples/5`] -/
def each (features : List String) (isInside : Bool := false) : List Stage := features.map fun tag => .apply [tag] isInside

def Stage.features : Stage → List String
  | .order => []
  | .apply own _ | .rest own _ => own

/-- The features that are for one place in a syllable whose glyph goes elsewhere afterwards. -/
def moving : List String := ["rphf", "pref"]

/-- All stages of a model. `there` has the features of the font, and `value` what each is for the text. `manner?` is how an engine's features go over a text. The feature that a language always has comes
with all others here, for the pages have no place for it; an engine has it where its tag is, or before all others when that feature is off otherwise. -/
def Substitutions.run (s : Substitutions) (stages : List Stage) (orders : List (Substitutions → Buffer → Read Buffer)) (there : List String) (value : String → Nat)
    (manner? : Option (String → Manner) := none) (b : Buffer) : Read Buffer := do
  let named := stages.flatMap Stage.features
  let required? ← match s.choices? with
    | some c => pure ((← c.requiredTag? s.language).map (·.toString))
    | none => pure none
  let others := (there ++ required?.toList).eraseDups.filter (!named.contains ·)
  let first := stages.findIdx fun | .order => false | _ => true
  let mut orders := orders
  let mut b := b
  for (stage, k) in stages.zipIdx do
    let go (tags : List String) (isInside isRest : Bool) (b : Buffer) : Read Buffer :=
      let manner (tag : String) : Manner := match manner? with
        | some own => own tag
        | none => { isInside }
      let own? : Option Manner := required?.bind fun tag => match manner? with
        | some own => if (if value tag = 0 then k = first else tags.contains tag) then some { own tag with isInside := false } else none
        | none => if isRest then some { isInside } else none
      match tags with
      | [tag] => if moving.contains tag then s.applyMarking tag value b manner own? else s.apply [tag] value b manner own?
      | _ => s.apply tags value b manner own?
    match stage with
    | .order => match orders with
      | order :: rest =>
        b ← order s b
        orders := rest
      | [] => pure ()
    | .apply tags isInside => b ← go tags isInside false b
    | .rest tags isInside => b ← go (tags ++ others) isInside true b
  return b

/-- The character that a mark without a base is put on. -/
def dottedCircle : Nat := 0x25CC

/-- Several orders as one. -/
def allOf (orders : List (Substitutions → Buffer → Read Buffer)) (s : Substitutions) (b : Buffer) : Read Buffer := orders.foldlM (init := b) fun b order => order s b

/-- A text of a script that is being shaped: its glyphs, with the numbers of their clusters. -/
abbrev Text := Buffer

/-- The parts of a text by their clusters. -/
def syllables (items : Array Item) : List (List Item) := split items.toList
where
  split : List Item → List (List Item)
    | [] => []
    | x :: rest => match split rest with
      | (y :: part) :: parts => if y.syllable = x.syllable then (x :: y :: part) :: parts else [x] :: (y :: part) :: parts
      | parts => [x] :: parts

/-- An order for the glyphs of each cluster. -/
def inEach (order : List Item → List Item) (_ : Substitutions) (b : Buffer) : Read Buffer := .ok { b with items := ((syllables b.items).flatMap order).toArray }

/-- How the characters of a text are cut into clusters. Each has the classes of its script. -/
structure Cutting where
  /-- How many characters from a place on are one cluster, and which of the page's kinds it is; none for a character that begins no cluster. A dotted circle can stand among them, behind so many of
  them, and doesn't count. -/
  first : (k : Nat) → (circle? : Option Nat) → Nat × Option String
  /-- Whether a character that begins no cluster is a sign that misses its letter. -/
  isSign : Nat → Bool
  /-- The classes of a dotted circle. -/
  circle : List String
  /-- How many characters from a place on can stand in front of the letter of their cluster, such as a reph: a circle comes behind them. -/
  beginning : Nat → Nat := fun _ => 0

/-- Whether a character is of a class, by its place behind `k`, with a circle among them. -/
def Cutting.is (names : Array (List String)) (circle : List String) (k : Nat) (circle? : Option Nat) (j : Nat) (class_ : String) : Bool := match circle? with
  | none => (names.getD (k + j) []).contains class_
  | some place => if j = place then circle.contains class_ else (names.getD (if j < place then k + j else k + j - 1) []).contains class_

/-- The cluster at a place by the patterns of a page. One with a circle has the circle in it. -/
def Cutting.byKinds (kinds : List (String × Pattern)) (names : Array (List String)) (circle : List String) (k : Nat) (circle? : Option Nat) (most : Nat := names.size + 1) : Nat × Option String :=
  let more := if circle?.isSome then 1 else 0
  match clusterOf? kinds (is names circle k circle?) (names.size - k + more) most with
  | some (size, name) => if circle?.all (· < size) then (size - more, some name) else (0, none)
  | none => (if circle?.isSome then 0 else 1, none)

/-- Dotted circles under signs: the font's glyph for them, if there is one, and whether one is the base of all signs that a letter could have. The pages give each sign a circle of its own
(`script-use#defective-clusters`). -/
structure Circles where
  glyph? : Option Nat := none
  areShared : Bool := false
  /-- The kinds of clusters in the place of those on the page, if an engine has others, and the classes of characters that are others than the page gives them. -/
  kinds : List (String × Pattern) := []
  classes : NamedClasses := []
  /-- The classes of a circle that the engine puts there, if they are others than those of `U+25CC`. -/
  own : List String := []
  /-- Whether of several vowels before the base the last one goes to the front. The pages say that they go before the base, and nothing of their order. -/
  isLastVowelFirst : Bool := false
  /-- Classes whose characters miss a letter when no cluster begins with them, in the place of all marks: a circle comes before them, or behind those of the second list. -/
  signs : List String := []
  /-- A cluster that needs a circle has none when so many clusters, or some times as many, are between it and the last one that got one. An engine that has few numbers for clusters takes the two for one. -/
  period? : Option Nat := none

/-- The classes of a circle that comes into a text. -/
def Circles.circleOf (c : Circles) (page : List String) : List String := if c.own.isEmpty then page else c.own

/-- The classes of a character: those that an engine has for it, or those of the page. -/
def Circles.classesOf (c : Circles) (page : Nat → List String) (char : Nat) : List String := match c.classes.of char with
  | [] => page char
  | own => own

/-- A text with the numbers of its clusters, from 1 on. The first glyph of a cluster that needs a circle says how many of its glyphs stand before that. -/
def numbered (c : Cutting) (circles : Circles) (items : Array Item) : Array Item := go items.size 0 1 #[]
where
  /-- Where a circle comes in the cluster at a place, and how many characters are around it then. One that is shared makes the longest cluster that there is; the pages have one for each sign alone. -/
  circleAt? (k size : Nat) (kind? : Option String) : Option (Nat × Nat) :=
    let own := if circles.areShared && (circles.signs.isEmpty || c.isSign k) then
      let best := ([0, c.beginning k].eraseDups.map fun place => (place, (c.first k (some place)).1)).foldl (init := (0, 0)) fun best now => if now.2 > best.2 then now else best
      if best.2 > (if kind?.isSome then size else 0) then some best else none
    else none
    own <|> if kind?.isNone && c.isSign k && !(circles.areShared && !circles.kinds.isEmpty && circles.signs.isEmpty && !(items[k]?.any (·.isApart))) then some (0, size) else none
  go : (left k number : Nat) → Array Item → Array Item
    | 0, _, _, done => done
    | left + 1, k, number, done => match items[k]? with
      | none => done
      | some x =>
        let (size, kind?) := c.first k none
        let circle? := if circles.glyph?.isSome then circleAt? k size kind? else none
        let size := max 1 ((circle?.map (·.2)).getD size)
        let own := (items.extract k (k + size)).map fun y => { y with syllable := number, circle? := none, kind := kind?.getD "" }
        go left (k + size) (number + 1) (done.push { x with syllable := number, circle? := circle?.map (·.1), kind := kind?.getD "" } ++ own.extract 1 own.size)

/-- The circles of a text whose clusters have their numbers.
[`script-arabic#handling-invalid-combining-marks/2,6,10,14`, `script-bengali#invalid-combining-marks/3,8`, `script-buginese#analyzing-the-characters/12`,
`script-buginese#handling-invalid-combining-marks/3,8`, `script-devanagari#invalid-combining-marks/3,8`, `script-gujarati#invalid-combining-marks/3,8`,
`script-gurmukhi#invalid-combining-marks/3,8`, `script-hebrew#handling-invalid-combining-marks/2,4,7,11`, `script-javanese#analyzing-the-characters/16`,
`script-javanese#handling-invalid-combining-marks/3,8`, `script-kannada#invalid-combining-marks/3,8`, `script-khmer#invalid-combining-marks/2,5,12`,
`script-malayalam#invalid-combining-marks/3,8`, `script-myanmar#analyzing-the-characters/4`, `script-myanmar#feature-tag-rphf/3`, `script-myanmar#handling-invalid-combining-marks/3,8`,
`script-oriya#invalid-combining-marks/3,8`, `script-sinhala#analyzing-the-characters/4`, `script-sinhala#handling-invalid-combining-marks/3,8`,
`script-syriac#invalid-combining-marks/2,6,10,14`, `script-tamil#invalid-combining-marks/3,8`, `script-telugu#invalid-combining-marks/3,8`, `script-thai#invalid-combining-marks/2,6,10,14`,
`script-tibetan#cluster-analysis/8`, `script-tibetan#handling-invalid-combining-marks/2,7`, `script-use#defective-clusters/1`, `script-use#handling-invalid-combining-marks/2,5`] -/
def circled (circle : List String) (circles : Circles) (d : Definitions) (items : Array Item) : Array Item :=
  ((syllables items).foldl (init := (([] : List (List Item)), (none : Option Nat))) step).1.reverse.flatten.toArray
where
  /-- One cluster more, and the number of the last one that got a circle. -/
  step (now : List (List Item) × Option Nat) (part : List Item) : List (List Item) × Option Nat :=
    let (done, last?) := now
    match circles.glyph?, part with
    | some glyph, x :: _ => match x.circle? with
      | some place =>
        if circles.period?.any fun period => last?.any fun last => (x.syllable - last) % period = 0 then (part :: done, last?)
        else
          let own : Item := { x with glyph, char := dottedCircle, class_ := d.classOf glyph false false, classes := circle, ligature := 0, component := 0, isApart := false, isMade := false, veil := .seen }
          ((part.take place ++ own :: part.drop place).map (fun x => { x with circle? := none }) :: done, some x.syllable)
      | none => (part :: done, last?)
    | _, _ => (part :: done, last?)

/-- A text with the numbers of its clusters, and with a circle for each sign that has no letter. -/
def cut (c : Cutting) (circles : Circles) (d : Definitions) (items : Array Item) : Array Item := circled c.circle circles d (numbered c circles items)

/-- Glyphs in the order of their places, and those with the same place as they were. -/
def byPlace (part : List Item) : List Item := part.mergeSort fun a b => a.place ≤ b.place

end Fonts.Script
