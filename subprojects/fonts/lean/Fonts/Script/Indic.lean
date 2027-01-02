import Fonts.Script.Simple

/-!
# The Indic scripts

What the pages about Bengali, Devanagari, Gujarati, Gurmukhi, Kannada, Malayalam, Odia, Tamil and Telugu say (`script-bengali` and the same
sections of the others): how a text is cut into syllables, which consonant is the base of one, where the vowel signs, the reph and a Ra that
is written before the base go, and in which order the features are applied. The nine pages have the same text but for the classes in their
tables, their features, and some words.
-/

namespace Fonts.Script.Indic

open Layout Unicode Pattern

/-- By which characters a syllable asks for a reph. -/
inductive RephBy where
  /-- Ra and a virama with a consonant behind them. A joiner prevents it. -/
  | virama
  /-- Ra, a virama and `U+200D`. -/
  | viramaAndJoiner
  /-- Only a character of its own. -/
  | character
deriving DecidableEq, Repr, Inhabited

/-- What is different from script to script. What comes after `belowIsBehindBase` is as the pages have it, or say nothing of it, and an engine can have it otherwise. -/
structure Indic where
  /-- The first letter of the script's block, by which the letters of all of them correspond. -/
  block : Nat
  reordered : List Reordered
  features : List ScriptFeature
  substitution : List (String × List String)
  /-- Whether more than one vowel sign of a kind can be in a syllable, as in Kannada
  (`script-kannada#indic-clusters-are-subject-to-the-following-constraints`). -/
  hasSeveralMatras : Bool := false
  /-- Whether forms below are only for consonants "that follow the base consonant", as Telugu and Kannada have it
  (`script-telugu#below-form-of-consonant`, `script-kannada#below-form-of-consonant`). In the other scripts they are for a
  consonant behind any other one, half forms too. -/
  belowIsBehindBase : Bool := false
  /-- Places of signs that go before the rows of the page; none is behind all others. -/
  moved : List (CodeRanges × Option SyllablePlace) := []
  movedReph? : Option SyllablePlace := none
  /-- `script-bengali#effect-of-zwj-zwnj-and-nbsp-on-consonant-shaping/7,8` has this for all scripts. -/
  rephBy : RephBy := .virama
  /-- Whether there is a reph also in a syllable that ends with a half form in isolation. Without it such a syllable has no half form either. -/
  hasRephOnHalf : Bool := true
  /-- Whether `U+200D` behind the virama of a Ra at the start of a syllable goes in front of that virama. -/
  hasJoinerBeforeVirama : Bool := false
  /-- Whether a joiner behind a sign at the end of a syllable, such as an Anusvara, goes in front of it. -/
  joinersBeforeSigns : Bool := false
  /-- Whether a nukta or a joiner in front of a virama goes with the consonant behind that, if this one stands behind the base. -/
  isNuktaWithNext : Bool := false
  /-- Whether of several vowel signs before the base the last one goes to the front. -/
  isLastVowelFirst : Bool := false
  /-- Whether a sign before the base passes over a virama that is still seen when `U+200D` is behind it. -/
  passesJoiners : Bool := false
  /-- Whether a Ra that goes before the base ends the search for the base when a form below comes after it. The page passes over such a Ra wherever it stands
  (`script-malayalam#identify-key-positions-inside-syllable`). -/
  stopsAtPrebase : Bool := false
  /-- Whether there is a reph only on a letter, and not on a space or a dash that takes the place of one. -/
  rephNeedsLetter : Bool := false
  /-- Whether a reph whose place is behind the forms after the base stands behind the first virama that is still seen, too. By the page it doesn't (step 1 of `rephTarget`). -/
  rephStopsAtVirama : Bool := false
  /-- Whether a reph that goes before the first consonant behind the base goes before a sign whose place comes after its own, too, when that one stands first. -/
  rephBeforeSigns : Bool := false
  /-- Whether the font has its rules under a tag that is older than the page's. No page says what those rules see: with it the first virama behind the base goes behind the last consonant, so that each form
  behind the base is made of its consonant and a virama after it. -/
  isOld : Bool := false
  /-- Whether that virama stays where it is in a syllable that ends with another one. -/
  keepsLastVirama : Bool := false
  /-- Whether the forms behind the base are asked of the font with the virama behind the consonant, too. -/
  asksBothOrders : Bool := false
  /-- Whether `init` is on for the first syllable of a word also in the scripts whose page doesn't list it. -/
  hasInit : Bool := false
  /-- Whether `init` is only for a sign that stands first in its syllable, when all are in their last order. -/
  initNeedsFront : Bool := false
  /-- The character right before the text, which can be part of the word that the first syllable is in. -/
  before? : Option Nat := none
  /-- The basic features in their order, in the place of those that the page has. -/
  basic? : Option (List String) := none
deriving Inhabited

/-- The scripts, by the tag of ISO 15924 in small letters. -/
def scripts : List (String × Indic) := [
  ("deva", { block := 0x0900, reordered := Scripts.Devanagari.reordered, features := Scripts.Devanagari.features,
             substitution := Scripts.Devanagari.substitution }),
  ("beng", { block := 0x0980, reordered := Scripts.Bengali.reordered, features := Scripts.Bengali.features,
             substitution := Scripts.Bengali.substitution }),
  ("guru", { block := 0x0A00, reordered := Scripts.Gurmukhi.reordered, features := Scripts.Gurmukhi.features,
             substitution := Scripts.Gurmukhi.substitution }),
  ("gujr", { block := 0x0A80, reordered := Scripts.Gujarati.reordered, features := Scripts.Gujarati.features,
             substitution := Scripts.Gujarati.substitution }),
  ("orya", { block := 0x0B00, reordered := Scripts.Oriya.reordered, features := Scripts.Oriya.features,
             substitution := Scripts.Oriya.substitution }),
  ("taml", { block := 0x0B80, reordered := Scripts.Tamil.reordered, features := Scripts.Tamil.features,
             substitution := Scripts.Tamil.substitution }),
  ("telu", { block := 0x0C00, reordered := Scripts.Telugu.reordered, features := Scripts.Telugu.features,
             substitution := Scripts.Telugu.substitution, belowIsBehindBase := true }),
  ("knda", { block := 0x0C80, reordered := Scripts.Kannada.reordered, features := Scripts.Kannada.features,
             substitution := Scripts.Kannada.substitution, hasSeveralMatras := true, belowIsBehindBase := true }),
  ("mlym", { block := 0x0D00, reordered := Scripts.Malayalam.reordered, features := Scripts.Malayalam.features,
             substitution := Scripts.Malayalam.substitution })]

/-- The letters Ra of a script: the one of its block, and in Bengali that of Assamese. -/
def isRa (i : Indic) (c : Nat) : Bool := c = i.block + 0x30 ∨ c = 0x09F0 ∧ i.block = 0x0980

/-! ## Syllables (`script-bengali#indic-input-processing`, `script-bengali#find-next-syllable-in-the-input`) -/

/-- The marks that are written for Sanskrit: those of Devanagari that Unicode has for all scripts, and those of its blocks for the Vedas. -/
def isVedic (db : Database) (c : Nat) : Bool :=
  (0x0951 ≤ c ∧ c ≤ 0x0954 ∨ 0x1CD0 ≤ c ∧ c ≤ 0x1CFF ∨ 0xA8E0 ≤ c ∧ c ≤ 0xA8F1) && isMark db c

/-- The classes of the notation that a character has, by Unicode's categories: the properties of a character that do not change from font to
font (`script-bengali#character-properties`). Of the placeholders for a consonant, letters that carry a sign count as consonants, and dashes
and U+00D7 are like U+00A0, which the page has for a sign without a letter. Letters and signs that came after the pages have the class that is
nearest to them (`docs/open-points.md`): a consonant sign, and a virama that never joins, are signs like those of vowels.
[`script-bengali#character-properties/2,4`, `script-bengali#find-next-syllable-in-the-input/9`, `script-devanagari#character-properties/2,4`,
`script-devanagari#find-next-syllable-in-the-input/8`, `script-gujarati#character-properties/2,4`, `script-gujarati#find-next-syllable-in-the-input/9`,
`script-gurmukhi#character-properties/2,4`, `script-gurmukhi#find-next-syllable-in-the-input/9`, `script-kannada#character-properties/2,4`, `script-kannada#find-next-syllable-in-the-input/9`,
`script-malayalam#character-properties/2,4`, `script-malayalam#find-next-syllable-in-the-input/8`, `script-oriya#character-properties/2,4`, `script-oriya#find-next-syllable-in-the-input/9`,
`script-tamil#character-properties/2,4`, `script-tamil#find-next-syllable-in-the-input/9`, `script-telugu#character-properties/2,4`, `script-telugu#find-next-syllable-in-the-input/9`] -/
def classesOf (db : Database) (i : Indic) (c : Nat) : List String :=
  if c = 0x200C then ["ZWNJ"]
  else if c = 0x200D then ["ZWJ"]
  else if c = 0x0952 then ["A", "VD"]
  else if isVedic db c then ["VD"]
  else match db.indicSyllabicCategory c with
    | .Consonant | .Consonant_Dead => if isRa i c then ["C", "Ra"] else ["C"]
    | .Consonant_Placeholder => if db.generalCategory c = .Lo then ["C"] else ["NBSP"]
    | .Consonant_With_Stacker => ["CS"]
    | .Consonant_Preceding_Repha => ["Repha"]
    | .Vowel_Independent => ["V"]
    | .Nukta => ["N"]
    | .Virama => ["H"]
    | .Vowel_Dependent | .Consonant_Medial | .Pure_Killer => ["M"]
    | .Bindu | .Visarga | .Syllable_Modifier | .Gemination_Mark => ["SM"]
    | .Cantillation_Mark | .Tone_Mark => ["VD"]
    | _ => []

/-- The rows after the patterns on the page: braces are any number of times, and parentheses once or twice. -/
def notation_ : Notation := { braces := .any, parentheses := .upTo 2 }

/-- [`script-bengali#find-next-syllable-in-the-input/2-4`, `script-bengali#glossary/28`, `script-bengali#indic-clusters-are-subject-to-the-following-constraints/7`,
`script-devanagari#find-next-syllable-in-the-input/2,3`, `script-devanagari#glossary/28`, `script-devanagari#indic-clusters-are-subject-to-the-following-constraints/7`,
`script-gujarati#find-next-syllable-in-the-input/2-4`, `script-gujarati#glossary/28`, `script-gujarati#indic-clusters-are-subject-to-the-following-constraints/7`,
`script-gurmukhi#find-next-syllable-in-the-input/2-4`, `script-gurmukhi#glossary/26`, `script-gurmukhi#indic-clusters-are-subject-to-the-following-constraints/7`,
`script-kannada#find-next-syllable-in-the-input/2-4`, `script-kannada#glossary/20`, `script-kannada#indic-clusters-are-subject-to-the-following-constraints/7`,
`script-malayalam#find-next-syllable-in-the-input/2,3`, `script-malayalam#indic-clusters-are-subject-to-the-following-constraints/7`, `script-oriya#find-next-syllable-in-the-input/2-4`,
`script-oriya#glossary/20`, `script-oriya#indic-clusters-are-subject-to-the-following-constraints/7`, `script-tamil#find-next-syllable-in-the-input/2-4`,
`script-tamil#indic-clusters-are-subject-to-the-following-constraints/7`, `script-telugu#find-next-syllable-in-the-input/2-4`, `script-telugu#glossary/20`,
`script-telugu#indic-clusters-are-subject-to-the-following-constraints/7`] -/
def consonantSyllable : String :=
  "{C+[N]+<H+[<ZWNJ|ZWJ>]|<ZWNJ|ZWJ>+H>} + C+[N]+[A] + [< H+[<ZWNJ|ZWJ>] | {M}+[N]+[H]>]+[SM]+[(VD)]"
/-- [`script-bengali#find-next-syllable-in-the-input/5,6`, `script-devanagari#find-next-syllable-in-the-input/4,5`, `script-gujarati#find-next-syllable-in-the-input/5,6`,
`script-gurmukhi#find-next-syllable-in-the-input/5,6`, `script-kannada#find-next-syllable-in-the-input/5,6`, `script-malayalam#find-next-syllable-in-the-input/4,5`,
`script-oriya#find-next-syllable-in-the-input/5,6`, `script-tamil#find-next-syllable-in-the-input/5,6`, `script-telugu#find-next-syllable-in-the-input/5,6`] -/
def vowelSyllable : String := "[Ra+H]+V+[N]+[<[<ZWJ|ZWNJ>]+H+C|ZWJ+C>]+[{M}+[N]+[H]]+[SM]+[(VD)]"
/-- [`script-bengali#effect-of-zwj-zwnj-and-nbsp-on-consonant-shaping/12,16,17`, `script-bengali#find-next-syllable-in-the-input/8`,
`script-devanagari#effect-of-zwj-zwnj-and-nbsp-on-consonant-shaping/14,18,19`, `script-devanagari#find-next-syllable-in-the-input/7`,
`script-gujarati#effect-of-zwj-zwnj-and-nbsp-on-consonant-shaping/12,16,17`, `script-gujarati#find-next-syllable-in-the-input/8`,
`script-gurmukhi#effect-of-zwj-zwnj-and-nbsp-on-consonant-shaping/8,12,13`, `script-gurmukhi#find-next-syllable-in-the-input/8`,
`script-kannada#effect-of-zwj-zwnj-and-nbsp-on-consonant-shaping/12,15,16`, `script-kannada#find-next-syllable-in-the-input/8`,
`script-malayalam#effect-of-zwj-zwnj-and-nbsp-on-consonant-shaping/12,16,17`, `script-malayalam#find-next-syllable-in-the-input/7`,
`script-oriya#effect-of-zwj-zwnj-and-nbsp-on-consonant-shaping/15,16`, `script-oriya#find-next-syllable-in-the-input/8`,
`script-tamil#effect-of-zwj-zwnj-and-nbsp-on-consonant-shaping/12,16,17`, `script-tamil#find-next-syllable-in-the-input/8`,
`script-telugu#effect-of-zwj-zwnj-and-nbsp-on-consonant-shaping/12,16,17`, `script-telugu#find-next-syllable-in-the-input/8`] -/
def standaloneCluster : String := "[Ra+H]+NBSP+[N]+[<[<ZWJ|ZWNJ>]+H+C>]+[{M}+[N]+[H]]+[SM]+[(VD)]"

/-- What came to Unicode after the pages and begins a syllable (`docs/open-points.md`): a reph with a code of its own, and a consonant that
stands on the next one without a virama. -/
def beginning : String := "[Repha | CS] + "

/-- The three kinds of syllables, the longest of which is taken at each place, again and again up to the end of the text
(`script-bengali#indic-input-processing/1`, `script-bengali#find-next-syllable-in-the-input/1`).
[`script-bengali#indic-clusters-are-subject-to-the-following-constraints/3`, `script-devanagari#indic-clusters-are-subject-to-the-following-constraints/3`,
`script-gujarati#indic-clusters-are-subject-to-the-following-constraints/3`, `script-gurmukhi#indic-clusters-are-subject-to-the-following-constraints/3`,
`script-kannada#indic-clusters-are-subject-to-the-following-constraints/3`, `script-malayalam#indic-clusters-are-subject-to-the-following-constraints/3`,
`script-oriya#indic-clusters-are-subject-to-the-following-constraints/3`, `script-tamil#indic-clusters-are-subject-to-the-following-constraints/3`,
`script-telugu#indic-clusters-are-subject-to-the-following-constraints/3`] -/
def kinds : List (String × Pattern) :=
  [("consonant", pattern (beginning ++ consonantSyllable) notation_), ("vowel", pattern (beginning ++ vowelSyllable) notation_),
   ("standalone", pattern (beginning ++ standaloneCluster) notation_)]

/-- Where a vowel sign stands, by which at most one of each kind can be in a syllable
(`script-bengali#indic-clusters-are-subject-to-the-following-constraints`). One in several parts counts as each of them.
[`script-bengali#indic-clusters-are-subject-to-the-following-constraints/6`, `script-devanagari#indic-clusters-are-subject-to-the-following-constraints/6`,
`script-gujarati#indic-clusters-are-subject-to-the-following-constraints/6`, `script-gurmukhi#indic-clusters-are-subject-to-the-following-constraints/6`,
`script-kannada#indic-clusters-are-subject-to-the-following-constraints/6`, `script-malayalam#indic-clusters-are-subject-to-the-following-constraints/6`,
`script-oriya#indic-clusters-are-subject-to-the-following-constraints/6`, `script-tamil#indic-clusters-are-subject-to-the-following-constraints/6`,
`script-telugu#indic-clusters-are-subject-to-the-following-constraints/6`] -/
def positionsOf (db : Database) (c : Nat) : List String := match db.indicPositionalCategory c with
  | .Left | .Visual_Order_Left => ["pre"]
  | .Right => ["post"]
  | .Top => ["above"]
  | .Bottom => ["below"]
  | .Top_And_Bottom => ["above", "below"]
  | .Top_And_Right => ["above", "post"]
  | .Top_And_Left => ["above", "pre"]
  | .Top_And_Left_And_Right => ["above", "pre", "post"]
  | .Bottom_And_Right => ["below", "post"]
  | .Bottom_And_Left => ["below", "pre"]
  | .Top_And_Bottom_And_Right => ["above", "below", "post"]
  | .Top_And_Bottom_And_Left => ["above", "below", "pre"]
  | .Left_And_Right => ["pre", "post"]
  | _ => []

/-- Whether the vowel signs of a syllable can be there together. A second one of a kind begins a cluster of its own.
[`script-bengali#find-next-syllable-in-the-input/10`, `script-bengali#indic-clusters-are-subject-to-the-following-constraints/5`, `script-devanagari#find-next-syllable-in-the-input/9`,
`script-devanagari#indic-clusters-are-subject-to-the-following-constraints/5`, `script-gujarati#find-next-syllable-in-the-input/10`,
`script-gujarati#indic-clusters-are-subject-to-the-following-constraints/5`, `script-gurmukhi#find-next-syllable-in-the-input/10`,
`script-gurmukhi#indic-clusters-are-subject-to-the-following-constraints/5`, `script-kannada#find-next-syllable-in-the-input/10`,
`script-kannada#indic-clusters-are-subject-to-the-following-constraints/5`, `script-malayalam#find-next-syllable-in-the-input/9`,
`script-malayalam#indic-clusters-are-subject-to-the-following-constraints/5`, `script-oriya#find-next-syllable-in-the-input/10`,
`script-oriya#indic-clusters-are-subject-to-the-following-constraints/5`, `script-tamil#find-next-syllable-in-the-input/10`,
`script-tamil#indic-clusters-are-subject-to-the-following-constraints/5`, `script-telugu#find-next-syllable-in-the-input/10`,
`script-telugu#indic-clusters-are-subject-to-the-following-constraints/5`] -/
def fittingSize (db : Database) (i : Indic) (characters : List Nat) : Nat :=
  if i.hasSeveralMatras then characters.length
  else go [] 0 characters
where
  go (there : List String) (k : Nat) : List Nat → Nat
    | [] => k
    | c :: rest =>
      if db.indicSyllabicCategory c = .Vowel_Dependent then
        let own := positionsOf db c
        if own.any there.contains then k else go (own ++ there) (k + 1) rest
      else go there (k + 1) rest

/-- The syllables of a text. A cluster that stands alone is one only at the start of a word.
[`script-bengali#character-properties/1`, `script-bengali#find-next-syllable-in-the-input/7`, `script-bengali#invalid-combining-marks/1`, `script-bengali#shaping-engine/10`,
`script-devanagari#character-properties/1`, `script-devanagari#find-next-syllable-in-the-input/6`, `script-devanagari#invalid-combining-marks/1`, `script-devanagari#shaping-engine/10`,
`script-gujarati#character-properties/1`, `script-gujarati#find-next-syllable-in-the-input/7`, `script-gujarati#invalid-combining-marks/1`, `script-gujarati#shaping-engine/10`,
`script-gurmukhi#character-properties/1`, `script-gurmukhi#find-next-syllable-in-the-input/7`, `script-gurmukhi#invalid-combining-marks/1`, `script-gurmukhi#shaping-engine/10`,
`script-kannada#character-properties/1`, `script-kannada#find-next-syllable-in-the-input/7`, `script-kannada#invalid-combining-marks/1`, `script-kannada#shaping-engine/10`,
`script-malayalam#character-properties/1`, `script-malayalam#find-next-syllable-in-the-input/6`, `script-malayalam#invalid-combining-marks/1`, `script-malayalam#shaping-engine/3`,
`script-oriya#character-properties/1`, `script-oriya#find-next-syllable-in-the-input/7`, `script-oriya#invalid-combining-marks/1`, `script-oriya#shaping-engine/10`,
`script-tamil#character-properties/1`, `script-tamil#find-next-syllable-in-the-input/7`, `script-tamil#invalid-combining-marks/1`, `script-tamil#shaping-engine/10`,
`script-telugu#character-properties/1`, `script-telugu#find-next-syllable-in-the-input/7`, `script-telugu#invalid-combining-marks/1`, `script-telugu#shaping-engine/10`] -/
def cutting (db : Database) (i : Indic) (circles : Circles) (items : Array Item) : Cutting :=
  let characters := items.map (·.char)
  let names := items.map (·.classes)
  let circle := circles.circleOf (circles.classesOf (classesOf db i) dottedCircle)
  { first := fun k circle? =>
      let isInWord := k > 0 && match db.generalCategory (characters.getD (k - 1) 0x20) with
        | .Lo | .Lm | .Mn | .Mc | .Cf => true
        | _ => false
      let own := if !circles.kinds.isEmpty then circles.kinds else if isInWord && circle?.isNone then kinds.filter (·.1 ≠ "standalone") else kinds
      let (size, kind?) := Cutting.byKinds own names circle k circle?
      let size := if circles.kinds.isEmpty then min size (fittingSize db i (characters.extract k (k + size)).toList) else size
      (size, kind?)
    isSign := fun k => characters[k]?.any (isMark db)
    circle
    beginning := fun k => if (names.getD k []).contains "Repha" then 1 else 0 }

/-! ## What a font says of consonants (`script-bengali#retrieving-dynamic-character-properties-from-indic-fonts`) -/

/-- The forms that a consonant has in a font: with a virama behind it or before it, by which features the two become one glyph. -/
structure Forms where
  reph : Bool := false
  half : Bool := false
  pre : Bool := false
  below : Bool := false
  post : Bool := false
deriving Repr, DecidableEq, Inhabited

/-- Which forms a consonant has. Each feature is tried together with `locl`: `rphf` and `half` on the consonant and a virama after it, and
`pref`, `blwf` and `pstf` on a virama and the consonant.
[`script-bengali#character-properties/6,9`, `script-bengali#half-form-of-consonant/6`, `script-bengali#retrieving-dynamic-character-properties-from-indic-fonts/1-14`,
`script-devanagari#character-properties/6,9`, `script-devanagari#half-form-of-consonant/6`, `script-devanagari#retrieving-dynamic-character-properties-from-indic-fonts/1-14`,
`script-gujarati#character-properties/6,9`, `script-gujarati#half-form-of-consonant/6`, `script-gujarati#retrieving-dynamic-character-properties-from-indic-fonts/1-14`,
`script-gurmukhi#character-properties/6,9`, `script-gurmukhi#half-form-of-consonant/4`, `script-gurmukhi#retrieving-dynamic-character-properties-from-indic-fonts/1-14`,
`script-kannada#character-properties/6,9`, `script-kannada#half-form-of-consonant/5`, `script-kannada#retrieving-dynamic-character-properties-from-indic-fonts/1-14`,
`script-malayalam#character-properties/6,9`, `script-malayalam#half-form-of-consonant/5`, `script-malayalam#retrieving-dynamic-character-properties-from-indic-fonts/1-14`,
`script-oriya#character-properties/6,10`, `script-oriya#retrieving-dynamic-character-properties-from-indic-fonts/1-14`, `script-tamil#character-properties/6,9`,
`script-tamil#half-form-of-consonant/5`, `script-tamil#retrieving-dynamic-character-properties-from-indic-fonts/1-14`, `script-telugu#character-properties/6,9`,
`script-telugu#half-form-of-consonant/5`, `script-telugu#retrieving-dynamic-character-properties-from-indic-fonts/1-14`] -/
def formsOf (s : Substitutions) (virama consonant : Nat) (asksBothOrders : Bool := false) (joiner? : Option Nat := none) : Read Forms := do
  let after (tag : String) := s.makesOne ["locl", tag] [consonant, virama]
  let before (tag : String) := do return (← s.makesOne ["locl", tag] [virama, consonant]) || asksBothOrders && (← after tag)
  -- a reph that `U+200D` asks for can be a sequence with it
  let withJoiner ← match joiner? with
    | some joiner => s.makesOne ["locl", "rphf"] [consonant, virama, joiner]
    | none => pure false
  return { reph := withJoiner || (← after "rphf"), half := ← after "half", pre := ← before "pref", below := ← before "blwf", post := ← before "pstf" }

/-! ## The places in a syllable (`script-bengali#identify-key-positions-inside-syllable`)

In the order of the page: reph, half forms, the main consonant, forms below it, forms after it, a Ra that goes before it, and then signs. The
numbers leave room for what a table puts between two of them. -/

/-- [`script-bengali#identify-key-positions-inside-syllable/2,12`, `script-devanagari#identify-key-positions-inside-syllable/2,12`, `script-gujarati#identify-key-positions-inside-syllable/2,12`,
`script-gurmukhi#identify-key-positions-inside-syllable/2,12`, `script-kannada#identify-key-positions-inside-syllable/2,12`, `script-malayalam#identify-key-positions-inside-syllable/2,12`,
`script-oriya#identify-key-positions-inside-syllable/2,12`, `script-tamil#identify-key-positions-inside-syllable/2,12`, `script-telugu#identify-key-positions-inside-syllable/2,12`] -/
def places : List (String × Nat) := [("BeforeHalf", 10), ("half", 20), ("BeforeMain", 25), ("main", 30), ("AfterMain", 35), ("BeforeSubscript", 38),
  ("below", 40), ("AfterSubscript", 45), ("BeforePostscript", 48), ("post", 50), ("AfterPostscript", 55), ("sign", 60)]

def placeOf (name : String) : Nat := (places.find? (·.1 = name)).elim 60 (·.2)

def SyllablePlace.number : SyllablePlace → Nat
  | .BeforeHalf => placeOf "BeforeHalf" | .BeforeMain => placeOf "BeforeMain" | .AfterMain => placeOf "AfterMain"
  | .BeforeSubscript => placeOf "BeforeSubscript" | .AfterSubscript => placeOf "AfterSubscript"
  | .BeforePostscript => placeOf "BeforePostscript" | .AfterPostscript => placeOf "AfterPostscript"

/-- The place that a table has for a sign.
[`script-bengali#retrieving-dynamic-character-properties-from-indic-fonts/16`, `script-devanagari#retrieving-dynamic-character-properties-from-indic-fonts/16`,
`script-gujarati#retrieving-dynamic-character-properties-from-indic-fonts/16`, `script-gurmukhi#retrieving-dynamic-character-properties-from-indic-fonts/16`,
`script-kannada#retrieving-dynamic-character-properties-from-indic-fonts/16`, `script-malayalam#retrieving-dynamic-character-properties-from-indic-fonts/16`,
`script-oriya#retrieving-dynamic-character-properties-from-indic-fonts/16`, `script-tamil#retrieving-dynamic-character-properties-from-indic-fonts/16`,
`script-telugu#retrieving-dynamic-character-properties-from-indic-fonts/16`] -/
def placeIn? (i : Indic) (c : Nat) : Option Nat := match i.moved.find? fun (own, _) => own.has c with
  | some (_, place?) => some ((place?.map SyllablePlace.number).getD (placeOf "sign"))
  | none => (i.reordered.find? fun r => !r.isReph && r.characters.has c).map fun r => SyllablePlace.number r.place

/-- Where a sign goes before the basic features: what the table of the script says of it
(`script-bengali#character-reordering-classes-for-bengali`), or else by where Unicode says it stands. One before the base goes "before first
half form in the syllable" at first, also where its row has `BeforeMain`: that is for the last order.
[`script-bengali#reorder-characters/8,11-14`, `script-devanagari#reorder-characters/8,11-14`, `script-gujarati#reorder-characters/8,11-14`, `script-gurmukhi#reorder-characters/8,11-14`,
`script-kannada#reorder-characters/8,11-14`, `script-malayalam#reorder-characters/8,11-14`, `script-oriya#reorder-characters/8,11-14`, `script-tamil#reorder-characters/8,11-14`,
`script-telugu#reorder-characters/8,11-14`] -/
def matraPlace (db : Database) (i : Indic) (c : Nat) : Nat :=
  match placeIn? i c with
  | some place => if place = placeOf "BeforeMain" then placeOf "BeforeHalf" else place
  | none =>
    if (positionsOf db c).contains "pre" then placeOf "BeforeHalf"
    else if (positionsOf db c).contains "above" then placeOf "AfterMain"
    else if (positionsOf db c).contains "below" then placeOf "AfterSubscript"
    else placeOf "AfterPostscript"

/-- Where the reph of a script goes in the end. -/
def rephPlace (i : Indic) : SyllablePlace :=
  i.movedReph?.getD (((i.reordered.find? fun r => r.isReph || r.characters.has (i.block + 0x30)).map (·.place)).getD .AfterPostscript)

def isClass (x : Item) (class_ : String) : Bool := x.classes.contains class_
def isConsonant (x : Item) : Bool := isClass x "C"
/-- What can be the base of a syllable. -/
def isLetter (x : Item) : Bool := isConsonant x || isClass x "V" || isClass x "NBSP"
def isVirama (x : Item) : Bool := isClass x "H"
def isJoiner (x : Item) : Bool := isClass x "ZWJ" || isClass x "ZWNJ"

/-! ## Before the features (`script-bengali#reorder-characters`) -/

/-- Whether a syllable ends with a half form in isolation: behind its last consonant is a virama with `U+200D` (`script-bengali#effect-of-zwj-zwnj-and-nbsp-on-consonant-shaping`). -/
def endsWithHalf (part : List Item) : Bool :=
  let rec go : List Item → Bool
    | h :: j :: rest => isVirama h && isClass j "ZWJ" || go (j :: rest)
    | _ => false
  go (part.reverse.takeWhile (!isLetter ·)).reverse

/-- Whether a syllable begins with a reph: Ra and a virama, with a consonant after them and nothing that prevents it. A joiner after the
virama does (`script-bengali#effect-of-zwj-zwnj-and-nbsp-on-consonant-shaping/7,8`), and so does a font without a form for it.
[`script-bengali#effect-of-zwj-zwnj-and-nbsp-on-consonant-shaping/6`, `script-bengali#glossary/56`, `script-bengali#indic-clusters-are-subject-to-the-following-constraints/1`,
`script-devanagari#effect-of-zwj-zwnj-and-nbsp-on-consonant-shaping/6,9`, `script-devanagari#glossary/58`, `script-devanagari#indic-clusters-are-subject-to-the-following-constraints/1`,
`script-gujarati#effect-of-zwj-zwnj-and-nbsp-on-consonant-shaping/6`, `script-gujarati#glossary/58`, `script-gujarati#indic-clusters-are-subject-to-the-following-constraints/1`,
`script-gurmukhi#glossary/54`, `script-gurmukhi#indic-clusters-are-subject-to-the-following-constraints/1`, `script-kannada#effect-of-zwj-zwnj-and-nbsp-on-consonant-shaping/6`,
`script-kannada#glossary/54`, `script-kannada#indic-clusters-are-subject-to-the-following-constraints/1`, `script-malayalam#effect-of-zwj-zwnj-and-nbsp-on-consonant-shaping/6`,
`script-malayalam#glossary/50`, `script-malayalam#indic-clusters-are-subject-to-the-following-constraints/1`, `script-oriya#effect-of-zwj-zwnj-and-nbsp-on-consonant-shaping/6`,
`script-oriya#glossary/51`, `script-oriya#indic-clusters-are-subject-to-the-following-constraints/1`, `script-tamil#effect-of-zwj-zwnj-and-nbsp-on-consonant-shaping/6`,
`script-tamil#glossary/47`, `script-tamil#indic-clusters-are-subject-to-the-following-constraints/1`, `script-telugu#effect-of-zwj-zwnj-and-nbsp-on-consonant-shaping/6`,
`script-telugu#glossary/50`, `script-telugu#indic-clusters-are-subject-to-the-following-constraints/1`] -/
def beginsWithReph (i : Indic) (forms : Nat → Forms) (part : List Item) : Bool := match part with
  | ra :: virama :: rest =>
    isRa i ra.char && isVirama virama && (forms ra.char).reph && match i.rephBy with
      | .virama => (if i.rephNeedsLetter then (rest.find? isLetter).any (!isClass · "NBSP") else rest.any isLetter) && !rest.head?.any isJoiner && (i.hasRephOnHalf || !endsWithHalf part)
      | .viramaAndJoiner => rest.head?.any (isClass · "ZWJ")
      | .character => false
  | _ => false

/-- The base of a syllable (`script-bengali#identify-key-positions-inside-syllable`): from its end back to the first consonant that has no form below or after the base, and is no Ra that goes before
it, wherever that stands (`script-malayalam#identify-key-positions-inside-syllable`). Forms after the base come behind those below it, so one below it ends the search for more of those after it. With a reph the first
consonant is none of those that can be the base; without another one the first of all is it. A consonant behind a virama with `U+200D` has no form with that virama. A half form in isolation has no base: all
consonants are before it. Where a reph and such a half form don't go together (`hasRephOnHalf`), all are behind it.
[`script-bengali#glossary/9`, `script-bengali#identify-key-positions-inside-syllable/5,9,10`, `script-bengali#introduction/6`, `script-bengali#reorder-characters/5-7`,
`script-devanagari#glossary/9`, `script-devanagari#identify-key-positions-inside-syllable/5,9,10`, `script-devanagari#introduction/6`, `script-devanagari#reorder-characters/5-7`,
`script-gujarati#glossary/9`, `script-gujarati#identify-key-positions-inside-syllable/5,9,10`, `script-gujarati#introduction/6`, `script-gujarati#reorder-characters/5-7`,
`script-gurmukhi#glossary/8`, `script-gurmukhi#identify-key-positions-inside-syllable/5,9,10`, `script-gurmukhi#introduction/6`, `script-gurmukhi#reorder-characters/5-7`,
`script-kannada#glossary/8`, `script-kannada#identify-key-positions-inside-syllable/5,9,10`, `script-kannada#introduction/6`, `script-kannada#reorder-characters/5-7`,
`script-malayalam#glossary/8`, `script-malayalam#identify-key-positions-inside-syllable/5,9,10`, `script-malayalam#introduction/6`, `script-malayalam#reorder-characters/5-7`,
`script-oriya#glossary/9`, `script-oriya#identify-key-positions-inside-syllable/5,9,10`, `script-oriya#introduction/6`, `script-oriya#reorder-characters/5-7`, `script-tamil#glossary/8`,
`script-tamil#identify-key-positions-inside-syllable/5,9,10`, `script-tamil#introduction/6`, `script-tamil#reorder-characters/5-7`, `script-telugu#glossary/7`,
`script-telugu#identify-key-positions-inside-syllable/5,9,10`, `script-telugu#introduction/6`, `script-telugu#reorder-characters/5-7`] -/
def baseOf (i : Indic) (forms : Nat → Forms) (hasReph : Bool) (part : List Item) : Nat :=
  let first := if hasReph then 2 else 0
  let consonants := (List.range part.length).filter fun k => k ≥ first && part[k]?.any isLetter
  let isBehindHalf (k : Nat) : Bool := k > 1 && part[k - 1]?.any (isClass · "ZWJ") && part[k - 2]?.any isVirama
  let rec back : List Nat → (canBePost : Bool) → Nat
    | [], _ => consonants.head?.getD first
    | [k], _ => k
    | k :: rest, canBePost =>
      let own := (part[k]?.map fun x => forms x.char).getD {}
      if isBehindHalf k then k
      else if own.pre && (canBePost || !i.stopsAtPrebase) then back rest canBePost
      else if own.below && !own.pre then back rest false
      else if own.post && canBePost then back rest true
      else k
  let mayBeReph := part.head?.any (isClass · "Repha") || part.head?.any (fun x => isRa i x.char && (forms x.char).reph) && (part.drop 2).any isLetter
  if !endsWithHalf part then back consonants.reverse true
  else if !i.hasRephOnHalf && (hasReph || mayBeReph) then 0
  else part.length

/-- What a vowel sign consists of: Unicode writes one of three parts as one of two and another one, so its parts are taken apart again. -/
def partsOf (db : Database) : (depth : Nat) → (c : Nat) → List Nat
  | 0, c => [c]
  | depth + 1, c => match db.decompositionMapping c with
    | parts@(_ :: _ :: _) => parts.flatMap (partsOf db depth)
    | _ => [c]

/-- The two or three parts of a vowel sign (`script-bengali#reorder-characters`): each goes to its own place. A sign whose parts the font does not have stays as it is.
[`script-bengali#glossary/58`, `script-bengali#reorder-characters/9`, `script-devanagari#glossary/60`, `script-devanagari#reorder-characters/9`, `script-gujarati#glossary/60`,
`script-gujarati#reorder-characters/9`, `script-gurmukhi#glossary/56`, `script-gurmukhi#reorder-characters/9`, `script-kannada#glossary/56`, `script-kannada#reorder-characters/9`,
`script-malayalam#glossary/52`, `script-malayalam#reorder-characters/9`, `script-oriya#glossary/53`, `script-oriya#reorder-characters/9`, `script-tamil#glossary/49`,
`script-tamil#reorder-characters/9`, `script-telugu#glossary/52`, `script-telugu#reorder-characters/9`] -/
def split (db : Database) (glyphOf : Nat → Option Nat) (x : Item) : List Item :=
  if !isClass x "M" then [x]
  else match partsOf db 3 x.char with
    | parts@(_ :: _ :: _) => match parts.mapM fun c => (glyphOf c).map (c, ·) with
      | some glyphs => glyphs.map fun (c, glyph) => { x with char := c, glyph }
      | none => [x]
    | _ => [x]

/-- A nukta stands before the virama or the vedic sign beside it, as the canonical order has it (`script-bengali#reorder-characters`).
[`script-bengali#reorder-characters/15`, `script-devanagari#reorder-characters/15`, `script-gujarati#reorder-characters/15`, `script-gurmukhi#reorder-characters/15`,
`script-kannada#reorder-characters/15`, `script-malayalam#reorder-characters/15`, `script-oriya#reorder-characters/15`, `script-tamil#reorder-characters/15`,
`script-telugu#reorder-characters/15`] -/
def nuktaFirst (db : Database) : List Item → List Item
  | x :: y :: rest =>
    if (isVirama x || isClass x "VD") && isClass y "N" && db.canonicalCombiningClass y.char ≠ 0 then y :: nuktaFirst db (x :: rest)
    else x :: nuktaFirst db (y :: rest)
  | part => part

/-- A joiner behind signs that have their place at the end in front of them, in a syllable with a letter that a virama and `U+200D` don't ask a half form of. -/
def joinersFirst (i : Indic) (part : List Item) : List Item :=
  let isSign (x : Item) : Bool := isClass x "SM" && (placeIn? i x.char).all (· = placeOf "sign")
  let (front, rest) := (part.takeWhile (!isSign ·), part.dropWhile (!isSign ·))
  let (signs, rest) := (rest.takeWhile isSign, rest.dropWhile isSign)
  let isHalf := match front.reverse with
    | j :: h :: _ => isClass j "ZWJ" && isVirama h
    | _ => false
  match rest with
  | j :: rest => if isJoiner j && !signs.isEmpty && !isHalf && front.any isLetter then front ++ j :: signs ++ rest else part
  | [] => part

/-- The characters of a syllable in the order in which their places are looked for. -/
def inOrder (db : Database) (i : Indic) (part : List Item) : List Item :=
  let part := nuktaFirst db (if i.joinersBeforeSigns then joinersFirst i part else part)
  match part with
  | ra :: h :: j :: rest => if i.hasJoinerBeforeVirama && isRa i ra.char && isVirama h && isClass j "ZWJ" then ra :: j :: h :: rest else part
  | _ => part

/-- A syllable for rules of an older tag (`Indic.isOld`). -/
def oldOrder (i : Indic) (base : Nat) (part : List Item) : List Item :=
  if !i.isOld then part
  else match (List.range' (base + 1) (part.length - base - 1)).find? fun k => part[k]?.any isVirama with
    | none => part
    | some k =>
      match (List.range' (k + 1) (part.length - k - 1)).reverse.find? fun j => part[j]?.any fun x => isConsonant x || i.keepsLastVirama && isVirama x with
      | some j => if part[j]?.any isVirama then part else part.take k ++ (part.drop (k + 1)).take (j - k) ++ part[k]?.toList ++ part.drop (j + 1)
      | none => part

/-- The place of each glyph of a syllable, whose base is known. A virama goes with the consonant that it
joins: behind a half form, and before a form below or after the base. A nukta and a joiner stay with what is before them.
[`script-bengali#identify-key-positions-inside-syllable/3,4,6`, `script-bengali#reorder-characters/20`, `script-devanagari#base-elements/7`,
`script-devanagari#identify-key-positions-inside-syllable/3,4,6`, `script-devanagari#reorder-characters/20`, `script-gujarati#base-elements/7`,
`script-gujarati#identify-key-positions-inside-syllable/3,4,6`, `script-gujarati#reorder-characters/20`, `script-gurmukhi#base-elements/7`,
`script-gurmukhi#identify-key-positions-inside-syllable/3,4,6`, `script-gurmukhi#reorder-characters/20`, `script-kannada#base-elements/7`,
`script-kannada#identify-key-positions-inside-syllable/3,4,6`, `script-kannada#reorder-characters/20`, `script-malayalam#base-elements/7`,
`script-malayalam#identify-key-positions-inside-syllable/3,4,6`, `script-malayalam#reorder-characters/20`, `script-oriya#base-elements/7`,
`script-oriya#identify-key-positions-inside-syllable/3,4,6`, `script-oriya#reorder-characters/20`, `script-tamil#base-elements/7`, `script-tamil#identify-key-positions-inside-syllable/3,4,6`,
`script-tamil#reorder-characters/20`, `script-telugu#base-elements/7`, `script-telugu#identify-key-positions-inside-syllable/3,4,6`, `script-telugu#reorder-characters/20`] -/
def placed (db : Database) (i : Indic) (forms : Nat → Forms) (hasReph : Bool) (base : Nat) (part : List Item) : List Item :=
  let all := part.zipIdx.foldl (init := ([] : List Item)) fun done (x, k) =>
    -- the glyph that something is on: none that a virama moved away from, and no reph
    let before := max (placeOf "BeforeHalf") (((done.find? (!isVirama ·)).map (·.place)).getD (placeOf "half"))
    let before := if before = placeOf "BeforeHalf" && !(done.find? (!isVirama ·)).any (·.place = before) then placeOf "half" else before
    -- the consonant or the sign that a virama is on: none of those that go before the base
    let own := ((done.find? (·.place > placeOf "BeforeHalf")).map (·.place)).getD (placeOf "half")
    -- a Ra that may go before the base, with its virama
    let isPre (y : Item) : Bool := isConsonant y && k > base && (forms y.char).pre
    let next := (part.drop (k + 1)).find? (!isJoiner ·)
    let behindBase (y : Item) : Nat :=
      let own := forms y.char
      if own.pre then placeOf "post" else if own.below then placeOf "below" else if own.post then placeOf "post" else placeOf "below"
    let place :=
      -- with `U+200D` that asks for it, a reph is three characters
      if hasReph && (k < 2 || k = 2 && isJoiner x && i.rephBy = .viramaAndJoiner) || isClass x "Repha" then 0
      else if isLetter x then if k < base then placeOf "half" else if k = base then placeOf "main" else behindBase x
      else if isClass x "M" then matraPlace db i x.char
      else if isVirama x then
        -- the consonant after it, or the one before it at the end of the syllable
        match next with
        | some next => if isConsonant next && k > base && !i.isOld then behindBase next else own
        | none => own
      else if isClass x "SM" && next.any (isClass · "MPst") then ((next.map fun y => matraPlace db i y.char)).getD (placeOf "sign")
      else if isClass x "SM" || isClass x "VD" then (if k > base then placeIn? i x.char else none).getD (placeOf "sign")
      else
        -- up to the consonant that follows
        let rest := part.drop k
        let next := (rest.dropWhile fun y => isClass y "N" || isJoiner y)
        match next with
        | h :: y :: _ => if i.isNuktaWithNext && !i.isOld && k > base && isVirama h && isConsonant y then behindBase y else before
        | _ => before
    let mayGoLeft := isPre x || isVirama x && next.any isPre
    { x with place, isMain := k = base, classes := if mayGoLeft then "Pre" :: x.classes else x.classes } :: done
  all.reverse

/-- Of several signs before the base the last one goes to the front, each with what stands behind it. -/
def lastSignFirst (part : List Item) : List Item :=
  let is (x : Item) : Bool := x.place = placeOf "BeforeHalf"
  let (front, rest) := (part.takeWhile (!is ·), part.dropWhile (!is ·))
  let (signs, rest) := (rest.takeWhile is, rest.dropWhile is)
  let groups := signs.foldl (init := ([] : List (List Item))) fun groups x => match groups with
    | [] => [[x]]
    | own :: others => if isClass x "M" then [x] :: own :: others else (own ++ [x]) :: others
  front ++ groups.flatten ++ rest

/-- The syllable in the order in which the basic features see it, with the place of each glyph.
[`script-bengali#reorder-characters/1`, `script-bengali#shaping-engine/11`, `script-devanagari#reorder-characters/1`, `script-devanagari#shaping-engine/11`,
`script-gujarati#reorder-characters/1`, `script-gujarati#shaping-engine/11`, `script-gurmukhi#reorder-characters/1`, `script-gurmukhi#shaping-engine/11`,
`script-kannada#reorder-characters/1`, `script-kannada#shaping-engine/11`, `script-malayalam#reorder-characters/1`, `script-malayalam#shaping-engine/4`, `script-oriya#reorder-characters/1`,
`script-oriya#shaping-engine/11`, `script-tamil#reorder-characters/1`, `script-tamil#shaping-engine/11`, `script-telugu#reorder-characters/1`, `script-telugu#shaping-engine/11`] -/
def arranged (db : Database) (i : Indic) (forms : Nat → Forms) (glyphOf : Nat → Option Nat) (part : List Item) : List Item :=
  let part := (inOrder db i part).flatMap (split db glyphOf)
  let hasReph := beginsWithReph i forms part
  let base := baseOf i forms hasReph part
  let sorted := byPlace (placed db i forms hasReph base (oldOrder i base part))
  if i.isLastVowelFirst then lastSignFirst sorted else sorted

/-- For which glyphs a basic feature is on. `rphf` is for the first Ra and its virama. `half` is for the consonants before the base with their
viramas, but not where `U+200C` asks for a visible one (`script-bengali#effect-of-zwj-zwnj-and-nbsp-on-consonant-shaping/10`,
`script-bengali#half-form-of-consonant`). `pref` is for the first Ra behind the base that may go before it, as a syllable has one at most
(`script-malayalam#indic-clusters-are-subject-to-the-following-constraints`). `pstf` is for what is behind the base, and so is `blwf`, which
in most scripts is for a consonant behind a half form, too (`script-devanagari#below-base-form-of-consonant`). The others are for all.
[`script-bengali#below-form-of-consonant/2`, `script-bengali#effect-of-zwj-zwnj-and-nbsp-on-consonant-shaping/9`, `script-bengali#half-form-of-consonant/2,8`,
`script-bengali#indic-clusters-are-subject-to-the-following-constraints/2`, `script-bengali#reph/2,3`, `script-devanagari#effect-of-zwj-zwnj-and-nbsp-on-consonant-shaping/11`,
`script-devanagari#half-form-of-consonant/2,8`, `script-devanagari#indic-clusters-are-subject-to-the-following-constraints/2`, `script-devanagari#reph/2,3`,
`script-gujarati#below-form-of-consonant/2`, `script-gujarati#effect-of-zwj-zwnj-and-nbsp-on-consonant-shaping/9`, `script-gujarati#half-form-of-consonant/2,8`,
`script-gujarati#indic-clusters-are-subject-to-the-following-constraints/2`, `script-gujarati#reph/2,3`, `script-gurmukhi#below-form-of-consonant/2`,
`script-gurmukhi#effect-of-zwj-zwnj-and-nbsp-on-consonant-shaping/6`, `script-gurmukhi#half-form-of-consonant/1,6`,
`script-gurmukhi#indic-clusters-are-subject-to-the-following-constraints/2`, `script-gurmukhi#reph/2,3`, `script-kannada#below-form-of-consonant/2`,
`script-kannada#effect-of-zwj-zwnj-and-nbsp-on-consonant-shaping/9`, `script-kannada#half-form-of-consonant/2,7`, `script-kannada#indic-clusters-are-subject-to-the-following-constraints/2`,
`script-kannada#reph/2,3`, `script-malayalam#below-form-of-consonant/2,3`, `script-malayalam#effect-of-zwj-zwnj-and-nbsp-on-consonant-shaping/9`,
`script-malayalam#half-form-of-consonant/2,7`, `script-malayalam#indic-clusters-are-subject-to-the-following-constraints/2`, `script-malayalam#post-base-form-of-consonant/3`,
`script-malayalam#reph/2,3`, `script-oriya#below-form-of-consonant/2,3`, `script-oriya#effect-of-zwj-zwnj-and-nbsp-on-consonant-shaping/9,11`,
`script-oriya#indic-clusters-are-subject-to-the-following-constraints/2`, `script-oriya#reph/2,3`, `script-tamil#effect-of-zwj-zwnj-and-nbsp-on-consonant-shaping/9`,
`script-tamil#half-form-of-consonant/2,7`, `script-tamil#indic-clusters-are-subject-to-the-following-constraints/2`, `script-tamil#reph/2,3`, `script-telugu#below-form-of-consonant/2,4`,
`script-telugu#effect-of-zwj-zwnj-and-nbsp-on-consonant-shaping/9`, `script-telugu#half-form-of-consonant/2,7`, `script-telugu#indic-clusters-are-subject-to-the-following-constraints/2`,
`script-telugu#reph/2,3`] -/
def withFeatures (i : Indic) (part : List Item) : List Item :=
  -- the first virama behind the base with a Ra that may go before it
  let first? := (List.range part.length).find? fun k => part[k]?.any (fun x => (isVirama x || i.isOld) && x.place > placeOf "main" && isClass x "Pre")
  part.zipIdx.map fun (x, k) =>
    let next := (part.drop (k + 1)).find? fun y => !isClass y "N" && !isVirama y
    let isExplicit := next.any (isClass · "ZWNJ")
    let isHalf := x.place = placeOf "half" && !isExplicit
    let isAfter := x.place > placeOf "main" && x.place ≤ placeOf "AfterPostscript"
    let isBelow := isAfter || x.place = placeOf "half" && !i.belowIsBehindBase
    let on (is : Bool) := if is then 1 else 0
    let isPref := isAfter && first?.any fun first => first ≤ k && k ≤ first + 1
    (((((x.set "rphf" (on (x.place = 0))).set "half" (on isHalf)).set "pref" (on isPref)).set "blwf" (on isBelow)).set "pstf" (on isAfter))

/-! ## After the basic features -/

/-- A virama that stands by itself: none that became one glyph with a consonant. -/
def isSeen (x : Item) : Bool := isVirama x && !x.isLigature

/-- Whether what stands before the base goes right in front of it (`BeforeMain`, in Malayalam and Tamil), and not before the half forms. -/
def Indic.isNear (i : Indic) : Bool := i.reordered.any (·.place = .BeforeMain)

/-- Where a sign or a Ra that is written before the base goes, as the number of glyphs of those before the base that stay in front of it: behind
the last virama that is still seen, and a joiner after it. `behind?` is the glyph after those.
[`script-bengali#introduction/11`, `script-bengali#reorder-characters/18,19`, `script-devanagari#introduction/11`, `script-devanagari#reorder-characters/18,19`,
`script-gujarati#introduction/12`, `script-gujarati#reorder-characters/18,19`, `script-gurmukhi#introduction/10-13`, `script-gurmukhi#reorder-characters/18,19`,
`script-kannada#reorder-characters/18,19`, `script-malayalam#reorder-characters/18,19`, `script-oriya#introduction/11`, `script-oriya#reorder-characters/18,19`,
`script-tamil#reorder-characters/18,19`, `script-telugu#introduction/11`, `script-telugu#reorder-characters/18,19`] -/
def leftTarget? (i : Indic) (before : List Item) (behind? : Option Item) : Option Nat :=
  if i.isNear then some before.length
  else ((List.range before.length).reverse.find? fun k => before[k]?.any isSeen && !(i.passesJoiners && (before[k + 1]?.or behind?).any (isClass · "ZWJ"))).map fun k =>
    k + 1 + ((before.drop (k + 1)).takeWhile isJoiner).length

/-- Where the reph is moved to when its place is known (`script-bengali#reorder-characters/23,28-30`), as the number of glyphs before it. The
glyph that stands for the reph is the first one of the part and is not among `rest`.

1. For a place after the forms behind the base, go on with step 5.
2. After the first virama that is still seen between the reph and the last main consonant, and a joiner after it.
3. For a place after the main consonant: before the first consonant that did not become one glyph with it, and is no Ra that goes before the
   base.
4. For a place before the forms after the base: before the first of them.
5. Without such a consonant, before the first sign behind the base whose place comes after that of the reph.
6. At the end of the syllable.
[`features_pt#tag-rphf/5`, `script-bengali#identify-key-positions-inside-syllable/11`, `script-bengali#introduction/10`, `script-bengali#reorder-characters/22,24-27,31-33`,
`script-bengali#reph/9`, `script-devanagari#identify-key-positions-inside-syllable/11`, `script-devanagari#introduction/10`, `script-devanagari#reorder-characters/22,24-27,31-33`,
`script-devanagari#reph/9`, `script-gujarati#identify-key-positions-inside-syllable/11`, `script-gujarati#introduction/11`, `script-gujarati#reorder-characters/22,24-28,32-34`,
`script-gujarati#reph/9`, `script-gurmukhi#identify-key-positions-inside-syllable/11`, `script-gurmukhi#reorder-characters/22,24-27,31-33`,
`script-kannada#identify-key-positions-inside-syllable/11`, `script-kannada#reorder-characters/22,24-27,31-33`, `script-malayalam#identify-key-positions-inside-syllable/11`,
`script-malayalam#reorder-characters/22,24-27,31-33`, `script-oriya#identify-key-positions-inside-syllable/11`, `script-oriya#introduction/10`,
`script-oriya#reorder-characters/22,24-27,31-33`, `script-tamil#identify-key-positions-inside-syllable/11`, `script-tamil#reorder-characters/22,24-27,31-33`,
`script-telugu#identify-key-positions-inside-syllable/11`, `script-telugu#introduction/10`, `script-telugu#reorder-characters/22,24-27,31-33`] -/
def rephTarget (place : SyllablePlace) (stopsAtVirama beforeSigns : Bool) (rest : List Item) : Nat :=
  let main := (rest.findIdx? (·.isMain)).getD 0
  let find (is : Item → Bool) : Option Nat := (rest.drop (main + 1)).findIdx? is |>.map (main + 1 + ·)
  let afterJoiners (k : Nat) : Nat := k + ((rest.drop k).takeWhile isJoiner).length
  -- signs with the place of the reph itself are passed over
  let behindSigns : Nat := (find fun x => (isClass x "M" || isClass x "SM" || isClass x "VD") && x.place > SyllablePlace.number place).getD rest.length
  if place = .AfterPostscript && !stopsAtVirama then behindSigns
  else
    match (List.range main).find? fun k => rest[k]?.any isSeen with
    | some k => afterJoiners (k + 1)
    | none =>
      let consonant? := match place with
        | .AfterMain | .BeforeSubscript => find fun x => (x.place = placeOf "below" || x.place = placeOf "post") && !isClass x "Pre"
        | .AfterSubscript | .BeforePostscript => find fun x => x.place = placeOf "post"
        | _ => none
      match consonant? with
      | some k => if beforeSigns then min k behindSigns else k
      | none => behindSigns

/-- A sign that goes before the base is moved nearer to it when the consonants between them got no half form: "after last standalone halant
glyph, after initial matra position and before the main consonant". -/
def isLeft (x : Item) : Bool := x.place = placeOf "BeforeHalf"

/-- [`script-bengali#reorder-characters/17`, `script-devanagari#reorder-characters/17`, `script-gujarati#reorder-characters/17`, `script-gurmukhi#reorder-characters/17`,
`script-kannada#reorder-characters/17`, `script-malayalam#reorder-characters/17`, `script-oriya#reorder-characters/17`, `script-tamil#reorder-characters/17`,
`script-telugu#reorder-characters/17`] -/
def moveMatras (i : Indic) (part : List Item) : List Item :=
  let main := (part.findIdx? (·.isMain)).getD (part.length - 1)
  let signs := (part.take main).filter isLeft
  let others := (part.take main).filter (!isLeft ·)
  -- without such a virama it stays before the first half form, behind a reph that is still there
  let target := (leftTarget? i others part[main]?).getD (others.takeWhile (·.place = 0)).length
  others.take target ++ signs ++ others.drop target ++ part.drop main

/-- A Ra that `pref` made another glyph of goes before the base, at the same place as such a sign and behind it, or else immediately before the
main consonant. A glyph that `pref` did not make stays where it is.
[`features_pt#tag-pref/13`, `script-bengali#glossary/54,55`, `script-bengali#identify-key-positions-inside-syllable/7,8`, `script-bengali#reorder-characters/34-39`,
`script-devanagari#glossary/54,55`, `script-devanagari#identify-key-positions-inside-syllable/7,8`, `script-devanagari#reorder-characters/34-39`, `script-gujarati#glossary/54,55`,
`script-gujarati#identify-key-positions-inside-syllable/7,8`, `script-gujarati#reorder-characters/35-40`, `script-gurmukhi#glossary/52,53`,
`script-gurmukhi#identify-key-positions-inside-syllable/7,8`, `script-gurmukhi#reorder-characters/34-39`, `script-kannada#glossary/52,53`,
`script-kannada#identify-key-positions-inside-syllable/7,8`, `script-kannada#reorder-characters/34-39`, `script-malayalam#glossary/48,49`,
`script-malayalam#identify-key-positions-inside-syllable/7,8`, `script-malayalam#reorder-characters/34-39`, `script-oriya#glossary/49,50`,
`script-oriya#identify-key-positions-inside-syllable/7,8`, `script-oriya#reorder-characters/34-39`, `script-tamil#glossary/45,46`, `script-tamil#identify-key-positions-inside-syllable/7,8`,
`script-tamil#reorder-characters/34-39`, `script-telugu#glossary/48,49`, `script-telugu#identify-key-positions-inside-syllable/7,8`, `script-telugu#reorder-characters/34-39`] -/
def movePrebase (i : Indic) (part : List Item) : List Item :=
  match part.findIdx? fun x => isClass x "pref" && isClass x "Pre" with
  | none => part
  | some k => match part[k]? with
    | none => part
    | some x =>
      let rest := part.take k ++ part.drop (k + 1)
      let main := (rest.findIdx? (·.isMain)).getD 0
      if k < main then part
      else
        let target := match leftTarget? i (rest.take main) rest[main]? with
          | some j => j + (((rest.take main).drop j).takeWhile isLeft).length
          | none => main
        rest.take target ++ [x] ++ rest.drop target

/-- The syllable in its last order. A reph is one only when `rphf` made one glyph of Ra and its virama, or when it has a code of its own. In a syllable without a base it goes to its end, too.
[`script-bengali#features/4`, `script-bengali#reorder-characters/16,21`, `script-bengali#shape-glyph-sequences-gsub-processing/4`, `script-devanagari#features/4`,
`script-devanagari#reorder-characters/16,21`, `script-devanagari#shape-glyph-sequences-gsub-processing/4`, `script-gujarati#features/4`, `script-gujarati#reorder-characters/16,21`,
`script-gujarati#shape-glyph-sequences-gsub-processing/4`, `script-gurmukhi#features/4`, `script-gurmukhi#reorder-characters/16,21`, `script-gurmukhi#shape-glyph-sequences-gsub-processing/4`,
`script-kannada#features/4`, `script-kannada#reorder-characters/16,21`, `script-kannada#shape-glyph-sequences-gsub-processing/4`, `script-malayalam#features/4`,
`script-malayalam#reorder-characters/16,21`, `script-oriya#features/4`, `script-oriya#reorder-characters/16,21`, `script-oriya#shape-glyph-sequences-gsub-processing/4`,
`script-tamil#features/4`, `script-tamil#reorder-characters/16,21`, `script-tamil#shape-glyph-sequences-gsub-processing/4`, `script-telugu#features/4`,
`script-telugu#reorder-characters/16,21`, `script-telugu#shape-glyph-sequences-gsub-processing/4`] -/
def finished (i : Indic) (part : List Item) : List Item :=
  let part := moveMatras i part
  let part := match part.partition fun x => x.place = 0 with
    | ([reph], rest) =>
      let hasPlace := i.hasRephOnHalf || (if isClass reph "Repha" then rest else part).any (·.isMain)
      if (reph.isLigature || isClass reph "Repha") && hasPlace then let k := rephTarget (rephPlace i) i.rephStopsAtVirama i.rephBeforeSigns rest; rest.take k ++ [reph] ++ rest.drop k else part
    | _ => part
  let part := movePrebase i part
  if i.initNeedsFront then part.zipIdx.map fun (x, k) => if k = 0 && isLeft x then x else x.set "init" 0 else part

/-! ## The model -/

/-- A stage of the page by its name. -/
def stage (i : Indic) (name : String) : List String := ((i.substitution.find? (·.1 = name)).map (·.2)).getD []

/-- [`features_ae#tag-akhn/12`, `features_ae#tag-blwf/12`, `features_ae#tag-cjct/17`, `features_fj#tag-half/11`, `features_ko#tag-nukt/11`, `features_pt#tag-pref/17`, `features_pt#tag-pstf/12`,
`features_pt#tag-rkrf/16`, `features_pt#tag-rphf/12`, `features_uz#tag-vatu/15`, `script-bengali#akhand/3-5`, `script-bengali#conjunct-forms/2,3`, `script-bengali#glossary/5`,
`script-bengali#nukta/6,7`, `script-bengali#reph/5`, `script-bengali#shape-glyph-sequences-gsub-processing/10`, `script-bengali#vattu-variants/4`, `script-devanagari#akhand/3,5,6`,
`script-devanagari#conjunct-forms/2,3`, `script-devanagari#glossary/5`, `script-devanagari#nukta/6,7`, `script-devanagari#rakaar/2,3,5-7`, `script-devanagari#reph/5`,
`script-devanagari#shape-glyph-sequences-gsub-processing/10`, `script-gujarati#akhand/3,5,6`, `script-gujarati#conjunct-forms/2,3`, `script-gujarati#glossary/5`, `script-gujarati#nukta/6,7`,
`script-gujarati#rakaar/2,3,5-7`, `script-gujarati#reph/5`, `script-gujarati#shape-glyph-sequences-gsub-processing/10`, `script-gurmukhi#akhand/3-5`, `script-gurmukhi#conjunct-forms/2,3`,
`script-gurmukhi#glossary/4`, `script-gurmukhi#nukta/6,7`, `script-gurmukhi#reph/5`, `script-gurmukhi#shape-glyph-sequences-gsub-processing/10`, `script-kannada#akhand/3,5,6`,
`script-kannada#conjunct-forms/2,3`, `script-kannada#glossary/4`, `script-kannada#nukta/6,7`, `script-kannada#reph/5`, `script-kannada#shape-glyph-sequences-gsub-processing/10`,
`script-malayalam#akhand/3-5`, `script-malayalam#conjunct-forms/2,3`, `script-malayalam#glossary/4`, `script-malayalam#nukta/6,7`, `script-malayalam#reph/5`, `script-oriya#akhand/3-5`,
`script-oriya#conjunct-forms/2,3`, `script-oriya#glossary/4`, `script-oriya#nukta/6,7`, `script-oriya#reph/5`, `script-oriya#shape-glyph-sequences-gsub-processing/10`,
`script-tamil#akhand/3-5`, `script-tamil#glossary/4`, `script-tamil#nukta/6,7`, `script-tamil#reph/5`, `script-tamil#shape-glyph-sequences-gsub-processing/10`, `script-telugu#akhand/3-5`,
`script-telugu#conjunct-forms/2,3`, `script-telugu#glossary/4`, `script-telugu#nukta/6,7`, `script-telugu#reph/5`, `script-telugu#shape-glyph-sequences-gsub-processing/10`] -/
def basicFeatures (i : Indic) : List String := i.basic?.getD (stage i "Basic Shaping forms")

/-- An Indic script (`script-bengali#shaping-engine`): syllables and their order, `locl` and the basic features one by one, each on a
syllable (`script-bengali#shape-glyph-sequences-gsub-processing`, `script-bengali#shaping-features`), the last order, and then the features of
presentation together, also on a syllable (`script-bengali#presentation-forms/3`). `init` is for the first syllable of a word
(`script-bengali#initial-form/4`).
[`script-bengali#features/2,3,5`, `script-bengali#glossary/20,62`, `script-bengali#indic-input-processing/2`, `script-bengali#initial-form/2`,
`script-bengali#position-glyph-sequences-gpos-processing/1,2`, `script-bengali#presentation-forms/1,2,4`, `script-bengali#reph/4`,
`script-bengali#shape-glyph-sequences-gsub-processing/2,3,5,6,8`, `script-bengali#shaping-engine/12,13`, `script-devanagari#features/2,3,5`, `script-devanagari#glossary/26,64`,
`script-devanagari#indic-input-processing/2`, `script-devanagari#position-glyph-sequences-gpos-processing/1,2`, `script-devanagari#presentation-forms/1,2,4`, `script-devanagari#reph/4`,
`script-devanagari#shape-glyph-sequences-gsub-processing/2,3,5,6,8`, `script-devanagari#shaping-engine/12,13`, `script-gujarati#features/2,3,5`, `script-gujarati#glossary/26,64`,
`script-gujarati#indic-input-processing/2`, `script-gujarati#position-glyph-sequences-gpos-processing/1,2`, `script-gujarati#presentation-forms/1,2,4`, `script-gujarati#reph/4`,
`script-gujarati#shape-glyph-sequences-gsub-processing/2,3,5,6,8`, `script-gujarati#shaping-engine/12,13`, `script-gurmukhi#features/2,3,5`, `script-gurmukhi#glossary/24,60`,
`script-gurmukhi#indic-input-processing/2`, `script-gurmukhi#position-glyph-sequences-gpos-processing/1,2`, `script-gurmukhi#presentation-forms/1,2,4`, `script-gurmukhi#reph/4`,
`script-gurmukhi#shape-glyph-sequences-gsub-processing/2,3,5,6,8`, `script-gurmukhi#shaping-engine/12,13`, `script-kannada#features/2,3,5`, `script-kannada#glossary/33,60`,
`script-kannada#indic-input-processing/2`, `script-kannada#position-glyph-sequences-gpos-processing/1,2`, `script-kannada#presentation-forms/1,2,4`, `script-kannada#reph/4`,
`script-kannada#shape-glyph-sequences-gsub-processing/2,3,5,6,8`, `script-kannada#shaping-engine/12,13`, `script-malayalam#below-form-of-consonant/4`, `script-malayalam#features/2,3,5`,
`script-malayalam#glossary/56`, `script-malayalam#indic-input-processing/2`, `script-malayalam#position-glyph-sequences-gpos-processing/1,2`, `script-malayalam#presentation-forms/1,2,4`,
`script-malayalam#reph/4`, `script-malayalam#shape-glyph-sequences-gsub-processing/2-7`, `script-malayalam#shaping-engine/5,6`, `script-oriya#below-form-of-consonant/4`,
`script-oriya#features/2,3,5`, `script-oriya#glossary/42,57`, `script-oriya#indic-input-processing/2`, `script-oriya#position-glyph-sequences-gpos-processing/1,2`,
`script-oriya#presentation-forms/1,2,4`, `script-oriya#shape-glyph-sequences-gsub-processing/2,3,5,6,8`, `script-oriya#shaping-engine/12,13`, `script-tamil#features/2,3,5`,
`script-tamil#glossary/53`, `script-tamil#indic-input-processing/2`, `script-tamil#position-glyph-sequences-gpos-processing/1,2`, `script-tamil#presentation-forms/1,2,4`,
`script-tamil#reph/4`, `script-tamil#shape-glyph-sequences-gsub-processing/2,3,5,6,8`, `script-tamil#shaping-engine/12,13`, `script-telugu#features/2,3,5`, `script-telugu#glossary/56,63`,
`script-telugu#indic-input-processing/2`, `script-telugu#position-glyph-sequences-gpos-processing/1,3,4`, `script-telugu#presentation-forms/1,2,4`, `script-telugu#reph/4`,
`script-telugu#shape-glyph-sequences-gsub-processing/2,3,5,6,8`, `script-telugu#shaping-engine/12,13`] -/
def model (db : Database) (glyphOf : Nat → Option Nat) (i : Indic) : Model where
  prepare circles _ b := .ok <|
    let items := b.items.map fun x => { x with classes := circles.classesOf (classesOf db i) x.char }
    let items := numbered (cutting db i circles items) circles items
    { b with items := starts items }
  stages := .order :: .apply early true :: each (basicFeatures i) true ++ [.order, .rest (stage i "Presentation forms") true]
  orders := [first, fun _ => inEach (finished i)]
  features := i.features
  positioning := positions i.features
  marksHaveWidths := true
where
  hasInit : Bool := i.hasInit || (stage i "Presentation forms").contains "init"
  first (circles : Circles) (s : Substitutions) (b : Buffer) : Read Buffer := do
    let circle := circles.circleOf (circles.classesOf (classesOf db i) dottedCircle)
    let b := { b with items := circled circle circles s.definitions b.items }
    -- what the font says of the consonants that are there
    let virama := glyphOf (i.block + 0x4D)
    let consonants := (b.items.toList.filter isConsonant).map fun x => (x.char, x.glyph)
    let forms ← consonants.eraseDups.mapM fun (c, glyph) => do
      match virama with
      | some virama => return (c, ← formsOf s virama glyph i.asksBothOrders (if i.rephBy = .viramaAndJoiner then glyphOf 0x200D else none))
      | none => return (c, {})
    let formsOf (c : Nat) : Forms := ((forms.find? (·.1 = c)).map (·.2)).getD {}
    return { b with items := ((syllables b.items).flatMap fun part =>
      if part.any (·.classes ≠ []) then withFeatures i (arranged db i formsOf glyphOf part) else part).toArray }
  /-- `init` only for the syllable at the start of a word, and what is before the base in it (`script-bengali#initial-form/4`). -/
  starts (items : Array Item) : Array Item := (Array.range items.size).map fun k =>
    let x := items.getD k default
    let isInWord (c : Nat) : Bool := match db.generalCategory c with
      | .Lu | .Ll | .Lt | .Lo | .Lm | .Mn | .Mc | .Me => true
      | .Cf => i.initNeedsFront
      | _ => false
    let start := (List.range k).foldr (init := k) fun j start => if start = j + 1 && items[j]?.any (·.syllable = x.syllable) then j else start
    let last? := if start = 0 then i.before? else (items[start - 1]?).map (·.char)
    let isFirst := hasInit && !last?.any isInWord
    x.set "init" (if isFirst then 1 else 0)

end Fonts.Script.Indic
