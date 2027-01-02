import Fonts.Script.Simple

/-!
# Khmer

What the page `script-khmer` says: a syllable is a base with what is around it in a fixed order, and before any feature is applied, a Ro
below the base and the first parts of vowels in two parts are put in front of it.
-/

namespace Fonts.Script.Khmer

open Layout Pattern

/-- The first part of a vowel sign that has another one behind or above the base (`script-khmer#notation`). -/
def firstPart : Nat := 0x17C1

/-- Vowel signs in two parts: one above the base, and four behind it.
[`features_ae#tag-abvf/5`] -/
def splitAbove : List Nat := [0x17BE]
/-- [`script-khmer#glossary/32`] -/
def splitAfter : List Nat := [0x17BF, 0x17C0, 0x17C4, 0x17C5]

/-- The classes of the notation of the page (`script-khmer#notation`) by those of its table (`script-khmer#invalid-combining-marks`): numbers
are a base like consonants (`script-khmer#analyze-syllables-and-reorder-characters`), and the signs above the base with the vowel signs that
have none of their own.
[`script-khmer#glossary/31`, `script-khmer#notation/2-14`] -/
def classesOf (c : Nat) : List String :=
  let own := Scripts.Khmer.classes.of c
  let has (name : String) : Bool := own.any (name.isPrefixOf ·)
  let is (name : String) : Bool := own.contains name
  if c = 0x200C then ["ZWNJ"]
  else if c = 0x200D then ["ZWJ"]
  else if c = 0x0020 then ["Space"]
  else if c = dottedCircle ∨ c = 0x00A0 then ["Cons"]
  else if has "Consonant" then ["Cons"]
  else if has "Independent Vowel" then ["IndV"]
  else if is "Coeng" then ["COENG"]
  else if is "Dependent Vowel Pre-base" then ["PreV"]
  else if is "Dependent Vowel Below-base" then ["BlwV"]
  else if is "Dependent Vowel Above-base" then ["AbvV"]
  else if is "Dependent Vowel Post-base" then ["PstV"]
  else if is "Register Shifter" then ["RegShift"]
  else if is "Robat" then ["Robat"]
  -- the sign of a number stands above it like the others (`script-khmer#invalid-combining-marks`, "Above numbers")
  else if is "Sign Above-base" || is "Sign Above numbers" then ["AbvS"]
  else if is "Sign Post-base" then ["PstS"]
  else if is "Number" then ["Number"]
  else []

/-- A consonant with what is around it, as the page writes it (`script-khmer#syllables-beginning-with-consonants`): braces are up to two
times. The sign Robat, which the notation does not have, stands with the signs above, and `U+200C` can stand on either side of a register
shifter: the words of `script-khmer#regshift-case` have it behind, and an example there before (`docs/open-points.md`). Syllables that begin
with an independent vowel or a number are built in the same way (`script-khmer#analyze-syllables-and-reorder-characters`), and so is a sign
on a space, which "render[s] a sign standalone" (`script-khmer#invalid-combining-marks/3`).
[`script-khmer#analyze-syllables-and-reorder-characters/1`, `script-khmer#glossary/12,19,20,27`, `script-khmer#regshift-case/10`, `script-khmer#syllables-beginning-with-consonants/1,2`] -/
def syllable : String :=
  "<Cons | IndV | Number | Space> + [Robat] + {COENG + (Cons | IndV)} + [PreV | BlwV] + [ZWNJ] + [RegShift] + [ZWNJ] + [AbvV] + {<AbvS | Robat>} + [PstV] + [PstS]"

/-- [`script-khmer#notation/15`] -/
def kinds : List (String × Pattern) := [("syllable", pattern syllable { braces := .orNot 2, parentheses := .once })]

/-- The kind of subscript that a letter becomes behind `COENG`: below the base, around it from the left, or around it from the right. The
table of the page calls the second and the third one both the second (`docs/open-points.md`), and only Ro has an arm on the left
(`script-khmer#glossary`). -/
inductive Subscript where
  | below | left | right
  /-- Of a letter that has none by the table: two vowels that nobody sees. -/
  | none
deriving DecidableEq, Repr, Inhabited

def ro : Nat := 0x179A

/-- [`script-khmer#glossary/26`] -/
def subscriptOf (c : Nat) : Subscript :=
  let own := Scripts.Khmer.classes.of c
  if c = ro then .left
  else if own.contains "Consonant SubscriptType2" then .right
  else if own.contains "Independent Vowel (No Subscript)" then .none
  else .below

/-- Whether the subscripts of a syllable stand in their order: those below, then Ro, then those on the right
(`script-khmer#glossary/28`). Others begin a new cluster. -/
def inOrder : List Subscript → Bool
  | a :: b :: rest => rank a ≤ rank b && !(a = .left && b = .left) && inOrder (b :: rest)
  | [a] => a ≠ .none
  | [] => true
where
  rank : Subscript → Nat | .below | .none => 0 | .left => 1 | .right => 2

def isClass (x : Item) (class_ : String) : Bool := x.classes.contains class_

/-- Vowel signs by the page's four types. "A Khmer syllable is permitted to have only one vowel" (`script-khmer#glossary`), also where the
notation has room for several.
[`script-khmer#glossary/30`] -/
def isVowel (c : Nat) : Bool := (classesOf c).any ["PreV", "BlwV", "AbvV", "PstV"].contains

/-- How many characters of a syllable belong together: a subscript that breaks the order begins a new one, and so does a second vowel sign
(`script-khmer#invalid-combining-marks`, `script-khmer#canonical-ordering/1`).
[`script-khmer#canonical-ordering/6`, `script-khmer#glossary/29`, `script-khmer#invalid-combining-marks/8`] -/
def fitting (characters : List Nat) : Nat := go [] false 0 characters
where
  go (there : List Subscript) (hasVowel : Bool) (k : Nat) : List Nat → Nat
    | c :: d :: rest =>
      if c = 0x17D2 then
        let now := there ++ [subscriptOf d]
        if inOrder now then go now hasVowel (k + 2) rest else k
      else if hasVowel && isVowel c then k
      else go there (hasVowel || isVowel c) (k + 1) (d :: rest)
    | [c] => if hasVowel && isVowel c then k else k + 1
    | [] => k

/-- A syllable in the order in which its glyphs are drawn, with the features that each of them has (`script-khmer#regshift-case`,
`features_ae#tag-abvf/10`):

1. It begins with its base.
2. `COENG` and a letter that goes below the base have `blwf`, and `pstf` for one on its right; `COENG` and Ro go before the base, with `pref`.
3. A register shifter before a vowel above the base has `blwf`, but not with `U+200C` between them or in front of it: the words of the page
   have the first, and its third example, whose shifter "needs to be escaped", the second.
4. The first part of a vowel above the base goes to the start of the syllable, and the rest has `abvf`.
5. The first part of a vowel behind the base does, too, and the rest has `pstf`.

With `hasAllForms` every glyph behind the base has `blwf`, `abvf` and `pstf`, whatever it is, and a vowel before the base, too.
[`features_ae#tag-abvf/6`, `features_ae#tag-cfar/7,13`, `script-khmer#above-base-form/2,3`, `script-khmer#below-base-form/2`, `script-khmer#glossary/3,5,23,33`,
`script-khmer#post-base-form/2`, `script-khmer#pre-base-form/2`, `script-khmer#regshift-case/1-5,11-20`] -/
def shape (glyphOf : Nat → Option Nat) (hasAllForms isLastFirst hasOneRo : Bool) (part : List Item) : List Item :=
  let plain (x : Item) : Item := ["pref", "blwf", "abvf", "pstf", "cfar"].foldl (·.set · 0) x
  let part := part.map plain
  -- the subscript that a glyph belongs to: `COENG` to that of the letter after it, and the letter to its own
  let subscript (k : Nat) : Option Subscript :=
    let own := if part[k]?.any (isClass · "COENG") then part[k + 1]?.map (subscriptOf ·.char)
      else if k > 0 && part[k - 1]?.any (isClass · "COENG") then part[k]?.map (subscriptOf ·.char)
      else none
    -- a second Ro and one behind two other subscripts stay where they are, if an engine moves one alone
    let start := if part[k]?.any (isClass · "COENG") then k else k - 1
    let before := ((List.range start).filter fun j => part[j]?.any (isClass · "COENG")).map fun j => part[j + 1]?.map (subscriptOf ·.char)
    let own := if hasOneRo && own = some .left && (before.length > 1 || before.contains (some .left)) then some .below else own
    own.filter (· ≠ .none)
  let numbered := part.zipIdx
  let front := numbered.flatMap fun (x, _) =>
    if splitAbove.contains x.char || splitAfter.contains x.char then match glyphOf firstPart with
      | some glyph => [{ x with char := firstPart, glyph, classes := ["PreV"] }]
      | none => []
    else if isClass x "PreV" then [x] else []
  let left := numbered.filterMap fun (x, k) => if subscript k = some .left then some (x.set "pref" 1) else none
  let others := numbered.filterMap fun (x, k) => match subscript k with
    | some .left => none
    | some .below => some (x.set "blwf" 1)
    | some .right => some (x.set "pstf" 1)
    | some .none | none =>
      if isClass x "PreV" then none
      else if isClass x "RegShift" then
        let isEscaped := k > 0 && part[k - 1]?.any (isClass · "ZWNJ")
        some (if part[k + 1]?.any (isClass · "AbvV") && !isEscaped then x.set "blwf" 1 else x)
      else if splitAbove.contains x.char || isClass x "Robat" then some (x.set "abvf" 1)
      else if splitAfter.contains x.char then some (x.set "pstf" 1)
      else some x
  -- behind a Ro that went to the left, the letters and vowels below and after the base have `cfar` (`features_ae#tag-cfar/11,14`)
  let others := if left.isEmpty then others else others.map fun x =>
    if x.features.any fun (tag, value) => (tag = Tag.of "blwf" || tag = Tag.of "pstf") && value ≠ 0 || isClass x "BlwV" || isClass x "PstV" then x.set "cfar" 1 else x
  -- in the order of the text, a subscript with its `COENG`, and the last one first
  let ahead := if !isLastFirst then front ++ left else
    let groups := (front ++ left).mergeSort (·.origin ≤ ·.origin) |>.foldl (init := ([] : List (List Item))) fun groups x => match groups with
      | own :: rest => if own.any (isClass · "COENG") && own.length = 1 && !isClass x "PreV" then (own ++ [x]) :: rest else [x] :: groups
      | [] => [[x]]
    groups.flatten
  if !hasAllForms then ahead ++ others
  else
    let all (x : Item) : Item := ["blwf", "abvf", "pstf"].foldl (·.set · 1) x
    -- what stands behind the first `COENG` and Ro in the text has `cfar`
    let start? := (List.range part.length).find? fun k => subscript k = some .left
    let isBehind (x : Item) : Bool := start?.any fun k => part[k]?.any (·.origin + 1 < x.origin)
    let withForms (x : Item) : Item := (all x).set "cfar" (if isBehind x then 1 else 0)
    ahead.map withForms ++ others.zipIdx.map fun (x, k) => if k = 0 then ["blwf", "abvf", "pstf", "cfar"].foldl (·.set · 0) x else withForms x

/-- What is on a dotted circle when no syllable begins at a place: a sign, or a `COENG` with the letter behind it, for the two are "always handled as a unit" (`script-khmer#glossary`), and so with all that a
syllable has behind such a letter.
[`script-khmer#glossary/6`] -/
def broken (names : Array (List String)) (circle : List String) (characters : Array Nat) (k : Nat) : Nat :=
  let isPair := (names.getD k []).contains "COENG" && ["Cons", "IndV"].any (names.getD (k + 1) []).contains
  if !isPair then 1
  else
    let (size, _) := Cutting.byKinds kinds names circle k (some 0)
    max 2 (min size (fitting (characters.extract k (k + size)).toList))

/-- The syllables of a text: one that breaks the order of subscripts, and signs without a base, begin clusters of their own.
[`script-khmer#invalid-combining-marks/1`] -/
def cutting (circles : Circles) (characters : Array Nat) : Cutting :=
  let names := characters.map (circles.classesOf classesOf)
  let circle := circles.classesOf classesOf dottedCircle
  { first := fun k circle? =>
      if circles.kinds.isEmpty then
        let (size, kind?) := Cutting.byKinds kinds names circle k circle?
        if kind?.isNone then (broken names circle characters k, none)
        else (min size (fitting (characters.extract k (k + size)).toList), kind?)
      else Cutting.byKinds circles.kinds names circle k circle?
    isSign := fun k => ["PreV", "BlwV", "AbvV", "PstV", "RegShift", "Robat", "AbvS", "PstS", "COENG"].any (names.getD k []).contains
    circle }

/-- Khmer (`script-khmer#shaping-engine`, `script-khmer#shape-glyphs-with-otls`, `script-khmer#shaping-features`,
`script-khmer#position-glyphs-with-otls`): the features that make the parts of letters one by one, `ccmp` and `locl` before them, and then the
others together, all inside of a syllable (`script-khmer#conjuncts-and-typographical-forms/13`, `script-khmer#features`).
[`features_ae#tag-abvf/8`, `script-khmer#conjuncts-and-typographical-forms/7,8`, `script-khmer#features/2`, `script-khmer#glossary/17`, `script-khmer#shape-glyphs-with-otls/1-3,5,7`,
`script-khmer#shaping-engine/9`] -/
def model (glyphOf : Nat → Option Nat) (hasAllForms isLastFirst hasOneRo : Bool := false) : Model where
  prepare circles _ b := .ok { b with items := numbered (cutting circles (b.items.map (·.char))) circles (b.items.map fun x => { x with classes := classesOf x.char }) }
  stages := .order :: .apply early true :: each ["pref", "blwf", "abvf", "pstf", "cfar"] true ++ [.rest ["pres", "blws", "abvs", "psts", "clig"] true]
  orders := [fun circles s b => .ok { b with items := ((syllables (circled (circles.classesOf classesOf dottedCircle) circles s.definitions b.items)).flatMap (shape glyphOf hasAllForms isLastFirst hasOneRo)).toArray }]
  features := Scripts.Khmer.features ++ [⟨"cfar", false, .required⟩]
  positioning := positions Scripts.Khmer.features
  marksHaveWidths := true

end Fonts.Script.Khmer
