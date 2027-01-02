import Fonts.Script.Southeast
import Fonts.Gen.Overrides

/-!
# The Universal Shaping Engine

What the page `script-use` says: the class of every character follows from properties of Unicode, one grammar says which characters are a
cluster in all scripts, and glyphs are put in order by their classes and by two features.
-/

namespace Fonts.Script.Universal

open Layout Unicode Pattern Scripts.Use

/-! ## Classes (`script-use#character-classification`, `script-use#character-classification/4`) -/

/-- The value that a data file has for a character in the place of Unicode's (`script-use#overrides-to-unicode-categories`).
[`script-use#character-classification/14-16`, `script-use#how-the-universal-shaping-engine-works/4`, `script-use#overrides-to-unicode-categories/1-4`] -/
def override? (rows : List (Nat × Nat × String)) (c : Nat) : Option String :=
  (rows.find? fun (first, last, _) => first ≤ c && c ≤ last).map (·.2.2)

/-- The first name of a value of a property that has several: the files and the page use the long one. -/
def nameOf {α : Type} [Named α] [DecidableEq α] (value : α) (long : Bool := true) : String :=
  let names := Named.names value
  if long then (names[1]? <|> names[0]?).getD "" else (names[0]?).getD ""

def syllabicOf (db : Database) (c : Nat) : String := (override? syllabic c).getD (nameOf (db.indicSyllabicCategory c))
def positionalOf (db : Database) (c : Nat) : String := (override? positional c).getD (nameOf (db.indicPositionalCategory c))

/-- Whether a character has what a condition asks for. -/
def holds (db : Database) (c : Nat) (x : Fonts.Condition) : Bool :=
  (x.syllabic.isEmpty || x.syllabic.contains (syllabicOf db c)) &&
  (x.positional.isEmpty || x.positional.contains (positionalOf db c)) &&
  (x.category.isEmpty || x.category.contains (nameOf (db.generalCategory c) false)) &&
  !x.notCategory.contains (nameOf (db.generalCategory c) false) &&
  (x.joining.isEmpty || x.joining.contains (nameOf (db.joiningType c) false)) &&
  (x.characters.isEmpty || x.characters.has c) && !x.except_.has c

/-- The class of a character. Rows that name it count before those that have its syllabic category, and these before its joining type and its
general category, as `Other` is the syllabic category of all characters that have none. What no row has is white space and other characters of
no script, or stands for itself. The value `Consonant_Final_Modifier`, which only a data file has, is that of the class with this name.
[`script-use#character-classification/5,6,20-28`, `script-use#defective-clusters/4`] -/
def classOf (db : Database) (c : Nat) : String :=
  let find (is : Fonts.Condition → Bool) : Option String :=
    (derivations.find? fun (_, all) => all.any fun x => is x && holds db c x).map (·.1)
  if db.generalCategory c = .Cn then "Rsv"
  else if syllabicOf db c = "Consonant_Final_Modifier" then "FM"
  else
    (find (!·.characters.isEmpty) <|> find (fun x => !x.syllabic.isEmpty && x.syllabic ≠ ["Other"]) <|> find (!·.joining.isEmpty) <|>
      find (fun x => x.syllabic.isEmpty && !x.category.isEmpty)).getD
    (if db.generalCategory c = .Zs ∨ nameOf (db.script c) = "Common" then "O" else "IND")

/-- The class with where its glyph stands, for those that the page divides by that: `V` is `VPre`, `VAbv`, `VBlw` or `VPst`.
[`script-use#character-classification/29`, `script-use#how-the-universal-shaping-engine-works/3`] -/
def classesOf (db : Database) (c : Nat) : List String :=
  let class_ := classOf db c
  if ["CM", "F", "M", "V", "VM"].contains class_ then
    match Scripts.Use.positions.find? fun (name, all) => class_.isPrefixOf name && name.length = class_.length + 3 && all.any (holds db c) with
    | some (name, _) => [name]
    | none => [class_]
  else [class_]

/-! ## Vowels in several parts (`script-use#split-vowel-handling`) -/

/-- A vowel sign with its parts by the mappings of `UnicodeData.txt`, again and again until none has a mapping.
[`script-use#split-vowel-handling/1,2,7`] -/
def parts (db : Database) : (depth : Nat) → (c : Nat) → List Nat
  | 0, c => [c]
  | depth + 1, c =>
    if syllabicOf db c ≠ "Vowel_Dependent" then [c]
    else match db.decompositionMapping c with
      | [] => [c]
      | [d] => if d = c then [c] else parts db depth d
      | several => several.flatMap (parts db depth)

/-- The glyphs of the parts, if the font has all of them (`script-use#split-vowel-handling/12`).
[`script-use#how-the-universal-shaping-engine-works/5`, `script-use#property-based-reordering/8`, `script-use#split-vowel-handling/4-6`] -/
def split (db : Database) (glyphOf : Nat → Option Nat) (x : Item) : List Item := match parts db 8 x.char with
  | several@(_ :: _ :: _) => match several.mapM fun c => (glyphOf c).map (c, ·) with
    | some glyphs => glyphs.zipIdx.map fun ((c, glyph), k) => { x with char := c, glyph, isApart := x.isApart && k = 0 }
    | none => [x]
  | _ => [x]

/-! ## Clusters (`script-use#cluster-validation`) -/

/-- What the standard cluster and the one that ends with a virama begin with. -/
def start : String := "[< R | CS >] < B | GB > [VS] (CMAbv)* (CMBlw)* (< H B [VS] | SUB > (CMAbv)* (CMBlw)*)*"

/-- The kinds of clusters, as the page writes them. That of hieroglyphs can end with a joiner, for a text that is being typed
(`script-use#cluster-validation/61`), and has as many beginnings and ends of segments as there are (`script-use#cluster-validation/60`). Which
sequences belong to a language is no matter of these patterns (`script-use#cluster-validation/6`).
[`script-use#cluster-validation/14-18,20-57,59`, `script-use#standalone-characters/1`] -/
def kinds : List (String × Pattern) := [
  ("independent", pattern "< IND | O | Rsv | WJ > [VS]"),
  ("standard", pattern (start ++ " [MPre] [MAbv] [MBlw] [MPst] (VPre)* (VAbv)* (VBlw)* (VPst)* (VMPre)* (VMAbv)* (VMBlw)* (VMPst)* \
    (FAbv)* (FBlw)* (FPst)* [FM]")),
  ("virama", pattern (start ++ " < H | RK >")),
  ("number joiner", pattern "N [VS] (HN N [VS])* HN"),
  ("numeral", pattern "N [VS] (HN N [VS])*"),
  ("symbol", pattern "< S | GB > [VS] (CMAbv)* (CMBlw)*"),
  ("hieroglyphs", pattern "SB* G [VS] [HR] [HM] SE* ( J SB* G [VS] [HR] [HM] SE* )* [J]")]

/-- Characters that can stand anywhere in a cluster and are no part of the patterns: the combining grapheme joiner, and the two others
(`script-use#combining-grapheme-joiner-cgj`, `script-use#zero-width-joiner-zwj`, `script-use#zero-width-non-joiner-zwnj`).
[`script-use#combining-grapheme-joiner-cgj/2`, `script-use#zero-width-non-joiner-zwnj/1`] -/
def isLoose (names : List String) : Bool := ["CGJ", "ZWJ", "ZWNJ"].any names.contains

/-- Which characters end a forbidden sequence, loose characters aside: the shortest one at each place, and then the search goes on behind it. The list has vowel signs as they are
written, so this comes before they are taken apart.
[`script-use#independent-vowel-iv-plus-dependent-vowel-constraints-dv/1`] -/
def apart (db : Database) (items : List Item) : List Item :=
  let seen := (items.zipIdx.filter fun (x, _) => !isLoose (classesOf db x.char)).map fun (x, k) => (x.char, k)
  let rec go : (left : Nat) → List (Nat × Nat) → List Nat
    | 0, _ => []
    | left + 1, text =>
      let here := (invalid.filter fun s => s.isPrefixOf (text.map (·.1))).map (·.length)
      match here.min? with
      | some size => match text[size - 1]? with
        | some (_, k) => k :: go left (text.drop size)
        | none => []
      | none => go left (text.drop 1)
  let ends := go seen.length seen
  items.zipIdx.map fun (x, k) => if ends.contains k then { x with isApart := true } else x

/-- How a text is cut into clusters.

- The loose characters continue one, and the patterns go on behind them as if they were not there. But a cluster ends behind `U+200C` when no
  mark follows it, and between two `U+200D`.
- A sequence that is forbidden ends it before its last character
  (`script-use#independent-vowel-iv-plus-dependent-vowel-constraints-dv/2`), which then misses its letter.
- A character that begins none stands for itself (`script-use#standalone-characters/2`): `VS`, a loose one, and each mark without a base.
[`script-use#character-classification/3`, `script-use#cluster-validation/1,19`, `script-use#defective-clusters/2,3`, `script-use#handling-invalid-combining-marks/1`,
`script-use#how-the-universal-shaping-engine-works/6`, `script-use#zero-width-joiner-zwj/1-4`, `script-use#zero-width-non-joiner-zwnj/2,3`] -/
def cutting (db : Database) (circles : Circles) (items : Array Item) : Cutting :=
  let class_ (i : Nat) : List String := (items[i]?.map (·.classes)).getD []
  let isMarkAt (i : Nat) : Bool := items[i]?.any fun x => isMark db x.char
  let isBreak (i : Nat) : Bool := i + 1 < items.size && ((class_ i).contains "ZWNJ" && !isMarkAt (i + 1) || (class_ i).contains "ZWJ" && (class_ (i + 1)).contains "ZWJ")
  -- the characters that the patterns are about; for each place how many of them are before it; and for each of them the number of the part that a break or a forbidden sequence ends
  let own := (Array.range items.size).filter fun i => !isLoose (class_ i)
  let before := (Array.range items.size).foldl (init := (#[], 0)) (fun (all, n) i => (all.push n, if isLoose (class_ i) then n else n + 1)) |>.1
  let part := (Array.range items.size).foldl (init := (#[], 0)) (fun (all, n) i =>
    if isLoose (class_ i) then (all, if isBreak i then n + 1 else n)
    else let n := if items[i]?.any (·.isApart) then n + 1 else n; (all.push n, n)) |>.1
  let circle := circles.circleOf (circles.classesOf (classesOf db) dottedCircle)
  -- a mark on what is before it: a variation selector is none for `U+200C`
  let isAttached (i : Nat) : Bool := isMarkAt i && !(class_ i).contains "VS"
  -- behind what is no letter, `U+200C` stands by itself where no mark follows
  let rec looseBehind : (left i : Nat) → Nat
    | 0, _ => 0
    | left + 1, i => if i < items.size && isLoose (class_ i) && !((class_ i).contains "ZWNJ" && !isAttached (i + 1)) then if isBreak i then 1 else 1 + looseBehind left (i + 1) else 0
  let rec looseFrom : (left i : Nat) → Nat
    | 0, _ => 0
    | left + 1, i => if i < items.size && isLoose (class_ i) then if isBreak i then 1 else 1 + looseFrom left (i + 1) else 0
  let rec selected : (left i : Nat) → Nat
    | 0, i => i
    | left + 1, i => if !circles.signs.isEmpty && (class_ (i + 1)).contains "VS" then selected left (i + 1) else i
  let kinds := if circles.kinds.isEmpty then kinds else circles.kinds
  let isSign (k : Nat) : Bool := if circles.signs.isEmpty then isMarkAt k else (class_ k).any circles.signs.contains
  { first := fun k circle? =>
      let from_ := before.getD k 0
      let more := if circle?.isSome then 1 else 0
      let is (j : Nat) (name : String) : Bool :=
        if circle? = some j then circle.contains name
        else let i := from_ + (if circle?.any (· < j) then j - 1 else j); part[i]? = part[from_]? && (class_ (own.getD i items.size)).contains name
      if isLoose (class_ k) then
        -- one that is a sign on nothing has a circle, and other loose ones behind it
        let size := if circles.signs.isEmpty || isBreak k then 1 else 1 + looseFrom items.size (k + 1)
        if circle?.isSome then (0, none)
        -- a mark behind it has a cluster and a circle of its own, and it goes in front of that
        else if !circles.signs.isEmpty && isAttached (k + size) then (size, some "standalone")
        else (size, if isSign k then none else some "standalone")
      else match clusterOf? kinds is (own.size - from_ + more) with
        | some (size, kind) =>
          if size ≤ more || circle?.any (size ≤ ·) then (0, none)
          -- a selector stays with whatever it follows
          else let last := selected items.size (own.getD (from_ + size - more - 1) k); (last + 1 + (if kind = "other" && !circles.signs.isEmpty then looseBehind else looseFrom) items.size (last + 1) - k, some kind)
        | none => (if circle?.isSome then 0 else if circles.signs.isEmpty then 1 else 1 + (if isSign k then looseFrom else looseBehind) items.size (k + 1),
            if (class_ k).contains "VS" then some "standalone" else if isSign k || items[k]?.any (·.isApart) then none else some "standalone")
    isSign := fun k => isSign k || items[k]?.any (·.isApart)
    circle
    beginning := fun k => if (class_ k).any ["R", "CS"].contains then 1 else 0 }

/-! ## The order of glyphs (`script-use#glyph-reordering`) -/

/-- A virama that no feature replaced: nothing is moved past it.
[`script-use#glyph-reordering/10-12`] -/
def isExplicit (x : Item) : Bool := (inClass "H" x || inClass "IS" x) && !x.isMade

/-- What a reph goes behind (`script-use#feature-based-reordering/4`): the base with what belongs to it, up to a virama that is still seen, a
medial consonant, a vowel sign, a mark on it or a final consonant. -/
def isOfBase (x : Item) : Bool := !isExplicit x && !x.classes.any fun name =>
  ["MPre", "MAbv", "MBlw", "MPst", "VPre", "VAbv", "VBlw", "VPst", "VMPre", "VMAbv", "VMBlw", "VMPst", "FAbv", "FBlw", "FPst", "FM"].contains name

/-- The glyph that `rphf` made, or a letter that is always a reph (`script-use#property-based-reordering`), goes behind the base.
[`script-use#feature-based-reordering/6,7`, `script-use#property-based-reordering/1,2`, `script-use#reordering-group/3,4`] -/
def moveReph (part : List Item) : List Item := match part with
  | x :: rest =>
    if inClass "rphf" x || inClass "R" x then
      let base := rest.takeWhile isOfBase
      base ++ x :: rest.drop base.length
    else part
  | [] => []

/-- Those of some class go to the front, one after the other in the order that they have, but not past a virama that is still seen.
[`script-use#feature-based-reordering/12`] -/
def moveToFront (is : Item → Bool) (onlyOne : Bool) (part : List Item) : List Item := Id.run do
  let mut done : List Item := []
  -- the glyphs behind the last virama, with what was moved in front of them
  let mut now : List Item := []
  let mut isDone := false
  for x in part do
    if is x && !(onlyOne && isDone) then
      now := x :: now
      isDone := true
    else if isExplicit x then
      done := done ++ now ++ [x]
      now := []
    else now := now ++ [x]
  return done ++ now

/-- A cluster in its last order: `rphf`, one glyph of `pref`, vowels before the base, and marks on vowels before it.
[`script-use#feature-based-reordering/1,13,14,16`, `script-use#glyph-reordering/1,2,6,8,9`, `script-use#how-the-universal-shaping-engine-works/9`, `script-use#property-based-reordering/4,5`,
`script-use#reordering-group/2,6`] -/
def order (part : List Item) : List Item :=
  moveToFront (inClass "VMPre") false <| moveToFront (inClass "VPre") false <| moveToFront (inClass "pref") true <| moveReph part

/-! ## The model -/

/-- The features of the first part (`script-use#default-glyph-pre-processing-group`, `script-use#orthographic-unit-shaping-group`), each
group together on one cluster, and those of the second (`script-use#standard-typographic-presentation-gsub`), together on the text.
[`script-use#default-glyph-pre-processing-group/5,7,8,10`] -/
def first : List String := early ++ ["nukt", "akhn"]
/-- [`script-use#orthographic-unit-shaping-group/4,7,9,10`] -/
def shaping : List String := ["rkrf", "abvf", "blwf", "half", "pstf", "vatu", "cjct"]
/-- [`script-use#standard-typographic-presentation-gsub/3-7,9-11`] -/
def presentation : List String := ["abvs", "blws", "calt", "clig", "haln", "liga", "pres", "psts", "rclt", "rlig"]
/-- Ligatures that are for horizontal text only.
[`script-use#standard-typographic-presentation-gsub/8,12`] -/
def horizontal : List String := ["liga", "rlig"]
/-- `script-use#positional-feature-application-gpos`
[`script-use#how-the-universal-shaping-engine-works/14`, `script-use#positional-feature-application-gpos/8,10`] -/
def positioning : List String := ["curs", "dist", "kern", "mark", "abvm", "blwm", "mkmk"]

/-- The form of a cluster in a word for scripts whose letters don't join: the first one has `init`, the last one `fina`, those between them `medi`, and one alone `isol`. The page has forms only for letters
that join ("Support for topographical features for non-joining scripts is not currently implemented", `script-use#topographical-features-gsub`). `joins` says for the kind of a cluster whether it is part of a
word; one that is not, ends it. -/
def clusterForms (joins : String → Bool) (items : Array Item) : Array Item :=
  let parts := (syllables items).toArray
  let isPart (k : Nat) : Bool := (parts[k]?.bind (·.head?)).any fun x => joins x.kind && !inClass "ZWNJ" x
  -- `U+200C` at the end of a cluster ends a word
  let isEnd (k : Nat) : Bool := (parts[k]?.getD []).any (inClass "ZWNJ")
  ((Array.range parts.size).flatMap fun k =>
    let own := if !isPart k then none
      else some (match k > 0 && isPart (k - 1) && !isEnd (k - 1), isPart (k + 1) && !isEnd k with
        | true, true => "medi" | true, false => "fina" | false, true => "init" | false, false => "isol")
    ((parts.getD k []).map fun x => joiningFeatures.foldl (fun x tag => x.set tag (if own = some tag then 1 else 0)) x).toArray)

/-- A script with the Universal engine (`script-use#opentype-feature-application-i`): vowels in parts, clusters,
a circle under marks without a base (`script-use#defective-clusters`, `script-use#handling-invalid-combining-marks`), and forms of letters
that join (`script-use#topographical-features-gsub`). `rphf` is for the first three glyphs of a cluster
(`script-use#reordering-group`). `vert` or `vrt2` come with the features that the client asks for, and only one of them
(`script-use#standard-typographic-presentation-gsub/15`).
[`script-use#default-glyph-pre-processing-group/1`, `script-use#glyph-reordering/4,7`, `script-use#how-the-universal-shaping-engine-works/7,8,10-13`,
`script-use#orthographic-unit-shaping-group/1`, `script-use#positional-feature-application-gpos/1`, `script-use#reordering-group/1,5,7,8`,
`script-use#standard-typographic-presentation-gsub/1`, `script-use#topographical-features-gsub/1`] -/
def model (db : Database) (glyphOf : Nat → Option Nat) (isVertical : Bool := false) (joins? : Option (String → Bool) := none) (joining : JoiningRules := {}) : Model where
  prepare circles _ b := .ok <|
    let items := ((apart db b.items.toList).flatMap (split db glyphOf)).toArray
    let items := items.map fun x => { x with classes := circles.classesOf (classesOf db) x.char }
    let items := withForms db items joining
    let items := numbered (cutting db circles items) circles items
    let items := match joins? with
      | some joins => clusterForms joins items
      | none => items
    { b with items := ((syllables items).flatMap fun part => part.zipIdx.map fun (x, k) => x.set "rphf" (if k < 3 then 1 else 0)).toArray }
  stages := [.order, .apply first true, .apply ["rphf"] true, .apply ["pref"] true, .apply shaping true, .order, .apply ["isol", "init", "medi", "fina"] true, .rest presentation]
  orders := [fun circles s b => .ok { b with items := circled (circles.circleOf (circles.classesOf (classesOf db) dottedCircle)) circles s.definitions b.items }, fun _ => inEach order]
  features := (["nukt", "akhn", "rphf", "pref"] ++ shaping ++ ["abvs", "blws", "haln", "pres", "psts", "rclt"] ++ (if isVertical then [] else ["rlig"])).map fun tag => ⟨tag, false, .required⟩
  off := if isVertical then horizontal else []
  positioning := positioning

end Fonts.Script.Universal
