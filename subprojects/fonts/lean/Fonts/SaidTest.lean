import Fonts.Cff.Zones
import Fonts.Rules.Test
import Fonts.Said

/-!
# What a font says of its style, its languages, its ideographs and its sizes

Each place of the pages about `STAT`, `meta`, `BASE`, `VDMX`, `gasp`, `sbix`, `EBDT`, `CBDT`, `DSIG` and the zones of `CFF2` that `Fonts.Said` goes by, on fonts of a few hundred bytes.
-/

namespace Fonts.SaidTest

open Fonts.FileTest Fonts.Rules.Test

/-- What is asked of a font, or nothing where it cannot be read. -/
def ask {α : Type} (tables : Tables) (f : Font → Read α) : Option α := (do f (← Font.ofFile (file tables))).toOption

/-! ## Styles -/

/-- A label of format 1, 2 or 3 for a value of an axis, here of whole numbers, with its flags and the number of its name. -/
def label (axis value name : Int) (flags : Int := 0) (range? : Option (Int × Int) := none) (linked? : Option Int := none) : List Int := match range?, linked? with
  | some (low, high), _ => [2, axis, flags, name, value, 0, low, 0, high, 0]
  | none, some other => [3, axis, flags, name, value, 0, other, 0]
  | none, none => [1, axis, flags, name, value, 0]

/-- A label of format 4, for several axes together. -/
def together (name : Int) (values : List (Int × Int)) (flags : Int := 0) : List Int := ([4, (values.length : Int), flags, name] : List Int) ++ values.flatMap fun (axis, value) => [axis, value, 0]

/-- The name of a style at some values, each in whole numbers. -/
def styled (axes : List (String × Int)) (labels : List (List Int)) (user : List (String × Int)) (others : Tables := []) : Option (Option StyleName) :=
  ask (others ++ [("STAT", stat axes labels)]) fun f => f.styleName? (user.map fun (tag, value) => (.of tag, value * 0x10000))

def namesOf (axes : List (String × Int)) (labels : List (List Int)) (user : List (String × Int)) : List Nat := ((styled axes labels user).join.map (·.names)).getD [0]

/-- `STAT`'s own fourth example, with names by number: 1 Light, 2 Regular, 3 Semibold, 4 Bold, 5 Black, 11 Extra-Condensed, 12 Condensed, 13 Normal, 14 Expanded; Regular and Normal need not be said. Widths are whole numbers here. -/
def weightsAndWidths : List (List Int) :=
  [label 0 300 1 (linked? := some 600), label 0 400 2 2 (linked? := some 700), label 0 600 3, label 0 700 4, label 0 900 5, label 1 62 11, label 1 75 12, label 1 100 13 2, label 1 125 14]

def axesOfIt : List (String × Int) := [("wght", 256), ("wdth", 257)]

/-- spec 064 FR3: the names of a family of weights and widths (`stat#example-4-a-weightwidth-variable-font`, `stat#flags/7`): what need not be said is left out, and where nothing is left the font has a name for that, 2 here. In a model of four styles a light font is the regular
one of a family of its own, and so is a condensed one (`stat#alternate-font-family-models/7,8,18,36`). Light is linked to Semibold, and Regular to Bold (`stat#axis-value-table-format-3/4`). -/
def names_of_styles : Bool :=
  let of (weight width : Int) : Option StyleName := (styled axesOfIt weightsAndWidths [("wght", weight), ("wdth", width)]).join
  of 400 100 = some { names := [2], family := [], style := [2], familyOfFour := [], styleOfFour := [2], linked := [(.of "wght", 700 * 0x10000)] } &&
  of 700 75 = some { names := [4, 12], family := [], style := [4, 12], familyOfFour := [12], styleOfFour := [4], linked := [] } &&
  of 300 100 = some { names := [1], family := [], style := [1], familyOfFour := [1], styleOfFour := [2], linked := [(.of "wght", 600 * 0x10000)] } &&
  of 300 75 = some { names := [1, 12], family := [], style := [1, 12], familyOfFour := [1, 12], styleOfFour := [2], linked := [(.of "wght", 600 * 0x10000)] } &&
  -- a weight that need not be said has the name for that, if the font has one, and else its own: a table of version 1.0 has none
  (let table := stat [("wght", 256)] [label 0 400 9 2]
   let of (table : List UInt8) : Option (List Nat) := (ask [("STAT", table)] fun f => f.styleName? [(.of "wght", 400 * 0x10000)]).join.map (·.names)
   of table = some [2] && of (words [1, 0] ++ table.drop 4) = some [9]) &&
  -- the regular weight that is said, in a model of four styles
  (styled [("wght", 256)] [label 0 400 2] [("wght", 400)]).join.map (fun s => (s.familyOfFour, s.styleOfFour)) = some ([], [2]) && (styled [("wght", 256)] [label 0 500 3] [("wght", 500)]).join.map (·.familyOfFour) = some [3] &&
  -- a label that is about older fonts of the family is none of this one (`stat#flags/6`)
  (styled [("wght", 256)] [label 0 400 9 1 (linked? := some 700), label 0 400 2] [("wght", 400)]).join.map (fun s => (s.names, s.linked)) = some ([2], [])

#guard names_of_styles

/-- spec 064 FR3: an axis that the model of a family does not know goes to the name of the family (`stat#alternate-font-family-models/7`), and its order among the labels is that of the font. 21 is Display, for sizes from 24 on. -/
def sizes_in_the_name_of_a_family : Bool :=
  (styled [("opsz", 256), ("wght", 257)] [label 0 24 21 (range? := some (24, 0x7FFF)), label 1 700 4] [("opsz", 30), ("wght", 700)]).join.map (fun s => (s.names, s.family, s.style)) = some ([21, 4], [21], [4])

#guard sizes_in_the_name_of_a_family

/-- spec 064 FR3: which label a value has where two touch, each sentence of `stat#axis-value-table-format-2`, in whichever order they stand. Ranges are from 0 to 10 and from 10 to 20, with the name 1 and 2. -/
def labels_that_touch : Bool :=
  let at10 (labels : List (List Int)) : List Nat :=
    let (a, b) := (namesOf [("wght", 256)] labels [("wght", 10)], namesOf [("wght", 256)] labels.reverse [("wght", 10)])
    if a = b then a else []
  -- the higher range, also when both are meant for other values
  at10 [label 0 5 1 (range? := some (0, 10)), label 0 15 2 (range? := some (10, 20))] = [2] &&
  -- but the lower one when it is meant for this value and the higher one for a larger one; when both are, the higher one
  at10 [label 0 10 1 (range? := some (0, 10)), label 0 15 2 (range? := some (10, 20))] = [1] && at10 [label 0 10 1 (range? := some (0, 10)), label 0 10 2 (range? := some (10, 20))] = [2] &&
  -- the same for a range that is this value alone, which has nothing else in common with the other one
  at10 [label 0 10 1 (range? := some (0, 10)), label 0 10 2 (range? := some (10, 10))] = [2] && at10 [label 0 10 1 (range? := some (10, 10)), label 0 15 2 (range? := some (10, 20))] = [1] &&
  -- a value alone before a range that ends there, and before one that begins there unless that is meant for it
  at10 [label 0 5 1 (range? := some (0, 10)), label 0 10 3] = [3] && at10 [label 0 15 2 (range? := some (10, 20)), label 0 10 3] = [3] && at10 [label 0 10 2 (range? := some (10, 20)), label 0 10 3] = [2] &&
  -- of two ranges with more in common the one inside of the other is ignored, else the higher one counts, and of two that are the same the first one
  at10 [label 0 5 1 (range? := some (0, 30)), label 0 10 2 (range? := some (5, 20))] = [1] && at10 [label 0 5 1 (range? := some (0, 15)), label 0 15 2 (range? := some (5, 20))] = [2] &&
  namesOf [("wght", 256)] [label 0 5 1 (range? := some (0, 20)), label 0 10 2 (range? := some (0, 20))] [("wght", 10)] = [1] &&
  -- a range without an end on one side, or on both: 0x80000000 and 0x7FFFFFFF are no values
  (let open_ (low high : Int × Int) : List Int := [2, 0, 0, 7, 50, 0, low.1, low.2, high.1, high.2]
   let of (own : List Int) (value : Int) : Option (List Nat) := (ask [("STAT", stat [("wght", 256)] [own])] fun f => f.styleName? [(.of "wght", value)]).join.map (·.names)
   let (least, most) : Int × Int := (-0x80000000, 0x7FFFFFFF)
   -- the name for everything elided is 2
   [least, 0, 60 * 0x10000, 60 * 0x10000 + 1].map (of (open_ (-0x8000, 0) (60, 0))) = [some [7], some [7], some [7], some [2]] && [39 * 0x10000, 40 * 0x10000, most].map (of (open_ (40, 0) (0x7FFF, -1))) = [some [2], some [7], some [7]])

#guard labels_that_touch

/-- spec 064 FR3: `STAT`'s own sixth example: names for several axes together (`stat#axis-value-table-format-4/6-8,11`). Florid is 31 and Jagged 32. The one that has more of the values counts, and the first of two with as many; each axis that it leaves has its own label, and it stands
where the first of its axes would. -/
def names_of_several_axes : Bool :=
  let axes : List (String × Int) := [("TRM1", 256), ("TRM2", 257), ("wght", 258)]
  let weights : List (List Int) := [label 2 400 2 2, label 2 700 4]
  let all := weights ++ [together 31 [(0, 250), (1, 1000)], together 32 [(0, 900), (1, 450)]]
  let of (labels : List (List Int)) (a b weight : Int) : List Nat := namesOf axes labels [("TRM1", a), ("TRM2", b), ("wght", weight)]
  of all 250 1000 700 = [31, 4] && of all 900 450 400 = [32] && of all 250 450 700 = [4] &&
  -- a label for one of its axes is not as specific
  of (all ++ [label 0 250 41]) 250 1000 700 = [31, 4] && of (all ++ [together 33 [(0, 250), (1, 1000), (2, 700)]]) 250 1000 700 = [33] &&
  of (weights ++ [together 34 [(0, 250), (2, 700)], together 35 [(1, 1000), (2, 700)]]) 250 1000 700 = [34] &&
  -- a name for two axes stands where the first of them in the font's order would: with the orders 2, 1, 0 that of the weight and `TRM1` comes before that of `TRM2`, and with 0, 1, 2 that of `TRM1` before that of the two others
  (let ordered (orders : List Int) (labels : List (List Int)) : Option (List Nat) :=
    (ask [("STAT", stat axes labels orders)] fun f => f.styleName? [(.of "TRM1", 250 * 0x10000), (.of "TRM2", 1000 * 0x10000), (.of "wght", 700 * 0x10000)]).join.map (·.names)
   ordered [2, 1, 0] [label 1 1000 41, together 36 [(0, 250), (2, 700)]] = some [36, 41] && ordered [0, 1, 2] [label 0 250 42, together 37 [(1, 1000), (2, 700)]] = some [42, 37] && ordered [2, 1, 0] [label 0 250 42, label 1 1000 41, label 2 700 4] = some [4, 41, 42])

#guard names_of_several_axes

/-- `name` with these texts, each with its platform, its encoding, its language, its number and its bytes, and with tags of languages for version 1. -/
def texts (own : List (Int × Int × Int × Int × List UInt8)) (tags? : Option (List (List UInt8)) := none) : List UInt8 :=
  let all := own.map (·.2.2.2.2) ++ tags?.getD []
  let place (k : Nat) : Int := (((all.take k).map (·.length)).foldl (· + ·) 0 : Nat)
  let start := 6 + 12 * own.length + (tags?.elim 0 fun tags => 2 + 4 * tags.length)
  words [if tags?.isSome then 1 else 0, own.length, start] ++ words (own.zipIdx.flatMap fun ((platform, encoding, language, name, bytes), k) => [platform, encoding, language, name, (bytes.length : Int), place k]) ++
    (tags?.elim [] fun tags => words ((tags.length : Int) :: tags.zipIdx.flatMap fun (tag, k) => [(tag.length : Int), place (own.length + k)])) ++ all.flatten

/-- spec 064 FR1: the texts of a name, in every language that the font has them in (`name#name-records`): those of the Unicode platform and of Windows are in UTF-16 (`name#unicode-platform-platform-id--0/10`, `name#windows-encoding-ids/6`), but for the three encodings with code
pages (`name#windows-encoding-ids/5`), and a language from 0x8000 on has its tag in the table itself (`name#naming-table-version-1/10`). -/
def texts_of_a_name : Bool :=
  let bold := words [0x42, 0x6F, 0x6C, 0x64]
  let of (own : List UInt8) (name : Nat) := ask (plain.put "name" own) (·.texts name)
  of (texts [(0, 3, 0, 2, bold), (1, 0, 0, 2, [0x42, 0x43]), (3, 1, 0x409, 1, bold), (3, 1, 0x409, 2, words [0xD834, 0xDD1E, 0x42]), (3, 0, 0x407, 2, bold), (3, 2, 0x411, 2, bold), (3, 3, 0x804, 2, bold), (3, 4, 0x404, 2, bold), (3, 5, 0x412, 2, bold), (3, 10, 0x409, 2, [])]) 2 =
    some [⟨0, 0, none, "Bold"⟩, ⟨3, 0x409, none, "𝄞B"⟩, ⟨3, 0x407, none, "Bold"⟩, ⟨3, 0x411, none, "Bold"⟩, ⟨3, 0x409, none, ""⟩] &&
  of (texts [(0, 4, 0x8001, 7, bold), (3, 1, 0x8000, 7, bold), (3, 1, 0x8002, 7, bold)] (some [words [0x65, 0x6E], words [0x66, 0x72]])) 7 = some [⟨0, 0x8001, some "fr", "Bold"⟩, ⟨3, 0x8000, some "en", "Bold"⟩, ⟨3, 0x8002, none, "Bold"⟩] &&
  -- half of a pair alone, and an odd number of bytes, are no text
  of (texts [(3, 1, 0x409, 2, words [0xD834]), (3, 1, 0x409, 2, words [0xD834, 0x42]), (3, 1, 0x409, 2, words [0xDD1E, 0x42]), (3, 1, 0x409, 2, words [0x42, 0xDD1E]), (3, 1, 0x409, 2, [0, 0x42, 0])]) 2 = some [] && ask (plain.without "name") (·.texts 2) = some []

#guard texts_of_a_name

/-- spec 064 FR3: a font that varies has the default of its axes where nobody asks for another value, and no value beyond their ends; one that doesn't has what its only label says. -/
def places_of_styles : Bool :=
  let varying : Tables := (Rules.Test.varying.without "STAT")
  let labels : List (List Int) := [label 0 100 1, label 0 400 2, label 0 900 5]
  let of (user : List (String × Int)) : Option (List Nat) := (styled [("wght", 256)] labels user varying).join.map (·.names)
  of [] = some [2] && of [("wght", 1000)] = some [5] && of [("wght", 0)] = some [1] && namesOf [("wght", 256)] [label 0 700 4] [] = [4] && namesOf [("wght", 256)] labels [] = [2] &&
  -- a label about older fonts is none of the labels that count for that
  namesOf [("wght", 256)] [label 0 400 9 1, label 0 700 4] [] = [4]

#guard places_of_styles

/-! ## Languages -/

/-- spec 064 FR1: the tags of `meta` by the grammar of its page, which has BCP 47's subtags (`meta#scriptlangtag-values/6,20,24,36,37`), with their spaces (`meta#dlng-and-slng-design-and-supported-languages`). -/
def tags_of_languages : Bool :=
  Meta.tagsOf "Latn, sr-Cyrl,  en-Latn-IN" = [{ script? := some "Latn" }, { language? := some "sr", script? := some "Cyrl" }, { language? := some "en", script? := some "Latn", region? := some "IN" }] &&
  Meta.tagsOf "zh-yue-Hant, sgn-ase, es-419" = [{ language? := some "zh-yue", script? := some "Hant" }, { language? := some "sgn-ase" }, { language? := some "es", region? := some "419" }] &&
  Meta.tagsOf "sl-rozaj-biske, de-1996, en-x-a, en-a-bbb-x-c" =
    [{ language? := some "sl", others := ["rozaj", "biske"] }, { language? := some "de", others := ["1996"] }, { language? := some "en", others := ["x", "a"] }, { language? := some "en", others := ["a", "bbb", "x", "c"] }] &&
  -- capitals say nothing: this is Estonian in India, and not a region with a language
  Meta.tagsOf "ET-in, ZH-YUE-hANT" = [{ language? := some "ET", region? := some "in" }, { language? := some "ZH-YUE", script? := some "hANT" }] &&
  -- what is for private use has its places in the registry, each of them as a language, a script or a region alone, and behind `x` anything can stand
  Meta.tagsOf "qaa, qtz-Qabx-XZ, Qaaa, en-x-nobody" = [{ language? := some "qaa" }, { language? := some "qtz", script? := some "Qabx", region? := some "XZ" }, { script? := some "Qaaa" }, { language? := some "en", others := ["x", "nobody"] }] &&
  -- the same forms with subtags that are not registered: a language, a script, a region, a variant, and an extended language behind another one
  ["US-en", "quu-Latn", "qm", "Qaby", "Abcd", "en-Abcd", "en-XY1", "en-QL", "en-099", "de-1907", "sl-rozajx", "en-yyy", "zh-yue-cmn", "zh-cmn-yue-Hant", "zz"].all (fun tag => (Meta.ScriptLangTag.ofString? tag).isNone) &&
  -- what stands behind an extension or `x` has one to eight letters and digits all the same
  Meta.tagsOf "en-x-12345678" = [{ language? := some "en", others := ["x", "12345678"] }] && ["en-x-123456789", "en-x-a_b", "en-x-é", "en-x-a-", "en-a-bbb--ccc", "en-x--a"].all (fun tag => (Meta.ScriptLangTag.ofString? tag).isNone) &&
  -- none of these has the form, or says anything
  ["", "-Latn", "en--US", "en-", "Latn-Cyrl", "Zyyy", "en-Zinh", "zxxx", "ZZZZ", "en-a", "en-x", "en-a-b", "en-a-bbb-a-ccc", "sl-rozaj-Rozaj", "en-abc-def-ghi-jkl", "abcde-fgh", "overlongword", "en_US", "1", "x-a"].all
    fun tag => (Meta.ScriptLangTag.ofString? tag).isNone

#guard tags_of_languages

/-- `meta` with these texts under these tags. -/
def metadata (own : List (String × String)) : List UInt8 :=
  let bytes (s : String) : List UInt8 := s.toUTF8.data.toList
  let start := 16 + 12 * own.length
  let place (k : Nat) : Nat := start + ((own.take k).map fun (_, s) => (bytes s).length).foldl (· + ·) 0
  long 1 ++ long 0 ++ long 0 ++ long own.length ++ (own.zipIdx.flatMap fun ((tag, s), k) => long (Tag.of tag).code ++ long (place k) ++ long (bytes s).length) ++ own.flatMap fun (_, s) => bytes s

/-- spec 064 FR1: a font that only says for whom it was made says with that what it can write, and the other way round it says nothing (`meta#dlng-and-slng-design-and-supported-languages/24`). Of two records with one tag the first one counts (`meta#table-formats`). -/
def languages_of_a_font : Bool :=
  let of (own : List (String × String)) : Option (Option (List Nat) × Option (List Nat)) := ask [("meta", metadata own)] fun f => return let (a, b) := ← f.languages; (a.map fun l => [l.length], b.map fun l => [l.length])
  of [("dlng", "Latn, Grek")] = some (some [2], some [2]) && of [("slng", "Latn")] = some (none, some [1]) && Meta.languages [(.of "dlng", "Latn")] "appl" = none && of [("dlng", "Latn"), ("slng", "Latn, Grek, Cyrl"), ("slng", "Arab")] = some (some [1], some [3]) && of [] = some (none, none)

/-- spec 064 FR1, FR10: what stands under other tags need be no text, and wherever it is said to stand, nothing is read there. -/
def other_metadata : Bool :=
  let entry (tag : String) (place size : Nat) : List UInt8 := long (Tag.of tag).code ++ long place ++ long size
  let of (first : List UInt8) := ask [("meta", long 1 ++ long 0 ++ long 0 ++ long 2 ++ first ++ entry "dlng" 40 4 ++ [0x4C, 0x61, 0x74, 0x6E, 0xFF])] fun f => return ((← f.languages).1.map (·.map (·.script?)))
  of (entry "ABCD" 44 1) = some (some [some "Latn"]) && of (entry "ABCD" 9000 1) = some (some [some "Latn"]) && of (entry "slng" 9000 1) = none && of (entry "dlng" 44 1) = some (some [some "Latn"])

#guard languages_of_a_font
#guard other_metadata

/-! ## Ideographs -/

/-- `BASE` with a script whose baselines are these on the two axes, each with its tag and its place. -/
def baselines (horizontal vertical : List (String × Int)) (script : String := "hani") : List UInt8 :=
  let axis (own : List (String × Int)) : List UInt8 :=
    let n := own.length
    let tags := words [n] ++ own.flatMap fun (tag, _) => long (Tag.of tag).code
    let values := words ([0, (n : Int)] ++ (List.range n).map fun (k : Nat) => ((4 + 2 * n + 4 * k : Nat) : Int)) ++ own.flatMap fun (_, at_) => words [1, at_]
    words [4, 4 + tags.length] ++ tags ++ words [1] ++ long (Tag.of script).code ++ words [8] ++ words [6, 0, 0] ++ values
  let (a, b) := (if horizontal.isEmpty then [] else axis horizontal, if vertical.isEmpty then [] else axis vertical)
  words [1, 0, if horizontal.isEmpty then 0 else 8, if vertical.isEmpty then 0 else 8 + a.length] ++ a ++ b

/-- The boxes of a font: the em box, its middle, and the one of the ink, each as left, right, bottom and top. -/
def boxes (base : List UInt8) (others : Tables := []) (without : List String := []) : Option (Option (List Rat × (Int × Int) × Option (List Rat) × Bool)) :=
  let sides (b : Base.EmBox) : List Rat := [b.left, b.right, b.bottom, b.top]
  ask (((others ++ plain.filter fun t => (others.lookup t.1).isNone).filter fun t => !without.contains t.1) ++ (if base.isEmpty then [] else [("BASE", base)]))
    fun f => return (← f.ideographs?).map fun i => (sides i.em, i.center, i.face?.map sides, i.hasWrongEdge)

/-- spec 064 FR14: the box around ideographs, by the font that the page describes (`baselinetags#example`): 120 units below the baseline, and an em from there on if nothing else is said (`baselinetags#ideographic-em-box`). Its middle is rounded towards 0
(`baselinetags#ideographic-em-box/24`). -/
def boxes_of_ideographs : Bool :=
  let square : List Rat := [0, 1000, -120, 880]
  (boxes (baselines [("ideo", -120), ("idtp", 880)] [])).join.map (·.1) = some square && (boxes (baselines [("ideo", -120)] [])).join = some (square, (500, 380), none, false) &&
  (boxes (baselines [("ideo", -121), ("idtp", 880)] [("ideo", 0), ("idtp", 1001)])).join = some ([0, 1001, -121, 880], (500, 379), none, false) &&
  (boxes (baselines [("ideo", -881), ("idtp", 880)] [])).join.map (·.2.1) = some (500, 0) && (boxes (baselines [("ideo", -120)] [("ideo", 7)])).join.map (·.2.2.2) = some true &&
  -- a Latin font has none, and its own baselines are not those of ideographs
  (boxes []).any (·.isNone) && (boxes (baselines [("ideo", -120)] [] "latn")).any (·.isNone)

#guard boxes_of_ideographs

/-- spec 064 FR14: a font of East Asia without `ideo` has the typographic ascender and descender of `OS/2` (`os2#stypoascender/13`, `os2#stypodescender/13`, `recom#opentype-cjk-font-guidelines`), and its width is an em, whatever its vertical axis says. What kind of font it is `meta` says, and without that the
blocks or the code pages of `OS/2` (`baselinetags#ideographic-em-box`). -/
def fonts_of_east_asia : Bool :=
  let typo : List Rat := [0, 1000, -200, 800]
  let japanese := metadata [("dlng", "Jpan")]
  (boxes [] [("meta", japanese)]).join.map (·.1) = some typo && (boxes (baselines [("romn", 0)] [("idtp", 1100)]) [("meta", japanese)]).join.map (·.1) = some typo &&
  (boxes [] [("meta", metadata [("dlng", "zh-yue")])]).join.map (·.1) = some typo && (boxes [] [("meta", metadata [("dlng", "en-Latn")])]).any (·.isNone) &&
  -- what it can write beside that is not what it is made for
  (boxes [] [("meta", metadata [("dlng", "Latn"), ("slng", "Hani")])]).any (·.isNone) &&
  -- the bits of `OS/2` are in four fields and in two: 59 in the second one of the first four, 17 in the first one of the others, and 21 there as well
  (let of (ranges pages : List Nat) : Option (List Rat) := (boxes [] [("OS/2", os2.take 42 ++ ranges.flatMap long ++ (os2.drop 58).take 20 ++ pages.flatMap long ++ os2.drop 86)]).join.map (·.1)
   of [0, 2 ^ 27, 0, 0] [0, 0] = some typo && of [0, 0, 0, 0] [2 ^ 17, 0] = some typo && of [2 ^ 27, 0, 0, 0] [0, 0] = none && of [0, 0, 2 ^ 27, 0] [0, 2 ^ 17] = none && of [2 ^ 28, 0, 0, 0] [0, 0] = some typo) &&
  Base.isEastAsian none (· = 59) (fun _ => false) && Base.isEastAsian none (fun _ => false) (· = 17) && !Base.isEastAsian none (fun _ => false) (fun _ => false) && !Base.isEastAsian none (· = 48) (· = 16) &&
  !Base.isEastAsian (some [{ script? := some "Latn" }]) (· = 59) (· = 17) && ["ja", "JA", "ko", "zh", "yue", "zh-cmn"].all (fun l => Base.isEastAsian (some [{ language? := some l }]) (fun _ => false) (fun _ => false)) &&
  ["en", "vi", "sgn-ase"].all (fun l => !Base.isEastAsian (some [{ language? := some l }]) (fun _ => true) (fun _ => true)) && !Base.isEastAsian (some [{ language? := some "ja", script? := some "Latn" }]) (fun _ => true) (fun _ => true)

/-- spec 064 FR3: at an instance the typographic ascender and descender are others (`mvar#value-tags`), by 10 at the end of this font's axis; the tags for Windows' metrics say nothing of them. Its vertical axis has an `ideo` that is not 0, which is no matter to a font whose box doesn't come from `BASE`. -/
def boxes_of_an_instance : Bool :=
  let of (tags : List String) (place : Int) : Option (Rat × Rat × Bool) := (ask (((varying.put "MVAR" (mvar tags)).put "meta" (metadata [("dlng", "Jpan")])).put "BASE" (baselines [("romn", 0)] [("ideo", 7)])) (·.ideographs? #[place])).join.map fun i => (i.em.bottom, i.em.top, i.hasWrongEdge)
  of ["hasc", "hdsc"] 0 = some (-200, 800, false) && of ["hasc", "hdsc"] 0x4000 = some (-190, 810, false) && of ["hasc"] 0x2000 = some (-200, 805, false) && of ["hcla", "hcld"] 0x4000 = some (-200, 800, false)

#guard fonts_of_east_asia
#guard boxes_of_an_instance

/-- spec 064 FR14: the box of the ink by `icfb` and `icft` (`baselinetags#ideographic-character-face/18`), in the order of the page: the upper and the left edge come from the margin at the bottom, and the right one from the left one. -/
def boxes_of_ink : Bool :=
  let ink (horizontal vertical : List (String × Int)) : Option (List Rat) := (boxes (baselines ([("icfb", -76)] ++ horizontal ++ [("ideo", -120)]) vertical)).join.bind (·.2.2.1)
  -- the page's own example, two weights of one family (`baselinetags#example-1`)
  (boxes (baselines [("icfb", -79), ("ideo", -120)] [])).join.bind (·.2.2.1) = some [41, 959, -79, 839] && (boxes (baselines [("icfb", -94), ("ideo", -120)] [])).join.bind (·.2.2.1) = some [26, 974, -94, 854] &&
  ink [] [] = some [44, 956, -76, 836] && ink [("icft", 830)] [] = some [44, 956, -76, 830] && ink [] [("icfb", 30)] = some [30, 970, -76, 836] && ink [] [("icfb", 30), ("icft", 960)] = some [30, 960, -76, 836] &&
  ink [] [("icft", 960)] = some [44, 960, -76, 836] && (boxes (baselines [("icft", 830), ("ideo", -120)] [("icfb", 30)])).join.map (·.2.2.1) = some none

#guard boxes_of_ink

/-! ## Sizes -/

/-- `VDMX` with a group for each ratio, each with its heights in pixels, and the highest and the lowest pixel at each. -/
def heights (groups : List (List UInt8 × List (Int × Int × Int))) : List UInt8 :=
  let n := groups.length
  let data := groups.map fun (_, own) => words [own.length] ++ [UInt8.ofNat ((own.headD (0, 0, 0)).1.toNat), UInt8.ofNat ((own.getLastD (0, 0, 0)).1.toNat)] ++ own.flatMap fun (height, top, bottom) => words [height, top, bottom]
  let place (k : Nat) : Int := ((6 + 6 * n + ((data.take k).map (·.length)).foldl (· + ·) 0 : Nat) : Int)
  words [1, n, n] ++ groups.flatMap (·.1) ++ words ((List.range n).map place) ++ data.flatten

/-- spec 064 FR14: how far glyphs reach by `VDMX` (`vdmx#`). The first group counts whose ratio has that of the device: one from 1:1 to 2:1 here, which has 2:2 as well, one for 4:3, and the last one for all others. A height without a record is one where they are in proportion. -/
def heights_of_a_size : Bool :=
  let table := heights [([1, 2, 1, 2], [(10, 11, -3), (11, 12, -3)]), ([1, 4, 3, 3], [(10, 21, -4)]), ([1, 0, 0, 0], [(10, 31, -5)])]
  let of (x y height : Nat) : Option (Option (Int × Int)) := ask (plain ++ [("VDMX", table)]) (·.heightsAt? x y height)
  of 1 1 10 = some (some (11, -3)) && of 2 1 10 = some (some (11, -3)) && of 2 2 11 = some (some (12, -3)) && of 300 150 10 = some (some (11, -3)) && of 4 3 10 = some (some (11, -3)) && of 1 2 10 = some (some (31, -5)) &&
  of 3 1 10 = some (some (31, -5)) && of 1 1 12 = some none && ask plain (·.heightsAt? 1 1 10) = some none &&
  -- the same without the first group
  ask (plain ++ [("VDMX", heights [([1, 4, 3, 3], [(10, 21, -4)])])]) (·.heightsAt? 4 3 10) = some (some (21, -4)) && ask (plain ++ [("VDMX", heights [([1, 4, 3, 3], [(10, 21, -4)])])]) (·.heightsAt? 1 1 10) = some none

#guard heights_of_a_size

/-- spec 064 FR4: what `gasp` wants at a size, by the page's own sample (`gasp#sample-gasp-table`): smoothed without instructions up to 8 pixels, instructions alone up to 16, both up to 19, and above that both with smoothing along the line as well (`gasp#gasp-table-formats`,
`tt_instructing_glyphs#managing-anti-aliasing`). The last range has no end, whatever its number is, and version 0 has nothing for ClearType. -/
def wishes_at_a_size : Bool :=
  let of (version : Int) (ranges : List Int) (ppem : Nat) : Option (List Bool) := (ask (plain.put "gasp" (gasp version ranges)) (·.wantedAt? ppem)).join.map fun w => [w.isFitted, w.isSmoothed, w.isFittedForClearType, w.isSmoothedForClearType]
  let sample (last : Int) : List Int := [8, 0xA, 16, 5, 19, 7, last, 0xF]
  ([1, 8, 9, 16, 17, 19, 20, 65535].map (of 1 (sample 0xFFFF))) =
    [some [false, true, false, true], some [false, true, false, true], some [true, false, true, false], some [true, false, true, false], some [true, true, true, false], some [true, true, true, false], some [true, true, true, true], some [true, true, true, true]] &&
  of 1 (sample 40) 41 = some [true, true, true, true] && of 1 [8, 3] 9 = some [true, true, false, false] && of 0 (sample 0xFFFF) 20 = some [true, true, false, false] && of 1 [] 9 = none && ask (plain.without "gasp") (·.wantedAt? 9) = some none

#guard wishes_at_a_size

/-- spec 064 FR3: at an instance the ends of these ranges are others, by `gsp0` of `MVAR`, but for the last one (`gasp#gasp-table-and-opentype-font-variations`). The store of this font adds 10 at the end of its axis. -/
def wishes_of_an_instance : Bool :=
  let of (place : Int) (tags : List String) (ppem : Nat) : Option (Bool × Bool) := (ask (varying.put "MVAR" (mvar tags)) fun f => f.wantedAt? ppem #[place]).join.map fun w => (w.isFitted, w.isSmoothed)
  let (small, large) : Option (Bool × Bool) × Option (Bool × Bool) := (some (false, true), some (true, true))
  of 0 ["gsp0"] 8 = small && of 0 ["gsp0"] 9 = large && of 0x4000 ["gsp0"] 18 = small && of 0x4000 ["gsp0"] 19 = large && of 0x2000 ["gsp0"] 13 = small && of 0x2000 ["gsp0"] 14 = large && of 0x4000 ["hasc"] 9 = large

#guard wishes_of_an_instance

/-! ## Pictures -/

/-- `sbix` with these strikes: each with its size, its density, and for each of three glyphs a picture with its place, its form and its bytes, or nothing. -/
def pictures (strikes : List (Int × Int × List (Option (Int × Int × String × List UInt8)))) (flags : Int := 1) : List UInt8 :=
  let strike (own : Int × Int × List (Option (Int × Int × String × List UInt8))) : List UInt8 :=
    let data := own.2.2.map fun
      | some (x, y, form, bytes) => words [x, y] ++ long (Tag.of form).code ++ bytes
      | none => []
    let place (k : Nat) : Nat := 4 + 4 * (data.length + 1) + ((data.take k).map (·.length)).foldl (· + ·) 0
    words [own.1, own.2.1] ++ ((List.range (data.length + 1)).flatMap fun k => long (place k)) ++ data.flatten
  let all := strikes.map strike
  let place (k : Nat) : Nat := 8 + 4 * all.length + ((all.take k).map (·.length)).foldl (· + ·) 0
  words [1, flags] ++ long all.length ++ ((List.range all.length).flatMap fun k => long (place k)) ++ all.flatten

/-- A picture that is asked for: its form, its bytes, its strike, its place, and whether the outline is drawn. -/
def picture (table : List UInt8) (glyph ppem ppi : Nat) : Option (Option (String × List UInt8 × Nat × (Rat × Rat) × Bool)) :=
  ask (plain ++ [("sbix", table)]) fun f => return (← f.pictureOf? glyph ppem ppi).map fun p => (p.form.toString, p.data.toByteArray.data.toList, p.ppem, p.place, p.hasOutline)

/-- spec 064 FR5: which strike a picture comes from (`sbix#strikes/11`): of those that have the glyph the smallest that is as large as it is asked for, or else the largest, and at one size the one whose density is nearest. Glyph 0 of this font has an outline and glyph 1 has none. -/
def strikes_of_pictures : Bool :=
  let own (n : UInt8) : Option (Int × Int × String × List UInt8) := some (0, 0, "png ", [n])
  let table := pictures [(20, 72, [own 1, own 2, none]), (40, 72, [own 3, none, none]), (40, 144, [own 4, none, none]), (80, 72, [own 5, own 6, none])]
  let of (glyph ppem ppi : Nat) : Option (List UInt8 × Nat) := (picture table glyph ppem ppi).join.map fun p => (p.2.1, p.2.2.1)
  of 0 20 72 = some ([1], 20) && of 0 21 72 = some ([3], 40) && of 0 40 144 = some ([4], 40) && of 0 40 300 = some ([4], 40) && of 0 40 1 = some ([3], 40) && of 0 81 72 = some ([5], 80) && of 1 21 72 = some ([6], 80) && of 1 1 72 = some ([2], 20) && of 2 20 72 = none

#guard strikes_of_pictures

/-- spec 064 FR5: where a picture is (`sbix#glyph-data`): beside the lower left corner of the outline if the glyph has one, and beside its origin else; and whether the outline is drawn as well, which bit 1 says (`sbix#header`). The outline of glyph 0 begins at (0, 0), and that of glyph 2 at
(100, 0). -/
def places_of_pictures : Bool :=
  let all (flags : Int) := pictures [(20, 72, [some (30, -40, "png ", [1]), some (30, -40, "jpg ", [2]), some (30, -40, "tiff", [3])])] flags
  let of (glyph : Nat) (flags : Int) := (picture (all flags) glyph 20 72).join.map fun p => (p.1, p.2.2.2)
  of 0 1 = some ("png ", (30, -40), false) && of 1 1 = some ("jpg ", (30, -40), false) && of 2 1 = some ("tiff", (130, -40), false) && of 0 3 = some ("png ", (30, -40), true) && of 1 3 = some ("jpg ", (30, -40), false)

/-- spec 064 FR5, FR10: the corner is that of the whole outline, wherever that begins, here at (500, 0), and the offsets of a strike are in order. -/
def corners_of_pictures : Bool :=
  let turned : List UInt8 := words [1, 0, 0, 500, 700, 3, 0] ++ [1, 1, 1, 1] ++ words [500, 0, -500, 0, 700, 0, -700, 0] ++ [0, 0]
  let font (glyph table : List UInt8) : Tables := ((plain.filter fun t => !["glyf", "loca"].contains t.1) ++ (outlines [glyph, [], moved 0]).filter fun t => ["glyf", "loca"].contains t.1) ++ [("sbix", table)]
  let table := pictures [(20, 72, [some (30, -40, "png ", [1]), none, none])]
  let wrong := table.take 16 ++ long 40 ++ long 20 ++ table.drop 24
  (ask (font turned table) (·.pictureOf? 0 20 72)).join.map (·.place) = some (30, -40) && (ask (font turned wrong) (·.pictureOf? 0 20 72)).isNone && (ask (font turned table) (·.pictureOf? 1 20 72)).any (·.isNone)

#guard places_of_pictures
#guard corners_of_pictures

/-- spec 064 FR5, FR10: `dupe` stands for the picture of another glyph (`sbix#glyph-data/11`), also by way of a third one, which is put where that one's numbers say. Glyphs that lead around in a circle have none, and a picture that is broken is no matter to another glyph. -/
def pictures_of_other_glyphs : Bool :=
  let dupe (glyph : UInt8) : Option (Int × Int × String × List UInt8) := some (7, 7, "dupe", [0, glyph])
  let of (own : List (Option (Int × Int × String × List UInt8))) (glyph : Nat) := (picture (pictures [(20, 72, own)]) glyph 20 72).map (·.map fun p => (p.2.1, p.2.2.2.1))
  of [some (1, 2, "png ", [9]), dupe 0, dupe 1] 1 = some (some ([9], (1, 2))) && of [some (1, 2, "png ", [9]), dupe 0, dupe 1] 2 = some (some ([9], (101, 2))) &&
  of [dupe 1, dupe 0, none] 0 = some none && of [dupe 2, none, none] 0 = some none && of [some (1, 2, "png ", [9]), some (0, 0, "dupe", []), none] 0 = some (some ([9], (1, 2))) && of [some (1, 2, "png ", [9]), some (0, 0, "dupe", []), none] 1 = none

#guard pictures_of_other_glyphs

/-! ## Bitmaps -/

/-- A range of glyphs in a strike: the format of its index and that of its images, the images, and for the indexes 2 and 5, whose images have one size, the metrics of all of them. The indexes 4 and 5 have the numbers of their glyphs. -/
structure Range where
  first : Nat
  last : Nat
  index : Nat
  image : Nat
  images : List (List UInt8)
  metrics : List UInt8 := []
  glyphs : List Nat := []

/-- A strike: its size, its bits for a pixel, its flags and its ranges. -/
structure Strike where
  ppemX : Nat := 10
  ppemY : Nat := 10
  bits : Nat := 1
  flags : Nat := 1
  ranges : List Range

/-- `EBLC` and `EBDT`, or `CBLC` and `CBDT`, with these strikes. -/
def bitmaps (strikes : List Strike) (isColor : Bool := false) : Tables := Id.run do
  let version := if isColor then 3 else 2
  let mut data : List UInt8 := words [version, 0]
  let mut heads : List UInt8 := []
  let mut lists : List UInt8 := []
  for s in strikes do
    let mut records : List UInt8 := []
    let mut subtables : List UInt8 := []
    for r in s.ranges do
      let places := (List.range (r.images.length + 1)).map fun k => ((r.images.take k).map (·.length)).foldl (· + ·) 0
      let size := ((r.images.head?).map (·.length)).getD 0
      let body := match r.index with
        | 1 => places.flatMap long
        | 2 => long size ++ r.metrics
        | 3 => words (places.map fun (n : Nat) => (n : Int))
        | 4 => long r.images.length ++ (places.zipIdx.flatMap fun (place, k) => words [(r.glyphs.getD k 0 : Nat), place])
        | _ => long size ++ r.metrics ++ long r.glyphs.length ++ words (r.glyphs.map fun (n : Nat) => (n : Int))
      records := records ++ words [r.first, r.last] ++ long (8 * s.ranges.length + subtables.length)
      subtables := subtables ++ words [r.index, r.image] ++ long data.length ++ body
      data := data ++ r.images.flatten
    let first := (s.ranges.head?.map (·.first)).getD 0
    let last := (s.ranges.getLast?.map (·.last)).getD 0
    heads := heads ++ long (8 + 48 * strikes.length + lists.length) ++ long (records.length + subtables.length) ++ long s.ranges.length ++ long 0 ++ List.replicate 24 0 ++ words [first, last] ++ [.ofNat s.ppemX, .ofNat s.ppemY, .ofNat s.bits, .ofNat s.flags]
    lists := lists ++ records ++ subtables
  let (b, c) := if isColor then ("CBDT", "CBLC") else ("EBDT", "EBLC")
  return [(b, data), (c, words [version, 0] ++ long strikes.length ++ heads ++ lists)]

/-- `EBSC` with a size that is made from another one. -/
def made (x y fromX fromY : UInt8) : Tables := [("EBSC", words [2, 0] ++ long 1 ++ List.replicate 24 0 ++ [x, y, fromX, fromY])]

/-- The metrics of an image, small and big ones: its height and its width come first, then the bearings and the advance. -/
def small (height width : Nat) (x y : Int) (advance : Nat) : List UInt8 := [height, width, (x % 256).toNat, (y % 256).toNat, advance].map .ofNat
def big (height width : Nat) (x y : Int) (advance : Nat) (x' y' : Int) (advance' : Nat) : List UInt8 := small height width x y advance ++ [(x' % 256).toNat, (y' % 256).toNat, advance'].map .ofNat

/-- What a font has for a glyph at a size: the size of its images, its width and height, where it is and how far the pen goes on, and its pixels. -/
def bitmap (tables : Tables) (glyph ppem : Nat) (isVertical isColor : Bool := false) : Option (Option ((Nat × Nat) × (Nat × Nat) × Option (Int × Int × Nat) × List Nat)) :=
  ask (plain.put "maxp" (longMaxp 3) ++ tables) fun f => return (← f.bitmapOf? isColor glyph ppem ppem isVertical).map fun p => (p.ppem, (p.width, p.height), p.place?.map fun q => (q.left, q.top, q.advance), p.pixels.toList)

/-- spec 064 FR21: the five formats of an index, and images whose metrics stand beside them or in the index (`eblc#indexsubtable-formats/12,15,19`): three by two pixels, each row with a new byte in the formats 1 and 6, and one behind the other in 2, 5 and 7
(`ebdt#format-1-small-metrics-byte-aligned-data`, `ebdt#format-2-small-metrics-bit-aligned-data`). All of them show `101` over `011`. -/
def formats_of_bitmaps : Bool :=
  let metrics := small 2 3 (-1) 4 5
  let both := big 2 3 (-1) 4 5 6 (-7) 8
  let shows (index image : Nat) (bytes common : List UInt8) (glyphs : List Nat := []) (count : Nat := 2) : Bool :=
    let tables := bitmaps [{ ranges := [{ first := 1, last := 2, index, image, images := List.replicate count bytes, metrics := common, glyphs }] }]
    bitmap tables 2 10 == some (some ((10, 10), (3, 2), some ((-1 : Int), (4 : Int), 5), [1, 0, 1, 0, 1, 1])) && (bitmap tables 0 10).any (·.isNone)
  shows 1 1 (metrics ++ [0xA0, 0x60]) [] && shows 3 2 (metrics ++ [0xAC]) [] && shows 1 6 (both ++ [0xA0, 0x60]) [] && shows 3 7 (both ++ [0xAC]) [] && shows 2 5 [0xAC] both && shows 4 1 (metrics ++ [0xA0, 0x60]) [] [1, 2] &&
  shows 5 5 [0xAC] both [1, 2] && shows 4 2 (metrics ++ [0xAC]) [] [2] 1 && shows 5 5 [0xAC] both [2] 1 &&
  -- a glyph that a sparse index leaves out, and one whose two offsets are the same, have no image
  (bitmap (bitmaps [{ ranges := [{ first := 1, last := 2, index := 4, image := 2, images := [metrics ++ [0xAC]], glyphs := [2] }] }]) 1 10).any (·.isNone) &&
  (bitmap (bitmaps [{ ranges := [{ first := 1, last := 2, index := 1, image := 2, images := [[], metrics ++ [0xAC]] }] }]) 1 10).any (·.isNone) &&
  -- the last pair of index 4 is where the images end, and its number is no glyph's
  (bitmap (bitmaps [{ ranges := [{ first := 0, last := 2, index := 4, image := 2, images := [metrics ++ [0xAC]], glyphs := [2, 1] }] }]) 1 10).any (·.isNone) &&
  -- where two ranges overlap the first one counts, also if it leaves the glyph out
  (bitmap (bitmaps [{ ranges := [{ first := 1, last := 2, index := 4, image := 2, images := [metrics ++ [0xAC]], glyphs := [2] }, { first := 1, last := 1, index := 1, image := 2, images := [metrics ++ [0xFC]] }] }]) 1 10).any (·.isNone)

#guard formats_of_bitmaps

/-- spec 064 FR21: the bits of a pixel stand together, and the first one is the highest (`ebdt#glyph-bitmap-data-formats`): two pixels over two others with 2, 4 and 8 bits, in rows that begin with a new byte and in rows that don't. -/
def bits_of_pixels : Bool :=
  let of (bits image : Nat) (bytes : List UInt8) : Option (List Nat) := (bitmap (bitmaps [{ bits, ranges := [{ first := 1, last := 1, index := 1, image, images := [small 2 2 0 0 3 ++ bytes] }] }]) 1 10).join.map (·.2.2.2)
  of 2 1 [0x60, 0xB0] = some [1, 2, 2, 3] && of 2 2 [0x6B] = some [1, 2, 2, 3] && of 4 1 [0x1F, 0xE2] = some [1, 15, 14, 2] && of 8 2 [1, 200, 3, 255] = some [1, 200, 3, 255]

#guard bits_of_pixels

/-- spec 064 FR21: small metrics are for one direction of text, which the flags of the strike say, and for text that goes down their first bearing is that of the upper edge; big ones are for both (`eblc#table-structure`, `ebdt#table-structure`). A glyph has its pixels also where nothing
says their place. -/
def directions_of_bitmaps : Bool :=
  let of (flags image : Nat) (metrics : List UInt8) (isVertical : Bool) : Option (Option (Int × Int × Nat) × Nat) :=
    (bitmap (bitmaps [{ flags, ranges := [{ first := 1, last := 1, index := 1, image, images := [metrics ++ [0xAC]] }] }]) 1 10 isVertical).join.map fun p => (p.2.2.1, p.2.2.2.length)
  let metrics := small 2 3 (-1) 4 5
  let both := big 2 3 (-1) 4 5 6 (-7) 8
  of 1 2 metrics false = some (some (-1, 4, 5), 6) && of 1 2 metrics true = some (none, 6) && of 2 2 metrics true = some (some (4, -1, 5), 6) && of 2 2 metrics false = some (none, 6) &&
  of 3 2 metrics false = some (some (-1, 4, 5), 6) && of 0 2 metrics false = some (some (-1, 4, 5), 6) && of 1 7 both false = some (some (-1, 4, 5), 6) && of 1 7 both true = some (some (6, -7, 8), 6) && of 2 7 both false = some (some (-1, 4, 5), 6)

#guard directions_of_bitmaps

/-- spec 064 FR21, FR10: a glyph that is put together from others (`ebdt#table-structure`): each has its upper left corner at its offsets, also left of the glyph and above it, and what is black in one of them is black. Components can have components, and glyphs that have each other end at a
limit. -/
def bitmaps_of_components : Bool :=
  let dot := small 1 2 0 0 3 ++ [0xC0]
  let put (image : Nat) (metrics : List UInt8) (components : List (Nat × Int × Int)) : List UInt8 := metrics ++ (if image = 8 then [0] else []) ++ words [components.length] ++ components.flatMap fun (glyph, x, y) => words [glyph] ++ [.ofNat (x % 256).toNat, .ofNat (y % 256).toNat]
  let font (second third : List UInt8) (image : Nat := 8) := bitmaps [{ ranges := [{ first := 0, last := 0, index := 1, image := 2, images := [dot] }, { first := 1, last := 2, index := 1, image, images := [second, third] }] }]
  let metrics := small 2 3 (-1) 4 5
  let of (tables : Tables) (glyph : Nat) : Option (List Nat) := (bitmap tables glyph 10).join.map (·.2.2.2)
  let two := put 8 metrics [(0, 0, 0), (0, 1, 1)]
  of (font two (put 8 metrics [(1, 1, 0), (0, 0, 0)])) 1 = some [1, 1, 0, 0, 1, 1] && of (font two (put 8 metrics [(1, 1, 0), (0, 0, 0)])) 2 = some [1, 1, 1, 0, 0, 1] && of (font (put 8 metrics [(0, -1, 0), (0, 2, 1), (0, 0, -1)]) []) 1 = some [1, 0, 0, 0, 0, 1] &&
  (bitmap (font (put 9 (big 2 3 (-1) 4 5 6 (-7) 8) [(0, 1, 1)]) [] 9) 1 10 true).join.map (·.2.2) = some (some (6, -7, 8), [0, 0, 0, 0, 1, 1]) &&
  (let why (tables : Tables) (isColor : Bool := false) : Option (Option Fault) := ask (plain ++ tables) fun f => match f.bitmapOf? isColor 1 10 10 with | .error why => return some why | .ok _ => return none
   why (font (put 8 metrics [(2, 0, 0)]) (put 8 metrics [(1, 0, 0)])) = some (some (.limit "components of a bitmap")) && why (font (put 8 metrics [(9, 0, 0)]) []) = some (some (.broken "a component of a bitmap that is not there")) &&
   why (bitmaps [{ bits := 32, ranges := [{ first := 0, last := 0, index := 1, image := 17, images := [small 1 1 0 0 3 ++ long 1 ++ [7]] }, { first := 1, last := 1, index := 1, image := 8, images := [put 8 metrics [(0, 0, 0)]] }] }] true) true =
     some (some (.broken "a component of a bitmap that is a PNG"))) &&
  -- grays over each other: the darker one stays, whichever comes first
  (let grays (order : List Nat) := bitmaps [{ bits := 8, ranges := [{ first := 0, last := 1, index := 1, image := 1, images := [small 1 1 0 0 3 ++ [200], small 1 1 0 0 3 ++ [90]] }, { first := 2, last := 2, index := 1, image := 8, images := [put 8 (small 1 1 0 0 3) (order.map fun k => (k, 0, 0))] }] }]
   of (grays [0, 1]) 2 = some [200] && of (grays [1, 0]) 2 = some [200]) &&
  -- and colors: a red of half the strength over blue leaves half of that, rounded to the nearest: 200 * 127 / 255 is 99.6
  (let colors (blue : UInt8) := bitmaps [{ bits := 32, ranges := [{ first := 0, last := 1, index := 1, image := 1, images := [small 1 1 0 0 3 ++ [blue, 0, 0, 0xFF], small 1 1 0 0 3 ++ [0, 0, 0x80, 0x80]] }, { first := 2, last := 2, index := 1, image := 8, images := [put 8 (small 1 1 0 0 3) [(0, 0, 0), (1, 0, 0)]] }] }] true
   let of (blue : UInt8) := (bitmap (colors blue) 2 10 (isColor := true)).join.map (·.2.2.2)
   of 0xFF = some [0x80007FFF] && of 200 = some [0x800064FF]) &&
  -- a dot of two pixels over the right edge of a glyph: the second one is not in the next row
  of (font (put 8 metrics [(0, 2, 0)]) []) 1 = some [0, 0, 1, 0, 0, 0] &&
  -- and what is right of a component is not what its next row begins with
  (let square := small 2 2 0 0 3 ++ [0xA0]
   let tables := bitmaps [{ ranges := [{ first := 0, last := 0, index := 1, image := 2, images := [square] }, { first := 1, last := 1, index := 1, image := 8, images := [put 8 (small 2 4 0 0 5) [(0, 0, 0)]] }] }]
   of tables 1 = some [1, 0, 0, 0, 1, 0, 0, 0])

#guard bitmaps_of_components

/-- spec 064 FR21: plain bitmaps are for the sizes that the font has them for, and a glyph is drawn from its outline at any other one; `EBSC` makes a size from the images of another one, whose metrics are in proportion then and rounded to whole pixels (`ebsc#formats`), and a size of its own
counts before that. Of two strikes the one counts that has the glyph. -/
def sizes_of_bitmaps : Bool :=
  let strike (ppem : Nat) (glyph : Nat) (byte : UInt8) : Strike := { ppemX := ppem, ppemY := ppem, ranges := [{ first := glyph, last := glyph, index := 1, image := 2, images := [small 1 2 (-3) 5 7 ++ [byte]] }] }
  let tables := bitmaps [strike 10 1 0xC0, strike 10 2 0x40, strike 12 1 0x80]
  let of (tables : Tables) (glyph ppem : Nat) := (bitmap tables glyph ppem).map (·.map fun p => (p.1.1, p.2.2.1, p.2.2.2))
  of tables 1 10 == some (some (10, some (-3, 5, 7), [1, 1])) && of tables 2 10 == some (some (10, some (-3, 5, 7), [0, 1])) && of tables 1 12 == some (some (12, some (-3, 5, 7), [1, 0])) && (of tables 1 11).any (·.isNone) && (of tables 2 12).any (·.isNone) &&
  of (tables ++ made 15 15 10 10) 1 15 == some (some (10, some (-4, 8, 11), [1, 1])) && of (tables ++ made 12 12 10 10) 1 12 == some (some (12, some (-3, 5, 7), [1, 0])) && (of (tables ++ made 15 15 9 9) 1 15).any (·.isNone) && (of (tables ++ made 15 15 10 10) 1 16).any (·.isNone) && (of (tables ++ made 15 16 10 10) 1 15).any (·.isNone) &&
  -- across and up have proportions of their own, and the advance goes with the direction of the text: 7 pixels of 10 are 14 of 20 and 11 of 15
  (let font (flags : Nat) := plain ++ bitmaps [{ flags, ranges := [{ first := 1, last := 1, index := 1, image := 2, images := [small 1 2 (-3) 5 7 ++ [0xC0]] }] }] ++ made 20 15 10 10
   let of (flags : Nat) (isVertical : Bool) := (ask (font flags) (·.bitmapOf? false 1 20 15 isVertical)).join.map (·.place?)
   of 1 false = some (some ⟨-6, 8, 14⟩) && of 2 true = some (some ⟨10, -4, 11⟩))

#guard sizes_of_bitmaps

/-- spec 064 FR5: color bitmaps have 32 bits for a pixel in the order blue, green, red and alpha, multiplied by alpha: "full-green with half translucency" is `00 80 00 80` (`cbdt#uncompressed-color-bitmaps`). They are scaled, and the smallest strike that is larger is the one for that, or else the
largest (`cbdt#scaling-behavior/3`). A file in PNG comes as it is, in three formats (`cbdt#compressed-color-bitmaps`). -/
def color_bitmaps : Bool :=
  let strike (ppem : Nat) (bytes : List UInt8) (image : Nat := 1) : Strike := { ppemX := ppem, ppemY := ppem, bits := 32, ranges := [{ first := 1, last := 1, index := 1, image, images := [small 1 1 0 0 3 ++ bytes] }] }
  let of (strikes : List Strike) (ppem : Nat) := (bitmap (bitmaps strikes true) 1 ppem (isColor := true)).map (·.map fun p => (p.1.1, p.2.2.2))
  let green := strike 20 [0, 0x80, 0, 0x80]
  let png (image : Nat) (metrics : List UInt8) : Option (Option (List UInt8)) := ask (plain ++ bitmaps [{ bits := 32, ranges := [{ first := 1, last := 1, index := if image = 19 then 2 else 1, image, images := [(if image = 19 then [] else metrics) ++ long 2 ++ [7, 9]], metrics := if image = 19 then metrics else [] }] }] true)
    fun f => return (← f.bitmapOf? true 1 10 10).bind (·.png?.map (·.toByteArray.data.toList))
  of [green] 20 = some (some (20, [0x00800080])) && of [strike 20 [1, 2, 3, 4]] 20 = some (some (20, [0x03020104])) &&
  (let all := [strike 40 [0, 0, 0, 4], green, strike 30 [0, 0, 0, 3]]
   [all, all.reverse].all fun all => [10, 20, 21, 30, 31, 41].map (of all · |>.join.map (·.1)) = [some 20, some 20, some 30, some 30, some 40, some 40]) &&
  png 17 (small 1 1 0 0 3) = some (some [7, 9]) && png 18 (big 1 1 0 0 3 0 0 3) = some (some [7, 9]) && png 19 (big 1 1 0 0 3 0 0 3) = some (some [7, 9])

#guard color_bitmaps

/-! ## Glyphs of an instance -/

/-- spec 064 FR6: `rvrn` for a client that looks at no scripts (`features_pt#tag-rvrn/22,24`): the first record with this tag counts, whichever script has it, and no other feature. Here the first one turns glyph 1 into 2, a second one into the first form of lookup 0, and `liga` does nothing. -/
def glyphs_without_a_script : Bool :=
  let of (records : List (String × List UInt8 × List Int)) (own : List Int) (glyphs : List Nat) := ask (plain ++ [("GSUB", features records own)]) (·.requiredGlyphs #[] glyphs)
  of [("rvrn", [], [1]), ("rvrn", [], [])] [1] [1, 0, 1, 2] = some [2, 0, 2, 2] && of [("rvrn", [], []), ("rvrn", [], [1])] [1] [1, 2] = some [1, 2] && of [("liga", [], [1])] [0] [1, 2] = some [1, 2] && ask plain (·.requiredGlyphs #[] [1, 2]) = some [1, 2] &&
  -- of other types than single ones nothing is processed
  of [("rvrn", [], [0])] [0] [1] = some [1]

#guard glyphs_without_a_script

/-! ## Signatures -/

/-- `DSIG` with these signatures and flags. -/
def dsig (signatures : List (List UInt8)) (flags : Int := 0) : List UInt8 :=
  let start := 8 + 12 * signatures.length
  let place (k : Nat) : Nat := start + ((signatures.take k).map fun s => 8 + s.length).foldl (· + ·) 0
  long 1 ++ words [signatures.length, flags] ++ (signatures.zipIdx.flatMap fun (s, k) => long 1 ++ long (8 + s.length) ++ long (place k)) ++ signatures.flatMap fun s => words [0, 0] ++ long s.length ++ s

/-- spec 064 FR1: what the signature of a font is about (`dsig#table-structure`): the same font with no `DSIG`, its directory in the order of its tags and its tables in the order in which they stand, with all sums as they are then, and the flags of the table behind it. Bit 0 of these forbids a
further signature. -/
def signatures_of_fonts : Bool :=
  let others : Tables := [("maxp", shortMaxp), ("head", head)]
  let bare := Dsig.signedContent (others.map fun (tag, own) => (.of tag, ⟨own.toArray⟩)) 0x00010000 1
  let asked := ask (others ++ [("DSIG", dsig [[1, 2, 3], [4]] 1)]) (·.signatures?)
  let font := bare.extract 0 (bare.size - 2)
  asked.join.map (fun s => (s.canBeSigned, s.signatures, s.content == bare)) = some (false, [[1, 2, 3], [4]], true) && (ask (others ++ [("DSIG", dsig [] 0)]) (·.signatures?)).join.map (fun s => (s.canBeSigned, s.signatures)) = some (true, []) &&
  (ask others (·.signatures?)).any (·.isNone) &&
  -- it is a font that breaks no rule of its directory, `head` stands behind `maxp` in it, and the flags are behind that
  (Font.ofFile font).toOption.map (fun f => (f.tables.toList.map fun r => (r.tableTag.toString, r.offset), (brokenRulesOfFile font).toOption)) = some ([("head", 52), ("maxp", 44)], some [[]]) && bare.extract (bare.size - 2) bare.size == ⟨#[0, 1]⟩

#guard signatures_of_fonts

/-- spec 064 FR1: the signature of a collection is about all of its file without the table, whose three fields in the header are 0, and no sum is made anew (`dsig#signatures-for-font-collection-files/9,11`). It is the last table of the file (`dsig#signatures-for-font-collection-files/1`), and one
behind which something stands is refused. -/
def signatures_of_collections : Bool :=
  let table := dsig [[5, 6]] 1
  let header (tag size place : Nat) : List UInt8 := long (Tag.of "ttcf").code ++ words [2, 0] ++ long 1 ++ long 28 ++ long tag ++ long size ++ long place
  let body : List UInt8 := List.replicate 40 7
  let file (behind : List UInt8) : ByteArray := ⟨(header (Tag.of "DSIG").code table.length 68 ++ body ++ table ++ behind).toArray⟩
  (signaturesOfCollection? (file [])).toOption.join.map (fun s => (s.canBeSigned, s.signatures, s.content.data.toList)) = some (false, [[5, 6]], header 0 0 0 ++ body ++ [0, 1]) && (signaturesOfCollection? (file [0])).toOption = none &&
  (signaturesOfCollection? ⟨(header 0 0 0).toArray⟩).toOption.any (·.isNone) && (signaturesOfCollection? (Rules.Test.file plain)).toOption.any (·.isNone)

#guard signatures_of_collections

/-! ## Stems and zones -/

/-- spec 064 FR4: the zones of `cff2#privatedict-hinting-operators`, of the page's own example: the baseline from -15 to 0, x-height from 547 to 559 and cap height from 700 to 715. Below the size of `BlueScale` an edge in a zone is at its flat place; from there on one that is as far beyond it
as `BlueShift` stands out, and one that is nearer only by half a pixel. Above the baseline nothing is beyond it. -/
theorem overshoots_of_zones :
    let all := Cff.zones [-15, 0, 700, 715, 547, 559] []
    let place (scale edge : Rat) (isUpper : Bool) : Rat := ({ zones := all, family := [], blueScale := 1 / 20, blueShift := 7, blueFuzz := 1, lying := [], standing := [] } : Cff.Alignment).placeOf scale edge isUpper
    [-15, -7, -6, 0].map (place (1 / 25) · false) = [0, 0, 0, 0] ∧ [-15, -7, -6, 0].map (place (1 / 20) · false) = [-15, -7, 0, 0] ∧ [-6, -4].map (place (1 / 10) · false) = [-6, 0] ∧ [-6, -5, -4].map (place (1 / 10) · false) = [-6, -5, 0] ∧
    [700, 706, 707, 715].map (place (1 / 25) · true) = [700, 700, 700, 700] ∧ [700, 706, 707, 715].map (place (1 / 20) · true) = [700, 700, 707, 715] ∧
    -- `BlueFuzz` makes a zone larger by 1 on both sides, and an edge that it lets in from the other side goes to the flat place
    [-17, -16, 1, 2].map (place (1 / 25) · false) = [-17, 0, 0, 2] ∧ place (1 / 2) 1 false = 0 ∧ [698, 699, 716, 717].map (place (1 / 25) · true) = [698, 700, 700, 717] ∧ place (1 / 2) 699 true = 700 ∧
    -- the upper edge of a stem is in no zone for lower ones, nor the other way round
    place (1 / 25) (-10) true = -10 ∧ place (1 / 25) 705 false = 705 := by
  decide +kernel

/-- spec 064 FR4: the size in points that belongs to a `BlueScale`, by the formula and the examples of the page (`cff2#privatedict-hinting-operators/80,83`): its default, 0.039625, is that of 10 points, and 11 points have 0.04379. -/
theorem sizes_of_blue_scales : Cff.pointSizeOf (mkRat 39625 1000000) = 10 ∧ Cff.blueScaleOf 10 = mkRat 39625 1000000 ∧ (Cff.blueScaleOf 11 * 100000).floor = 4379 ∧ Cff.pointSizeOf (Cff.blueScaleOf 11) = 11 := by decide +kernel

/-- spec 064 FR4: the heights of a family and the common widths of stems count while the difference is less than a pixel, by the examples of `cff2#privatedict-hinting-operators`: an x-height of 560 takes the 540 of its family at 10 pixels for an em of 1,000 units, where they are 0.2 pixels apart, and
not at 100, where they are 2; and so does a stem of 160 units the width of 140. Of several the nearest one counts, and of two that are as near the first. -/
theorem heights_and_widths_of_a_family :
    let own : Cff.AlignmentZone := { low := 560, high := 570, isBottom := false }
    let family : List Cff.AlignmentZone := [{ low := 540, high := 550, isBottom := false }, { low := 565, high := 575, isBottom := false }, { low := 550, high := 560, isBottom := true }]
    (Cff.familyZone (family.take 1) (1 / 100) own).low = 540 ∧ (Cff.familyZone (family.take 1) (1 / 10) own).low = 560 ∧ (Cff.familyZone family (1 / 100) own).low = 565 ∧ (Cff.familyZone (family.drop 2) (1 / 100) own).low = 560 ∧ (Cff.familyZone (family.take 1) (1 / 20) own).low = 560 ∧
    Cff.stemWidth [140] (1 / 100) 160 = 140 ∧ Cff.stemWidth [140] (1 / 10) 160 = 160 ∧ Cff.stemWidth [140, 155] (1 / 100) 160 = 155 ∧ Cff.stemWidth [150, 170] (1 / 100) 160 = 150 ∧ Cff.stemWidth [] (1 / 100) 160 = 160 := by
  decide +kernel

/-- spec 064 FR4: the stems of a glyph at two sizes, with the numbers of its Private DICT: one that lies from -6 to 54 and one from 480 to 512, where the dominant width is 30, an upper edge alone at 707, and a stem that stands from 100 to 180. At the small size every edge in a zone is at its flat place,
which for the x-height is 502 by the zones of the family. At the large one only what is 8 units or half a pixel beyond it stands out, and a width of 60 is too far from 30. -/
def stems_of_a_glyph : Bool :=
  let n := Cff.Test.n
  let number := Cff.Test.number
  -- `BlueValues` -15 0 500 515 700 715, `FamilyBlues` -15 0 502 517, `StdHW` 30, `StemSnapV` 84 90, `BlueShift` 8
  let dict : List UInt8 := [n (-15), n 15] ++ number 500 ++ [n 15] ++ number 185 ++ [n 15, 6] ++ [n (-15), n 15] ++ number 502 ++ [n 15, 8] ++ [n 30, 10] ++ [n 84, n 6, 12, 13] ++ [n 8, 12, 10]
  -- hstem -6 60, 426 32, 195 -20, where the last one is an upper edge at 512 + 195; vstem 100 80, and 320 205 from 500 to 705, where nothing goes by the zones; endchar
  let glyph : List UInt8 := [n (-6), n 60] ++ number 426 ++ [n 32] ++ number 195 ++ [n (-20), 1] ++ [n 100, n 80] ++ number 320 ++ number 205 ++ [3, 14]
  let of (scale : Rat) : Option (List (Option (Rat × Rat) × Option (Rat × Rat) × Option Rat)) := Except.toOption do
    match ← (← Font.ofFile (Cff.Test.cff [[14], glyph] (privateDict := dict))).cff? with
    | some t => return (← t.stemsAt 1 scale).map fun s => (s.low?, s.high?, s.width?)
    | none => return []
  of (1 / 100) == some [(some (-6, 0), some (54, 54), some 30), (some (480, 480), some (512, 502), some 30), (none, some (707, 700), none), (some (100, 100), some (180, 180), some 84), (some (500, 500), some (705, 705), some 205)] &&
  of (1 / 20) == some [(some (-6, 0), some (54, 54), some 60), (some (480, 480), some (512, 514), some 30), (none, some (707, 700), none), (some (100, 100), some (180, 180), some 84), (some (500, 500), some (705, 705), some 205)]

#guard stems_of_a_glyph
/-! ## Scripts -/

/-- spec 064 FR6, FR18: every script tag of the registry is that of a code of ISO 15924, as IANA has them too, so that a text in the script has its features: also `math`, by `Zmth`. The two for notes of
music have no code of their own, `DFLT` is for any script, and `orya` is never used, as the page of Odia says (`script-oriya#appendix-a-writing-system-tags`). -/
def tags_of_scripts : Bool :=
  let codes := Subtags.scripts.splitOn " " |>.flatMap (·.splitOn "\n") |>.filter (· ≠ "")
  let tags := codes.flatMap scriptTagsOf
  (Registry.scripts.filter fun (tag, _, _) => !tags.contains (.of tag)).map (·.1) = ["byzm", "DFLT", "musc", "orya"] && scriptTagsOf "Zmth" = [.of "math"]

#guard tags_of_scripts

end Fonts.SaidTest
