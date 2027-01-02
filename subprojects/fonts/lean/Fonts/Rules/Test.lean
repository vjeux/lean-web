import Fonts.Cff.Test
import Fonts.Rules.All

/-!
# Fonts that keep all rules, and one for each rule that breaks it

Three fonts of a few hundred bytes break no rule: one as it is stored, one with an axis and one with `CFF2`. Each case takes some of their tables away or puts others in, and has all
rules that the font breaks then.
-/

namespace Fonts.Rules.Test

open Fonts.FileTest

/-- The tables of a font by their tags. -/
abbrev Tables := List (String × List UInt8)

/-- A file with these tables, each at an offset that is a multiple of 4 or as far behind that as `off` says. -/
def file (tables : Tables) (version : Nat := 0x00010000) (off : Nat := 0) : ByteArray :=
  let start := 12 + 16 * tables.length + off
  let (records, data) := tables.foldl (init := (([] : List UInt8), List.replicate off (0 : UInt8))) fun (records, data) (tag, table) =>
    (records ++ long (Tag.of tag).code ++ long 0 ++ long (start - off + data.length) ++ long table.length, data ++ table ++ List.replicate ((4 - table.length % 4) % 4) 0)
  ⟨(long version ++ words [tables.length, 0, 0, 0] ++ records ++ data).toArray⟩

def Tables.without (t : Tables) (tag : String) : Tables := t.filter (·.1 ≠ tag)
def Tables.put (t : Tables) (tag : String) (table : List UInt8) : Tables := t.without tag ++ [(tag, table)]

/-! ## Tables -/

def head (flags macStyle : Int := 0) (box : List Int := [0, 0, 600, 700]) (unitsPerEm : Int := 1000) (locaFormat : Int := 0) : List UInt8 :=
  words ([1, 0, 0, 0, 0, 0, 0x5F0F, 0x3CF5, 3 + flags, unitsPerEm, 0, 0, 0, 0, 0, 0, 0, 0] ++ box ++ [macStyle, 8, 2, locaFormat, 0])

/-- `hhea` or `vhea`: the largest advance, the two smallest bearings and how far a glyph reaches. -/
def line (count : Int := 3) (extremes : List Int := [700, 0, 100, 600]) (reserved : Int := 0) (lines : List Int := [800, -200, 90]) : List UInt8 :=
  words ([1, 0] ++ lines ++ extremes ++ [1, 0, 0, 0, reserved, 0, 0, 0, count])

/-- The two versions of `maxp`. -/
def shortMaxp (count : Int := 3) : List UInt8 := words [0, 0x5000, count]
def longMaxp (count : Int := 3) : List UInt8 := words [1, 0, count, 4, 1, 4, 1, 2, 0, 0, 0, 0, 0, 0, 1, 1]

/-- A rectangle 500 wide and 700 high, and a glyph that is another one 100 to the right: with offsets, or with the numbers of two points. -/
def square : List UInt8 := words [1, 0, 0, 500, 700, 3, 0] ++ [1, 1, 1, 1] ++ words [0, 500, 0, -500, 0, 0, 700, 0] ++ [0, 0]
def moved (glyph : Int) (flags : Int := 3) (contours : Int := -1) (right : Int := 100) : List UInt8 := words [contours, 100, 0, 600, 700, flags, glyph, right, 0, 0]

/-- `glyf` and `loca` for some glyphs. -/
def outlines (glyphs : List (List UInt8)) : Tables :=
  [("glyf", glyphs.flatten), ("loca", words (glyphs.foldl (init := [0]) fun all g => all ++ [all.getLast! + ((g.length / 2 : Nat) : Int)]))]

def os2 (version average weight width fsType : Int := 0) (scripts : List Int := [650, 600, 0, 75, 650, 600, 0, 350]) (strikeout : Int := 50) (panose : UInt8 := 0) (range4 : Nat := 0)
    (selection : Int := 0xC0) (typo : List Int := [800, -200, 90, 800, 200]) (pages : Nat × Nat := (1, 0)) (sizes : List Int := []) : List UInt8 :=
  words ([4 + version, 516 + average, 400 + weight, 5 + width, fsType] ++ scripts ++ [strikeout, 300, 0]) ++ [panose] ++ List.replicate 9 0 ++ long 1 ++ long 0 ++ long 0 ++ long range4 ++
    [0x41, 0x42, 0x43, 0x44] ++ words ([selection, 32, 0x41] ++ typo) ++ long pages.1 ++ long pages.2 ++ words ([500, 700, 0, 32, 1] ++ sizes)

/-- A mapping of `A` to glyph 2 in each format. -/
def format4 (language : Int := 0) (last : Int := 0xFFFF) (search : List Int := [4, 1, 0]) : List UInt8 :=
  words ([4, 32, language, 4] ++ search ++ [0x41, last, 0, 0x41, last, 2 - 0x41, 1, 0, 0])
def format6 : List UInt8 := words [6, 12, 0, 0x41, 1, 2]
def format10 : List UInt8 := words [10, 0] ++ long 22 ++ long 0 ++ long 0x41 ++ long 1 ++ words [2]
def grouped (format : Int) (groups : List (Nat × Nat × Nat)) (before : List UInt8 := []) (language : Nat := 0) : List UInt8 :=
  words [format, 0] ++ long (16 + before.length + 12 * groups.length) ++ long language ++ before ++ long groups.length ++ groups.flatMap fun (a, b, g) => long a ++ long b ++ long g
def format12 : List UInt8 := grouped 12 [(0x41, 0x41, 2)]
/-- Format 8 without a character of 32 bits. -/
def mixed (groups : List (Nat × Nat × Nat)) : List UInt8 := grouped 8 groups (List.replicate 8192 0)
/-- One variation selector with ranges that keep their glyph. -/
def format14 (ranges : List (Nat × Nat)) : List UInt8 :=
  let three (n : Nat) : List UInt8 := (long n).drop 1
  words [14] ++ long (25 + 4 * ranges.length) ++ long 1 ++ three 0xFE00 ++ long 21 ++ long 0 ++ long ranges.length ++ ranges.flatMap fun (a, more) => three a ++ [.ofNat more]

def cmap (records : List (Int × Int × List UInt8)) : List UInt8 :=
  let start := 4 + 8 * records.length
  let (heads, data) := records.foldl (init := (([] : List UInt8), ([] : List UInt8))) fun (heads, data) (platform, encoding, table) =>
    (heads ++ words [platform, encoding] ++ long (start + data.length), data ++ table)
  words [0, records.length] ++ heads ++ data

/-- Names of the font: for each its platform, encoding, language and number, and its bytes. -/
def named (names : List (List Int × List UInt8)) (languages : Option (List (List UInt8)) := none) : List UInt8 :=
  let start := 6 + 12 * names.length + (languages.map fun all => 2 + 4 * all.length).getD 0
  let place (all : List (List UInt8)) (k : Nat) : Int := (((all.take k).map (·.length)).foldl (· + ·) 0 : Nat)
  let strings := names.map (·.2) ++ languages.getD []
  words [if languages.isSome then 1 else 0, names.length, start] ++ (names.zipIdx.flatMap fun ((key, s), k) => words (key ++ [(s.length : Int), place strings k])) ++
    (languages.map fun all => words [all.length] ++ all.zipIdx.flatMap fun (s, k) => words [(s.length : Int), place strings (names.length + k)]).getD [] ++ strings.flatten
def windows (id : Int) (letter : UInt8 := 0x41) : List Int × List UInt8 := ([3, 1, 0x409, id], [0, letter])

def post (version : Nat := 0x00030000) (names : List UInt8 := []) (angle : Int := 0) : List UInt8 := long version ++ words [angle, 0, -100, 50] ++ List.replicate 20 0 ++ names

def gasp (version : Int := 1) (ranges : List Int := [8, 2, 0xFFFF, 3]) : List UInt8 := words ([version, ((ranges.length / 2 : Nat) : Int)] ++ ranges)

/-- `fvar` with one axis, from its least value over the default to its greatest one, and with its instances, each with its name, its value and its name for PostScript. -/
def fvar (tag : String := "wght") (values : List Int := [100, 400, 900]) (axisName : Int := 256) (instances : List (List Int) := [[2, 400, 6], [258, 700, 259]]) : List UInt8 :=
  words [1, 0, 16, 2, 1, 20, instances.length, 10] ++ long (Tag.of tag).code ++ words (values.flatMap ([·, 0])) ++ words [0, axisName] ++
    instances.flatMap fun
      | [name, value, postScript] => words [name, 0, value, 0, postScript]
      | other => words other

/-- `STAT` with these axes, each with its tag and its name, and these labels. `orders` has the place of each axis in a name, 0 where it has none. -/
def stat (axes : List (String × Int) := [("wght", 256)]) (labels : List (List Int) := [[1, 0, 2, 2, 400, 0], [1, 0, 0, 258, 700, 0]]) (orders : List Int := []) : List UInt8 :=
  let place (k : Nat) : Int := (2 * labels.length + 2 * ((labels.take k).map (·.length)).foldl (· + ·) 0 : Nat)
  words [1, 1, 8, axes.length] ++ long 20 ++ words [labels.length] ++ long (20 + 8 * axes.length) ++ words [2] ++
    (axes.zipIdx.flatMap fun ((tag, name), k) => long (Tag.of tag).code ++ words [name, orders.getD k 0]) ++ words ((List.range labels.length).map place) ++ (labels.flatMap words)

/-- A store with one region of one axis, and one row for it. -/
def store (region : List Int := [0, 0x4000, 0x4000]) (wordCount : Int := 1) (regionCount : Int := 1) : List UInt8 :=
  let axisCount := region.length / 3
  words [1, 0, 12, 1, 0, 16 + 6 * axisCount] ++ words ([(axisCount : Int), regionCount] ++ region) ++ words [1, wordCount, 1, 0, 10]
/-- `GDEF` and `COLR` with nothing but a store. -/
def gdef (own : List UInt8) : List UInt8 := words [1, 3, 0, 0, 0, 0, 0, 0, 18] ++ own
def colr (own : List UInt8) : List UInt8 := words [1, 0, 0, 0, 0, 0, 0] ++ List.replicate 16 0 ++ long 34 ++ own
def palette (firsts : List Int) (entries colors : Int) : List UInt8 := words [0, entries, firsts.length, colors] ++ long (12 + 2 * firsts.length) ++ words firsts ++ List.replicate (4 * colors.toNat) 0
/-- `gvar` for three glyphs, of which the last one has a variation with a delta of 9 across for each of some points, or for all of its `count` points. -/
def gvar (points : List UInt8 := []) (count : Nat := 5) : List UInt8 :=
  let deltas (k : Nat) : List UInt8 := .ofNat (k - 1) :: List.replicate k 9 ++ [.ofNat (0x80 + k - 1)]
  let own : List UInt8 := if points.isEmpty then 0 :: deltas count else [.ofNat points.length, .ofNat (points.length - 1)] ++ points ++ deltas points.length
  let own := own ++ List.replicate (own.length % 2) 0
  let data := words [1, 10, own.length, 0xA000 - 0x10000, 0x4000] ++ own
  words [1, 0, 1, 0, 0, 28, 3, 0, 0, 28, 0, 0, 0, data.length / 2] ++ data
def hvar (own : List UInt8 := store) : List UInt8 := words [1, 0, 0, 20, 0, 0, 0, 0, 0, 0] ++ own
def mvar (tags : List String := ["hasc"]) : List UInt8 := words [1, 0, 0, 8, tags.length, 12 + 8 * tags.length] ++ (tags.flatMap fun t => long (Tag.of t).code ++ words [0, 0]) ++ store

/-! ## Fonts that keep all rules -/

def plain : Tables :=
  [("OS/2", os2), ("cmap", cmap [(0, 3, format4), (3, 1, format4)]), ("gasp", gasp)] ++ outlines [square, [], moved 0] ++
  [("head", head), ("hhea", line), ("hmtx", words [600, 0, 250, 0, 700, 100]), ("maxp", longMaxp), ("name", named [windows 1, windows 2, windows 6]), ("post", post)]

def varying : Tables :=
  (((plain.put "name" (named [windows 1, windows 2, windows 6, windows 16, windows 17, windows 256, windows 258 0x42, windows 259 0x42])).put "fvar" fvar).put "STAT" stat).put "HVAR" hvar

/-- All rules that a font breaks. -/
def breaks (data : ByteArray) : List String := match Font.ofFile data with
  | .ok f => (everything.filter fun r => r.verdict f = .broken).map (·.source)
  | .error _ => ["no font"]

/-- The rules that it says nothing about, since what they ask about cannot be read. -/
def silent (data : ByteArray) : List (String × Fault) := match Font.ofFile data with
  | .ok f => unreadable f
  | .error _ => []

/-- A font `CFF2` with an axis, a glyph `.notdef`, one with this charstring, and an empty one. -/
def compact (glyph : List UInt8 := []) (privateDict : List UInt8 := [Cff.Test.n 0, 12, 11]) (topDict : List UInt8 := []) (isWide : Bool := false) (others : Tables := []) (without : List String := []) (version : Nat := (Tag.of "OTTO").code)
    (notdef : List UInt8 := Cff.Test.longer) (afterPrivate : List UInt8 := []) : ByteArray :=
  let data := Cff.Test.cff2 [notdef, glyph, []] (privateDict := privateDict) (topDict := topDict) (isWide := isWide) (afterPrivate := afterPrivate)
  let own : Read (List UInt8) := do return (← (← Font.ofFile data).table (.of "CFF2")).toByteArray.data.toList
  let all : Tables := ((varying.put "CFF2" (own.toOption.getD [])).put "hmtx" (words [600, 0, 250, 0, 700, 0])).put "maxp" shortMaxp
  file (others ++ all.filter fun (t : String × List UInt8) => !(["glyf", "loca", "gasp"] ++ without).contains t.1 && (others.lookup t.1).isNone) version

/-! ## A font for each rule -/

def with_ (tag : String) (table : List UInt8) : ByteArray := file (plain.put tag table)
def varyingWith (tag : String) (table : List UInt8) : ByteArray := file (varying.put tag table)
def symbols (table : List UInt8 := format4) (panose : UInt8 := 5) (name : List UInt8 := named [([3, 0, 0x409, 1], [0, 0x41]), ([3, 0, 0x409, 2], [0, 0x41]), ([3, 0, 0x409, 6], [0, 0x41])]) : ByteArray :=
  file (((plain.put "cmap" (cmap [(3, 0, table)])).put "OS/2" (os2 (panose := panose))).put "name" name)

def characters : List (List String × ByteArray) := [
  (["cmap#encoding-records-and-encodings/4"], with_ "cmap" (cmap [(3, 1, format4), (0, 3, format4)])),
  (["cmap#encoding-records-and-encodings/4"], with_ "cmap" (cmap [(0, 3, format4), (3, 1, format4), (3, 1, format4)])),
  (["cmap#encoding-records-and-encodings/4"], with_ "cmap" (cmap [(0, 3, format4), (1, 0, format4 2), (1, 0, format4 1), (3, 1, format4)])),
  ([], with_ "cmap" (cmap [(0, 3, format4), (1, 0, format4 1), (1, 0, format4 2), (3, 1, format4)])),
  (["cmap#platform-ids/2"], with_ "cmap" (cmap [(0, 3, format4), (3, 1, format4), (5, 0, format4)])),
  (["cmap#encoding-records-and-encodings/9"], with_ "cmap" (cmap [(0, 3, format6), (3, 1, format4)])),
  (["cmap#encoding-records-and-encodings/10"], with_ "cmap" (cmap [(0, 3, format4), (0, 4, format10), (3, 1, format4), (3, 10, format12)])),
  (["cmap#unicode-platform-platform-id--0/3"], with_ "cmap" (cmap [(0, 3, format12), (3, 1, format4)])),
  (["cmap#unicode-platform-platform-id--0/4"], with_ "cmap" (cmap [(0, 3, format4), (0, 4, format6), (3, 1, format4)])),
  (["cmap#unicode-platform-platform-id--0/6"], with_ "cmap" (cmap [(0, 3, format4), (0, 5, format6), (3, 1, format4)])),
  (["cmap#unicode-platform-platform-id--0/7"], with_ "cmap" (cmap [(0, 3, format4), (0, 6, format12), (3, 1, format4)])),
  (["cmap#windows-platform-platform-id--3/5"], with_ "cmap" (cmap [(0, 3, format6), (3, 1, format6)])),
  (["cmap#windows-platform-platform-id--3/7"], with_ "cmap" (cmap [(0, 3, format4), (3, 1, format4), (3, 10, format10)])),
  (["cmap#use-of-the-language-field-in-cmap-subtables/2"], with_ "cmap" (cmap [(0, 3, format4 1), (3, 1, format4)])),
  (["cmap#format-4-segment-mapping-to-delta-values/28"], with_ "cmap" (cmap [(0, 3, format4), (3, 1, format4 0 0xFFFE)])),
  (["cmap#format-4-segment-mapping-to-delta-values/23"], with_ "cmap" (cmap [(0, 3, format4), (3, 1, format4 0 0xFFFF [2, 0, 2])])),
  (["cmap#format-12-segmented-coverage/9", "cmap#format-12-segmented-coverage/10"], with_ "cmap" (cmap [(0, 3, format4), (3, 1, format4), (3, 10, grouped 12 [(0x42, 0x41, 2), (0x41, 0x42, 2)])])),
  (["cmap#format-12-segmented-coverage/10"], with_ "cmap" (cmap [(0, 3, format4), (3, 1, format4), (3, 10, grouped 12 [(0x41, 0x43, 2), (0x42, 0x42, 2)])])),
  (["cmap#format-8-mixed-16-bit-and-32-bit-coverage/13", "cmap#unicode-platform-platform-id--0/4", "cmap#format-8-mixed-16-bit-and-32-bit-coverage/14"], with_ "cmap" (cmap [(0, 3, format4), (0, 4, mixed [(0x42, 0x41, 2), (0x41, 0x42, 2)]), (3, 1, format4)])),
  (["cmap#default-uvs-table/5"], with_ "cmap" (cmap [(0, 3, format4), (0, 5, format14 [(0xFFFFFF, 1)]), (3, 1, format4)])),
  (["cmap#default-uvs-table/7"], with_ "cmap" (cmap [(0, 3, format4), (0, 5, format14 [(0x41, 2), (0x42, 0)]), (3, 1, format4)])),
  (["name#name-records/7", "recom#name-table/8"], with_ "name" (named [windows 2, windows 1, windows 6])),
  (["name#platform-encoding-and-language/8", "name#naming-table-version-1/15"], with_ "name" (named [windows 1, windows 2, windows 6, ([3, 1, 0x8000, 1], [0, 0x41])])),
  (["name#naming-table-version-1/15"], with_ "name" (named [windows 1, windows 2, windows 6, ([3, 1, 0x8001, 1], [0, 0x41])] (some [[0, 0x65, 0, 0x6E]]))),
  (["name#naming-table-version-1/9"], with_ "name" (named [windows 1, windows 2, windows 6] (some [[0, 0x65, 0x6E]]))),
  (["name#naming-table-version-1/9"], with_ "name" (named [windows 1, windows 2, windows 6] (some [[0xD8, 0, 0, 0x6E]]))), ([], with_ "name" (named [windows 1, windows 2, windows 6] (some [[0, 0x65, 0, 0x6E]]))),
  (["name#unicode-platform-platform-id--0/10"], onAll (named [([0, 3, 0, 1], [0x41]), windows 1, windows 2, windows 6])), (["name#unicode-platform-platform-id--0/10"], onAll (named [([0, 3, 0, 1], [0xDC, 0]), windows 1, windows 2, windows 6])),
  (["name#windows-encoding-ids/3", "recom#name-table/9"], with_ "name" (named [([3, 0, 0x409, 1], [0, 0x41]), windows 1, windows 2, windows 6])),
  (["post#overview/6"], file ((((plain.without "glyf").without "loca").put "maxp" shortMaxp) ++ [("CFF ", [])] |>.put "post" (post 0x00020000 (words [3, 0, 1, 2])))),
  (["post#version-20/18"], with_ "post" (post 0x00020000 (words [3, 0, 1, 258] ++ [64] ++ List.replicate 64 0x41))),
  (["recom#name-table/7"], with_ "name" (named [([3, 1, 0x407, 1], [0, 0x41]), ([3, 1, 0x407, 2], [0, 0x41]), ([3, 1, 0x407, 6], [0, 0x41])])),
  -- a name that English lacks, on both platforms, and one that is there in both languages
  (["recom#name-table/7"], with_ "name" (named [([3, 1, 0x407, 3], [0, 0x41]), windows 1, windows 2, windows 6])), (["recom#name-table/7"], onAll (named [([1, 0, 2, 1], [0x41]), windows 1, windows 2, windows 6])),
  ([], with_ "name" (named [([3, 1, 0x407, 1], [0, 0x41]), windows 1, windows 2, windows 6])),
  (["recom#name-table/9"], with_ "name" (named [windows 1, windows 2, windows 6, ([3, 10, 0x409, 1], [0, 0x41])])), (["recom#name-table/9"], with_ "name" (named [([1, 0, 0, 1], [0x41]), windows 1, windows 2, windows 6])),
  (["recom#name-strings/10"], varyingWith "name" (named [windows 1, windows 2, windows 6, windows 256, windows 258 0x42, windows 259 0x42])),
  (["recom#name-strings/21"], with_ "name" (named [windows 1, windows 2, windows 6 0x25])), (["recom#name-strings/21"], with_ "name" (named [windows 1, windows 2, ([3, 1, 0x409, 6], [1, 0x41])])),
  -- two names that are not the same, two that are, and one that is none of the two
  (["recom#name-strings/21"], onAll (named [([1, 0, 0, 6], [0x42]), windows 1, windows 2, windows 6])), ([], onAll (named [([1, 0, 0, 6], [0x41]), windows 1, windows 2, windows 6])),
  ([], with_ "name" (named [([3, 1, 0x407, 6], [0, 0x25]), windows 1, windows 2, windows 6])),
  (["name#windows-encoding-ids/3", "recom#non-standard-symbol-fonts/5", "recom#name-table/9"], symbols (name := named [windows 1, windows 2, windows 6])),
  (["recom#panose-values/2", "recom#non-standard-symbol-fonts/7"], symbols (panose := 2)), (["recom#non-standard-symbol-fonts/8"], symbols format6), ([], symbols)]
where
  /-- A font with a mapping for each platform that has names. -/
  onAll (names : List UInt8) : ByteArray := file ((plain.put "cmap" (cmap [(0, 3, format4), (1, 0, format4), (3, 1, format4)])).put "name" names)

def headers : List (List String × ByteArray) := [
  (["head#/2"], with_ "head" (head (box := [0, 0, 600, 701]))), (["head#/17", "os2#fsselection/9"], with_ "head" (head (macStyle := 1))), (["os2#fsselection/7", "head#/17"], with_ "head" (head (macStyle := 2))),
  (["head#/24", "hhea#/2"], with_ "hmtx" (words [600, 0, 250, 0, 700, 90])), (["head#/25"], varyingWith "head" (head (flags := -2))), (["head#/26"], varyingWith "head" (head (flags := 32))),
  (["hhea#/2"], with_ "hhea" (line (extremes := [700, 0, 99, 600]))), (["hhea#/4"], with_ "hhea" (line (reserved := 1))),
  (["hmtx#/37"], with_ "hmtx" (words [600, 0, 250, 5, 700, 100])), (["hmtx#/16"], file (plain.without "hmtx")),
  (["maxp#/2", "recom#maxp-table/2", "cff2#maxp-table/2"], compact (others := [("maxp", longMaxp)])), (["maxp#/3"], with_ "maxp" shortMaxp),
  (["glyf#table-organization/6"], file (plain.without "loca")),
  (["loca#/3"], with_ "loca" (words [0, 18, 17, 25])),
  (["glyf#composite-glyph-description/11", "head#/24", "hhea#/2"], file (outlines [square, moved 0, moved 1] ++ (plain.without "glyf").without "loca")),
  (["glyf#composite-glyph-description/38"], file (outlines [square, [], moved 0 1 (-1) 0] ++ (plain.without "glyf").without "loca")),
  -- a component placed by points: without variations, with one of its own, with one of the advance alone, and with one of all points
  (["glyf#composite-glyph-description/38"], file (byPoints varying)), (["gvar#point-numbers-and-processing-for-composite-glyphs/17", "glyf#composite-glyph-description/38"], file (byPoints varying ++ [("gvar", gvar [0])])),
  (["glyf#composite-glyph-description/38"], file (byPoints varying ++ [("gvar", gvar [2])])), (["gvar#point-numbers-and-processing-for-composite-glyphs/17", "glyf#composite-glyph-description/38"], file (byPoints varying ++ [("gvar", gvar)])),
  ([], file (varying ++ [("gvar", gvar [0])])),
  (["glyf#composite-glyph-description/2"], file (outlines [square, [], moved 0 3 (-2)] ++ (plain.without "glyf").without "loca")),
  -- the two flags that say of an offset whether it is scaled, one alone and both
  ([], file (outlines [square, [], moved 0 0x0803] ++ (plain.without "glyf").without "loca")), ([], file (outlines [square, [], moved 0 0x1003] ++ (plain.without "glyf").without "loca")),
  (["glyf#composite-glyph-description/76"], file (outlines [square, [], moved 0 0x1803] ++ (plain.without "glyf").without "loca")),
  (["glyphformatcomparison#/2"], file (((plain.without "glyf").without "loca").put "maxp" shortMaxp)),
  (["vhea#overview/6"], file (plain ++ [("vhea", line (extremes := [900, 0, 0, 700])), ("vmtx", words [1000, 0, 900, 0, 800, 0])])),
  (["vhea#overview/7"], file (plain ++ [("vhea", line (extremes := [1000, 1, 0, 700])), ("vmtx", words [1000, 0, 900, 0, 800, 0])])),
  (["vorg#/5"], file (plain ++ [("VORG", words [1, 0, 880, 0])])), (["vorg#vertical-origin-table-format/3"], file (plain ++ [("VORG", words [1, 0, 880, 2, 2, 5, 1, 5]), ("vhea", line (extremes := [1000, 0, 0, 700])), ("vmtx", words [1000, 0, 900, 0, 800, 0])])),
  (["recom#table-alignment/4"], file plain (off := 2)), (["recom#glyph-0-the-notdef-glyph/3", "head#/2", "head#/24", "hhea#/2"], file (outlines [[], [], square] ++ (plain.without "glyf").without "loca")),
  (["recom#mixing-outline-formats/1", "maxp#/2", "recom#maxp-table/2"], file (plain ++ [("CFF ", [])])),
  (["recom#hmtx-table/3"], file ((((plain.without "glyf").without "loca").put "maxp" shortMaxp ++ [("CFF ", [])]) |>.put "hhea" (line 2))),
  (["recom#maxp-table/2", "maxp#/2"], file (((plain.without "glyf").without "loca") ++ [("CFF ", [])])),
  (["recom#loca-table/1"], file ((plain.put "head" (head (locaFormat := 1))).put "loca" (long 0 ++ long 35 ++ long 35 ++ long 52)))]
where
  byPoints (t : Tables) : Tables := outlines [square, [], moved 0 1 (-1) 0] ++ (t.without "glyf").without "loca"

def styles : List (List String × ByteArray) := [
  (["os2#/1"], file (plain.without "OS/2")), (["os2#os2-table-formats/2", "os2#fsselection/17"], with_ "OS/2" (os2 (version := -1) (selection := 0x40))),
  (["os2#fstype/9"], with_ "OS/2" (os2 (fsType := 6))),
  (["os2#ysubscriptxsize/4"], with_ "OS/2" (os2 (scripts := [0, 600, 0, 75, 650, 600, 0, 350]))), (["os2#ysubscriptysize/4"], with_ "OS/2" (os2 (scripts := [650, 0, 0, 75, 650, 600, 0, 350]))),
  (["os2#ysuperscriptxsize/4"], with_ "OS/2" (os2 (scripts := [650, 600, 0, 75, 0, 600, 0, 350]))), (["os2#ysuperscriptysize/4"], with_ "OS/2" (os2 (scripts := [650, 600, 0, 75, 650, 0, 0, 350]))),
  (["os2#ystrikeoutsize/3"], with_ "OS/2" (os2 (strikeout := 0))), (["os2#ulunicoderange/8"], with_ "OS/2" (os2 (range4 := 2 ^ 27))),
  (["os2#fsselection/4", "os2#fsselection/51"], with_ "OS/2" (os2 (selection := 0x4C0))), (["os2#fsselection/11", "head#/17", "os2#fsselection/7"], with_ "OS/2" (os2 (selection := 0xC1))), (["os2#fsselection/17"], with_ "OS/2" (os2 (selection := 0x40))),
  (["os2#fsselection/29"], file ((plain.put "OS/2" (os2 (selection := 0x1C0))).put "name" (named [windows 1, windows 2, windows 6, windows 21]))),
  (["os2#fsselection/48", "os2#os2-table-formats/2", "os2#fsselection/4", "os2#fsselection/17"], with_ "OS/2" (os2 (version := -1))),
  (["os2#uswinascent/8"], with_ "OS/2" (os2 (typo := [800, -200, 90, 699, 200]))), (["os2#uswindescent/10", "head#/2"], file ((plain.put "head" (head (box := [0, -201, 600, 700]))))),
  (["os2#ulcodepagerange/12"], with_ "OS/2" (os2 (pages := (2 ^ 9, 0)))),
  (["os2#usloweropticalpointsize/9", "os2#usupperopticalpointsize/9"], with_ "OS/2" (os2 (version := 1) (sizes := [240, 240]))),
  (["os2#os2-table-and-opentype-font-variations/1", "os2#fsselection/17"], varyingWith "OS/2" (os2 (selection := 0x40))),
  (["os2#os2-table-and-opentype-font-variations/2"], varyingWith "hhea" (line (lines := [801, -200, 90]))),
  (["os2#xavgcharwidth"], with_ "OS/2" (os2 (average := 5))),
  (["dvaraxistag_wght#additional-information/5"], varyingWith "OS/2" (os2 (weight := 100)))]

def grids : List (List String × ByteArray) := [
  (["gasp#gasp-table-formats/13"], with_ "gasp" (gasp 1 [0xFFFF, 2, 0xFFFF, 3])), (["gasp#gasp-table-formats/14"], with_ "gasp" (gasp 1 [8, 2, 16, 3])), (["gasp#/8"], with_ "gasp" (gasp 0)),
  (["gasp#gasp-table-and-opentype-font-variations/5", "mvar#value-tags/18"], varyingWith "MVAR" (mvar ["gsp0", "gsp1"])),
  (["recom#hdmx-table/4", "recom#ltsh-table/2"], with_ "head" (head (flags := 16))), (["recom#hdmx-table/4"], file ((plain.put "head" (head (flags := 16))) ++ [("LTSH", linear)])),
  (["hdmx#/7", "recom#hdmx-table/2", "recom#hdmx-table/8"], file (plain ++ [("hdmx", device [11, 12])])), (["hdmx#/12", "recom#hdmx-table/8"], file ((plain.put "head" (head (flags := 16))) ++ [("hdmx", device [12, 11]), ("LTSH", linear)])),
  ([], file ((plain.put "head" (head (flags := 16))) ++ [("hdmx", device hdmxSizes), ("LTSH", linear)])), (["recom#ltsh-table/2"], file ((plain.put "head" (head (flags := 16))) ++ [("hdmx", device hdmxSizes)])),
  (["ltsh#/8"], file (plain ++ [("LTSH", linear)])),
  (["vdmx#/10"], file (plain ++ [("VDMX", ratios [[1, 0, 0, 0], [1, 1, 1, 1]] [9, 10])])), (["vdmx#/18"], file (plain ++ [("VDMX", ratios [[1, 0, 0, 0]] [9, 10] (count := 0))])),
  (["vdmx#/21"], file (plain ++ [("VDMX", ratios [[1, 0, 0, 0]] [9, 10] (version := 0))])), (["vdmx#/25"], file (plain ++ [("VDMX", ratios [[1, 0, 0, 0]] [10, 9])])), ([], file (plain ++ [("VDMX", ratios [[1, 1, 1, 1], [1, 0, 0, 0]] [9, 10])])),
  (["cvt#/3"], file (plain ++ [("cvt ", [0, 1, 2])])),
  (["kern#format-0/6"], file (plain ++ [("kern", words [0, 1, 0, 26, 1, 2, 12, 1, 0, 1, 2, 5, 0, 2, 5])])), (["kern#format-0/10"], file (plain ++ [("kern", words [0, 1, 0, 26, 1, 2, 6, 1, 0, 0, 2, 5, 1, 2, 5])])),
  (["cpal#/14", "cpal#/16"], file (plain ++ [("CPAL", palette [] 1 1)])), (["cpal#/15"], file (plain ++ [("CPAL", palette [0] 0 1)])), (["cpal#/16", "cpal#/15"], file (plain ++ [("CPAL", palette [0] 0 0)])), (["cpal#/19"], file (plain ++ [("CPAL", palette [1] 1 1)])), ([], file (plain ++ [("CPAL", palette [0] 1 1)])),
  (["cpal#colr-and-cpal/1"], file (plain ++ [("COLR", [])])),
  (["meta#metadata-tags/4", "meta#metadata-tags/6"], file (plain ++ [("meta", metadata "1abc")])), (["meta#metadata-tags/5", "meta#metadata-tags/6"], file (plain ++ [("meta", metadata "a bc")])), (["meta#metadata-tags/6"], file (plain ++ [("meta", metadata "abcd")])), ([], file (plain ++ [("meta", metadata "ABCD")])), ([], file (plain ++ [("meta", metadata "dlng")])),
  (["sbix#header/2"], file (plain ++ [("sbix", words [1, 0, 0, 0])])), ([], file (plain ++ [("sbix", words [1, 1, 0, 0])])),
  (["merg#table-formats/16", "merg#table-formats/17"], file (plain ++ [("MERG", merge [(1, 2, 1), (2, 2, 1)])])), (["merg#table-formats/17"], file (plain ++ [("MERG", merge [(2, 2, 1), (1, 1, 1)])])),
  ([], file (plain ++ [("MERG", merge [(1, 1, 1), (2, 2, 1)])])),
  (["recom#embedded-bitmaps/8"], file (((plain.without "post") ++ [("EBDT", [])]))), (["recom#opentype-cjk-font-guidelines/7"], file (plain ++ [("vhea", line)])),
  (["recom#opentype-cjk-font-guidelines/8"], compact (others := [("vhea", line (extremes := [1000, 0, 0, 700])), ("vmtx", words [1000, 0, 900, 0, 800, 0]), ("VVAR", words [1, 0, 0, 24, 0, 0, 0, 0, 0, 0, 0, 0] ++ store)])),
  (["recom#kern-table/11", "otvaroverview#variation-data-tables-and-miscellaneous-requirements/17"], file (varying ++ [("kern", words [0, 0])]))]
where
  linear : List UInt8 := words [0, 3] ++ [1, 1, 1]
  device (sizes : List Nat) : List UInt8 := words [0, sizes.length, 0, 8] ++ sizes.flatMap fun (size : Nat) => [.ofNat size, 9, 9, 9, 9, 0, 0, 0]
  ratios (all : List (List UInt8)) (heights : List Int) (version : Int := 1) (count : Int := 1) : List UInt8 :=
    words [version, count, all.length] ++ all.flatten ++ words (List.replicate all.length ((6 + 6 * all.length : Nat) : Int)) ++ words [heights.length] ++ [9, 10] ++ words (heights.flatMap ([·, 8, -2]))
  metadata (tag : String) : List UInt8 := long 1 ++ long 0 ++ long 0 ++ long 1 ++ long (Tag.of tag).code ++ long 28 ++ long 2 ++ [0x65, 0x6E]
  merge (ranges : List (Int × Int × Int)) : List UInt8 :=
    words [0, 2, 10, 1, 14] ++ [0, 0, 0, 0] ++ words [16, 2, ranges.length] ++ words (ranges.flatMap fun (a, b, c) => [a, b, c])

def variations : List (List String × ByteArray) :=
  let four : List (String × Int) := [("wght", 256), ("wdth", 257)]
  let axis (tag : String) (values : List Int) : Tables := (varying.put "fvar" (fvar tag values 256 [])).put "STAT" (stat [(tag, 256)] [])
  -- without named instances, whose places all have to have labels
  let labelled (axes : List (String × Int)) (all : List (List Int)) : ByteArray := file ((varying.put "STAT" (stat axes all)).put "fvar" (fvar (instances := [])))
  let labels (all : List (List Int)) : ByteArray := labelled [("wght", 256)] all
  let stored (own : List UInt8) : ByteArray := varyingWith "HVAR" (hvar own)
  [(["dvaraxistag_ital#axis-definition/4"], file (axis "ital" [0, 0, 2])), (["dvaraxistag_opsz#axis-definition/4"], file (axis "opsz" [0, 12, 72])), (["dvaraxistag_slnt#axis-definition/4"], file (axis "slnt" [-90, 0, 0])),
   (["dvaraxistag_wdth#axis-definition/4"], file (axis "wdth" [0, 100, 200])), (["dvaraxistag_wght#axis-definition/4"], varyingWith "fvar" (fvar (values := [0, 400, 900]))), ([], file (axis "wdth" [50, 100, 200])),
   (["fvar#variationaxisrecord/11", "stat#axis-records/3", "dvaraxisreg#syntactic-requirements-for-design-variation-axis-tags/7"], file (axis "1abc" [0, 0, 1])),
   (["dvaraxisreg#syntactic-requirements-for-design-variation-axis-tags/7"], file (axis "abcd" [0, 0, 1])), ([], file (axis "ABC1" [0, 0, 1])),
   (["fvar#/18"], varyingWith "fvar" (fvar (instances := [[2, 400, 6], [258, 600, 259]]))), (["fvar#/18"], file ((varying.put "fvar" (fvar (instances := [[258, 600, 259]]))).put "STAT" (stat [("wght", 256)] [[2, 0, 0, 258, 550, 0, 500, 0, 600, 0]]))),
   ([], file ((varying.put "fvar" (fvar (instances := [[258, 600, 259]]))).put "STAT" (stat [("wght", 256)] [[2, 0, 0, 258, 600, 0, 500, 0, 600, 0]]))),
   -- an instance at 700 and 100 with a label for 700 and 75 together, and with one for 700 and 100; and a label that has a value on an axis of other fonts of the family beside 700
   (["fvar#/18"], wide [[4, 2, 0, 258, 0, 700, 0, 1, 75, 0]]), ([], wide [[4, 2, 0, 258, 0, 700, 0, 1, 100, 0]]), ([], wide [[1, 0, 0, 258, 700, 0], [1, 1, 0, 259, 100, 0]]),
   ([], file ((varying.put "fvar" (fvar (instances := [[258, 700, 259]]))).put "STAT" (stat [("wght", 256), ("ital", 257)] [[4, 2, 0, 258, 0, 700, 0, 1, 1, 0]]))),
   (["fvar#variationaxisrecord/26", "stat#axis-records/7"], file ((varying.put "fvar" (fvar (axisName := 255))).put "STAT" (stat [("wght", 255)]))),
   (["fvar#instancerecord/8"], varyingWith "fvar" (fvar (instances := [[3, 700, 259]]))), (["fvar#instancerecord/9"], varyingWith "fvar" (fvar (instances := [[2, 700, 259]]))),
   (["fvar#instancerecord/11"], varyingWith "fvar" (fvar (instances := [[258, 700, 7]]))), (["fvar#instancerecord/13"], varyingWith "fvar" (fvar (instances := [[258, 700, 6]]))),
   (["fvar#instancerecord/14"], varyingWith "fvar" (fvar (instances := [[258, 700, 259], [259, 700, 260]]))),
   (["fvar#instancerecord/19"], varyingWith "fvar" (fvar (instances := [[258, 400, 6]]))), (["fvar#instancerecord/20"], varyingWith "fvar" (fvar (instances := [[2, 400, 259]]))), ([], varyingWith "fvar" (fvar (instances := [[256, 400, 256]]))),
   (["fvar#instancerecord/6", "recom#fvar-table/2"], varyingWith "fvar" (words [1, 0, 16, 2, 1, 20, 1, 12] ++ (fvar (instances := [])).drop 16 ++ words [258, 0, 700, 0, 259, 0])),
   -- without an axis in `fvar` the two labels of `STAT` are those of a font that doesn't vary
   (["fvar#fvar-header/10", "stat#flags/15"], varyingWith "fvar" (words [1, 0, 16, 2, 0, 20, 0, 6])),
   (["dvaraxistag_wdth#additional-information/9"], file ((axis "wdth" [50, 75, 200]))), (["dvaraxistag_slnt#additional-information/10"], file ((axis "slnt" [-20, -10, 0]))), ([], file ((axis "slnt" [-20, -10, 0]).put "post" (post (angle := -10)))),
   (["avar#table-formats/6"], varyingWith "avar" (bends [[-0x4000, -0x4000], [0, 0]])), (["avar#table-formats/9"], varyingWith "avar" (bends [[-0x4000, -0x4000], [0x2000, 0], [0, 0], [0x4000, 0x4000]])),
   (["avar#table-formats/11"], varyingWith "avar" (bends [[-0x4000, -0x4000], [0, 0], [0x1000, 0x2000], [0x2000, 0x1000], [0x4000, 0x4000]])), ([], varyingWith "avar" (bends [[-0x4000, -0x4000], [0, 0], [0x4000, 0x4000]])),
   (["stat#introduction/18", "fvar#/16", "otvaroverview#variation-data-tables-and-miscellaneous-requirements/18"], file (varying.without "STAT")), (["stat#axis-records/3"], varyingWith "STAT" (stat [("wght", 256), ("1abc", 257)])), (["stat#axis-records/4"], varyingWith "STAT" (stat [("wght", 256), ("wght", 256)])),
   (["stat#axis-records/7"], varyingWith "STAT" (stat [("wght", 256), ("wdth", 26)])), (["stat#axis-records/8"], labelled [("wdth", 256)] []),
   (["stat#axis-value-tables/38"], labels [[1, 0, 0, 26, 700, 0]]), (["stat#axis-value-tables/46"], labels [[1, 0, 0, 258, 700, 0], [1, 0, 0, 259, 700, 0]]), (["stat#axis-value-tables/47"], labels [[1, 0, 0, 258, 700, 0], [3, 0, 0, 258, 700, 0, 800, 0]]),
   (["stat#axis-value-tables/46"], labelled four [[4, 2, 0, 258, 0, 700, 0, 1, 75, 0], [4, 2, 0, 259, 1, 75, 0, 0, 700, 0]]), ([], labelled four [[4, 2, 0, 258, 0, 700, 0, 1, 75, 0], [4, 2, 0, 259, 1, 100, 0, 0, 700, 0]]),
   (["stat#axis-value-tables/48"], labels [[1, 0, 0, 258, 700, 0], [2, 0, 0, 259, 750, 0, 650, 0, 800, 0]]), (["stat#axis-value-tables/49"], labels [[1, 0, 0, 258, 700, 0], [2, 0, 0, 258, 700, 0, 700, 0, 800, 0]]),
   (["stat#axis-value-tables/51"], labels [[2, 0, 0, 258, 700, 0, 650, 0, 800, 0], [3, 0, 0, 259, 700, 0, 800, 0]]), ([], labels [[2, 0, 0, 258, 700, 0, 650, 0, 800, 0], [3, 0, 0, 258, 700, 0, 800, 0]]),
   (["stat#axis-value-tables/53", "stat#axis-value-table-format-4/2"], labels [[4, 1, 0, 258, 0, 700, 0], [1, 0, 0, 258, 700, 0]]),
   (["stat#axis-value-table-format-2/11"], labels [[2, 0, 0, 258, 700, 0, 650, 0, 800, 0], [2, 0, 0, 259, 820, 0, 750, 0, 850, 0]]), (["stat#axis-value-table-format-2/13", "stat#axis-value-tables/46"], labels [[2, 0, 0, 258, 800, 0, 650, 0, 800, 0], [2, 0, 0, 259, 800, 0, 800, 0, 850, 0]]),
   (["stat#axis-value-table-format-4/2"], labels [[4, 1, 0, 258, 0, 700, 0]]), (["stat#axis-value-table-format-4/4"], labelled four [[4, 2, 0, 258, 0, 700, 0, 0, 800, 0]]),
   ([], labelled four [[4, 2, 0, 258, 0, 700, 0, 1, 75, 0]]),
   (["stat#flags/15"], file (plain.put "STAT" (stat [("wght", 256)] [[1, 0, 0, 258, 700, 0], [1, 0, 0, 259, 400, 0]]))), ([], file (plain.put "STAT" (stat [("wght", 256)] [[1, 0, 0, 258, 700, 0], [1, 0, 1, 259, 400, 0]]))),
   -- one of three with the flag is enough, and an axis that a variable font has in `STAT` alone needs it, too
   ([], file (plain.put "STAT" (stat [("wght", 256)] [[1, 0, 0, 258, 700, 0], [1, 0, 1, 259, 400, 0], [1, 0, 0, 260, 300, 0]]))), (["stat#flags/15"], labelled four [[1, 1, 0, 258, 75, 0], [1, 1, 0, 259, 100, 0]]),
   (["otvarcommonformats#variation-regions/10"], stored (store [0x2000, 0x1000, 0x4000])), (["otvarcommonformats#variation-regions/11"], stored (store [-0x1000, 0x2000, 0x4000])), (["otvarcommonformats#variation-regions/17"], stored (store [-0x2000, 0, 0x2000])),
   ([], stored (store [0, 0, 0])), ([], stored (store [-0x4000, 0, 0x4000])),
   (["otvarcommonformats#item-variation-store-header-and-item-variation-data-subtables/15"], stored (words [1, 0, 12, 1, 0, 22, 1, 1, 0, 0x4000, 0x4000, 0, 2, 1, 0])),
   (["otvarcommonformats#item-variation-store-header-and-item-variation-data-subtables/14"], stored longWords),
   -- the stores of `GDEF` and of `COLR`, which alone can have values of 32 bits
   (["otvarcommonformats#variation-regions/10"], file (varying ++ [("GDEF", gdef (store [0x2000, 0x1000, 0x4000]))])), ([], file (varying ++ [("GDEF", gdef store)])),
   (["otvarcommonformats#variation-regions/11"], file (varying ++ [("COLR", colr (store [-0x1000, 0x2000, 0x4000])), ("CPAL", palette [0] 1 1)])),
   (["otvarcommonformats#item-variation-store-header-and-item-variation-data-subtables/14"], file (varying ++ [("GDEF", gdef longWords)])), ([], file (varying ++ [("COLR", colr longWords), ("CPAL", palette [0] 1 1)])),
   (["otvarcommonformats#variation-regions/6"], stored (long 0x00010000 ++ words [12, 1] ++ long (16 + 6 * 0x8000) ++ words [1, 0x8000] ++ (List.replicate 0x8000 (words [0, 0x4000, 0x4000])).flatten ++ words [1, 1, 1, 0, 10])),
   (["mvar#table-formats/6"], varyingWith "MVAR" (mvar ["hdsc", "hasc"])), (["mvar#value-tags/11", "mvar#value-tags/9"], varyingWith "MVAR" (mvar ["abcd"])), ([], varyingWith "MVAR" (mvar ["ABCD", "hasc"])),
   (["mvar#/17"], file (plain ++ [("MVAR", mvar)])), (["cvar#/10"], file (plain ++ [("cvar", [])])), (["hvar#related-and-co-requisite-tables/2"], file (plain ++ [("HVAR", hvar)])), (["vvar#related-and-co-requisite-tables/2"], file (plain ++ [("VVAR", words [1, 0, 0, 24, 0, 0, 0, 0, 0, 0, 0, 0] ++ store)])),
   (["hvar#/10"], file (varying.without "HVAR")), (["vvar#/11"], file (varying ++ [("vhea", line (extremes := [1000, 0, 0, 700])), ("vmtx", words [1000, 0, 900, 0, 800, 0])]))]
where
  longWords : List UInt8 := words [1, 0, 12, 1, 0, 22, 1, 1, 0, 0x4000, 0x4000, 0, 0x8001, 1, 0]
  /-- A font with a weight and a width, one instance at 700 and 100, and these labels. -/
  wide (labels : List (List Int)) : ByteArray :=
    let axes := words [1, 0, 16, 2, 2, 20, 1, 14] ++ long (Tag.of "wght").code ++ words [100, 0, 400, 0, 900, 0, 0, 256] ++ long (Tag.of "wdth").code ++
      words [50, 0, 100, 0, 200, 0, 0, 257, 258, 0, 700, 0, 100, 0, 259]
    file (((varying.put "fvar" axes).put "STAT" (stat [("wght", 256), ("wdth", 257)] labels)).put "HVAR" (hvar (store [0, 0x4000, 0x4000, 0, 0, 0])))
  bends (maps : List (List Int)) : List UInt8 := words [1, 0, 0, 1, maps.length] ++ words maps.flatten

/-! ## `CFF2` -/

open Cff.Test (n number) in
/-- What `CFF2` asks for beside what every font has to be. `[n 0, 12, 11]` is `BlueFuzz` 0, which new fonts are to have. -/
def compacts : List (List String × ByteArray) :=
  let line (x y : Int) : List UInt8 := [n x, n y, 21, n 10, n 10, n (-10), 6]
  let dict (d : List UInt8) : ByteArray := compact (privateDict := [n 0, 12, 11] ++ d)
  let subroutines (index : List UInt8) : ByteArray := compact (privateDict := [n 0, 12, 11, n 5, 19]) (afterPrivate := index)
  [([], compact), ([], compact (line 0 0)), (["cff2#privatedict-hinting-operators/106"], compact (privateDict := [])), (["cff2#index-data/21"], compact (isWide := true)),
   (["cff2#topdict-operator-specifications/15"], compact (topDict := number 23 ++ [12, 37])),
   (["cff2#topdict-operator-specifications/23", "cff2#topdict-operator-specifications/26"], compact (topDict := [30, 0xA0, 0x01, 0xFF, n 0, n 0, 30, 0xA0, 0x02, 0xFF, n 0, n 0, 12, 7])),
   (["cff2#topdict-operator-specifications/26"], compact (topDict := [30, 0xA0, 0x01, 0xFF, n 0, n 0, 30, 0xA0, 0x01, 0xFF, n 0, n 0, 12, 7])),
   -- an offset of 0; one behind the 5 bytes of the Private DICT that leads to an empty INDEX, to one with a subroutine, and to one whose offsets have a byte too many
   (["cff2#privatedict-subroutine-operator/5"], dict [n 0, 19]), (["cff2#privatedict-subroutine-operator/5"], subroutines [0, 0, 0, 0]), ([], subroutines [0, 0, 0, 1, 1, 1, 2, 11]),
   (["cff2#index-data/21"], subroutines ([0, 0, 0, 1] ++ [2] ++ words [1, 2] ++ [11])),
   (["cff2#privatedict-hinting-operators/7", "cff2#privatedict-hinting-operators/8"], dict [n 0, n (-5), 6]), (["cff2#privatedict-hinting-operators/35"], dict [n 0, n (-5), 7]),
   -- a zone that turns round before the end of the axis, one that only gets smaller, and one of `OtherBlues` that turns round
   (["cff2#privatedict-hinting-operators/8"], dict [n 0, n 5, n (-9), n 1, 23, 6]), ([], dict [n 0, n 5, n (-3), n 1, 23, 6]), (["cff2#privatedict-hinting-operators/35"], dict [n 0, n 5, n (-9), n 1, 23, 7]),
   (["cff2#privatedict-hinting-operators/13"], dict ((List.range 16).map (fun _ => n 5) ++ [6])), (["cff2#privatedict-hinting-operators/14"], dict [n 0, n 5, n 0, n 5, 6]),
   ([], dict [n 0, n 5, n 5, n 5, 6]), (["cff2#privatedict-hinting-operators/129"], dict [n (-5), 10]), (["cff2#privatedict-hinting-operators/135"], dict [n 50, n (-5), 12, 12]), ([], dict [n 50, n 5, 12, 12]),
   (["cff2#hints/24"], compact [n 50, n 5, n (-40), n 5, 1]), (["cff2#charstring-hint-operators/8", "cff2#charstring-hint-operators/21"], compact [n 5, n 10, n (-3), n 10, 1]),
   -- two stems of `hstemhm` over each other, which `:3` is about, beside a `vstem` that is alone
   (["cff2#charstring-hint-operators/21"], compact [n 5, n 10, n (-3), n 10, 18, n 5, n 10, 3]),
   -- stems that can be over each other: without a mask, with one at once, with one behind a line, and with one that has both
   (["cff2#charstring-hint-operators/21"], compact [n 5, n 10, n (-3), n 10, 18]), ([], compact ([n 5, n 10, n (-3), n 10, 18, 19, 0x80] ++ line 0 0)),
   (["cff2#charstring-hint-operators/21"], compact ([n 5, n 10, n (-3), n 10, 18] ++ line 0 0 ++ [19, 0x80])), (["cff2#charstring-hint-operators/21"], compact ([n 5, n 10, n (-3), n 10, 18, 19, 0xC0] ++ line 0 0)),
   -- a counter between two stems over each other of which only one is active, and one between two that are apart
   (["cff2#charstring-hint-operators/66"], compact ([n 5, n 10, n (-3), n 10, 18, 20, 0xC0, 19, 0x80] ++ line 0 0)), ([], compact ([n 5, n 10, n 3, n 10, 18, 20, 0xC0, 19, 0x80] ++ line 0 0)),
   (["recom#glyph-0-the-notdef-glyph/3"], compact (notdef := [])),
   (["cff2#sfnt-header/1"], compact (version := 0x00010000)), (["cff2#maxp-table/2", "maxp#/2", "recom#maxp-table/2"], compact (others := [("maxp", longMaxp)])),
   (["cff2#head-table/3"], compact (others := [("head", head (unitsPerEm := 2000))])),
   (["cff2#organization-of-the-cff2-table/28", "cff2#fvar-table/2"], compact (without := ["fvar", "STAT", "HVAR"])),
   (["hvar#related-and-co-requisite-tables/5", "otvaroverview#variation-data-tables-and-miscellaneous-requirements/43"], compact (without := ["HVAR"])),
   (["vvar#related-and-co-requisite-tables/5", "otvaroverview#variation-data-tables-and-miscellaneous-requirements/44"], compact (others := [("vhea", Test.line (extremes := [1000, 0, 0, 700])), ("vmtx", words [1000, 0, 900, 0, 800, 0]), ("VORG", words [1, 0, 880, 0])]))]

/-- `GSUB` whose features are `records`, each with its tag, its parameters and the numbers of its lookups, all of them for the script `DFLT` but for those of `others`, which no script has. Lookup 0 has three forms for glyph 1 and two for glyph 2, and lookup 1 has one for glyph 1. -/
def features (records : List (String × List UInt8 × List Int)) (own : List Int) : List UInt8 :=
  let scripts := words [1] ++ long (Tag.of "DFLT").code ++ words ([8, 4, 0, 0, 0xFFFF, (own.length : Int)] ++ own)
  let tables := records.map fun (_, parameters, lookups) => words (([if parameters.isEmpty then 0 else 4 + 2 * (lookups.length : Int), (lookups.length : Int)] : List Int) ++ lookups) ++ parameters
  let place (k : Nat) : Nat := 2 + 6 * records.length + ((tables.take k).map (·.length)).foldl (· + ·) 0
  let list := words [records.length] ++ (records.zipIdx.flatMap fun ((tag, _), k) => long (Tag.of tag).code ++ words [place k]) ++ tables.flatten
  let several := words [3, 0, 1, 8] ++ words [1, 10, 2, 18, 26] ++ words [1, 2, 1, 2] ++ words [3, 2, 2, 2] ++ words [2, 2, 2]
  let single := words [1, 0, 1, 8] ++ words [1, 6, 1] ++ words [1, 1, 1]
  let lookups := words [2, 6, 6 + several.length] ++ several ++ single
  words [1, 0, 10, 10 + scripts.length, 10 + scripts.length + list.length] ++ scripts ++ list ++ lookups

/-- The parameters of a variant of characters: how many of its forms have names, and the number of the first one. -/
def forms (count first : Int) : List UInt8 := words [0, 0, 0, 0, count, first, 0]

/-- Features: names for more forms than a glyph has, names beyond the last number that a font can give, and `rvrn` for any text in another record than the first one. -/
def ofTexts : List (List String × ByteArray) :=
  let of (records : List (String × List UInt8 × List Int)) (own : List Int) : ByteArray := file (plain ++ [("GSUB", features records own)])
  [([], of [("cv01", forms 2 300, [0])] [0]), (["features_ae#tag-cv01--cv99/35"], of [("cv01", forms 3 300, [0])] [0]), (["features_ae#tag-cv01--cv99/35"], of [("cv02", forms 2 300, [1])] [0]), ([], of [("cv02", forms 1 300, [1])] [0]),
   (["features_ae#tag-cv01--cv99/39"], of [("cv01", forms 2 32767, [0])] [0]), ([], of [("cv01", forms 2 32766, [0])] [0]), ([], of [("cv01", forms 0 32769, [0])] [0]), ([], of [("ss01", forms 9 32767, [1])] [0]), ([], of [("cv01", [], [0])] [0]),
   (["features_pt#tag-rvrn/21"], of [("rvrn", [], [1]), ("rvrn", [], [1])] [1]), ([], of [("rvrn", [], [1]), ("rvrn", [], [1])] [0]), ([], of [("liga", [], [1]), ("rvrn", [], [1])] [0])]

def cases : List (List String × ByteArray) := [([], file plain), ([], file varying)] ++ characters ++ headers ++ styles ++ grids ++ variations ++ compacts ++ ofTexts

/-- The cases whose font breaks another rule, or does not break one that it should, each with what the font breaks and with what nobody can ask it. -/
def wrong : List (List String × List String × List (String × Fault)) :=
  cases.filterMap fun (c : List String × ByteArray) =>
    let own := breaks c.2
    if own.all c.1.contains ∧ c.1.all own.contains then none else some (c.1, own, silent c.2)

/-- spec 064 FR1, FR2, FR3: a font breaks the rules that its case has, and no other one. Three fonts break none. -/
def each_font_breaks_its_rules : Bool := wrong = []

#guard each_font_breaks_its_rules

/-- spec 064 FR1, FR2, FR3: each rule for the makers of fonts has a font that breaks it. `Cff.Test.rules_for_makers` and `Cff.Test.rules_for_names` have those of `CFF `. -/
def each_rule_has_a_font : Bool := (all ++ ofOs2 ++ ofRecom ++ ofCff2 ++ ofFeatures).all fun r => cases.any fun (c : List String × ByteArray) => c.1.contains r.source

#guard each_rule_has_a_font

/-- spec 064 FR10: a rule about a table that cannot be read says so, and counts neither as kept nor as broken. -/
def rules_nobody_can_ask : Bool :=
  let font := file (plain ++ [("kern", [0])])
  breaks font = [] ∧ (silent font).map (·.1) = ["kern#format-0/6", "kern#format-0/10"]

#guard rules_nobody_can_ask

end Fonts.Rules.Test
