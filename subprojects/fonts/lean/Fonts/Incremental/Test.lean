import Fonts.Incremental.Encode
import Fonts.Woff.Test

/-!
# Tests of incremental fonts

The examples of the text, and a small font that is brought up from one glyph to all of them by patches of both kinds.
-/

namespace Fonts.Incremental.Test

open Fonts.FileTest

/-- What a reader gives, or nothing. -/
def ok {α : Type} (r : Read α) : Option α := r.toOption

/-! ## The examples of the text -/

/-- spec 064 FR25: every example of URL templates (§5.3.4), those that have to fail too. -/
theorem templates_of_the_text : templateExamples.all (fun (template, id, url?) =>
    let id := match id with | .inl n => EntryId.number n | .inr b => .bytes (b.map UInt8.ofNat).toByteArray
    ok (Template.expand (window (template.map UInt8.ofNat)) id) = url?.map String.toUTF8) = true ∧ templateExamples.length = 15 := by
  decide +kernel

/-- spec 064 FR25: the three sets of §5.3.3, read and written; a tree that is too high and one that ends too early; and numbers above the last character, which are left out. -/
def sets_of_the_text : Bool :=
  let read (bytes : List UInt8) (bias : Nat := 0) := ok (BitSet.decode (window bytes) bias)
  read [0x0E, 0x21, 0x11, 0x01, 0x04, 0x02, 0x08] = some (.of [2, 33, 323], 7) && read [0x00] = some ([], 1) && read [0x0D, 0x03, 0x31] = some ([⟨0, 17⟩], 3) &&
  BitSet.encode (.of [2, 33, 323]) 2 = [0x0E, 0x21, 0x11, 0x01, 0x04, 0x02, 0x08].toByteArray && BitSet.encode [] 0 = [0x00].toByteArray && BitSet.encode [⟨0, 17⟩] = [0x0D, 0x03, 0x31].toByteArray &&
  -- 32 children and a height of 8, which is one too many
  read [0x23, 0] = none && read [0x0D, 0x03] = none && read [0x0D, 0x03, 0x31] 0x10FFFE = some ([⟨0x10FFFE, 0x10FFFF⟩], 3)

#guard sets_of_the_text

/-- spec 064 FR25: every set comes back from every kind of tree, and with a bias. -/
def sets_come_back : Bool :=
  let sets : List Numbers := [.of [0], .of [5], [⟨0, 0x10FFFF⟩], [⟨0x20, 0x7E⟩, ⟨0xA0, 0xFF⟩, ⟨0x4E00, 0x9FFF⟩], .of [0x10FFFF], .of [1, 3, 5, 7, 9, 31, 32, 33, 1023, 1024]]
  sets.all fun s => (List.range 4).all fun kind => (ok (BitSet.decode (.ofFile (BitSet.encode s kind)) 0)).any fun (back, size) => back = s && size = (BitSet.encode s kind).size

#guard sets_come_back

/-- The table of examples for "Check entry intersection" (§4.3): what each entry covers, its children, whether it needs all of them, what is wanted, and whether they intersect. -/
def intersections : List (NewEntry × Definition × Bool) :=
  let points (l : List Nat) : Definition := { codePoints := .of l }
  [({ definition := points [1, 2, 3] }, points [2], true), ({ definition := points [4, 5, 6] }, points [2], false),
   ({ definition := points [1, 2, 3] }, { codePoints := .of [2], features := [.of "smcp"] }, true), ({ definition := points [1, 2, 3] }, { features := [.of "smcp"] }, false),
   ({ definition := points [1, 2, 3], children := [1] }, points [5], false), ({ children := [0, 1], isConjunctive := true }, points [2], false),
   ({ children := [0, 1], isConjunctive := true }, points [2, 6], true)]

/-- spec 064 FR25: these examples, by a patch map that is written and read. -/
def intersections_of_the_text : Bool :=
  match ok (PatchMap.read (.ofFile (writeMap 1 3 (templateOf "p" 128) (intersections.map (·.1))))) with
  | none => false
  | some m => m.entries.length = 7 && m.entries.map (·.definition) = intersections.map (·.1.definition) &&
      intersections.zipIdx.all fun ((_, wanted, isMet), k) => m.intersects (.some wanted) k = isMet

#guard intersections_of_the_text

/-! ## A patch map with all of its fields -/

/-- Entries with every optional field: features and design space, children, several identifiers up and down, a format of its own, and characters from below and above 0x10000. -/
def full : List NewEntry := [
  { definition := { codePoints := [⟨0x41, 0x5A⟩], features := [.of "liga", .of "smcp"], space := [⟨.of "wght", 0x640000, 0x3840000⟩, ⟨.of "slnt", -0xA0000, 0⟩] } },
  { definition := { codePoints := [⟨0x1F600, 0x1F64F⟩] }, ids := [.number 7, .number 3, .number 9], format := some 2 },
  { children := [0, 1], isConjunctive := true, isIgnored := true }, { definition := { codePoints := [⟨0, 9⟩] } }]

/-- spec 064 FR25: they are read as they were written, and their addresses follow each other from the last identifier on. -/
def maps_come_back : Bool :=
  match ok (PatchMap.read (.ofFile (writeMap 0x0123456789ABCDEF0123456789ABCDEF 1 (templateOf "p/" 128) full (some 77) none))) with
  | none => false
  | some m => m.compatibilityId = 0x0123456789ABCDEF0123456789ABCDEF && m.cffCharStringsOffset = some 77 && m.cff2CharStringsOffset = none &&
      m.entries.map (·.definition) = full.map (·.definition) && m.entries.map (·.children) = [[], [], [0, 1], []] && m.entries.map (·.isIgnored) = [false, false, true, false] &&
      m.entries.map (·.format) = [.tableKeyed .full, .tableKeyed .partially, .tableKeyed .full, .tableKeyed .full] &&
      -- 1; 7, 3 and 9; 10; 11
      m.entries.map (·.urls) = [["p/04"], ["p/0S", "p/0C", "p/14"], ["p/18"], ["p/1C"]].map (·.map String.toUTF8)

#guard maps_come_back

/-- spec 064 FR25: identifiers that are bytes stand in a block of their own, and an entry without one has that of the entry before it. -/
def names_of_patches : Bool :=
  let entries : List NewEntry := [{ ids := [.bytes "baz".toUTF8, .bytes "z".toUTF8] }, {}, { ids := [.bytes .empty] }]
  (ok (PatchMap.read (.ofFile (writeMap 5 3 (templateOf "f" 128) entries)))).any fun m => m.entries.map (·.urls) = [["fC9GNK", "fF8"], ["fF8"], ["f"]].map (·.map String.toUTF8)

#guard names_of_patches

/-- spec 064 FR25: half of a number below 0 is the next one below, as `floor` says, and towards 0 for the client that Chromium has; one above 0 has the same half for both. -/
def halves_of_numbers_below_0 : Bool :=
  let map := writeMap 1 1 (templateOf "a" 128) [{ ids := [.number 5] }, { ids := [.number 3, .number 9] }, { ids := [.number 20, .number 21] }]
  let numbers (client : Client) := (ok (PatchMap.read (.ofFile map) client)).map fun m => m.entries.map (·.urls)
  let urls (all : List (List Nat)) := some (all.map (·.map fun n => (Template.expand (.ofFile (templateOf "a" 128)) (.number n)).toOption.getD .empty))
  -- everything behind the number below 0 is moved with it
  numbers {} = urls [[5], [3, 9], [20, 21]] && numbers chromium = urls [[5], [4, 10], [21, 22]] &&
    [-5, -4, -3, -1, 0, 3].map ({} : Client).half = [-3, -2, -2, -1, 0, 1] && [-5, -4, -3, -1, 0, 3].map chromium.half = [-2, -2, -1, 0, 0, 1]

#guard halves_of_numbers_below_0

/-- spec 064 FR25: the order of what is common, for a client that takes the largest: characters, features, then the axes by their names and how long each is; parts that overlap count once. Of equal ones the lower number is first. -/
def what_is_larger : Bool :=
  let space (l : List (String × Int × Int)) : List Segment := l.map fun (t, a, b) => ⟨.of t, a, b⟩
  let one (d : Definition) (index : Nat := 0) (isSecond : Bool := false) : Candidate := { (default : Candidate) with covers := d, index, isSecond }
  let larger (a b : Candidate) := a.isLarger .everything b
  let some_ : Definition := { codePoints := .of [1, 2] }
  larger (one some_) (one { codePoints := .of [9], features := [.of "liga", .of "smcp"] }) && larger (one { some_ with features := [.of "liga"] }) (one { some_ with space := space [("wght", 0, 900)] }) &&
    ({ space := space [("wght", 0, 10), ("wdth", 5, 5), ("wght", 5, 20)] } : Definition).size = (0, 0, [((Tag.of "wdth").code, 0), ((Tag.of "wght").code, 20)]) &&
    -- an axis whose name comes later is larger than any length of one before it
    larger (one { space := space [("wght", 0, 1)] }) (one { space := space [("wdth", 0, 900)] }) && larger (one { space := space [("wdth", 0, 1), ("wght", 0, 1)] }) (one { space := space [("wdth", 0, 1)] }) &&
    larger (one some_ 2) (one some_ 3) && !larger (one some_ 3 true) (one some_ 2) && larger (one some_ 2 true) (one some_ 2)

#guard what_is_larger

/-- spec 064 FR25: what makes a map no map: another format of the table or of the patches, a child that comes later, an identifier below 0, an axis that ends before it begins, and a
table that ends too early. -/
def maps_that_are_refused : Bool :=
  let isRead (b : ByteArray) := (ok (PatchMap.read (.ofFile b))).isSome
  let plain := writeMap 1 3 (templateOf "p" 128) [{}]
  isRead plain && !isRead (plain.set! 0 1) && !isRead (plain.set! 21 4) && !isRead (writeMap 1 3 (templateOf "p" 128) [{ children := [0] }]) &&
    !isRead (writeMap 1 3 (templateOf "p" 128) [{ definition := { space := [⟨.of "wght", 2, 1⟩] } }]) && !isRead (writeMap 1 3 (templateOf "p" 128) [{ format := some 0 }]) &&
    !isRead (writeMap 1 3 (templateOf "p" 134) [{}]) && !isRead (plain.extract 0 (plain.size - 1)) &&
    -- a delta of -4 after 0 is an identifier of -1
    !isRead ((plain.set! (plain.size - 1) 4) ++ [0xFF, 0xFF, 0xFC].toByteArray)

#guard maps_that_are_refused

/-! ## A font that is brought up -/

def triangles : ByteArray := Woff.Test.triangles

/-- The triangle as three patches would find it: `glyf` without the data of glyphs 1 and 2, whose patches are for the characters A and B, and a map of them. -/
def patchOf (glyph : Nat) (data : ByteArray) : ByteArray :=
  writeGlyphKeyed Woff.Test.brotliOf 1 { glyphIds := [glyph], tables := [.of "glyf"], data := [[data]] }

def urlOf (n : Nat) : ByteArray := (Template.expand (.ofFile (templateOf "p" 128)) (.number n)).toOption.getD .empty

/-- The data of a glyph in the whole font. -/
def dataOf (glyph : Nat) : ByteArray := Except.toOption (do
  let some g ← (← Font.ofFile triangles).glyphs? | throw "no glyphs"
  return (← g.bytes glyph).toByteArray) |>.getD .empty

/-- The font without any glyphs, with a patch for each of the two characters. -/
def start : ByteArray := Except.toOption (do
  let f ← Font.ofFile triangles
  let tables := (← tablesOf f).map fun (tag, data) => if tag = .of "glyf" then (tag, ByteArray.empty) else if tag = .of "loca" then (tag, (List.replicate data.size (0 : UInt8)).toByteArray) else (tag, data)
  let map := writeMap 1 3 (templateOf "p" 128) [{ definition := { codePoints := .of [0x41] } }, { definition := { codePoints := .of [0x42] } }]
  return fontWith f.sfntVersion (tables ++ [(.of "IFT ", map)])) |>.getD .empty

def load (url : ByteArray) : Loaded := if url = urlOf 1 then some (patchOf 1 (dataOf 1)) else if url = urlOf 2 then some (patchOf 2 (dataOf 2)) else none

def outlines (font : ByteArray) : List (Option (Outline Rat)) := Woff.Test.outlines font

/-- spec 064 FR25: the font has the glyphs that were asked for and no others; asked for all, it has every table of the whole font, whatever the order. -/
def a_font_is_brought_up : Bool :=
  let wanted (l : List Nat) : Target := .some { codePoints := .of l }
  let all := outlines triangles
  let (one, first) := extended load start (wanted [0x41])
  let (both, second) := extended load one (wanted [0x41, 0x42])
  let (whole, third) := fullyExpanded load start
  start.size > 0 && first = .complete && second = .complete && third = .complete && outlines start = [all[0]!, some {}, some {}] && outlines one = [all[0]!, all[1]!, some {}] &&
    outlines both = all && outlines whole = all && both = whole && ok (isEquivalent whole triangles) = some true && ok (isConsistent load start .everything) = some true &&
    ok (isValid load start [.everything, wanted [0x42], wanted [0x43]]) = some true &&
    -- nothing to do for a character that no entry has, and for a font that is not incremental
    (extended load start (wanted [0x43])).1 = start && extended load triangles .everything = (triangles, .complete)

#guard a_font_is_brought_up

/-- spec 064 FR25: a patch that can't be loaded ends the extension only when no other one is left, and then what is there can still be shown; a patch for another font and one with
too much data are errors. -/
def patches_that_fail : Bool :=
  let (one, end_) := extended (fun url => if url = urlOf 2 then none else load url) start .everything
  let other := fun _ => some (writeGlyphKeyed Woff.Test.brotliOf 2 { glyphIds := [1], tables := [.of "glyf"], data := [[dataOf 1]] })
  let long := fun _ => some ((patchOf 1 (dataOf 1)).set! 28 5)
  outlines one = [(outlines triangles)[0]!, (outlines triangles)[1]!, some {}] && end_ ≠ .complete && (extended other start .everything) = (start, .failed (.broken "a patch for another font")) &&
    (extended long start .everything) = (start, .failed (.broken "a patch that is longer than it says"))

#guard patches_that_fail

/-- A patch of whole tables from the font without glyphs to the whole one, which replaces two, takes one away and changes none by its old bytes. -/
def tablePatch : ByteArray := Except.toOption (do
  let all ← tablesOf (← Font.ofFile triangles)
  let own (tag : String) := ((all.find? (·.1 = .of tag)).map (·.2)).getD .empty
  let whole (tag : String) := (Tag.of tag, 1, (own tag).size, Woff.Test.brotliOf (own tag))
  -- of two patches for one table the first counts
  return writeTableKeyed 1 [whole "glyf", whole "loca", (.of "IFT ", 2, 0, .empty), (.of "glyf", 2, 0, .empty)]) |>.getD .empty

/-- spec 064 FR25: a patch of tables gives the whole font, and none when it is for another font, is longer than it says or has something behind its streams. -/
def tables_are_patched : Bool :=
  let font := start
  (ok (applyTableKeyed font tablePatch 1)).any (fun f => outlines f = outlines triangles && ok (isEquivalent f triangles) = some true) && ok (applyTableKeyed font tablePatch 2) = none &&
    ok (applyTableKeyed triangles tablePatch 1) = none && ok (applyTableKeyed font (tablePatch.push 0) 1) ≠ none

#guard tables_are_patched

/-! ## Orders of patches -/

/-- A font with a patch of tables for A and one for B, either of which can come first. Each leaves another map, whose patch brings what the other one has: A brings the table `aaaa` and B the table `bbbb`. The second one
of them brings `aaaa` with this byte. -/
def crossing (second : UInt8) : ByteArray × (ByteArray → Loaded) :=
  let map (id : Nat) (entries : List (Nat × Nat)) := writeMap id 2 (templateOf "p" 128) (entries.map fun (c, n) => { definition := { codePoints := .of [c] }, ids := [.number n] })
  let whole (tag : String) (data : ByteArray) := (Tag.of tag, 1, data.size, Woff.Test.brotliOf data)
  let gone := (Tag.of "IFT ", 2, 0, ByteArray.empty)
  let font := Except.toOption (do
    let f ← Font.ofFile triangles
    return fontWith f.sfntVersion ((← tablesOf f) ++ [(.of "IFT ", map 1 [(0x41, 1), (0x42, 2)])])) |>.getD .empty
  (font, fun url =>
    if url = urlOf 1 then some (writeTableKeyed 1 [whole "aaaa" ⟨#[1]⟩, whole "IFT " (map 2 [(0x42, 3)])])
    else if url = urlOf 2 then some (writeTableKeyed 1 [whole "bbbb" ⟨#[2]⟩, whole "IFT " (map 3 [(0x41, 4)])])
    else if url = urlOf 3 then some (writeTableKeyed 2 [whole "bbbb" ⟨#[2]⟩, gone])
    else if url = urlOf 4 then some (writeTableKeyed 3 [whole "aaaa" ⟨#[second]⟩, gone]) else none)

/-- The font without glyphs and without variations, with a patch of glyphs for each of the two tables. -/
def twoTables : ByteArray × (ByteArray → Loaded) :=
  let varying := Except.toOption (do
    let f ← Font.ofFile triangles
    let some b ← f.table? (.of "gvar") | throw "no variations"
    let start ← b.u32 16
    let (first, last) := (2 * (← b.u16 22), 2 * (← b.u16 24))
    let data := (← b.sub (start + first) (last - first)).toByteArray
    let old ← newGvar f [1] [.empty]
    let tables := (← tablesOf (← Font.ofFile start_)).map fun (tag, table) => (tag, (old.lookup tag).getD table)
    return (fontWith f.sfntVersion tables, data)) |>.getD (.empty, .empty)
  (varying.1, fun url => if url = urlOf 1 then some (patchOf 1 (dataOf 1))
    else if url = urlOf 2 then some (writeGlyphKeyed Woff.Test.brotliOf 1 { glyphIds := [1], tables := [.of "gvar"], data := [[varying.2]] }) else none)
where start_ : ByteArray := start

/-- A font without glyphs with a patch of tables for A and, by its second map, one of glyphs. The first one, 3, brings a map whose second entry has its own address again, and behind it that of the first entry, 2. That
one brings a map with one entry that would take the use of all others, and whose address is that of a patch that was applied. -/
def selecting : ByteArray × (ByteArray → Loaded) :=
  let map (id format : Nat) (entries : List (List Nat)) := writeMap id format (templateOf "p" 128) (entries.map fun ids => { definition := { codePoints := .of [0x41] }, ids := ids.map .number })
  let whole (data : ByteArray) := (Tag.of "IFT ", 1, data.size, Woff.Test.brotliOf data)
  let font := Except.toOption (do
    let f ← Font.ofFile start
    let tables := (← tablesOf f).filter (·.1 ≠ .of "IFT ")
    return fontWith f.sfntVersion (tables ++ [(.of "IFT ", map 1 1 [[3]]), (.of "IFTX", map 9 3 [[8]])])) |>.getD .empty
  (font, fun url =>
    if url = urlOf 3 then some (writeTableKeyed 1 [whole (map 2 2 [[2], [3, 2]])])
    else if url = urlOf 2 then some (writeTableKeyed 2 [whole (map 3 1 [[2]])])
    else if url = urlOf 8 then some (writeGlyphKeyed Woff.Test.brotliOf 9 { glyphIds := [1], tables := [.of "glyf"], data := [[dataOf 1]] }) else none)

/-- spec 064 FR25: Chromium's client selects an entry again when patches have come. It was about to apply the patch of glyphs, and finds another patch of tables first, behind which that one is of no use. A client that
applies what it has selected has the glyph, and so has that of the text, which never comes to an entry whose patch was applied. -/
def selected_when_patches_have_come : Bool :=
  let (font, load) := selecting
  let ends (client : Client) := let (p, end_) := extend load (.some { codePoints := .of [0x41] }) 20 { font, client }; (p.asked, end_, (outlines p.font)[1]!)
  let whole := (outlines triangles)[1]!
  ends chromium = ([3, 8, 2].map urlOf, .complete, some {}) && ends { chromium with selectsAgain := false } = ([3, 8, 2].map urlOf, .complete, whole) &&
    ends {} = ([3, 2, 8].map urlOf, .complete, whole)

#guard selected_when_patches_have_come

/-- spec 064 FR25: an encoding is consistent when every order ends with the same tables (§7, 2), wherever they are in the file: two patches for different tables, and two for A and for B whose intersections are within
no other one, so that either can be selected (§4.4, step 4). When the second way ends with another table it is not. -/
def orders_of_patches : Bool :=
  let both : Target := .some { codePoints := .of [0x41, 0x42] }
  let (font, load) := crossing 1
  let (other, loadOther) := crossing 9
  let (glyphs, loadGlyphs) := twoTables
  let ends (p : ByteArray × (ByteArray → Loaded)) := (ok (explored p.2 p.1 both)).map fun e => (e.rounds.length, e.ends.length)
  ends (crossing 1) = some (4, 1) && ok (isConsistent load font both) = some true && ok (isValid load font [both, .everything, .some { codePoints := .of [0x42] }]) = some true &&
    ends (crossing 9) = some (4, 2) && ok (isConsistent loadOther other both) = some false && ok (isValid loadOther other [both]) = some false &&
    glyphs.size > 0 && ok (isConsistent loadGlyphs glyphs both) = some true && ok (isValid loadGlyphs glyphs [both]) = some true &&
    -- a patch that isn't there is an error in every order, and more patches than are tried are no answer
    ok (isValid (fun _ => none) font [both]) = some false && ok (isConsistent load font both 1) = none &&
    -- an order that ends with an error, beside one that ends with a font: a patch for B that is for another font, whether it comes first or last
    [2, 4].all fun n => ok (isConsistent (fun url => if url = urlOf n then load (urlOf 3) else load url) font both) = some false

#guard orders_of_patches

/-- spec 064 FR25: both patch maps have to be valid, and only then it counts that a font has no `IFT ` and so is not incremental (§4.3, step 2). -/
def a_broken_map_alone : Bool :=
  let with_ (map : ByteArray) : ByteArray := Except.toOption (do let f ← Font.ofFile triangles; return fontWith f.sfntVersion ((← tablesOf f) ++ [(.of "IFTX", map)])) |>.getD .empty
  let good := with_ (writeMap 1 3 (templateOf "p" 128) [{}])
  let broken := with_ ⟨#[1]⟩
  extended load good .everything = (good, .complete) && (extended load broken .everything).1 = broken && (extended load broken .everything).2 ≠ .complete

#guard a_broken_map_alone

/-! ## Selection and privacy -/

/-- The first map of Example 1 (Appendix B): patches of tables for the small letters, the capitals, the digits, both kinds of letters, and everything. -/
def example1 : PatchMap where
  compatibilityId := 1
  entries := [[⟨0x61, 0x7A⟩], [⟨0x41, 0x5A⟩], [⟨0x30, 0x39⟩], [⟨0x41, 0x5A⟩, ⟨0x61, 0x7A⟩], [⟨0x30, 0x39⟩, ⟨0x41, 0x5A⟩, ⟨0x61, 0x7A⟩]].zipIdx.map fun (codePoints, k) =>
    { definition := { codePoints }, urls := [s!"0{k + 1}.tk".toUTF8], format := .tableKeyed .partially }

/-- And its second one, with patches of glyphs. -/
def example1x : PatchMap where
  compatibilityId := 2
  entries := [⟨0x61, 0x6D⟩, ⟨0x6E, 0x7A⟩, ⟨0x41, 0x4D⟩, ⟨0x4E, 0x5A⟩, ⟨0x30, 0x39⟩].zipIdx.map fun ((i : Interval), k) => { definition := { codePoints := [i] }, urls := [s!"0{k + 1}.gk".toUTF8] }

/-- spec 064 FR25: Appendix B, Example 1, its first round: for "f" and "P" six entries intersect, 04.tk is applied first, and the two patches of glyphs can be asked for at once. -/
def the_first_round_of_the_example : Bool :=
  let target : Target := .some { codePoints := .of [0x66, 0x50] }
  let all := candidates [(false, example1), (true, example1x)] target []
  let names (l : List ByteArray) := l.map fun b => (String.fromUTF8? b).getD ""
  names (all.map (·.url)) = ["01.tk", "02.tk", "04.tk", "05.tk", "01.gk", "04.gk"] &&
    (ok (choose all target (fun _ => false) (fun _ => false))).any (·.any fun c => names [c.next.url] = ["04.tk"] && c.others = [] && names c.optional = ["01.gk", "04.gk"]) &&
    -- when 05.tk is on its way already it is the only one that is looked at
    (ok (choose all target (· = "05.tk".toUTF8) (fun _ => false))).any (·.any fun c => names [c.next.url] = ["05.tk"])

#guard the_first_round_of_the_example

/-- spec 064 FR25: Appendix B, Example 2: the patch for the forms after a variation selector is asked for only when a letter and the selector are there, and the three conditions of §8.2
have groups of 4, 1 and 2. -/
def children_and_groups : Bool :=
  let entry (first last : Nat) (isIgnored := false) : Entry := { definition := { codePoints := [⟨first, last⟩] }, isIgnored, urls := [[first.toUInt8].toByteArray] }
  let m : PatchMap := { compatibilityId := 1, entries := [entry 0x61 0x6D, entry 0x6E 0x7A, entry 0xFE00 0xFE00 true, { children := [0, 2], isConjunctive := true, urls := [[3].toByteArray] }, { children := [1, 2], isConjunctive := true, urls := [[4].toByteArray] }] }
  let which (l : List Nat) := (candidates [(false, m)] (.some { codePoints := .of l }) []).map (·.index)
  let single (n : Nat) : Entry := { definition := { codePoints := [⟨n, n⟩] } }
  let groups : PatchMap := { compatibilityId := 1, entries := [entry 0x41 0x44, single 0x41, single 0x42, single 0x43, single 0x44, { children := [1, 2, 3, 4], isConjunctive := true }, entry 0x45 0x46, { children := [0, 6], isConjunctive := true }] }
  which [0x66] = [0] && which [0x66, 0xFE00] = [0, 3] && which [0xFE00] = [] && groups.groupSizes = #[4, 1, 1, 1, 1, 1, 2, 2].map some && groups.tooTelling = [1, 2, 3, 4, 5, 6, 7]

#guard children_and_groups

/-- spec 064 FR25: more groups (§8.2): the same two characters twice are two, and not four; of several children of which one is enough all items count together; a feature beside characters is a group of its own; and an
entry that asks for nothing tells nothing, so neither does one for which it is enough. -/
def groups_of_children : Bool :=
  let points (l : List Nat) : Entry := { definition := { codePoints := .of l } }
  let any (l : List Nat) : Entry := { children := l }
  let all (l : List Nat) : Entry := { children := l, isConjunctive := true }
  let m : PatchMap := { compatibilityId := 1, entries := [points [1, 2], points [1, 2], any [0, 1], {}, any [0, 3], all [0, 3], points [1, 2, 3, 4], any [0, 6], points [5, 6], any [0, 8],
    { definition := { codePoints := .of [1, 2, 3, 4], features := [.of "smcp"] } }, all [0, 8], any [6, 11]] }
  m.groupSizes = #[some 2, some 2, some 2, none, none, some 2, some 4, some 4, some 2, some 4, some 1, some 2, some 4] && m.tooTelling = [0, 1, 2, 5, 8, 10, 11] && m.tooTelling 3 = [0, 1, 2, 5, 8, 10, 11] &&
    m.tooTelling 2 = [10]

#guard groups_of_children

/-- spec 064 FR25: which parts of a text can be shown (§4.6), with a character map that has A and B, while the glyph of B isn't there yet; and the request for a patch (§4.3). -/
def what_can_be_shown : Bool :=
  let glyph (c : Nat) : Read Nat := return if c = 0x41 then 1 else if c = 0x42 then 2 else 0
  let letters (l : List Nat) : List Letter := l.map ({ character := · })
  let one := (extended load start (.some { codePoints := .of [0x41] })).1
  ok (do shown (← Font.ofFile one) glyph [letters [0x41, 0x41], letters [0x41, 0x42], letters [0x43], []]) = some [true, false, false, true] &&
    ok (do supportedSpans (← Font.ofFile one) glyph (letters [0x41, 0x41, 0x42, 0x41, 0x43, 0x43, 0x41]).toArray) = some [(0, 1), (3, 3), (6, 6)] &&
    requestFor (fun input base => some (base ++ input)) "https://a.b/" "p04".toUTF8 = some { url := "https://a.b/p04", referrer := "https://a.b/" } && requestFor (fun _ _ => none) "" "p".toUTF8 = none &&
    [Body.bytes "x".toUTF8, .null, .failure].map Body.loaded = [some "x".toUTF8, some .empty, none]

#guard what_can_be_shown

end Fonts.Incremental.Test
