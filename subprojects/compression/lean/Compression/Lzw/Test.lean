import Compression.Lzw.Laws
import Compression.Test

/-!
# Tests of LZW

Codes that the kernel expands. For a minimum code size of 2, 4 is the Clear code, 5 End of Information, and 6 the first entry of
the table. What the browsers do with codes that the table does not have was seen in Chromium 159.0.8154.112, Firefox 162.0.2 and
WebKit 2413 on Dec 28 2026, as images whose rows are a pixel each.
-/

namespace Compression.Lzw.Test

open Compression.Test (stream)

/-- What codes of three bits, or of as many as they say, stand for: how that ends, and the values. -/
def ending (codes : List (Nat × Nat)) (rules : Rules := .standard) (size : Nat := 2) (memory : Table := #[])
    (area : Option Nat := none) : End Error × List UInt8 :=
  let d := decode size (stream codes) {} rules memory area
  (d.ended, d.output.toList)

/-- spec 062 FR1: a code may stand for the entry that it makes itself. After End of Information nothing counts, and before it a
decoder asks for more. A stream need not begin with a Clear code (GIF89a, appendix F). -/
theorem series_of_values :
    ending [(4, 3), (1, 3), (2, 3), (6, 3), (5, 4)] = (.done, [1, 2, 1, 2]) ∧
    ending [(4, 3), (1, 3), (6, 3), (5, 3)] = (.done, [1, 1, 1]) ∧
    ending [(1, 3), (2, 3), (6, 3), (5, 4), (1, 4)] = (.done, [1, 2, 1, 2]) ∧
    ending [(4, 3), (1, 3), (2, 3), (4, 3), (3, 3), (5, 3)] = (.done, [1, 2, 3]) ∧
    ending [(4, 3), (1, 3), (2, 3), (6, 3), (3, 4)] = (.needsInput, [1, 2, 1, 2, 3]) := by
  decide +kernel

/-- spec 062 FR7, FR13: a code above the next one that the table will have, a first code that is no value, and an entry that
leads to itself, which only a decoder that goes on can get. -/
theorem codes_that_the_table_does_not_have :
    let above := [(4, 3), (1, 3), (2, 3), (3, 3), (10, 4), (1, 4), (5, 4)]
    let first := [(4, 3), (1, 3), (2, 3), (3, 3), (4, 4), (7, 3), (1, 3), (6, 3), (5, 4)]
    let itself := [(4, 3), (6, 3), (1, 3), (6, 3)]
    (∀ rules ∈ [Rules.standard, .wuffs], ending above rules = (.error .unknownCode, [1, 2, 3]) ∧
      ending first rules = (.error .firstCode, [1, 2, 3]) ∧ ending itself rules = (.error .firstCode, [])) ∧
    ∀ rules ∈ [Rules.firefox, .webkit], ending above rules = (.done, [1, 2, 3, 3, 3, 1]) ∧
      ending first rules = (.done, [1, 2, 3, 3, 1, 2, 3, 1]) ∧ ending itself rules = (.error .endlessSeries, [0, 1]) := by
  decide +kernel

/-- spec 062 FR13: the images of a file in Firefox have one table, one after the other, and in the others each has its own. The
first image here is 1, 2, 3 and has the entries 6 and 7 in the end, which stand for 1, 2 and for 2, 3. The second one begins
with the code 6, which is no value: it stands for the last one, 2. The third has a minimum code size of 3, so that 6 is a value,
and 10 the first code of its table: that is no entry yet, and the table that it begins with has none there. -/
theorem images_of_a_file :
    let codes := [(4, 3), (1, 3), (2, 3), (3, 3), (5, 4)]
    let second := [(4, 3), (6, 3), (0, 3), (5, 3)]
    let third := [(8, 4), (6, 4), (8, 4), (10, 4), (9, 4)]
    let image (rules : Rules) (size : Nat) (codes : List (Nat × Nat)) (memory : Table) :=
      expand size (stream codes) {} rules memory
    let all (rules : Rules) (first : Table) :=
      let one := image rules 2 codes first
      let two := image rules 2 second one.table
      let three := image rules 3 third two.table
      [one.output.toList, two.output.toList, three.output.toList]
    all .firefox #[] = [[1, 2, 3], [2, 0], [6, 0]] ∧ all .webkit #[] = [[1, 2, 3], [0, 0], [6, 0]] := by
  decide +kernel

/-- What the images of a file in Firefox come to, one after the other, each by its minimum code size, its codes and how many
values it has. -/
def file : (images : List (Nat × List (Nat × Nat) × Nat)) → (memory : Table) → List (List UInt8)
  | [], _ => []
  | (size, codes, area) :: images, memory =>
    let d := expand size (stream codes) {} .firefox memory (some area)
    d.output.toList :: file images d.table

/-- spec 062 FR13: the table that an image leaves in Firefox is the one of its last value, though the codes after it would
change it: a Clear code and a value more, or another entry. And values are last values of their own again in the next image,
also when an image before had entries in their places. -/
theorem tables_that_images_leave :
    let second := (2, [(4, 3), (7, 3), (0, 3), (5, 3)], 2)
    -- The entry 7 is made by the third value.
    file [(2, [(4, 3), (1, 3), (2, 3), (3, 3), (5, 4)], 3), second] #[] = [[1, 2, 3], [3, 0]] ∧
    file [(2, [(4, 3), (1, 3), (2, 3), (3, 3), (5, 4)], 2), second] #[] = [[1, 2], [0, 0]] ∧
    -- 7 is an entry, then a value, and then the first code of a table again.
    file [(2, [(4, 3), (1, 3), (2, 3), (3, 3), (5, 4)], 3), (3, [(8, 4), (1, 4), (9, 4)], 1), second] #[] =
      [[1, 2, 3], [1], [7, 0]] := by
  decide +kernel

/-- spec 062 FR2, FR13: the table that a decoder begins with can lead to the last place that it has room for, 4,096, and no
further. -/
theorem places_that_memory_leads_to :
    let memory (last : Nat) : Table :=
      ((List.range 4097).map fun c => if c = 6 then ⟨last, 0⟩ else if c = 4096 then ⟨3, 0⟩ else {}).toArray
    let codes := [(4, 3), (6, 3), (7, 3), (5, 3)]
    ending codes .webkit (memory := memory 4096) = (.done, [0, 3, 0, 0, 6]) ∧
    ending codes .webkit (memory := memory 4097) = (.error .endlessSeries, [0]) := by
  decide +kernel

/-- spec 062 FR13: what the rules that go on make of a table that the decoder begins with. Here its entry of 6 leads to the value
3, and the first code is 6: by WebKit's rules that is 0, the last value of a new table. The next code is above the table, so it
stands for the same series, 3 and 0, and the first value of the code before, which is its number, 6. By Firefox's rules the last
value is that of the entry. What WebKit gives for an entry that leads to another one is not compared. -/
theorem memory_leads_on :
    let memory : Table := #[{}, {}, {}, {}, {}, {}, ⟨3, 9⟩]
    let codes := [(4, 3), (6, 3), (7, 3), (5, 3)]
    ending codes .webkit (memory := memory) = (.done, [0, 3, 0, 6]) ∧
    ending codes .firefox (memory := memory) = (.done, [9, 3, 9, 6]) := by
  decide +kernel

/-- spec 062 FR2, FR13: the longest series in Firefox and WebKit, whose codes are all of the places that there are: 4,096
entries, each of which leads to the next one, and a value. When the first value of the code before comes after them, one of them
is too many. -/
def series_through_every_place : Bool :=
  let table : Table := ((List.range 4097).map fun c => ⟨if c = 4096 then 0 else c + 1, c.toUInt8⟩).toArray
  let size (before code : Nat) : Option Nat :=
    let s : State := { table, entry := none, next := 4000, size := 11, mask := 4095, before := some (before, 7) }
    match next .webkit 0 s (stream [(code, 12), (0, 4)]) 0 with
    | .ok (.more p _) _ => some p.size
    | _ => none
  -- By code 3 up to the end; by the code before, which is 3 or 1, and once more its first value.
  size 0 3 == some 4095 && size 3 4001 == some 4096 && size 2 4001 == some 4097 && size 1 4001 == none

#guard series_through_every_place

/-- spec 062 FR13: a code that the table has no entry for is one of zeros in Firefox, the first value and what leads there too. And the place of the Clear code keeps what an image before has put there, for it is no value: here an image of a size of 1, whose first entry is 4, comes before one of a size of 2, whose Clear code that is. -/
theorem entries_that_nobody_made :
    ending [(7, 3), (7, 3)] .firefox = (.needsInput, [0, 0, 0, 7]) ∧
    ending [(7, 3), (7, 3)] .firefox (memory := #[⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 9⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 8⟩]) = (.needsInput, [8, 0, 9, 8, 7]) := by
  decide +kernel

/-- spec 062 FR2: how many bytes of an image's codes are used: all that End of Information ends in, here after 24, 9 and 15 bits with another byte behind them, and none when the code size is none that the decoder takes. -/
theorem bytes_that_codes_take :
    let used (codes : List Nat) (size : Nat) := (decode size (stream (codes.map (·, 3) ++ [(0, 16)]))).used
    used [4, 4, 4, 4, 4, 4, 4, 5] 2 = 3 ∧ used [4, 4, 5] 2 = 2 ∧ used [4, 4, 4, 4, 5] 2 = 2 ∧ used [4, 4, 5] 12 = 0 := by
  decide +kernel

/-- spec 062 FR1, FR2: when an image has all of its values, what follows is not looked at, and a series that has too many is
cut. -/
theorem an_image_ends_with_its_last_value :
    let codes := [(4, 3), (1, 3), (2, 3), (6, 3), (15, 4)]
    ending codes = (.error .unknownCode, [1, 2, 1, 2]) ∧ ending codes (area := some 4) = (.done, [1, 2, 1, 2]) ∧
    ending codes (area := some 3) = (.done, [1, 2, 1]) ∧ ending codes (area := some 0) = (.done, []) ∧
    ending codes (area := some 5) = (.error .unknownCode, [1, 2, 1, 2]) := by
  decide +kernel

/-- spec 062 FR7, FR13: the minimum code sizes that decoders take, which an image has before its values, and so also when it has
none of them. -/
theorem code_sizes_by_rules :
    let taken (rules : Rules) (area : Option Nat) :=
      (List.range 14).filter fun size => (ending [] rules size (area := area)).1 ≠ .error .codeSize
    ∀ area ∈ [none, some 0], taken .standard area = [2, 3, 4, 5, 6, 7, 8] ∧ taken .wuffs area = List.range 9 ∧
      taken .firefox area = List.range 13 ∧ taken .webkit area = List.range 12 := by
  decide +kernel

/-- spec 062 FR13: below a code size of 2, which GIF89a does not have, codes get longer one code sooner in Wuffs than elsewhere.
In the others the mask of a code gets a gap: when it is the number 11, the bits 001 of a code and the first bit of the next one,
which is 1, are the code 8 and not 4. Above a size of 8, values lose their upper bits. -/
theorem codes_of_other_sizes :
    ending [(2, 2), (0, 2), (1, 3), (1, 3), (0, 3), (3, 3)] .wuffs 1 = (.done, [0, 1, 1, 0]) ∧
    ∀ rules ∈ [Rules.firefox, .webkit],
      ending [(0, 2), (1, 2), (1, 2), (0, 2), (1, 2), (4, 3), (3, 3)] rules 1 = (.done, [0, 1, 1, 0, 1, 1, 1]) ∧
      ending [(512, 10), (200, 10), (300, 10), (513, 10)] rules 9 = (.done, [200, 44]) := by
  decide +kernel

/-- spec 062 FR1: a table that is full stays as it is, with codes of 12 bits, until a Clear code (cover sheet). After the first
value every other one makes an entry, so the last one, 4,095, stands for the values 4,089 and 4,090. The decoders that go on do
the same. -/
def a_full_table_stays : Bool :=
  [Rules.standard, .wuffs, .firefox, .webkit].all fun rules =>
    let values := (List.range 6000).map fun i => (i % 4, min 12 (Nat.log2 (i + 5) + 1))
    let d := expand 2 (stream ([(4, 3)] ++ values ++ [(4095, 12), (4095, 12), (4, 12), (1, 3), (5, 3)])) {} rules
    d.ended == .done && d.output.size == 6005 && d.output.extract 0 6 == ⟨#[0, 1, 2, 3, 0, 1]⟩ &&
      -- No code of 12 bits stands for a 4,097th entry, and there is none.
      d.output.extract 6000 6005 == ⟨#[1, 2, 1, 2, 1]⟩ && d.table.size == 4096

#guard a_full_table_stays

end Compression.Lzw.Test
