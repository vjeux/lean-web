import Fonts.FileTest
import Fonts.Variations.Metrics
import Fonts.Variations.Tuple

/-!
# Small stores of deltas, in the kernel
-/

namespace Fonts.VariationsTest

open Fonts.FileTest

/-- A place in the variation space. -/
def tuple (coordinates : List Int) : Tuple := ⟨⟨window (words coordinates), 0, coordinates.length, F2DOT14⟩⟩

/-- A store with two regions of one axis, whose peaks are 1 and -1, and two parts, the second of which is not there. The first has
two rows of a number of 16 bits and one of 8, or of 32 and 16. -/
def store (isLong : Bool) : List UInt8 :=
  let rows := if isLong then long 0x10000 ++ words [-3] ++ long 0xFFFFFFFE ++ words [5]
    else words [300] ++ [0xFD] ++ words [-2] ++ [5]
  words [1, 0, 16, 2, 0, 32, 0, 0] ++ words [1, 2, 0, 0x4000, 0x4000, -0x4000, -0x4000, 0] ++
    words [2, if isLong then -0x7FFF else 1, 2, 0, 1] ++ rows

/-- spec 064 FR3: a row of a store has its longer numbers first. An item without a row does not vary. -/
theorem rows_of_a_store :
    let delta (isLong : Bool) (outer inner : Nat) (coordinate : Int) := do
      (← ItemVariations.read (window (store isLong)) 1).delta outer inner #[coordinate]
    (delta false 0 0 0x4000).toOption = some 300 ∧ (delta false 0 0 0x2000).toOption = some 150 ∧
    (delta false 0 0 (-0x4000)).toOption = some (-3) ∧ (delta false 0 1 (-0x2000)).toOption = some (5 / 2) ∧
    (delta true 0 0 0x4000).toOption = some 65536 ∧ (delta true 0 1 0x4000).toOption = some (-2) ∧
    (delta true 0 0 (-0x4000)).toOption = some (-3) ∧ (delta false 0 0 0).toOption = some 0 ∧
    ∀ row ∈ [(0, 2), (1, 0), (2, 0), (0xFFFF, 0xFFFF)], (delta false row.1 row.2 0x4000).toOption = some 0 := by
  decide +kernel

/-- spec 064 FR1, FR3: a row can name a region twice, and gets both deltas. A region that the store does not have is a fault. -/
theorem regions_of_a_row :
    let delta (first second : Int) := do
      (← ItemVariations.read (window (words [1, 0, 12, 1, 0, 22, 1, 1, 0, 0x4000, 0x4000, 1, 2, 2, first, second, 9, 30])) 1).delta
        0 0 #[0x2000]
    (delta 0 0).toOption = some (39 / 2) ∧ fault (delta 0 1) = some (.broken "no such region in an item variation store") := by
  decide +kernel

/-- spec 064 FR10: a scalar has a factor from each axis, so the numbers of a font with very many axes get too long. An axis outside of
the region makes it 0 however many there are. -/
theorem scalars_of_many_axes :
    let region (count : Nat) : List RegionAxisCoordinates := List.replicate count ⟨0, 0x3FFF, 0x4000⟩
    let read (count : Nat) (first : Int) (most : Nat := mostBits) :=
      readScalar (region count) (first :: List.replicate (count - 1) 0x1FFF) most
    (read 3 0x1FFF).toOption = some ((0x1FFF / 0x3FFF) * (0x1FFF / 0x3FFF) * (0x1FFF / 0x3FFF)) ∧
    (read 40 0x1FFF).toOption.isSome ∧ fault (read 41 0x1FFF) = some (.limit "digits of a number") ∧
    (read 41 0x1FFF 1100).toOption.isSome ∧ (read 41 (-1)).toOption = some 0 ∧
    -- each factor has 25 bits: 12 and 13, less the first one of each
    (read 3 0x1FFF 75).toOption.isSome ∧ fault (read 3 0x1FFF 74) = some (.limit "digits of a number") := by
  decide +kernel

/-- What a store adds by the algorithm for scalars alone, without the exception for the default. -/
def unguardedDelta (v : ItemVariations) (outer inner : Nat) (instance_ : Array Int) : Read Rat := do
  (← v.row outer inner).foldlM (init := 0) fun sum (k, d) => do
    return sum + regionScalar (← v.region k).toList instance_.toList * d

/-- A store with a region whose peak is at the default, and an item with a delta of 9 there. -/
def centered : Read ItemVariations :=
  ItemVariations.read (window (words [1, 0, 12, 1, 0, 22, 1, 1, 0, 0, 0x4000, 1, 1, 1, 0, 9])) 1

/-- spec 064 FR3: `delta_default` refuses a store that adds the delta of such a region to every instance, the default too (spec 005
FR13). -/
theorem unguardedDelta_is_wrong : ¬ ItemVariations.AddsNothingAtDefault unguardedDelta := by
  intro h
  have nine : (unguardedDelta (centered.toOption.getD default) 0 0 #[0]).toOption = some 9 := by decide +kernel
  cases hd : unguardedDelta (centered.toOption.getD default) 0 0 #[0] with
  | error e => rw [hd] at nine; cases nine
  | ok d =>
    rw [hd] at nine
    cases nine
    exact absurd (h _ _ _ _ (by decide) _ hd) (by decide)

/-- spec 064 FR3: an entry of a map has two numbers in one to four bytes, and the last entry is for all indexes after it. -/
theorem maps_to_rows :
    let get (map : List UInt8) (index : Nat) := do (← DeltaSetIndexMap.read (window map)).get index
    -- one byte, three bits of which are the inner index; three bytes, 16 of whose bits are
    (List.range 4).map (fun k => (get [0, 0x02, 0, 2, 0x0B, 0x25] k).toOption) =
      [some (1, 3), some (4, 5), some (4, 5), some (4, 5)] ∧
    (get [1, 0x2F, 0, 0, 0, 1, 0x02, 0x01, 0x03] 0).toOption = some (2, 0x103) ∧
    fault (get [0, 0, 0, 0] 0) = some (.broken "an empty delta-set index map") ∧
    fault (get [2, 0, 0, 0] 0) = some (.broken "an unknown format of DeltaSetIndexMap") := by
  decide +kernel

/-! ## The examples of the standard -/

/-- spec 064 FR3: the standard's example of a region with a start and an end on two axes: 0.5 × 0.571429 = 0.285714. Coordinates
count in hundredths here. -/
theorem scalar_of_the_standard : regionScalar [⟨30, 70, 100⟩, ⟨15, 50, 100⟩] [50, 35] = 1 / 2 * (4 / 7) := by decide +kernel

/-- spec 064 FR3: the same with 16 bits behind the point after each axis, as FreeType and skrifa have it: 2/7 is 18724.57 of 65536. The default has no deltas there either. -/
theorem scalar_of_engines :
    scalarOf16Bits [⟨30, 70, 100⟩, ⟨15, 50, 100⟩] [50, 35] = 18725 / 65536 ∧
    (∀ rounding ∈ [Rounding.freeType, .skrifa], (rounding.readScalar [⟨30, 70, 100⟩] [50]).toOption = some (1 / 2) ∧ (rounding.readScalar [⟨0, 0, 0⟩] [0]).toOption = some 0) ∧
    (Rounding.exact.readScalar [⟨0, 30, 30⟩] [10]).toOption = some (1 / 3) ∧
    nearest16 (1 / 3) = 21845 / 65536 ∧ nearest16 (3 / 131072) = 2 / 65536 ∧ nearest16 (-3 / 131072) = -2 / 65536 ∧ nearest16 (-1 / 3) = -21845 / 65536 := by
  decide +kernel

/-- A number of 16.16 as bytes, from a number of halves. -/
def halves (n : Nat) : List UInt8 := long (n * 0x8000)

/-- The table `fvar` of the standard's example, with `more` bytes after each record that nobody knows, and with or without the names
of the instances for PostScript. -/
def selawik (more : Nat := 0) (named : Bool := true) : List UInt8 :=
  let rest := List.replicate more 0xEE
  let axis (tag : String) (min default max : Nat) (name : Int) :=
    long (Tag.of tag).code ++ halves min ++ halves default ++ halves max ++ words [0, name] ++ rest
  let instance_ (name : Int) (wght wdth : Nat) (psName : Int) :=
    words [name, 0] ++ halves wght ++ halves wdth ++ (if named then words [psName] else []) ++ rest
  words [1, 0, 16, 2, 2, 20 + more, 4, (if named then 14 else 12) + more] ++
    axis "wght" 600 800 1400 256 ++ axis "wdth" 125 200 300 257 ++
    instance_ 258 800 200 262 ++ instance_ 259 1400 200 263 ++ instance_ 260 800 150 264 ++ instance_ 261 1400 150 265

/-- The axes of a table `fvar`, each with its tag, its three values and its name, and the named instances, each with its name, its
values and its name for PostScript, if it has one. -/
def axesAndInstances (table : List UInt8) : Read (List (List Int) × List (List Int)) := do
  let some space ← (← Font.ofFile (fontFile 0x00010000 [("fvar", table)])).variationSpace? | throw "no fvar"
  let instances ← space.instances.toArray
  let instances ← instances.toList.mapM fun (i : InstanceRecord) => do
    return (i.subfamilyNameID : Int) :: (← i.coordinates.coordinates.toArray).toList ++ i.postScriptNameID.toList.map Int.ofNat
  return (space.axes.toList.map fun a => [a.axisTag.code, a.minValue, a.defaultValue, a.maxValue, a.axisNameID], instances)

/-- spec 064 FR3: the axes and the named instances of the standard's example of `fvar`. Records are as long as the table says, and
the name for PostScript is there only if they are long enough. -/
theorem axes_and_named_instances :
    let one : Int := 0x10000
    let axes : List (List Int) := [[(Tag.of "wght").code, 300 * one, 400 * one, 700 * one, 256],
      [(Tag.of "wdth").code, 125 * one / 2, 100 * one, 150 * one, 257]]
    let all : List (List Int) := [[258, 400 * one, 100 * one, 262], [259, 700 * one, 100 * one, 263],
      [260, 400 * one, 75 * one, 264], [261, 700 * one, 75 * one, 265]]
    (axesAndInstances selawik).toOption = some (axes, all) ∧ (axesAndInstances (selawik 6)).toOption = some (axes, all) ∧
    (axesAndInstances (selawik 0 false)).toOption = some (axes, all.map (·.take 3)) := by
  decide +kernel

/-- spec 064 FR3: the normalized coordinates of an instance of that font: 75 is two thirds of the way from 100 to 62.5, and `avar`
bends each axis by its own correspondences. A value beyond the end of an axis is its end, the last value for a tag counts, and an
axis without a value is at its default. -/
theorem coordinates_of_an_instance :
    let at_ (tables : List (String × List UInt8)) (values : List (String × Int)) := do
      let f ← Font.ofFile (fontFile 0x00010000 (("fvar", selawik) :: tables))
      let some space ← f.variationSpace? | throw "no fvar"
      return (← normalize space (← f.avar?) (values.map fun (t, v) => (.of t, v * 0x10000))).toList
    let bent : List (String × List UInt8) := [("avar", words [1, 0, 0, 2,
      3, -0x4000, -0x4000, 0, 0, 0x4000, 0x4000, 4, -0x4000, -0x4000, -0x2000, -0x1000, 0, 0, 0x4000, 0x4000])]
    (at_ [] [("wght", 700), ("wdth", 75)]).toOption = some [0x4000, -10923] ∧
    (at_ [] [("wght", 550)]).toOption = some [0x2000, 0] ∧ (at_ [] []).toOption = some [0, 0] ∧
    (at_ [] [("wdth", 75), ("wdth", 9999), ("slnt", 5)]).toOption = some [0, 0x4000] ∧
    (at_ bent [("wght", 550), ("wdth", 75)]).toOption = some [0x2000, -8192] := by
  decide +kernel

/-- spec 064 FR3: the 2.14 of a 16.16 is rounded by adding 2 and shifting, so halves go up. -/
theorem roundings_to_2_14 : [1, 2, 5, 6, -1, -2, -3, -6, -7].map toF2Dot14 = [0, 1, 1, 2, 0, 0, -1, -1, -2] := by decide +kernel

/-- spec 064 FR3: a quotient is rounded to the nearest number, halves away from zero, whatever its signs are. -/
theorem roundings_of_quotients :
    [(1, 2), (-1, 2), (1, -2), (-1, -2), (3, 2), (-3, 2), (1, 3), (-1, 3), (2, 3), (-2, 3)].map (fun (a, b) => roundedQuotient a b) =
      [1, -1, -1, 1, 2, -2, 0, 0, 1, -1] := by decide +kernel

/-- spec 064 FR3: the value of `avar` is rounded once. In the standard's example a ratio that is rounded first would give -32766 here,
and -8191 for the 2.14. -/
theorem roundings_of_avar : bend exampleMaps (-49150) = -32767 ∧ toF2Dot14 (bend exampleMaps (-49150)) = -8192 := by decide +kernel

/-- spec 064 FR3: a correspondence of `avar` that does not come after those before it, or goes back, is left out. When it is one of
the three that have to be there, `avar` does nothing on that axis. -/
theorem correspondences_out_of_order :
    let maps (between : List AxisValueMap) := [⟨-0x4000, -0x4000⟩, ⟨0, 0⟩] ++ between ++ [⟨0x4000, 0x4000⟩]
    let half := 0x8000
    bend (maps [⟨0x2000, 0x1000⟩]) half = 0x4000 ∧ bend (maps [⟨0x2000, 0x1000⟩, ⟨0x1000, 0x2000⟩, ⟨0x3000, 0x800⟩]) half = 0x4000 ∧
    bend (maps [⟨0x2000, 0x1000⟩, ⟨0x2000, 0x3000⟩]) half = 0x4000 ∧ bend (maps [⟨0x2000, 0x6000⟩]) half = half ∧
    bend [⟨-0x4000, -0x4000⟩, ⟨0, 0x2000⟩, ⟨0, 0⟩, ⟨0x4000, 0x4000⟩] half = half := by
  decide +kernel

/-! ## Metrics and other values of an instance -/

/-- A font with an axis, and a table whose store has a row for each of these pairs: what it adds at the end of the axis, and at
its other end. `first` is what the table begins with, up to the offset of the store at `place`. -/
def metricsFont (tag : String) (first : List Int) (rows : List (Int × Int)) : ByteArray :=
  let store := words [1, 0, 12, 1, 0, 28] ++ words [1, 2, 0, 0x4000, 0x4000, -0x4000, -0x4000, 0] ++
    words [rows.length, 2, 2, 0, 1] ++ words (rows.flatMap fun (a, b) => [a, b])
  fontFile 0x00010000 [("fvar", axes 1), (tag, words first ++ store)]

/-- spec 064 FR3, FR14: a glyph finds the change of its advance by its own number, or through the map of `HVAR`, whose last entry
is for all glyphs after it. -/
theorem advances_of_an_instance :
    let delta (first : List Int) (glyph : Nat) (coordinate : Int) := do
      let some m ← (← Font.ofFile (metricsFont "HVAR" first [(10, -20), (30, 40), (50, 60)])).hvar? | throw "no HVAR"
      let (outer, inner) ← m.advanceRow glyph
      m.store.delta outer inner #[coordinate]
    -- without a map
    (List.range 4).map (fun g => (delta [1, 0, 0, 20, 0, 0, 0, 0, 0, 0] g 0x4000).toOption) = [some 10, some 30, some 50, some 0] ∧
    (delta [1, 0, 0, 20, 0, 0, 0, 0, 0, 0] 1 (-0x2000)).toOption = some 20 ∧
    -- with one, of two bytes for the glyphs 0 and 1
    (List.range 4).map (fun g => (delta [1, 0, 0, 26, 0, 20, 0, 0, 0, 0, 0x000F, 2, 0x0201] g 0x4000).toOption) =
      [some 50, some 30, some 30, some 30] := by
  decide +kernel

/-- spec 064 FR1, FR14: `HVAR` and `VVAR` have a map for each of the two bearings, and without one a bearing does not vary. -/
theorem maps_of_bearings :
    -- the row of the glyph 0 for the left or top bearing, and of the glyph 1 for the other one
    let rows (m? : Read (Option MetricsVariations)) : Option (List (List (Nat × Nat))) := Except.toOption do
      let some m ← m? | throw "no metrics variations"
      let row (map? : Option DeltaSetIndexMap) (glyph : Nat) : Read (List (Nat × Nat)) := map?.toList.mapM (·.get glyph)
      return [← row m.bearings? 0, ← row m.farBearings? 1]
    let get (left right : Int) := rows do
      (← Font.ofFile (metricsFont "HVAR" [1, 0, 0, 26, 0, 0, 0, left, 0, right, 0x000F, 2, 0x0201] [])).hvar?
    let getV (top bottom : Int) := rows do
      (← Font.ofFile (metricsFont "VVAR" [1, 0, 0, 30, 0, 0, 0, top, 0, bottom, 0, 0, 0x000F, 2, 0x0201] [])).vvar?
    get 0 0 = some [[], []] ∧ get 20 0 = some [[(0, 2)], []] ∧ get 0 20 = some [[], [(0, 1)]] ∧
    getV 24 0 = some [[(0, 2)], []] ∧ getV 0 24 = some [[], [(0, 1)]] := by
  decide +kernel

/-- spec 064 FR3, FR14: a value of the whole font is found by its tag. The records can be longer than the ones that are known. -/
theorem values_of_an_instance :
    let xhgt : List Int := [0x7868, 0x6774]
    let delta (first : List Int) (tag : String) (coordinate : Int) := do
      let some m ← (← Font.ofFile (metricsFont "MVAR" first [(10, -20), (30, 40)])).mvar? | throw "no MVAR"
      m.delta (.of tag) #[coordinate]
    let two := [1, 0, 0, 8, 2, 28, 0x6361, 0x7070, 0, 1] ++ xhgt ++ [0, 0]
    (delta two "xhgt" 0x4000).toOption = some 10 ∧ (delta two "capp" 0x2000).toOption = some 15 ∧
    (delta two "strs" 0x4000).toOption = some 0 ∧
    (delta ([1, 0, 0, 10, 2, 32, 0x6361, 0x7070, 0, 1, 99] ++ xhgt ++ [0, 0, 99]) "xhgt" 0x4000).toOption = some 10 ∧
    fault (delta ([1, 0, 0, 6, 1, 20] ++ xhgt ++ [0, 0]) "xhgt" 0) = some (.broken "an array with less room for a record than ValueRecord needs") := by
  decide +kernel

/-- spec 064 FR1, FR10: a table about variations counts as missing when its major version is not known (`otff#table-version-numbers/29`),
and a format that is not known is a fault. Version 2 of `avar` is not written yet. The axes of `fvar` can have more fields than the ones
that are known, and no fewer. -/
theorem versions_of_variations :
    -- how many of the four tables a font has
    let count (tables : List (String × List UInt8)) : Read Nat := do
      let f ← Font.ofFile (fontFile 0x00010000 tables)
      let _ ← f.variationSpace?
      return [(← f.avar?).isSome, (← f.hvar?).isSome, (← f.vvar?).isSome, (← f.mvar?).isSome].count true
    let read (tables : List (String × List UInt8)) : Option Fault := fault (count tables)
    let one (tag : String) (table : List Int) := read [("fvar", axes 1), (tag, words table)]
    let has (tag : String) (table : List Int) := (count [("fvar", axes 1), (tag, words table)]).toOption
    -- a store with a list of regions for one axis, and no parts
    let store (format : Int) : List Int := [format, 0, 8, 0, 1, 0]
    (∀ major ∈ [0, 1, 2],
      let known := if major = 1 then some 1 else some 0
      has "HVAR" ([major, 0, 0, 20, 0, 0, 0, 0, 0, 0] ++ store 1) = known ∧
      has "VVAR" ([major, 0, 0, 24, 0, 0, 0, 0, 0, 0, 0, 0] ++ store 1) = known ∧
      has "MVAR" ([major, 0, 0, 8, 1, 20, 0x6861, 0x7363, 0, 0] ++ store 1) = known) ∧
    one "HVAR" ([1, 0, 0, 20, 0, 0, 0, 0, 0, 0] ++ store 2) = some (.broken "an unknown format of an item variation store") ∧
    has "avar" [1, 0, 0, 1, 0] = some 1 ∧ has "avar" [3, 0, 0, 1, 0] = some 0 ∧
    one "avar" [2, 0, 0, 1, 0] = some (.unsupported "version 2 of avar (boring-expansion-spec, avar2.md)") ∧
    -- axes of 22, 20 and 18 bytes
    let sized (size : Int) := read [("fvar", words [1, 0, 16, 2, 1, size, 0, 8] ++ List.replicate 22 0)]
    sized 22 = none ∧ sized 20 = none ∧ sized 18 = some (.broken "an array with less room for a record than VariationAxisRecord needs") := by
  decide +kernel

/-- What is said of a table for another number of axes. -/
def otherAxes : Fault := .broken "a table for another number of axes than fvar has"

/-- spec 064 FR1, FR3: the stores of `HVAR`, `VVAR` and `MVAR` have as many axes as `fvar`. The ones here have no items. -/
theorem metrics_and_axes_agree :
    ∀ table ∈ [("HVAR", [1, 0, 0, 20, 0, 0, 0, 0, 0, 0]), ("VVAR", [1, 0, 0, 24, 0, 0, 0, 0, 0, 0, 0, 0]),
        ("MVAR", [1, 0, 0, 8, 1, 20, 0x6861, 0x7363, 0, 0])],
      let read (axisCount : Int) := do
        let store := words [1, 0, 8, 0, axisCount, 0]
        let f ← Font.ofFile (fontFile 0x00010000 [("fvar", axes 2), (table.1, words table.2 ++ store)])
        return ((← f.hvar?).isSome, (← f.vvar?).isSome, (← f.mvar?).isSome)
      (read 2).toOption = some (table.1 == "HVAR", table.1 == "VVAR", table.1 == "MVAR") ∧ fault (read 1) = some otherAxes := by
  decide +kernel

/-- spec 064 FR3: the variations of a table `cvar`: each region has numbers of its own or shares those before it, and one delta
for each. -/
theorem variations_of_control_values :
    let read (bytes : List UInt8) : Read (List (List Int × Option (Array Nat) × Array (Array Int))) := do
      let b := window bytes
      let t ← Cvar.read 1 b
      let shared ← SharedTuples.read 1 0 b
      let all ← readTupleVariations b t.tupleVariationCount t.dataOffset.offset t.tupleVariationHeaders shared.sharedTuples
      all.toList.mapM fun (v : TupleVariation) => do
        let (points, deltas) ← v.deltas 3 1
        return ((← v.region).toList.flatMap fun (r : RegionAxisCoordinates) => [r.startCoord, r.peakCoord, r.endCoord], points, deltas)
    -- two regions: one by its peak that shares the values 0 and 2, one with a start and an end for all three values
    (read (words [1, 0, 0x8000 - 0x10000 + 2, 24, 3, 0x8000 - 0x10000, 0x4000, 5, 0xE000 - 0x10000, 0x1000, 0, 0x2000] ++
      [2, 1, 0, 2, 0x01, 7, 0xF9] ++ [0, 0x02, 1, 2, 3])).toOption =
      some [([0, 0x4000, 0x4000], some #[0, 2], #[#[7, -7]]), ([0, 0x1000, 0x2000], none, #[#[1, 2, 3]])] := by
  decide +kernel

/-- spec 064 FR3: numbers of points are differences in runs of bytes or of 16 bits, their count has one byte or two, and a count
of 0 stands for all points. -/
theorem packed_points :
    let read (bytes : List UInt8) := (readPackedPoints (window bytes) 0).toOption
    read [0] = some (none, 1) ∧ read [3, 1, 2, 5, 0x80, 1, 0] = some (some #[2, 7, 263], 7) ∧
    read [0x80, 2, 1, 4, 4] = some (some #[4, 8], 5) ∧ read [2, 1, 4] = none ∧
    -- a run that goes on beyond the count, of numbers and of deltas
    read [1, 2, 5, 9, 9] = some (some #[5], 3) ∧ (readPackedDeltas (window [3, 1, 2, 3, 4]) 0 2).toOption = some (#[1, 2], 3) := by
  decide +kernel

end Fonts.VariationsTest
