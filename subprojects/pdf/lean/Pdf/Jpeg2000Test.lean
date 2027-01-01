import Pdf.Itu.Gen.Jpeg2000Examples
import Pdf.Jpeg2000.Write

/-!
# Tests of JPEG 2000 (spec 070 FR7)

The examples of T.800's annex J, with every decision of the coder and both filters, and what our own encoder writes in every way that the text has.
-/

namespace Pdf.Jpeg2000Test

open Jpeg2000 Jpeg2000.Encode
open Gen (Kind)

/-! ## The examples of the text -/

/-- How a picture of a component by itself is cut into levels. -/
def levels (wide high count : Nat) : List Area :=
  ((levelsOf ⟨0, 0, wide, high⟩ { levels := count, xcb := 6, ycb := 6, isReversible := true }).map (·.area)).reverse

/-- The sub-bands of a transformed picture, from the lowest one on. -/
def bandsOf {S α : Type} [Store S α] (planes : List (Area × S)) (own : α → Int) : List (Nat × List Int) :=
  planes.zipIdx.flatMap fun ((area, plane), r) =>
    let kinds : List Kind := if r = 0 then [.LL] else [.HL, .LH, .HH]
    kinds.map fun kind =>
      let (x, y) := if r = 0 then (0, 0) else offsetOf kind
      let step := if r = 0 then 1 else 2
      let (wide, high) := ((area.width - x + step - 1) / step, (area.height - y + step - 1) / step)
      (wide, (List.range (wide * high)).map fun i => own (Store.get plane ((step * (i / wide) + y) * area.width + step * (i % wide) + x)))

/-- spec 070 FR7: both filters make of the picture of J.4 the sub-bands of tables J.4 to J.17, and make the picture of what they made. -/
def both_filters_give_the_tables : Bool :=
  let areas := levels 13 17 2
  let picture := Examples.picture.toArray
  let whole := decomposed forward53 areas picture
  let real := decomposed forward97 areas (⟨picture.map Float.ofInt⟩ : FloatArray)
  bandsOf whole id == Examples.reversible && bandsOf real nearest == Examples.irreversible
    && (reconstructed inverse53 whole).2 == picture
    && ((reconstructed inverse97 real).2.data.map nearest) == picture

#guard both_filters_give_the_tables

/-- The decisions that a coder reads from some data, in contexts that are given. -/
def decisionsOf (data : List UInt8) (contexts : List Nat) : List (Nat × Nat) :=
  let data : ByteArray := ⟨data.toArray⟩
  let start := ({ cells := #[], values := #[], contexts := newContexts } : Jpeg2000.Scan).start data 0 data.size
  ((contexts.foldl (init := (([] : List (Nat × Nat)), start)) fun (all, s) context =>
    let (own, s) := s.decision context
    ((context, if own then 1 else 0) :: all, s)).1).reverse

/-- What a block has row by row, with its signs. -/
def valuesOf (decoded : Decoded) (wide high : Nat) : List Int :=
  (List.range (wide * high)).map fun i =>
    let (value, below, isNegative) := decoded.at_ (i % wide) (i / wide)
    Jpeg2000.whole value below isNegative

/-- spec 070 FR7: the codestream of J.10 gives every decision of tables J.22 and J.23, the coefficients that the text makes of them, and its samples, with
nothing that is wrong; and our encoder writes the same decisions. -/
def the_codestream_of_the_text_comes_out : Bool :=
  let data : ByteArray := ⟨Examples.stream.toArray⟩
  -- Where the text says that the data of both blocks are.
  let (first, second) := (Examples.stream.extract 0o125 (0o125 + 6), Examples.stream.extract 0o137 (0o137 + 3))
  let block (high passes : Nat) (own : List UInt8) : Block :=
    { area := ⟨0, 0, 1, high⟩, words := #[{ passes, places := #[(0, own.length)] }] }
  let decoded (kind : Kind) (high passes planes : Nat) (own : List UInt8) : List Int :=
    valuesOf (decodeBlock {} kind ⟨own.toArray⟩ planes (block high passes own)) 1 high
  (decode data 9).toOption.any (fun picture => picture.faults == [] && picture.planes.map (·.values.toList) == #[Examples.samples])
    && decisionsOf first (Examples.firstDecisions.map (·.1)) == Examples.firstDecisions
    && decisionsOf second (Examples.secondDecisions.map (·.1)) == Examples.secondDecisions
    && decoded .LL 5 16 6 first == Examples.firstCoefficients && decoded .LH 4 7 3 second == Examples.secondCoefficients
    && (Encode.block {} .LL 1 5 Examples.firstCoefficients.toArray 100).2.toList.map (·.needs.size) == [16]

#guard the_codestream_of_the_text_comes_out

/-! ## Our own streams -/

/-- A picture with smooth parts, edges and single points. -/
def picture (bits wide high seed : Nat) : Array Int := (Array.range (wide * high)).map fun i =>
  let (x, y) := (i % wide, i / wide)
  let own := if (x + seed) % 11 < 6 then x * 5 + y * 3 + seed else (x * 7919 + y * 104729 + seed) * 2654435761 % 2 ^ 32 / 2 ^ 13
  (own % 2 ^ bits : Nat)

def component : Component := { bits := 8, isSigned := false, dx := 1, dy := 1 }

/-- An image by itself, of one tile and one component. -/
def sized (wide high : Nat) (components : Array Component := #[component]) : Size := { x := wide, y := high, xt := wide, yt := high, components }

/-- Exponents that have room for everything that a transform can give. -/
def exponents (levels bits : Nat) : Steps :=
  .none (Array.mk ((gainOf .LL :: (List.range levels).flatMap fun _ => [gainOf .HL, gainOf .LH, gainOf .HH]).map (bits + 1 + ·)))

def reversible (levels : Nat) (style : BlockStyle := {}) : Coding := { levels, xcb := 4, ycb := 4, style, isReversible := true }

def simple (size : Size) (coding : Coding) : Plan :=
  { size, style := { coding }, quantization := { guardBits := 2, steps := exponents coding.levels 8 } }

/-- Whether a plan's samples come back, without anything that is wrong. -/
def comesBack (plan : Plan) (seed : Nat := 1) : Bool :=
  let planes := plan.size.components.map fun own =>
    let area := plan.size.ofComponent own
    (picture own.bits area.width area.height seed).map fun value => if own.isSigned then value - 2 ^ (own.bits - 1) else value
  match decode (codestream plan planes) 1000000 with
  | .ok own => own.faults == [] && own.planes.map (·.values) == planes
  | .error _ => false

/-- All ways of coding a block. -/
def styles : List BlockStyle := (List.range 64).map fun n => {
  bypasses := n.testBit 0, resets := n.testBit 1, terminates := n.testBit 2, isCausal := n.testBit 3, isPredictable := n.testBit 4
  hasSymbols := n.testBit 5 }

/-- spec 070 FR7: a picture comes back with each of the 64 ways of coding its blocks (table A.19). -/
def every_style_comes_back : Bool :=
  styles.zipIdx.all fun (style, i) => comesBack (simple (sized 19 14) (reversible 1 style)) i

#guard every_style_comes_back

/-- spec 070 FR7: a picture comes back in each of the five orders, with tiles and precincts, layers, components of other sizes, and with all markers around
its packets (A.6.1, A.8, B.6, B.12). -/
def every_order_comes_back : Bool :=
  let components : Array Component := #[component, { component with dx := 2, isSigned := true }, { component with dx := 2, dy := 4, bits := 5 }]
  let size : Size := { x := 47, y := 40, xo := 5, yo := 3, xt := 24, yt := 25, xto := 2, yto := 1, components }
  let coding := { reversible 2 with precincts := some [(2, 2), (3, 2), (3, 4)] }
  ([.LRCP, .RLCP, .RPCL, .PCRL, .CPRL] : List Progression).all fun progression =>
    let plan := simple size coding
    comesBack { plan with
      style := { plan.style with progression, layers := 3, marksPackets := true, marksHeaders := true }
      layerEnd := fun block layer count => if layer = 2 then count else min count (block % 5 * (layer + 1))
      codings := [(2, reversible 1)] }

#guard every_order_comes_back

/-- spec 070 FR7: the orders can change within a tile, and no packet comes twice (A.6.6, B.12.2, B.12.3). -/
def orders_can_change : Bool :=
  let plan := simple (sized 40 30 #[component, component]) (reversible 2)
  let changes : List Change := [
    { firstLevel := 0, firstComponent := 0, lastLayer := 1, lastLevel := 2, lastComponent := 1, progression := .RLCP },
    { firstLevel := 0, firstComponent := 0, lastLayer := 2, lastLevel := 3, lastComponent := 2, progression := .CPRL },
    { firstLevel := 1, firstComponent := 1, lastLayer := 3, lastLevel := 3, lastComponent := 2, progression := .LRCP },
    { firstLevel := 0, firstComponent := 0, lastLayer := 3, lastLevel := 33, lastComponent := 256, progression := .PCRL }]
  comesBack { plan with
    style := { plan.style with layers := 3 }, changes := some changes
    layerEnd := fun block layer count => if layer = 2 then count else min count (block % 4 * (layer + 1)) }

#guard orders_can_change

/-- spec 070 FR7: the headers of packets can stand in the headers of the tile-parts or in the main one, and lengths can be said in three ways; tile-parts
of several tiles stand between each other (A.7, B.10.8, B.11). -/
def headers_can_stand_apart : Bool :=
  let plan := simple { sized 40 30 with xt := 20, yt := 30 } (reversible 2)
  [0, 1, 2].all fun headersIn => [1, 2, 1000].all fun packetsInPart => comesBack { plan with
    style := { plan.style with layers := 2, marksPackets := true, marksHeaders := headersIn ≠ 1 }, headersIn, packetsInPart, saysParts := true
    saysPackets := true, saysAllPackets := true, layerEnd := fun _ layer count => if layer = 0 then count / 2 else count }

#guard headers_can_stand_apart

/-- spec 070 FR7: what a tile says goes before what the main header says, and in each what is said of a component before what is said of all
(A.6.1, A.6.2, A.6.4, A.6.5). -/
def tiles_say_more_than_the_main_header : Bool :=
  let plan := simple { sized 40 30 #[component, component] with xt := 20 } (reversible 2)
  comesBack { plan with isSaidByTiles := true }
    && comesBack { plan with isSaidByTiles := true, codings := [(1, reversible 3)], quantizations := [(1, { guardBits := 3, steps := exponents 3 8 })] }

#guard tiles_say_more_than_the_main_header

/-- spec 070 FR7: a region that stands above the rest comes back like all else (annex H), and three components that were transformed together (G.2). -/
def regions_and_transforms_come_back : Bool :=
  let plan := simple (sized 30 20 #[component, component, component]) (reversible 2)
  comesBack { plan with regions := [(0, 13), (2, 14)] }
    && comesBack { plan with style := { plan.style with isTransformed := true } }
    && comesBack { plan with style := { plan.style with isTransformed := true }, regions := [(0, 13), (1, 13), (2, 13)] }

#guard regions_and_transforms_come_back

/-- spec 070 FR7: the irreversible path gives every sample back but for so much as its steps are wide, with steps of all sub-bands or of one, and with the
irreversible transform of components (E.1.1, F.3.8.2, G.3). -/
def irreversible_streams_are_near : Bool :=
  let size := sized 33 27 #[component, component, component]
  let coding := { reversible 3 with isReversible := false }
  let far (plan : Plan) : Option Nat := do
    let planes := (List.range 3).toArray.map fun c => picture 8 33 27 (3 * c)
    let own ← (decode (codestream plan planes) 100000).toOption
    guard (own.faults == [])
    return (own.planes.zipIdx.toList.map fun (plane, c) =>
      (List.range plane.values.size).foldl (init := 0) fun most i => max most (plane.values[i]?.getD 0 - ((planes[c]?.getD #[])[i]?.getD 0)).natAbs).foldl max 0
  let steps (fine : Nat) : Steps := .expounded (Array.mk ((gainOf .LL :: (List.range 3).flatMap fun _ => [gainOf .HL, gainOf .LH, gainOf .HH]).map
    fun gain => (8 + gain + fine, 300)))
  let plan (steps : Steps) (isTransformed : Bool) : Plan := { size, style := { coding, isTransformed }, quantization := { guardBits := 2, steps } }
  far (plan (steps 5) false) == some 0 && far (plan (steps 6) true) == some 0 && (far (plan (steps 1) false)).any (fun own => 0 < own && own ≤ 2)
    && far (plan (.derived 17 0) false) == some 0

#guard irreversible_streams_are_near

/-- spec 070 FR7: the components and the tiles of the example of B.4 lie where the text says, and so do they in the image that is cropped to its inner tiles. -/
def tiles_of_the_text : Bool :=
  let at_ (i : Nat) : Nat × Nat := Examples.tilePairs[i]?.getD (0, 0)
  let halves := [component, { component with dx := 2, dy := 2 }]
  let size (whole image tile first : Nat × Nat) : Size :=
    { x := whole.1, y := whole.2, xo := image.1, yo := image.2, xt := tile.1, yt := tile.2, xto := first.1, yto := first.2, components := halves.toArray }
  let own := size (at_ 0) (at_ 1) (at_ 6) (at_ 7)
  let corners (own : Size) := halves.map fun c => let area := own.ofComponent c; [(area.x0, area.y0), (area.x1 - 1, area.y1 - 1)]
  let edge (i j : Nat) : Nat := ((Examples.tileEdges[i]?.getD [])[j]?).getD 0
  let cropped := size (at_ 20) (at_ 19) (at_ 6) (at_ 21)
  let inner (t : Nat) (c : Component) : Nat × Nat := let area := (own.tile t).over c.dx c.dy; (area.width, area.height)
  corners own == [[at_ 2, at_ 3], [at_ 4, at_ 5]] && (own.tilesWide, own.tilesHigh) == (4, 4)
    && (List.range 16).all (fun t => own.tile t == ⟨edge 0 (t % 4), edge 2 (t / 4), edge 1 (t % 4), edge 3 (t / 4)⟩)
    -- The tiles (1, 1), (1, 2), (2, 1) and (2, 2) are as large as each other in the first component alone.
    && [5, 9, 6, 10].map (inner · component) == .replicate 4 (at_ 6) && [5, 6, 9, 10].map (inner · { component with dx := 2, dy := 2 }) ==
      [(198, 148), (198, 148), (198, 149), (198, 149)]
    && (cropped.area.width, cropped.area.height) == at_ 18 && (List.range 4).map cropped.tile == [5, 6, 9, 10].map own.tile

#guard tiles_of_the_text

/-- Digits 0 and 1 as the bytes of a header, with what is needed to make them whole. -/
def bitsOf (digits : String) : Jpeg2000.Bits :=
  { data := (digits.toList.foldl (init := ({} : Encode.Bits)) fun b c => b.push (c = '1')).finish, pos := 0 }

/-- spec 070 FR7: the numbers of a tag tree, the lengths of code-blocks and two whole headers are read as the examples of B.10.2, B.10.7 and table B.5 do. -/
def headers_of_the_text : Bool :=
  let text (i : Nat) (all : List String) : String := all[i]?.getD ""
  -- The numbers 1, 3 and 2, of a tree over 6 by 3 numbers.
  let ((_, first, second, third), left) := (do
    let (tree, a) ← readTree (Jpeg2000.Tree.new 6 3) 0 0 100
    let (tree, b) ← readTree tree 1 0 100
    let (_, c) ← readTree tree 2 0 100
    return ((), a, b, c) : StateM Jpeg2000.Bits (Unit × Option Nat × Option Nat × Option Nat)).run (bitsOf (String.join Examples.treeCodes))
  -- What `Lblock` grows by, and the lengths, of so many passes each.
  let lengths (own : List String) (passes : List Nat) (isOnce : Bool) : List Nat :=
    ((passes.zipIdx.foldlM (init := (3, ([] : List Nat))) fun (lblock, all) (count, i) => do
      let lblock := lblock + (← if isOnce && 0 < i then pure 0 else modifyGet readGrowth)
      return (lblock, (← bits (lblock + count.log2)) :: all) : StateM Jpeg2000.Bits (Nat × List Nat)).run (bitsOf (String.join own))).1.2.reverse
  -- A precinct with three code-blocks in a row and two rows, and what is said of each block.
  let start : Part := { kind := .HL, level := 1, wide := 3, blocks := .replicate 6 { area := ⟨0, 0, 1, 1⟩ }, inclusion := .new 3 2, missing := .new 3 2 }
  let packet (own : String) (layer : Nat) (parts : Array Part) := (do
    let isThere ← bit
    let (parts, shares) ← readPacketHeader {} layer parts
    return (isThere, parts, shares) : StateM Jpeg2000.Bits (Bool × Array Part × Array Share)).run (bitsOf own)
  let said (isNew : Nat → Bool) (parts : Array Part) (shares : Array Share) : List (Nat × Nat × Nat × Nat) := shares.toList.flatMap fun share =>
    let (x, y) := (share.block % 3, share.block / 3)
    let block := ((parts[0]?.getD default).blocks[share.block]?).getD default
    (if isNew share.block then [(x, y, 0, block.missing)] else []) ++ share.pieces.flatMap fun (passes, bytes) => [(x, y, 1, passes), (x, y, 2, bytes)]
  let (((isFirst, parts, shares), _), next) := (packet (text 0 (Examples.headers.map (·.1))) 0 #[start], text 1 (Examples.headers.map (·.1)))
  let ((isSecond, later, more), _) := packet next 1 parts
  let had (i : Nat) : Bool := !shares.toList.any (·.block = i)
  first == some 1 && second == some 3 && third == some 2 && !left.isOver
    && lengths Examples.oneLength [1, 9, 2, 5] false == [6, 31, 44, 134] && lengths Examples.manyLengths [1, 2, 1, 1] true == [6, 75, 134, 192]
    && pieces { bypasses := true } 9 5 == [1, 2, 1, 1]
    && isFirst && isSecond && [said (fun _ => true) parts shares, said had later more] == Examples.headers.map (·.2)

#guard headers_of_the_text

/-- spec 070 FR7: the bits of four coefficients are coded in the passes of table D.6. -/
def bits_come_in_the_passes_of_the_text : Bool :=
  let values := Examples.column.toArray
  let (planes, words) := Encode.block { terminates := true } .LL 1 4 values 100
  let word := words.toList
  let labels := significance .LL
  let start : Jpeg2000.Scan := { cells := .replicate 18 0, values := .replicate 18 0, contexts := newContexts }
  -- What becomes known of each coefficient with each pass: its bit in this bit-plane, if it has one there.
  let (_, found) := word.zipIdx.foldl (init := (start, ([] : List (List (Option Nat))))) fun (s, all) ((own, i) : Encode.Word × Nat) =>
    let before := s
    let s := runPass { terminates := true } labels 1 4 4 (s.start own.data 0 own.data.size) i
    let plane := 3 - (i + 2) / 3
    let of (y : Nat) : Option Nat :=
      let at_ := (y + 1) * 3 + 1
      let (cell, old) := (s.cells[at_]?.getD 0, before.cells[at_]?.getD 0)
      let bit : Nat := (s.values[at_]?.getD 0) / 2 ^ plane % 2
      let kind : Nat := i % 3
      let isIn : Bool := match kind with
        | 1 => decide (cell &&& Cell.isDone ≠ 0)
        | 2 => decide (old &&& (Cell.isMore ||| Cell.isDone) = Cell.isMore)
        | _ => decide (old &&& (Cell.isMore ||| Cell.isDone) = 0)
      if isIn = true then some bit else none
    (s, (List.range 4).map of :: all)
  planes == 4 && found.reverse == Examples.columnPasses

#guard bits_come_in_the_passes_of_the_text

/-- spec 070 FR7: a single 1 among the coefficients gives the impulse responses of the synthesis filters, and one among the samples those of the analysis
filters turned round, which are the same (J.3). -/
def filters_have_the_impulse_responses_of_the_text : Bool :=
  let count := 40
  let one (at_ : Nat) : FloatArray := Store.set (Store.new count) at_ 1
  let near (x : Float) (value : Int) : Bool := (x * 1e15 - Float.ofInt value).abs < 2000
  let line (filter : Jpeg2000.Filter FloatArray Float) (at_ : Nat) : FloatArray := (throughLine filter 0 count 0 1 (one at_, Store.new (count + 16))).1
  let fits (out : FloatArray) (middle : Int) (response : List (Int × Int)) : Bool :=
    (List.range count).all fun i => near (Store.get out i) (((response.find? (·.1 = (i : Int) - middle)).map (·.2)).getD 0)
  let synthesis (i : Nat) := Examples.synthesis[i]?.getD []
  let analysis (i : Nat) := Examples.analysis[i]?.getD []
  -- The coefficient of place `2n + 1` belongs to the high-pass filter, whose response counts from `2n` on.
  fits (line inverse97 20) 20 (synthesis 0) && fits (line inverse97 21) 20 (synthesis 1)
    && (List.range 30).all fun k =>
      let out := line forward97 (k + 5)
      -- A coefficient at `n` is the sum of the samples around it, each by the response at its distance.
      near (Store.get out 20) (((analysis 0).lookup (20 - ((k + 5 : Nat) : Int))).getD 0) &&
        near (Store.get out 21) (((analysis 1).lookup (20 - ((k + 5 : Nat) : Int))).getD 0)

#guard filters_have_the_impulse_responses_of_the_text

/-! ## Files -/

def header (wide high count : Nat) : FileHeader :=
  { height := high, width := wide, components := count, depth := some (8, false), colors := [⟨0, 0, .enumerated (if count = 1 then 17 else 16)⟩] }

/-- spec 070 FR7: a file says what its components are: a color each, or an index into a palette, in another order, and how much of the colors is there
(I.5.3.3 to I.5.3.7); boxes that say nothing of the image are kept apart (I.7), and those that nobody knows are passed over (I.2.2). -/
def files_say_what_channels_are : Bool :=
  let stream := codestream (simple (sized 4 2) (reversible 1)) #[#[0, 1, 2, 9, 0, 0, 1, 1]]
  let palette : Palette := { columns := [(8, false), (10, false), (4, false)], entries := #[#[1, 5, 0], #[200, 511, 1], #[255, 1023, 15]] }
  let own : FileHeader := { header 4 2 1 with
    palette := some palette, mappings := some [⟨0, some 1⟩, ⟨0, none⟩, ⟨0, some 0⟩, ⟨0, some 2⟩], colors := [⟨0, 0, .enumerated 16⟩]
    channels := some [⟨0, 0, 2⟩, ⟨1, 1, 0⟩, ⟨2, 0, 1⟩, ⟨3, 0, 3⟩] }
  let extra := [box .xml [be 60 1], box .uuid [be 7 16, be 9 2], box .uinf [box .ulst [be 1 2, be 7 16], box .url [be 0 4, be 65 1, be 0 1]],
    joinAll [be 12 4, be 0x41424344 4, be 0 4]]
  let indexed := file own extra stream
  let read (data : ByteArray) := (Jpeg2000.readImage data 1000).toOption
  let notes := (Jpeg2000.readFile { data := indexed, stop := indexed.size }).toOption.map (·.1.notes)
  (read indexed).any (fun own => own.faults == [] && own.width == 4 && own.height == 2 && own.channels.toList.map (fun own => (own.kind, own.association)) ==
      [(0, 2), (1, 0), (0, 1), (0, 3)]
      && own.channels.toList.map (·.plane.values.toList) ==
        [[5, 511, 1023, 1023, 5, 5, 511, 511], [0, 1, 2, 9, 0, 0, 1, 1], [1, 200, 255, 255, 1, 1, 200, 200], [0, 1, 15, 15, 0, 0, 1, 1]]
      && own.colors.map (·.method matches .enumerated 16) == [true])
    && notes.any (fun own => own.documents.map (·.toList) == [[60]] && own.data.map (·.1) == [7] && own.links.map (fun own => (own.1, own.2.toList)) == [([7], [65])])

#guard files_say_what_channels_are

/-- spec 070 FR7: resolutions are fractions with a power of ten (I.5.3.7), and components whose samples stand apart fill an image as large as the grid
divided by what all distances have in common (I.5.3.1.1, B.2): the four examples of the text. -/
def images_have_a_size_of_their_own : Bool :=
  let resolution := joinAll [be 300 2, be 4 2, be 72 2, be 1 2, be 2 1, be 255 1]
  let read := (readResolution "I.5.3.7.1" { data := resolution, stop := resolution.size }).toOption.map (·.1)
  let size (distances : List (Nat × Nat)) : Nat × Nat :=
    let components := distances.map fun (dx, dy) => ({ component with dx, dy } : Component)
    let own : Jpeg2000.Image := { size := { x := 1024, y := 1024, xo := 3, yo := 2, xt := 1024, yt := 1024, components := components.toArray }, channels := #[] }
    (own.width, own.height)
  read == some (7500, 36 / 5) && size [(1, 1), (2, 2)] == (1021, 1022) && size [(2, 4)] == (510, 511) && size [(4, 4), (4, 4), (4, 4)] == (255, 255)
    && size [(2, 2), (3, 3), (2, 2)] == (1021, 1022)

#guard images_have_a_size_of_their_own

/-! ## What is wrong -/

/-- What a decoder says of some data: what stopped it, or what was wrong and left nothing open. -/
def problems (data : ByteArray) : List Wrong ⊕ String :=
  match Jpeg2000.readImage data 100000 with
  | .ok own => .inl (own.faults.map (·.wrong)).eraseDups
  | .error (.wrong fault) => .inr (match fault.wrong with | .jpeg2000 part => part | .dataEnd => "end" | _ => "")
  | .error (.unsupported what) => .inr what
  | .error (.limit what) => .inr what
  | .error _ => .inr ""

/-- Bytes put into others, or in the place of them, from a place on. -/
def changed (data : ByteArray) (at_ : Nat) (own : List UInt8) (gone : Nat := own.length) : ByteArray :=
  data.extract 0 at_ ++ ⟨own.toArray⟩ ++ data.extract (at_ + gone) data.size

/-- spec 070 FR7: what breaks a rule and leaves nothing open is said with its section, and all else ends there. The places are those of J.10's stream. -/
def every_break_is_said : Bool :=
  let data : ByteArray := ⟨Examples.stream.toArray⟩
  let says (at_ : Nat) (own : List UInt8) (gone : Nat := own.length) := problems (changed data at_ own gone)
  let stops (part : String) (at_ : Nat) (own : List UInt8) (gone : Nat := own.length) : Bool := says at_ own gone == .inr part
  let notes (parts : List String) (at_ : Nat) (own : List UInt8) (gone : Nat := own.length) : Bool := says at_ own gone == .inl (parts.map .jpeg2000)
  -- The first two markers, and the size: no width, a tile that begins behind the image, no component, 39 bits, no distance.
  stops "A.4.1" 0 [0xFF, 0x4E] && stops "A.5" 2 [0xFF, 0x52] && stops "A.5.1" 8 [0, 0, 0, 0] && stops "B.3" 32 [0, 0, 0, 1]
    && stops "A.5.1" 40 [0, 0] && stops "A.5.1" 42 [38] && stops "A.5.1" 43 [0]
    -- Quantization of another kind, a step without a sub-band, and one with more behind it.
    && stops "A.6.4" 49 [0x43] && stops "A.6.4" 47 [0, 5, 0x40, 0x40, 0x48] 7 && notes ["A.6.4"] 51 [0x49]
    -- The style: an order, no layer, a transform of components that aren't there, 33 levels, blocks that are too large, bits that are reserved, another filter.
    && notes ["A.6.1"] 58 [8] && stops "A.6.1" 59 [5] && stops "A.6.1" 60 [0, 0] && stops "G.2" 62 [1] && stops "A.6.1" 63 [33]
    && stops "A.6.1" 64 [7, 6] && notes ["A.6.1"] 66 [0x40] && notes ["A.6.1"] 66 [0x80] && stops "A.6.1" 67 [2]
    -- The tile-part: another tile, a second one of its tile, too short, longer than the data.
    && stops "A.4.2" 72 [0, 1] && stops "A.4.2" 78 [1, 2] && stops "A.4.2" 74 [0, 0, 0, 13] && notes ["A.4.2", "A.4.4", "B.11"] 74 [0, 0, 0, 99]
    -- A marker that nobody knows is passed over, one of those that have no segment too, and one in the wrong header isn't.
    && notes [] 68 [0xFF, 0x3F] 0 && notes [] 68 [0xFF, 0x70, 0, 3, 1] 0 && stops "A.2" 68 [0xFF, 0x58, 0, 4, 0, 1] 0 && stops "A.1" 68 [0xFF, 0x70, 0, 1] 0
    -- A second one of a kind that is there once.
    && stops "A.6.1" 54 (Examples.stream.extract 54 68) 0
    -- The end: without its marker, with something else in its place, and cut within a block.
    && notes ["A.4.4"] 98 [] 2 && notes ["A.4.3"] 98 [0xFF, 0x64] && notes ["A.4.2", "A.4.4"] 95 [] 5
    -- More in a tile than its packets have.
    && notes ["B.11"] 74 ([0, 0, 0, 31] ++ Examples.stream.extract 78 98 ++ [0]) 24

#guard every_break_is_said

/-- spec 070 FR7: a segmentation symbol that is another one is said (D.5), and so are markers of packets that are not allowed or have another number
(A.8.1, A.8.2). -/
def errors_in_the_data_are_said : Bool :=
  let plan := simple (sized 16 16) (reversible 0 { hasSymbols := true })
  let planes := #[picture 8 16 16 5]
  let data := codestream plan planes
  let marked := codestream { plan with style := { plan.style with marksPackets := true, marksHeaders := true, layers := 2 } } planes
  let isPart (part : String) : List Wrong ⊕ String → Bool
    | .inl all => all.contains (.jpeg2000 part)
    | .inr _ => false
  let style := (List.range marked.size).findIdx fun i => marked[i]? = some 0xFF && marked[i + 1]? = some 0x52
  let sop := (List.range marked.size).findIdx fun i => marked[i]? = some 0xFF && marked[i + 1]? = some 0x91
  problems data == .inl [] && problems marked == .inl [] && isPart "D.5" (problems (changed data (data.size - 40) [0x55, 0x55, 0x55]))
    && isPart "A.8.1" (problems (changed marked (style + 4) [4])) && isPart "A.8.2" (problems (changed marked (style + 4) [2]))
    && isPart "A.8.1" (problems (changed marked (sop + 5) [7]))

#guard errors_in_the_data_are_said

/-- spec 070 FR7: a header of a file that says something else than its codestream is said, and the codestream counts (I.5.3.1). Boxes that have to be there
stop where they aren't. -/
def errors_in_files_are_said : Bool :=
  let stream := codestream (simple (sized 4 2) (reversible 0)) #[#[0, 1, 2, 9, 0, 0, 1, 1]]
  let of (header : FileHeader) := problems (file header [] stream)
  let own := header 4 2 1
  of own == .inl [] && of { own with width := 5 } == .inl [.jpeg2000 "I.5.3.1"] && of { own with depth := some (7, false) } == .inl [.jpeg2000 "I.5.3.1"]
    && of { own with depth := none } == .inl [.jpeg2000 "I.5.3.2", .jpeg2000 "I.5.3.1"] && of { own with depth := none, depths := some [(8, false)] } == .inl [.jpeg2000 "I.5.3.2"]
    && of { own with colors := [] } == .inl [.jpeg2000 "I.5.3"] && of { own with mappings := some [⟨0, none⟩] } == .inl [.jpeg2000 "I.5.3.4"]
    && of { own with palette := some { columns := [(8, false)], entries := #[#[1]] } } == .inr "I.5.3.4"
    && of { own with mappings := some [⟨1, none⟩] } == .inr "I.5.3.5" && of { own with channels := some [⟨1, 0, 1⟩] } == .inr "I.5.3.6"
    && problems (file own [] .empty) == .inr "end"
    && problems (joinAll [box .jP [be 0x0D0A870A 4], box .ftyp [be ownBrand 4, be 0 4, be ownBrand 4], box .jp2c [stream]]) == .inr "I.5.3"
    && problems (joinAll [box .jP [be 0x0D0A870A 4], box .ftyp [be ownBrand 4, be 0 4, be ownBrand 4], box .jp2h (headerBoxes own)]) == .inr "I.5.4"

#guard errors_in_files_are_said

/-- spec 070 FR7: channels that can't be what they are said to be are told, and the image is there as before: two for one color, opacity of both kinds for one,
opacity with a sign, and a color that the space doesn't have (I.5.3.6). What says nothing of the image, but can't be read, is told as well, and stops nothing. -/
def channels_that_cannot_be_are_said : Bool :=
  let two (isSigned : Bool) := codestream (simple (sized 2 1 #[component, { component with isSigned }]) (reversible 0)) #[#[3, 4], #[5, 6]]
  let own (channels : List Channel) : FileHeader :=
    { header 2 1 2 with colors := [⟨0, 0, .enumerated 17⟩], channels := some channels }
  let of (header : FileHeader) (more : List ByteArray := []) (isSigned : Bool := false) := problems (file header more (two isSigned))
  let good := own [⟨0, 0, 1⟩, ⟨1, 1, 0⟩]
  let third := codestream (simple (sized 2 1 #[component, component, component]) (reversible 0)) #[#[3, 4], #[5, 6], #[7, 8]]
  of good == .inl [] && of (own [⟨0, 0, 1⟩, ⟨1, 0, 1⟩]) == .inl [.jpeg2000 "I.5.3.6"] && of (own [⟨0, 0, 1⟩, ⟨1, 0, 2⟩]) == .inl [.jpeg2000 "I.5.3.6"]
    && of { good with depth := none, depths := some [(8, false), (8, true)] } [] true == .inl [.jpeg2000 "I.5.3.6"]
    && problems (file { header 2 1 3 with colors := [⟨0, 0, .enumerated 17⟩], channels := some [⟨0, 0, 1⟩, ⟨1, 1, 1⟩, ⟨2, 2, 1⟩] } [] third) ==
      .inl [.jpeg2000 "I.5.3.6"]
    && of { good with colors := good.colors ++ good.colors } == .inl [] && of { good with hasRights := true } == .inl [.jpeg2000 "I.5.3.1"]
    && of { good with hasRights := true } [box .jp2i []] == .inl [] && of good [box .uuid [be 1 4]] == .inl [.jpeg2000 "I.7.2"]
    && of good [box .uinf [box .ulst [be 9 2]]] == .inl [.jpeg2000 "I.7.3"]
    && of { good with capture := some (0, 1) } == .inl [.jpeg2000 "I.5.3.7.1"]

#guard channels_that_cannot_be_are_said

/-- spec 070 FR7: lengths of packets that are not those that they have are said (A.7.2, A.7.3), and so are a profile that is said twice (A.5.3) and an order by
places whose distances are no powers of two (B.12.1.3). What a stream has of T.801 stops by its name where `Rsiz` says that nothing can be decoded without it (T.801, A.2.1), and
without that it says nothing. -/
def what_does_not_agree_is_said : Bool :=
  let plan := simple (sized 16 16) (reversible 1)
  let planes := #[picture 8 16 16 5]
  let measured := codestream { plan with saysPackets := true } planes
  let plt := (List.range measured.size).findIdx fun i => measured[i]? = some 0xFF && measured[i + 1]? = some 0x58
  let with_ (own : ByteArray) (rsiz : Nat := 0) := codestream { plan with size := { plan.size with capabilities := rsiz }, others := own } planes
  let thirds := simple (sized 9 9 #[{ component with dx := 3 }]) (reversible 1)
  let ordered (progression : Progression) := problems (codestream { thirds with style := { thirds.style with progression } } #[picture 8 3 9 1])
  problems measured == .inl [] && problems (changed measured (plt + 5) [1]) == .inl [.jpeg2000 "A.7.3"]
    && problems (with_ .empty) == .inl [] && problems (with_ (segment .PRF [be 1 2])) == .inl [.jpeg2000 "A.5.3"]
    && problems (with_ (joinAll [be 0xFF72 2, be 4 2, be 0 2])) == .inl [] && problems (with_ (joinAll [be 0xFF72 2, be 4 2, be 0 2]) 0x8000) ==
      .inl [.jpeg2000 "T.801 A.3.3"]
    && problems (with_ .empty 0x8020) == .inr "JPEG 2000 with other decompositions (annex F) of ITU-T T.801" && problems (with_ .empty 0x8000) == .inl [] && problems (with_ (joinAll [be (codeOf .EPH) 2])) == .inr "A.2"
    && ordered .LRCP == .inl [] && ordered .RPCL == .inl [.jpeg2000 "B.12.1"]

#guard what_does_not_agree_is_said

/-- The place of a marker in a codestream, from its second byte. -/
def placeOf (data : ByteArray) (code : UInt8) (first : Nat := 0) : Nat :=
  first + (List.range (data.size - first)).findIdx fun i => data[first + i]? = some 0xFF && data[first + i + 1]? = some code

/-- A main header, and one tile in some parts, each with a header and with data of its own. -/
def inParts (whole : ByteArray) (parts : List (ByteArray × ByteArray)) : ByteArray :=
  joinAll <| [whole.extract 0 (placeOf whole 0x90)] ++ (parts.zipIdx.map fun ((header, data), i) =>
    joinAll [segment .SOT [be 0 2, be (14 + header.size + data.size) 4, be i 1, be parts.length 1], header, be (codeOf .SOD) 2, data]) ++ [be (codeOf .EOC) 2]

/-- spec 070 FR7: a tile can end behind any of its packets, with its length saying so, and the last order of several need not be whole (B.11, B.12.3). Data that no
order names are said, and so is an order that comes behind the first of its packets (A.6.6). -/
def tiles_can_end_early : Bool :=
  let plan := { simple (sized 16 16) (reversible 2) with
    style := { coding := reversible 2, layers := 3 }, layerEnd := fun _ layer count => count * (layer + 1) / 3 }
  let planes := #[picture 8 16 16 5]
  let packetsOf (plan : Plan) : List ByteArray := (packets plan planes 0).map fun (header, data) => header ++ data
  let first (plan : Plan) (count : Nat) := problems (inParts (codestream plan planes) [(.empty, joinAll ((packetsOf plan).take count))])
  let whole : Change := { firstLevel := 0, firstComponent := 0, lastLayer := 3, lastLevel := 3, lastComponent := 1, progression := .LRCP }
  let own := { plan with changes := some [{ whole with lastLayer := 1, progression := .RLCP }, whole] }
  let one := { plan with changes := some [{ whole with lastLayer := 1 }] }
  let all := packetsOf plan
  let order (own : Change) : ByteArray := changesSegment 1 [own]
  all.length = 9 && (List.range 10).all (first plan · == .inl []) && (List.range 10).all (first own · == .inl [])
    && problems (codestream one planes) == .inl [] && problems (inParts (codestream one planes) [(.empty, joinAll all)]) == .inl [.jpeg2000 "B.12.3"]
    -- The packets of the second layer in the first part, and the order for them in the second one.
    && problems (inParts (codestream plan planes)
      [(order { whole with lastLayer := 1 }, joinAll (all.take 3)), (order whole, joinAll (all.drop 3))]) == .inl []
    && problems (inParts (codestream plan planes)
      [(order { whole with lastLayer := 1 }, joinAll (all.take 4)), (order whole, joinAll (all.drop 4))]) == .inl [.jpeg2000 "A.6.6"]

#guard tiles_can_end_early

/-- spec 070 FR7: the two ways of Figure B.15 to say three orders in three tile-parts, where the second order goes on in the second part: all of them in the
first one, or the third one where its packets are. Both give the same picture. -/
def orders_stand_as_in_the_figure : Bool :=
  let plan := { simple (sized 16 16) (reversible 2) with
    style := { coding := reversible 2, layers := 3 }, layerEnd := fun _ layer count => count * (layer + 1) / 3 }
  let planes := #[picture 8 16 16 5]
  let order (lastLayer : Nat) (progression : Progression) : Change :=
    { firstLevel := 0, firstComponent := 0, lastLayer, lastLevel := 3, lastComponent := 1, progression }
  let (first, second, third) := (order 1 .LRCP, order 2 .RLCP, order 3 .RPCL)
  let all := (packets { plan with changes := some [first, second, third] } planes 0).map fun (header, data) => header ++ data
  let main := codestream plan planes
  -- Three packets of the first order and one of the second, the two others of this one, and the three of the last one.
  let parts (headers : List ByteArray) : ByteArray :=
    inParts main (headers.zip [joinAll (all.take 4), joinAll ((all.drop 4).take 2), joinAll (all.drop 6)])
  let samples (stream : ByteArray) : Option (Array (Array Int)) := (Jpeg2000.readImage stream 100000).toOption.map fun own => own.channels.map (·.plane.values)
  let a := parts [changesSegment 1 [first, second, third], .empty, .empty]
  let b := parts [changesSegment 1 [first, second], .empty, changesSegment 1 [third]]
  all.length = 9 && [a, b].all (problems · == .inl []) && samples a == samples main && samples b == samples main && (samples main).isSome

#guard orders_stand_as_in_the_figure

/-- spec 070 FR7: PLT says the lengths of the packets of its own tile-part, as many as there are (A.7.2, A.7.3), and TLM that of each tile-part (A.7.1). Each tile has a
part (B.11). -/
def lengths_are_those_of_their_part : Bool :=
  let plan := simple (sized 16 16) (reversible 2)
  let planes := #[picture 8 16 16 5]
  let main := codestream plan planes
  let all := (packets plan planes 0).map fun (header, data) => header ++ data
  let lengths (own : List ByteArray) : ByteArray := segment .PLT (be 0 1 :: own.map fun data => packetLength data.size)
  let (a, b) := (all.take 1, all.drop 1)
  let says (first second : ByteArray) := problems (inParts main [(first, joinAll a), (second, joinAll b)])
  let two := simple { sized 32 16 with xt := 16, yt := 16 } (reversible 1)
  let wide := #[picture 8 32 16 5]
  let part (own : List (Nat × Nat)) := problems (codestream { two with others := segment .TLM ([be 0 1, be 0x60 1] ++ own.map fun (tile, length) => be tile 2 ++ be length 4) } wide)
  let tiles := codestream two wide
  let second := placeOf tiles 0x90 (placeOf tiles 0x90 + 2)
  let (one, other) := (second - placeOf tiles 0x90, tiles.size - 2 - second)
  says (lengths a) (lengths b) == .inl [] && says (lengths a) .empty == .inl [] && says .empty (lengths b) == .inl []
    && says (lengths all) .empty == .inl [.jpeg2000 "A.7.3"] && says .empty (lengths (b.take 1)) == .inl [.jpeg2000 "A.7.3"]
    && part [(0, one), (1, other)] == .inl [] && part [(0, one)] == .inl [.jpeg2000 "A.7.1"] && part [(1, one), (0, other)] == .inl [.jpeg2000 "A.7.1"]
    && problems (tiles.extract 0 second ++ be (codeOf .EOC) 2) == .inl [.jpeg2000 "B.11"]

#guard lengths_are_those_of_their_part

/-- spec 070 FR7: tile-parts divide a tile between two packets, and anywhere else that is said, with the same picture (B.11). -/
def tile_parts_have_whole_packets : Bool :=
  let plan := simple (sized 16 16) (reversible 2)
  let planes := #[picture 8 16 16 5]
  let main := codestream plan planes
  let all := (packets plan planes 0).map fun (header, data) => header ++ data
  let data := joinAll all
  let edges := (List.range (all.length + 1)).map fun k => (joinAll (all.take k)).size
  let samples (stream : ByteArray) : Option (Array (Array Int)) := (Jpeg2000.readImage stream 100000).toOption.map fun own => own.channels.map (·.plane.values)
  all.length = 3 && (List.range (data.size + 1)).all fun cut =>
    let own := inParts main [(.empty, data.extract 0 cut), (.empty, data.extract cut data.size)]
    problems own == .inl (if edges.contains cut then [] else [.jpeg2000 "B.11"]) && samples own == samples main

#guard tile_parts_have_whole_packets

/-- spec 070 FR7: bits that T.800 has nothing for are ignored and said (A.1.3, A.6.1). A stream says by CAP which other text it needs, and with the second highest bit of
`Rsiz` that it can't be decoded without that (A.5.1, A.5.2). -/
def other_texts_are_named : Bool :=
  let plan := simple (sized 16 16) (reversible 1)
  let planes := #[picture 8 16 16 5]
  let data := codestream plan planes
  let style := placeOf data 0x52
  let with_ (needs : Nat) (parts : Nat) (more : ByteArray := .empty) (own : ByteArray → ByteArray := id) :=
    let data := codestream { plan with size := { plan.size with capabilities := needs } } planes
    let cap := segment .CAP [be parts 4, joinAll (List.replicate ((List.range 32).filter parts.testBit).length (be 5 2)), more]
    problems (own (changed data (placeOf data 0x52) cap.toList 0))
  let set (place : Nat) (value : UInt8) (data : ByteArray) : ByteArray := changed data (placeOf data 0x52 + place) [value]
  let high := "JPEG 2000 with high throughput (ITU-T T.814)"
  let other := "JPEG 2000 with what its parts [3] have beside ITU-T T.800 (A.5.2)"
  problems (changed data (style + 10) [0x12]) == .inl [.jpeg2000 "A.1.3"] && problems (changed data (style + 11) [0x82]) == .inl [.jpeg2000 "A.1.3"]
    && problems (changed data (style + 12) [0x40]) == .inl [.jpeg2000 "A.6.1"]
    -- The part 15 is T.814. Without that bit of `Rsiz` the stream is read, as long as nothing in it is of the other text.
    && with_ 0x4000 0x20000 == .inr high && with_ 0x4000 0x20000000 == .inr other && with_ 0 0x20000 == .inl []
    && with_ 0 0x20000 (own := set 12 0x40) == .inr high && with_ 0 0x20000000 (own := set 4 8) == .inr other
    -- The part 2 is T.801, of which a style of coding can have something (T.801, A.3.13): only that stops, by its name.
    && with_ 0x4000 0x40000000 == .inl []
    && with_ 0x4000 0x40000000 (own := set 4 8) == .inr "JPEG 2000 with code-blocks that begin one sample further (annex I) of ITU-T T.801"
    && with_ 0x4000 0x40000000 (own := set 4 32) == .inr "JPEG 2000 with another order of the bits that are not coded (annex P) of ITU-T T.801"
    -- Something behind what CAP names, a CAP that names nothing, and none where `Rsiz` says that it is there.
    && with_ 0 0x20000 (be 9 2) == .inl [.jpeg2000 "A.5.2"] && with_ 0x4000 0 == .inl [.jpeg2000 "A.5.2"]
    && problems (codestream { plan with size := { plan.size with capabilities := 0x4000 } } planes) == .inl [.jpeg2000 "A.5.2"]

#guard other_texts_are_named

/-- spec 070 FR7: each filter has the steps of its own table (A.6.4), a segment is as long as its table says (A.6.3 to A.9.2), and the lengths and headers in the main
header have an entry for each tile-part and nothing else (A.7.2, A.7.4). -/
def segments_are_as_their_tables_say : Bool :=
  let plan := simple (sized 16 16) (reversible 1)
  let planes := #[picture 8 16 16 5]
  let says (plan : Plan) (parts : List String) : Bool := problems (codestream plan planes) == .inl (parts.map .jpeg2000)
  let with_ (own : ByteArray) : Plan := { plan with others := own }
  let steps : Steps := .expounded #[(9, 0), (10, 0), (10, 0), (11, 0)]
  let more (count : Nat) : Steps := .none ([9, 10, 10, 11] ++ List.replicate (count - 4) 9).toArray
  let own := packets plan planes 0
  let (headers, data) := (joinAll (own.map (·.1)), joinAll (own.map (·.2)))
  let main := codestream plan planes
  let packed (own : List ByteArray) := problems (inParts (changed main (placeOf main 0x90) (joinAll own).toList 0) [(.empty, data)])
  says plan [] && says { plan with quantization := { guardBits := 2, steps } } ["A.6.4"]
    && says { plan with quantization := { guardBits := 2, steps := .derived 10 0 } } ["A.6.4"]
    && says (simple (sized 16 16) { reversible 1 with isReversible := false }) ["A.6.4"]
    && says { plan with quantization := { guardBits := 2, steps := more 97 } } [] && says { plan with quantization := { guardBits := 2, steps := more 200 } } ["A.6.4"]
    && says (with_ (segment .RGN [be 0 1, be 0 1, be 0 1])) [] && says (with_ (segment .RGN [be 0 1, be 0 1, be 0 1, be 7 2])) ["A.6.3"]
    && says (with_ (segment .COM [be 1 2, be 65 1])) [] && says (with_ (segment .COM [be 1 2])) ["A.9.2"]
    -- Nine headers of one byte behind the length of all, in segments of three, of which none can be by itself.
    && (numbered .PPM (be 9 4 :: List.replicate 9 (be 0 1)) (least := 4)).size = 2 * 5 + 4 + 9 && (numbered .PPT (List.replicate 9 (be 0 1))).size = 3 * 5 + 9
    && says (with_ (segment .TLM [be 0 1, be 0x60 1])) ["A.7.1"] && says (with_ (segment .PLM [be 0 1])) ["A.7.2"]
    && packed [segment .PPM [be 0 1, be headers.size 4, headers]] == .inl []
    && packed [segment .PPM [be 0 1, be headers.size 4, headers, be 0 4]] == .inl [.jpeg2000 "A.7.4"]
    && packed [segment .PPM [be 0 1, be (headers.size + 1) 4, headers]] == .inl [.jpeg2000 "A.7.4"]
    && packed [segment .PPM [be 0 1, be (headers.size + 1) 4, headers, be 0 1]] == .inl [.jpeg2000 "A.7.4"]
    && problems (inParts main [(segment .PPT [be 0 1, headers, be 0 1], data)]) == .inl [.jpeg2000 "A.7.5"]

#guard segments_are_as_their_tables_say

/-- spec 070 FR7: `Lblock` grows by as many 1s as there are in front of a 0, also by more than 64 (B.10.7.1), and a header that asks for more bits than there are has
nothing. -/
def lengths_can_grow_far : Bool :=
  let written := (List.replicate 70 true ++ [false, true, false, true]).foldl Encode.Bits.push {}
  let (grown, rest) := readGrowth { data := written.finish, pos := 0 }
  let (own, rest) := (bits 3).run rest
  -- As many bits as a number of 2,000 digits has, and one more than there are.
  let many : ByteArray := ⟨(List.replicate 250 0x55).toArray⟩
  let (long, last) := (bits 2000).run { data := many, pos := 0 }
  let (_, over) := (bits 2001).run { data := many, pos := 0 }
  grown = 70 && own = 5 && !rest.isOver && long = (List.replicate 250 0x55).foldl (fun all byte => 256 * all + byte) 0 && !last.isOver && over.isOver

#guard lengths_can_grow_far

/-- spec 070 FR7: what a file says of rights can stand in any of its boxes (I.6). A box that T.800 doesn't have is passed over (I.8), and it can't stand in front of the image
header or between two color specifications (I.5.3). The first of these names a space of T.800 (I.5.3.3), and what else has a form has it (I.5.3.4, I.7.3). -/
def boxes_have_their_places : Bool :=
  let gray := codestream (simple (sized 4 2) (reversible 0)) #[#[0, 1, 2, 9, 0, 0, 1, 1]]
  let of (inner : List ByteArray) (others : List ByteArray := []) := problems <| joinAll <|
    [box .jP [be 0x0D0A870A 4], box .ftyp [be ownBrand 4, be 0 4, be ownBrand 4], box .jp2h inner] ++ others ++ [box .jp2c [gray]]
  let first (rights : Nat) : ByteArray := box .ihdr [be 2 4, be 4 4, be 1 2, be 7 1, be 7 1, be 0 1, be rights 1]
  let color (method space : Nat) : ByteArray := box .colr [be method 1, be 0 2, be space 4]
  let own := color 1 17
  let unknown (all : List ByteArray) : ByteArray := let data := joinAll all; joinAll [be (data.size + 8) 4, be 0x41424344 4, data]
  let rights := box .jp2i [be 1 4]
  let says (found : List Wrong ⊕ String) (parts : List String) : Bool := found == .inl (parts.map .jpeg2000)
  let palette (first second : Nat) : List ByteArray := [box .pclr [be 2 2, be 1 1, be 3 1, be first 1, be second 1], box .cmap [be 0 2, be 1 1, be 0 1]]
  let link (list url : List ByteArray) : ByteArray := box .uinf [box .ulst list, box .url url]
  says (of [first 0, own]) [] && says (of [first 1, own]) ["I.5.3.1"] && says (of [first 1, own] [rights]) [] && says (of [first 1, own, rights]) []
    && says (of [first 1, own] [box .uinf [rights]]) [] && says (of [first 1, own] [unknown [rights]]) [] && says (of [first 0, own, rights]) ["I.5.3.1"]
    && says (of [first 0, own] [unknown [be 0 4]]) [] && says (of [unknown [be 0 4], first 0, own]) ["I.5.3.1"]
    && says (of [first 0, own, own]) [] && says (of [first 0, own, unknown [], own]) ["I.5.3"] && says (of [first 0, unknown [], own, own]) []
    && says (of [first 0, color 3 17, own]) ["I.5.3.3"] && says (of [first 0, color 1 99]) ["I.5.3.3"] && says (of [first 0, own, color 1 99]) []
    && says (of ([first 0, own] ++ palette 5 10)) [] && says (of ([first 0, own] ++ palette 0xF5 10)) ["I.5.3.4"]
    && says (of [first 0, own] [link [be 1 2, be 7 16] [be 0 4, be 65 1, be 0 1]]) [] && says (of [first 0, own] [link [be 1 2, be 7 16] [be 0 4, be 65 1]]) ["I.7.3.2"]
    && says (of [first 0, own] [link [be 1 2, be 7 16] [be 0 4, be 0xFF 1, be 0 1]]) ["I.7.3.2"]
    && says (of [first 0, own] [link [be 1 2, be 7 16, be 8 16] [be 0 4, be 65 1, be 0 1]]) ["I.7.3.1"]

#guard boxes_have_their_places

/-- spec 070 FR7: a color has opacity once, by itself or with the image as a whole (I.5.3.6). -/
def a_color_has_opacity_once : Bool :=
  let three := codestream (simple (sized 2 1 #[component, component, component]) (reversible 0)) #[#[3, 4], #[5, 6], #[7, 8]]
  let of (space : Nat) (channels : List Channel) (count : Nat := 3) := problems (file { header 2 1 count with
    colors := [⟨0, 0, .enumerated space⟩], channels := some channels } [] three)
  of 17 [⟨0, 0, 1⟩, ⟨1, 1, 0⟩, ⟨2, 65535, 65535⟩] == .inl [] && of 17 [⟨0, 0, 1⟩, ⟨1, 1, 0⟩, ⟨2, 1, 1⟩] == .inl [.jpeg2000 "I.5.3.6"]
    && of 17 [⟨0, 0, 1⟩, ⟨1, 1, 0⟩, ⟨2, 2, 1⟩] == .inl [.jpeg2000 "I.5.3.6"] && of 17 [⟨0, 0, 1⟩, ⟨1, 1, 1⟩, ⟨2, 65535, 65535⟩] == .inl []

#guard a_color_has_opacity_once

end Pdf.Jpeg2000Test
