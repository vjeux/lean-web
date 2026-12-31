import Pdf.Jpeg2000.Header

/-!
# Tile-parts (ITU-T T.800, A.3, A.4, A.6, A.7.4, B.11)

A codestream is its main header and then tile-parts, each a header and data. What tiles are coded like follows from both headers, and what they
have, from all of their parts behind each other.
-/

namespace Pdf.Jpeg2000

open Gen (Marker)

/-! ## Reading them (A.4) -/

structure TilePart where
  tile : Nat
  /-- Which one of its tile this is, and how many there are of it, if it says so (table A.6). -/
  index : Nat
  count : Option Nat
  settings : Settings
  /-- How long it is from its first marker on, and its data, with where they begin in the codestream. -/
  length : Nat := 0
  data : ByteArray
  place : Nat
deriving Inhabited

structure Codestream where
  size : Size
  main : Settings
  parts : List TilePart
  /-- Whether the marker of its end was there (A.4.4). -/
  isWhole : Bool
  faults : List Fault
deriving Inhabited

/-- A tile-part from behind its first marker on (A.4.2), whose length counts from that marker. The last one can leave its length open, and then has
all data up to the end. What is cut off is taken as far as it goes (B.11). -/
def readTilePart (components : Nat) (extension : Option String) : Reader TilePart := do
  let start := (← get).pos - 2
  let length ← parameter .Lsot 2 "A.4.2"
  let _ := length
  let tile ← parameter .Isot 2 "A.4.2"
  let psot ← parameter .Psot 4 "A.4.2"
  let index ← parameter .TPsot 1 "A.4.2"
  let count ← number 1
  note "A.4.2" (0 < count && count ≤ index)
  let s ← get
  let (settings, _) ← readSettings components false [.SOD] s.data.size { extension }
  let s ← get
  let ends := if psot = 0 then
      -- Up to the marker that ends the codestream, if it is there.
      let isEnd := 2 ≤ s.stop && s.pos ≤ s.stop - 2 && s.data[s.stop - 2]? = some 0xFF && s.data[s.stop - 1]? = some 0xD9
      if isEnd then s.stop - 2 else s.stop
    else start + psot
  if ends < s.pos then refuse "A.4.2"
  note "A.4.2" (s.stop < ends)
  let ends := min ends s.stop
  modify fun own => { own with pos := ends }
  return { tile, index, count := if count = 0 then none else some count, settings, length := ends - start, data := s.data.extract s.pos ends
           place := s.pos }

/-- The tile-parts, each behind the marker that begins it. Where the data are over before their end is said, what is there counts (A.4.4). -/
def readTileParts (components : Nat) (extension : Option String) : (fuel : Nat) → List TilePart → Reader (List TilePart × Bool)
  | 0, all => return (all.reverse, false)
  | fuel + 1, all => do
    let part ← readTilePart components extension
    if (← left) < 2 then
      note "A.4.4"
      return ((part :: all).reverse, false)
    match markerOf? (← number 2) with
    | some .SOT => readTileParts components extension fuel (part :: all)
    | some .EOC => return ((part :: all).reverse, true)
    | _ =>
      note "A.4.3"
      return ((part :: all).reverse, false)

/-- A codestream from its first marker on (A.3, A.4.1). -/
def readCodestream : Reader Codestream := do
  if markerOf? (← number 2) ≠ some .SOC then refuse "A.4.1"
  if markerOf? (← number 2) ≠ some .SIZ then refuse "A.5"
  let length ← parameter .Lsiz 2 "A.5.1"
  let size ← within (length - 2) readSize
  let components := size.components.size
  let (main, _) ← readSettings components true [.SOT] (← get).data.size { isExtended := size.capabilities.testBit 14 }
  if main.style.isNone then refuse "A.6.1"
  if main.quantization.isNone then refuse "A.6.4"
  let (parts, isWhole) ← readTileParts components main.extension (← get).data.size []
  return { size, main, parts, isWhole, faults := (← get).faults.reverse }

/-! ## What holds for a tile (A.6) -/

/-- How a component is coded in a tile, and how its coefficients were made smaller. -/
structure Choice where
  coding : Coding
  quantization : Quantization
  /-- By how much a region stands above the rest (A.6.3). -/
  shift : Nat := 0
deriving Repr, DecidableEq, Inhabited

/-- A tile-part among the data of its tile: where these end there, and the lengths of its packets if they are said, with the section of the segments that say
them (A.7.2, A.7.3). -/
structure PartOfTile where
  ends : Nat
  lengths : Option (String × List Nat) := none
deriving Repr, Inhabited

/-- What a tile is: its settings, the headers of its packets if they stand apart, and its data in their pieces. -/
structure Tile where
  index : Nat
  style : Style
  choices : Array Choice
  /-- The orders of the packets, one after the other, if they aren't that of the style (A.6.6). -/
  changes : Option (List Change)
  headers : Option ByteArray
  data : ByteArray
  /-- Where the data begin in the codestream, for what is wrong with them. -/
  place : Nat
  parts : List PartOfTile := []
  /-- From where on in the data of the tile the packets of each order in `changes` can stand, for no order is said behind its first packet (A.6.6). -/
  begins : List Nat := []
  /-- The section of the segments that have the headers, where they stand apart. -/
  headersPart : String := "A.7.5"
deriving Inhabited

/-- What goes before what: the segment for the component in the tile's own header, then the one for all components there, and then those of the
main header (A.6.1, A.6.2, A.6.4, A.6.5). -/
def choiceOf (main own : Settings) (component : Nat) : Option Choice := do
  let coding ← own.codings.lookup component <|> own.style.map (·.coding) <|> main.codings.lookup component <|> main.style.map (·.coding)
  let quantization ← own.quantizations.lookup component <|> own.quantization <|> main.quantizations.lookup component <|> main.quantization
  return { coding, quantization, shift := (own.regions.lookup component <|> main.regions.lookup component).getD 0 }

/-- The packets' headers of each tile-part, where the main header has all of them (A.7.4). -/
def packedInMain (main : Settings) : Option (List ByteArray) :=
  if main.packed.isEmpty then none
  else
    let all := joined main.packed
    some (counted all 4 (all.size + 1) 0).1

/-- The lengths of the packets of each tile-part, where the main header has all of them (A.7.2). -/
def lengthsInMain (main : Settings) : Option (List ByteArray) :=
  if main.lengths.isEmpty then none
  else
    let all := joined main.lengths
    some (counted all 1 (all.size + 1) 0).1

/-- The segments that only the first part of a tile can have (A.6.1 to A.6.5). -/
def onlyFirst : List Marker := [.COD, .COC, .RGN, .QCD, .QCC]

/-- A tile from its parts, which stand in their order, though parts of others can be between them (B.11). -/
def tileOf (stream : Codestream) (index : Nat) : Except Fault Tile := do
  let packed := packedInMain stream.main
  let own := stream.parts.zipIdx.filter (·.1.tile = index)
  let some (first, _) := own.head? | throw ⟨0, .jpeg2000 "A.4"⟩
  let wrong {α : Type} (part : String) : Except Fault α := throw ⟨first.place, .jpeg2000 part⟩
  if own.zipIdx.any fun ((part, _), i) => part.index ≠ i then wrong "A.4.2"
  if own.tail.any fun (part, _) => part.settings.markers.any onlyFirst.contains then wrong "A.6"
  let some style := first.settings.style <|> stream.main.style | wrong "A.6.1"
  let choices ← (List.range stream.size.components.size).mapM fun i =>
    match choiceOf stream.main first.settings i with
    | some choice => pure choice
    | none => wrong "A.6.4"
  let changes := own.filterMap (·.1.settings.changes)
  -- A tile whose packets come in other orders says so in its first part.
  if !changes.isEmpty && first.settings.changes.isNone then wrong "A.6.6"
  let inTile := own.any fun (part, _) => !part.settings.packed.isEmpty
  if packed.isSome && inTile then wrong "A.7.4"
  let headers := match packed with
    | some packed => some (own.foldl (init := .empty) fun all (_, i) => all ++ packed.getD i .empty)
    | none => if inTile then some (own.foldl (init := .empty) fun all (part, _) => all ++ joined part.settings.packed) else none
  -- PLT is about the packets of its own part, and PLM has an entry for each part of the codestream.
  let ofMain := lengthsInMain stream.main
  let (parts, begins, _) := own.foldl (init := (([] : List PartOfTile), ([] : List (List Nat)), 0)) fun (parts, begins, place) (part, i) =>
    let lengths := if part.settings.lengths.isEmpty then ofMain.map fun all => ("A.7.2", packetLengths (all.getD i .empty))
      else some ("A.7.3", packetLengths (joined part.settings.lengths))
    let ends := place + part.data.size
    ({ ends, lengths } :: parts, ((part.settings.changes.getD []).map fun _ => place) :: begins, ends)
  return {
    index, style, choices := choices.toArray, headers, parts := parts.reverse, begins := begins.reverse.flatten
    headersPart := if packed.isSome then "A.7.4" else "A.7.5"
    changes := if changes.isEmpty then stream.main.changes else some changes.flatten
    data := own.foldl (init := .empty) fun all (part, _) => all ++ part.data
    place := first.place }

/-- Whether `Rsiz` says that more is needed than T.800 has (table A.10), and a segment was there that it doesn't have. What such a one says of the samples
nobody here knows; what it can say in the fields of T.800's own segments is refused there. -/
def needsMore (stream : Codestream) : Bool :=
  stream.size.capabilities.testBit 15 && (stream.main.unknown ≠ [] || stream.parts.any (·.settings.unknown ≠ []))

/-- What else a codestream says of itself has to agree with what it is, and changes nothing in the image. A stream of which not all is there has it said once
(A.4.4), and then nothing is said of the parts that it lacks. -/
def disagreements (stream : Codestream) : List Fault :=
  let { size, main, parts, isWhole, faults := _ } := stream
  let says (part : String) (isWrong : Bool) : List Fault := if isWrong then [⟨0, .jpeg2000 part⟩] else []
  -- The number of a tile's parts, each time that it is said (A.4.2).
  let counts := parts.any fun part => part.count.any (· ≠ (parts.filter (·.tile = part.tile)).length)
  -- The lengths of the tile-parts in front of them all, one for each (A.7.1).
  let said := (main.tileParts.mergeSort fun a b => a.1 ≤ b.1).flatMap (·.2)
  let measures := said.length ≠ parts.length || (said.zip parts).zipIdx.any fun (((tile, length), part), i) =>
    -- Without its number the tile is the next one.
    tile.getD i ≠ part.tile || length ≠ part.length
  -- The lengths of all packets and their headers in the main header have an entry for each tile-part (A.7.2, A.7.4).
  let entries (pieces : List Piece) (bytes : Nat) : Bool :=
    let all := joined pieces
    let (own, isRight) := counted all bytes (all.size + 1) 0
    !isRight || own.length ≠ parts.length
  says "A.4.2" (isWhole && counts) ++ says "A.7.1" (isWhole && main.tileParts ≠ [] && measures) ++
    says "A.7.2" (isWhole && main.lengths ≠ [] && entries main.lengths 1) ++ says "A.7.4" (isWhole && main.packed ≠ [] && entries main.packed 4) ++
    -- A profile, which `Rsiz` says or PRF, but not both (A.5.3), and CAP, which is there if `Rsiz` says so (A.5.2).
    says "A.5.3" (main.profile.isSome && size.capabilities < 4095) ++ says "A.5.2" (size.capabilities.testBit 14 && !main.markers.contains .CAP)

end Pdf.Jpeg2000
