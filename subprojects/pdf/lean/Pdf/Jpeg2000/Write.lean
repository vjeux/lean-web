import Pdf.Jpeg2000.Encode
import Pdf.Jpeg2000.Image

/-!
# A codestream and a file from samples (ITU-T T.800, annexes A, B and F to I)

The tests' encoder beside its coder of blocks: the transforms, the packets, and everything that headers can say.
-/

namespace Pdf.Jpeg2000.Encode

open Gen (Kind Marker)

/-! ## The transforms (F.4, G.1 to G.3, E.2, H.2) -/

/-- `FDWT` (Figures F.19 and F.22): columns, and then rows, of each level from the highest one on. The coefficients of a level stand where the decoder
wants them, and the smaller image is what comes next. The lowest level comes first. -/
def decomposed {S α : Type} [Store S α] (filter : Filter S α) : (areas : List Area) → S → List (Area × S)
  | [], _ => []
  | [area], plane => [(area, plane)]
  | area :: smaller :: rest, plane =>
    let (plane, _) := throughRows filter area (throughColumns filter area (plane, Store.new (roomFor area)))
    let image := smaller.height.fold (init := (Store.new (smaller.width * smaller.height) : S)) fun y _ image =>
      smaller.width.fold (init := image) fun x _ image =>
        Store.set image (y * smaller.width + x) (Store.get plane (placeOf area (0, 0) (smaller.x0 + x) (smaller.y0 + y)))
    decomposed filter (smaller :: rest) image ++ [(area, plane)]

/-- The reversible transform of three components (G-3 to G-5). -/
def mixWhole (a b c : Array Int) : Array Int × Array Int × Array Int :=
  let own (of : Int → Int → Int → Int) := (Array.range a.size).map fun i => of (a[i]?.getD 0) (b[i]?.getD 0) (c[i]?.getD 0)
  (own fun a b c => (a + 2 * b + c) / 4, own fun _ b c => c - b, own fun a b _ => a - b)

/-- What an encoder is told. -/
structure Plan where
  size : Size
  style : Style
  codings : List (Nat × Coding) := []
  quantization : Quantization
  quantizations : List (Nat × Quantization) := []
  /-- By how much a region stands above the rest in a component, and whether a coefficient is in it (H.2.1): by its level and its place there. -/
  regions : List (Nat × Nat) := []
  isInRegion : (level x y : Nat) → Bool := fun _ x y => (x / 3 + y / 5) % 3 = 0
  changes : Option (List Change) := none
  /-- How many passes of a block with `count` ones are there with the end of a layer. -/
  layerEnd : (block layer count : Nat) → Nat := fun _ _ count => count
  /-- Whether each tile says how it is coded, and the main header says something else (A.6). -/
  isSaidByTiles : Bool := false
  /-- Whether a packet without anything has a header that says so of each block, and not only one bit. -/
  spellsEmpty : Bool := false
  /-- How many packets a tile-part has at most. -/
  packetsInPart : Nat := 2 ^ 32
  /-- Where the headers of packets stand: 0 in front of these, 1 in the tile-parts' headers, 2 in the main header (A.7.4, A.7.5). -/
  headersIn : Nat := 0
  /-- Which lengths are said: those of the tile-parts, and those of the packets in the tile-parts' headers or in the main one (A.7.1 to A.7.3). -/
  saysParts : Bool := false
  saysPackets : Bool := false
  saysAllPackets : Bool := false
  /-- Other segments of the main header, such as comments, as they are. -/
  others : ByteArray := .empty

/-- The settings of a tile as a decoder has them in the end. -/
def Plan.tile (plan : Plan) (index : Nat) : Tile :=
  let own : Settings :=
    { style := some plan.style, codings := plan.codings, regions := plan.regions, quantization := some plan.quantization
      quantizations := plan.quantizations }
  { index, style := plan.style, changes := plan.changes, headers := none, data := .empty, place := 0
    choices := ((List.range plan.size.components.size).filterMap (choiceOf own {})).toArray }

/-- The quantized coefficients of a component in a tile, level by level, each where the decoder wants it (E-9). -/
def coefficients (own : TileComponent) (samples : Samples) : List (Area × Array Int) :=
  let areas := (own.levels.toList.map (·.area)).reverse
  match samples with
  | .whole values => decomposed forward53 areas values
  | .real values => (decomposed forward97 areas values).zipIdx.map fun ((area, plane), r) =>
    let kindAt (x y : Nat) : Kind × Nat :=
      if r = 0 then (.LL, 0) else match (area.x0 + x) % 2, (area.y0 + y) % 2 with
        | 0, 0 => (.LL, 0)
        | 1, 0 => (.HL, 0)
        | 0, _ => (.LH, 1)
        | _, _ => (.HH, 2)
    (area, (Array.range plane.size).map fun i =>
      let (kind, place) := kindAt (i % area.width) (i / area.width)
      let (exponent, mantissa) := (stepOf own.choice.quantization own.choice.coding.levels r place).getD (0, 0)
      let value := Store.get plane i
      let own := (value.abs / stepSize own.component.bits kind exponent mantissa).floor.toInt64.toInt
      if value < 0 then -own else own)

/-! ## Packets (B.9 to B.12) -/

structure CodedBlock where
  /-- How many bit-planes have only 0s, and the data of the passes. -/
  missing : Nat
  words : Array Word
  /-- How many passes are there with the end of each layer. -/
  ends : Array Nat
  lblock : Nat := 3
deriving Inhabited

structure CodedPart where
  wide : Nat
  blocks : Array CodedBlock
  inclusion : Tree
  missing : Tree
deriving Inhabited

/-- Up to where the data of a piece go for its first passes. No packet has data that end with 0xFF (B.10.7). -/
def Word.cut (word : Word) (passes : Nat) : Nat :=
  if passes = 0 then 0
  else if word.needs.size ≤ passes then word.data.size
  else
    let own := min word.data.size (word.needs[passes - 1]?.getD 0)
    if own ≠ 0 && word.data[own - 1]? = some 0xFF then own - 1 else own

/-- What a block has between two of its passes: for each piece how many passes, and their bytes (B.10.7.2). -/
def CodedBlock.between (block : CodedBlock) (style : BlockStyle) (first last : Nat) : List (Nat × ByteArray) :=
  ((pieces style first (last - first)).foldl (init := (([] : List (Nat × ByteArray)), first)) fun (all, at_) count =>
    let (found, _) := block.words.foldl (init := (none, 0)) fun (found, start) (word : Word) =>
      let own := if found.isNone && at_ < start + word.needs.size then
          some (word.data.extract (word.cut (at_ - start)) (word.cut (at_ + count - start)))
        else found
      (own, start + word.needs.size)
    (all ++ [(count, found.getD .empty)], at_ + count)).1

/-- How many bits a number needs. -/
def lengthOf (n : Nat) : Nat := if n = 0 then 0 else n.log2 + 1

/-- A packet: its header and its data (B.10.8). -/
def packet (style : BlockStyle) (spellsEmpty : Bool) (layer : Nat) (parts : Array CodedPart) : Array CodedPart × ByteArray × ByteArray :=
  let shareOf (block : CodedBlock) : Nat × Nat :=
    (if layer = 0 then 0 else block.ends[layer - 1]?.getD 0, block.ends[layer]?.getD 0)
  let isEmpty := parts.all fun part => part.blocks.all fun block => (shareOf block).1 = (shareOf block).2
  if isEmpty && !spellsEmpty then (parts, (({} : Bits).push false).finish, .empty)
  else
    let (parts, bits, body) := parts.foldl (init := (#[], ({} : Bits).push true, ByteArray.empty)) fun (parts, bits, body) part =>
      let (part, bits, body) := part.blocks.size.fold (init := (part, bits, body)) fun j _ (part, bits, body) =>
        let block := part.blocks[j]?.getD default
        let (first, last) := shareOf block
        let (x, y) := (j % part.wide, j / part.wide)
        let (part, bits) := if first ≠ 0 then (part, bits.push (first < last))
          else
            let (inclusion, bits) := part.inclusion.write bits x y (layer + 1)
            ({ part with inclusion }, bits)
        if first = last then (part, bits, body)
        else
          let (part, bits) := if first ≠ 0 then (part, bits)
            else
              let (missing, bits) := part.missing.write bits x y 1000
              ({ part with missing }, bits)
          let shares := block.between style first last
          let growth := shares.foldl (init := 0) fun all (passes, data) => max all (lengthOf data.size - passes.log2 - block.lblock)
          let lblock := block.lblock + growth
          let bits := (((List.replicate growth true).foldl Bits.push (bits.passes (last - first))).push false)
          let bits := shares.foldl (init := bits) fun bits (passes, data) => bits.number data.size (lblock + passes.log2)
          let body := shares.foldl (init := body) fun body (_, data) => body ++ data
          ({ part with blocks := part.blocks.setIfInBounds j { block with lblock } }, bits, body)
      (parts.push part, bits, body)
    (parts, bits.finish, body)

/-- The blocks of a precinct, coded. -/
def codedParts (plan : Plan) (own : TileComponent) (precinct : Precinct) (planes : Array (Area × Array Int)) (seed : Nat) : Array CodedPart :=
  let r := precinct.level
  let (area, plane) := planes[r]?.getD default
  let { coding, quantization, shift } := own.choice
  (partsOf own precinct).mapIdx fun p part =>
    let offset := if r = 0 then (0, 0) else offsetOf part.kind
    let step := if r = 0 then 1 else 2
    let (exponent, _) := (stepOf quantization coding.levels r p).getD (0, 0)
    let most := planesOf quantization exponent + shift
    let blocks := part.blocks.mapIdx fun j block =>
      let (wide, high) := (block.area.width, block.area.height)
      let values := (Array.range (wide * high)).map fun i =>
        let x := step * (block.area.x0 + i % wide) + offset.1 - area.x0
        let y := step * (block.area.y0 + i / wide) + offset.2 - area.y0
        let own := plane[y * area.width + x]?.getD 0
        if shift ≠ 0 && plan.isInRegion r x y then own * 2 ^ shift else own
      let (count, words) := Encode.block coding.style part.kind wide high values 1000
      let passes := (words.toList.map (·.needs.size)).sum
      let ends := (Array.range plan.style.layers).map fun layer => min passes (plan.layerEnd (seed + 31 * p + j) layer passes)
      { missing := most - count, words, ends : CodedBlock }
    let high := if part.wide = 0 then 0 else blocks.size / part.wide
    let firstOf (block : CodedBlock) : Nat := (block.ends.findIdx? (0 < ·)).getD plan.style.layers
    { wide := part.wide, blocks, inclusion := .new part.wide high (blocks.map firstOf), missing := .new part.wide high (blocks.map (·.missing)) }

/-- The samples of a tile before its wavelet transform: moved (G-1), and the first three components together if the tile has that. -/
def prepared (plan : Plan) (components : Array TileComponent) (planes : Array (Array Int)) : Array Samples :=
  let own : Array (Array Int) := components.zipWith (bs := planes) fun own plane =>
    let whole := plan.size.ofComponent own.component
    let move : Int := if own.component.isSigned then 0 else 2 ^ (own.component.bits - 1)
    (Array.range (own.area.width * own.area.height)).map fun i =>
      let (x, y) := (own.area.x0 + i % own.area.width - whole.x0, own.area.y0 + i / own.area.width - whole.y0)
      plane[y * whole.width + x]?.getD 0 - move
  let real (values : Array Int) : FloatArray := ⟨values.map Float.ofInt⟩
  let of (i : Nat) (values : Array Int) : Samples :=
    if (components[i]?.map (·.choice.coding.isReversible)).getD true then .whole values else .real (real values)
  let all := own.mapIdx of
  if !plan.style.isTransformed then all
  else match all.toList with
    | .whole a :: .whole b :: .whole c :: rest =>
      let (a, b, c) := mixWhole a b c
      (.whole a :: .whole b :: .whole c :: rest).toArray
    | .real a :: .real b :: .real c :: rest =>
      let (a, b, c) := mixReal forwardFactors a b c
      (.real a :: .real b :: .real c :: rest).toArray
    | _ => all

/-- The packets of a tile in their order, each with its header and its data. -/
def packets (plan : Plan) (planes : Array (Array Int)) (index : Nat) : List (ByteArray × ByteArray) :=
  let tile := plan.tile index
  let components := componentsOf plan.size tile
  let samples := prepared plan components planes
  let coded := (components.zipWith (bs := samples) coefficients).map (·.toArray)
  let precincts := precinctsOf (plan.size.tile index) components
  let start := precincts.mapIdx fun i precinct =>
    (0, codedParts plan (components[precinct.component]?.getD default) precinct (coded[precinct.component]?.getD #[]) (97 * i))
  let runs := (changesOf tile).flatMap (runsOf precincts)
  let (_, all) := runs.foldl (init := (start, [])) fun state run => run.count.fold (init := state) fun i _ (states, all) =>
    let (at_, layer) := run.packet i
    let (next, parts) := states[at_]?.getD (0, #[])
    if next ≠ layer then (states, all)
    else
      let component := (precincts[at_]?.map (·.component)).getD 0
      let style := (components[component]?.getD default).choice.coding.style
      let (parts, header, body) := packet style plan.spellsEmpty layer parts
      (states.setIfInBounds at_ (layer + 1, parts), (header, body) :: all)
  all.reverse

/-! ## Segments (annex A) -/

def be (value bytes : Nat) : ByteArray := ⟨((List.range bytes).map fun i => (value / 256 ^ (bytes - 1 - i)).toUInt8).toArray⟩
def joinAll (all : List ByteArray) : ByteArray := all.foldl (· ++ ·) .empty
def segment (marker : Marker) (all : List ByteArray) : ByteArray :=
  let body := joinAll all
  joinAll [be (codeOf marker) 2, be (body.size + 2) 2, body]

def sizeSegment (size : Size) : ByteArray :=
  segment .SIZ <| [be size.capabilities 2] ++
    ([size.x, size.y, size.xo, size.yo, size.xt, size.yt, size.xto, size.yto].map (be · 4)) ++ [be size.components.size 2] ++
    size.components.toList.map fun own => joinAll [be (own.bits - 1 + if own.isSigned then 128 else 0) 1, be own.dx 1, be own.dy 1]

def codingBytes (coding : Coding) : List ByteArray :=
  let { bypasses, resets, terminates, isCausal, isPredictable, hasSymbols } := coding.style
  let style := ([bypasses, resets, terminates, isCausal, isPredictable, hasSymbols].zipIdx.map fun (own, i) => if own then 2 ^ i else 0).sum
  [be coding.levels 1, be (coding.xcb - 2) 1, be (coding.ycb - 2) 1, be style 1, be (if coding.isReversible then 1 else 0) 1] ++
    (coding.precincts.getD []).map fun (px, py) => be (16 * py + px) 1

def progressionByte : Progression → ByteArray
  | .LRCP => be 0 1
  | .RLCP => be 1 1
  | .RPCL => be 2 1
  | .PCRL => be 3 1
  | .CPRL => be 4 1

def styleSegment (style : Style) : ByteArray :=
  let own := (if style.coding.precincts.isSome then 1 else 0) + (if style.marksPackets then 2 else 0) + if style.marksHeaders then 4 else 0
  segment .COD <| [be own 1, progressionByte style.progression, be style.layers 2, be (if style.hasArrays then 2 else if style.isTransformed then 1 else 0) 1] ++ codingBytes style.coding

def quantizationBytes (own : Quantization) : List ByteArray :=
  let first (style : Nat) : ByteArray := be (32 * own.guardBits + style + if own.isTrellis then 8 else 0) 1
  match own.steps with
  | .none exponents => first 0 :: exponents.toList.map fun exponent => be (8 * exponent) 1
  | .derived exponent mantissa => [first 1, be (2048 * exponent + mantissa) 2]
  | .expounded steps => first 2 :: steps.toList.map fun (exponent, mantissa) => be (2048 * exponent + mantissa) 2

def changesSegment (wide : Nat) (changes : List Change) : ByteArray :=
  segment .POC <| changes.flatMap fun own =>
    [be own.firstLevel 1, be own.firstComponent wide, be own.lastLayer 2, be own.lastLevel 1,
      be (if wide = 1 && own.lastComponent = 256 then 0 else own.lastComponent) wide, progressionByte own.progression]

/-- How everything is coded, as either header can say it. -/
def settingsSegments (plan : Plan) : ByteArray :=
  let wide := if plan.size.components.size < 257 then 1 else 2
  joinAll <| [styleSegment plan.style] ++
    (plan.codings.map fun (c, coding) => segment .COC <| [be c wide, be (if coding.precincts.isSome then 1 else 0) 1] ++ codingBytes coding) ++
    [segment .QCD (quantizationBytes plan.quantization)] ++
    (plan.quantizations.map fun (c, own) => segment .QCC (be c wide :: quantizationBytes own)) ++
    (plan.regions.map fun (c, shift) => segment .RGN [be c wide, be 0 1, be shift 1]) ++
    (plan.changes.toList.map (changesSegment wide))

/-- The length of a packet, seven bits in each byte (table A.36). -/
def packetLength (n : Nat) : ByteArray :=
  let count := max 1 ((lengthOf n + 6) / 7)
  ⟨((List.range count).map fun i => (n / 128 ^ (count - 1 - i) % 128 + if i + 1 = count then 0 else 128).toUInt8).toArray⟩

/-- Some things in groups of so many. -/
def groups {α : Type} (count : Nat) : (fuel : Nat) → List α → List (List α)
  | 0, _ => []
  | fuel + 1, all => if all.isEmpty then [] else all.take count :: groups count fuel (all.drop count)

/-- Pieces behind each other in segments that are numbered (A.7.2 to A.7.5), a few in each. One with fewer than `least` bytes has those of the next one, too, for no segment
is shorter than its table says: that of PPM can't be shorter than 7 bytes (table A.38), also where it only goes on with what the one before it began. -/
def numbered (marker : Marker) (pieces : List ByteArray) (least : Nat := 1) : ByteArray :=
  let all := (groups (pieces.length / 200 + 3) (pieces.length + 1) pieces).map joinAll
  let all := all.foldr (init := []) fun own rest => match rest with
    | next :: rest => if own.size < least || next.size < least then (own ++ next) :: rest else own :: next :: rest
    | [] => [own]
  joinAll <| all.zipIdx.map fun (own, i) => segment marker [be i 1, own]

/-- A codestream: its samples are whole planes of the components. The parts of all tiles stand between each other (B.11). -/
def codestream (plan : Plan) (planes : Array (Array Int)) : ByteArray :=
  let count := plan.size.tilesWide * plan.size.tilesHigh
  let mark (header : ByteArray) : ByteArray := if plan.style.marksHeaders then header ++ be (codeOf .EPH) 2 else header
  let tiles := (List.range count).map fun t =>
    let all := (packets plan planes t).zipIdx.map fun ((header, body), i) =>
      let sop := if plan.style.marksPackets && i % 3 ≠ 1 then joinAll [be (codeOf .SOP) 2, be 4 2, be (i % 65536) 2] else .empty
      (sop, mark header, body)
    -- A tile has no more than 255 parts (table A.5).
    let parts := groups (max plan.packetsInPart (overUp all.length 255)) (all.length + 1) all
    (t, if parts.isEmpty then [[]] else parts)
  let most := tiles.foldl (init := 0) fun most (_, parts) => max most parts.length
  let order := (List.range most).flatMap fun i => tiles.filterMap fun (t, parts) => (parts[i]?).map fun own => (t, i, parts.length, own)
  let lengthsOf (own : List (ByteArray × ByteArray × ByteArray)) : List ByteArray := own.map fun (sop, header, body) =>
    packetLength (body.size + sop.size + if plan.headersIn = 0 then header.size else 0)
  let written := order.map fun (t, i, parts, own) =>
    let header := joinAll [
      if i = 0 && plan.isSaidByTiles then settingsSegments plan else .empty,
      if plan.saysPackets then numbered .PLT (lengthsOf own) else .empty,
      if plan.headersIn = 1 then numbered .PPT (own.map fun (own : ByteArray × ByteArray × ByteArray) => own.2.1) else .empty]
    let data := joinAll (own.map fun (sop, header, body) => if plan.headersIn = 0 then sop ++ header ++ body else sop ++ body)
    let length := 14 + header.size + data.size
    (t, length, joinAll [segment .SOT [be t 2, be length 4, be i 1, be (if i % 2 = 0 then parts else 0) 1], header, be (codeOf .SOD) 2, data])
  -- The other settings that a main header has, where all tiles say their own.
  let main := if plan.isSaidByTiles then
      settingsSegments { plan with
        style := { plan.style with layers := 7, isTransformed := false, coding := { plan.style.coding with levels := 1, xcb := 3, precincts := none } }
        codings := [(0, { plan.style.coding with levels := 2, ycb := 3, precincts := none })]
        quantization := { guardBits := 1, steps := .derived 9 5 }, quantizations := [(0, { guardBits := 3, steps := .derived 9 7 })]
        regions := [], changes := none }
    else settingsSegments plan
  let packed := order.flatMap fun (_, _, _, own) =>
    let headers : List ByteArray := own.map fun (own : ByteArray × ByteArray × ByteArray) => own.2.1
    let size := be (joinAll headers).size 4
    match headers with
    | [] => [size]
    | first :: rest => (size ++ first) :: rest
  let all := order.map fun (_, _, _, own) =>
    let lengths := joinAll (lengthsOf own)
    be lengths.size 1 ++ lengths
  joinAll <| [be (codeOf .SOC) 2, sizeSegment plan.size, main, plan.others,
    if plan.saysParts then segment .TLM ([be 0 1, be 0x60 1] ++ written.map fun (t, length, _) => be t 2 ++ be length 4) else .empty,
    if plan.saysAllPackets then numbered .PLM all else .empty, if plan.headersIn = 2 then numbered .PPM packed (least := 4) else .empty] ++
    written.map (·.2.2) ++ [be (codeOf .EOC) 2]

/-! ## Files (annex I) -/

def box (kind : Gen.Box) (all : List ByteArray) : ByteArray :=
  let body := joinAll all
  joinAll [be (body.size + 8) 4, be ((Gen.boxes.lookup kind).getD 0) 4, body]

def depthByte (own : Nat × Bool) : ByteArray := be (own.1 - 1 + if own.2 then 128 else 0) 1

/-- A value of a palette, in as many bytes as its column needs. -/
def paletteValue (column : Nat × Bool) (value : Int) : ByteArray := be (value % 2 ^ column.1).toNat ((column.1 + 7) / 8)

def headerBoxes (header : FileHeader) : List ByteArray :=
  [box .ihdr [be header.height 4, be header.width 4, be header.components 2, (header.depth.map depthByte).getD (be 255 1), be 7 1,
    be (if header.isUnknown then 1 else 0) 1, be (if header.hasRights then 1 else 0) 1]] ++
  (header.depths.toList.map fun all => box .bpcc (all.map depthByte)) ++
  (header.colors.map fun own => box .colr <| match own.method with
    | .enumerated space => [be 1 1, be (own.precedence % 256).toNat 1, be own.approximation 1, be space 4]
    | .profile icc => [be 2 1, be (own.precedence % 256).toNat 1, be own.approximation 1, icc]
    | .lab code => [be 1 1, be (own.precedence % 256).toNat 1, be own.approximation 1, be 14 4] ++
      code.toList.flatMap fun own => [own.l.1, own.l.2, own.a.1, own.a.2, own.b.1, own.b.2, own.illuminant].map (be · 4)
    | .other method data => [be method 1, be (own.precedence % 256).toNat 1, be own.approximation 1, data]) ++
  (header.palette.toList.map fun own => box .pclr <|
    [be own.entries.size 2, be own.columns.length 1] ++ own.columns.map depthByte ++
      own.entries.toList.flatMap fun entry => (own.columns.zip entry.toList).map fun (column, value) => paletteValue column value) ++
  (header.mappings.toList.map fun all => box .cmap <| all.map fun own =>
    joinAll [be own.component 2, be (if own.column.isSome then 1 else 0) 1, be (own.column.getD 0) 1]) ++
  (match header.capture, header.display with
    | none, none => []
    | capture, display =>
      let of (kind : Gen.Box) (own : Resolution) : ByteArray :=
        box kind [be own.1.num.toNat 2, be own.1.den 2, be own.2.num.toNat 2, be own.2.den 2, be 0 2]
      [box .res ((capture.toList.map (of .resc)) ++ (display.toList.map (of .resd)))]) ++
  (header.channels.toList.map fun all => box .cdef <| be all.length 2 :: all.map fun own =>
    joinAll [be own.index 2, be own.kind 2, be own.association 2])

/-- A file, with other boxes between its header and its codestream. -/
def file (header : FileHeader) (others : List ByteArray) (codestream : ByteArray) : ByteArray :=
  joinAll <| [box .jP [be 0x0D0A870A 4], box .ftyp [be ownBrand 4, be 0 4, be ownBrand 4], box .jp2h (headerBoxes header)] ++ others ++
    [box .jp2c [codestream]]

end Pdf.Jpeg2000.Encode
