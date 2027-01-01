import Pdf.Filter.Decode
import Pdf.Jbig2.Write
import Pdf.Run.Words

/-!
# Streams of JBIG2 that nobody wrote (spec 070 FR6, FR21)

`pdf/jbig2` gives them to the decoder that browsers have. A number makes one: a page with some regions of each kind, whose sizes, places,
templates, operators and pictures follow from it, as `Encode` writes them.
-/

namespace Pdf.Run.Streams

open Jbig2
open Protocol (Json)

/-- Numbers that follow from the one before them, and look like chance. -/
abbrev Chance := StateM UInt64

/-- A number below another one. -/
def pick (below : Nat) : Chance Nat := modifyGet fun (state : UInt64) =>
  let state := state * 6364136223846793005 + 1442695040888963407
  ((state >>> 33).toNat % below, state)

def isYes : Chance Bool := return (← pick 2) = 1

/-- A number that isn't as far from 0 as another one. -/
def near (most : Nat) : Chance Int := return Int.ofNat (← pick (2 * most - 1)) - (Int.ofNat most - 1)

/-- A picture without any order, whose rows are as the one above them now and then. -/
def picture (width height : Nat) : Chance Bitmap := do
  let seed ← pick (2 ^ 31)
  let share := 1 + (← pick 4)
  let pixels : List UInt8 := (List.range (width * height)).map fun i =>
    let row := i / width - (if i / width % 4 = 3 then 1 else 0)
    let x := (row * width + i % width + seed) * 2654435761 % 2 ^ 32
    if x / 2 ^ 13 % 5 < share then 1 else 0
  return { width, height, pixels := ⟨pixels.toArray⟩ }

/-- Places of adaptive pixels that are known already. -/
def places (count : Nat) : Chance (List (Int × Int)) := (List.range count).mapM fun _ => do
  let up ← pick 5
  let x ← pick 24
  return if up = 0 then (-Int.ofNat x - 1, 0) else (Int.ofNat x - 12, -Int.ofNat up)

def operator (most : Nat) : Chance Jbig2.Operator :=
  return ([.or, .and, .xor, .xnor, .replace] : List Jbig2.Operator)[← pick most]?.getD .or

/-- A generic region (type 38), by the arithmetic coder or by that of T.6. -/
def genericRegion (number : Nat) (info : Info) : Chance (List UInt8) := do
  let own ← picture info.width info.height
  if (← pick 4) = 0 then
    let hasEnd ← isYes
    return Encode.segment number 38 1 [] (Encode.mmrSegment info own hasEnd)
  let template ← pick 4
  let others ← places (adaptiveCount template false)
  let adaptive := if ← isYes then nominal template false else others
  let isTypical ← isYes
  return Encode.segment number 38 1 [] (Encode.genericSegment info own { template, isTypical, adaptive })

/-- A region that waits and one that refines it (types 36 and 42), or a refinement of the page as it is there (type 42), which `page` gives.
One of the page has rows of whole bytes and doesn't go beyond the page's right edge: PDFium has other pixels than the text for any other one
(docs/disagreements.md). A page that grows has to have all of its rows in the end, `rows`. -/
def refinementRegion (number : Nat) (info : Info) (width : Nat) (rows : Option Nat) (page : Info → Option Bitmap) : Chance (List UInt8) := do
  let template ← pick 2
  let first ← places 1
  let (x, y) := (← near 5, ← near 5)
  let isNominal ← isYes
  let adaptive := if template ≠ 0 then [] else if isNominal then nominalRefinement else first ++ [(x, y)]
  let own ← picture info.width info.height
  let isTypical ← isYes
  let isOfPage ← isYes
  let part := { info with
    width := info.width / 8 * 8, height := min info.height (rows.getD (info.y + info.height) - info.y), operator := .replace }
  let isAlike := 0 < part.width && 0 < part.height && part.x + part.width ≤ width
  match if isOfPage && isAlike then page part else none with
  | some reference =>
    let own := own.part 0 0 part.width part.height
    let r : Refinement := { template, isTypical, adaptive, reference }
    return Encode.segment number 42 1 [] (Encode.refinementSegment part own r)
  | none =>
    let reference ← picture info.width info.height
    let r : Refinement := { template, isTypical, adaptive, reference }
    return Encode.segment number 36 1 [] (Encode.genericSegment info reference {}) ++
      Encode.segment (number + 1) 42 1 [number] (Encode.refinementSegment info own r)

/-- A symbol of a text, which can be refined. Where that gets no wider and stays where it is on X, it isn't moved by its whole height: PDFium
gives other pixels then, or none (docs/disagreements.md). -/
def instanceOf (symbols : Array Bitmap) (stripBits : Nat) (isRefining : Bool) : Chance Encode.Instance := do
  let symbol ← pick symbols.size
  let own := symbols[symbol]?.getD default
  let (wider, higher, x, y) := (← pick 4, ← pick 3, ← near 3, ← near 3)
  let other ← picture (own.width + wider) (own.height + higher)
  let isKnown := wider ≠ 0 || x ≠ 0 || (Int.ofNat higher / 2 + y).natAbs < own.height
  let refined := if isRefining && (← isYes) then some (other, x, if isKnown then y else -(Int.ofNat higher / 2)) else none
  let distance ← pick 20
  let inStrip ← pick (2 ^ stripBits)
  return { distance := Int.ofNat distance - 6, inStrip, symbol, refined }

/-- A dictionary of symbols and a text of them (types 0 and 6), some of which are refined. -/
def textRegion (number : Nat) (info : Info) : Chance (List UInt8) := do
  let count := 1 + (← pick 9)
  let sizes ← (List.range count).mapM fun _ => return (1 + (← pick 12), 1 + (← pick 5))
  let symbols ← (sizes.mergeSort fun a b => a.2 ≤ b.2).mapM fun (width, height) => picture width height
  let template ← pick 4
  let adaptive ← places (adaptiveCount template false)
  let isRefining ← isYes
  let refining ← pick 2
  let first ← places 1
  let (x, y) := (← near 3, ← near 3)
  let stripBits ← pick 4
  let strips ← (List.range (← pick 4)).mapM fun _ => do
    let instances ← (List.range (1 + (← pick 5))).mapM fun _ => instanceOf symbols.toArray stripBits isRefining
    return (Int.ofNat (← pick 5), instances)
  let corner := ([.bottomLeft, .topLeft, .bottomRight, .topRight] : List Corner)[← pick 4]?.getD .topLeft
  let (pixel, operator, isTransposed, offset) := (← pick 2, ← operator 4, ← isYes, ← pick 32)
  let t : Text :=
    { count := (strips.map (·.2.length)).sum, stripBits, symbolBits := bitsFor count, isRefining, pixel := pixel.toUInt8, operator, corner
      isTransposed, offset := Int.ofNat offset - 16, template := if isRefining then refining else 0
      adaptive := if isRefining && refining = 0 then first ++ [(x, y)] else [] }
  return Encode.segment number 0 1 [] (Encode.symbolSegment symbols { template, adaptive }) ++
    Encode.segment (number + 1) 6 1 [number] (Encode.textSegment info t symbols.toArray strips)

/-- A dictionary of patterns and a halftone (types 16 and 22), whose grid can be turned. -/
def halftoneRegion (number : Nat) (info : Info) : Chance (List UInt8) := do
  let count := 2 + (← pick 15)
  let (width, height) := (1 + (← pick 6), 1 + (← pick 6))
  let patterns ← (List.range count).mapM fun _ => picture width height
  let (template, own, isSkipping, operator, pixel) := (← pick 4, ← pick 4, ← isYes, ← operator 5, ← pick 2)
  let (gridWidth, gridHeight) := (1 + (← pick 9), 1 + (← pick 9))
  let (x, y, dx, dy) := (← near 1000, ← near 1000, ← pick 1200, ← pick 1200)
  let h : Halftone := { template := own, isSkipping, operator, pixel := pixel.toUInt8, gridWidth, gridHeight, x, y, dx, dy }
  let skip := h.skip info.width info.height width height
  let values ← (List.range (gridWidth * gridHeight)).mapM fun i => do
    let value ← pick count
    return if h.isSkipping && skip.pixels[i]? = some 1 then 0 else value
  return Encode.segment number 16 1 [] (Encode.patternSegment template patterns) ++
    Encode.segment (number + 1) 22 1 [number] (Encode.halftoneSegment info h patterns values)

/-- What is on the page that some segments make, for a refinement of it. -/
def shown (data : List UInt8) (info : Info) : Option Bitmap := do
  let segments ← (segmentsAt ⟨data.toArray⟩ (data.length + 1) 0).toOption
  let page ← (readPage segments (2 ^ 24)).toOption
  return page.picture.part info.x info.y info.width info.height

/-- The kinds of regions, by their numbers. -/
def kinds : List String := ["generic", "refinement", "text", "halftone"]

/-- A stream: its size, the kinds of its regions, and its data. With `only` it has one region of this kind. The page of one in four doesn't
say how high it is, and grows with what is on it until its only stripe is done. -/
def stream (only : Option Nat) : Chance (Nat × Nat × List String × List UInt8) := do
  let (width, height, pixel, more) := (1 + (← pick 90), 1 + (← pick 60), ← pick 2, ← pick 4)
  let isGrowing := (← pick 4) = 0
  let about : PageInfo :=
    { width, height := if isGrowing then none else some height, resolution := (0, 0), isLossless := true, hasRefinements := true
      needsBuffers := true, pixel := pixel.toUInt8, operator := .or, isOverridden := true, stripe := if isGrowing then some height else none }
  let last := if isGrowing then Encode.segment 97 50 1 [] (Encode.number 4 (height - 1)) else []
  let first := (([] : List String), Encode.segment 0 48 1 [] (Encode.page about))
  let (kinds, data) ← (List.range (if only.isSome then 1 else 1 + more)).foldlM (init := first) fun (all, data) i => do
    let (w, h, x, y, operator) := (1 + (← pick 40), 1 + (← pick 30), ← pick width, ← pick height, ← operator 5)
    let info : Info := { width := w, height := h, x, y, operator }
    let number := 2 * i + 1
    let any ← pick 4
    let kind := only.getD any
    let own ← match kind with
      | 0 => genericRegion number info
      | 1 => refinementRegion number info width (if isGrowing then some height else none) (shown (data ++ last))
      | 2 => textRegion number info
      | _ => halftoneRegion number info
    return (all ++ [kinds[kind]?.getD "?"], data ++ own)
  return (width, height, (if isGrowing then ["a page that grows"] else []) ++ kinds, data ++ last)

/-! ## Answers -/

def hex (data : ByteArray) : String :=
  let digit (value : UInt8) : Char := if value < 10 then .ofNat (48 + value.toNat) else .ofNat (87 + value.toNat)
  data.foldl (init := "") fun text byte => (text.push (digit (byte >>> 4))).push (digit (byte &&& 15))


/-- What the filter gives of some data, or why it stops. -/
def decoded (data : ByteArray) : List (String × Json) :=
  match Filter.jbig2 { version := ⟨2, 0⟩ } {} [] data with
  | .ok rows => [("rows", .str (hex rows))]
  | .error stop => [("wrong", .str (toString (repr stop)))]

/-- A page of a file by its number, 1 for black, or why there is none. -/
def pageOf (data : ByteArray) (number : Nat) : Json :=
  let stopped : Stop → Json
    | .unsupported what => Protocol.unsupported what
    | .limit which => Protocol.limit which
    | stop => .obj [("wrong", .str (toString (repr stop)))]
  match readPages data with
  | .error stop => stopped stop
  | .ok (pages, faults) =>
    match pages.lookup number with
    | none => .obj [("wrong", .str "no such page")]
    | some (.error stop) => stopped stop
    | some (.ok page) =>
      let { width, height, .. } := page.picture
      .obj [("width", .num width), ("height", .num height), ("rows", .str (hex page.picture.rows)),
        ("faults", .num (faults.length + page.faults.length))]

/-- `{"seed": 5}`, perhaps with `"kind"`, makes a stream and decodes it, and `{"data": "…"}` decodes one. `{"file": "…", "page": 1}` asks
for a page of a file (T.88, annex D). -/
def answer (request : Json) : Except String Json :=
  match request.field? "seed", request.field? "data", request.field? "file" with
  | some (.num seed), _, _ =>
    let only := match request.field? "kind" with | some (.num kind) => some kind.toNat | _ => none
    let ((width, height, kinds, data), _) := (stream only).run (UInt64.ofNat (seed.toNat * 7919 + 13))
    let data : ByteArray := ⟨data.toArray⟩
    return .obj <| [("width", .num width), ("height", .num height), ("kinds", .arr (kinds.map .str)), ("data", .str (hex data))] ++
      decoded data
  | _, some (.str text), _ =>
    match bytes? text with
    | some data => return .obj (decoded data)
    | none => throw "`data` is not in hexadecimal digits"
  | _, _, some (.str text) =>
    match bytes? text, request.field? "page" with
    | some data, some (.num page) => return pageOf data page.toNat
    | _, _ => throw "no page of a file in hexadecimal digits"
  | _, _, _ => throw "neither `seed` nor `data` nor `file`"

end Pdf.Run.Streams
