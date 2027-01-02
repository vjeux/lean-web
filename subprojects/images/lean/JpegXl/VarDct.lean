import JpegXl.Frame
import JpegXl.Matrix

/-!
# Frames of cosine transforms (ISO/IEC 18181-1, annexes G and I)

A frame is cut into blocks of 8 × 8 samples, and one transform covers one or more of them. The lowest frequencies of all blocks are an image of their own, eight times
smaller, which comes first; the others follow in groups, and in several passes where a frame says so.

Channels are counted as X, Y and B, or as Cb, Y and Cr.
-/

namespace JpegXl

/-! ## What a frame says once (I.2) -/

/-- The contexts of blocks (I.2.2). -/
structure BlockContexts where
  /-- From which numbers on a low frequency of each channel, and a multiplier, has another context. -/
  low : Array (Array Int) := #[#[], #[], #[]]
  quant : Array Nat := #[]
  all : Array Nat := Gen.blockContexts
  count : Nat := 15
deriving Inhabited

def BlockContexts.read : M BlockContexts := do
  if ← bool then return {}
  let low ← many 3 do many (← u 4) do return signed (← u32 (.bits 4) (.bits 8 16) (.bits 16 272) (.bits 32 65808))
  let quant ← many (← u 4) do return 1 + (← u32 (.bits 2) (.bits 3 4) (.bits 5 12) (.bits 8 44))
  let size := low.foldl (fun n one => n * (one.size + 1)) (39 * (quant.size + 1))
  must "I.2.2" (size ≤ 39 * 64)
  let (all, count) ← readClusters size
  must "I.2.2" (count ≤ 16)
  return { low, quant, all, count }

/-- How many of some thresholds a number is above. -/
@[inline] def above (n : Int) (thresholds : Array Int) : Nat := thresholds.foldl (init := 0) fun k t => if n > t then k + 1 else k

/-- `BlockContext` (I.4) -/
def BlockContexts.of (own : BlockContexts) (channel order quant : Nat) (low : Nat → Int) : Nat :=
  let i := (if channel < 2 then 1 - channel else 2) * 13 + order
  let i := i * (own.quant.size + 1) + own.quant.foldl (init := 0) fun k t => if quant > t then k + 1 else k
  let part (c : Nat) (k : Nat) : Nat := k * ((own.low.getD c #[]).size + 1) + above (low c) (own.low.getD c #[])
  let i := own.low.foldl (init := i) fun i one => i * (one.size + 1)
  own.all.getD (i + part 1 (part 2 (part 0 0))) 0

/-- `LfChannelCorrelation` (Table I.3): what of the luma is in the two others. -/
structure Correlation where
  factor : Nat := 84
  x : Float := 0
  b : Float := 1
  lowX : Int := 0
  lowB : Int := 0
deriving Inhabited

def Correlation.read : M Correlation := do
  if ← bool then return {}
  let factor ← u32 (.value 84) (.value 256) (.bits 8 2) (.bits 16 258)
  return { factor, x := ← f16, b := ← f16, lowX := Int.ofNat (← u 8) - 128, lowB := Int.ofNat (← u 8) - 128 }

/-- `kX` and `kB` (I.6) -/
def Correlation.of (own : Correlation) (x b : Int) : Float × Float :=
  (own.x + Float.ofInt x / Float.ofNat own.factor, own.b + Float.ofInt b / Float.ofNat own.factor)

/-- What a frame of cosine transforms says before its groups (Table G.1). -/
structure Quantizer where
  scale : Nat := 1
  low : Nat := 16
  contexts : BlockContexts := {}
  correlation : Correlation := {}
deriving Inhabited

def Quantizer.read : M Quantizer := do
  let scale ← u32 (.bits 11 1) (.bits 11 2049) (.bits 12 4097) (.bits 16 8193)
  let low ← u32 (.value 16) (.bits 5 1) (.bits 8 1) (.bits 16 1)
  return { scale, low, contexts := ← BlockContexts.read, correlation := ← Correlation.read }

/-- `LfChannelDequantization` (G.1.2), already divided by 128. -/
def readLowFactors : M (Array Float) := do
  let all : Array Float ← if ← bool then pure #[Gen.lowFrequency.m_x_lf, Gen.lowFrequency.m_y_lf, Gen.lowFrequency.m_b_lf] else many 3 f16
  return all.map (· / 128)

/-! ## The low frequencies and what each block has (G.2) -/

/-- What is known of the blocks of a frame. -/
structure Blocks where
  /-- How many blocks there are across and down. -/
  width : Nat
  height : Nat
  /-- For the first block of a transform 1 more than its kind, and for the others that it covers 0. -/
  kinds : Array Nat
  /-- `HfMul`, for each block. -/
  quants : Array Nat
  /-- `Sharpness` -/
  sharpness : Array Nat
  /-- For each square of 8 × 8 blocks. -/
  xFromY : Array Int
  bFromY : Array Int
  /-- `LfQuant`, by channels. A frame that takes the low frequencies from another has numbers below every threshold (G.2.2). -/
  lowQuants : Array Channel
  /-- The image of the low frequencies. -/
  low : Array Plane
deriving Inhabited

namespace Blocks

def tiles (own : Blocks) : Nat := ceilDiv own.width 8

/-- The blocks of a frame before anything of them is read. Their numbers go up to a multiple of the largest factor that a channel says (F.2). -/
def new (header : Header) (low? : Option (Array Plane)) : Blocks :=
  let most := header.chromaMost
  let up (n shift : Nat) : Nat := ceilDiv n (8 <<< shift) <<< shift
  let width := up header.codedWidth most.1
  let height := up header.codedHeight most.2
  let tiles := ceilDiv width 8 * ceilDiv height 8
  let size (c : Nat) : Nat × Nat := (width >>> (header.chromaShift c).1, height >>> (header.chromaShift c).2)
  { width, height, kinds := .replicate (width * height) 0, quants := .replicate (width * height) 0, sharpness := .replicate (width * height) 0
    xFromY := .replicate tiles 0, bFromY := .replicate tiles 0
    lowQuants := (Array.range 3).map fun c => { width := (size c).1, height := (size c).2, samples := .replicate ((size c).1 * (size c).2) (if header.usesLowFrequencyFrame then -(2 ^ 62) else 0) }
    low := low?.getD ((Array.range 3).map fun c => .empty (size c).1 (size c).2) }

/-- The factor for the low frequencies of each channel (I.2.1). -/
def lowFactor (header : Header) (q : Quantizer) (factors : Array Float) (c : Nat) : Float :=
  let _ := header
  65536 * factors.getD c 0 / Float.ofNat (q.scale * q.low)

/-- `LF coefficients` of a group (G.2.2, I.5.2, I.6). `left` and `top` are in blocks. -/
def readLow (own : Blocks) (depth : Nat) (header : Header) (q : Quantizer) (factors : Array Float) (global? : Option Contexts) (stream left top width height : Nat) : M Blocks := do
  let extra ← u 2
  let size (c : Nat) : Nat × Nat := (width >>> (header.chromaShift c).1, height >>> (header.chromaShift c).2)
  -- The channels come as Y, X and B.
  let order : List Nat := [1, 0, 2]
  let read ← readModular depth (order.toArray.map fun c => { width := (size c).1, height := (size c).2 }) stream global?
  let part (c : Nat) : Channel := read.getD (order.findIdx (· = c)) default
  let mut own := own
  for c in [0:3] do
    let shift := header.chromaShift c
    own := { own with lowQuants := own.lowQuants.modify c fun all => all.paste (left >>> shift.1) (top >>> shift.2) (part c) }
  let value (c x y : Nat) : Float := lowFactor header q factors c * Float.ofInt ((part c).at_ x y) / Float.ofNat (1 <<< extra)
  let (kx, kb) := if header.isSubsampled then (0, 0) else q.correlation.of q.correlation.lowX q.correlation.lowB
  for c in [0:3] do
    let shift := header.chromaShift c
    let k := match c with | 0 => kx | 2 => kb | _ => 0
    let isMixed := !header.isSubsampled && c ≠ 1
    own := { own with low := own.low.modify c fun p =>
      { p with samples := (part c).height.fold (init := p.samples) fun y _ all => (part c).width.fold (init := all) fun x _ all =>
          all.put (((top >>> shift.2) + y) * p.width + (left >>> shift.1) + x) (if isMixed then value c x y + k * value 1 x y else value c x y) } }
  return own

/-- The four channels of `HF metadata` for a part with so many blocks across and down (G.2.4). The first two have an eighth of the samples of the last one, whose samples are those of the blocks, and the third isn't a part of the image; it counts as one that is, as everywhere
(docs/spec-issues). -/
def metadataChannels (width height count : Nat) : Array Channel :=
  let tiles : Channel := { width := ceilDiv width 8, height := ceilDiv height 8, hshift := 3, vshift := 3 }
  #[tiles, tiles, { width := count, height := 2 }, { width, height }]

-- From https://github.com/libjxl/jxl-rs/blob/v0.8.0/jxl/src/frame/modular/mod.rs#L1195-L1341
-- From https://github.com/libjxl/libjxl/blob/v0.13.0/lib/jxl/dec_modular.cc#L467-L562
/-- `HF metadata` of a group (G.2.4). -/
def readMetadata (own : Blocks) (depth : Nat) (header : Header) (global? : Option Contexts) (stream left top width height : Nat) : M Blocks := do
  let count := 1 + (← u (ceilLog2 (width * height)))
  must "G.2.4" (count ≤ width * height)
  let all ← readModular depth (metadataChannels width height count) stream global?
  let one (i : Nat) : Channel := all.getD i default
  let tiles := one 0
  let isBrowser := (← read).isBrowser
  let tile (all : Array Int) (from_ : Channel) : Array Int :=
    tiles.height.fold (init := all) fun y _ all => tiles.width.fold (init := all) fun x _ all => all.setIfInBounds ((top / 8 + y) * own.tiles + left / 8 + x) (if isBrowser then max (-128) (min 127 (from_.at_ x y)) else from_.at_ x y)
  let mut own := { own with xFromY := tile own.xFromY (one 0), bFromY := tile own.bFromY (one 1) }
  let sharp := one 3
  must "G.2.4" (sharp.samples.all fun s => 0 ≤ s && s < 8)
  own := { own with sharpness := height.fold (init := own.sharpness) fun y _ all => width.fold (init := all) fun x _ all =>
    all.setIfInBounds ((top + y) * own.width + left + x) (sharp.at_ x y).toNat }
  let info := one 2
  let groupBlocks := header.group / 8
  let mut next := 0
  for y in [0:height] do
    for x in [0:width] do
      -- A block that a transform covers already has a multiplier, which is never 0.
      if own.quants.getD ((top + y) * own.width + left + x) 0 ≠ 0 then continue
      must "G.2.4" (next < count)
      let type := info.at_ next 0
      let quant := info.at_ next 1
      must "G.2.4" (0 ≤ type && type < 27)
      -- Nobody can divide by 0, and a number below it means nothing: the least one that there is counts then (docs/open-points.md). Browsers have a largest one, too.
      let quant := if isBrowser then min 255 (max 0 quant) else max 0 quant
      next := next + 1
      let kind := Kind.all.getD type.toNat default
      must "G.2.4" (x + kind.across ≤ width && y + kind.down ≤ height && x / groupBlocks = (x + kind.across - 1) / groupBlocks &&
        y / groupBlocks = (y + kind.down - 1) / groupBlocks)
      let places := (List.range kind.down).flatMap fun j => (List.range kind.across).map fun i => (top + y + j) * own.width + left + x + i
      must "G.2.4" (places.all fun p => own.quants.getD p 0 = 0)
      let quants := places.foldl (init := own.quants) fun all p => all.setIfInBounds p (1 + quant.toNat)
      own := { own with quants, kinds := own.kinds.setIfInBounds ((top + y) * own.width + left + x) (1 + type.toNat) }
  must "G.2.4" (next = count)
  return own

/-- Smooths the low frequencies where they are nearly flat (I.5.2). -/
def smoothed (own : Blocks) (steps : Nat → Float) : Blocks :=
  let p (c : Nat) : Plane := own.low.getD c default
  let (width, height) := ((p 0).width, (p 0).height)
  if width < 3 || height < 3 then own else
  let mean (c x y : Nat) : Float :=
    let s (i j : Nat) : Float := (p c).at_ (x + i - 1) (y + j - 1)
    0.05226273532324128 * s 1 1 + 0.20345139757231578 * (s 0 1 + s 2 1 + s 1 0 + s 1 2) + 0.0334829185968739 * (s 0 0 + s 2 0 + s 0 2 + s 2 2)
  let part (c x y : Nat) : Float :=
    if x = 0 || y = 0 || x + 1 = width || y + 1 = height then (p c).at_ x y else
    let off (c : Nat) : Float := (mean c x y - (p c).at_ x y).abs / steps c
    let gap := max 0.5 (max (off 0) (max (off 1) (off 2)))
    let s := (p c).at_ x y
    (mean c x y - s) * max 0 (3 - 4 * gap) + s
  { own with low := (Array.range 3).map fun c => .make width height (part c) }

end Blocks

/-! ## The high frequencies (I.3, I.4) -/

/-- What a pass says before its groups (I.3): the order of the coefficients for each order and channel, and the distributions. -/
structure Pass where
  orders : Array (Array Nat)
  coder : Coder
deriving Inhabited

/-- `HfPass` (I.3) -/
def Pass.read (natural : Array (Thunk (Array Nat))) (contexts presets : Nat) : M Pass := do
  let used ← u32 (.value 0x5F) (.value 0x13) (.value 0) (.bits 13)
  let mut orders : Array (Array Nat) := #[]
  let own? ← if used = 0 then pure none else some <$> readCoder 8
  if let some own := own? then own.start
  for b in [0:13] do
    let order := (natural.getD b default).get
    for _ in [0:3] do
      match own?, used.testBit b with
      | some own, true =>
        let moved ← permutation own order.size (order.size / 64)
        orders := orders.push (moved.map fun i => order.getD i 0)
      | _, _ => orders := orders.push order
  if let some own := own? then own.finish
  return { orders, coder := ← readCoder (495 * presets * contexts) }

/-- One block of a group with its kind, its place in blocks, and the place of its coefficients. -/
structure Block where
  type : Nat
  x : Nat
  y : Nat
  first : Nat
deriving Inhabited

/-- The blocks of a group in their order. -/
def Blocks.ofGroup (own : Blocks) (left top width height : Nat) : Array Block :=
  (height.fold (init := ((#[] : Array Block), 0)) fun y _ all => width.fold (init := all) fun x _ (all, next) =>
    match own.kinds.getD ((top + y) * own.width + left + x) 0 with
    | 0 => (all, next)
    | type + 1 => (all.push { type, x := left + x, y := top + y, first := next }, next + 64 * (Kind.all.getD type default).blocks)).1

/-- Reads the coefficients of a group in one pass, and adds them to those of the passes before (I.4). -/
def readCoefficients (own : Blocks) (header : Header) (q : Quantizer) (pass : Pass) (presets shift : Nat) (blocks : Array Block) (left top : Nat)
    (all : Array (Array Int)) : M (Array (Array Int)) := do
  let preset ← u (ceilLog2 presets)
  must "I.4" (preset < presets)
  let count := q.contexts.count
  let offset := 495 * count * preset
  let across := header.group / 8
  let mut all := all
  let mut nonZeros : Array (Array Nat) := .replicate 3 (.replicate (across * across) 32)
  pass.coder.start
  for block in blocks do
    let kind := Kind.all.getD block.type default
    let size := 64 * kind.blocks
    let quant := own.quants.getD (block.y * own.width + block.x) 0
    let low (c : Nat) : Int :=
      let shift := header.chromaShift c
      (own.lowQuants.getD c default).at_ (block.x >>> shift.1) (block.y >>> shift.2)
    for c in [1, 0, 2] do
      let (h, v) := header.chromaShift c
      if block.x % (1 <<< h) ≠ 0 || block.y % (1 <<< v) ≠ 0 then continue
      let context := q.contexts.of c kind.order quant low
      let (x, y) := ((block.x - left) >>> h, (block.y - top) >>> v)
      let own := nonZeros.getD c #[]
      let near (x y : Nat) : Nat := own.getD (y * across + x) 0
      let expected := if x = 0 && y = 0 then 32 else if x = 0 then near x (y - 1) else if y = 0 then near (x - 1) y else (near x (y - 1) + near (x - 1) y + 1) / 2
      let expected := min expected 64
      let count_ ← pass.coder.uint (context + count * (if expected < 8 then expected else 4 + expected / 2) + offset)
      must "I.4" (count_ ≤ size - kind.blocks)
      let each := (count_ + kind.blocks - 1) / kind.blocks
      nonZeros := nonZeros.modify c fun own => kind.down.fold (init := own) fun j _ own => kind.across.fold (init := own) fun i _ own =>
        if x + i < across then own.setIfInBounds ((y + j) * across + x + i) each else own
      let order := pass.orders.getD (3 * kind.order + c) #[]
      let base := context * 458 + 37 * count + offset
      let mut left_ := count_
      let mut before := if count_ > size / 16 then 0 else 1
      let mut own := all.getD c #[]
      all := all.setIfInBounds c #[]
      for k in [kind.blocks:size] do
        if left_ = 0 then break
        let number := Gen.coefficientCounts.getD ((left_ + kind.blocks - 1) / kind.blocks) 0 + Gen.coefficientPlaces.getD (k / kind.blocks) 0
        let coefficient ← pass.coder.uint (number * 2 + before + base)
        if coefficient = 0 then before := 0
        else
          before := 1
          left_ := left_ - 1
          own := own.modify (block.first + order.getD k 0) (· + signed coefficient * 2 ^ shift)
      must "I.4" (left_ = 0)
      all := all.setIfInBounds c own
  pass.coder.finish
  return all

/-! ## Samples (I.5.3, I.6, I.8, I.9) -/

/-- Everything that the samples of a group are made with. -/
structure Workshop where
  tables : Tables
  opsin : Opsin
  /-- The matrices of each kind, computed when one asks for them, and how the frame says them, if it does. -/
  matrices : Array (Thunk (Option Matrices))
  own? : Option (Array Encoding) := none

/-- A quantized number, as it should have been by what is known of such numbers (I.5.3). -/
@[inline] def Opsin.unbiased (own : Opsin) (channel : Nat) (n : Int) : Float :=
  if n = 0 then 0 else
  let v := Float.ofInt n
  if n.natAbs ≤ 1 then v * own.quantBias.getD channel 0 else v - own.numerator / v

/-- Puts the samples of a block into the planes, from its coefficients. -/
def reconstruct (own : Workshop) (blocks : Blocks) (header : Header) (q : Quantizer) (block : Block) (all : Array (Array Int)) (planes : Array Plane) :
    Except Stop (Array Plane) := do
  let kind := Kind.all.getD block.type default
  let some matrices := (own.matrices.getD kind.matrix default).get | throw (.wrong "I.2.4")
  let size := 64 * kind.blocks
  let factor := 65536 / Float.ofNat (q.scale * blocks.quants.getD (block.y * blocks.width + block.x) 1)
  let of (c : Nat) (scale : Float) : FloatArray :=
    let matrix := matrices.getD c default
    let numbers := all.getD c #[]
    size.fold (init := .emptyWithCapacity size) fun i _ out => out.push (own.opsin.unbiased c (numbers.getD (block.first + i) 0) * scale * matrix.at_ i)
  let place := block.y / 8 * blocks.tiles + block.x / 8
  let (kx, kb) := if header.isSubsampled then (0, 0) else q.correlation.of (blocks.xFromY.getD place 0) (blocks.bFromY.getD place 0)
  let y := of 1 factor
  let scaleOf (n : Nat) : Float := if n < 2 then (List.range (2 - n)).foldl (fun f _ => f / 0.8) 1 else (List.range (n - 2)).foldl (fun f _ => f * 0.8) 1
  let mix (c : FloatArray) (k : Float) : FloatArray := if k == 0 then c else size.fold (init := c) fun i _ c => c.add i (k * y.at_ i)
  let coefficients : Array FloatArray := #[mix (of 0 (factor * scaleOf header.xScale)) kx, y, mix (of 2 (factor * scaleOf header.bScale)) kb]
  return (List.range 3).foldl (init := planes) fun planes c =>
    let (h, v) := header.chromaShift c
    if block.x % (1 <<< h) ≠ 0 || block.y % (1 <<< v) ≠ 0 then planes else
    let (x, y) := (block.x >>> h, block.y >>> v)
    let image := blocks.low.getD c default
    let low := kind.down.fold (init := FloatArray.emptyWithCapacity kind.blocks) fun j _ all => kind.across.fold (init := all) fun i _ all => all.push (image.at_ (x + i) (y + j))
    let samples := own.tables.samples block.type (own.tables.withLow kind low (coefficients.getD c default))
    planes.modify c fun p =>
      { p with samples := kind.rows.fold (init := p.samples) fun j _ out => kind.columns.fold (init := out) fun i _ out =>
          if 8 * x + i < p.width then out.put ((8 * y + j) * p.width + 8 * x + i) (samples.at_ (j * kind.columns + i)) else out }

end JpegXl
