import JpegXl.Color
import JpegXl.Feature
import JpegXl.Icc
import JpegXl.Level
import Raster.Bitmap

/-!
# Decoding a codestream (ISO/IEC 18181-1, annexes A, F and G)
-/

namespace JpegXl

/-- How much is decoded at most. -/
structure Limits where
  /-- Samples of all channels of an image together. -/
  samples : Nat := 2 ^ 28
  icc : Nat := 2 ^ 22
  frames : Nat := 2 ^ 16
  /-- The level that is promised, whose bounds are looked at (part 1, annex M). A file of boxes says it, and is of level 5 if it doesn't. -/
  level : Level := .ten
  /-- Whether the image is as browsers decode it, where they differ from the text. -/
  isBrowser : Bool := false
deriving Inhabited

/-- What is kept from one frame to the next. -/
structure Kept where
  /-- How many samples the frames have that came since time went on (annex M). -/
  still : Nat := 0
  /-- `Reference` (F.2), each with the three colors and the extra channels. -/
  references : Array (Array Plane) := .replicate 4 #[]
  /-- `LFFrame` -/
  lows : Array (Option (Array Plane)) := .replicate 4 none
  /-- How many frames were shown, and how many weren't since the last one that was (K.5.2). -/
  shown : Nat := 0
  hidden : Nat := 0
deriving Inhabited

/-- What is computed once for all frames. -/
structure Known where
  tables : Tables
  /-- The matrices that a frame has if it says none. -/
  matrices : Array (Thunk (Option Matrices))
  orders : Array (Thunk (Array Nat))

def matricesOf (all : Array Encoding) : Array (Thunk (Option Matrices)) :=
  all.mapIdx fun i own => Thunk.mk fun _ => let (long, short) := matrixSizes.getD i (8, 8); own.matrices long short

def Known.new (_ : Unit) : Known where
  tables := .new ()
  matrices := matricesOf ((Array.range 17).map .default_)
  orders := orderSizes.map fun (long, short) => Thunk.mk fun _ => naturalOrder long short

/-! ## The channels of the image that all groups share (G.1.3, G.2.3, G.4.2) -/

/-- How many colors the samples of a frame have. -/
def colorsOf (image : Image) (header : Header) : Nat := if !header.isYcbcr && !image.isXyb && image.colors.isGray then 1 else 3

/-- The most rows that the tree of a whole frame has (annex M). -/
def mostRows (image : Image) (header : Header) (width height : Nat) : Nat := min (2 ^ 22) (1024 + width * height * (colorsOf image header + image.extra.size) / 16)

/-- The channels before any transform. -/
def globalChannels (image : Image) (header : Header) : Array Channel :=
  let colors := if header.isModular then colorsOf image header else 0
  let (width, height) := (header.codedWidth, header.codedHeight)
  let color : Array Channel := (Array.range colors).map fun c =>
    let (h, v) := header.chromaShift c
    { width := ceilDiv width (1 <<< h), height := ceilDiv height (1 <<< v), hshift := h, vshift := v }
  color ++ (Array.range image.extra.size).map fun i =>
    let factor := header.extraUpsampling.getD i 1 <<< (image.extra.getD i default).shift
    let shift : Int := Int.ofNat (Nat.log2 factor) - Int.ofNat (Nat.log2 header.upsampling)
    { width := ceilDiv (ceilDiv header.width (1 <<< (3 * header.level))) factor, height := ceilDiv (ceilDiv header.height (1 <<< (3 * header.level))) factor
      hshift := shift, vshift := shift }

-- From https://github.com/libjxl/jxl-rs/blob/v0.8.0/jxl/src/frame/modular/mod.rs#L84-L91
-- From https://github.com/libjxl/libjxl/blob/v0.13.0/lib/jxl/dec_modular.cc#L331-L425
/-- Reads the part that a group has of the channels which are still to come, with so many halvings, and puts it into them. `depth` is how many bits the samples of the image have. A channel that has nothing in a group keeps its number there (H.2); browsers leave it out. -/
def Coded.readGroup (own : Coded) (depth : Nat) (global? : Option Contexts) (stream first left top size least most : Nat) : M Coded := do
  let shiftOf (one : Channel) : Nat := (min one.hshift one.vshift).toNat
  let isBrowser := (← MonadReader.read).isBrowser
  let here := ((List.range own.channels.all.size).drop first).filterMap fun i =>
    let one := own.channels.all.getD i default
    let (h, v) := (one.hshift.toNat, one.vshift.toNat)
    let (x, y) := (left >>> h, top >>> v)
    let (w, d) := (min (size >>> h) (one.width - x), min (size >>> v) (one.height - y))
    if least ≤ shiftOf one && shiftOf one < most && (!isBrowser || 0 < w && 0 < d) then some (i, x, y, ({ width := w, height := d, hshift := one.hshift, vshift := one.vshift } : Channel)) else none
  if here.all fun (_, _, _, one) => one.width = 0 || one.height = 0 then return own
  let read ← readModular depth (here.toArray.map (·.2.2.2)) stream global?
  let all := (here.zip read.toList).foldl (init := own.channels.all) fun all ((i, x, y, _), piece) => all.modify i fun one => one.paste x y piece
  return { own with channels := { own.channels with all } }

/-- Puts the empty samples there that the groups fill. -/
def Coded.opened (own : Coded) (first : Nat) : Coded :=
  { own with channels := { own.channels with all := own.channels.all.mapIdx fun i one => if first ≤ i then { one with samples := .replicate (one.width * one.height) 0 } else one } }

/-! ## A frame -/

/-- What stands before the groups of a frame (Table G.1). -/
structure Global where
  patches : Array Patch := #[]
  splines : Array Spline := #[]
  noise? : Option FloatArray := none
  factors : Array Float := #[]
  quantizer : Quantizer := {}
  contexts? : Option Contexts := none
  coded : Coded := default
  first : Nat := 0
deriving Inhabited

def Global.read (image : Image) (header : Header) : M Global := do
  let (width, height) := (ceilDiv header.width (1 <<< (3 * header.level)), ceilDiv header.height (1 <<< (3 * header.level)))
  let mut own : Global := {}
  if header.hasPatches then own := { own with patches := ← readPatches image header width height }
  -- Splines are mixed with factors that come behind them, so they are read twice.
  let place ← get
  if header.hasSplines then own := { own with splines := ← readSplines {} width height }
  if header.hasNoise then own := { own with noise? := some (← readNoise) }
  own := { own with factors := ← readLowFactors }
  if !header.isModular then own := { own with quantizer := ← Quantizer.read }
  if header.hasSplines then
    let here ← get
    set place
    own := { own with splines := ← readSplines own.quantizer.correlation width height }
    set here
  if ← bool then
    own := { own with contexts? := some (← readTree (mostRows image header width height)) }
  let coded ← readCoded (globalChannels image header) own.contexts? (some header.group)
  let first := coded.channels.first header.group
  own := { own with coded := (← coded.read 0 fun i _ => i < first).opened first, first }
  return own

/-- What the sections of a frame have, and what was made of the coefficients of its blocks. -/
structure Sections (σ : Type) where
  global : Global
  coded : Coded
  blocks : Blocks
  /-- The matrices that the frame says itself. -/
  own? : Option (Array Encoding)
  made : σ

/-- Reads all sections of a frame, and hands on the coefficients of each block as soon as all passes have them. -/
def readSections {σ : Type} (known : Known) (image : Image) (header : Header) (kept : Kept) (start : Blocks → σ)
    (each : Workshop → Blocks → Quantizer → Block → Array (Array Int) → σ → Except Stop σ) : M (Sections σ) := do
  let places ← readContents header
  let after := (← get).pos
  let isSingle := places.size = 1
  if isSingle then modify fun s => { s with pos := (places.getD 0 default).1 }
  let in_ {α : Type} (i : Nat) (m : M α) : M α := if isSingle then m else section_ (places.getD i default) m
  let global ← in_ 0 (Global.read image header)
  -- A piece is one of another frame, which has all of it (K.3.1).
  must "K.3.1" (global.patches.all fun one =>
    let from_ := (kept.references.getD one.source #[]).getD 0 default
    one.x0 + one.width ≤ from_.width && one.y0 + one.height ≤ from_.height)
  let (lowGroups, groups, group) := (header.lowGroups, header.groups, header.group)
  let low? := if header.usesLowFrequencyFrame then (kept.lows.getD header.level none) else none
  -- One of modular samples has no low frequencies, whatever it says (Table G.3).
  if header.usesLowFrequencyFrame && !header.isModular then must "G.2.2" low?.isSome
  let mut blocks : Blocks := if header.isModular then default else .new header low?
  let mut coded := global.coded
  for g in [0:lowGroups] do
    let (x, y) := (g % header.lowGroupsAcross * group, g / header.lowGroupsAcross * group)
    let (width, height) := (min group (blocks.width - x), min group (blocks.height - y))
    let (b, c) ← in_ (1 + g) do
      let mut b := blocks
      if !header.isModular && !header.usesLowFrequencyFrame then b ← b.readLow image.depth.bits header global.quantizer global.factors global.contexts? (1 + g) x y width height
      let c ← coded.readGroup image.depth.bits global.contexts? (1 + lowGroups + g) global.first (8 * x) (8 * y) (8 * group) 3 1000
      if !header.isModular then b ← b.readMetadata image.depth.bits header global.contexts? (1 + 2 * lowGroups + g) x y width height
      return (b, c)
    blocks := b
    coded := c
  let mut own? : Option (Array Encoding) := none
  let mut passes : Array Pass := #[]
  let mut matrices := known.matrices
  let mut presets := 1
  if !header.isModular then
    if !header.usesLowFrequencyFrame && !header.skipsSmoothing then
      must "I.5.2" !header.isSubsampled
      blocks := blocks.smoothed (Blocks.lowFactor header global.quantizer global.factors)
    let (m, n, p) ← in_ (1 + lowGroups) do
      let own? ← readEncodings image.depth.bits (1 + 3 * lowGroups) global.contexts?
      let n := (← u (ceilLog2 groups)) + 1
      let all ← many header.passes.count (Pass.read known.orders global.quantizer.contexts.count n)
      return (own?, n, all)
    own? := m
    matrices := (m.map matricesOf).getD known.matrices
    presets := n
    passes := p
  let mut made := start blocks
  let ranges := header.passes.ranges
  let shop : Workshop := { tables := known.tables, opsin := image.opsin, matrices, own? }
  let across := group / 8
  for g in [0:groups] do
    let (x, y) := (g % header.groupsAcross * across, g / header.groupsAcross * across)
    let own := if header.isModular then #[] else blocks.ofGroup x y (min across (blocks.width - x)) (min across (blocks.height - y))
    let size := own.foldl (fun n b => n + 64 * (Kind.all.getD b.type default).blocks) 0
    let mut numbers : Array (Array Int) := .replicate 3 (.replicate size 0)
    for p in [0:header.passes.count] do
      let before := numbers
      numbers := #[]
      let (n, c) ← in_ (2 + lowGroups + p * groups + g) do
        let n ← if header.isModular then pure before
          else readCoefficients blocks header global.quantizer (passes.getD p default) presets (header.passes.shift p) own x y before
        let (least, most) := ranges.getD p (0, 0)
        return (n, ← coded.readGroup image.depth.bits global.contexts? (18 + 3 * lowGroups + p * groups + g) global.first (8 * x) (8 * y) group least most)
      numbers := n
      coded := c
    for block in own do
      match each shop blocks global.quantizer block numbers made with
      | .ok next => made := next
      | .error e => throw e
  if isSingle then
    let (first, last) := places.getD 0 default
    let here := (← get).pos
    let own ← read
    must "F.3.1" (here ≤ last && first ≤ here)
    modify fun s => { s with pos := here }
    let rest := (List.range (last / 8 - here / 8)).all fun i =>
      let b : UInt8 := own.data[here / 8 + i]?.getD 0
      if i = 0 then b >>> (here % 8).toUInt8 = 0 else b = 0
    must "F.3.1" (here = last || rest)
  modify fun s => { s with pos := after }
  return { global, coded, blocks, own?, made }

-- From https://github.com/libjxl/jxl-rs/blob/v0.8.0/jxl/src/frame/modular/mod.rs#L329-L597
-- From https://github.com/libjxl/libjxl/blob/v0.13.0/lib/jxl/dec_modular.cc#L209-L318
/-- Decodes a frame up to its filters and what is drawn on it, before colors are changed: the three colors and the extra channels, in the size of the frame. -/
def readFrame (known : Known) (image : Image) (header : Header) (kept : Kept) : M (Array Plane) := do
  let { global, coded, blocks, made, .. } ← readSections known image header kept
    (fun blocks => if header.isModular then #[] else
      (Array.range 3).map fun c => .empty ((8 * blocks.width) >>> (header.chromaShift c).1) ((8 * blocks.height) >>> (header.chromaShift c).2))
    fun shop blocks q block numbers planes => reconstruct shop blocks header q block numbers planes
  let mut planes := made
  -- From numbers to samples.
  let (width, height) := (header.codedWidth, header.codedHeight)
  let channels := coded.undone image.depth.bits (← read).isBrowser
  let count := channels.size - image.extra.size
  let real (c : Channel) (f : Int → Float) : Plane := { width := c.width, height := c.height, samples := c.samples.foldl (init := .emptyWithCapacity c.samples.size) fun all n => all.push (f n) }
  if header.isModular then
    if image.isXyb then
      let ch (i : Nat) : Channel := channels.getD i default
      let f (i : Nat) : Float := global.factors.getD i 0
      let sum : Channel := { ch 2 with samples := (ch 2).samples.zipWith (· + ·) (ch 0).samples }
      planes := #[real (ch 1) fun n => Float.ofInt n * f 0, real (ch 0) fun n => Float.ofInt n * f 1, real sum fun n => Float.ofInt n * f 2]
    else
      let all := (channels.extract 0 count).map fun c => real c image.depth.real
      planes := if count = 1 then .replicate 3 (all.getD 0 default) else all
  planes := planes.mapIdx fun c p =>
    let (h, v) := header.chromaShift c
    enlarged (p.cut (ceilDiv width (1 <<< h)) (ceilDiv height (1 <<< v))) (h, v) width height
  -- Filters, sizes, and what is drawn.
  let q := global.quantizer
  let sigma (x y : Nat) : Float := if header.isModular then header.restoration.sigma else
    let i := y * blocks.width + x
    65536 / Float.ofNat (q.scale * blocks.quants.getD i 1) * header.restoration.quantFactor * header.restoration.sharpness.getD (blocks.sharpness.getD i 0) 0
  planes := header.restoration.apply sigma planes
  let (full, tall) := (ceilDiv header.width (1 <<< (3 * header.level)), ceilDiv header.height (1 <<< (3 * header.level)))
  planes := planes.map fun p => image.enlarge p header.upsampling full tall
  let extra := (Array.range image.extra.size).map fun i =>
    let own := image.extra.getD i default
    image.enlarge (real (channels.getD (count + i) default) own.depth.real) (header.extraUpsampling.getD i 1 <<< own.shift) full tall
  planes := planes ++ extra
  planes := drawPatches image global.patches (kept.references.getD · #[]) planes
  planes := drawSplines global.splines planes
  if let some levels := global.noise? then
    planes := drawNoise levels q.correlation header.group ((kept.shown.toUInt64 <<< 32) + kept.hidden.toUInt64) planes
  return planes

/-! ## All frames (F.2) -/

/-- A frame that is shown, with the three colors and the extra channels of the whole image. -/
structure Shown where
  planes : Array Plane
  duration : Nat := 0
  time : Nat := 0
  name : String := ""
deriving Inhabited

/-- Lays a frame on those that it names. The old transparency of a channel is that of the frame from which its old samples are (F.2): two channels can go by one transparency and by two frames. -/
def blended (image : Image) (header : Header) (kept : Kept) (new : Array Plane) : Array Plane :=
  let (width, height) := (image.size.width, image.size.height)
  let of (c : Nat) : Blending := if c < 3 then header.blending else header.extraBlending.getD (c - 3) {}
  let before (source c : Nat) : Plane := (((kept.references.getD source #[])[c]?).getD (.empty width height)).cut width height
  let old := (Array.range (3 + image.extra.size)).map fun c => before (of c).source c
  laid old new header.x0 header.y0 (0, 0) (header.width, header.height)
    (fun c =>
      let own := of c
      let mix : Mix := match own.mode with | 0 => .replace | 1 => .add | 2 => .over | 3 => .addWeighted | _ => .multiply
      (mix, if (own.mode = 2 || own.mode = 3) && own.alpha < image.extra.size then some (3 + own.alpha) else none, own.isClamped, false))
    (fun c => (image.extra.getD (c - 3) default).kind matches .alpha true)
    fun c alpha => if (of c).source = (of alpha).source then old.getD alpha default else before (of c).source alpha

/-- What is kept of a frame that others can refer to (F.2): what came out in the end, or its samples before their colors are changed. One that is shown is blended before it is kept also then; that can only be with one that covers the image and replaces
all that was there, so it is cut to the image. -/
def recorded (image : Image) (header : Header) (kept : Kept) (own final : Array Plane) : Array Plane :=
  if !header.isSavedEarly then final else if header.isShown then blended image header kept own else own

/-- Which way up an image is shown (Table D.4). -/
def Image.turn (own : Image) : Raster.Orientation := match own.orientation with
  | 2 => { isFlipped := true }
  | 3 => { quarters := 2 }
  | 4 => { quarters := 2, isFlipped := true }
  | 5 => { quarters := 1, isFlipped := true }
  | 6 => { quarters := 1 }
  | 7 => { quarters := 3, isFlipped := true }
  | 8 => { quarters := 3 }
  | _ => {}

/-- A plane as it is shown. -/
def Plane.turned (own : Plane) (o : Raster.Orientation) : Plane :=
  if o.quarters = 0 && !o.isFlipped then own else
  let (width, height) := o.size own.width own.height
  .make width height fun x y => let (i, j) := o.place own.width own.height x y; own.at_ i j

/-- All that a codestream has. -/
structure Decoded where
  image : Image
  icc? : Option ByteArray := none
  /-- A small image of the whole, if there is one, the right way up: it is turned as the others are (D.3.2). -/
  preview? : Option Shown := none
  frames : Array Shown := #[]
deriving Inhabited

/-- The frames up to the last one. -/
def readFrames (known : Known) (image : Image) : (fuel : Nat) → Kept → Array Shown → M (Array Shown)
  | 0, _, _ => throw (.limit "frames")
  | fuel + 1, kept, all => do
    toByte
    let header ← Header.read image
    within_ fun level => header.width * header.height ≤ level.area && header.width ≤ level.side && header.height ≤ level.side
    -- Frames without time one after the other count (annex M), and not the one behind them that has some, nor those that are only there for others.
    let still := if 0 < header.duration then 0 else if header.isShown then kept.still + header.width * header.height else kept.still
    within_ fun level => level.still?.all (still ≤ ·)
    let kept := { kept with still }
    if image.size.width * image.size.height * 4 + 2 ^ 20 < header.codedWidth * header.codedHeight then throw (.limit "samples")
    let isShown := header.isShown && (header.isLast || 0 < header.duration)
    let kept := if isShown then { kept with shown := kept.shown + 1, hidden := 0 } else { kept with hidden := kept.hidden + 1 }
    let own ← readFrame known image header kept
    if header.type = .lowFrequency then
      readFrames known image fuel { kept with lows := kept.lows.setIfInBounds (header.level - 1) (some own) } all
    else
      let final := if header.isSavedEarly && !header.isShown then own else
        let own := image.recolored header.isYcbcr own
        if header.isShown then blended image header kept own else own
      let kept := if header.canReference then
          { kept with references := kept.references.setIfInBounds header.saveAs (recorded image header kept own final) } else kept
      let all := if isShown then all.push { planes := final, duration := header.duration, time := header.time, name := header.name } else all
      if header.isLast then return all else readFrames known image fuel kept all

/-- The small image that an image can begin with (A.1), and what comes behind it. It is a frame by itself, of the image that has its size. Its header has the times of an animation as all others have them (Table F.2). -/
def readPreview (known : Known) (image : Image) (size : Size) : M Shown := do
  toByte
  let image := { image with size }
  let header ← Header.read image
  must "A.1" (header.type = .regular && header.saveAs = 0 && !header.usesLowFrequencyFrame)
  let planes ← readFrame known image header {}
  return { planes := blended image header {} (image.recolored header.isYcbcr planes) }

/-- Passes over it. -/
def skipPreview (image : Image) (size : Size) : M Unit := do
  toByte
  let _ ← readContents (← Header.read { image with size })

/-- The frames as they are shown, the right way up (D.3.2). -/
def Decoded.turned (own : Decoded) : Array (Array Plane) := own.frames.map fun one => one.planes.map (·.turned own.image.turn)

/-- Whether an image has a channel that nobody can leave out who doesn't know what it is for (`kNonOptional`, Table D.9): then nobody here can say what the image looks like. -/
def Image.isUnclear (own : Image) : Bool := own.extra.any (·.kind matches .unknown false)

/-- How long each frame is shown, in seconds: `ticks` of them are `seconds` (Table D.6), and none is shorter than the level has it, but those without any time (annex M). A page of a document stays until somebody
goes on, and has none (F.2). -/
def Decoded.times (own : Decoded) (level : Level := .ten) : Array (Option Rat) := own.frames.map fun one =>
  if one.duration = 2 ^ 32 - 1 then none else some <|
  match own.image.animation? with
  | none => 0
  | some a => if one.duration = 0 then 0 else max level.shortest ((one.duration * a.seconds : Nat) / (a.ticks : Rat))

/-- The time code of a frame as hours, minutes, seconds and frames (F.2). -/
def Shown.code (own : Shown) : Nat × Nat × Nat × Nat := (own.time / 2 ^ 24, own.time / 2 ^ 16 % 256, own.time / 2 ^ 8 % 256, own.time % 256)

/-- A whole codestream (A.1). -/
def readCodestream (limits : Limits) : M Decoded := do
  let image ← Image.read
  if limits.samples < image.size.width * image.size.height * (3 + image.extra.size) then throw (.limit "samples")
  within_ (·.allows image)
  let icc? ← if image.colors.hasIcc then some <$> readIcc (min limits.icc limits.level.icc) else pure none
  let known := .new ()
  let preview? ← match image.preview? with
    | some size => do
      let one ← readPreview known image size
      pure (some { one with planes := one.planes.map (·.turned image.turn) })
    | none => pure none
  let frames ← readFrames known image limits.frames {} #[]
  return { image, icc?, preview?, frames }

def decode (data : ByteArray) (limits : Limits := {}) : Except Stop Decoded := ((readCodestream limits).on data 0 (level := limits.level) (isBrowser := limits.isBrowser)).map (·.1)

end JpegXl
