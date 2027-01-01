import Codecs.Frame
import Heif.Laid
import Raster.Luma

/-!
# Images that are made of others (ISO/IEC 23008-12, 6.3 and 6.6)

An `Image` is what an item gives before anybody draws it: planes of samples as a codec has them. Every way in which one is made of others says for each of its pixels of which image it is, and which pixel there:
`compose` takes the samples then, also those of chroma, of which there can be fewer than pixels.
-/

namespace Heif

open Raster

/-- Samples in planes: luma or gray alone, or luma and two of chroma, or with matrix 0 green, blue and red. -/
structure Image where
  width : Nat
  height : Nat
  bitDepth : Nat
  /-- By how many bits the place of a pixel is shifted to be that of its sample of chroma, across and down: 1 and 1 for 4:2:0. -/
  subX : Nat := 0
  subY : Nat := 0
  planes : Array Codecs.Plane
  /-- The samples of the transparency, of which each pixel has one, and how many bits they have. -/
  alpha? : Option (Nat × Codecs.Plane) := none
  /-- Where the center of the first sample of chroma is, from that of the first pixel on. None if nobody says it. -/
  chromaPlace? : Option (Rat × Rat) := none
deriving Inhabited

namespace Image

def isMonochrome (own : Image) : Bool := own.planes.size < 3

/-- The sample of a plane that is for a pixel. -/
def sample (own : Image) (plane x y : Nat) : UInt16 :=
  let p := own.planes.getD plane default
  if plane = 0 then p.sample x y else p.sample (x >>> own.subX) (y >>> own.subY)

/-- That of the transparency; opaque where there is none. -/
def alpha (own : Image) (x y : Nat) : UInt16 := match own.alpha? with
  | some (_, p) => p.sample x y
  | none => (2 ^ own.bitDepth - 1).toUInt16

/-- How many samples there are for so many pixels, when a place is shifted by so many bits. -/
def samples (pixels shift : Nat) : Nat := (pixels + 2 ^ shift - 1) >>> shift

/-- A plane with a sample for each place. -/
def plane (width height : Nat) (sample : Nat → Nat → UInt16) : Codecs.Plane :=
  { width, height
    samples := height.fold (init := Array.emptyWithCapacity (width * height)) fun y _ all => width.fold (init := all) fun x _ all => all.push (sample x y) }

/-- What is at a pixel of an image that is made of others. -/
inductive Pixel where
  /-- A pixel of one of them. -/
  | of (own : Image) (x y : Nat)
  /-- Its own samples, and that of the transparency. -/
  | fill (samples : Array UInt16) (alpha : UInt16)
deriving Inhabited

def Pixel.sample (plane : Nat) : Pixel → UInt16
  | of own x y => own.sample plane x y
  | fill all _ => all.getD plane 0

def Pixel.alpha : Pixel → UInt16
  | of own x y => own.alpha x y
  | fill _ a => a

/-- An image whose pixels are those of others. A sample of chroma is taken at the first pixel that it is for. `like` has the format: how many planes there are, and of how many bits. -/
def compose (like : Image) (width height subX subY : Nat) (hasAlpha : Bool) (pixel : Nat → Nat → Pixel) : Image where
  width
  height
  bitDepth := like.bitDepth
  subX
  subY
  planes := (Array.range like.planes.size).map fun p =>
    if p = 0 then plane width height fun x y => (pixel x y).sample 0
    else plane (samples width subX) (samples height subY) fun x y => (pixel (x <<< subX) (y <<< subY)).sample p
  alpha? := if hasAlpha then some (((like.alpha?.map (·.1)).getD like.bitDepth), plane width height fun x y => (pixel x y).alpha) else none
  chromaPlace? := if subX = like.subX && subY = like.subY then like.chromaPlace? else none

/-! ## As it lies (6.3) -/

/-- Whether the samples of chroma stay whole when an image is laid down: what is counted from is an edge between two of them. -/
def keepsChroma (own : Image) (l : Laid) : Bool :=
  let (x, y) := l.place 0 0
  let isWhole (sub first from_ size : Nat) : Bool :=
    -- The first pixel is at one of the two ends of the part. Behind the last one its samples end, too.
    let edge := if first = from_ then from_ else from_ + size
    edge % 2 ^ sub = 0 || size ≤ 1
  isWhole own.subX x l.part.left l.part.width && isWhole own.subY y l.part.top l.part.height

/-- An image as it lies, with its samples moved. After a quarter of a turn half as many samples across are half as many down. Where a sample of chroma would be for pixels that are no neighbors in its new place, each
pixel gets its own one. ISO/IEC 23000-22 makes a 4:4:4 image of it there, and leaves open how (7.3.6.7). -/
def laid (own : Image) (l : Laid) : Image :=
  let (width, height) := l.size
  let (subX, subY) := if !own.keepsChroma l then (0, 0) else if l.orientation.quarters.val % 2 = 1 then (own.subY, own.subX) else (own.subX, own.subY)
  let out := compose own width height subX subY own.alpha?.isSome fun x y =>
    let (column, row) := l.place x y
    .of own column row
  { out with chromaPlace? := if l.orientation = {} && (subX, subY) = (own.subX, own.subY) then own.chromaPlace? else none }

/-! ## A grid (6.6.2.3) -/

/-- Images row by row from the top, each row from the left, and what stands over the right and the lower edge is cut off (6.6.2.3.1). None if there are too few of them, or they do not cover the canvas, or
are not of one size and format. -/
def grid? (columns rows width height : Nat) (inputs : Array Image) : Option Image := do
  let first ← inputs[0]?
  let (w, h) := (first.width, first.height)
  guard (inputs.size = rows * columns && width ≤ w * columns && height ≤ h * rows)
  guard (inputs.all fun one => one.width = w && one.height = h && one.bitDepth = first.bitDepth && one.planes.size = first.planes.size && one.subX = first.subX && one.subY = first.subY)
  let isWhole := w % 2 ^ first.subX = 0 && h % 2 ^ first.subY = 0
  let (subX, subY) := if isWhole then (first.subX, first.subY) else (0, 0)
  return compose first width height subX subY (inputs.any (·.alpha?.isSome)) fun x y => .of (inputs.getD (y / h * columns + x / w) default) (x % w) (y % h)

/-! ## Images on each other (6.6.2.2) -/

/-- The samples that stand for no color and no light, by the matrix: chroma has them in the middle, and the three colors of matrix 0 where luma has them (ITU-T H.273, equations 27 to 38). -/
def nothingOf (matrix : Nat) (isFull : Bool) (bits : Nat) : Array Rat :=
  let black : Rat := if isFull then 0 else ((16 * 2 ^ (bits - 8) : Nat) : Rat)
  let middle : Rat := if matrix = 0 then black else ((2 ^ (bits - 1) : Nat) : Rat)
  #[black, middle, middle]

/-- A pixel with transparency on what is below it (6.9.1): as much of it as its transparency says, and of what is below the rest. What is below can be clear itself, and then the color is that of both by their parts (Porter and Duff's
operator). `alpha` is above 0. A pixel whose colors are multiplied already is not multiplied once more. Samples count from those that stand for nothing. -/
def over (nothing : Array Rat) (below : Array Rat × Rat) (samples : Array Rat) (alpha : Rat) (isPremultiplied : Bool) : Array Rat × Rat :=
  let (old, before) := below
  let all := alpha + before * (1 - alpha)
  (old.mapIdx fun i v =>
    let zero := nothing.getD i 0
    zero + ((if isPremultiplied then 1 else alpha) * (samples.getD i 0 - zero) + before * (1 - alpha) * (v - zero)) / all, all)

/-- Images on a canvas, the first one at the bottom, each with whether its colors are multiplied by its transparency and the place of its upper left corner. What is outside of the canvas is not there, and where no image is there are the samples of `fill`
(6.6.2.2.1, 6.6.2.2.3). Where an image is transparent what lies below is seen through it: for overlays that is said to be of special importance (ISO/IEC 23000-22, 7.3.5.1). None if there is none, or their formats differ. -/
def overlay? (width height : Nat) (fill : Array UInt16 × UInt16) (nothing : Array Rat) (inputs : List ((Image × Bool) × Int × Int)) : Option Image := do
  let ((first, _), _) ← inputs.head?
  let blends := inputs.any fun ((one, _), _) => one.alpha?.any fun (bits, p) => p.samples.any (·.toNat != 2 ^ bits - 1)
  let inputs_ := inputs.map fun ((one, _), place) => (one, place)
  let most : Nat := 2 ^ first.bitDepth - 1
  guard (inputs_.all fun (one, _) => one.bitDepth = first.bitDepth && one.planes.size = first.planes.size && one.subX = first.subX && one.subY = first.subY)
  let isIn (own : Image) (left top : Int) (x y : Nat) : Bool := left ≤ x && (x : Int) < left + own.width && top ≤ y && (y : Int) < top + own.height
  if blends then
    let number (v : Rat) : UInt16 := (max 0 (min (most : Int) (roundAway v))).toNat.toUInt16
    return compose { first with alpha? := none } width height 0 0 (fill.2.toNat != most) fun x y =>
      let (samples, alpha) := inputs.foldl (init := (fill.1.map fun v => (v.toNat : Rat), (fill.2.toNat : Rat) / most)) fun below ((one, isPremultiplied), left, top) =>
        if !isIn one left top x y then below else
          let (i, j) := (((x : Int) - left).toNat, ((y : Int) - top).toNat)
          let (alpha, whole) := match one.alpha? with
            | some (bits, p) => ((p.sample i j).toNat, 2 ^ bits - 1)
            | none => (1, 1)
          let samples := (Array.range one.planes.size).map fun p => ((one.sample p i j).toNat : Rat)
          if alpha = 0 then below else if alpha = whole then (samples, 1) else over nothing below samples (alpha / whole) isPremultiplied
      .fill (samples.map number) (number (alpha * most))
  let isWhole := inputs_.all fun (_, left, top) => left % (2 ^ first.subX : Nat) = 0 && top % (2 ^ first.subY : Nat) = 0
  -- An image of an odd size ends in the middle of a sample.
  let isWhole := isWhole && inputs_.all fun (one, _) => one.width % 2 ^ first.subX = 0 && one.height % 2 ^ first.subY = 0
  let (subX, subY) := if isWhole then (first.subX, first.subY) else (0, 0)
  let topmost := inputs_.reverse
  return compose first width height subX subY (fill.2.toNat != most) fun x y =>
    match topmost.find? fun (one, left, top) => isIn one left top x y with
    | some (one, left, top) => .of one ((x : Int) - left).toNat ((y : Int) - top).toNat
    | none => .fill fill.1 fill.2

/-! ## From a codec, and for whoever draws -/

/-- A frame of a codec. Its bits are those of the stream, also where no `pixi` says them: the default of 8 is to be what the stream has, and a note says that there are files where it is not (ISO/IEC 23000-22, 7.3.6.6). -/
def ofFrame (f : Codecs.Frame) : Image where
  width := f.width
  height := f.height
  bitDepth := f.bitDepth
  subX := if f.planes.size < 3 then 0 else f.subX
  subY := if f.planes.size < 3 then 0 else f.subY
  planes := f.planes
  -- 1: "vertical", in the middle of two rows; 2: where the first sample of luma is (AV1, 6.4.2).
  chromaPlace? := match f.signals.chromaPlace with
    | some 1 => some (0, 1/2)
    | some 2 => some (0, 0)
    | _ => none

/-- A plane whose bytes a program can use. -/
def rasterPlane (channel : Channel) (bits : Nat) (p : Codecs.Plane) : Raster.Plane :=
  .build p.width p.height (.single channel bits) fun x y => [(p.sample x y).toNat]

/-- Its planes with what they are for: with matrix 0 the first one is green, the second blue and the third red (ITU-T H.273, equations 48 to 50). -/
def rasterPlanes (own : Image) (matrix : Nat) : List SampledPlane :=
  let channels : List Channel := if own.isMonochrome then [.gray] else if matrix = 0 then [.green, .blue, .red] else [.luma, .blueChroma, .redChroma]
  (channels.zipIdx.map fun (channel, i) =>
    let plane := rasterPlane channel own.bitDepth (own.planes.getD i default)
    if i = 0 then { plane } else { plane, across := (2 ^ own.subX : Nat), down := (2 ^ own.subY : Nat), first := if own.subX + own.subY = 0 then some (0, 0) else own.chromaPlace? }) ++
  own.alpha?.toList.map fun (bits, p) => { plane := rasterPlane .alpha bits p }

end Image

end Heif
