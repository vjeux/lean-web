import Images.Png.Browser.Chunks

/-!
# From the filtered lines of a PNG file to its pixels, as the readers of browsers have them (spec 066 FR9, FR15)

What the three have in common: lines come as far as the data go, a line whose filter isn't one ends them, and what has come is a picture (PNG 3 §9, §13.10). What makes bytes of samples is `Tones`, which each browser has for itself.
-/

namespace Images.Png.Browser

open Images.Gen.Png
open Images.Bmp (Picture argb)

/-! ## Rows -/

/-- A reduced image as it is read, which has at least one pixel. -/
structure Lines where
  pass : Pass
  rows : Nat
  /-- How many pixels each has, and how many bytes without that of its filter. -/
  pixels : Nat
  bytes : Nat
deriving Inhabited

def linesOf (h : Header) : List Lines :=
  (h.passes.map fun p => let r := h.reduced p; { pass := p, rows := r.rows, pixels := p.width h.width, bytes := r.rowBytes }).filter (0 < ·.rows)

/-- How many lines each pass has, and how many bytes each of them with that of its filter. -/
def sizesOf (h : Header) : List (Nat × Nat) := (linesOf h).map fun one => (one.rows, one.bytes + 1)

/-- The lines of an image as they were, as many as `size` of the filtered bytes have, and how many these are. A filter that isn't one ends them. -/
def unfilter (pixelBytes : Nat) (data : ByteArray) (size : Nat) : (all : List Lines) → (at_ done : Nat) → (out : ByteArray) → ByteArray × Nat
  | [], _, done, out => (out, done)
  | one :: more, at_, done, out =>
    let here := min one.rows ((size - at_) / (one.bytes + 1))
    let before := out.size
    match reconRows pixelBytes one.bytes data here true at_ out with
    | (out, .done, next) => if here = one.rows then unfilter pixelBytes data size more next (done + here) out else (out, done + here)
    | (out, _, _) => (out, done + (out.size - before) / one.bytes)

/-- How many whole lines some filtered bytes are. -/
def linesIn : List Lines → (size : Nat) → Nat
  | [], _ => 0
  | one :: more, size => let here := min one.rows (size / (one.bytes + 1)); here + if here = one.rows then linesIn more (size - here * (one.bytes + 1)) else 0

/-- What there is of the lines of an image. -/
structure Read where
  lines : ByteArray
  /-- How many they are. -/
  count : Nat
  isWhole : Bool
  /-- Whether a line has a filter that isn't one. -/
  isOdd : Bool

/-- The lines of an image by the first `size` bytes of what its compressed data are. -/
def Read.of (h : Header) (data : ByteArray) (size : Nat) : Read :=
  let all := linesOf h
  let (lines, count) := unfilter h.pixelBytes data size all 0 0 .empty
  { lines, count, isWhole := count = (all.map (·.rows)).sum, isOdd := count < linesIn all size }

/-! ## Pixels -/

/-- How a file's samples become bytes: those of 16 bits, alpha values of 16 bits, and samples of 8 bits, to which fewer bits are expanded first. -/
structure Tones where
  wide : Nat → UInt8
  alpha : Nat → UInt8
  bytes : ByteArray := ⟨(Array.range 256).map (·.toUInt8)⟩

/-- What the samples of a file become: bytes by their tones, clear where they are the color that is, and the colors of a palette. -/
structure Colors where
  type : ImageType
  depth : Nat
  /-- What a sample of fewer than 8 bits is multiplied by. -/
  expand : Nat
  tones : Tones
  clear? : Option (Nat × Nat × Nat)
  palette : Array UInt32
  /-- The color beyond the palette. -/
  other : UInt32 := 0xff000000

/-- The same for what a file says. With `isCut` the color that is clear has only as many bits as the samples. -/
def Colors.of (s : Said) (tones : Tones) (isCut : Bool) : Colors :=
  let depth := s.header.bitDepth
  let clear (c : ByteArray) (i : Nat) : Nat := let v := 256 * byteAt c (2 * i) + byteAt c (2 * i + 1); if isCut then v % 2 ^ depth else v
  { type := s.header.type, depth, expand := if depth < 8 then 255 / (2 ^ depth - 1) else 1, tones, clear? := s.clear.map fun c => (clear c 0, clear c 1, clear c 2)
    palette := (s.palette.getD #[]).mapIdx fun i (r, g, b) =>
      argb ((s.clear.bind (·[i]?)).getD 255) (tones.bytes[r.toNat]?.getD 0) (tones.bytes[g.toNat]?.getD 0) (tones.bytes[b.toNat]?.getD 0) }

/-- The color of pixel `k` of a line that begins at a byte. -/
def Colors.pixel (c : Colors) (lines : ByteArray) (start k : Nat) : UInt32 :=
  -- Most files have 8 bits, and these are found without a power of 2.
  let at_ (i : Nat) : Nat := if c.depth = 8 then (lines[start + i]?.getD 0).toNat else sampleAt c.depth lines start i
  let tone (v : Nat) : UInt8 := if c.depth = 16 then c.tones.wide v else c.tones.bytes[v * c.expand]?.getD 0
  let alpha (v : Nat) : UInt8 := if c.depth < 16 then v.toUInt8 else c.tones.alpha v
  match c.type with
  | .greyscale => let v := at_ k; let t := tone v; argb (if c.clear?.any (·.1 = v) then 0 else 255) t t t
  | .greyscaleWithAlpha => let t := tone (at_ (2 * k)); argb (alpha (at_ (2 * k + 1))) t t t
  | .truecolor => let (r, g, b) := (at_ (3 * k), at_ (3 * k + 1), at_ (3 * k + 2)); argb (if c.clear? = some (r, g, b) then 0 else 255) (tone r) (tone g) (tone b)
  | .truecolorWithAlpha => argb (alpha (at_ (4 * k + 3))) (tone (at_ (4 * k))) (tone (at_ (4 * k + 1))) (tone (at_ (4 * k + 2)))
  | .indexedColor => c.palette[at_ k]?.getD c.other

/-- Whether the picture of a file can have pixels that aren't opaque. -/
def Said.hasAlpha (s : Said) : Bool := s.clear.isSome || s.header.type = .greyscaleWithAlpha || s.header.type = .truecolorWithAlpha

/-! ## Pictures -/

/-- The pixels of the lines that came, each over all pixels below it and to its right that only later passes have; the others are as `ground` says. "One simple yet pleasing effect can be obtained by expanding each received pixel to fill a rectangle
covering the yet-to-be-transmitted pixel positions below and to the right of the received pixel." (PNG 3 §13.10) Without `isFilled` each is only in its own place. -/
def paint (h : Header) (pixel : Nat → Nat → UInt32) (ground : UInt32) (done : Nat) (isFilled : Bool := true) : Array UInt32 :=
  let go := (linesOf h).foldl (init := (Array.replicate (h.width * h.height) ground, 0, done)) fun (out, start, left) one =>
    let p := one.pass
    let here := min left one.rows
    let (wide, tall) := if isFilled then (p.columnStep - p.column, p.rowStep - p.row) else (1, 1)
    let out := here.fold (init := out) fun y _ out => one.pixels.fold (init := out) fun x _ out =>
      let c := pixel (start + y * one.bytes) x
      let (left, top) := (p.column + x * p.columnStep, p.row + y * p.rowStep)
      if wide = 1 && tall = 1 then out.set! (top * h.width + left) c
      else (min tall (h.height - top)).fold (init := out) fun j _ out => (min wide (h.width - left)).fold (init := out) fun i _ out => out.set! ((top + j) * h.width + left + i) c
    (out, start + one.rows * one.bytes, left - here)
  go.1

/-! ## A canvas -/

/-- A canvas with a rectangle of it changed: `f` gives a new pixel from the one of a picture and the one that is there. -/
def onto (canvas : Picture) (x y width height : Nat) (own : Array UInt32) (f : UInt32 → UInt32 → UInt32) : Picture :=
  let pixels := height.fold (init := canvas.pixels) fun j _ all => width.fold (init := all) fun i _ all =>
    let k := (y + j) * canvas.width + x + i
    all.set! k (f (own[j * width + i]?.getD 0) (all[k]?.getD 0))
  { canvas with pixels }

def clear (canvas : Picture) (c : fcTL) : Picture := onto canvas c.x_offset c.y_offset c.width c.height #[] fun _ _ => 0
def emptyOf (h : Header) : Picture := { width := h.width, height := h.height, pixels := .replicate (h.width * h.height) 0 }

/-- Whether the rectangle of one frame lies in that of another one. -/
def isInsideOf (a b : fcTL) : Bool :=
  b.x_offset ≤ a.x_offset && b.y_offset ≤ a.y_offset && a.x_offset + a.width ≤ b.x_offset + b.width && a.y_offset + a.height ≤ b.y_offset + b.height

/-- Whether a frame covers its image. -/
def isFull (h : Header) (c : fcTL) : Bool := c.width = h.width && c.height = h.height

/-- Two colors put together byte by byte. -/
def bytewise (f : UInt32 → UInt32 → UInt32) (a b : UInt32) : UInt32 :=
  let of (shift : UInt32) : UInt32 := (min 255 (f (a >>> shift &&& 255) (b >>> shift &&& 255))) <<< shift
  of 24 ||| of 16 ||| of 8 ||| of 0

end Images.Png.Browser
