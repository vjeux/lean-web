import Compression.Lzw.Expand
import Images.Browser.Film
import Images.Gif.Decode

/-!
# The blocks of a GIF file, as the readers of browsers find them (spec 066 FR2, FR9, FR12, FR15)

GIF89a says what a file is and leaves open what becomes of one that isn't as it says, and nearly no file has the screen, the background and the codes that it asks for. Here is what the readers of the three pinned browsers have in common; what each does is in a module of its own.

None of them has the background color, the texts, the shape of the pixels or the wait for the user that GIF89a describes, and all three play a file as often as an extension says that Netscape made up.
-/

namespace Images.Gif.Browser

open Images.Bmp (Picture argb)
open Images.Browser (Profile Film Shown fits blank)
open Compression (Lzw.Rules Lzw.Table)

/-! ## Bytes -/

def byteAt (data : ByteArray) (i : Nat) : Nat := (data[i]?.getD 0).toNat
def wordAt (data : ByteArray) (i : Nat) : Nat := byteAt data i + 256 * byteAt data (i + 1)

/-- Whether `n` bytes from byte `i` on are there. -/
def has (data : ByteArray) (i n : Nat) : Bool := i + n ≤ data.size

/-- Some sub-blocks: those that are all there, what there is of another one where the file ends, and the place behind the one without data that ends them, if that is there. -/
structure Pieces where
  whole : Array ByteArray := #[]
  rest : ByteArray := .empty
  next? : Option Nat := none

/-- All of their bytes. -/
def Pieces.blocks (p : Pieces) : Array ByteArray := if p.rest.isEmpty then p.whole else p.whole.push p.rest

/-- The sub-blocks from byte `i` on, behind `whole`. -/
def pieces (data : ByteArray) : (fuel i : Nat) → (whole : Array ByteArray) → Pieces
  | 0, _, whole => { whole }
  | fuel + 1, i, whole =>
    if !has data i 1 then { whole } else
      let size := byteAt data i
      if size = 0 then { whole, next? := some (i + 1) }
      else if has data (i + 1) size then pieces data fuel (i + 1 + size) (whole.push (data.extract (i + 1) (i + 1 + size)))
      else { whole, rest := data.extract (i + 1) data.size }

/-- The place behind some sub-blocks. -/
def behind (data : ByteArray) (i : Nat) : Option Nat := (pieces data (data.size - i + 1) i #[]).next?

/-- Whether the identifier of an application is one of the two that say how often a file is played. -/
def isLooping (data : ByteArray) (i : Nat) : Bool := loopers.contains (data.extract i (i + 11))

/-! ## Frames -/

/-- What happens to a frame when the next one comes. -/
inductive Disposal where
  | keep
  | clear
  | previous
deriving Repr, DecidableEq, Inhabited

/-- What the control in front of an image says: the transparent index, if there is one, the index that stands in its place, how the frame is taken away, and the delay in milliseconds. -/
structure Control where
  transparent : Option Nat := none
  index : Nat := 0
  disposal : Disposal := .keep
  delay : Nat := 0
deriving Repr, Inhabited

/-- An image as a browser has it: its place on the canvas, its colors by their indices, and its codes as far as they are there. -/
structure Frame where
  (x y width height : Nat)
  isInterlaced : Bool := false
  control : Control := {}
  colors : Array UInt32 := #[]
  /-- None where the file ends in front of it. -/
  codeSize? : Option Nat := none
  blocks : Array ByteArray := #[]
  /-- Whether the sub-blocks come to their end. -/
  isEnded : Bool := false
deriving Inhabited

/-- The values of an image, and how its codes end. -/
structure Values where
  values : ByteArray := .empty
  /-- Whether the End code or one that is wrong came before all pixels did. -/
  isWrong : Bool := false
deriving Inhabited

/-- The colors of a table in the file, and `rest` for the indices up to 255 that it doesn't have. -/
def colorsAt (data : ByteArray) (i count : Nat) (rest : UInt32) : Array UInt32 :=
  .ofFn fun k : Fin 256 => if k < count then argb 255 (data[i + 3 * k.val]?.getD 0) (data[i + 3 * k.val + 1]?.getD 0) (data[i + 3 * k.val + 2]?.getD 0) else rest

/-- The rows of an image in the order in which they come, each with its pass, 0 to 3 (GIF89a, appendix E). -/
def orderOf (height : Nat) (isInterlaced : Bool) : Array (Nat × Nat) :=
  if !isInterlaced then (Array.range height).map fun y => (0, y)
  else #[(0, 0, 8), (1, 4, 8), (2, 2, 4), (3, 1, 2)].flatMap fun (pass, first, step) => (Array.range ((height - first + step - 1) / step)).map fun k => (pass, first + k * step)

/-- What a file is for a browser. -/
structure Read where
  width : Nat
  height : Nat
  frames : Array (Frame × Values) := #[]
  /-- How often it is played by the last extension that says so, 0 for without end. -/
  loops : Option Nat := none
  /-- Whether the first image has said how large the picture is. -/
  isSized : Bool := false
  /-- Whether the reader has given the file up with an error, and not only come to its end. -/
  hasFailed : Bool := false
deriving Inhabited

/-- A picture with a pixel changed, if that lies in it. -/
@[inline] def put (p : Picture) (x y : Nat) (color : UInt32) : Picture := if x < p.width && y < p.height then { p with pixels := p.pixels.set! (y * p.width + x) color } else p

/-- A picture without what it has in the place of a frame. -/
def cleared (p : Picture) (f : Frame) : Picture :=
  (min f.height (p.height - f.y)).fold (init := p) fun y _ p => (min f.width (p.width - f.x)).fold (init := p) fun x _ p => put p (f.x + x) (f.y + y) 0

/-- Whether a frame covers a picture. -/
def covers (f : Frame) (width height : Nat) : Bool := f.x = 0 && f.y = 0 && width ≤ f.width && height ≤ f.height

/-- How often a file is played whose extension has such a number: as often as it says and once more, and 0 is for without end. -/
def playsOf (loops : Option Nat) (unsaid : Option Nat) : Option Nat := match loops with | none => unsaid | some 0 => none | some n => some (n + 1)

end Images.Gif.Browser
