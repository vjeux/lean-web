import Images.Bmp.Inside
import Raster.Bitmap

/-!
# What a page has of an image file (spec 066 FR12, FR15)

What the readers of the three pinned browsers share, whatever the format: a picture, which is what an element gives a canvas, and the frames of an animation with their times. What each browser does is in a module of its own, one for each format, and what it does
with the colors of every format in `Images.Browser.Chromium`, `Images.Browser.Firefox` and `Images.Browser.Webkit`.
-/

namespace Images.Browser

open Images.Bmp (Picture argb)

/-- Which browser reads. -/
inductive Profile where
  | chromium
  | firefox
  | webkit
deriving Repr, DecidableEq, Inhabited

/-- A frame as a page that plays it gets it: all of the canvas, and how long it is shown, in milliseconds. -/
structure Shown where
  /-- None for a frame that fails. -/
  picture? : Option Picture
  milliseconds : Nat
deriving Inhabited

/-- What a page has of a file: a picture, which is what an element gives a canvas, and for an animation its frames, each with how long it is shown in milliseconds, and how often they are played, none for without end. -/
structure Film where
  still : Picture
  /-- How large an element is that shows it, where that isn't its size: a canvas gets a picture of this size then, which the browser has made from this one. -/
  size? : Option (Nat × Nat) := none
  frames : List Shown := []
  plays : Option Nat := some 1

/-- How long a frame is shown that says so many milliseconds: none less than 11, as each of the three was seen to do it in a page. -/
def least (milliseconds : Nat) : Nat := if milliseconds < 11 then 100 else milliseconds

/-! ## Colors -/

/-- A color multiplied by its alpha, each of its bytes the nearest one, as it was seen in Chromium and Firefox. -/
def multiplied (c : UInt32) : UInt32 :=
  let a := c >>> 24
  let of (shift : UInt32) : UInt8 := ((2 * (c >>> shift &&& 255) * a + 255) / 510).toUInt8
  argb a.toUInt8 (of 16) (of 8) (of 0)

/-- Three bytes of a color changed, and its alpha as it is. Clear pixels stay clear, whatever a profile makes of black: no browser shows it. -/
def onBytes (f : UInt8 → UInt8 → UInt8 → UInt8 × UInt8 × UInt8) (c : UInt32) : UInt32 :=
  if c >>> 24 = 0 then 0 else
    let (r, g, b) := f (c >>> 16).toUInt8 (c >>> 8).toUInt8 c.toUInt8
    argb (c >>> 24).toUInt8 r g b

/-- The same for the many pixels of a picture, which have few colors more often than not: the last ones are kept. -/
def converted (f : UInt32 → UInt32) (all : Array UInt32) : Array UInt32 :=
  (all.foldl (init := (Array.emptyWithCapacity all.size, (Array.replicate 1024 ((0 : UInt32), (0 : UInt32), false)))) fun (out, known) c =>
    let i := ((c * 2654435761) >>> 22).toNat
    match known.getD i (0, 0, false) with
    | (a, b, isThere) => if isThere && a == c then (out.push b, known) else let b := f c; (out.push b, known.set! i (c, b, true))).1

/-! ## Pictures -/

/-- Whether a browser has room for a picture: each of them has 32 bits for a pixel and at most 2 GB. -/
def fits (width height : Nat) : Bool := width * height < 2 ^ 29

/-- A picture of one color, which has no pixels where there is no room for them. -/
def blank (width height : Nat) (color : UInt32 := 0) : Picture := { width, height, pixels := .replicate (if fits width height then width * height else 0) color }

def turned (o : Raster.Orientation) (p : Picture) : Picture :=
  if o = {} then p else
    let (width, height) := o.size p.width p.height
    { width, height, pixels := Array.ofFn fun i : Fin (width * height) => let (x, y) := o.place p.width p.height (i.val % width) (i.val / width); p.pixels[y * p.width + x]?.getD 0 }

end Images.Browser
