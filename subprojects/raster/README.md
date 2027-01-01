# 2D rasterization, compositing and color

How drawing becomes pixels: path geometry and strokes, coverage, compositing and blending, filters, resampling, and color spaces.

This is a sub-project of lean-web: it uses nothing of JavaScript, and everything of it is in this folder ([spec 060](../../specs/060-sub-projects/spec.md)).

## Use it from Lean

How to add lean-web to your project is in the [main README](../../README.md#use-it-from-lean); build this library with `lake build Raster`.

**How much of a pixel a path covers,** as an exact fraction:

```lean
import Raster.Curve

open Raster

/-- The triangle with the corners (0, 0), (2, 2) and (0, 2). -/
def triangle : Raster.Path := [{ start := ⟨0, 0⟩, segments := [.line ⟨2, 2⟩, .line ⟨0, 2⟩] }]

#eval [0, 1].map (fun row => [0, 1].map fun column => (triangle.coverage .nonzero column row 0).1)
-- [[(1 : Rat)/2, 0], [1, (1 : Rat)/2]]

/-- A curve from (0, 1) to (1, 1) that is drawn towards (1/2, 0). A third of the pixel is under it. -/
def arch : Raster.Path := [{ start := ⟨0, 1⟩, segments := [.quad ⟨1 / 2, 0⟩ ⟨1, 1⟩] }]

-- two bounds, by the curve halved 0, 1, 2 and 3 times
#eval [0, 1, 2, 3].map (arch.coverage .nonzero 0 0)
-- [(0, (1 : Rat)/3), ((1 : Rat)/6, (1 : Rat)/3), ((7 : Rat)/24, (1 : Rat)/3), ((31 : Rat)/96, (1 : Rat)/3)]
```

A curve gets two bounds, which come as close to each other as you like: the last argument says how often it is halved. For straight edges both are the exact number. `Raster.curved_coverage_is_area`, in `Raster.Region`, proves that they bound the area that is really inside.

**Roots, angles and logarithms between two bounds,** which are as close as you ask for:

```lean
import Raster.Real.Elementary

open Raster.Real

-- √2, with 20 binary digits behind the point
#eval (sqrt 20 2).map fun i => (i.low.toRat, i.high.toRat)
-- some ((741455 : Rat)/524288, (1482911 : Rat)/1048576)

-- is it less than 1.5?
#eval (sqrt 20 2).bind fun i => i.less (.point (scaled 3 (-1)))
-- some true
```

`Raster.Real` is for what has to be true of the value itself: a comparison is decided when all numbers between the bounds agree, and with more digits when they don't. `Raster.Real.Interval` proves that sums, products and quotients of numbers stay between the bounds, `Raster.Real.Series` the same for the sums that a sine, an exponential or a logarithm is made of, and `sqrt_says` in `Raster.Real.Elementary` for roots. `Raster.Elementary` is for what a program goes on with: it has the binary64 number that is nearest to a value, as a good C library does.

**A canvas, as Chromium draws it.** `cargo xtask differential raster/chromium` compares the two pixel by pixel, on drawings that it makes up:

```lean
import Raster.Blink.Canvas

open Raster Raster.Blink

/-- Shows a picture: `#` for black, `+` for a pixel that is partly covered, `.` for none. -/
def draw : Except Skia.Gap Canvas → IO Unit
  | .error _ => IO.println "not drawn"
  | .ok canvas => do
    let alphas := canvas.alphas
    for y in [0:canvas.height] do
      IO.println <| String.ofList <| (List.range canvas.width).map fun x =>
        match alphas[y * canvas.width + x]! with
        | 0 => '.' | 255 => '#' | _ => '+'

-- a path, filled
def triangle : CanvasPath := (({} : CanvasPath).moveTo ⟨0, 0⟩ |>.lineTo ⟨6, 6⟩).lineTo ⟨0, 6⟩
#eval draw ({ width := 6, height := 6, path := triangle } : Canvas).fill
-- +.....
-- #+....
-- ##+...
-- ###+..
-- ####+.
-- #####+

-- a line, stroked with a pen of two pixels and with dashes
def line : CanvasPath := (({} : CanvasPath).moveTo ⟨0, 2⟩).lineTo ⟨20, 2⟩
#eval draw (({ width := 20, height := 4, path := line } : Canvas).setLineWidth 2 |>.setLineDash [5, 3] |>.stroke)
-- ....................
-- #####...#####...####
-- #####...#####...####
-- ....................

-- a square, turned by an eighth of a circle around the middle
#eval draw (({ width := 12, height := 12 } : Canvas).translate 6 6 |>.rotate 0.7853981633974483 |>.fillRect (-3) (-3) 6 6)
-- ............
-- .....++.....
-- ....++++....
-- ...++##++...
-- ..++####++..
-- .++######++.
-- .++######++.
-- ..++####++..
-- ...++##++...
-- ....++++....
-- .....++.....
-- ............

-- a number that is none draws nothing, and a radius below 0 throws in JavaScript: here the path stays, and this says why
#eval draw (({ width := 4, height := 1 } : Canvas).fillRect 0 0 (0 / 0) 1)
-- ....
#eval (({} : CanvasPath).arc ⟨5, 5⟩ (-1) 0 3 false).2
-- some (Raster.Blink.Refusal.radius (-1.000000))
```

`canvas.alphas` has a byte for each pixel, row by row. A canvas also has `strokeRect`, `clearRect`, `scale`, `transform`, `save`, `restore` and all line styles, and a path has `arc`, `ellipse`, `arcTo`, `rect`, `roundRect`, `closePath` and curves. What draws gives an `Except`, whose error is `.tooLongAnOutline` for a stroke that would have an outline of more than a million steps. The other one, `.tooManySteps`, is for a walk along a path that takes more steps than there can be, which none ever did.

**In a proof of your own,** a triangle whose corners are on one line covers nothing of any pixel:

```lean
import Raster.Triangle

open Raster

example (a b c : Point) (h : cross a b c = 0) (x y : Int) : coverage .nonzero (triangle a b c) x y = 0 := by
  have most := triangle_coverage_le a b c x y
  have least := (coverage_between_0_and_1 .nonzero (triangle a b c) x y).1
  rw [h] at most
  grind
```

**Pictures in memory,** in every format that a canvas, `ImageData`, a video frame or an engine has:

```lean
import Raster.Bitmap

open Raster

/-- Two pixels, as `ImageData` has them: an orange one, and a blue one that something behind it shines through. -/
def two : Option Plane := Plane.of? 2 1 .rgba8 ⟨#[255, 127, 0, 255, 0, 0, 255, 51]⟩

#eval two.bind (·.numbers? 1 0)
-- some [0, 0, 255, 51]
#eval two.bind (·.value? 1 0 .alpha)
-- some (1 : Rat)/5

/-- A format of your own, from the lowest bit on: 5 bits of blue, 6 of green and 5 of red. -/
def rgb565 : PixelFormat := .packed [(.blue, .unorm 5), (.green, .unorm 6), (.red, .unorm 5)]

#eval (Plane.build 1 1 rgb565 fun _ _ => [0, 63, 31]).bytes.toList
-- [224, 255]

-- a plane has the numbers that it is built from, whatever its format is
example (numbers : (x y : Nat) → List Nat) (x y : Nat) (h : rgb565.fits (numbers x y)) (hx : x < 8) (hy : y < 8) :
    (Plane.build 8 8 rgb565 numbers).numbers? x y = some (numbers x y) := by
  rw [Plane.numbers_of_build (by decide) 8 8 h, ite_eq_left ⟨hx, hy⟩]
```

A `Bitmap` is such a plane with its color space and what became of the colors under alpha. A `Picture` is what a decoder gives: several planes, of which some can have fewer samples than the picture has pixels, the part of it that is shown, and which way up. Whatever a file says of its colors is in `Raster.Space`.

**A color by an ICC profile.** `Raster.Icc` reads profiles of versions 2 and 4 and says what the texts say of a color, between two bounds. Browsers have their own modules, whose results differ by a step or more, and these are here too, written from their sources: `Raster.Skcms` with `Raster.Skia` and `Raster.Blink` is Chromium's, `Raster.Qcms` Firefox's and `Raster.Lcms` WebKit's.

```lean
import Raster.Color.Icc.Transform
import Raster.Color.Lcms.Transform
import Raster.Color.Qcms.Transform

open Raster

-- the profile of a phone, whose three curves are formulas
#eval return (Icc.Profile.read? (← IO.FS.readBinFile "Display P3.icc")).map fun (p : Icc.Profile) => (Icc.characters p.header.space, p.header.major, p.tags.length)
-- some ("RGB ", 4, 11)

/-- What 160, 140 and 130 of a device are as bytes of sRGB, in Firefox and in WebKit. -/
def shown (profile : ByteArray) : List (Option (UInt8 × UInt8 × UInt8)) :=
  [((Qcms.Profile.read? profile).bind Qcms.rgb?).map fun f => f 160 140 130, (Lcms.way? profile).map fun way => way.apply 160 140 130]

#eval return shown (← IO.FS.readBinFile "Display P3.icc")
-- [some (164, 139, 129), some (164, 139, 128)]
```

**Which bytes stand for a value,** for the files that pictures, fonts and profiles are in. `Images` has the chunks of PNG so, and a form of your own is put together from the same parts:

```lean
import Raster.Layout

open Raster

/-- A size in four bytes, with the lowest byte of each number first. -/
structure Size where
  width : Nat
  height : Nat
deriving Repr, DecidableEq

def Size.layout : Layout .own Size :=
  .map (.pair (.little 2) (.little 2)) (fun (width, height) => ⟨width, height⟩) fun x => (x.width, x.height)

#eval Size.layout.write { width := 260, height := 2 }
-- [4, 1, 2, 0]
#eval Size.layout.of ⟨#[4, 1, 2, 0]⟩
-- some { width := 260, height := 2 }
#eval Size.layout.of ⟨#[4, 1, 2]⟩
-- none

-- every layout reads a value from its own bytes and from no others
example (data : ByteArray) (size : Size) (h : Size.layout.of data = some size) : Size.layout.write size = data :=
  (Size.layout.of_iff.1 h).2
```

**Not there yet:** everything is drawn in black. There is no drawing in colors, no blending, no clips, no shadows, no filters and no images, no `Path2D` and no `isPointInPath`. A canvas that is too large for Chromium, with more than 65,535 pixels in a row or a column or more than 2²⁸ in all, is drawn here and stays empty there. What Firefox and WebKit draw is not here either.

- [Spec 065](specs/065-raster-and-color/spec.md) says what it has to do, and which tests hold it to that.
- `lean/Raster/` is its library, `Raster`. It imports nothing but Lean's own library.
- `spec-data/` is for what it transcribes from a standard and other data, `tests/` for its own cases and what its suites are expected to do, and `crates/` for its Rust tools, each once there is one.

To build it and to check it alone, from the root of the repository:

```
lake build Raster
cargo xtask full-check --cycle --sub-project raster
```
