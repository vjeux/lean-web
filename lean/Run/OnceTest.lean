import Fonts.Cff.Said
import Fonts.Cff.Zones
import Fonts.Color.Svg
import Fonts.Gen.Index
import Fonts.Incremental.Encode
import Fonts.Interpreter.Engine.Fit
import Fonts.Layout.HarfBuzz
import Fonts.Math.Constants
import Fonts.Math.Stretch
import Fonts.Rules.All
import Fonts.Said
import Fonts.Woff.Metadata
import Images.Bmp.Browser.Page
import Images.Gif.Browser.Page
import Images.Jpeg.Libjpeg.Shown
import Images.Png.Browser.Page
import Images.Webp.Decode
import Intl.Behaviour
import Protocol.Meta.Before
import Run.Later
import Wasm.Embedding
import Wasm.Names.Hints
import Wasm.Names.Text
import Shaders.Render.Draw

/-!
# What is made once

No definition that the programs of ECMA-402 reach makes something before it is the function that its type says, for that would be again with each call, and none of images, colors, fonts, WebAssembly and shaders. The countries of time zones, the plural rules and the genders of a
locale were made so until Jan 1 2027, and the dates of `am-ET` took `lean-web-locales` 129 s in place of 12.
-/

namespace Run.OnceTest

nothing_before_a_function within Intl Run Host Ecma EcmaEngine EcmaParse Unicode Protocol Images Raster Fonts Wasm Shaders

/-! ## What the command says -/

/-- The squares of the first numbers, made with each call. -/
def square (n : Nat) : Nat → Option Nat :=
  let table := (List.range n).map fun k => (k, k * k)
  fun k => table.lookup k

/-- The same by a table that comes with another one. -/
def squareOf (n : Nat) : Nat → Option Nat :=
  let (table, _) := (((List.range n).map fun k => (k, k * k)), n)
  fun k => table.lookup k

/-- The same without a table of its own, by another name for an argument and by a local function. -/
def fromTable (table : List (Nat × Nat)) : Nat → Option Nat :=
  let own := table
  let next (k : Nat) : Nat := k + 1
  fun k => own.lookup (next k)

/--
error: these make something before they are functions, and so again with each call (have a structure with what is made, and a function of it): [Run.OnceTest.square,
 Run.OnceTest.squareOf]
-/
#guard_msgs in
nothing_before_a_function within Intl Run

/-- error: there is no module of `Nowhere` here -/
#guard_msgs in
nothing_before_a_function within Nowhere

/-- spec 004 FR10: every suite runs on `main` all the time, so the command names `square` and `squareOf`, which have a table made again with each question, and not `fromTable`, which has none. What all of them answer is the same. -/
def answersAlike : Bool := (List.range 9).all fun k => square 9 (k + 1) == fromTable ((List.range 9).map fun k => (k, k * k)) k && square 9 k == squareOf 9 k

#guard answersAlike

end Run.OnceTest
