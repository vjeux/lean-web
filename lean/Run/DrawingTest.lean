import Ecma.Gen.Es2026.Program
import Web.Gen.Compositing.R20240321.Program
import Web.Gen.CssColor.R20261217.Program
import Web.Gen.CssTransforms.R20190214.Program
import Web.Gen.CssTransforms2.R20211109.Program
import Web.Gen.CssValues4.R20240312.Program
import Web.Gen.FilterEffects.R20181218.Program
import Web.Gen.Geometry.R20251204.Program
import Web.Gen.Html.R202607.Program
import Web.Gen.Infra.R202607.Program
import Web.Gen.Svg11.R20110816.Program
import Web.Gen.Svg2.R20261006.Program
import Web.RealsRun

/-!
# Shapes, images, patterns, gradients and shadows on a canvas, run

The steps of HTML run here with those that they call of Compositing and Blending, CSS Color, SVG 2 and Filter Effects, and with nothing in the place of any. Each case draws on a bitmap of 6 by 4 pixels
or less, whose bytes are compared with those that Chromium 159.0.8154.112 and Firefox 162.0.2 gave on Dec 31 2026 (`tests/profiles/canvas/drawn`).
-/

namespace Run.DrawingTest

open Ecma Machine Notation Web Web.InfraTest

abbrev x (name : Name) : Expr := .var name
abbrev int (i : Int) : Expr := .lit (.math i 1)
/-- A number with a denominator. -/
abbrev frac (n : Int) (d : Nat) : Expr := .lit (.math n d)
abbrev text (s : Utf16) : Expr := .lit (.string s)
abbrev yes : Expr := .lit (.bool true)
abbrev no : Expr := .lit (.bool false)

def alg (id : Name) (params : List Name) (body : List Step) : Alg :=
  { id, clause := n%"case", params := params.map ({ name := · }), body := .steps body, quantities := true }

/-- A color as `fillStyle` has it after it was parsed: its red, green and blue of 255, and its alpha. -/
def rgb (red green blue : Int) (alpha : Expr := int 1) : Expr :=
  .call n%"AColor" [text u%"srgb", .list [frac red 255, frac green 255, frac blue 255], alpha, text u%"rgb"]

def white : Expr := rgb 255 255 255
def red : Expr := rgb 255 0 0
def lime : Expr := rgb 0 255 0
def blue : Expr := rgb 0 0 255

/-- `NewContext ( width, height, alpha )`: a context with what `getContext("2d")` gives it. -/
def newContext : Alg := alg n%"NewContext" [n%"width", n%"height", n%"alpha"] [
  .let_ 1 n%"context" (.record n%"Record" [n%"alpha", n%"color type", n%"color space", n%"clipping region", n%"current transformation matrix",
      n%"current compositing and blending operator", n%"global alpha", n%"current filter", n%"shadow color", n%"shadowOffsetX", n%"shadowOffsetY", n%"shadowBlur",
      n%"imageSmoothingEnabled", n%"imageSmoothingQuality", n%"fill style", n%"stroke style", n%"path", n%"lineWidth", n%"lineCap", n%"lineJoin", n%"miterLimit", n%"dash list", n%"lineDashOffset"]
    [x n%"alpha", text u%"unorm8", text u%"srgb", .list [], .call n%"Matrix2D" [int 1, int 0, int 0, int 1, int 0, int 0],
      text u%"source-over", int 1, text u%"none", .call n%"TransparentBlack" [], int 0, int 0, int 0,
      yes, text u%"low", rgb 0 0 0, rgb 0 0 0, .call n%"NewPath" [], int 1, text u%"butt", text u%"miter", int 10, .list [], int 0]),
  .set 2 (.field (x n%"context") n%"output bitmap") (.call n%"ANewOutputBitmap" [x n%"width", x n%"height", x n%"context"]),
  .return_ 3 (x n%"context")]

/-- `Picture ( )`: red, green, blue and a white that is half there, two by two. -/
def picture : Alg := alg n%"Picture" [] [
  .let_ 1 n%"own" (.call n%"NewContext" [int 2, int 2, yes]),
  .perform 2 (.call n%"FillAPath" [x n%"own", .call n%"TheRectangleAsAPath" [x n%"own", int 0, int 0, int 1, int 1], red, text u%"nonzero"]),
  .perform 3 (.call n%"FillAPath" [x n%"own", .call n%"TheRectangleAsAPath" [x n%"own", int 1, int 0, int 1, int 1], lime, text u%"nonzero"]),
  .perform 4 (.call n%"FillAPath" [x n%"own", .call n%"TheRectangleAsAPath" [x n%"own", int 0, int 1, int 1, int 1], blue, text u%"nonzero"]),
  .perform 5 (.call n%"FillAPath" [x n%"own", .call n%"TheRectangleAsAPath" [x n%"own", int 1, int 1, int 1, int 1], rgb 255 255 255 (frac 1 2), text u%"nonzero"]),
  .return_ 6 (.field (x n%"own") n%"output bitmap")]

/-- `DrawRegion ( context, source, destination )`: what `drawImage` does behind the rules for its arguments. -/
def drawRegion : Alg := alg n%"DrawRegion" [n%"context", n%"image", n%"source", n%"destination"] [
  .perform 1 (.call n%"PaintAShapeOrImage" [x n%"context", .record n%"image region" [n%"image", n%"source rectangle", n%"destination rectangle", n%"matrix", n%"quality"]
    [x n%"image", x n%"source", x n%"destination", .field (x n%"context") n%"current transformation matrix", .call n%"TheInterpolationQualityOf" [x n%"context"]]]),
  .return_ 2 (x n%"context")]

/-- One case: its steps, on a bitmap of a size, and then all pixels. -/
def drawn (id : Name) (steps : List Step) (width : Int := 6) (height : Int := 4) (alpha : Expr := yes) : Alg := alg id [] <|
  .let_ 1 n%"context" (.call n%"NewContext" [int width, int height, alpha]) :: steps ++ [
  .let_ 0x91 n%"bitmap" (.field (x n%"context") n%"output bitmap"),
  .let_ 0x92 n%"bytes" (.list []),
  .forEach 0x93 n%"at" (.call n%"ThePixelsOf" [x n%"bitmap"]) [
    .let_ 0x9301 n%"color" (.call n%"ThePixelAt" [x n%"bitmap", x n%"at"]),
    .act 0x9302 .append [.list (([0, 1, 2, 3] : List Int).map fun i => .prim .floor [.prim .add [.prim .mul [int 255, .index (x n%"color") (int i)], frac 1 2]]), x n%"bytes"]],
  .return_ 0x94 (x n%"bytes")]

def set (field : Name) (value : Expr) : Step := .set 0x11 (.field (x n%"context") field) value

def fillRect (left top width height : Expr) : Step :=
  let number (e : Expr) : Expr := .prim .toNumber [e]
  .perform 0x12 (.call n%"CanvasRect.fillRect" [x n%"context", number left, number top, number width, number height])

def matrix (a b c d e f : Expr) : Step := set n%"current transformation matrix" (.call n%"Matrix2D" [a, b, c, d, e, f])

def polygon (points : List (Int × Int)) : List Step := [
  .let_ 0x21 n%"path" (.call n%"NewPath" []),
  .perform 0x22 (.call n%"AddASubpathOfLines" [x n%"path", .list (points.map fun (a, b) => .list [int a, int b]), no])]

def fill (style : Expr) (rule : Utf16 := u%"nonzero") : Step := .perform 0x23 (.call n%"FillAPath" [x n%"context", x n%"path", style, text rule])

def square (left top side : Int) : Step :=
  .perform 0x24 (.call n%"AddASubpathOfLines" [x n%"path", .list [.list [int left, int top], .list [int (left + side), int top], .list [int (left + side), int (top + side)],
    .list [int left, int (top + side)]], yes])

def clip (left top width height : Expr) : Step :=
  .act 0x25 .append [.list [.call n%"TheRectangleAsAPath" [x n%"context", left, top, width, height], text u%"nonzero"], .field (x n%"context") n%"clipping region"]

def image (source destination : List Int) : Step :=
  .perform 0x31 (.call n%"DrawRegion" [x n%"context", .call n%"Picture" [], .list (source.map int), .list (destination.map int)])

def sharp : Step := set n%"imageSmoothingEnabled" no

/-- The names of the cases, their steps, and what both engines read, row by row. -/
structure Case where
  algorithm : Alg
  bytes : List (Int × Int × Int × Int)

def none4 : List (Int × Int × Int × Int) := List.replicate 6 (0, 0, 0, 0)

def cases : List Case := [
  ⟨drawn n%"whole" [set n%"fill style" (rgb 200 100 50), fillRect (int 1) (int 1) (int 3) (int 2)],
    let row := [(0, 0, 0, 0), (200, 100, 50, 255), (200, 100, 50, 255), (200, 100, 50, 255), (0, 0, 0, 0), (0, 0, 0, 0)]
    none4 ++ row ++ row ++ none4⟩,
  ⟨drawn n%"halves" [set n%"fill style" white, fillRect (frac 3 2) (frac 5 4) (int 2) (frac 3 2)],
    let row := [(0, 0, 0, 0), (96, 96, 96, 96), (191, 191, 191, 191), (96, 96, 96, 96), (0, 0, 0, 0), (0, 0, 0, 0)]
    none4 ++ row ++ row ++ none4⟩,
  ⟨drawn n%"negative" [set n%"fill style" blue, fillRect (int 4) (int 3) (int (-2)) (int (-2))],
    let row := [(0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 255, 255), (0, 0, 255, 255), (0, 0, 0, 0), (0, 0, 0, 0)]
    none4 ++ row ++ row ++ none4⟩,
  ⟨drawn n%"faint" [set n%"global alpha" (frac 1 4), set n%"fill style" lime, fillRect (int 1) (int 1) (int 2) (int 2)],
    let row := [(0, 0, 0, 0), (0, 64, 0, 64), (0, 64, 0, 64), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0)]
    none4 ++ row ++ row ++ none4⟩,
  ⟨drawn n%"skewed" [set n%"fill style" white, matrix (int 1) (int 0) (int 1) (int 1) (int 0) (int 0), fillRect (int 0) (int 0) (int 2) (int 4)],
    [(128, 128, 128, 128), (255, 255, 255, 255), (128, 128, 128, 128), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0),
      (0, 0, 0, 0), (128, 128, 128, 128), (255, 255, 255, 255), (128, 128, 128, 128), (0, 0, 0, 0), (0, 0, 0, 0),
      (0, 0, 0, 0), (0, 0, 0, 0), (128, 128, 128, 128), (255, 255, 255, 255), (128, 128, 128, 128), (0, 0, 0, 0),
      (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (128, 128, 128, 128), (255, 255, 255, 255), (128, 128, 128, 128)]⟩,
  ⟨drawn n%"clipped" [clip (int 1) (int 1) (int 2) (int 2), set n%"fill style" red, fillRect (int 0) (int 0) (int 6) (int 4)],
    let row := [(0, 0, 0, 0), (255, 0, 0, 255), (255, 0, 0, 255), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0)]
    none4 ++ row ++ row ++ none4⟩,
  ⟨drawn n%"opaque" [set n%"fill style" (rgb 200 100 50 (frac 1 2)), fillRect (int 1) (int 1) (int 2) (int 2)] 4 3 no,
    let row := [(0, 0, 0, 255), (100, 50, 25, 255), (100, 50, 25, 255), (0, 0, 0, 255)]
    List.replicate 4 (0, 0, 0, 255) ++ row ++ row⟩,
  ⟨drawn n%"triangle" (polygon [(0, 0), (4, 0), (0, 4)] ++ [fill white]),
    let (all, half, empty) := ((255, 255, 255, 255), (128, 128, 128, 128), (0, 0, 0, 0))
    [all, all, all, half, empty, empty, all, all, half, empty, empty, empty, all, half, empty, empty, empty, empty, half, empty, empty, empty, empty, empty]⟩,
  ⟨drawn n%"hourglass" (polygon [(0, 0), (4, 4), (0, 4), (4, 0)] ++ [fill white]),
    let (all, half, empty) := ((255, 255, 255, 255), (128, 128, 128, 128), (0, 0, 0, 0))
    [half, all, all, half, empty, empty, empty, half, half, empty, empty, empty, empty, half, half, empty, empty, empty, half, all, all, half, empty, empty]⟩,
  ⟨drawn n%"frame" [.let_ 0x21 n%"path" (.call n%"NewPath" []), square 0 0 4, square 1 1 2, fill white u%"evenodd"],
    let (all, empty) := ((255, 255, 255, 255), (0, 0, 0, 0))
    [all, all, all, all, empty, empty, all, empty, empty, all, empty, empty, all, empty, empty, all, empty, empty, all, all, all, all, empty, empty]⟩,
  ⟨drawn n%"filled frame" [.let_ 0x21 n%"path" (.call n%"NewPath" []), square 0 0 4, square 1 1 2, fill white],
    let (all, empty) := ((255, 255, 255, 255), (0, 0, 0, 0))
    (List.replicate 4 [all, all, all, all, empty, empty]).flatten⟩,
  ⟨drawn n%"picture" [image [0, 0, 2, 2] [1, 1, 3, 3]],
    none4 ++ [(0, 0, 0, 0), (255, 0, 0, 255), (0, 255, 0, 255), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0),
      (0, 0, 0, 0), (0, 0, 255, 255), (128, 128, 128, 128), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0)] ++ none4⟩,
  ⟨drawn n%"large picture" [sharp, image [0, 0, 2, 2] [1, 0, 5, 4]],
    let (upper, lower) := ([(0, 0, 0, 0), (255, 0, 0, 255), (255, 0, 0, 255), (0, 255, 0, 255), (0, 255, 0, 255), (0, 0, 0, 0)],
      [(0, 0, 0, 0), (0, 0, 255, 255), (0, 0, 255, 255), (128, 128, 128, 128), (128, 128, 128, 128), (0, 0, 0, 0)])
    upper ++ upper ++ lower ++ lower⟩,
  ⟨drawn n%"smooth picture" [image [0, 0, 2, 2] [1, 0, 5, 4]],
    -- What Chromium gives, premultiplied: Firefox has the same but for a byte in four of them.
    [(0, 0, 0, 0), (255, 0, 0, 255), (191, 63, 0, 255), (63, 191, 0, 255), (0, 255, 0, 255), (0, 0, 0, 0),
      (0, 0, 0, 0), (191, 0, 63, 255), (151, 55, 55, 247), (71, 167, 39, 231), (32, 223, 32, 223), (0, 0, 0, 0),
      (0, 0, 0, 0), (63, 0, 191, 255), (71, 39, 167, 231), (87, 119, 119, 183), (96, 159, 96, 159), (0, 0, 0, 0),
      (0, 0, 0, 0), (0, 0, 255, 255), (32, 32, 223, 223), (96, 96, 159, 159), (128, 128, 128, 128), (0, 0, 0, 0)]⟩,
  ⟨drawn n%"turned picture" [sharp, matrix (int 0) (int 1) (int (-1)) (int 0) (int 4) (int 0), image [0, 0, 2, 2] [0, 0, 2, 2]],
    [(0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 255, 255), (255, 0, 0, 255), (0, 0, 0, 0), (0, 0, 0, 0),
      (0, 0, 0, 0), (0, 0, 0, 0), (128, 128, 128, 128), (0, 255, 0, 255), (0, 0, 0, 0), (0, 0, 0, 0)] ++ none4 ++ none4⟩,
  ⟨drawn n%"shadow" [set n%"shadow color" (rgb 0 0 255 (frac 1 2)), set n%"shadowOffsetX" (int 2), set n%"shadowOffsetY" (int 1), set n%"fill style" red,
      fillRect (int 0) (int 0) (int 2) (int 2)],
    let (own, shadow, empty) := ((255, 0, 0, 255), (0, 0, 128, 128), (0, 0, 0, 0))
    [own, own, empty, empty, empty, empty, own, own, shadow, shadow, empty, empty, empty, empty, shadow, shadow, empty, empty] ++ none4⟩]

/-- A pattern of the picture with a repetition, filled from (-1, -1) after the origin was moved to (1, 1). -/
def pattern (repetition : Utf16) : List Step := [sharp,
  .let_ 0x41 n%"pattern" (.record n%"Record" [n%"image", n%"repetition", n%"transformation matrix"]
    [.call n%"Picture" [], text repetition, .call n%"Matrix2D" [int 1, int 0, int 0, int 1, int 0, int 0]]),
  matrix (int 1) (int 0) (int 0) (int 1) (int 1) (int 1),
  .let_ 0x42 n%"bitmap" (.call n%"WhatIsRenderedOfAPattern" [x n%"context", x n%"pattern", .lit .null, no]),
  .let_ 0x43 n%"color" (.call n%"TheColorAtTheSamePoint" [.field (x n%"bitmap") n%"color at", .list [frac 5 2, frac 1 2]]),
  .let_ 0x44 n%"left" (.call n%"TheColorAtTheSamePoint" [.field (x n%"bitmap") n%"color at", .list [frac 1 2, frac 5 2]]),
  .let_ 0x45 n%"middle" (.call n%"TheColorAtTheSamePoint" [.field (x n%"bitmap") n%"color at", .list [frac 5 2, frac 5 2]]),
  .return_ 0x46 (.list [x n%"color", x n%"left", x n%"middle"])]

/-- Three points of a pattern: above the picture, to the left of it, and its lower right pixel. -/
def patterns : List Alg :=
  [(n%"repeated", u%"repeat"), (n%"repeated in a row", u%"repeat-x"), (n%"repeated in a column", u%"repeat-y"), (n%"alone", u%"no-repeat")].map
    fun (id, repetition) => alg id [] (.let_ 1 n%"context" (.call n%"NewContext" [int 6, int 4, yes]) :: pattern repetition)

/-- `Gradient ( stops )`: the colors of the first four pixels under a gradient from 0 to 4 with these stops, each an offset in hundredths and a color of three bytes and an alpha in hundredths. -/
def gradient : Alg := alg n%"Gradient" [n%"stops"] [
  .let_ 1 n%"gradient" (.record n%"Record" [n%"kind", n%"line", n%"stops"]
    [.lit (.enum n%"linear"), .list [.list [int 0, int 0], .list [int 4, int 0]], .list []]),
  .forEach 2 n%"stop" (x n%"stops") [
    .let_ 0x0201 n%"rgb" (.list (([1, 2, 3] : List Int).map fun i => .prim .div [.index (x n%"stop") (int i), int 255])),
    .perform 0x0202 (.call n%"PlaceANewStop" [x n%"gradient", .prim .div [.index (x n%"stop") (int 0), int 100],
      .call n%"AColor" [text u%"srgb", x n%"rgb", .prim .div [.index (x n%"stop") (int 4), int 100], text u%"rgb"]])],
  .let_ 3 n%"colors" (.list []),
  .forEach 4 n%"place" (.list (([0, 1, 2, 3] : List Int).map int)) [
    .let_ 0x0401 n%"color" (.call n%"ConvertToPremultiplied" [.call n%"TheColorThatAGradientPaints" [.call n%"TheColorOfALinearGradientAtAPoint"
      [x n%"gradient", .prim .add [x n%"place", frac 1 2], frac 1 2, text u%"srgb"]]]),
    .act 0x0402 .append [.list (([0, 1, 2, 3] : List Int).map fun i => .prim .floor [.prim .add [.prim .mul [int 255, .index (x n%"color") (int i)], frac 1 2]]), x n%"colors"]],
  .return_ 5 (x n%"colors")]

/-- The texts with some algorithms before theirs, what they call of ES2026, and the functions of real numbers left to the host. A Number of a program and a number of the text stand side by side. -/
def programWith (more : List Alg) : Machine.Program :=
  let es := Ecma.Gen.Es2026.program
  let given := more ++ newContext :: RealsRun.ofTheHost ++ [n%"CreateByteDataBlock", n%"CopyDataBlockBytes", n%"Completion"].filterMap es.algs.find?
  let texts := Gen.Html.R202607.program.algs.toList ++ Gen.Compositing.R20240321.program.algs.toList ++ Gen.CssColor.R20261217.program.algs.toList ++
    Gen.Svg2.R20261006.program.algs.toList ++ Gen.FilterEffects.R20181218.program.algs.toList ++ Gen.Geometry.R20251204.program.algs.toList ++
    Gen.CssTransforms.R20190214.program.algs.toList ++ Gen.CssTransforms2.R20211109.program.algs.toList ++ Gen.CssValues4.R20240312.program.algs.toList ++
    Gen.Svg11.R20110816.program.algs.toList ++ Gen.Infra.R202607.program.algs.toList
  let others := texts.filter fun (id, _) => !given.any fun one => Nat.beq one.id id
  lower { es with
    algs := .ofEntries (given.map (fun a => (a.id, a)) ++ others.map fun (id, a) => (id, { a with quantities := true }))
    schemas := .ofEntries (es.schemas.toList ++ [(n%"boundary point", { id := n%"boundary point", parent := some n%"tuple" })])
    fills := [], sdos := .leaf, earlyErrors := .leaf, productions := .leaf }
    { parse := fun _ _ _ _ => .error .limit }

/-- What an algorithm of a program gives for some values. -/
def gives (program : Machine.Program) (id : Name) (args : List V) : V :=
  match createAgent program M 0 none M.empty with
  | (agent, σ) => match makeAll args σ with
    | (vs, σ) => match activate program id vs σ with
      | .error why => .stops why
      | .ok (frame, σ) => match Machine.run 60000000 program RealsRun.host ⟨[frame], [], agent, σ, page, 0⟩ [] with
        | .done v c _ => show_ c.store 8 v
        | .stop why _ _ => .stops why
        | _ => .goesOn

/-- Whether each byte of two rows of pixels is no further than one from the other. -/
def isNear : List V → List (Int × Int × Int × Int) → Bool
  | [], [] => true
  | .xs [.n a, .n b, .n c, .n d] :: more, (e, f, g, h) :: others =>
    [(a, e), (b, f), (c, g), (d, h)].all (fun (own, other) => (own - other).natAbs ≤ 1) && isNear more others
  | _, _ => false

/-- The program of these cases. Nothing of it is made before somebody asks. -/
def program (_ : Unit) : Machine.Program := programWith ([picture, drawRegion, gradient] ++ patterns ++ cases.map (·.algorithm))

/-- The cases that are something else, each with what it gives. -/
def others (program : Machine.Program) : List (Name × V) :=
  cases.filterMap fun one => match gives program one.algorithm.id [] with
    | .xs pixels => match isNear pixels one.bytes with
      | true => none
      | false => some (one.algorithm.id, .xs pixels)
    | v => some (one.algorithm.id, v)

/-- spec 065 FR11 (HTML §4.12.5.1.10 to §4.12.5.1.22): shapes, paths by both fill rules, clips, images in all directions and sizes, and shadows leave the bytes that two engines leave, or a byte beside one
of these. -/
def drawings_are_those_of_two_engines (_ : Unit) : Bool := (others (program ())).isEmpty && cases.length == 16

/-- spec 065 FR11 (HTML §4.12.5.1.10): a pattern goes on where its repetition says so, and is transparent elsewhere. -/
def patterns_are_repeated (_ : Unit) : Bool :=
  let program := program ()
  let (blue, green, white, nothing) := (V.xs [0, 0, 1, 1], V.xs [0, 1, 0, 1], (n%"half white", ()), V.xs [0, 0, 0, 0])
  let points (id : Name) : List V := match gives program id [] with | .xs points => points | _ => []
  let isHalfWhite : V → Bool | .xs [.n 1, .n 1, .n 1, _] => white.2 == () | _ => false
  let isThere (v : V) : Bool := !same v nothing
  -- Above the picture's right column is its lower row again, and to the left of its lower row its right column.
  (points n%"repeated").map isThere == [true, true, true] && (points n%"repeated").all isHalfWhite &&
    (points n%"repeated in a row").map isThere == [false, true, true] && (points n%"repeated in a column").map isThere == [true, false, true] &&
    (points n%"alone").map isThere == [false, false, true] && !same blue green

/-- spec 065 FR11 (HTML §4.12.5.1.10): between two stops red, green, blue and alpha go on evenly, without their alpha multiplied in. -/
def gradients_are_even (_ : Unit) : Bool :=
  let program := program ()
  [([[0, 255, 0, 0, 100], [100, 0, 0, 255, 100]], [(223, 0, 32, 255), (159, 0, 96, 255), (96, 0, 159, 255), (32, 0, 223, 255)]),
    ([[0, 255, 0, 0, 0], [100, 0, 0, 255, 100]], [(28, 0, 4, 32), (60, 0, 36, 96), (60, 0, 100, 159), (28, 0, 195, 223)]),
    ([[0, 255, 255, 255, 100], [50, 0, 0, 0, 100], [50, 255, 0, 0, 100], [100, 0, 255, 0, 100]], [(191, 191, 191, 255), (64, 64, 64, 255), (191, 64, 0, 255), (64, 191, 0, 255)])].all
    fun (stops, colors) => match gives program n%"Gradient" [.xs (stops.map fun stop => .xs (stop.map .n))] with
      | .xs own => isNear own colors
      | _ => false

/-- The program `lean-web-operations` answers for each of these by its name (the suite `operations`, `held/…`), and no `#guard` asks: Lean would have to interpret what links these texts, which takes minutes. -/
def all : List (String × (Unit → Bool)) :=
  [("drawings_are_those_of_two_engines", drawings_are_those_of_two_engines), ("patterns_are_repeated", patterns_are_repeated), ("gradients_are_even", gradients_are_even)]

end Run.DrawingTest
