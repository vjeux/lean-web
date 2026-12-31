import Ecma.Gen.Es2026.Program
import Web.Gen.CssColor.R20261217.Program
import Web.Gen.Html.R202607.Program
import Web.InfraRun

/-!
# The canvas of HTML, run: arcs, `clearRect`, and an alpha that is fixed

The steps of HTML run here with what other texts have to say about them in the place of what is not there yet: π, the part of a pixel that is inside of a rectangle, and
the operators of Porter and Duff. What comes out is compared with what Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 27.2 do, which were asked on Dec 30 2026.
-/

namespace Web.Html.CanvasTest

open Ecma Machine Notation Web.InfraTest

/-! ## Algorithms of the cases -/

abbrev x (name : Name) : Expr := .var name
abbrev int (i : Int) : Expr := .lit (.math i 1)
abbrev item (e : Expr) (i : Int) : Expr := .index e (int i)
abbrev text (s : Utf16) : Expr := .lit (.string s)
abbrev word (name : Name) : Expr := .lit (.enum name)

def alg (id : Name) (params : List Name) (body : List Step) : Alg :=
  { id, clause := n%"case", params := params.map ({ name := · }), body := .steps body, quantities := true }

/-- `Pi ()`, to 40 places. No number that a program can write as an angle is so near to a whole number of turns. -/
def pi : Alg := alg n%"Pi" [] [.return_ 1 (.lit (.math 31415926535897932384626433832795028841971 10000000000000000000000000000000000000000))]

/-- `TheCosineOf ( angle )` and `TheSineOf ( angle )`: what an ellipse asks that is not rotated. The points at other angles are not what the cases are about. -/
def cosine : Alg := alg n%"TheCosineOf" [n%"angle"] [.if_ 1 (.is (x n%"angle") (int 0)) [.return_ 0x0100 (int 1)] [], .return_ 2 (int 0)]

def sine : Alg := alg n%"TheSineOf" [n%"angle"] [.return_ 1 (int 0)]

/-- `ThePartOfThePixelInside ( path, rule, pixel )`, for a rectangle with sides along those of the pixels. -/
def partInside : Alg :=
  let corner (i : Int) : Expr := .field (item (.field (item (.field (x n%"path") n%"subpaths") 0) n%"segments") i) n%"end"
  let (ends, pixel) := (fun i => [item (corner 0) i, item (corner 2) i], fun i => item (x n%"pixel") i)
  let along (i : Int) : Expr := .prim .clamp [.prim .sub [
    .prim .min [.prim .max (ends i), .prim .add [pixel i, int 1]], .prim .max [.prim .min (ends i), pixel i]], int 0, int 1]
  alg n%"ThePartOfThePixelInside" [n%"path", n%"rule", n%"pixel"] [.return_ 1 (.prim .mul [along 0, along 1])]

/-- `CompositedBy ( operator, source, backdrop )`: the operators of Porter and Duff, each by the parts of the source and of the backdrop that it takes. -/
def compositedBy : Alg :=
  let (sourceAlpha, backdropAlpha) := (item (x n%"source") 3, item (x n%"backdrop") 3)
  let without (e : Expr) : Expr := .prim .sub [int 1, e]
  let operators : List (Utf16 × Expr × Expr) := [
    (u%"source-over", int 1, without sourceAlpha), (u%"source-in", backdropAlpha, int 0), (u%"source-out", without backdropAlpha, int 0),
    (u%"source-atop", backdropAlpha, without sourceAlpha), (u%"destination-over", without backdropAlpha, int 1), (u%"destination-in", int 0, sourceAlpha),
    (u%"destination-out", int 0, without sourceAlpha), (u%"destination-atop", without backdropAlpha, sourceAlpha), (u%"lighter", int 1, int 1),
    (u%"copy", int 1, int 0), (u%"xor", without backdropAlpha, without sourceAlpha)]
  let alpha (a b : Expr) : Expr := .prim .add [.prim .mul [a, sourceAlpha], .prim .mul [b, backdropAlpha]]
  let color (i : Int) (a b : Expr) : Expr := .prim .div [.prim .add [.prim .mul [.prim .mul [a, sourceAlpha], item (x n%"source") i],
    .prim .mul [.prim .mul [b, backdropAlpha], item (x n%"backdrop") i]], x n%"alpha"]
  alg n%"CompositedBy" [n%"operator", n%"source", n%"backdrop"] (operators.map fun (name, a, b) =>
    .if_ 1 (.is (x n%"operator") (text name)) [
      .let_ 0x0101 n%"alpha" (alpha a b),
      .if_ 0x0102 (.is (x n%"alpha") (int 0)) [.return_ 0x010200 (.list [int 0, int 0, int 0, int 0])] [],
      .return_ 0x0103 (.list [color 0 a b, color 1 a b, color 2 a b, x n%"alpha"])] [])

/-- `Arc ( start, startBits, end, endBits, counterclockwise )`: what is left of the arc between the Numbers _start_ / 2^_startBits_ and _end_ / 2^_endBits_ when a path is
traced: ~whole~, ~nothing~, or the thousandths of the angle that it covers. -/
def arc : Alg :=
  let number (n bits : Name) : Expr := .prim .toNumber [.prim .div [x n, .prim .pow [int 2, x bits]]]
  let twoPi : Expr := .prim .mul [int 2, .call n%"Pi" []]
  alg n%"Arc" [n%"start", n%"startBits", n%"end", n%"endBits", n%"counterclockwise"] [
    .let_ 1 n%"object" (.record n%"Record" [n%"path"] [.call n%"NewPath" []]),
    .perform 2 (.mustBeNormal (.call n%"EllipseMethodSteps" [x n%"object", int 50, int 50, int 30, int 30, int 0, number n%"start" n%"startBits",
      number n%"end" n%"endBits", x n%"counterclockwise"])),
    .perform 3 (.call n%"PruneAllZeroLengthLineSegments" [.field (x n%"object") n%"path"]),
    .let_ 4 n%"segments" (.field (item (.field (.field (x n%"object") n%"path") n%"subpaths") 0) n%"segments"),
    .if_ 5 (.is (.prim .listLength [x n%"segments"]) (int 1)) [.return_ 0x0500 (word n%"nothing")] [],
    .let_ 6 n%"covered" (.field (.prim .last [x n%"segments"]) n%"covered angle"),
    .if_ 7 (.compare .ge (x n%"covered") twoPi) [.return_ 0x0700 (word n%"whole")] [],
    .return_ 8 (.prim .floor [.prim .mul [int 1000, x n%"covered"]])]

/-- A bitmap of 4 pixels in a row, all red, and a context for it. The alpha is fixed when _alpha_ is *false*. -/
def withARedBitmap (alpha : Expr) (steps : List Step) : List Step := [
  .let_ 1 n%"bitmap" (.call n%"NewTransparentBlackBitmap" [int 4, int 1, text u%"unorm8", text u%"srgb"]),
  .perform 2 (.call n%"FixTheAlphaOf" [x n%"bitmap", alpha]),
  .perform 3 (.call n%"FillTheBitmap" [x n%"bitmap", .list [.lit (.math 200 255), int 0, int 0, int 1]]),
  .let_ 4 n%"context" (.record n%"Record" [n%"output bitmap", n%"clipping region", n%"current transformation matrix", n%"current compositing and blending operator"]
    [x n%"bitmap", .list [], .call n%"Matrix2D" [int 1, int 0, int 0, int 1, int 0, int 0], text u%"source-over"])] ++ steps

/-- The last steps of a case: the four bytes of the first pixel of a bitmap. -/
def returnThePixelOf (bitmap : Name) : List Step :=
  let byte (i : Int) : Expr := .prim .mul [int 255, item (x n%"pixel") i]
  [.let_ 0x71 n%"pixel" (.call n%"ThePixelAt" [x bitmap, .list [int 0, int 0]]), .return_ 0x72 (.list [byte 0, byte 1, byte 2, byte 3])]

/-- `Clear ( left, width, clips )`: the alphas of the four pixels after `clearRect`, whose rectangle begins at _left_ / 100 and has the width _width_ / 100, under a clip for each
of _clips_, which are rectangles without a right end that begin there. -/
def clear : Alg :=
  let hundredths (e : Expr) : Expr := .prim .toNumber [.prim .div [e, int 100]]
  let alpha (i : Int) : Expr := .prim .mul [int 255, item (.call n%"ThePixelAt" [x n%"bitmap", .list [int i, int 0]]) 3]
  alg n%"Clear" [n%"left", n%"width", n%"clips"] <| withARedBitmap (.lit (.bool true)) [
    .forEach 5 n%"clip" (x n%"clips") [
      .act 0x0501 .append [.list [.call n%"TheRectangleAsAPath" [x n%"context", .prim .div [x n%"clip", int 100], int 0, int 9, int 1], text u%"nonzero"],
        .field (x n%"context") n%"clipping region"]],
    .perform 6 (.call n%"CanvasRect.clearRect" [x n%"context", hundredths (x n%"left"), hundredths (int 0), hundredths (x n%"width"), hundredths (int 100)]),
    .return_ 7 (.list [alpha 0, alpha 1, alpha 2, alpha 3])]

/-- `Composite ( operator, alpha )`: a pixel of the bitmap, whose alpha is fixed when _alpha_ is *false*, after a green of 100 with an alpha of 0.5 is drawn over it. -/
def composite : Alg := alg n%"Composite" [n%"operator", n%"alpha"] <| withARedBitmap (x n%"alpha") <| [
  .let_ 5 n%"color" (.call n%"AColor" [text u%"srgb", .list [int 0, .lit (.math 100 255), int 0], .lit (.math 1 2), text u%"rgb"]),
  .let_ 6 n%"image" (.call n%"RenderedOnAnInfiniteTransparentBlackBitmap" [.record n%"Record" [n%"color space"] [text u%"srgb"],
    .record n%"shape" [n%"path", n%"fill rule", n%"style"] [.call n%"TheRectangleAsAPath" [x n%"context", int 0, int 0, int 4, int 1], text u%"nonzero", x n%"color"]]),
  .set 0x61 (.field (x n%"context") n%"current compositing and blending operator") (x n%"operator"),
  .perform 0x62 (.call n%"CompositeWithinTheClippingRegion" [x n%"image", x n%"context"])] ++ returnThePixelOf n%"bitmap"

/-- `Copied ( )`: a pixel of a copy of the bitmap, which has become green since. -/
def copied : Alg := alg n%"Copied" [] <| withARedBitmap (.lit (.bool true)) <| [
  .let_ 5 n%"copy" (.call n%"CopyOfABitmap" [x n%"bitmap"]),
  .perform 6 (.call n%"FillTheBitmap" [x n%"bitmap", .list [int 0, int 1, int 0, int 1]])] ++ returnThePixelOf n%"copy"

/-- `TooLarge ( side )`: whether a bitmap with these sides has no pixels, and a pixel of it. The error that there is no room for it is one of a realm, which has nothing else here. -/
def tooLarge : Alg := alg n%"TooLarge" [n%"side"] [
  .let_ 1 n%"running" (.prim .newContext []),
  .act 2 .setComponent [x n%"running", word n%"Realm", .record n%"Record" [n%"Intrinsics"] [.record n%"Record" [n%"RangeError.prototype"] [.lit .null]]],
  .act 3 .pushContext [x n%"running"],
  .let_ 4 n%"bitmap" (.call n%"NewTransparentBlackBitmap" [x n%"side", x n%"side", text u%"unorm8", text u%"srgb"]),
  .perform 5 (.call n%"FillTheBitmap" [x n%"bitmap", .list [int 1, int 0, int 0, int 1]]),
  .return_ 6 (.list [.call n%"HasNoPixels" [x n%"bitmap"], .call n%"HasNoPixels" [.call n%"CopyOfABitmap" [x n%"bitmap"]],
    .call n%"ThePixelAt" [x n%"bitmap", .list [int 0, int 0]]])]

/-- `Made ( colorType, premultiplied, pixels )`: a bitmap with these pixels in a row, each a List of four mathematical values of which 255 stands for 1. -/
def made : Alg := alg n%"Made" [n%"pixels", n%"premultiplied"] [
  .let_ 1 n%"bitmap" (.call n%"NewTransparentBlackBitmap" [.prim .listLength [x n%"pixels"], int 1, text u%"unorm8", text u%"srgb"]),
  .set 2 (.field (x n%"bitmap") n%"premultiplied") (x n%"premultiplied"),
  .let_ 3 n%"place" (int 0),
  .forEach 4 n%"pixel" (x n%"pixels") [
    .perform 0x0401 (.call n%"SetThePixel" [x n%"bitmap", .list [x n%"place", int 0],
      .list (([0, 1, 2, 3] : List Int).map fun i => .prim .div [item (x n%"pixel") i, int 255])]),
    .set 0x0402 (x n%"place") (.prim .add [x n%"place", int 1])],
  .return_ 5 (x n%"bitmap")]

/-- The bytes of all pixels of a bitmap. -/
def bytesOf (bitmap : Expr) : List Step := [
  .let_ 0x91 n%"result" bitmap,
  .let_ 0x92 n%"bytes" (.list []),
  .forEach 0x93 n%"at" (.call n%"ThePixelsOf" [x n%"result"]) [
    .let_ 0x9301 n%"color" (.call n%"ThePixelAt" [x n%"result", x n%"at"]),
    .act 0x9302 .append [.list (([0, 1, 2, 3] : List Int).map fun i => .prim .mul [int 255, item (x n%"color") i]), x n%"bytes"]],
  .return_ 0x94 (x n%"bytes")]

/-- `Scaled ( pixels, width, quality )`: the pixels of a row after `createImageBitmap` scaled it. -/
def scaled : Alg := alg n%"Scaled" [n%"pixels", n%"width", n%"quality"] <|
  bytesOf (.call n%"ScaledToTheSize" [.call n%"Made" [x n%"pixels", .lit (.bool true)], x n%"width", int 1, x n%"quality"])

/-- `Cut ( pixels, sx, sw )`: the pixels of a part of a row, which can begin before it or end behind it. -/
def cut : Alg := alg n%"Cut" [n%"pixels", n%"sx", n%"sw"] <|
  let corner (e : Expr) (y : Int) : Expr := .list [e, int y]
  let right : Expr := .prim .add [x n%"sx", x n%"sw"]
  bytesOf (.call n%"TheRectangleOnThePlane" [.call n%"PlacedOnATransparentBlackPlane" [.call n%"Made" [x n%"pixels", .lit (.bool true)]],
    .call n%"TheRectangleWithTheCorners" [corner (x n%"sx") 0, corner right 0, corner right 1, corner (x n%"sx") 1]])

/-- `Multiplied ( pixels, before, operation )`: a row that is premultiplied or not, after `premultiplyAlpha` asked for one of the two. -/
def multiplied : Alg := alg n%"PremultipliedAgain" [n%"pixels", n%"before", n%"isAskedFor"] <|
  .if_ 1 (.is (x n%"isAskedFor") (.lit (.bool true))) (bytesOf (.call n%"PremultipliedByAlpha" [.call n%"Made" [x n%"pixels", x n%"before"]])) [] ::
  bytesOf (.call n%"NotPremultipliedByAlpha" [.call n%"Made" [x n%"pixels", x n%"before"]])

/-- `Turned ( orientation, x, y )`: where the metadata of a file with 3 columns and 2 rows show a pixel of it. -/
def turned : Alg := alg n%"TurnedPlace" [n%"orientation", n%"x", n%"y", n%"right", n%"bottom"] [
  .return_ 1 (.call n%"ThePlaceByAnOrientation" [x n%"orientation", x n%"x", x n%"y", x n%"right", x n%"bottom"])]

/-! ## The program and what it gives -/

/-- HTML and Infra, with what they call here of ES2026. A Number of a program and a number of the text stand side by side in HTML (`Notation.Alg.quantities`). -/
def program : Machine.Program :=
  let es := Ecma.Gen.Es2026.program
  let given := [pi, cosine, sine, partInside, compositedBy, arc, clear, composite, copied, tooLarge, made, scaled, cut, multiplied, turned] ++
    [n%"CreateByteDataBlock", n%"CopyDataBlockBytes", n%"Completion"].filterMap es.algs.find?
  let others := (Gen.Html.R202607.program.algs.toList ++ Gen.CssColor.R20261217.program.algs.toList ++ Gen.Infra.R202607.program.algs.toList).filter
    fun (id, _) => !given.any fun one => Nat.beq one.id id
  lower { es with
    algs := .ofEntries (given.map (fun a => (a.id, a)) ++ others.map fun (id, a) => (id, { a with quantities := true }))
    schemas := .ofEntries (es.schemas.toList ++ [(n%"boundary point", { id := n%"boundary point", parent := some n%"tuple" })])
    fills := [], sdos := .leaf, earlyErrors := .leaf, productions := .leaf }
    { parse := fun _ _ _ _ => .error .limit }

/-- What a case returns, or why it stops. -/
def gives (id : Name) (args : List V) : V :=
  match createAgent program M 0 none M.empty with
  | (agent, σ) => match makeAll args σ with
    | (vs, σ) => match activate program id vs σ with
      | .error why => .stops why
      | .ok (frame, σ) => match Machine.run 100000 program Web.InfraTest.host ⟨[frame], [], agent, σ, page, 0⟩ [] with
        | .done v c _ => show_ c.store 8 v
        | .stop why _ _ => .stops why
        | _ => .goesOn

/-- An angle as a program has it: a number divided by a power of 2. -/
structure Angle where
  number : Int
  bits : Int

def arcOf (a b : Angle) (counterclockwise : Bool) : V := gives n%"Arc" [.n a.number, .n a.bits, .n b.number, .n b.bits, .b counterclockwise]

/-- The arcs whose ends are whole turns behind their starts, by the doubles that `Math.PI` gives: `2 * Math.PI` to 0 is one, `1 + 2 * Math.PI` to 1 another. All three
browsers draw a whole circle for each of these. -/
def wholeCircles : List (Angle × Angle × Bool) := [
  (⟨-884279719003555, 47⟩, ⟨-884279719003555, 46⟩, false), (⟨0, 0⟩, ⟨-884279719003555, 47⟩, false), (⟨0, 0⟩, ⟨-884279719003555, 46⟩, false),
  (⟨3593413871356351, 49⟩, ⟨3602879701896397, 55⟩, false), (⟨1, 0⟩, ⟨-743542230648227, 47⟩, false), (⟨1025017207358883, 47⟩, ⟨1, 0⟩, false),
  (⟨1025017207358883, 47⟩, ⟨-743542230648227, 47⟩, false), (⟨884279719003555, 47⟩, ⟨-884279719003555, 47⟩, false), (⟨884279719003555, 47⟩, ⟨0, 0⟩, false),
  (⟨2652839157010665, 48⟩, ⟨-884279719003555, 48⟩, false), (⟨2652839157010665, 49⟩, ⟨-884279719003555, 49⟩, false),
  (⟨884279719003555, 46⟩, ⟨-884279719003555, 46⟩, false), (⟨884279719003555, 46⟩, ⟨0, 0⟩, false), (⟨884279719003555, 46⟩, ⟨884279719003555, 47⟩, false),
  (⟨884279719003555, 48⟩, ⟨-2652839157010665, 48⟩, false), (⟨884279719003555, 48⟩, ⟨-884279719003555, 48⟩, false),
  (⟨884279719003555, 49⟩, ⟨-2652839157010665, 49⟩, false), (⟨-884279719003555, 47⟩, ⟨0, 0⟩, true), (⟨-884279719003555, 47⟩, ⟨884279719003555, 47⟩, true),
  (⟨-2652839157010665, 48⟩, ⟨884279719003555, 48⟩, true), (⟨-2652839157010665, 49⟩, ⟨884279719003555, 49⟩, true),
  (⟨-884279719003555, 46⟩, ⟨-884279719003555, 47⟩, true), (⟨-884279719003555, 46⟩, ⟨0, 0⟩, true), (⟨-884279719003555, 46⟩, ⟨884279719003555, 46⟩, true),
  (⟨-884279719003555, 48⟩, ⟨2652839157010665, 48⟩, true), (⟨-884279719003555, 48⟩, ⟨884279719003555, 48⟩, true),
  (⟨-884279719003555, 49⟩, ⟨2652839157010665, 49⟩, true), (⟨0, 0⟩, ⟨884279719003555, 47⟩, true), (⟨0, 0⟩, ⟨884279719003555, 46⟩, true),
  (⟨3602879701896397, 55⟩, ⟨3593413871356351, 49⟩, true), (⟨1, 0⟩, ⟨1025017207358883, 47⟩, true), (⟨-743542230648227, 47⟩, ⟨1, 0⟩, true),
  (⟨-743542230648227, 47⟩, ⟨1025017207358883, 47⟩, true), (⟨884279719003555, 47⟩, ⟨884279719003555, 46⟩, true)]

/-- And for each of these all three draw nothing: `-Math.PI` to `-3 * Math.PI` is one. By the text it covers some 10⁻¹⁶, since a double is not exactly π. The two pairs of these
angles for which the browsers differ are in docs/disagreements.md. -/
def noArcs : List (Angle × Angle × Bool) := [
  (⟨-884279719003555, 48⟩, ⟨-2652839157010665, 48⟩, false), (⟨3602879701896397, 55⟩, ⟨-3480823880672089, 49⟩, false),
  (⟨3593413871356351, 49⟩, ⟨-3480823880672089, 49⟩, false), (⟨884279719003555, 47⟩, ⟨-884279719003555, 46⟩, false),
  (⟨2652839157010665, 48⟩, ⟨-2652839157010665, 48⟩, false), (⟨2652839157010665, 48⟩, ⟨884279719003555, 48⟩, false),
  (⟨884279719003555, 46⟩, ⟨-884279719003555, 47⟩, false), (⟨-884279719003555, 47⟩, ⟨884279719003555, 46⟩, true),
  (⟨-2652839157010665, 48⟩, ⟨-884279719003555, 48⟩, true), (⟨-2652839157010665, 48⟩, ⟨2652839157010665, 48⟩, true),
  (⟨-884279719003555, 46⟩, ⟨884279719003555, 47⟩, true), (⟨-3480823880672089, 49⟩, ⟨3602879701896397, 55⟩, true),
  (⟨-3480823880672089, 49⟩, ⟨3593413871356351, 49⟩, true), (⟨884279719003555, 48⟩, ⟨2652839157010665, 48⟩, true)]

/-- spec 065 FR11 (HTML §4.12.5.1.6; docs/spec-issues/canvas-arc-behind-its-start.md): an arc whose end is whole turns behind its start is a whole circle or nothing as the
browsers have it. -/
def arcs_go_on_to_an_end_behind_their_start : Bool :=
  wholeCircles.all (fun (a, b, back) => same (arcOf a b back) (.e n%"whole")) && noArcs.all (fun (a, b, back) => same (arcOf a b back) 0) &&
  -- An end that is behind the start by a number that single precision doesn't see covers nothing, and by the text nearly all.
  same (arcOf ⟨1, 0⟩ ⟨1099511627775, 40⟩ false) (.e n%"nothing") && same (arcOf ⟨1, 0⟩ ⟨1048575, 20⟩ false) (.n 6283)

#guard arcs_go_on_to_an_end_behind_their_start

/-- spec 065 FR11 (HTML §4.12.5.1.6): any other arc covers what is between its start and its end, up to a whole circle, and one between two equal angles nothing. The angles are
cut off behind the thousandths. -/
def arcs_cover_what_is_between : Bool :=
  [(0, 1, false, V.n 1000), (1, 0, true, .n 1000), (1, 0, false, .n 5283), (0, 1, true, .n 5283), (0, 0, false, .e n%"nothing"), (0, 0, true, .e n%"nothing"),
    (0, 7, false, .e n%"whole"), (7, 0, true, .e n%"whole"), (7, 0, false, .n 5566), (0, 7, true, .n 5566), (0, 100, false, .e n%"whole"), (-3, 3, false, .n 6000)].all
    fun (a, b, back, expected) => same (arcOf ⟨a, 0⟩ ⟨b, 0⟩ back) expected

#guard arcs_cover_what_is_between

/-- spec 065 FR11 (HTML §4.12.5.1.11; docs/open-points.md): `clearRect` takes from a pixel the part that is inside of the rectangle and of each clip. Firefox and WebKit leave
63 or 64 of 255, 127 or 128, and 191, as here. -/
def clear_rect_clears_parts_of_pixels : Bool :=
  [(0, 400, [], [0, 0, 0, 0]), (25, 200, [], [64, 0, 191, 255]), (50, 100, [], [128, 128, 255, 255]), (225, -200, [], [64, 0, 191, 255]), (100, 0, [], [255, 255, 255, 255]),
    (0, 400, [50], [128, 0, 0, 0]), (0, 400, [125], [255, 64, 0, 0]), (0, 400, [50, 50], [191, 0, 0, 0])].all
    fun (left, width, clips, alphas) => same (gives n%"Clear" [.n left, .n width, .xs (clips.map .n)]) (.xs (alphas.map .n))

#guard clear_rect_clears_parts_of_pixels

/-- spec 065 FR11 (HTML §4.12.5.1.2, "its alpha component must be fixed to 1.0"): a fixed alpha changes no color. A green of 100 with an alpha of 0.5 over a red of 200 gives
what Chromium and Firefox give for each operator, and WebKit has no fixed alpha. -/
def a_fixed_alpha_changes_no_color : Bool :=
  [(u%"source-over", 100, 50), (u%"source-in", 0, 50), (u%"source-out", 0, 0), (u%"source-atop", 100, 50), (u%"destination-over", 200, 0), (u%"destination-in", 100, 0),
    (u%"destination-out", 100, 0), (u%"destination-atop", 100, 0), (u%"lighter", 200, 50), (u%"copy", 0, 50), (u%"xor", 100, 0)].all
    (fun (operator, red, green) => same (gives n%"Composite" [.s operator, .b false]) (.xs [.n red, .n green, 0, 255])) &&
  same (gives n%"Composite" [.s u%"destination-out", .b true]) (.xs [100, 0, 0, 128])

#guard a_fixed_alpha_changes_no_color

/-- spec 065 FR11 (HTML §4.12.5.3, `convertToBlob`): what is drawn after a copy was made is not in the copy. -/
def a_copy_has_its_own_pixels : Bool := same (gives n%"Copied" []) (.xs [200, 0, 0, 255])

#guard a_copy_has_its_own_pixels

/-- spec 065 FR11 (docs/open-points.md): a bitmap for which there is no room has no pixels, and nothing that is done to it stops. -/
def too_large_bitmaps_have_no_pixels : Bool := same (gives n%"TooLarge" [2147483647]) (.xs [.b true, .b true, .xs [0, 0, 0, 0]])

#guard too_large_bitmaps_have_no_pixels

/-- A row of gray pixels. -/
def grays (values : List Int) : V := .xs (values.map fun g => .xs [.n g, .n g, .n g, 255])

/-- spec 065 FR11 (HTML §8.11.2; docs/open-points.md): `resizeQuality` "low" is bilinear, with the color of a pixel at its middle, and "pixelated" takes the nearest pixel. These are the numbers
of Chromium 159, Firefox 162 and WebKit 2413 alike (`tests/profiles/canvas/bitmaps`). -/
def image_bitmaps_are_scaled : Bool :=
  [([0, 255], 4, u%"low", [0, 64, 191, 255]), ([0, 85, 170, 255], 8, u%"low", [0, 21, 64, 106, 149, 191, 234, 255]), ([255, 255, 0, 0], 8, u%"low", [255, 255, 255, 191, 64, 0, 0, 0]),
    ([255, 255, 0, 0], 2, u%"low", [255, 0]), ([0, 255], 4, u%"pixelated", [0, 0, 255, 255]), ([0, 85, 170, 255], 8, u%"pixelated", [0, 0, 85, 85, 170, 170, 255, 255]),
    ([255, 255, 255, 0, 0, 0], 4, u%"pixelated", [255, 255, 0, 0]), ([0, 85, 170, 255], 4, u%"high", [0, 85, 170, 255])].all
    fun (row, width, quality, expected) => same (gives n%"Scaled" [grays row, .n width, .s quality]) (grays expected)

#guard image_bitmaps_are_scaled

/-- spec 065 FR11 (HTML §8.11.2, "Place _input_ on an infinite transparent black grid plane"): what is outside of an image is transparent, and a negative width begins at the other end. -/
def image_bitmaps_are_cut_out : Bool :=
  let pixel (g : Int) : V := .xs [.n g, .n g, .n g, 255]
  let none : V := .xs [0, 0, 0, 0]
  [(0, 3, [pixel 10, pixel 30, pixel 50]), (1, 2, [pixel 30, pixel 50]), (-1, 2, [none, pixel 10]), (2, -2, [pixel 10, pixel 30]), (2, 2, [pixel 50, none]), (9, 2, [none, none])].all
    fun (left, width, expected) => same (gives n%"Cut" [grays [10, 30, 50], .n left, .n width]) (.xs expected)

#guard image_bitmaps_are_cut_out

/-- spec 065 FR11 (HTML §8.11.2, step 12): a color is multiplied by its alpha once and never twice, and divided by it only when it was multiplied. A texture of WebGL shows 2, 1, 1 for 200, 100, 50 with
an alpha of 3, and 200, 100, 50 with "none" (Chromium). -/
def image_bitmaps_are_premultiplied_once : Bool :=
  let thin : V := .xs [.xs [200, 100, 50, 3]]
  let small : V := .xs [.xs [2, 1, 1, 3]]
  same (gives n%"PremultipliedAgain" [thin, .b false, .b true]) small && same (gives n%"PremultipliedAgain" [thin, .b false, .b false]) thin &&
    same (gives n%"PremultipliedAgain" [small, .b true, .b true]) small && same (gives n%"PremultipliedAgain" [small, .b true, .b false]) (.xs [.xs [170, 85, 85, 3]])

#guard image_bitmaps_are_premultiplied_once

/-- spec 065 FR11 (HTML §8.11.2, `imageOrientation`; Exif 2.32, tag 274): the first pixel of a file with 3 columns and 2 rows is shown in one of the corners of what its orientation makes of it, and the
last one in the corner across. -/
def orientations_turn_a_picture : Bool :=
  [(2, (2, 0), (0, 1)), (3, (2, 1), (0, 0)), (4, (0, 1), (2, 0)), (5, (0, 0), (1, 2)), (6, (1, 0), (0, 2)), (7, (1, 2), (0, 0)), (8, (0, 2), (1, 0))].all fun (kind, first, last) =>
    let (right, bottom) : Int × Int := if kind < 5 then (2, 1) else (1, 2)
    same (gives n%"TurnedPlace" [.n kind, 0, 0, .n right, .n bottom]) (.xs [.n first.1, .n first.2]) &&
      same (gives n%"TurnedPlace" [.n kind, 2, 1, .n right, .n bottom]) (.xs [.n last.1, .n last.2])

#guard orientations_turn_a_picture

end Web.Html.CanvasTest
