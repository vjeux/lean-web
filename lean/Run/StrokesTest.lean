import Run.DrawingTest

/-!
# Strokes and radial gradients of a canvas, run

The steps of “trace a path” (HTML §4.12.5.1.4) run here with those that they call, on a canvas of 12 by 12 pixels, and what they leave of each pixel is compared with the alphas that Chromium 159.0.8154.112,
Firefox 162.0.2 and WebKit 27.2 gave on Dec 31 2026 (`tests/profiles/canvas/strokes`). What needs a square root, a sine or an arctangent gets it from the host of these runs (`Web.RealsRun`).
-/

namespace Run.StrokesTest

open Ecma Machine Notation Web.InfraTest Run.DrawingTest

/-! ## The cases -/

abbrev word (s : Utf16) : Expr := DrawingTest.text s
def number (e : Expr) : Expr := .prim .toNumber [e]
def line (points : List (Expr × Expr)) (closed : Bool := false) : Step :=
  .perform 0x22 (.call n%"AddASubpathOfLines" [.field (x n%"context") n%"path", .list (points.map fun (a, b) => .list [a, b]), .lit (.bool closed)])
def points (list : List (Int × Int)) : List (Expr × Expr) := list.map fun (a, b) => (int a, int b)
def opened (list : List (Int × Int)) : Step := line (points list)
def closed (list : List (Int × Int)) : Step := line (points list) true
def width (w : Int) : Step := set n%"lineWidth" (int w)
def round : Step := set n%"lineCap" (word u%"round")
def squared : Step := set n%"lineCap" (word u%"square")
def join (name : Utf16) : Step := set n%"lineJoin" (word name)
/-- A dash list with an offset, which are two fields (`withDashes`). -/
def dashes (list : List Int) (offset : Int := 0) : Step := set n%"dashes" (.list [.list (list.map int), int offset])
def withDashes : Step → List Step
  | .set _ _ (.list [list@(.list _), offset]) => [set n%"dash list" list, set n%"lineDashOffset" offset]
  | step => [step]
def rectangle (a b w h : Int) : Step := .set 0x26 (.field (x n%"context") n%"path") (.call n%"ThePathOfTheRectangle" [x n%"context", int a, int b, int w, int h])

/-- The alphas of all pixels of a canvas of 12 by 12 behind a stroke. -/
def stroked (id : Name) (steps : List Step) : Alg := alg id [] <|
  .let_ 1 n%"context" (.call n%"NewContext" [int 12, int 12, yes]) :: steps.flatMap withDashes ++ [
  .let_ 0x90 n%"stroke" (.call n%"TraceAPath" [.field (x n%"context") n%"path", x n%"context"]),
  .let_ 0x92 n%"alphas" (.list []),
  .forEach 0x93 n%"b" (.list ((List.range 12).map fun i => int (.ofNat i))) [
    .forEach 0x9301 n%"a" (.list ((List.range 12).map fun i => int (.ofNat i))) [
      .act 0x930101 .append [.prim .floor [.prim .add [.prim .mul [int 255, .call n%"ThePartOfThePixelInside" [x n%"stroke", word u%"nonzero", .list [x n%"a", x n%"b"]]], frac 1 2]],
        x n%"alphas"]]],
  .return_ 0x94 (x n%"alphas")]

def corner : List (Int × Int) := [(2, 9), (6, 3), (10, 9)]
def large : List (Int × Int) := [(2, 2), (10, 2), (10, 10), (2, 10)]
def small : List (Int × Int) := [(3, 3), (9, 3), (9, 9), (3, 9)]

/-- The cases whose edges go through whole and half pixels only, which all three engines draw alike: how many rows of their canvas are empty above, and the rows with something in them, a character for each pixel:
`.` nothing, `+` a half, `#` all. -/
def exact : List (Name × List Step × Nat × List String) := [
  (n%"a line, square", [width 4, squared, opened [(3, 6), (9, 6)]],
    4, [".##########.", ".##########.", ".##########.", ".##########."]),
  (n%"a turn back, miter", [width 3, opened [(2, 6), (9, 6), (5, 6)]],
    4, ["..+++++++...", "..#######...", "..#######...", "..+++++++..."]),
  (n%"dashes", [width 2, dashes [3, 2], opened [(1, 6), (11, 6)]],
    5, [".###..###...", ".###..###..."]),
  (n%"dashes with an offset", [width 2, dashes [3, 2] 1, opened [(1, 6), (11, 6)]],
    5, [".##..###..#.", ".##..###..#."]),
  (n%"dashes with a negative offset", [width 2, dashes [3, 2] (-1), opened [(1, 6), (11, 6)]],
    5, ["..###..###..", "..###..###.."]),
  (n%"dashes around a corner", [width 2, dashes [4, 2], opened [(1, 2), (6, 2), (6, 11)]],
    1, [".####.......", ".####.......", ".....##.....", ".....##.....", ".....##.....", ".....##.....", "............", "............", ".....##.....", ".....##....."]),
  (n%"dashes of a closed square", [width 2, dashes [5, 3], closed large],
    1, ["..#####.....", "..#####..##.", ".........##.", ".........##.", ".##......##.", ".##......##.", ".##.........", ".##.........", ".##..#####..", ".....#####.."]),
  (n%"dots, square", [width 2, squared, dashes [0, 4], opened [(2, 6), (10, 6)]],
    5, [".##..##.....", ".##..##....."]),
  (n%"dots, butt", [width 2, dashes [0, 4], opened [(2, 6), (10, 6)]],
    0, []),
  (n%"three dashes", [width 2, dashes [1, 2, 3, 1, 2, 3], opened [(0, 6), (12, 6)]],
    5, ["#..###.##...", "#..###.##..."]),
  (n%"two subpaths with dashes", [width 2, dashes [3, 1], opened [(1, 3), (11, 3)], opened [(1, 8), (11, 8)]],
    2, [".###.###.##.", ".###.###.##.", "............", "............", "............", ".###.###.##.", ".###.###.##."]),
  (n%"scaled when stroked", [opened [(2, 6), (10, 6)], width 1, matrix (int 1) (int 0) (int 0) (int 4) (int 0) (int 0)],
    4, ["..########..", "..########..", "..########..", "..########.."]),
  (n%"scaled in one direction, a corner", [opened [(2, 10), (2, 2), (10, 2)], width 2, matrix (int 2) (int 0) (int 0) (int 1) (int 0) (int 0)],
    1, ["##########..", "##########..", "####........", "####........", "####........", "####........", "####........", "####........", "####........"]),
  (n%"scaled with dashes", [opened [(0, 6), (12, 6)], width 2, dashes [2, 1], matrix (int 2) (int 0) (int 0) (int 1) (int 0) (int 0)],
    5, ["####..####..", "####..####.."]),
  (n%"a rectangle", [width 2, closed [(3, 3), (9, 3), (9, 8), (3, 8)]],
    2, ["..########..", "..########..", "..##....##..", "..##....##..", "..##....##..", "..########..", "..########.."]),
  (n%"dashes of a closed square that meet", [width 2, dashes [5, 2], closed large],
    1, [".######..##.", ".######..##.", ".##......##.", ".##......##.", ".##......##.", "............", "............", ".##......##.", ".####..####.", ".####..####."]),
  (n%"a gap that begins at a corner", [width 2, dashes [5, 3], opened [(1, 2), (6, 2), (6, 11)]],
    1, [".#####......", ".#####......", "............", "............", ".....##.....", ".....##.....", ".....##.....", ".....##.....", ".....##....."]),
  (n%"a gap of nothing at a corner", [width 2, dashes [5, 0], opened [(1, 2), (6, 2), (6, 11)]],
    1, [".#####......", ".######.....", ".....##.....", ".....##.....", ".....##.....", ".....##.....", ".....##.....", ".....##.....", ".....##.....", ".....##....."]),
  (n%"a closed line back", [width 2, closed [(2, 6), (9, 6)]],
    5, ["..#######...", "..#######..."]),
  (n%"under a matrix without an inverse", [opened [(2, 6), (10, 6)], width 2, matrix (int 1) (int 0) (int 0) (int 0) (int 0) (int 0)],
    0, []),
  (n%"an offset of the whole pattern", [width 2, dashes [3, 2] 5, opened [(1, 6), (11, 6)]],
    5, [".###..###...", ".###..###..."]),
  (n%"an offset of more than the pattern", [width 2, dashes [3, 2] 11, opened [(1, 6), (11, 6)]],
    5, [".##..###..#.", ".##..###..#."]),
  (n%"dashes of nothing", [width 2, dashes [0, 0], opened [(2, 6), (10, 6)]],
    5, ["..########..", "..########.."]),
  (n%"dashes of nothing with an offset", [width 2, dashes [0, 0] 2, opened [(2, 6), (10, 6)]],
    5, ["..########..", "..########.."]),
  (n%"gaps of nothing", [width 2, dashes [2, 0], opened [(2, 6), (10, 6)]],
    5, ["..########..", "..########.."]),
  (n%"a dash that ends at the end, square", [width 2, squared, dashes [2, 2], opened [(2, 6), (8, 6)]],
    5, [".########...", ".########..."]),
  (n%"a gap that ends at the end, square", [width 2, squared, dashes [2, 4], opened [(2, 6), (8, 6)]],
    5, [".####.......", ".####......."]),
  (n%"a short subpath before a long one", [width 2, dashes [2, 3], opened [(1, 3), (4, 3)], opened [(1, 8), (11, 8)]],
    2, [".##.........", ".##.........", "............", "............", "............", ".##...##....", ".##...##...."]),
  (n%"a closed square, round caps", [width 2, round, closed small],
    2, ["..########..", "..########..", "..##....##..", "..##....##..", "..##....##..", "..##....##..", "..########..", "..########.."]),
  (n%"a closed square with a dash over its start", [width 2, squared, dashes [4, 6] 2, closed small],
    2, ["..####......", "..####......", "..##....##..", "..##....##..", "..##....##..", "..##....##..", "..##....##..", "..##....##.."]),
  (n%"a corner in a dash that is cut right behind it", [width 2, dashes [6, 20], opened [(1, 3), (6, 3), (6, 11)]],
    2, [".######.....", ".######....."]),
  (n%"dots, the last one at the end", [width 2, squared, dashes [0, 3], opened [(2, 6), (8, 6)]],
    5, [".##.##......", ".##.##......"]),
  (n%"dots, the last one before the end", [width 2, squared, dashes [0, 3], line [(int 2, int 6), (frac 17 2, int 6)]],
    5, [".##.##.##...", ".##.##.##..."]),
  (n%"a dash of nothing at the end behind another", [width 2, squared, dashes [2, 4, 0, 4], opened [(2, 6), (8, 6)]],
    5, [".####.......", ".####......."]),
  (n%"a closed square without a gap at its start, butt and bevel", [width 2, join u%"bevel", dashes [5, 2], closed large],
    1, [".+#####..#+.", ".######..##.", ".##......##.", ".##......##.", ".##......##.", "............", "............", ".##......##.", ".####..####.", ".+###..###+."]),
  (n%"a closed square, an offset of the whole pattern", [width 2, dashes [5, 2] 7, closed large],
    1, [".######..##.", ".######..##.", ".##......##.", ".##......##.", ".##......##.", "............", "............", ".##......##.", ".####..####.", ".####..####."]),
  (n%"a closed square, a dash that ends at its start", [width 2, dashes [4, 4] 4, closed large],
    1, ["......####..", ".##...####..", ".##.........", ".##.........", ".##.........", ".........##.", ".........##.", ".........##.", "..####...##.", "..####......"]),
  (n%"a closed square, a dash that begins at its start", [width 2, dashes [4, 4], closed large],
    1, ["..####......", "..####...##.", ".........##.", ".........##.", ".........##.", ".##.........", ".##.........", ".##.........", ".##...####..", "......####.."]),
  (n%"a closed square, dots that end at its start, square", [width 2, squared, dashes [0, 8] 4, closed large],
    1, [".....##.....", ".....##.....", "............", "............", ".##......##.", ".##......##.", "............", "............", ".....##.....", ".....##....."]),
  (n%"a closed square, dots with one at its end only, square", [width 2, squared, dashes [0, 5] 3, closed large],
    1, ["...##...##..", "...##...##..", "............", "............", ".........##.", ".##......##.", ".##.........", "............", "...##...##..", "...##...##.."]),
  (n%"strokeRect", [width 2, rectangle 3 3 6 5],
    2, ["..########..", "..########..", "..##....##..", "..##....##..", "..##....##..", "..########..", "..########.."]),
  (n%"strokeRect, bevel", [width 2, join u%"bevel", rectangle 3 3 6 5],
    2, ["..+######+..", "..########..", "..##....##..", "..##....##..", "..##....##..", "..########..", "..+######+.."]),
  (n%"strokeRect without a width", [width 2, rectangle 5 3 0 6],
    3, ["....##......", "....##......", "....##......", "....##......", "....##......", "....##......"]),
  (n%"strokeRect without a width, square caps", [width 2, squared, rectangle 5 3 0 6],
    3, ["....##......", "....##......", "....##......", "....##......", "....##......", "....##......"]),
  (n%"strokeRect without a size, square caps", [width 2, squared, rectangle 5 3 0 0],
    0, []),
  (n%"strokeRect with dashes", [width 2, dashes [3, 2], rectangle 2 2 8 8],
    1, [".####..###..", ".####..###..", ".##.........", ".........##.", ".........##.", ".##......##.", ".##.........", ".##.........", "...###..###.", "...###..###."]),
  (n%"a rect without a height", [width 2, squared, closed [(3, 6), (9, 6), (9, 6), (3, 6)]],
    5, ["...######...", "...######..."]),
  (n%"a closed square, a gap that ends at its start", [width 2, dashes [5, 2, 3, 1] 7, closed large],
    1, ["..###.#####.", "..###.#####.", ".##.........", ".##.........", ".##......##.", ".##......##.", ".##......##.", "............", ".###..#####.", ".###..#####."]),
  (n%"two dots at one place, square", [width 2, squared, dashes [0, 0, 0, 5], opened [(2, 6), (10, 6)]],
    5, [".##...##....", ".##...##...."]),
  (n%"one point, closed", [width 4, round, closed [(6, 6)]],
    0, []),
]

/-- The cases with an edge that goes through pixels at a slant or bends: what Firefox read, two hexadecimal digits for each pixel. -/
def smoothed : List (Name × List Step × Nat × List String) := [
  (n%"a line, butt", [width 3, opened [(2, 6), (10, 6)]],
    4, ["....7f7f7f7f7f7f7f7f....", "....ffffffffffffffff....", "....ffffffffffffffff....", "....7f7f7f7f7f7f7f7f...."]),
  (n%"a line, round", [width 4, round, opened [(3, 6), (9, 6)]],
    4, ["..56d8ffffffffffffd856..", "..d8ffffffffffffffffd8..", "..d8ffffffffffffffffd8..", "..56d8ffffffffffffd856.."]),
  (n%"a corner, miter", [width 2, opened corner],
    1, ["..........2f2f..........", "........04d6cf04........", "........80ffff7f........", "......2ffcfafafa2d......", "....04d6ff7e7fffcf04....", "....81ffcf0404cfff7e....", "..2ffbfb2a....2afbfb2a..", "..8bff7e........7eff87..", "....4704........0445...."]),
  (n%"a corner beyond the limit", [width 2, set n%"miterLimit" (frac 3 2), opened corner],
    2, ["........047c7c04........", "........7fffff7f........", "......2dfafafafa2d......", "....04cfff7e7fffcf04....", "....7fffcf0404cfff7f....", "..2afbfb2a....2afbfb2a..", "..8aff7e........7eff88..", "....4704........0445...."]),
  (n%"a corner, round", [width 3, join u%"round", opened corner],
    1, ["..........5252..........", "........66ffff68........", "......1ef5fffff51e......", "......c3ffffffffc3......", "....68fffff5f5ffff68....", "..1ff3ffff696afffff31f..", "..c3ffffc3....c3ffffc3..", "0eb4fff71f....1ff7ffb40e", "....4d5d........5c4a...."]),
  (n%"a closed triangle", [width 2, closed corner],
    1, ["..........2f2f..........", "........04d6d604........", "........80ffff81........", "......2ffcfafafc30......", "....04d6ff7e7fffd604....", "....81ffcf0404cfff83....", "..2ffbfb2a....2afbfd2f..", "04d2ffffffffffffffffd506", "87ffffffffffffffffffff85"]),
  (n%"a skewed line", [opened corner, width 2, matrix (int 1) (int 0) (int 1) (int 1) (int 0) (int 0)],
    0, ["..........0a............", "........0cd91a..........", "........98ffba..........", "......40ffffff64........", "....09e0fffffff41a......", "....91fffffd9bffbe......", "..36feffff8901c3ff69....", "06dbffffdb06..1ff6f41f..", "1bbbfffd37......63e8c0..", "....476f............1809"]),
  (n%"strokeRect without a width, round joins", [width 2, join u%"round", rectangle 5 3 0 6],
    2, ["........bfbf............", "........ffff............", "........ffff............", "........ffff............", "........ffff............", "........ffff............", "........ffff............", "........bfbf............"]),
  (n%"dots with an offset, round", [width 2, round, dashes [0, 4] 1, opened [(2, 6), (10, 6)]],
    5, ["........bfbf....c1bf....", "........c0bb....c0bb...."]),
  (n%"a turn back, round", [width 3, join u%"round", opened [(2, 6), (9, 6), (5, 6)]],
    4, ["....8080808080808048....", "....ffffffffffffffff50..", "....ffffffffffffffff59..", "....80808080808080640a.."]),
]

/-! ## Radial gradients -/

/-- `Cone ( circles, matrix, stops )`: the sixth row of a canvas of 12 by 12 pixels with a gradient between two circles. -/
def cone (id : Name) (circles : List (List Rat)) (m : Option (List Rat)) (stops : List (Expr × Expr)) : Alg := alg id [] <| [
  .let_ 1 n%"context" (.call n%"NewContext" [int 12, int 12, yes]),
  .set 2 (.field (x n%"context") n%"current transformation matrix") (.call n%"Matrix2D" ((m.getD [1, 0, 0, 1, 0, 0]).map fun r => frac r.num r.den)),
  .let_ 3 n%"gradient" (.record n%"Record" [n%"kind", n%"circles", n%"stops"]
    [.lit (.enum n%"radial"), .list (circles.map fun circle => .list (circle.map fun r => frac r.num r.den)), .list []])] ++
  stops.map (fun (offset, color) => .perform 4 (.call n%"PlaceANewStop" [x n%"gradient", offset, color])) ++ [
  .let_ 6 n%"colors" (.list []),
  .forEach 7 n%"a" (.list ((List.range 12).map fun i => int (.ofNat i))) [
    .let_ 0x0701 n%"color" (.call n%"TheColorThatAGradientPaints" [.call n%"TheColorOfAGradientOnTheBitmap"
      [x n%"context", x n%"gradient", .prim .add [x n%"a", frac 1 2], frac 11 2]]),
    .act 0x0702 .append [.list (([0, 1, 2, 3] : List Int).map fun i => .prim .floor [.prim .add [.prim .mul [int 255, .index (x n%"color") (int i)], frac 1 2]]), x n%"colors"]],
  .return_ 8 (x n%"colors")]

/-- The circles, a matrix, the stops when they aren't red and blue, and the red of each pixel that Firefox and WebKit read; what isn't red there is blue, but for the last case. `none` is a pixel without a color. -/
def cones : List (Name × List (List Rat) × Option (List Rat) × List (Option Int)) := [
  (n%"one in the other, not in the middle", [[4, 5, 1], [6, 6, 5]], none, [0, 0x3f, 0xbd, 0xff, 0xff, 0xe7, 0xbf, 0x95, 0x6a, 0x3f, 0x14, 0].map some),
  (n%"side by side", [[3, 6, 1], [9, 6, 2]], none, [0xff, 0xff, 0xec, 0xb8, 0x84, 0x50, 0x1d, 0, 0, 0, 0, 0].map some),
  (n%"side by side, smaller to the right", [[3, 6, 3], [9, 6, 1]], none, [0xf0, 0xd1, 0xb1, 0x91, 0x72, 0x52, 0x33, 0x14, 0, 0, 0].map some ++ [none]),
  (n%"of one size", [[3, 6, 2], [9, 6, 2]], none, [0xff, 0xec, 0xc2, 0x97, 0x6d, 0x42, 0x18, 0, 0, 0, 0, 0].map some),
  (n%"touching inside", [[4, 6, 2], [6, 6, 4]], none, [none, none] ++ [0xff, 0xff, 0xff, 0xff, 0xdc, 0x9c, 0x5d, 0x1e, 0, 0].map some),
  (n%"from a point", [[1, 6, 0], [8, 6, 3]], none, [none, none] ++ [0xa8, 0x64, 0x23, 0, 0, 0, 0, 0, 0, 0].map some),
  (n%"without radii", [[2, 6, 0], [10, 6, 0]], none, List.replicate 12 none),
  (n%"the same circle", [[6, 6, 3], [6, 6, 3]], none, List.replicate 12 none),
  (n%"in the middle of a pixel", [[11/2, 11/2, 0], [11/2, 11/2, 5]], none, [0, 0x33, 0x66, 0x99, 0xcc, 0xff, 0xcc, 0x99, 0x66, 0x33, 0, 0].map some)]

/-! ## The run -/

/-- The texts with the cases. -/
def program (_ : Unit) : Machine.Program :=
  programWith ((exact ++ smoothed).map (fun (id, steps, _) => stroked id steps) ++ cones.map (fun (id, circles, m, _) => cone id circles m [(int 0, red), (int 1, blue)]))

/-- The alphas that rows of pictures stand for, each `digits` characters. -/
def alphas (above : Nat) (rows : List String) (digits : Nat) : List Int :=
  let one : List Char → Int
    | ['.'] => 0 | ['+'] => 128 | ['#'] => 255
    | cs => cs.foldl (fun n c => n * 16 + (if c = '.' then 0 else if c.isDigit then (c.toNat - 48 : Int) else c.toNat - 87)) 0
  let rec row : (fuel : Nat) → List Char → List Int
    | 0, _ => []
    | fuel + 1, cs => one (cs.take digits) :: row fuel (cs.drop digits)
  List.replicate (12 * above) 0 ++ (rows.map fun r => row 12 r.toList).flatten ++ List.replicate (12 * (12 - above - rows.length)) 0

/-- The most that an alpha of a stroke is away from those of a picture; nothing when it doesn't have 144 of them. -/
def furthest (program : Machine.Program) (id : Name) (expected : List Int) : Option Nat :=
  match gives program id [] with
  | .xs vs =>
    let own := vs.map fun | .n i => i | _ => -1000
    if own.length = 144 ∧ expected.length = 144 then some ((own.zip expected).foldl (fun m (a, b) => max m (a - b).natAbs) 0) else none
  | _ => none

/-- spec 065 FR9 (HTML §4.12.5.1.4): lines, joins, caps and dashes, open and closed, with offsets and under matrices, cover what three engines give to the last bit, where the edges go through whole and half
pixels only. A dot at the end of a line is there in none (`docs/spec-issues/canvas-dots-outside-of-a-line.md`). -/
def strokes_are_those_of_the_engines (_ : Unit) : Bool :=
  let program := program ()
  exact.all (fun (id, _, above, rows) => furthest program id (alphas above rows 1) == some 0) && exact.length == 50

/-- spec 065 FR9 (HTML §4.12.5.1.4): slanted lines and round ends too, whose edges each engine smooths in its own way: no pixel of these is further from Firefox's than a tenth of its color. -/
def smoothed_strokes_are_near (_ : Unit) : Bool :=
  let program := program ()
  smoothed.all (fun (id, _, above, rows) => (furthest program id (alphas above rows 2)).any (· ≤ 25)) && smoothed.length == 10

/-- Whether the pixels of a row have these reds, or one beside them, with the rest of a color blue. -/
def isRow : List V → List (Option Int) → Bool
  | [], [] => true
  | .xs [.n r, .n g, .n b, .n a] :: more, red :: reds => (match red with
    | none => r == 0 && b == 0 && a == 0
    | some red => (r - red).natAbs ≤ 1 && (b - (255 - red)).natAbs ≤ 1 && a == 255) && g == 0 && isRow more reds
  | _, _ => false

/-- spec 065 FR8 (HTML §4.12.5.1.10): a radial gradient has at each point the color of the largest circle parameter whose circle goes through it, and none where no circle does. -/
def radial_gradients_are_those_of_the_engines (_ : Unit) : Bool :=
  let program := program ()
  cones.all fun (id, _, _, reds) => match gives program id [] with
    | .xs row => isRow row reds
    | _ => false

/-- What the program answers for by its name, as those of `Run.DrawingTest`. -/
def all : List (String × (Unit → Bool)) :=
  [("strokes_are_those_of_the_engines", strokes_are_those_of_the_engines), ("smoothed_strokes_are_near", smoothed_strokes_are_near),
    ("radial_gradients_are_those_of_the_engines", radial_gradients_are_those_of_the_engines)]

end Run.StrokesTest
