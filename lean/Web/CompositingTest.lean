import Ecma.Gen.Es2026.Program
import Web.Gen.Compositing.R20240321.Program
import Web.Gen.Infra.R202607.Program
import Web.RealsRun

/-!
# Colors over colors, run

Every mode and every operator of Compositing and Blending 1 with eight pairs of colors, beside the bytes that Chromium 159.0.8154.112 gave for them on a canvas on Dec 31 2026
(`tests/profiles/svg/blending`). Firefox 162.0.2 gave the same, and WebKit 2413 too.
-/

namespace Web.CompositingTest

open Ecma Machine Notation Web.InfraTest

abbrev x (name : Name) : Expr := .var name
abbrev int (i : Int) : Expr := .lit (.math i 1)
abbrev item (e : Expr) (i : Int) : Expr := .index e (int i)

/-- `HowFar ( word, source, backdrop, read )`: the greatest difference between a color and the four bytes that an engine read, in 255ths of a premultiplied component: a canvas keeps such bytes, so with a
small alpha a color that is read is less exact. -/
def howFar : Alg :=
  let color (e : Expr) : Expr := .list [.prim .div [item e 0, int 255], .prim .div [item e 1, int 255], .prim .div [item e 2, int 255], .prim .div [item e 3, int 100]]
  let component (i : Int) : Expr := .prim .abs [.prim .sub [.prim .mul [.prim .mul [int 255, item (x n%"color") i], item (x n%"color") 3], .prim .mul [item (x n%"read") i, .prim .div [item (x n%"read") 3, int 255]]]]
  { id := n%"HowFar", clause := n%"case", params := [n%"word", n%"source", n%"backdrop", n%"read"].map ({ name := · }), body := .steps [
    .let_ 1 n%"color" (.call n%"CompositedBy" [x n%"word", color (x n%"source"), color (x n%"backdrop")]),
    .let_ 2 n%"alpha" (.prim .abs [.prim .sub [.prim .mul [int 255, item (x n%"color") 3], item (x n%"read") 3]]),
    .return_ 3 (.prim .floor [.prim .mul [int 100, .prim .max [x n%"alpha", component 0, component 1, component 2]]])] }

def program : Machine.Program :=
  let es := Ecma.Gen.Es2026.program
  lower { es with
    algs := .ofEntries ((n%"HowFar", howFar) :: RealsRun.ofTheHost.map (fun a => (a.id, a)) ++ Gen.Compositing.R20240321.program.algs.toList ++ Gen.Infra.R202607.program.algs.toList)
    schemas := .leaf, fills := [], sdos := .leaf, earlyErrors := .leaf, productions := .leaf }
    { parse := fun _ _ _ _ => .error .limit }

def gives (id : Name) (args : List V) : V :=
  match createAgent program M 0 none M.empty with
  | (agent, σ) => match makeAll args σ with
    | (vs, σ) => match activate program id vs σ with
      | .error why => .stops why
      | .ok (frame, σ) => match Machine.run 100000 program RealsRun.host ⟨[frame], [], agent, σ, ({} : Web.State M), 0⟩ [] with
        | .done v c _ => show_ c.store 8 v
        | .stop why _ _ => .stops why
        | _ => .goesOn

/-- What Chromium read: a backdrop and a source, each with its alpha in hundredths, and the bytes for each word of `globalCompositeOperation`. -/
def read : List ((Int × Int × Int × Int) × (Int × Int × Int × Int) × List (Utf16 × Int × Int × Int × Int)) := [
  ((0, 0, 0, 0), (60, 160, 220, 50), [(u%"multiply", 60, 159, 219, 128), (u%"screen", 60, 159, 219, 128), (u%"overlay", 60, 159, 219, 128), (u%"darken", 60, 159, 219, 128), (u%"lighten", 60, 159, 219, 128), (u%"color-dodge", 60, 159, 219, 128), (u%"color-burn", 60, 159, 219, 128), (u%"hard-light", 60, 159, 219, 128), (u%"soft-light", 60, 159, 219, 128), (u%"difference", 60, 159, 219, 128), (u%"exclusion", 60, 159, 219, 128), (u%"hue", 60, 159, 219, 128), (u%"saturation", 60, 159, 219, 128), (u%"color", 60, 159, 219, 128), (u%"luminosity", 60, 159, 219, 128), (u%"clear", 0, 0, 0, 0), (u%"copy", 60, 159, 219, 128), (u%"source-over", 60, 159, 219, 128), (u%"destination-over", 60, 159, 219, 128), (u%"source-in", 0, 0, 0, 0), (u%"destination-in", 0, 0, 0, 0), (u%"source-out", 60, 159, 219, 128), (u%"destination-out", 0, 0, 0, 0), (u%"source-atop", 0, 0, 0, 0), (u%"destination-atop", 60, 159, 219, 128), (u%"xor", 60, 159, 219, 128), (u%"lighter", 60, 159, 219, 128)]),
  ((0, 0, 0, 100), (255, 255, 255, 100), [(u%"multiply", 0, 0, 0, 255), (u%"screen", 255, 255, 255, 255), (u%"overlay", 0, 0, 0, 255), (u%"darken", 0, 0, 0, 255), (u%"lighten", 255, 255, 255, 255), (u%"color-dodge", 0, 0, 0, 255), (u%"color-burn", 0, 0, 0, 255), (u%"hard-light", 255, 255, 255, 255), (u%"soft-light", 0, 0, 0, 255), (u%"difference", 255, 255, 255, 255), (u%"exclusion", 255, 255, 255, 255), (u%"hue", 0, 0, 0, 255), (u%"saturation", 0, 0, 0, 255), (u%"color", 0, 0, 0, 255), (u%"luminosity", 255, 255, 255, 255), (u%"clear", 0, 0, 0, 0), (u%"copy", 255, 255, 255, 255), (u%"source-over", 255, 255, 255, 255), (u%"destination-over", 0, 0, 0, 255), (u%"source-in", 255, 255, 255, 255), (u%"destination-in", 0, 0, 0, 255), (u%"source-out", 0, 0, 0, 0), (u%"destination-out", 0, 0, 0, 0), (u%"source-atop", 255, 255, 255, 255), (u%"destination-atop", 0, 0, 0, 255), (u%"xor", 0, 0, 0, 0), (u%"lighter", 255, 255, 255, 255)]),
  ((128, 128, 128, 100), (200, 40, 40, 100), [(u%"multiply", 100, 20, 20, 255), (u%"screen", 228, 148, 148, 255), (u%"overlay", 200, 41, 41, 255), (u%"darken", 128, 40, 40, 255), (u%"lighten", 200, 128, 128, 255), (u%"color-dodge", 255, 152, 152, 255), (u%"color-burn", 93, 0, 0, 255), (u%"hard-light", 200, 40, 40, 255), (u%"soft-light", 158, 84, 84, 255), (u%"difference", 72, 88, 88, 255), (u%"exclusion", 127, 128, 128, 255), (u%"hue", 128, 128, 128, 255), (u%"saturation", 128, 128, 128, 255), (u%"color", 240, 80, 80, 255), (u%"luminosity", 88, 88, 88, 255), (u%"clear", 0, 0, 0, 0), (u%"copy", 200, 40, 40, 255), (u%"source-over", 200, 40, 40, 255), (u%"destination-over", 128, 128, 128, 255), (u%"source-in", 200, 40, 40, 255), (u%"destination-in", 128, 128, 128, 255), (u%"source-out", 0, 0, 0, 0), (u%"destination-out", 0, 0, 0, 0), (u%"source-atop", 200, 40, 40, 255), (u%"destination-atop", 128, 128, 128, 255), (u%"xor", 0, 0, 0, 0), (u%"lighter", 255, 168, 168, 255)]),
  ((200, 100, 50, 100), (60, 160, 220, 100), [(u%"multiply", 47, 63, 43, 255), (u%"screen", 213, 197, 227, 255), (u%"overlay", 171, 125, 86, 255), (u%"darken", 60, 100, 50, 255), (u%"lighten", 200, 160, 220, 255), (u%"color-dodge", 255, 255, 255, 255), (u%"color-burn", 21, 8, 17, 255), (u%"hard-light", 94, 140, 199, 255), (u%"soft-light", 177, 115, 96, 255), (u%"difference", 140, 60, 170, 255), (u%"exclusion", 166, 135, 184, 255), (u%"hue", 53, 146, 203, 255), (u%"saturation", 205, 98, 45, 255), (u%"color", 48, 148, 208, 255), (u%"luminosity", 212, 112, 62, 255), (u%"clear", 0, 0, 0, 0), (u%"copy", 60, 160, 220, 255), (u%"source-over", 60, 160, 220, 255), (u%"destination-over", 200, 100, 50, 255), (u%"source-in", 60, 160, 220, 255), (u%"destination-in", 200, 100, 50, 255), (u%"source-out", 0, 0, 0, 0), (u%"destination-out", 0, 0, 0, 0), (u%"source-atop", 60, 160, 220, 255), (u%"destination-atop", 200, 100, 50, 255), (u%"xor", 0, 0, 0, 0), (u%"lighter", 255, 255, 255, 255)]),
  ((200, 100, 50, 100), (60, 160, 220, 50), [(u%"multiply", 123, 81, 46, 255), (u%"screen", 206, 149, 138, 255), (u%"overlay", 185, 113, 68, 255), (u%"darken", 130, 100, 50, 255), (u%"lighten", 200, 130, 135, 255), (u%"color-dodge", 228, 178, 153, 255), (u%"color-burn", 110, 53, 33, 255), (u%"hard-light", 147, 119, 124, 255), (u%"soft-light", 188, 107, 73, 255), (u%"difference", 170, 80, 110, 255), (u%"exclusion", 183, 117, 117, 255), (u%"hue", 126, 123, 127, 255), (u%"saturation", 202, 99, 48, 255), (u%"color", 124, 124, 129, 255), (u%"luminosity", 206, 106, 56, 255), (u%"clear", 0, 0, 0, 0), (u%"copy", 60, 159, 219, 128), (u%"source-over", 130, 130, 135, 255), (u%"destination-over", 200, 100, 50, 255), (u%"source-in", 60, 159, 219, 128), (u%"destination-in", 199, 100, 50, 128), (u%"source-out", 0, 0, 0, 0), (u%"destination-out", 201, 100, 50, 127), (u%"source-atop", 130, 130, 135, 255), (u%"destination-atop", 199, 100, 50, 128), (u%"xor", 201, 100, 50, 127), (u%"lighter", 230, 180, 160, 255)]),
  ((200, 100, 50, 50), (60, 160, 220, 50), [(u%"multiply", 102, 106, 104, 192), (u%"screen", 157, 151, 165, 192), (u%"overlay", 142, 128, 118, 192), (u%"darken", 106, 120, 106, 192), (u%"lighten", 153, 139, 162, 192), (u%"color-dodge", 171, 171, 174, 192), (u%"color-burn", 92, 88, 94, 192), (u%"hard-light", 117, 133, 155, 192), (u%"soft-light", 145, 125, 121, 192), (u%"difference", 133, 106, 146, 192), (u%"exclusion", 141, 131, 150, 192), (u%"hue", 104, 134, 157, 192), (u%"saturation", 154, 118, 105, 192), (u%"color", 102, 135, 159, 192), (u%"luminosity", 157, 124, 110, 192), (u%"clear", 0, 0, 0, 0), (u%"copy", 60, 159, 219, 128), (u%"source-over", 106, 139, 162, 192), (u%"destination-over", 153, 120, 106, 192), (u%"source-in", 60, 159, 219, 64), (u%"destination-in", 199, 100, 52, 64), (u%"source-out", 60, 159, 219, 64), (u%"destination-out", 199, 100, 48, 64), (u%"source-atop", 129, 129, 135, 128), (u%"destination-atop", 129, 129, 135, 128), (u%"xor", 131, 131, 135, 127), (u%"lighter", 130, 130, 135, 255)]),
  ((255, 255, 255, 100), (0, 0, 0, 100), [(u%"multiply", 0, 0, 0, 255), (u%"screen", 255, 255, 255, 255), (u%"overlay", 255, 255, 255, 255), (u%"darken", 0, 0, 0, 255), (u%"lighten", 255, 255, 255, 255), (u%"color-dodge", 255, 255, 255, 255), (u%"color-burn", 255, 255, 255, 255), (u%"hard-light", 0, 0, 0, 255), (u%"soft-light", 255, 255, 255, 255), (u%"difference", 255, 255, 255, 255), (u%"exclusion", 255, 255, 255, 255), (u%"hue", 255, 255, 255, 255), (u%"saturation", 255, 255, 255, 255), (u%"color", 255, 255, 255, 255), (u%"luminosity", 0, 0, 0, 255), (u%"clear", 0, 0, 0, 0), (u%"copy", 0, 0, 0, 255), (u%"source-over", 0, 0, 0, 255), (u%"destination-over", 255, 255, 255, 255), (u%"source-in", 0, 0, 0, 255), (u%"destination-in", 255, 255, 255, 255), (u%"source-out", 0, 0, 0, 0), (u%"destination-out", 0, 0, 0, 0), (u%"source-atop", 0, 0, 0, 255), (u%"destination-atop", 255, 255, 255, 255), (u%"xor", 0, 0, 0, 0), (u%"lighter", 255, 255, 255, 255)]),
  ((40, 60, 20, 100), (100, 30, 90, 100), [(u%"multiply", 16, 7, 7, 255), (u%"screen", 124, 83, 103, 255), (u%"overlay", 31, 14, 14, 255), (u%"darken", 40, 30, 20, 255), (u%"lighten", 100, 60, 90, 255), (u%"color-dodge", 66, 68, 31, 255), (u%"color-burn", 0, 0, 0, 255), (u%"hard-light", 31, 14, 14, 255), (u%"soft-light", 33, 25, 15, 255), (u%"difference", 60, 30, 70, 255), (u%"exclusion", 109, 76, 96, 255), (u%"hue", 74, 34, 68, 255), (u%"saturation", 34, 67, 0, 255), (u%"color", 92, 22, 82, 255), (u%"luminosity", 48, 68, 28, 255), (u%"clear", 0, 0, 0, 0), (u%"copy", 100, 30, 90, 255), (u%"source-over", 100, 30, 90, 255), (u%"destination-over", 40, 60, 20, 255), (u%"source-in", 100, 30, 90, 255), (u%"destination-in", 40, 60, 20, 255), (u%"source-out", 0, 0, 0, 0), (u%"destination-out", 0, 0, 0, 0), (u%"source-atop", 100, 30, 90, 255), (u%"destination-atop", 40, 60, 20, 255), (u%"xor", 0, 0, 0, 0), (u%"lighter", 140, 90, 110, 255)])
]

def row (c : Int × Int × Int × Int) : V := .xs [.n c.1, .n c.2.1, .n c.2.2.1, .n c.2.2.2]

/-- What each case gives: how far its color is from the engine's, in hundredths of a byte, or nothing when the run stops. -/
def distances : List (Utf16 × Option Int) :=
  read.flatMap fun (backdrop, source, cases) => cases.map fun one => (one.1,
    match gives n%"HowFar" [.s one.1, row source, row backdrop, row one.2] with
    | .n hundredths => some hundredths
    | _ => none)

/-- spec 065 FR11 (Compositing and Blending 1, §9.1, §10): 216 cases of all operators and modes give the colors of three engines, none of them further away than a byte and a tenth. The root that
`soft-light` asks for is the host's (`Web.RealsRun`). -/
def blending_and_compositing_are_those_of_the_engines : Bool :=
  distances.all (fun (_, far) => far.any (· ≤ 110)) && distances.length == 216

#guard blending_and_compositing_are_those_of_the_engines

end Web.CompositingTest
