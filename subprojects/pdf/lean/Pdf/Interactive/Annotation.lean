import Pdf.FileSpecification
import Pdf.Interactive.View

/-!
# Annotations (ISO 32000-2, 12.5)

What lies on a page beside its content: links, notes, drawings and the fields of a form. Each has a rectangle and says how it looks, or what
that can be made from.

Told to whoever writes files: 12.5.2, 0x023a02f8; 12.5.3, 0x16fef818; 12.5.6.2: 0x129771cf, 0x229bf0fd; 12.5.6.4 to 12.5.6.18: 0xf1550bd2,
0xd4e74930; tables 166 to 195: 0xe0af72da, 0x3f608a70, 0x33202d75, 0x86e33802, 0x547dd66f, 0xe9407071, 0x5dbb30c9, 0xc8507e09, 0x8bce187a.
-/

namespace Pdf

open Raster (Point Transform)

/-- An annotation of a page, by its object if it is one. -/
structure Annotation where
  identifier : Option (Nat × Nat)
  /-- Its type (table 171), and then all of its entries. -/
  type : String
  entries : Dictionary
  area : Rectangle

/-- The flags of an annotation, by their places from 1 on (12.5.3, 0xadf77240; table 167). -/
inductive AnnotationFlag where
  | invisible | hidden | print | noZoom | noRotate | noView | readOnly | locked | toggleNoView | lockedContents
deriving Repr, DecidableEq

namespace Annotation

def get (annotation : Annotation) (place : Place) (entry : Entry) : Option Object := Gen.Annotation.get place annotation.entries entry

def has (annotation : Annotation) (place : Place) (flag : AnnotationFlag) : Bool :=
  let isSet (name : String) : Bool := Flag.isSet Gen.annotationFlags name (((annotation.get place Gen.Annotation.F).bind Object.flags?).getD 0)
  match flag with
  | .invisible => isSet "Invisible"
  | .hidden => isSet "Hidden"
  | .print => isSet "Print"
  -- 12.5.6.4, 0x05cd51f1
  | .noZoom => isSet "NoZoom" || annotation.type == "Text"
  | .noRotate => isSet "NoRotate" || annotation.type == "Text"
  | .noView => isSet "NoView"
  -- Table 167, 0x744f9117
  | .readOnly => isSet "ReadOnly" && annotation.type != "Widget"
  | .locked => isSet "Locked"
  | .toggleNoView => isSet "ToggleNoView"
  | .lockedContents => isSet "LockedContents"

/-- The name of an annotation, which no other one of its page has (table 166, 0x6edafad9). -/
def uniqueName? (annotation : Annotation) (place : Place) : Option ByteArray := match annotation.get place Gen.Annotation.NM with
  | some (.string name) => some name
  | _ => none

/-- The annotations of a page (table 31, 0x14494498), in the order in which they lie on it. -/
def _root_.Pdf.Page.annotations (page : Page) (file : File) : List Annotation :=
  let place := page.place file
  match page.get file Gen.Page.Annots with
  | some (.array items) => items.filterMap fun item => do
    let entries := (place.follow item).entries
    let area ← (place.find? entries "Rect").bind place.rectangle?
    return { identifier := place.identifier? item, type := nameIn ((place.find? entries "Subtype").map place.follow), entries, area }
  | _ => []

/-- The types that the text has (table 171; 12.5.1: 0x3fa8f15b, 0xce53ddbc). -/
def isKnown (annotation : Annotation) : Bool := Gen.annotationTypes.any (·.name == annotation.type)

def isMarkup (annotation : Annotation) : Bool := Gen.annotationTypes.any fun one => one.name == annotation.type && one.isMarkup

/-! ## Whether it is there -/

/-- Whether an annotation is seen (table 167, 0xa9c9cc09; table 166: 0xcf467923, 0xb2fb63d1; 12.5.6.14, 0xc33aa30b):
on a screen or on paper, by its flags, and by the optional content that it belongs to. One with the flag `ReadOnly` answers a user like any
other, as in both viewers, though it should not (table 167: 0xbdbaadef, 0xe7406e3f; `docs/spec-issues/pdf-flags-that-lock-annotations.md`).
Only one with the flag `Print` is printed, as in both viewers, also one without any appearance, where the flag should say nothing
(`docs/spec-issues/pdf-print-without-an-appearance.md`). Chromium's viewer doesn't ask for `Invisible`. -/
def isShown (annotation : Annotation) (place : Place) (isPrinting : Bool) (hasAppearance : Bool) (isOn : Bool) (profile : Profile := .standard) : Bool :=
  let has := annotation.has place
  !has .hidden && !(has .invisible && !annotation.isKnown && hasAppearance && profile != .chromium) && annotation.type != "Popup"
    && (if isPrinting then has .print else !has .noView) && isOn

/-- What a user changes of an annotation: whether it is there, where it is and how it looks, or what it says. -/
inductive Change where
  | annotation
  | contents
deriving Repr, DecidableEq

/-- Whether a user can change something of an annotation that is no field (table 167): with `Locked` all but its contents stays as it is
(0x5ff4f6d9, 0xcf3c136a), and with `LockedContents` these (0x730e5873, 0xcfcc2dbc). Firefox's viewer, in which a user can do both, looks at
the two flags together: one that has both of them can't be changed, and any other can. Chromium's viewer changes none. What a user gives a
field is another matter (`Session.filled?`, `docs/spec-issues/pdf-flags-that-lock-annotations.md`). -/
def canChange (annotation : Annotation) (place : Place) (profile : Profile) (change : Change) : Bool :=
  let has := annotation.has place
  match profile, change with
  | .chromium, _ => false
  | .firefox, _ => !(has .locked && has .lockedContents)
  | .standard, .annotation => !has .locked
  | .standard, .contents => !has .lockedContents

/-- The entries of an annotation at another place, so far to the right and up: all that are points of the page go with its rectangle (tables 166,
176 to 185). Its appearance does so by itself, for it is made to fit the rectangle (12.5.5). -/
def moved (annotation : Annotation) (place : Place) (dx dy : Rat) : Dictionary :=
  let shifted (items : List Object) : List Object := items.mapIdx fun i item => match (place.follow item).number? with
    | some n => .real (n + if i % 2 = 0 then dx else dy)
    | none => item
  annotation.entries.map fun (key, object) =>
    if !["Rect", "QuadPoints", "L", "CL", "Vertices", "InkList", "Path"].contains key then (key, object)
    else match place.follow object with
      | .array items => (key, .array ((shifted items).map fun item => match place.follow item with
        | .array points => .array (shifted points)
        | _ => item))
      | _ => (key, object)

/-! ## Its appearance (12.5.5) -/

/-- What a user does with an annotation (0x21bcdf02, 0x64b58647, 0x367a0f39). -/
inductive Touch where
  | normal
  | rollover
  | down
deriving Repr, DecidableEq

/-- The appearance of an annotation, a form (0xdb004d8f, 0x6928a7ea, 0x01783c11, 0xd4d9e89b; table 166, 0xe4721294): the one for what a user
does, or else the normal one, and among several that of its state. For a state that has none nothing is shown (0xb1751760). That of a screen
is what is printed, and what is seen while nothing plays there (12.5.6.18, 0x5add3892). -/
def appearance? (annotation : Annotation) (place : Place) (touch : Touch) : Option (Dictionary × ByteArray) := do
  let all := (← annotation.get place Gen.Annotation.AP).entries
  let get := Gen.Appearance.get place all
  let own := match touch with
    | .normal => get Gen.Appearance.N
    | .rollover => get Gen.Appearance.R
    | .down => get Gen.Appearance.D
  match own <|> get Gen.Appearance.N with
  | some (.stream entries data) => return (entries, data)
  | some (.dictionary states) =>
    let state := nameIn (annotation.get place Gen.Annotation.AS)
    match place.follow (← place.find? states state) with
    | .stream entries data => return (entries, data)
    | _ => none
  | _ => none

/-- The appearances that a document has by names, for whoever uses one several times (12.5.5, 0xdb1e6ad2; table 32, 0xa8443a59): what a
program that makes such files has there to take. An annotation has its own, which can be the same object. -/
def _root_.Pdf.File.namedAppearances (file : File) : Except Fault (List (ByteArray × Object)) := do
  return (← file.namesOf "AP").filter fun (_, object) => file.place.follow object matches .stream ..

/-- The least upright rectangle around a rectangle that is turned (step 1, 0x719b931d). -/
def turned (box : Rectangle) (matrix : Transform) : Option Rectangle := Rectangle.around (box.corners.map matrix.apply)

/-- `A` (step 2, 0x58f72e32): it moves and stretches one rectangle onto another one. One without a width or a height is only moved. -/
def fitting (inner outer : Rectangle) : Transform :=
  let sx := if inner.width = 0 then 1 else outer.width / inner.width
  let sy := if inner.height = 0 then 1 else outer.height / inner.height
  ⟨sx, 0, 0, sy, outer.left - sx * inner.left, outer.bottom - sy * inner.bottom⟩

/-- spec 070 FR16: its corners are where they have to be. -/
theorem fitting_corners (inner outer : Rectangle) (w : inner.width ≠ 0) (h : inner.height ≠ 0) :
    (fitting inner outer).apply ⟨inner.left, inner.bottom⟩ = ⟨outer.left, outer.bottom⟩
        ∧ (fitting inner outer).apply ⟨inner.right, inner.top⟩ = ⟨outer.right, outer.top⟩ := by
  have x : outer.width / inner.width * inner.right - outer.width / inner.width * inner.left = outer.width := by
    have := Rat.div_mul_cancel (a := outer.width) w
    have e : inner.width = inner.right - inner.left := rfl
    grind
  have y : outer.height / inner.height * inner.top - outer.height / inner.height * inner.bottom = outer.height := by
    have := Rat.div_mul_cancel (a := outer.height) h
    have e : inner.height = inner.top - inner.bottom := rfl
    grind
  simp only [fitting, w, h, ite_false, Transform.apply, Point.mk.injEq]
  unfold Rectangle.width at x ⊢
  unfold Rectangle.height at y ⊢
  refine ⟨⟨by grind, by grind⟩, ⟨by grind, by grind⟩⟩

/-- `AA`, from the space of an appearance to default user space (step 3, 0x6a755b77, 0x68d05dba; 0x53bdf802). -/
def appearanceMatrix? (matrix : Transform) (box area : Rectangle) : Option Transform :=
  (turned box matrix).map fun around => Matrix.concatenated matrix (fitting around area)

/-- What an annotation that stays as large or as upright as it is puts between its place and the page (12.5.3: 0x1e651aae, 0x7d415b79,
0x4dddaa6f, 0x614d1a80; table 167: 0x9e452e6f, 0xa1df861c): its upper left corner stays where it is, and around it the page is made smaller
by its size on the screen, and turned back. -/
def unscaled (annotation : Annotation) (place : Place) (quarters : Nat) (zoom : Rat) : Transform :=
  let (x, y) := (annotation.area.left, annotation.area.top)
  let scale := if annotation.has place .noZoom && zoom ≠ 0 then 1 / zoom else 1
  let turn : Transform := if annotation.has place .noRotate then match quarters with
      | 1 => ⟨0, 1, -1, 0, 0, 0⟩
      | 2 => ⟨-1, 0, 0, -1, 0, 0⟩
      | 3 => ⟨0, -1, 1, 0, 0, 0⟩
      | _ => {}
    else {}
  Matrix.concatenated (Matrix.concatenated (Matrix.translation (-x) (-y)) (Matrix.concatenated (Matrix.scaling scale scale) turn))
      (Matrix.translation x y)

/-- spec 070 FR16: the upper left corner stays where it is, however the page is turned and however large it is (Figure 78). -/
theorem corner_stays (annotation : Annotation) (place : Place) (quarters : Nat) (zoom : Rat) :
    (annotation.unscaled place quarters zoom).apply ⟨annotation.area.left, annotation.area.top⟩
        = ⟨annotation.area.left, annotation.area.top⟩ := by
  simp only [unscaled, Matrix.apply_concatenated]
  have moved : (Matrix.translation (-annotation.area.left) (-annotation.area.top)).apply ⟨annotation.area.left, annotation.area.top⟩
      = ⟨0, 0⟩ := by
    simp only [Matrix.translation, Transform.apply, Point.mk.injEq]
    constructor <;> grind
  have still (t : Transform) (e : t.e = 0) (f : t.f = 0) : t.apply ⟨0, 0⟩ = ⟨0, 0⟩ := by
    simp only [Transform.apply, e, f, Point.mk.injEq]
    constructor <;> grind
  rw [moved, still (Matrix.scaling _ _) rfl rfl, still]
  · simp only [Matrix.translation, Transform.apply, Point.mk.injEq]
    constructor <;> grind
  · split <;> (try split) <;> rfl
  · split <;> (try split) <;> rfl

/-! ## A watermark of a fixed size (12.5.6.22) -/

/-- The place of a watermark by its `FixedPrint` on a medium of some width and height (0x63931709, 0x35bded02, 0x8591671e, 0x5fe7819f,
0x31c118c6, 0xac19e230, 0x95792509; tables 193 and 194: 0x0b087e63, 0x03b45ab8, 0xda0e6d86): its rectangle at the origin, turned by the
matrix, moved by parts of the medium, and as large as it is there: `toPaper` leads from the page to the medium, and what it does is undone.
On a screen the medium is the media box (0x797e3f39), and for a page on several sheets, or several on one, each sheet or part of it is one
(0x2e01fcbe, 0x21ec8688, 0x0071dd4e). -/
def fixedArea? (annotation : Annotation) (place : Place) (width height : Rat) (toPaper : Transform) : Option (Transform × Rectangle) := do
  let print := (← Gen.WatermarkAnnotation.get place annotation.entries Gen.WatermarkAnnotation.FixedPrint).entries
  let get := Gen.FixedPrint.get place print
  let own := ((get Gen.FixedPrint.Matrix).bind place.matrix?).getD {}
  let part (entry : Entry) : Rat := ((get entry).bind Object.number?).getD 0
  let atOrigin : Rectangle := ⟨0, 0, annotation.area.width, annotation.area.height⟩
  let around ← turned atOrigin own
  let moved : Rectangle := ⟨around.left + part Gen.FixedPrint.H * width, around.bottom + part Gen.FixedPrint.V * height,
      around.right + part Gen.FixedPrint.H * width, around.top + part Gen.FixedPrint.V * height⟩
  return (← Matrix.inverse? toPaper, moved)

/-! ## Painting it -/

/-- The marks of an annotation with an appearance, in a group of its own (12.5.5: 0x7010c06e, 0x833a5dd4), on all that is there. How it looks is
what the appearance says and nothing else (12.5.2, 0x683faf5f; table 166: 0x422d3aea, 0x1b319500). So its `ca` and `CA` don't count, though
12.5.5 asks for them (0xbd56c357), and neither does its `BM` (table 166: 0x4adcd353, 0x9cc03130, 0xa865de66), which no viewer knows
(`docs/spec-issues/pdf-opacity-beside-an-appearance.md`). -/
def marks (context : Context) (state : GraphicsState) (between : Transform) (form : Dictionary × ByteArray) (area : Rectangle)
    (budget : Nat) : Except Stop (List Mark × Nat) := do
  let place := context.place
  let get := Gen.FormXObject.get place form.1
  let some box := (get Gen.FormXObject.BBox).bind place.rectangle? | throw (.wrong ⟨0, .form⟩)
  let some matrix := (get Gen.FormXObject.Matrix).bind place.matrix? | throw (.wrong ⟨0, .form⟩)
  let some around := turned box matrix | throw (.wrong ⟨0, .form⟩)
  -- The matrix of the form itself is concatenated when it is painted.
  let own := (state.concatenated between).concatenated (fitting around area)
  let (machine, left) ← Machine.paintForm context context.limits.depth budget { state := own } form.1 form.2
  match machine.marks with
  | [.group ..] => return (machine.marks, left)
  | marks => return ([.group false false none marks.reverse { clip := state.clip }], left)

/-! ## An appearance for one that has none -/

/-- The color of an array with as many numbers as its space has components (table 166, 0x35b0ac05; tables 178, 180 and 192: 0xa8520483,
0x82949b3c, 0x117d7a1e, 0xf987f843, 0xd44eac90, 0x9b12a0c3, 0x30d32e1a), or none for an empty one. -/
def color? (place : Place) (object : Option Object) : Option Color := do
  let numbers ← Function.numbers? place (← object)
  match numbers.length with
  | 1 => some { space := .gray, values := ColorSpace.gray.nearest numbers }
  | 3 => some { space := .rgb, values := ColorSpace.rgb.nearest numbers }
  | 4 => some { space := .cmyk, values := ColorSpace.cmyk.nearest numbers }
  | _ => none

/-- The border of an annotation (12.5.4: 0x444cd27e, 0x85bf27ab, 0x39b15f10; table 168: 0x49f9ddeb, 0x4979d34b, 0x3dc01925; table 166:
0x3ead043e, 0x5aae55f4, 0xb5b71565, 0x53e15149, 0x4042ff74; tables 176 to 191: 0x84bc1047, 0x60969d7f, 0x3d955132, 0xb43bc1d7,
0xb103d2f5). -/
structure Border where
  width : Rat := 1
  /-- `S`, `D`, `B`, `I` or `U`. -/
  style : String := "S"
  dashes : List Rat := []
  /-- The radii of its corners across and up. -/
  corners : Rat × Rat := (0, 0)
  /-- How strongly it looks like a cloud (table 169: 0x867985ac, 0x399127ec, 0xe8ed5463; table 181, 0x96a6fa1b), or nothing. -/
  cloud : Option Rat := none
deriving Repr, DecidableEq, Inhabited

def border (annotation : Annotation) (place : Place) : Border :=
  let numbers (object : Option Object) := (object.bind (Function.numbers? place)).getD []
  let effect := (((place.find? annotation.entries "BE").map place.follow).map Object.entries).getD []
  let cloud := if nameIn (Gen.BorderEffect.get place effect Gen.BorderEffect.S) == "C" then
    some (((Gen.BorderEffect.get place effect Gen.BorderEffect.I).bind Object.number?).getD 0) else none
  match (place.find? annotation.entries "BS").map place.follow with
  | some (.dictionary own) =>
    let get := Gen.BorderStyle.get place own
    let style := nameIn (get Gen.BorderStyle.S) "S"
    let style := if ["S", "D", "B", "I", "U"].contains style then style else "S"
    { width := ((get Gen.BorderStyle.W).bind Object.number?).getD 1, style
      dashes := if style == "D" then numbers (get Gen.BorderStyle.D) else [], cloud }
  | _ => match annotation.get place Gen.Annotation.Border with
    | some (.array (h :: v :: w :: rest)) =>
      let number (object : Object) := ((place.follow object).number?).getD 0
      let dashes := (rest.head?.bind (Function.numbers? place)).getD []
      { width := number w, corners := (number h, number v), dashes, style := if dashes.isEmpty then "S" else "D", cloud }
    | _ => { cloud }

/-- An ellipse in a rectangle, as four curves: each is the usual one for a quarter of a circle, which is at most a thousandth of the radius
beside it. -/
def ellipse (r : Rectangle) (t : Transform) : Raster.Path :=
  let k : Rat := 2761423749 / 5000000000
  let (cx, cy, rx, ry) := ((r.left + r.right) / 2, (r.bottom + r.top) / 2, r.width / 2, r.height / 2)
  let p (x y : Rat) : Point := t.apply ⟨cx + x * rx, cy + y * ry⟩
  let start := p 1 0
  [{ start, segments := [.cubic (p 1 k) (p k 1) (p 0 1), .cubic (p (-k) 1) (p (-1) k) (p (-1) 0),
      .cubic (p (-1) (-k)) (p (-k) (-1)) (p 0 (-1)), .cubic (p k (-1)) (p 1 (-k)) start], closed := true }]

/-- Lines through some points. -/
def polyline (points : List Point) (t : Transform) (isClosed : Bool) : Raster.Path := match points with
  | [] => []
  | first :: rest => [{ start := t.apply first, segments := rest.map fun p => .line (t.apply p), closed := isClosed }]

/-- A rectangle whose corners are quarters of an ellipse with these radii, and square where one of them is 0 (table 166: 0x3ead043e,
0x29a97590). -/
def rounded (r : Rectangle) (corners : Rat × Rat) : Raster.Path :=
  let (h, v) := (min corners.1 (r.width / 2), min corners.2 (r.height / 2))
  if h ≤ 0 || v ≤ 0 then polyline r.corners {} true
  else
    -- What is left of a radius at the control points of a quarter of a circle.
    let k : Rat := 1 - 2761423749 / 5000000000
    let corner (x y : Rat) (dx dy : Rat) (dx' dy' : Rat) : List Raster.Segment :=
      [.line ⟨x + h * dx, y + v * dy⟩,
        .cubic ⟨x + k * h * dx, y + k * v * dy⟩ ⟨x + k * h * dx', y + k * v * dy'⟩ ⟨x + h * dx', y + v * dy'⟩]
    [{ start := ⟨r.left + h, r.bottom⟩, closed := true
       segments := corner r.right r.bottom (-1) 0 0 1 ++ corner r.right r.top 0 (-1) (-1) 0 ++ corner r.left r.top 1 0 0 (-1)
        ++ corner r.left r.bottom 0 1 1 0 }]

/-- How far it is from one point to another, to a thousandth. -/
def distance (p q : Point) : Rat :=
  ((Function.root ((q.x - p.x) * (q.x - p.x) + (q.y - p.y) * (q.y - p.y)) * 1024 + 1 / 2).floor : Rat) / 1024

/-- An outline that looks like a cloud (table 169, 0x867985ac): arcs that bend outwards, one beside the other. How large they are for which
intensity is a choice of ours, eight units from one end to the other for each 1 (`docs/open-points.md`). -/
def clouded (intensity : Rat) (path : Raster.Path) : Raster.Path :=
  if intensity ≤ 0 then path
  else path.map fun contour =>
    let pieces := Raster.Path.pieces [contour]
    -- Twice the area: above 0 where the inside is on the left.
    let area := (pieces.flatMap cut).foldl (fun sum edge => sum + (edge.a.x * edge.b.y - edge.b.x * edge.a.y)) 0
    let side : Rat := if area < 0 then -1 else 1
    let points := pieces.flatMap fun piece =>
      let edges := (cut piece).map fun edge => (edge, distance edge.a edge.b)
      let length := edges.foldl (fun sum (_, length) => sum + length) 0
      let count := max 1 (length / (8 * intensity) + 1 / 2).floor.toNat
      if length = 0 then [] else (List.range count).map fun (i : Nat) => pointAt edges (length * i / count)
    match points with
    | [] => contour
    | first :: rest =>
      let arc (p q : Point) : Raster.Segment :=
        let (x, y) := (2 / 3 * side * (q.y - p.y), 2 / 3 * side * (p.x - q.x))
        .cubic ⟨p.x + x, p.y + y⟩ ⟨q.x + x, q.y + y⟩ q
      { start := first, segments := (points.zip (rest ++ [first])).map fun (p, q) => arc p q, closed := true }
where
  /-- The point so far along some edges. -/
  pointAt : List (Raster.Edge × Rat) → Rat → Point
    | [], _ => ⟨0, 0⟩
    | (edge, length) :: rest, far =>
      if far ≤ length || rest.isEmpty then
        let part := if length = 0 then 0 else min 1 (far / length)
        ⟨edge.a.x + (edge.b.x - edge.a.x) * part, edge.a.y + (edge.b.y - edge.a.y) * part⟩
      else pointAt rest (far - length)

/-- A color with less light, for the side of an edge that is turned away from it. -/
def darker (color : Color) : Color := match color.space, color.values with
  | .cmyk, [c, m, y, k] => { color with values := [c, m, y, (1 + k) / 2] }
  | _, values => { color with values := values.map (· / 2) }

/-- What a rectangle is after `RD` (tables 177, 180 and 183: 0xb4ef2d13, 0xc492b4d9, 0x648f3cf4, 0x8eb5e8ab, 0x3b6fdbac). -/
def inside (annotation : Annotation) (place : Place) : Rectangle :=
  let area := annotation.area
  match ((place.find? annotation.entries "RD").bind (Function.numbers? place)) with
  | some [l, t, r, b] => ⟨area.left + l, area.bottom + b, area.right - r, area.top - t⟩
  | _ => area

/-- The points of an array of numbers, two for each. -/
def pointsOf : List Rat → List Point
  | x :: y :: rest => ⟨x, y⟩ :: pointsOf rest
  | _ => []

/-- On which side of the line from `p` to `q` a point is: above 0 on the left, below 0 on the right. -/
def side (p q r : Point) : Rat := (q.x - p.x) * (r.y - p.y) - (q.y - p.y) * (r.x - p.x)

/-- Whether two lines cross each other, each between its own ends. -/
def cross (a b c d : Point) : Bool := side a b c * side a b d < 0 && side c d a * side c d b < 0

/-- The corners of a quadrilateral, against the clock from the edge below its text on (tables 176 and 182: 0xfaacdb1f, 0x1e9f1eac), for its four
points as a file has them (`docs/spec-issues/pdf-order-of-quad-points.md`). The text has them in this very order, and programs write both above
the text first and then both below it, each time from the left. Read as the text says, these would cross, and no viewer shows that: then the edge
that lies lower on the page is the one below the text. Each viewer makes an upright rectangle of any four points: pdf.js around all of them, and
PDFium between the second and the third, which in the order of the text has no width. -/
def corners (profile : Profile) (a b c d : Point) : List Point := match profile with
  | .standard => if !cross b c d a then [a, b, c, d] else if a.y + b.y < c.y + d.y then [a, b, d, c] else [c, d, b, a]
  | .firefox => ((Rectangle.around [a, b, c, d]).map (·.corners)).getD []
  | .chromium => ((Rectangle.around [b, c]).map (·.corners)).getD []

/-- The quadrilaterals of an array. -/
def quadrilaterals (profile : Profile) : List Rat → List (List Point)
  | x₁ :: y₁ :: x₂ :: y₂ :: x₃ :: y₃ :: x₄ :: y₄ :: rest =>
    corners profile ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ ⟨x₃, y₃⟩ ⟨x₄, y₄⟩ :: quadrilaterals profile rest
  | _ => []

/-- `Path` of table 181 and 185: the operands of `m`, `l` and `c`, one array for each (0x91f500d1, 0xad4db8b9, 0x17f4e9f2, 0x1d525188). -/
def drawn (place : Place) (t : Transform) (items : List Object) : Raster.Path :=
  let path := items.foldl (init := (({} : CurrentPath), true)) fun (path, isFirst) item => match Function.numbers? place item, isFirst with
    | some [x, y], true => (path.move (t.apply ⟨x, y⟩), false)
    | some [x, y], false => ((path.line (t.apply ⟨x, y⟩)).getD path, false)
    | some [a, b, c, d, e, f], _ => ((path.curve (t.apply ⟨a, b⟩) (t.apply ⟨c, d⟩) (t.apply ⟨e, f⟩)).getD path, false)
    | _, _ => (path, isFirst)
  path.1.contours

/-- An ending of a line (table 179; tables 177, 178 and 181: 0x784cb098, 0x584df014, 0x81540d68, 0x0c5ab6a7, 0xac9652c8, 0x4af5afbd): its
shape at a point where the line comes from the direction `(dx, dy)` of length 1, and whether it is filled. Its size is a choice of ours,
three times the width of the line to each side (`docs/open-points.md`). -/
def ending (style : String) (p : Point) (dx dy width : Rat) (t : Transform) : Option (Raster.Path × Bool) :=
  let s := 3 * max width 1
  -- Along the line and across it.
  let at' (a b : Rat) : Point := ⟨p.x + s * (a * dx - b * dy), p.y + s * (a * dy + b * dx)⟩
  let line (points : List Point) (isClosed : Bool) := polyline points t isClosed
  match style with
  | "Square" => some (line [at' (-1) (-1), at' 1 (-1), at' 1 1, at' (-1) 1] true, true)
  | "Circle" => some (ellipse ⟨p.x - s, p.y - s, p.x + s, p.y + s⟩ t, true)
  | "Diamond" => some (line [at' (-1) 0, at' 0 (-1), at' 1 0, at' 0 1] true, true)
  | "OpenArrow" => some (line [at' (-2) 1, at' 0 0, at' (-2) (-1)] false, false)
  | "ClosedArrow" => some (line [at' (-2) 1, at' 0 0, at' (-2) (-1)] true, true)
  | "Butt" => some (line [at' 0 1, at' 0 (-1)] false, false)
  | "ROpenArrow" => some (line [at' 2 1, at' 0 0, at' 2 (-1)] false, false)
  | "RClosedArrow" => some (line [at' 2 1, at' 0 0, at' 2 (-1)] true, true)
  -- 30 degrees clockwise from across: the way there is `(1/2, √3/2)`.
  | "Slash" => some (line [at' (1 / 2) (866 / 1000), at' (-1 / 2) (-866 / 1000)] false, false)
  | _ => none

/-- The way from one point to another, of length 1. -/
def direction (p q : Point) : Rat × Rat :=
  let (dx, dy) := (q.x - p.x, q.y - p.y)
  let length := Function.root (dx * dx + dy * dy)
  if length = 0 then (1, 0) else (dx / length, dy / length)

/-- What is drawn for an annotation without an appearance, from its entries, or nothing for a type that a viewer has icons, players or text
for. Which color a line has without `C` is a choice of ours, black, and yellow for a highlight (`docs/open-points.md`). The constants `CA`
and `ca` count here (table 166: 0xbe9e9f00, 0xdddbc404, 0xef79d4b8). A border lies inside of the rectangle (12.5.4, 0x3f92757d). -/
def drawnMarks (annotation : Annotation) (place : Place) (state : GraphicsState) (profile : Profile) : List Mark :=
  let border := annotation.border place
  let number (key : String) : Option Rat := ((place.find? annotation.entries key).map place.follow).bind Object.number?
  let numbers (key : String) : List Rat := ((place.find? annotation.entries key).bind (Function.numbers? place)).getD []
  let ca := ColorSpace.unit.clip ((number "CA").getD 1)
  let characteristics := (((place.find? annotation.entries "MK").map place.follow).map Object.entries).getD []
  let fillAlpha := ColorSpace.unit.clip ((number "ca").getD ca)
  let lineColor : Option Color :=
    -- Table 192: the border of a widget has a color of its own (0x9b12a0c3).
    if annotation.type == "Widget" then color? place (place.find? characteristics "BC")
    else match annotation.get place Gen.Annotation.C with
      | none => some (if annotation.type == "Highlight" then { space := .rgb, values := [1, 1, 0] } else {})
      | object => color? place object
  let inner := color? place (place.find? annotation.entries "IC")
  let pen : Pen := { width := border.width, dashes := if Pen.areDashes border.dashes then border.dashes else [] }
  let t := state.matrix
  let look : Look := { clip := state.clip }
  let strokeIn (color : Option Color) (path : Raster.Path) : List Mark := match color with
    | some color => if border.width = 0 then []
      else [.object (.stroke pen t path) (.color color.space color.values) { look with alpha := ca }]
    | none => []
  let stroke := strokeIn lineColor
  let fill (path : Raster.Path) (color : Option Color) (blend : BlendMode := .normal) : List Mark := match color with
    | some color => [.object (.fill .nonzero path) (.color color.space color.values) { look with alpha := fillAlpha, blend }]
    | none => []
  let half := border.width / 2
  let within (r : Rectangle) : Rectangle := ⟨r.left + half, r.bottom + half, r.right - half, r.top - half⟩
  -- An outline in the space of the page, with the effect that `BE` asks for (table 169).
  let effected (path : Raster.Path) : Raster.Path := Raster.Path.transform t (clouded (border.cloud.getD 0) path)
  -- A border around a rectangle by its style (table 168: 0x1ca73d0d, 0x8ebb7c0a, 0xc8eb6b7d, 0xffb7b0d5, 0x814bbe40). One that is raised
  -- has its light from above on the left.
  let bordered (r : Rectangle) : List Mark :=
    let r := within r
    let edges (color : Option Color) (points : List Point) := strokeIn color (polyline points t false)
    let (above, below) : List Point × List Point :=
      ([⟨r.left, r.bottom⟩, ⟨r.left, r.top⟩, ⟨r.right, r.top⟩], [⟨r.right, r.top⟩, ⟨r.right, r.bottom⟩, ⟨r.left, r.bottom⟩])
    match border.style with
    | "U" => edges lineColor [⟨r.left, r.bottom⟩, ⟨r.right, r.bottom⟩]
    | "B" => edges lineColor above ++ edges (lineColor.map darker) below
    | "I" => edges (lineColor.map darker) above ++ edges lineColor below
    | _ => stroke (effected (rounded r border.corners))
  let endings (from' to' : Point) (style : String) : List Mark :=
    let (dx, dy) := direction from' to'
    match ending style to' dx dy border.width t with
    | some (path, isFilled) => (if isFilled then fill path inner else []) ++ stroke path
    | none => []
  let styles : List String := match (place.find? annotation.entries "LE").map place.follow with
    | some (.array items) => items.map fun item => nameIn (some (place.follow item))
    | some (.name name) => [name, "None"]
    | _ => ["None", "None"]
  -- 12.5.6.10, 0xa56a6380; table 182: 0x32a1b141, 0xbf825aa2. The first two points of a quadrilateral are the edge below the text.
  let quads : List (Point × Point × Point × Point) := (quadrilaterals profile (numbers "QuadPoints")).filterMap fun
    | [a, b, c, d] => some (a, b, c, d)
    | _ => none
  let between (p q : Point) (part : Rat) : Point := ⟨p.x + (q.x - p.x) * part, p.y + (q.y - p.y) * part⟩
  match annotation.type with
  -- 12.5.6.6; table 177 and Figure 79: the border of what is left for the text (0x3dcaf0e8), and the callout line from the point that it is
  -- about to there, with its ending at that point (0xc1186d77, 0x456e5544, 0x2eaf875a, 0x784cb098, 0x584df014). Only the intent for it has
  -- one (0xfe0042d2).
  | "FreeText" =>
    bordered (annotation.inside place) ++
      match (place.find? annotation.entries "IT").map place.follow, pointsOf (numbers "CL") with
      | some (.name "FreeTextCallout"), a :: b :: rest =>
        stroke (polyline (a :: b :: rest) t false) ++ endings b a (styles.headD "None")
      | _, _ => []
  -- 12.5.6.8: 0x5c713969, 0x74b30c46
  | "Square" => let path := effected (polyline (within (annotation.inside place)).corners {} true); fill path inner ++ stroke path
  | "Circle" => let path := effected (ellipse (within (annotation.inside place)) {}); fill path inner ++ stroke path
  -- Table 178, 0xb1215dcc, 0x5bae90f5, 0x7dd506e6, 0x2344e7e2; Figure 80: with leader lines `L` has their ends, and the line is `LL` beside
  -- it.
  | "Line" => match pointsOf (numbers "L") with
    | [p, q] =>
      let (dx, dy) := direction p q
      let (ll, lle, llo) := ((number "LL").getD 0, (number "LLE").getD 0, (number "LLO").getD 0)
      -- To the side that is on the left on the way from the first point to the second, which is clockwise around the line.
      let off (p : Point) (d : Rat) : Point := ⟨p.x - dy * d, p.y + dx * d⟩
      let sign : Rat := if ll < 0 then -1 else 1
      let (a, b) := (off p (ll + sign * llo), off q (ll + sign * llo))
      let leaders := if ll = 0 then [] else [p, q].flatMap fun p =>
        stroke (polyline [off p (sign * llo), off p (ll + sign * (llo + lle))] t false)
      stroke (polyline [a, b] t false) ++ leaders ++ endings b a (styles.headD "None") ++ endings a b (styles.getD 1 "None")
    | _ => []
  -- 12.5.6.9; table 181, 0x874a21b9
  | "Polygon" | "PolyLine" =>
    let isPolygon := annotation.type == "Polygon"
    let points := pointsOf (numbers "Vertices")
    let path := match (place.find? annotation.entries "Path").map place.follow with
      | some (.array items) => (drawn place {} items).map fun contour => { contour with closed := contour.closed || isPolygon }
      | _ => polyline points {} isPolygon
    let path := if isPolygon then effected path else Raster.Path.transform t path
    let ends := if isPolygon then [] else match points, points.reverse with
      | a :: b :: _, z :: y :: _ => endings b a (styles.headD "None") ++ endings y z (styles.getD 1 "None")
      | _, _ => []
    (if isPolygon then fill path inner else []) ++ stroke path ++ ends
  -- Table 185: 0x84da2329, 0xcea61225. The points are connected by lines.
  | "Ink" => match (place.find? annotation.entries "Path").map place.follow,
      (place.find? annotation.entries "InkList").map place.follow with
    | some (.array items), _ => stroke (drawn place t items)
    | _, some (.array items) => stroke (items.flatMap fun item => polyline (pointsOf ((Function.numbers? place item).getD [])) t false)
    | _, _ => []
  | "Highlight" => quads.flatMap fun (a, b, c, d) => fill (polyline [a, b, c, d] t true) lineColor .multiply
  | "Underline" => quads.flatMap fun (a, b, _, _) => stroke (polyline [a, b] t false)
  | "StrikeOut" => quads.flatMap fun (a, b, c, d) => stroke (polyline [between a d (1 / 2), between b c (1 / 2)] t false)
  | "Squiggly" => quads.flatMap fun (a, b, _, _) =>
    let (dx, dy) := direction a b
    stroke (polyline ((List.range 33).map fun (i : Nat) => let p := between a b ((i : Rat) / 32); if i % 2 = 0 then p
      else ⟨p.x - dy * border.width, p.y + dx * border.width⟩) t false)
  -- Table 166: a border and nothing else, also where nothing is said of it (12.5.4, 0x85bf27ab). A line below is one below each of its
  -- quadrilaterals (table 176, 0x7b4cd429), inside of them.
  | "Link" =>
    if border.style == "U" && !quads.isEmpty && quads.all (fun (a, b, c, d) => [a, b, c, d].all annotation.area.has) then
      quads.flatMap fun (a, b, _, d) =>
        let (dx, dy) := direction a d
        stroke (polyline ([a, b].map fun p => ⟨p.x + half * dx, p.y + half * dy⟩) t false)
    else bordered annotation.area
  -- Table 192, 0x30d32e1a: the background of a field and its border. What it says is `Field.madeLook?`.
  | "Widget" => fill (polyline annotation.area.corners t true) (color? place (place.find? characteristics "BG")) ++ bordered annotation.area
  | _ => []

/-! ## In which order they are visited (12.5.1) -/

/-- The annotations of a page in the order of the key that goes from one to the next (table 31: 0x8cea4ccb, 0xdcb509e4, 0xfc78dea0): by rows
(0x41aeee14, 0xb8d7ab81, 0xac12717a), by columns (0xe5a3c4bf, 0x35b311da, 0x8c7a98ed, 0x3ab8b31d), by the array (0x908f0382, 0x5ad4b9d3), or
fields first and then all others by rows (0x7c7973e1). `inStructure` has those of the structure tree in its order (0xc2082384), and all
others are behind them. Rows and columns are those of the page as it is seen, with its `Rotate` (0xc4539698); a row is what begins at one
height, and a column what begins at one side. -/
def visited (tabs : String) (isRightToLeft : Bool) (inStructure : List (Nat × Nat)) (all : List Annotation) (quarters : Nat := 0)
    : List Annotation :=
  let areaOf (one : Annotation) : Rectangle := one.area.quarterTurn quarters
  let across (r : Rectangle) : Rat := if isRightToLeft then -r.right else r.left
  let byRows (all : List Annotation) := all.mergeSort fun a b =>
    let (a, b) := (areaOf a, areaOf b)
    a.top > b.top || a.top = b.top && across a ≤ across b
  match tabs with
  | "R" => byRows all
  | "C" => all.mergeSort fun a b =>
    let (a, b) := (areaOf a, areaOf b)
    across a < across b || across a = across b && a.top ≥ b.top
  | "S" =>
    let known := inStructure.filterMap fun identifier => all.find? (·.identifier = some identifier)
    known ++ all.filter fun one => one.identifier.all fun identifier => !inStructure.contains identifier
  | "W" => all.filter (·.type == "Widget") ++ byRows (all.filter (·.type != "Widget"))
  | _ => all

end Annotation

end Pdf
