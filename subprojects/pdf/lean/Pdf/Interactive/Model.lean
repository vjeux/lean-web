import Pdf.Interactive.Media

/-!
# Models in three dimensions, and rich media (ISO 32000-2, 13.6 and 13.7)

What is in a model is for its own formats (U3D: ECMA-363, PRC: ISO 14739-1). PDF says from where it is seen, how it is lit, cut and drawn,
and what may move (13.6.1: 0x2dfb3e31, 0x30242ae1, 0x92650976, 0x7fbf60f4, 0x7c7092ea, 0xe35261cb), and that is here.

Told to whoever writes files: 13.6.2, 0x2e74b5be; 13.6.7.3.1, 0x0aa05ef5; 13.7.2.1: 0xcbdd2961, 0x678c0699; 13.7.2.2.1, 0x9e6a73fc; tables
310 to 345: 0x8aa09582, 0x324e5e40, 0xd69742dc, 0x501cf177, 0x380f741f, 0xb62fcb62, 0x1f58b0e9, 0xf7132d8d, 0xe40d0075.
-/

namespace Pdf

namespace Model

/-! ## Coordinates (13.6.5: 0xa9a8f0fa, 0x1963f92b, 0x5156384b, 0xc33479d5, 0xbc9f34ec, 0xa425b3f3) -/

/-- A point or a direction: `z` grows into the page. -/
structure Vector where
  x : Rat
  y : Rat
  z : Rat
deriving Repr, DecidableEq, Inhabited

/-- `[a b c d e f g h i tx ty tz]` (0x47873f7f): a row for each axis, and then where the origin goes. -/
structure Matrix where
  x : Vector := ⟨1, 0, 0⟩
  y : Vector := ⟨0, 1, 0⟩
  z : Vector := ⟨0, 0, 1⟩
  origin : Vector := ⟨0, 0, 0⟩
deriving Repr, DecidableEq, Inhabited

namespace Vector

def plus (a b : Vector) : Vector := ⟨a.x + b.x, a.y + b.y, a.z + b.z⟩
def minus (a b : Vector) : Vector := ⟨a.x - b.x, a.y - b.y, a.z - b.z⟩
def times (a : Vector) (k : Rat) : Vector := ⟨a.x * k, a.y * k, a.z * k⟩
def dot (a b : Vector) : Rat := a.x * b.x + a.y * b.y + a.z * b.z
def cross (a b : Vector) : Vector := ⟨a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, a.x * b.y - a.y * b.x⟩
def length (a : Vector) : Rat := Function.root (a.dot a)

def of? : List Rat → Option Vector
  | [x, y, z] => some ⟨x, y, z⟩
  | _ => none

/-- spec 070 FR24: the cross product is perpendicular to both. -/
theorem cross_is_perpendicular (a b : Vector) : a.dot (a.cross b) = 0 ∧ b.dot (a.cross b) = 0 := by
  constructor <;> simp only [dot, cross] <;> grind

end Vector

namespace Matrix

def of? : List Rat → Option Matrix
  | [a, b, c, d, e, f, g, h, i, x, y, z] => some ⟨⟨a, b, c⟩, ⟨d, e, f⟩, ⟨g, h, i⟩, ⟨x, y, z⟩⟩
  | _ => none

/-- `[x y z 1] × M` (0x38f7fb29). -/
def apply (m : Matrix) (p : Vector) : Vector := ((m.x.times p.x).plus (m.y.times p.y)).plus ((m.z.times p.z).plus m.origin)

/-- First `m`, and then `n`. -/
def followedBy (m n : Matrix) : Matrix :=
  let turn (v : Vector) := (n.apply v).minus n.origin
  ⟨turn m.x, turn m.y, turn m.z, n.apply m.origin⟩

/-- spec 070 FR24: two matrices as one do what they do one after the other. -/
theorem followedBy_apply (m n : Matrix) (p : Vector) : (m.followedBy n).apply p = n.apply (m.apply p) := by
  simp only [followedBy, apply, Vector.minus, Vector.plus, Vector.times, Vector.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> grind

/-- The way back, for a matrix that has one. -/
def inverse? (m : Matrix) : Option Matrix :=
  let volume := m.x.dot (m.y.cross m.z)
  if volume = 0 then none
  else
    let (a, b, c) := (m.y.cross m.z, m.z.cross m.x, m.x.cross m.y)
    let k := 1 / volume
    let turned : Matrix := ⟨⟨a.x * k, b.x * k, c.x * k⟩, ⟨a.y * k, b.y * k, c.y * k⟩, ⟨a.z * k, b.z * k, c.z * k⟩, ⟨0, 0, 0⟩⟩
    some { turned with origin := (turned.apply m.origin).times (-1) }

end Matrix

/-- From the space of a model to that of the camera (0xb6ba1f9a, 0xb087b831, 0x0f9f99c9, 0x9c2e4a2b, 0x86aeb95e, 0xc5131297): first where
the model stands in the world, and then back from where the camera stands. -/
def toCamera? (toWorld camera : Matrix) : Option Matrix := (camera.inverse?).map toWorld.followedBy

/-- The camera after it went around the point that is so far before it (13.6.4.1; Figure 90): it is turned with its place around that point,
which stays where it was. -/
def orbited (camera : Matrix) (distance : Rat) (turn : Matrix) : Matrix :=
  let center := camera.apply ⟨0, 0, distance⟩
  { (camera.followedBy { turn with origin := ⟨0, 0, 0⟩ }) with origin :=
                                     (({ turn with origin := ⟨0, 0, 0⟩ } : Matrix).apply (camera.origin.minus center)).plus center }

/-! ## A view (13.6.4, table 315) -/

/-- How many units the near plane has for one of the page (table 316). -/
inductive Scaling where
  /-- Without a perspective: a factor, and one that fits the box (0x76da217a). -/
  | orthographic (factor : Rat) (fit : String)
  /-- With one: the angle of a cone and how wide its circle is on the page, as a number or by the box (0x22b3e8e9). -/
  | perspective (angle : Rat) (diameter : Rat ⊕ String)
deriving Repr, DecidableEq, Inhabited

/-- How the camera sees (13.6.4.2: 0x63298895, 0xc307f4dd; table 316: 0xafa3dce4, 0x54081928). What is nearer than the near plane or farther
than the far one is not seen; without numbers these are where the model begins and ends. -/
structure Projection where
  scaling : Scaling := .perspective 90 (.inr "W")
  isAutomatic : Bool := true
  near : Rat := 0
  far : Option Rat := none
deriving Repr, DecidableEq, Inhabited

def Projection.read (place : Place) (entries : Dictionary) : Projection :=
  let get := Gen.Projection3D.get place entries
  let number (entry : Entry) : Option Rat := (get entry).bind Object.number?
  let scaling : Scaling := match nameIn (get Gen.Projection3D.Subtype) with
    | "O" => .orthographic ((number Gen.Projection3D.OS).getD 1) (nameIn (get Gen.Projection3D.OB) "Absolute")
    | _ => .perspective ((number Gen.Projection3D.FOV).getD 90) (match get Gen.Projection3D.PS with
      | some (.name name) => .inr name
      | some object => (object.number?.map .inl).getD (.inr "W")
      | none => .inr "W")
  { scaling, isAutomatic := nameIn (get Gen.Projection3D.CS) "ANF" != "XNF", near := (number Gen.Projection3D.N).getD 0
    far := number Gen.Projection3D.F }

/-- Where the near and the far plane are (table 316, 0xafa3dce4): where the projection says it, and otherwise where what is before the
camera begins and ends (0xc307f4dd), which whoever has the model knows. -/
def Projection.planes (projection : Projection) (nearest farthest : Rat) : Rat × Option Rat :=
  if projection.isAutomatic then (nearest, some farthest) else (projection.near, projection.far)

/-- A length by the name of a side of the box. -/
def side (name : String) (width height : Rat) : Rat := match name with
  | "H" => height
  | "Min" => min width height
  | "Max" => max width height
  | _ => width

/-- Where a point of the camera's space is on the page, from the middle of the annotation (0xa955f116; 13.6.4.2: 0x430c5a98, 0xfe07e9be,
0x6252ad44, 0x9653aa02; table 316: 0xeb3e8fe4, 0x754f59fe). `planes` are those of `Projection.planes`, `tangent` is that of half the angle,
and `seen` how wide and high what is seen is on the near plane, for a view that is to fit. -/
def Projection.project? (projection : Projection) (planes : Rat × Option Rat) (tangent width height : Rat) (seen : Rat × Rat) (p : Vector)
    : Option Raster.Point :=
  let (near, far) := planes
  if p.z < near || far.any (· < p.z) then none
  else match projection.scaling with
    | .orthographic factor fit =>
      let own := match fit with
        | "W" => if seen.1 = 0 then 1 else width / seen.1
        | "H" => if seen.2 = 0 then 1 else height / seen.2
        | "Min" => if seen.1 = 0 || seen.2 = 0 then 1 else min (width / seen.1) (height / seen.2)
        | "Max" => if seen.1 = 0 || seen.2 = 0 then 1 else max (width / seen.1) (height / seen.2)
        | _ => 1
      some ⟨p.x * factor * own, p.y * factor * own⟩
    | .perspective _ diameter =>
      if p.z = 0 || near = 0 || tangent = 0 then none
      else
        let wide := match diameter with | .inl n => n | .inr name => side name width height
        let scale := wide / (2 * near * tangent)
        some ⟨p.x * near / p.z * scale, p.y * near / p.z * scale⟩

/-- How a model is drawn (13.6.4.4: 0xdbd7253a, 0xf67a7cb8, 0x710a7759, 0x19698a5f; table 318: 0x2d3d2df0, 0x29072d6b, 0x8a83c65c,
0x1534b1e0, 0x2dd52877, 0xa25f85c2, 0xa1841d23, 0x948445d5, 0xa1b22cbd, 0xcad50f76, 0x3cc69c35, 0x1b5f02bf, 0xb5a4d352, 0x9e681113). -/
structure RenderMode where
  /-- One of table 319: which of its surfaces, edges and points are drawn, in their own colors or with these two (0x158ccad4, 0x5ba11154,
  0x091974e3, 0xf34953bb, 0x3a20f4b7, 0xfc3b87ac, 0xe0403b88). -/
  type : String
  lines : List Rat := [0, 0, 0]
  /-- `none` is the color behind the model. -/
  faces : Option (List Rat) := none
  opacity : Rat := 1 / 2
  /-- In degrees: an edge between two faces that are turned that much from each other is drawn as an outline. -/
  crease : Rat := 45
deriving Repr, DecidableEq, Inhabited

/-- A color `[/DeviceRGB r g b]`, or nothing for one in another space. -/
def rgb? (place : Place) (object : Option Object) : Option (List Rat) := match object with
  | some (.array (space :: numbers)) => if place.follow space == .name "DeviceRGB" then
    (Function.numbers? place (.array numbers)).filter (·.length = 3) else none
  | _ => none

/-- A mode of table 319, or nothing for one that nobody knows, which is as if it were not there. -/
def RenderMode.read? (place : Place) (entries : Dictionary) : Option RenderMode :=
  let get := Gen.RenderMode3D.get place entries
  let type := nameIn (get Gen.RenderMode3D.Subtype)
  if !Gen.renderModes.any (·.name == type) then none
  else some {
    type, lines := (rgb? place (get Gen.RenderMode3D.AC)).getD [0, 0, 0], faces := rgb? place (get Gen.RenderMode3D.FC)
    opacity := ColorSpace.unit.clip (((get Gen.RenderMode3D.O).bind Object.number?).getD (1 / 2))
    crease := ((get Gen.RenderMode3D.CV).bind Object.number?).getD 45 }

/-- Which faces of a model are drawn, and how (table 319). -/
inductive Faces where
  | none
  /-- With the colors and pictures of the model, in the light of the scene (0xda10be13, 0xd3f767ef). -/
  | lit
  /-- The same with light that they give themselves, so that no part of the model is dark (0x01dde934). -/
  | glowing
  /-- In one color, without any light (0x6fa6a60f). -/
  | plain
  /-- In their place those of a box around each node, along the axes of its own space (0x8679ad4a, 0xc4bb7585). -/
  | boxes
deriving Repr, DecidableEq, Inhabited

/-- Which lines or points of a model are drawn, and with what color (table 319). -/
inductive Marks where
  | none
  /-- All edges, in the color of the mode (0xa74d3a31, 0xd4984894). -/
  | edges
  /-- The same without those that faces hide, and those of faces that are turned away (0x464cce7a). -/
  | seenEdges
  /-- All edges, in the colors of their ends and what lies between these, and in the light of the scene (0x954eeb92). -/
  | shadedEdges
  /-- Those of a box around each node (0x03183bb2, 0xc4bb7585). -/
  | boxes
  /-- The outlines that `isOutline` finds, where no face hides them (0x6fa6a60f, 0xd3f767ef, 0x01dde934). -/
  | outlines
  /-- The corners of the faces, in the color of the mode (0x016fc214) or in their own and in the light of the scene (0xa6065b08). -/
  | points
  | shadedPoints
deriving Repr, DecidableEq, Inhabited

/-- What a mode draws (table 319). Where faces let light through (0x3780ba86, 0x949f7583, 0x8679ad4a, 0xc4bb7585), they do it by the opacity
of the mode, and lines on them never do. -/
structure Drawn where
  faces : Faces
  marks : Marks
  isTransparent : Bool := false
deriving Repr, DecidableEq, Inhabited

def RenderMode.drawn (mode : RenderMode) : Drawn := match mode.type with
  | "SolidWireframe" => ⟨.lit, .edges, false⟩
  | "Transparent" => ⟨.lit, .none, true⟩
  | "TransparentWireframe" => ⟨.lit, .edges, true⟩
  | "BoundingBox" => ⟨.none, .boxes, false⟩
  | "TransparentBoundingBox" => ⟨.boxes, .none, true⟩
  | "TransparentBoundingBoxOutline" => ⟨.boxes, .boxes, true⟩
  | "Wireframe" => ⟨.none, .edges, false⟩
  | "ShadedWireframe" => ⟨.none, .shadedEdges, false⟩
  | "HiddenWireframe" => ⟨.none, .seenEdges, false⟩
  | "Vertices" => ⟨.none, .points, false⟩
  | "ShadedVertices" => ⟨.none, .shadedPoints, false⟩
  | "Illustration" => ⟨.plain, .outlines, false⟩
  | "SolidOutline" => ⟨.lit, .outlines, false⟩
  | "ShadedIllustration" => ⟨.glowing, .outlines, false⟩
  | _ => ⟨.lit, .none, false⟩

/-- Whether the lines of a mode have its own color (`AC`), and its faces the other one (`FC`), or else those of the model. -/
def Drawn.usesLineColor (drawn : Drawn) : Bool := [Marks.edges, .seenEdges, .boxes, .outlines, .points].contains drawn.marks
def Drawn.usesFaceColor (drawn : Drawn) : Bool := [Faces.plain, .boxes].contains drawn.faces

/-- spec 070 FR24: what each mode of table 319 draws uses `AC` and `FC` just where its sentence in the table says that they count: 0x158ccad4
says that `AC` doesn't, and 0xf34953bb, 0x3a20f4b7 and 0xe0403b88 are about `FC`. -/
theorem modes_use_the_colors_that_the_table_says : ∀ mode ∈ Gen.renderModes,
    let drawn := RenderMode.drawn { type := mode.name }
    drawn.usesFaceColor = mode.prose.any [0xf34953bb, 0x3a20f4b7, 0xe0403b88].contains
      ∧ drawn.usesLineColor = (!mode.prose.contains 0x158ccad4 && !mode.prose.contains 0xf34953bb) := by decide +kernel

/-- Whether an edge between two faces is an outline (13.6.4.4): one of them is turned to the camera and the other away from it, or both to
it and by the angle of the mode from each other. `cosine` is that of the angle. -/
def isOutline (cosine : Rat) (toCamera a b : Vector) : Bool :=
  let (front, behind) : Bool × Bool := (0 < a.dot toCamera, 0 < b.dot toCamera)
  front != behind || front && behind && decide (a.dot b ≤ cosine * a.length * b.length)

/-- The lights of a scheme (13.6.4.5: 0xdaeedb2e, 0x28cd31a8, 0x79c4cc34, 0x054bac21; table 321: 0x20044d9d, 0xd79f1e2f): those of the model
itself for `Artwork`, or `none`, and for a name that nobody knows. -/
def lights? (place : Place) (entries : Dictionary) : Option (List Light) :=
  let name := nameIn (Gen.LightingScheme3D.get place entries Gen.LightingScheme3D.Subtype)
  if name == "Artwork" then none else (Gen.lightingSchemes.find? (·.name == name)).map (·.lights)

/-- The light that a surface gives back without any shine: what comes from all sides, and from each light as much as it stands across the
surface. A light without a direction of its own shines from the camera. -/
def lit (lights : List Light) (own : List Rat) (normal fromCamera : Vector) : List Rat :=
  let unit (v : Vector) : Vector := let l := v.length; if l = 0 then v else v.times (1 / l)
  let one (light : Light) : List Rat := match light.direction with
    | none => light.color
    | some direction =>
      let way := (Vector.of? direction).getD fromCamera
      let way := if way = ⟨0, 0, 0⟩ then fromCamera else way
      let part := max 0 (-((unit way).dot (unit normal)))
      light.color.map (· * part)
  let sum := lights.foldl (fun all light => (all.zip (one light)).map fun (a, b) => a + b) [0, 0, 0]
  (own.zip sum).map fun (c, l) => min 1 (c * l)

/-- A cut through a model (13.6.4.6: 0xc2bd5621, 0x4221d7e9, 0x8fba875a, 0x5e471b66, 0x8536a7a1; table 322: 0x64f4f4a3, 0x6e49a196,
0xad531910, 0x39eb66e5, 0xfffe4074, 0xb92056b1, 0xa5c775ef, 0x16521712, 0x9dda2b15, 0x899d9696, 0xe311377e). -/
structure CrossSection where
  center : Vector
  /-- An angle in degrees for each axis, and nothing for the one that the plane stands across (0x08833dab, 0x722462cd). -/
  turned : List (Option Rat)
  /-- How much of the plane itself is seen, and its color; whether the line of the cut is seen, and its color. -/
  opacity : Rat
  color : List Rat
  showsLine : Bool
  lineColor : List Rat
  /-- What is cut away is seen through, or is not there; the cut is closed; the plane is seen. -/
  showsRest : Bool
  isClosed : Bool
  showsPlane : Bool
deriving Repr, DecidableEq, Inhabited

def CrossSection.read (place : Place) (entries : Dictionary) : CrossSection :=
  let get := Gen.CrossSection3D.get place entries
  let turned := match get Gen.CrossSection3D.O with
    | some (.array items) => items.map fun item => (place.follow item).number?
    | _ => [none, some 0, some 0]
  let opacity := ColorSpace.unit.clip (((get Gen.CrossSection3D.PO).bind Object.number?).getD (1 / 2))
  { center := (((get Gen.CrossSection3D.C).bind (Function.numbers? place)).bind Vector.of?).getD ⟨0, 0, 0⟩, turned, opacity
    color := (rgb? place (get Gen.CrossSection3D.PC)).getD [1, 1, 1], showsLine := flagOf (get Gen.CrossSection3D.IV)
    lineColor := (rgb? place (get Gen.CrossSection3D.IC)).getD [0, 1, 0]
    showsRest := flagOf (get Gen.CrossSection3D.ST), isClosed := flagOf (get Gen.CrossSection3D.SC)
    showsPlane := opacity > 0 && get Gen.CrossSection3D.PV != some (.boolean false) }

/-- The direction across the plane (0x1fd0550e, 0x9177d0ff; table 322, 0xc0e788ef): the axis without an angle, turned around each of the
others in the order of the array. `turn` has the cosine and the sine of an angle in degrees. What is on its side is cut away. -/
def CrossSection.normal (section' : CrossSection) (turn : Rat → Rat × Rat) : Vector :=
  let axes : List Vector := [⟨1, 0, 0⟩, ⟨0, 1, 0⟩, ⟨0, 0, 1⟩]
  let start := ((section'.turned.zip axes).find? (·.1.isNone)).map (·.2) |>.getD ⟨1, 0, 0⟩
  (section'.turned.mapIdx (·, ·)).foldl (init := start) fun v (i, angle) => match angle with
    | none => v
    | some angle =>
      let (c, s) := turn angle
      match i with
      | 0 => ⟨v.x, v.y * c - v.z * s, v.y * s + v.z * c⟩
      | 1 => ⟨v.x * c + v.z * s, v.y, v.z * c - v.x * s⟩
      | _ => ⟨v.x * c - v.y * s, v.x * s + v.y * c, v.z⟩

/-- Whether a point of the world is cut away. -/
def CrossSection.cuts (section' : CrossSection) (turn : Rat → Rat × Rat) (p : Vector) : Bool :=
  0 < (p.minus section'.center).dot (section'.normal turn)

/-- spec 070 FR24: the cube of the examples, whose corners are at 1 and -1, cut in the four ways of Figure 96, Figure 97, Figure 98, Figure
99: across the first axis, turned by -30 degrees around the second one, by 30 around the third, and both. The corner nearest to the viewer
at the bottom is left only by the last cut, and the one above it by none. -/
def cuts_of_figures : Bool :=
  let turn (angle : Rat) : Rat × Rat := if angle = 30 then (433 / 500, 1 / 2) else if angle = -30 then (433 / 500, -1 / 2) else (1, 0)
  let cuts (turned : List (Option Rat)) (p : Vector) : Bool :=
    (CrossSection.mk ⟨0, 0, 0⟩ turned 0 [] false [] false false false).cuts turn p
  let ways : List (List (Option Rat)) := [[none, some 0, some 0], [none, some (-30), some 0], [none, some 0, some 30],
      [none, some (-30), some 30]]
  ways.map (cuts · ⟨1, -1, -1⟩) == [true, true, true, false] && ways.map (cuts · ⟨1, -1, 1⟩) == [true, true, true, true]
      && ways.map (cuts · ⟨1 / 2, -1, -1⟩) == [true, false, false, false]
    && ways.map (cuts · ⟨-1 / 2, 1, 1⟩) == [false, true, true, true]

#guard cuts_of_figures

/-- The state of a node of a model (13.6.4.7: 0xcf84a603, 0x2da148b1, 0x1cc3922d, 0xc4d0ca24, 0xd7b60999; table 323: 0x06765a00, 0x035f667f,
0xce883386, 0xbde3137f, 0xe3a21304, 0xba6ae199; table 323a: 0x2afd4c4c, 0x5f904cc2, 0x182ffa18, 0x66f14deb, 0x6c2aa967). What is not said is
as in the node above it, or as in the model. -/
structure Node where
  name : String
  opacity : Option Rat
  isVisible : Option Bool
  matrix : Option Matrix
  instance_ : Option (Nat × Nat)
  data : Option String
  mode : Option RenderMode
deriving Repr, Inhabited

def Node.read (place : Place) (limits : Limits) (entries : Dictionary) : Except Stop Node := do
  let get := Gen.Node3D.get place entries
  return {
    name := (textOf? (get Gen.Node3D.N)).getD "", opacity := ((get Gen.Node3D.O).bind Object.number?).map ColorSpace.unit.clip
    isVisible := match get Gen.Node3D.V with | some (.boolean b) => some b | _ => none
    matrix := ((get Gen.Node3D.M).bind (Function.numbers? place)).bind Matrix.of?
    instance_ := (place.find? entries "Instance").bind place.identifier?, data := ← Action.longText? place (get Gen.Node3D.Data) limits
    mode := ((get Gen.Node3D.RM).map Object.entries).bind (RenderMode.read? place) }

/-- The states of the nodes for a view (table 315: 0x4237260a, 0x80f90012, 0xdf9e56d7, 0x74eacea2, 0x238e3e69, 0x2be42adf): from how they
were in the model, or from how they are now, and of two for one node only the last one. -/
def nodesFor (own now : List (String × Node)) (isRestored : Bool) (nodes : List Node) : List (String × Node) :=
  let last := nodes.foldl (init := ([] : List (String × Node))) fun all node => (node.name, node) :: all.filter (·.1 != node.name)
  let before := if isRestored then own else now
  let merged := before.map fun (name, node) => match last.lookup name with
    | some new => (name, { new with
        opacity := new.opacity <|> node.opacity, isVisible := new.isVisible <|> node.isVisible, matrix := new.matrix <|> node.matrix
        instance_ := new.instance_ <|> node.instance_, data := new.data <|> node.data, mode := new.mode <|> node.mode })
    | none => (name, node)
  merged ++ (last.filter fun (name, _) => (before.lookup name).isNone).reverse

/-- Where the matrix of the camera is (table 315: 0xdaeb16a1, 0x43001979, 0xf9208165, 0x871603de): in the view, in a node of the model that
a path leads to, or the one that the model begins with. -/
inductive Camera where
  | matrix (matrix : Matrix)
  | path (nodes : List String)
  | ofModel
deriving Repr, DecidableEq, Inhabited

/-- A view of a model (13.6.4.1: 0xc64e3e18, 0xa9f17a79, 0xe8f9752c, 0x2307e116, 0x42b20f48; 13.6.3.1, 0x8953385b; table 315: 0x55795cc6,
0x515e76f0, 0x4ea182c3, 0xc1e35b82, 0xac83d352, 0x29da8c77, 0x85c8d8e8). -/
structure View where
  identifier : Option (Nat × Nat)
  name : String
  internalName : String
  camera : Camera
  /-- How far from the camera the point is that it goes around; the viewer finds one where nothing is said. -/
  orbit : Option Rat
  projection : Projection
  /-- A form that is drawn over the model while the camera is where the view says (0x7cd2eace, 0xf69636dd, 0x1a69527f, 0x409b2411,
  0xfa061bc5; table 315, 0xd83ce0f7). -/
  overlay : Option Object
  /-- The color behind the model, and whether that is all of the annotation (13.6.4.3: 0x829b83d7, 0xed0e4b3f; table 317: 0x0eea5458,
  0x08f8ae51). -/
  background : List Rat
  isBackgroundWhole : Bool
  mode : Option RenderMode
  lights : Option (List Light)
  sections : List CrossSection
  nodes : List Node
  restoresNodes : Bool
  measurements : List Object
  /-- A picture in its place, and what the parts of rich media are given (13.7.2.3.5: 0xf993066b, 0x353bd077; tables 344 and 345:
  0x12b256ba, 0x40966b09, 0x3e30086f). -/
  snapshot : Option Object
  parameters : List ((Nat × Nat) × String)
deriving Inhabited

def View.read (place : Place) (limits : Limits) (object : Object) : Except Stop View := do
  let entries := (place.follow object).entries
  let get := Gen.View3D.get place entries
  let list (entry : Entry) : List Dictionary := match get entry with
    | some (.array items) => items.map fun item => (place.follow item).entries
    | _ => []
  let part (entry : Entry) : Option Dictionary := (get entry).map Object.entries
  let name := (textOf? (get Gen.View3D.XN)).getD ""
  let background := (part Gen.View3D.BG).getD []
  return {
    identifier := place.identifier? object, name, internalName := (textOf? (get Gen.View3D.IN)).getD name
    camera := match nameIn (get Gen.View3D.MS) with
      | "M" => (((get Gen.View3D.C2W).bind (Function.numbers? place)).bind Matrix.of?).map .matrix |>.getD .ofModel
      | "U3D" => match get Gen.View3D.U3DPath with
        | some (.array items) => .path (items.filterMap fun item => textOf? (some (place.follow item)))
        | some object => .path (textOf? (some object)).toList
        | none => .ofModel
      | _ => .ofModel
    orbit := (get Gen.View3D.CO).bind Object.number?, projection := ((part Gen.View3D.P).map (Projection.read place)).getD {}
    -- It counts only beside a camera and a projection (table 315, `O`).
    overlay := if (get Gen.View3D.O).isSome then place.find? entries "O" else none
    -- One color for all of it, in red, green and blue: there is no other type and no other space (table 317: 0x65398ecf, 0x6350b845).
    background := if nameIn (Gen.Background3D.get place background Gen.Background3D.Subtype) != "SC"
        || nameIn (Gen.Background3D.get place background Gen.Background3D.CS) != "DeviceRGB" then [1, 1, 1]
      else ((Gen.Background3D.get place background Gen.Background3D.C).bind (Function.numbers? place)).getD [1, 1, 1]
    isBackgroundWhole := flagOf (Gen.Background3D.get place background Gen.Background3D.EA)
    mode := (part Gen.View3D.RM).bind (RenderMode.read? place), lights := (part Gen.View3D.LS).bind (lights? place)
    sections := (list Gen.View3D.SA).map (CrossSection.read place)
    nodes := ← (list Gen.View3D.NA).mapM (Node.read place limits), restoresNodes := flagOf (get Gen.View3D.NR)
    measurements := match get Gen.View3D.MA with | some (.array items) => items | _ => []
    snapshot := place.find? entries "Snapshot"
    parameters := ← match (place.find? entries "Params").map place.follow with
      | some (.array items) => items.filterMapM fun item => do
        let own := (place.follow item).entries
        let some identifier := (place.find? own "Instance").bind place.identifier? | return none
        return some (identifier, (← Action.longText? place (place.find? own "Data") limits).getD "")
      | _ => pure [] }

/-! ## The stream of a model (13.6.3) -/

/-- How a model moves by itself (13.6.3.2: 0xcad1ed4a, 0x97c1c3dc, 0x8e362317; 13.7.2.2.4, 0xeb985187; tables 312 and 337: 0x69098a47,
0x9d31d3a7, 0x02b14a1f, 0xcff090ca, 0xb8f15dee, 0xd76342a3, 0x717c6761, 0x175d3ffe, 0xa0331d52, 0xfbd7d634, 0xe91d5a2f; tables 311 and 335:
0xfd22c58f, 0xce70cc52): not at all, from the beginning to the end, or back and forth, so many times or for ever, faster or slower. -/
structure Motion where
  /-- `None`, `Linear` or `Oscillating`. -/
  style : String := "None"
  /-- `none` is for ever. -/
  count : Option Nat := none
  speed : Rat := 1
deriving Repr, DecidableEq, Inhabited

def Motion.read (place : Place) (entries : Dictionary) (isRich : Bool) : Motion :=
  let (count, speed) := if isRich then (Gen.RichMediaAnimation.get place entries Gen.RichMediaAnimation.PlayCount,
      Gen.RichMediaAnimation.get place entries Gen.RichMediaAnimation.Speed)
    else (Gen.AnimationStyle3D.get place entries Gen.AnimationStyle3D.PC, Gen.AnimationStyle3D.get place entries Gen.AnimationStyle3D.TM)
  let style := nameIn ((place.find? entries "Subtype").map place.follow) "None"
  { style := if Gen.animationStyles.any (·.name == style) then style else "None"
    count := match count with | some (.integer n) => if n < 0 then none else some n.toNat | _ => none
    speed := match speed.bind Object.number? with | some s => if 0 < s then s else 1 | none => 1 }

/-- The place on the timeline from `r₀` to `r₁` at a second since it was started (table 313: 0x123e031d, 0xed598715, 0x20931966, 0x8bfb0fe9,
0x867cbf8d), or nothing where it does not move or has ended. `cosine` takes radians, and `pi` is half of a turn. Where `Linear` begins elsewhere
than at 0 see `docs/spec-issues/pdf-linear-animation-off-its-line.md`. -/
def Motion.at? (motion : Motion) (cosine : Rat → Rat) (pi r₀ r₁ time : Rat) : Option Rat :=
  let length := r₁ - r₀
  if length ≤ 0 then none
  else match motion.style with
    | "Linear" =>
      let period := length / motion.speed
      if motion.count.any fun n => (n : Rat) * period ≤ time then none
      else let way := motion.speed * time; some (r₀ + (way - length * (way / length).floor))
    | "Oscillating" =>
      let period := 2 * pi / motion.speed
      if motion.count.any fun n => (n : Rat) * period ≤ time then none else some (length / 2 * (1 - cosine (motion.speed * time)) + r₀)
    | _ => none

/-- A model in a stream (13.6.3.1: 0x1080c77f, 0xaaae28ad, 0xae12e930, 0xb7a086ae, 0x07d9ff6b, 0x431095a4, 0xa8a08a61; table 311:
0x16a9ec6f, 0x767aa9a3, 0xf9f4282f, 0x46d3ca94). -/
structure Model where
  format : String
  data : ByteArray
  views : List View
  default : Option Object
  script : Option String
  motion : Motion
  resources : List (ByteArray × Object)
  /-- Its colors are in this space, `DefaultRGB` of the page where it is `DeviceRGB`. -/
  space : Option Object

/-- Whether a model is in a format that is known, by table 323a with the version that each came with: for an annotation of the type `3D` a
name of `Subtype` in the stream (0x2afd4c4c, 0x182ffa18), among which `STEP` is none (0xbeff6aff), and for rich media the type of the file,
which goes on behind the format's own for some of them (0x5f904cc2, 0x66f14deb, 0x6c2aa967; 0xd0542c4d). -/
def isFormat (place : Place) (isRich : Bool) (name : String) : Bool := Gen.node3DSubtypes.any fun one =>
  let isThere := one.needs.all fun | .since version => (compare version place.version).isLE | _ => true
  let isOwn := if isRich then
      let type := "model/" ++ one.name.toLower
      name == type || name.startsWith (type ++ "+") || name.startsWith (type ++ "-")
    else one.name != "STEP" && name == one.name
  isThere && isOwn

/-- spec 070 FR24: which formats of models are known, by table 323a. -/
theorem formats_of_models :
    let (old, new) : Place × Place := ({ version := ⟨1, 7⟩ }, { version := ⟨2, 0⟩ })
    (["U3D", "PRC", "STEP"].map (isFormat new false) = [true, true, false]) ∧ (["U3D", "PRC"].map (isFormat old false) = [true, false])
      ∧ (["model/u3d", "model/prc", "model/step", "model/step-xml+zip", "model/stepped"].map (isFormat new true)
        = [true, true, true, true, false]) := by decide +kernel

def Model.read? (place : Place) (limits : Limits) (object : Object) : Except Stop (Option Model) := do
  let .stream entries data := place.follow object | return none
  let get := Gen.Stream3D.get place entries
  return some {
    format := nameIn (get Gen.Stream3D.Subtype), data := ← decoded place entries data limits
    views := ← match get Gen.Stream3D.VA with | some (.array items) => items.mapM (View.read place limits) | _ => pure []
    default := place.find? entries "DV", script := ← Action.longText? place (get Gen.Stream3D.OnInstantiate) limits
    motion := Motion.read place (((get Gen.Stream3D.AN).map Object.entries).getD []) false
    resources := ← place.namesIn entries "Resources"
    space := get Gen.Stream3D.ColorSpace }

/-- A view by what stands for it (tables 309 and 311; 13.6.2: 0x9b950ab1, 0x25d41a8c): itself, its place, its inner name, or `F`, `L` and
`D`. -/
def Model.view? (model : Model) (place : Place) (limits : Limits) (object : Object) : Except Stop (Option View) :=
  let byName (name : ByteArray) : Option View := model.views.find? (·.internalName == textOf name)
  match place.follow object with
  | .integer n => return (Object.integer n).natural?.bind (model.views[·]?)
  | .string name => return byName name
  | .name "F" => return model.views.head?
  | .name "L" => return model.views.getLast?
  | .name _ => match model.default with
    | some own => match place.follow own with
      | .integer n => return (Object.integer n).natural?.bind (model.views[·]?)
      | .string name => return byName name
      | .name "L" => return model.views.getLast?
      | .dictionary _ => (View.read place limits own).map some
      | _ => return model.views.head?
    | none => return model.views.head?
  | .dictionary _ => (View.read place limits object).map some
  | _ => return none

/-- The view to begin with (0xb1924c0e; 13.6.1, 0x87fe0406; table 309, 0x1c770f4d): that of the annotation, then that of the stream, then
that of the model. -/
def Model.firstView? (model : Model) (place : Place) (limits : Limits) (ofAnnotation : Option Object) : Except Stop (Option View) := do
  let own ← [ofAnnotation, model.default].reduceOption.findSomeM? (model.view? place limits)
  return own <|> model.views.head?

/-! ## An annotation with a model (13.6.2, table 309) -/

/-- What a model does (13.6.2: 0x7175729e, 0x36ed7807): it is not there yet, it is there and stands still, or scripts move it. -/
inductive Life where
  | uninstantiated
  | instantiated
  | live
deriving Repr, DecidableEq, Inhabited

/-- When an annotation begins and ends to show its model, and what that does then (0xd8a487e7, 0x04e90afb, 0xff77ef3c, 0x60995bdf; tables
309 and 310: 0x4ea4b2c7, 0x5a1bdfe2, 0xbb335083, 0xfd406c12, 0x4c4eb56a, 0xe495b3db, 0xb7506844, 0x5a019cd2, 0x90ffea8b, 0x9751efe1,
0xf876d369, 0x995e5fe0, 0x89b1fb1c, 0xeeb49e3b; 13.6.2: 0x00521d06, 0xfc82d17d; table 310: 0xf62626fe, 0x5c5fe398, 0x5e6587d6, 0xd0c45c8e,
0xbeeac35d, 0x0ed94f80). -/
structure Activation where
  /-- `PO` with the page, `PV` when it is seen, `XA` when somebody asks; and `PC`, `PI`, `XD` for the end. -/
  starts : String
  stops : String
  lifeWhenActive : Life
  lifeAfterwards : Life
  hasToolbar : Bool
  hasTree : Bool
  isWindowed : Bool
  isTransparent : Bool
deriving Repr, DecidableEq, Inhabited

def Activation.read (place : Place) (entries : Dictionary) : Activation :=
  let get := Gen.Activation3D.get place entries
  let life (entry : Entry) (default : Life) : Life := match nameIn (get entry) with
    | "U" => .uninstantiated
    | "I" => .instantiated
    | "L" => .live
    | _ => default
  { starts := nameIn (get Gen.Activation3D.A) "XA", stops := nameIn (get Gen.Activation3D.D) "PI"
    lifeWhenActive := life Gen.Activation3D.AIS .live, lifeAfterwards := life Gen.Activation3D.DIS .uninstantiated
    hasToolbar := get Gen.Activation3D.TB != some (.boolean false), hasTree := flagOf (get Gen.Activation3D.NP)
    isWindowed := nameIn (get Gen.Activation3D.Style) == "Windowed"
    isTransparent := flagOf (get Gen.Activation3D.Transparent) }

/-- Whether it shows its model for a page that is open or seen: on paper what `XA` has is never shown (0xb7506844). -/
def Activation.isActive (activation : Activation) (isOpen isSeen isAsked isPrinting : Bool) : Bool :=
  if isPrinting then activation.starts != "XA"
  else match activation.starts with
    | "PO" => isOpen || isAsked
    | "PV" => isSeen || isAsked
    | _ => isAsked

/-- The state of a model that several annotations share (0xd79a38d6, 0x794b59ed, 0x7274e343, 0x9285b0af; 13.6.3.3: 0x22840496, 0x898bcee7):
the liveliest that one of them wants which is active. -/
def lifeOf (active : List Activation) : Life :=
  let wanted := active.map (·.lifeWhenActive)
  if wanted.contains .live then .live else if wanted.contains .instantiated then .instantiated else .uninstantiated

/-- An annotation of the type `3D` (0x3ab35c4d, 0xbe77af19). -/
structure Scene where
  model : Object
  /-- What the model is known by: all annotations with one reference dictionary have the same one, and one that names the stream has its own
  (13.6.3.3: 0x871b310a, 0x6b68893a, 0x248a3644, 0x22840496). -/
  sharedAs : Option (Nat × Nat)
  view : Option Object
  activation : Activation
  isInteractive : Bool
  /-- Where the model is drawn, from the middle of the annotation (0x6d34d0f9, 0xf813acd2; 13.6.1, 0xe400a664; table 309: 0xab3da640,
  0xe0d087da). -/
  box : Rectangle
  units : Dictionary

def Scene.read? (place : Place) (annotation : Annotation) : Option Scene := do
  let get := Gen.Annotation3D.get place annotation.entries
  let own ← place.find? annotation.entries "3DD"
  let (model, sharedAs) := match place.follow own with
    | .dictionary reference => ((place.find? reference "3DD").getD .null, place.identifier? own)
    | _ => (own, none)
  let (w, h) := (annotation.area.width, annotation.area.height)
  let whole : Rectangle := ⟨-w / 2, -h / 2, w / 2, h / 2⟩
  return { model, sharedAs, view := place.find? annotation.entries "3DV"
           activation := Activation.read place (((get Gen.Annotation3D.«3DA»).map Object.entries).getD [])
           isInteractive := get Gen.Annotation3D.«3DI» != some (.boolean false)
           box := (((get Gen.Annotation3D.«3DB»).bind place.rectangle?).getD whole).intersection whole
           units := ((get Gen.Annotation3D.«3DU»).map Object.entries).getD [] }

/-- Whether a comment on a view is seen (13.6.6: 0x02a8678c, 0x40bef8bf, 0x629c9e5d; table 324: 0xfe88666b, 0xb6923b64, 0x2c1e9e64,
0x1fc0d19f, 0xa5942db4), and whether the model is still the one that it was made for; the viewer says it where that is not so. The
annotation of the model is there itself, or by the name that it has on its page. -/
def commentState (place : Place) (data : Dictionary) (annotation : Annotation) (current : Option (Nat × Nat)) (model : ByteArray)
    : Bool × Option Bool :=
  let isFor := (place.find? data "3DA").any fun own => match place.follow own with
    | .string name => annotation.uniqueName? place = some name
    | object => if annotation.identifier.isSome then place.identifier? own = annotation.identifier
      else (Object.dictionary object.entries).saysSame (.dictionary annotation.entries)
  let isView := (place.find? data "3DV").all fun view => (place.identifier? view).isNone || place.identifier? view = current
  (isFor && isView, match (place.find? data "MD5").map place.follow with
    | some (.string sum) => some (sum = Crypto.Md5.digest { bytes := model })
    | _ => none)

/-! ## Measurements (13.6.7) -/

/-- The units of a model (13.6.7.2: 0x6555aa5e, 0xba4bd30a, 0x3cff9c6f, 0x54f81be7, 0x49833f2b, 0xf52bf682, 0xbd231647, 0x69365794; table
325: 0x7a809adc, 0x66b0b86f, 0xbc6a321a, 0x7e52f544, 0xc1aec477, 0xd7bcb8e2): their name, and by what a length of the model is multiplied.
Numbers without a name say nothing. Where a user's unit has no scale of its own see `docs/spec-issues/pdf-scales-of-two-units.md`. -/
def unitsOf (place : Place) (entries : Dictionary) : String × Rat :=
  let get := Gen.Units3D.get place entries
  let text (entry : Entry) : Option String := textOf? (get entry)
  let number (entry : Entry) : Option Rat := (get entry).bind Object.number?
  let set (before : String × Rat × Rat) (name : Option String) (m n : Option Rat) (isTimes : Bool) : String × Rat × Rat := match name with
    | none => before
    | some name =>
      let (_, m₀, n₀) := before
      if isTimes then (name, m₀ * m.getD 1, n₀ * n.getD 1) else (name, m.getD m₀, n.getD n₀)
  let first := set ("Model Units", 1, 1) (text Gen.Units3D.TU) (number Gen.Units3D.TSm) (number Gen.Units3D.TSn) false
  let own := set first (text Gen.Units3D.UU) (number Gen.Units3D.USm) (number Gen.Units3D.USn) false
  let (name, m, n) := set own (text Gen.Units3D.DU) (number Gen.Units3D.DSm) (number Gen.Units3D.DSn) true
  (name, if n = 0 then 0 else m / n)

/-- Which point of a text or its box stands where a measurement has it: the corner at its left and below (13.6.7.3.2, 0xd51f0988; 13.6.7.3.3, 0xa34fc769;
13.6.7.3.4, 0xbe106e8a), the middle of its left side (13.6.7.3.5, 0xff4811ae), or that corner which is nearest to a point as the model is seen just now
(13.6.7.3.6, 0x061ccf67). -/
inductive TextPoint where
  | lowerLeft
  | leftMiddle
  | nearestTo (point : Vector)
deriving Repr, DecidableEq

/-- A measurement of a view, which is only seen in it (13.6.7.1: 0xd0544791, 0xe3861be9; table 326, 0x7952bf4f): what is drawn for it in the
space of the model, and its text (0x92c92a21, 0x896dcfc5; table 327, 0x131be79a). -/
structure Measurement where
  /-- `LD3`, `PD3`, `AD3`, `RD3` or `3DC`. -/
  type : String
  color : List Rat
  points : List Vector
  lines : List (Vector × Vector)
  /-- Arcs, each around a point from one place to another. -/
  arcs : List (Vector × Vector × Vector)
  /-- Where the text begins, and the directions to its right and up. -/
  text : String
  textAt : Vector
  textRight : Vector
  textUp : Vector
  /-- What of the text stands there. -/
  textPoint : TextPoint := .lowerLeft
  /-- In points of the page, however large the model is there. -/
  textSize : Rat
  /-- How far the text is from `textAt` along `textRight`, in points of the page as its size, with a line to there (table 330, 0x6d91d275; 13.6.7.3.5:
  0xcd654372, 0xf1860a8b). -/
  extension : Rat := 0
  /-- For a comment: how many characters its first line has, and how many lines there are (table 331: 0x9a636884, 0x13a52207). How the text
  runs in them is the viewer's. -/
  textBox : Option (Nat × Nat) := none
  /-- The nodes that have to be there and seen. -/
  nodes : List String
  /-- What a viewer that lists measurements calls it, or nothing where it has to find a name (table 326: 0x1809120c, 0x16e2d975). -/
  name : Option String := none
  /-- The comment about it, which is an annotation of its own (tables 327 to 331, 0x8f4f55ab). -/
  comment : Option (Nat × Nat) := none

/-- The measurement that an annotation is a comment on, by the data that it has from elsewhere (table 332, 0x0e0a6014). -/
def commentedMeasurement? (place : Place) (data : Dictionary) : Option (Nat × Nat) :=
  if nameIn (Gen.ProjectionExternalData.get place data Gen.ProjectionExternalData.Subtype) == "3DM" then
    (Gen.ProjectionExternalData.M3DREF.own? place data).bind fun _ => (place.find? data "M3DREF").bind place.identifier?
  else none

/-- The direction up for a text: across its own direction in the plane, on the side that `TY` says (13.6.7.3.2: 0xbf765d32, 0xd73e0de3,
0x22594d2b). -/
def upFor (plane right wanted : Vector) : Vector := let y := plane.cross right; if y.dot wanted < 0 then y.times (-1) else y

/-- Where two lines meet that begin at two points: the place on the first one that is nearest to the second (13.6.7.3.3, 0x402ea328). -/
def meeting? (a u b v : Vector) : Option Vector :=
  let n := u.cross v
  let size := n.dot n
  if size = 0 then none else some (a.plus (u.times (((b.minus a).cross v).dot n / size)))

/-- A measurement as it is drawn (13.6.7.3.2 to 13.6.7.3.6; Figure 105, Figure 106, Figure 107, Figure 108, Figure 109, Figure 110, Figure
111, Figure 112, Figure 113; table 330, 0x9653f260; table 331, 0xb1c9978f). -/
def Measurement.read? (place : Place) (entries : Dictionary) : Option Measurement := do
  let type := nameIn ((place.find? entries "Subtype").map place.follow)
  let table ← [("LD3", Gen.LinearMeasurement3D), ("PD3", Gen.PerpendicularMeasurement3D), ("AD3", Gen.AngularMeasurement3D),
    ("RD3", Gen.RadialMeasurement3D), ("3DC", Gen.CommentNote3D)].lookup type
  let get (key : String) : Option Object := table.value? place entries key
  let vector (key : String) : Option Vector := ((get key).bind (Function.numbers? place)).bind Vector.of?
  let number (key : String) : Option Rat := (get key).bind Object.number?
  let text (key : String) : String := (textOf? (get key)).getD ""
  let color := ((get "C").bind (Function.numbers? place)).getD []
  let digits := match get "P" with | some (.integer n) => n.toNat | _ => 0
  let value : String := match number "V" with
    | some v =>
      let n := (v * 10 ^ digits + 1 / 2).floor
      let part := toString (n.natAbs % 10 ^ digits)
      (if n < 0 then "-" else "") ++ toString (n.natAbs / 10 ^ digits) ++ if digits = 0 then ""
        else "." ++ String.ofList (List.replicate (digits - part.length) '0') ++ part
    | none => ""
  let said (label : String) : String := " ".intercalate ([value ++ (if label == "" then "" else " " ++ label), text "UT"].filter (· != ""))
  let plane := (vector "AP").getD ⟨0, 0, 1⟩
  let at' ← vector "TP"
  let up (right : Vector) : Vector := upFor plane right ((vector "TY").getD ⟨0, 1, 0⟩)
  let nodes := ["N1", "N2"].filterMap fun key => let name := text key; if name == "" then none else some name
  let base : Measurement := { type, color, points := [], lines := [], arcs := [], text := said (text "U"), textAt := at'
                              textRight := (vector "TX").getD ⟨1, 0, 0⟩, textUp := up ((vector "TX").getD ⟨1, 0, 0⟩)
                              textSize := (number "TS").getD 0, nodes, name := textOf? (get "TRL")
                              comment := (place.find? entries "S").bind place.identifier? }
  -- An extra line where the text is beyond one of two points.
  let beyond (p q : Vector) : List (Vector × Vector) :=
    let way := q.minus p
    let t := if way.dot way = 0 then 0 else (at'.minus p).dot way / way.dot way
    if t < 0 then [(p, p.plus (way.times t))] else if 1 < t then [(q, p.plus (way.times t))] else []
  match type with
  | "LD3" =>
    let (p, q) := (← vector "A1", ← vector "A2")
    some { base with points := [p, q], lines := (p, q) :: beyond p q, textRight := q.minus p, textUp := up (q.minus p) }
  | "PD3" =>
    let (p, q, d) := (← vector "A1", ← vector "A2", ← vector "D1")
    -- The line that is measured goes through the text, across the two that lead to it.
    let across := plane.cross d
    let (a, b) := (← meeting? p d at' across, ← meeting? q d at' across)
    let right := if (b.minus a).dot (q.minus p) < 0 then a.minus b else b.minus a
    some { base with points := [p, q], lines := [(p, a), (q, b), (a, b)] ++ beyond a b, textRight := right, textUp := up right }
  | "AD3" =>
    let (p, q, d, e) := (← vector "A1", ← vector "A2", ← vector "D1", ← vector "D2")
    let center ← meeting? p d q e
    let radius := (at'.minus center).length
    let ending (way : Vector) : Vector := if way.length = 0 then center else center.plus (way.times (radius / way.length))
    let isDegrees := flagOf (get "DR")
    -- A text outside of the angle is connected with the end of the arc that is nearer to it.
    let side (a b : Vector) : Rat := (a.cross b).dot plane
    let way := at'.minus center
    let isInside := 0 ≤ side d way * side d e && 0 ≤ side e way * side e d
    let near := if way.dot d * e.length < way.dot e * d.length then ending e else ending d
    some { base with points := [p, q], lines := [(p, ending d), (q, ending e)] ++ (if isInside then [] else [(near, at')])
                     arcs := [(center, ending d, ending e)], text := said (if isDegrees then "°" else "rad") }
  | "RD3" =>
    let (center, q) := (← vector "A1", ← vector "A2")
    let radius := (q.minus center).length
    let way := at'.minus center
    let tip := if way.length = 0 then q else center.plus (way.times (radius / way.length))
    let isRadius := flagOf (get "R")
    let shows := flagOf (get "SC")
    -- Where the arrow points beside the arc that is measured, another one leads there from its nearer end (Figure 113): the arc is on the
    -- side of its chord that `A2` is on.
    let beside : List (Vector × Vector × Vector) := match vector "A3", vector "A4" with
      | some first, some last =>
        let side (p : Vector) : Rat := ((p.minus first).cross (last.minus first)).dot plane
        let isNearFirst := (tip.minus first).dot (tip.minus first) ≤ (tip.minus last).dot (tip.minus last)
        if side tip * side q < 0 then [(center, if isNearFirst then first else last, tip)] else []
      | _, _ => []
    some { base with points := [], lines := [(at', tip)], textPoint := .leftMiddle, extension := (number "EL").getD 0
                     text := (if isRadius then "R" else "⌀") ++ said (text "U")
                     arcs := (if shows then [(center, (vector "A3").getD q, (vector "A4").getD q)] else []) ++ beside }
  | "3DC" =>
    let p ← vector "A1"
    some { base with points := [p], lines := [(p, at')], text := text "UT", textPoint := .nearestTo p
                     textBox := match (get "TB").bind (Function.numbers? place) with
                       | some [x, y] => some (x.floor.toNat, y.floor.toNat)
                       | _ => none }
  | _ => none

/-! ## Rich media (13.7) -/

/-- What an annotation shows (13.7.2; tables 333 to 343: 0xd4c50022, 0x95511966, 0x5061b5f4, 0x928ade82, 0x65816578, 0x7be97bef, 0x3db0fab2,
0x4a20a80d, 0x00b5eaa1, 0x32e4fa4b, 0xef7b6e66, 0xf5e10c9e, 0x3cbc85e0, 0x9ae00760, 0x0f14f4c3, 0xea439674; 13.7.2.2.5, 0x06dc6bf4;
13.7.2.2.6, 0x932a3d38). -/
structure RichMedia where
  /-- Files by their names (13.7.2.3.2: 0x51a8c6b1, 0xf693deed). -/
  assets : List (String × FileSpecification)
  /-- `3D`, `Flash`, `Sound` or `Video`, and the parts with the type and the file of each. The type of the first part is that of all where
  nothing is said. -/
  type : String
  parts : List ((Nat × Nat) × String × Option FileSpecification)
  view : Option View
  views : List View
  /-- Scripts that run one after the other when it begins (13.7.2.2.2, 0xe6208054). -/
  scripts : List FileSpecification
  motion : Motion
  /-- `XA`, `PO` or `PV`, and `XD`, `PC` or `PI`. -/
  starts : String
  stops : String
  isWindowed : Bool
  isTransparent : Bool
  hasNavigation : Bool
  hasToolbar : Bool
  /-- A click for a menu is for what plays, and not for the viewer. -/
  givesClicks : Bool
  /-- The configuration that it begins with, and all that there are, by their names (table 342, 0x863af99a). -/
  configuration : Option String
  configurations : List String

/-- What the media type of a file is called here. -/
def typeOf (mediaType : String) : String :=
  if mediaType.startsWith "model/" then "3D" else if mediaType.startsWith "audio/" then "Sound"
  else if mediaType.startsWith "video/" then "Video" else if mediaType == "application/x-shockwave-flash" then "Flash" else ""

def RichMedia.read (place : Place) (limits : Limits) (annotation : Annotation) : Except Stop RichMedia := do
  let part (entries : Dictionary) (key : String) : Dictionary := (((place.find? entries key).map place.follow).map Object.entries).getD []
  let list (entries : Dictionary) (key : String) : List Object := match (place.find? entries key).map place.follow with
    | some (.array items) => items
    | _ => []
  let (content, settings) := (part annotation.entries "RichMediaContent", part annotation.entries "RichMediaSettings")
  let (activation, deactivation) := (part settings "Activation", part settings "Deactivation")
  let presentation := part activation "Presentation"
  -- 13.7.2.3.3, 0xa5f1a31d
  let configuration : Dictionary := match (place.find? activation "Configuration").map place.follow with
    | some (.dictionary own) => own
    | _ => ((list content "Configurations").head?.map fun object => (place.follow object).entries).getD []
  let parts := (list configuration "Instances").filterMap fun object => do
    let entries := (place.follow object).entries
    let file := (place.find? entries "Asset").bind place.fileSpecification?
    let mediaType := ((file.bind (·.embedded)).bind (·.mediaType? place)).getD ""
    return (← place.identifier? object, nameIn ((place.find? entries "Subtype").map place.follow) (typeOf mediaType), file)
  let type := nameIn ((place.find? configuration "Subtype").map place.follow) ((parts.head?.map (·.2.1)).getD "")
  let views ← (list content "Views").mapM (View.read place limits)
  let ownView ← (place.find? activation "View").mapM (View.read place limits)
  let get := Gen.RichMediaPresentation.get place presentation
  return {
    assets := (← place.namesIn content "Assets").filterMap fun (name, object) => (place.fileSpecification? object).map (textOf name, ·)
    type, parts, views
    -- 13.7.2.2.2: 0xbe451643, 0x977068d3; table 341, 0x4a6a404a
    view := ownView <|> views.head?
    scripts := (list activation "Scripts").filterMap place.fileSpecification?
    motion := Motion.read place (part activation "Animation") true
    starts := nameIn ((place.find? activation "Condition").map place.follow) "XA"
    stops := nameIn ((place.find? deactivation "Condition").map place.follow) "XD"
    isWindowed := nameIn (get Gen.RichMediaPresentation.Style) == "Windowed"
    isTransparent := flagOf (get Gen.RichMediaPresentation.Transparent)
    hasNavigation := flagOf (get Gen.RichMediaPresentation.NavigationPane)
    hasToolbar := match (place.find? presentation "Toolbar").map place.follow with | some (.boolean b) => b | _ => type == "3D"
    givesClicks := flagOf (get Gen.RichMediaPresentation.PassContextClick)
    configuration := nameOf configuration
    configurations := (list content "Configurations").filterMap fun object => nameOf (place.follow object).entries }
where
  nameOf (configuration : Dictionary) : Option String :=
    textOf? (Gen.RichMediaConfiguration.get place configuration Gen.RichMediaConfiguration.Name)

/-- The window of rich media (13.7.2.2.6: 0x0ecd18c6, 0x8d1bc857, 0xd7adf10c, 0xf1f526f5; table 339: 0x23d7da53, 0xbd8a4983; table 340:
0x784ef0db, 0x6d91f75c, 0x23232591, 0xb396f71b): a rectangle in a part of the screen with y downwards, in units of the page that never grow
or turn with it. For a language that is read from the right, by the `Lang` of the catalog, the near side is the right one (0x842272aa, 0xd522636e, 0x999d6540,
0xbf548601, 0x24b2555b). -/
def richWindow (place : Place) (presentation : Dictionary) (area : Rectangle) (isRightToLeft : Bool) : Rectangle :=
  let part (entries : Dictionary) (key : String) : Dictionary := (((place.find? entries key).map place.follow).map Object.entries).getD []
  let window := part presentation "Window"
  let size (key : String) (default least greatest : Rat) : Rat :=
    let own := part window key
    let number (key : String) (default : Rat) : Rat := (((place.find? own key).map place.follow).bind Object.number?).getD default
    max (number "Min" least) (min (number "Max" greatest) (number "Default" default))
  let (w, h) := (min (size "Width" 288 72 576) area.width, min (size "Height" 216 72 432) area.height)
  let position := part window "Position"
  let get := Gen.RichMediaPosition.get place position
  let along (align : String) (offset start length own : Rat) (isTurned : Bool) : Rat :=
    let near := match align with | "Far" => length - own - offset | "Center" => (length - own) / 2 + offset | _ => offset
    let near := max 0 (min (length - own) near)
    start + if isTurned then length - own - near else near
  let offset (entry : Entry) : Rat := ((get entry).bind Object.number?).getD 18
  let x :=
    along (nameIn (get Gen.RichMediaPosition.HAlign) "Far") (offset Gen.RichMediaPosition.HOffset) area.left area.width w isRightToLeft
  let y := along (nameIn (get Gen.RichMediaPosition.VAlign) "Near") (offset Gen.RichMediaPosition.VOffset) area.bottom area.height h false
  ⟨x, y, x + w, y + h⟩

/-- Whether a name is one of a file among the assets (13.7.2.3.2: 0xe5fcb874, 0x6593efeb, 0xc5b8e84f, 0x2a0b6127, 0x3b3cc034). -/
def isAssetName (name : String) : Bool :=
  let characters := name.toList
  !characters.isEmpty && characters.length ≤ 255 && characters.all (fun c => c.toNat != 0 && ![':', '*', '"', '<', '>', '|'].contains c)
      && characters.getLast? != some '.'

/-- The state of the parts for a view that is made: what each of them answers when it is asked, if that is a text (13.7.2.3.6.2: 0x66bf073e,
0x17238e78). Later each gets it back (13.7.2.3.6.3, 0xfcfb7fc5). -/
def stateFor (parts : List (Nat × Nat)) (ask : Nat × Nat → Option String) : List ((Nat × Nat) × String) :=
  parts.filterMap fun part => (ask part).map (part, ·)

end Model

end Pdf
