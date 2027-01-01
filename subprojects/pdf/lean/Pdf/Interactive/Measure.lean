import Pdf.Interactive.View

/-!
# Measures, places on the earth, and what a document needs (ISO 32000-2, 12.9 to 12.11)

A drawing can say how long things really are: how many units of something a unit of its space is, and how such a number is written.

Told to whoever writes files: 12.10.3: 0x070474e0, 0xa8b7ded6; 12.10.4: 0xb5b964e3, 0x4fb621f0; 12.11.2, 0x37dcefc7; 12.11.4: 0x36cb2bd8,
0xe62175ca; 12.11.5, 0xd08eecdf; tables 267 and 268: 0x76b4770b, 0x1761b028, 0x2fcca243; tables 270 and 272: 0x42d1d9ee, 0xc3c8b8a3,
0x107ae492; table 275: 0xd89d4cf7, 0xa934ada0.
-/

namespace Pdf

/-- One unit, and how a number of it is written (0x74330ed0, 0x2b6fdf92; table 268). -/
structure NumberFormat where
  label : String
  /-- How many of this unit a part of the one before it is (0xa54be4fe). -/
  factor : Rat
  /-- `D`, `F`, `R` or `T`: decimal, as a fraction, rounded or cut off. -/
  fraction : String
  /-- The precision or the denominator (0x45e76221, 0x4e678b52, 0x2454c3b2), and whether it stays as it is. -/
  precision : Nat
  isFixed : Bool
  /-- Between thousands, and between the whole and its parts (0x24bab7bd, 0x68a21244, 0xa81030a6, 0xa5a1cc79). -/
  thousands : String
  point : String
  /-- Before and behind the label (0x84926a00, 0xc4ce9e82), which stands before the number or behind it (0xf79dba25). -/
  before : String
  behind : String
  isPrefix : Bool
deriving Repr, DecidableEq, Inhabited

namespace NumberFormat

def read (place : Place) (entries : Dictionary) : NumberFormat :=
  let get := Gen.NumberFormat.get place entries
  let fraction := nameIn (get Gen.NumberFormat.F) "D"
  let point := (textOf? (get Gen.NumberFormat.RD)).getD "."
  { label := (textOf? (get Gen.NumberFormat.U)).getD "", factor := ((get Gen.NumberFormat.C).bind Object.number?).getD 1, fraction
    precision := match (place.find? entries "D").map place.follow with
      | some (.integer n) => max 1 n.toNat
      | _ => if fraction == "F" then 16 else 100
    isFixed := flagOf (get Gen.NumberFormat.FD), thousands := (textOf? (get Gen.NumberFormat.RT)).getD ",", point := if point == "" then "."
      else point
    before := (textOf? (get Gen.NumberFormat.PS)).getD " ", behind := (textOf? (get Gen.NumberFormat.SS)).getD " "
    isPrefix := nameIn (get Gen.NumberFormat.O) == "P" }

/-- A whole number with something between its thousands. -/
def grouped (separator : String) (n : Nat) : String :=
  let digits := (toString n).toList
  let first := digits.length % 3
  let rec groups : List Char → List String
    | a :: b :: c :: rest => String.ofList [a, b, c] :: groups rest
    | _ => []
  separator.intercalate ((if first = 0 then [] else [String.ofList (digits.take first)]) ++ groups (digits.drop first))

/-- A number with its label, whose spaces are around it first. -/
def labelled (format : NumberFormat) (number : String) : String :=
  let label := format.before ++ format.label ++ format.behind
  if format.isPrefix then label ++ number else number ++ label

/-- How many decimal digits a part of a precision needs (table 268, 0x4e678b52): 1 for 10, 2 for 100, 2 for the twentieths of 20, and for one whose
parts go on without an end, such as 30, as many as it has itself. -/
def places (precision : Nat) : Nat :=
  ((List.range (precision.log2 + 1)).find? fun n => 10 ^ n % precision = 0).getD (toString precision).length

/-- The last number of a chain, with its fraction (step d). One that isn't a part of the next lower unit is rounded to the nearest part of the
precision (0x45e76221, 0x4e678b52), which can be one that is no power of 10. -/
def last (format : NumberFormat) (x : Rat) : String :=
  match format.fraction with
  | "R" => grouped format.thousands (x + 1 / 2).floor.toNat
  | "T" => grouped format.thousands x.floor.toNat
  | "F" =>
    let n := (x * format.precision + 1 / 2).floor.toNat
    let (whole, part) := (n / format.precision, n % format.precision)
    let divisor := if format.isFixed then 1 else Nat.gcd part format.precision
    if part = 0 then grouped format.thousands whole
    else (if whole = 0 then "" else grouped format.thousands whole ++ " ") ++ s!"{part / divisor}/{format.precision / divisor}"
  | _ =>
    let n := (x * format.precision + 1 / 2).floor.toNat
    let (whole, part) := (n / format.precision, n % format.precision)
    let places := places format.precision
    let digits := toString ((part * 10 ^ places + format.precision / 2) / format.precision)
    let all := String.ofList (List.replicate (places - digits.length) '0') ++ digits
    let shown := if format.isFixed then all else String.ofList (all.toList.reverse.dropWhile (· == '0')).reverse
    if shown == "" || places = 0 then grouped format.thousands whole else grouped format.thousands whole ++ format.point ++ shown

/-- A value in some units, the largest first (12.9.2; 12.9.1: 0x2ea36640, 0xfd65a90b, 0xdd060f7b, 0x9922677f): of each unit as many as are
whole, and of the rest so many of the next one, until nothing is left or no unit is. -/
def textOfPositive : List NumberFormat → Rat → String
  | [], _ => ""
  | format :: rest, value =>
    let x := value * format.factor
    let whole := x.floor
    if x = whole then format.labelled (grouped format.thousands whole.toNat)
    else if rest.isEmpty then format.labelled (format.last x)
    else format.labelled (grouped format.thousands whole.toNat) ++ textOfPositive rest (x - whole)

/-- The same for any value: one below 0, such as the slope of a line that falls, has a minus in front of all of it, which the text doesn't say
(`docs/open-points.md`). -/
def text (formats : List NumberFormat) (value : Rat) : String :=
  if value < 0 && !formats.isEmpty then "-" ++ textOfPositive formats (-value) else textOfPositive formats value

/-- spec 070 FR16: the example of 12.9.2. -/
theorem miles_and_feet :
    let mile : NumberFormat := ⟨"mi", 1, "D", 100, false, ",", ".", " ", " ", false⟩
    let foot : NumberFormat := ⟨"ft", 5280, "D", 100, false, ",", ".", " ", " ", false⟩
    text [mile, foot] (4505 / 1000) = "4 mi 2,666.4 ft " ∧ text [mile, foot] 3 = "3 mi " ∧ text [mile] (4505 / 1000) = "4.51 mi "
        ∧ text [{ foot with fraction := "F", precision := 8 }] (1 / 5280 * (9 / 4)) = "2 1/4 ft " := by
  decide +kernel

/-- spec 070 FR16: a precision that is a multiple of 10 and no power of it is one all the same (table 268): twentieths, fiftieths, and thirtieths, which have
no end; and a value below 0 has its sign. -/
theorem precisions_are_parts :
    let unit (precision : Nat) (isFixed : Bool) : NumberFormat := ⟨"u", 1, "D", precision, isFixed, ",", ".", "", "", false⟩
    text [unit 20 false] (3 / 2) = "1.5u" ∧ text [unit 50 false] (3 / 2) = "1.5u" ∧ text [unit 20 true] (27 / 25) = "1.10u"
        ∧ text [unit 30 false] (1 / 30) = "0.03u" ∧ text [unit 1 false] (3 / 2) = "2u" ∧ text [unit 1000 false] (1 / 16) = "0.063u"
        ∧ text [unit 100 false] (-5 / 2) = "-2.5u" := by decide +kernel

end NumberFormat

/-- The units of an array. -/
def formats (place : Place) (object : Option Object) : List NumberFormat := match object with
  | some (.array items) => items.map fun item => NumberFormat.read place (place.follow item).entries
  | _ => []

/-- A rectilinear measure (12.9.1: 0x36c978f0, 0x3686501c, 0x9f07c7da, 0x31ffde5c; table 267). -/
structure Measure where
  scale : String
  x : List NumberFormat
  /-- Those of `x` where nothing else is said (0xb6e49d44). -/
  y : List NumberFormat
  distance : List NumberFormat
  area : List NumberFormat
  angle : List NumberFormat
  slope : List NumberFormat
  /-- In default user space (0x68df9506), and from there to the right and up as the viewport says (0x6a228238). -/
  origin : Raster.Point
  /-- How many of the largest unit along x one along y is, or `none` where they are not the same kind (0xfb80fa50; table 267: 0xef88fdb7,
  0x62696337). -/
  yToX : Option Rat
deriving Repr, Inhabited

namespace Measure

/-- The directions of a viewport: the corner that is named first is where both axes begin (table 265: 0x881a3506, 0xc3085363; table 267,
0x22ed3476). -/
structure Axes where
  start : Raster.Point
  toRight : Bool
  toTop : Bool
deriving Repr, Inhabited

def read (place : Place) (entries : Dictionary) (axes : Axes) : Measure :=
  let get := Gen.RectilinearMeasure.get place entries
  let (x, y) := (formats place (get Gen.RectilinearMeasure.X), formats place ((place.find? entries "Y").map place.follow))
  { scale := (textOf? (get Gen.RectilinearMeasure.R)).getD "", x, y := if y.isEmpty then x else y
    distance := formats place (get Gen.RectilinearMeasure.D)
    area := formats place (get Gen.RectilinearMeasure.A), angle := formats place (get Gen.RectilinearMeasure.T)
    slope := formats place (get Gen.RectilinearMeasure.S)
    origin := match (get Gen.RectilinearMeasure.O).bind (Function.numbers? place) with | some [x, y] => ⟨x, y⟩ | _ => axes.start
    yToX := if y.isEmpty then some 1 else (get Gen.RectilinearMeasure.CYX).bind Object.number? }

def factorOf (formats : List NumberFormat) : Rat := (formats.head?.map (·.factor)).getD 1

/-- A step in user space in the largest units of both axes (table 267: 0x61044337, 0xabdbf228, 0x3fee84a3). -/
def units (measure : Measure) (dx dy : Rat) : Rat × Rat := (dx * factorOf measure.x, dy * factorOf measure.y)

/-- The place of a point in the coordinates of the measure. -/
def coordinates (measure : Measure) (axes : Axes) (p : Raster.Point) : Rat × Rat :=
  let (x, y) := measure.units (p.x - measure.origin.x) (p.y - measure.origin.y)
  (if axes.toRight then x else -x, if axes.toTop then y else -y)

/-- How long a way through some points is, in the largest unit along x (table 267: 0x1e0ceeb1, 0x6659d8a4). -/
def length? (measure : Measure) (points : List Raster.Point) : Option Rat := do
  let c ← measure.yToX
  let steps := points.zip (points.drop 1)
  return (steps.map fun (p, q) =>
    let (dx, dy) := measure.units (q.x - p.x) (q.y - p.y)
    Function.root (dx * dx + dy * c * (dy * c))).sum

/-- The area inside of some points, in squares of the largest unit along x (table 267: 0x78a1ec0f, 0x37e9d86a). -/
def areaOf? (measure : Measure) (points : List Raster.Point) : Option Rat := do
  let c ← measure.yToX
  let sides := points.zip (points.drop 1 ++ points.take 1)
  let twice : Rat := (sides.map fun (p, q) => p.x * q.y - q.x * p.y).sum
  return (if twice < 0 then -twice else twice) / 2 * factorOf measure.x * factorOf measure.y * c

/-- How much a line rises: units along y for one along x (table 267: 0x66314a04, 0x5dde5f1a). There is none for one that goes straight
up. -/
def slopeOf? (measure : Measure) (p q : Raster.Point) : Option Rat :=
  let (dx, dy) := measure.units (q.x - p.x) (q.y - p.y)
  if dx = 0 then none else some (dy / dx)

/-- The angle between two directions, in degrees, with the units of both axes made alike (table 267: 0x6793f53c, 0x53c12ddc). `degrees` is
the angle of a direction. -/
def angleBetween? (measure : Measure) (degrees : Rat → Rat → Rat) (corner p q : Raster.Point) : Option Rat := do
  let c ← measure.yToX
  let along (p : Raster.Point) : Rat := let (dx, dy) := measure.units (p.x - corner.x) (p.y - corner.y); degrees dx (dy * c)
  let turn := along q - along p
  return if turn < 0 then turn + 360 else turn

end Measure

/-- A part of a page with a measure of its own (0x301c8e5f; table 265: 0xb1e216ef, 0x08637645; table 31, 0xd94a5ef8). -/
structure Viewport where
  name : String
  box : Rectangle
  axes : Measure.Axes
  measure : Dictionary
  points : List Object

/-- The viewports of a page, in the order in which they are drawn (0x124ebffa). -/
def Page.viewports (page : Page) (file : File) : List Viewport :=
  let place := page.place file
  match page.get file Gen.Page.VP with
  | some (.array items) => items.filterMap fun item => do
    let entries := (place.follow item).entries
    let get := Gen.Viewport.get place entries
    let object ← get Gen.Viewport.BBox
    let box ← place.rectangle? object
    let axes : Measure.Axes := match Function.numbers? place object with
      | some [x₀, y₀, x₁, y₁] => ⟨⟨x₀, y₀⟩, decide (x₀ ≤ x₁), decide (y₀ ≤ y₁)⟩
      | _ => default
    return { name := (textOf? (get Gen.Viewport.Name)).getD "", box, axes
             measure := ((get Gen.Viewport.Measure).map Object.entries).getD []
             points := match get Gen.Viewport.PtData with | some (.array items) => items | some one => [one] | none => [] }
  | _ => []

/-- The viewport of a point: the last one that has it (0x9007c6a4). What is measured across several of them has the measure of its first
point (0xcb222816). -/
def viewportAt? (viewports : List Viewport) (p : Raster.Point) : Option Viewport := viewports.reverse.find? (·.box.has p)

/-- Whether a measure is one of the earth, and not one of lengths along two axes, which it is where nothing is said (table 266: 0xb39e3ac1,
0x8928dea8, 0x831cfec6). -/
def isOfEarth (place : Place) (measure : Dictionary) : Bool :=
  nameIn (Gen.Measure.get place measure Gen.Measure.Subtype) == "GEO"

/-! ## Places on the earth (12.10) -/

/-- A system of coordinates, by its number in the list of EPSG or as well-known text (tables 270 and 271). -/
inductive CoordinateSystem where
  | epsg (isProjected : Bool) (code : Nat)
  | text (isProjected : Bool) (text : String)
deriving Repr, DecidableEq

def CoordinateSystem.read? (place : Place) (object : Option Object) : Option CoordinateSystem := do
  let entries := (← object).entries
  let isProjected := nameIn ((place.find? entries "Type").map place.follow) == "PROJCS"
  match (place.find? entries "EPSG").map place.follow, (place.find? entries "WKT").map place.follow with
  | some (.integer n), _ => return .epsg isProjected (← (Object.integer n).natural?)
  | _, some (.string bytes) => return .text isProjected (textOf bytes)
  | _, _ => none

/-- A measure of the earth (12.9.1, 0x6b93abbd; table 269): points of the unit square, which is the box of the viewport or the image, and
where they are (0x27aaa757, 0x317595d1, 0xfc024c63, 0xa9903d4e; in three dimensions there are three numbers for each: 0xb6f91947,
0x73da8ee5). -/
structure GeospatialMeasure where
  /-- The outline of what the points say something about (0x2d67ab15, 0xe4e2e2d9). -/
  bounds : List (Rat × Rat)
  system : Option CoordinateSystem
  /-- The one to show places in (0x94434ebf). -/
  display : Option CoordinateSystem
  units : List String
  earth : List (Rat × Rat)
  square : List (Rat × Rat)
  /-- `PCSM`, only for a projected system (0xaf594f85). -/
  matrix : Option (List Rat)

def pairsOf : List Rat → List (Rat × Rat)
  | x :: y :: rest => (x, y) :: pairsOf rest
  | _ => []

def GeospatialMeasure.read (place : Place) (entries : Dictionary) : GeospatialMeasure :=
  let get := Gen.GeospatialMeasure.get place entries
  let numbers (entry : Entry) : List Rat := ((get entry).bind (Function.numbers? place)).getD []
  let system := CoordinateSystem.read? place (get Gen.GeospatialMeasure.GCS)
  let isProjected := system.any fun | .epsg isProjected _ | .text isProjected _ => isProjected
  { bounds := pairsOf (numbers Gen.GeospatialMeasure.Bounds), system
    display := CoordinateSystem.read? place (get Gen.GeospatialMeasure.DCS)
    units := match get Gen.GeospatialMeasure.PDU with
      | some (.array items) => items.map fun item => nameIn (some (place.follow item))
      | _ => []
    earth := pairsOf (numbers Gen.GeospatialMeasure.GPTS), square := pairsOf (numbers Gen.GeospatialMeasure.LPTS)
    matrix := match numbers Gen.GeospatialMeasure.PCSM with | [] => none | m => if isProjected && m.length = 12 then some m else none }

/-- The place of a point of the unit square in the system of a measure: by the matrix, or from the three points nearest to it as if the
earth were flat between them. -/
def GeospatialMeasure.at? (measure : GeospatialMeasure) (u v : Rat) : Option (Rat × Rat) :=
  match measure.matrix with
  | some [a, b, _, d, e, _, _, _, _, x, y, _] => some (u * a + v * d + x, u * b + v * e + y)
  | _ =>
    let all := (measure.square.zip measure.earth).mergeSort fun (p, _) (q, _) =>
      (p.1 - u) * (p.1 - u) + (p.2 - v) * (p.2 - v) ≤ (q.1 - u) * (q.1 - u) + (q.2 - v) * (q.2 - v)
    match all with
    | (p, a) :: (q, b) :: rest => rest.findSome? fun (r, c) =>
      let area := (q.1 - p.1) * (r.2 - p.2) - (r.1 - p.1) * (q.2 - p.2)
      if area = 0 then none
      else
        let s := ((u - p.1) * (r.2 - p.2) - (r.1 - p.1) * (v - p.2)) / area
        let t := ((q.1 - p.1) * (v - p.2) - (u - p.1) * (q.2 - p.2)) / area
        some (a.1 + s * (b.1 - a.1) + t * (c.1 - a.1), a.2 + s * (b.2 - a.2) + t * (c.2 - a.2))
    | _ => none

/-- The same for a model or rich media (tables 309 and 333: 0xcda512c7, 0xec4a1c49): points of its own space with where they are on the earth
and how high, three numbers each (0xe0eccc5f; table 269: 0xb6f91947, 0x73da8ee5). -/
structure ModelPlaces where
  system : Option CoordinateSystem
  earth : List (Rat × Rat × Rat)
  points : List (Rat × Rat × Rat)
deriving Repr, DecidableEq

def triplesOf : List Rat → List (Rat × Rat × Rat)
  | x :: y :: z :: rest => (x, y, z) :: triplesOf rest
  | _ => []

/-- Those of an annotation, in the entry `GEO`, whose measure is one of the earth. -/
def modelPlaces? (place : Place) (annotation : Dictionary) : Option ModelPlaces := do
  let entries := (← (place.find? annotation "GEO").map place.follow).entries
  guard (isOfEarth place entries)
  let numbers (entry : Entry) : List Rat := ((Gen.GeospatialMeasure.get place entries entry).bind (Function.numbers? place)).getD []
  return { system := CoordinateSystem.read? place (Gen.GeospatialMeasure.get place entries Gen.GeospatialMeasure.GCS)
           earth := triplesOf (numbers Gen.GeospatialMeasure.GPTS), points := triplesOf (numbers Gen.GeospatialMeasure.LPTS) }

/-- Points with values, such as `LAT`, `LON` and `ALT` (12.10.5, 0x7c36f9bf; table 272): the names of the values, and one list of them for
each point. -/
def pointData (place : Place) (object : Object) : List String × List (List Object) :=
  let get := Gen.PointData.get place (place.follow object).entries
  let list (object : Option Object) : List Object := match object with | some (.array items) => items | _ => []
  ((list (get Gen.PointData.Names)).map fun name => nameIn (some (place.follow name)), (list (get Gen.PointData.XPTS)).map fun row =>
    (list (some (place.follow row))).map place.follow)


/-! ## What a document needs (12.11) -/

/-- Something that a viewer has to be able to do for a document (12.1, 0x057c037f; 12.11.1, 0xabd21828; 12.11.3, 0x3d9c2a90; tables 29 and 273:
0x7ff6e910, 0xf3c26177). -/
structure Requirement where
  type : String
  /-- A version of PDF or of another thing (12.11.4: 0x51b47f9e, 0x6f9ef619; table 273: 0xa05b17f0, 0x63a955d5; table 275: 0x56331b25,
  0x820c03f3), or an extension of a developer. -/
  version : Option (String ⊕ Dictionary)
  /-- How much is missing without it, from 0 to 100 (table 273, 0x7757e503). -/
  penalty : Nat
  /-- The scripts that would look for it themselves, and are not to run where the viewer knows better (12.11.5: 0xc46246e7, 0xe732e51e;
  tables 273 and 276: 0x8c118a5c, 0x1cd6f5de, 0x54b572dd). -/
  scripts : List String
  entries : Dictionary
  /-- What is needed for a signature or to decrypt the document, as a signature or an encryption dictionary that stands for it (table 274:
  0xe6632681, 0x4a705b93). -/
  signature : Option Dictionary := none
  encryption : Option Dictionary := none

def File.requirements (file : File) : List Requirement :=
  let place := file.place
  match Gen.Catalog.get place file.catalog Gen.Catalog.Requirements with
  | some (.array items) => items.map fun item =>
    let entries := (place.follow item).entries
    let get := Gen.Requirement.get place entries
    let handlers := match get Gen.Requirement.RH with
      | some (.array items) => items.map fun item => (place.follow item).entries
      | some one => [one.entries]
      | none => []
    let specific (entry : Entry) : Option Dictionary := (Gen.SpecificRequirement.get place entries entry).map Object.entries
    { type := nameIn (get Gen.Requirement.S), entries, signature := specific Gen.SpecificRequirement.DigSig
      encryption := specific Gen.SpecificRequirement.Encrypt
      version := match get Gen.Requirement.V with
        | some (.name name) => some (.inl name)
        | some (.dictionary own) => some (.inr own)
        | _ => none
      penalty := match get Gen.Requirement.Penalty with | some (.integer n) => min 100 n.toNat | _ => 100
      scripts := handlers.filterMap fun own =>
        let get := Gen.RequirementHandler.get place own
        if nameIn (get Gen.RequirementHandler.S) == "JS" then textOf? (get Gen.RequirementHandler.Script) else none }
  | _ => []

/-- What a viewer finds that can do some of it, before any script runs (12.11.1, 0x6f237c3f; 12.11.6, 0xc2dfa115): how much it lacks,
whether it is to go on at all (12.11.3, 0xe32326b6; 12.11.6: 0x5c3469f7, 0x0d00330e), and the scripts that are not to run. A requirement of
a type that nobody knows can't be met. What is not there is left out later as ever (0xfee51dbe). -/
def evaluate (requirements : List Requirement) (canDo : Requirement → Option Bool) : Nat × Bool × List String :=
  let lacks := (requirements.filter fun one => canDo one != some true).map (·.penalty)
  (lacks.sum, decide (lacks.sum ≤ 100), (requirements.filter fun one => (canDo one).isSome).flatMap (·.scripts))

/-- The types of requirements are those of table 275 (0xa6638731, 0x10cbf908, 0xb7f85cfe, 0x3607f0d8, 0x0a249412, 0xded738e7, 0xc3445115,
0x922a4e70). -/
def isRequirementType (name : String) : Bool := Gen.requirementTypes.any (·.name == name)

end Pdf
