import Pdf.Interactive.Measure
import Pdf.Interactive.Model
import Pdf.Run.Files

/-!
# Models in three dimensions, and measures (spec 070 FR16, FR24)

What an annotation with a model or with rich media shows, how its camera sees it, and what is measured on it and on a page. A model itself
is in a format of its own, which nothing here reads: where a point of it comes to lie on the page is asked with `"points"`, as `[x, y, z]`
in the space of the model.
-/

namespace Pdf.Run.Models

open Protocol (Json)
open Pdf.Model

def ofVector (v : Vector) : Json := numbers [v.x, v.y, v.z]

def ofMatrix (m : Matrix) : Json := .arr [ofVector m.x, ofVector m.y, ofVector m.z, ofVector m.origin]

/-- The cosine and the sine of an angle in degrees, where they can be computed. -/
def turn (angle : Rat) : Rat × Rat := (((Function.cosine angle).toOption).getD 1, ((Function.sine angle).toOption).getD 0)

/-! ## A view (13.6.4) -/

def ofMode (mode : RenderMode) : Json :=
  let drawn := mode.drawn
  .obj [("type", .str mode.type), ("draws", .arr [.str (wordOf drawn.faces), .str (wordOf drawn.marks), .bool drawn.isTransparent]),
    ("own", .arr [.bool drawn.usesLineColor, .bool drawn.usesFaceColor]), ("lines", numbers mode.lines), ("faces", orNull numbers mode.faces), ("opacity", .str (near mode.opacity)),
    ("crease", .str (near mode.crease)),
    -- Whether an edge between two faces is an outline: one turned to the camera and one away from it, and two that stand across each other.
    ("outlines", .arr ([((⟨0, 0, 1⟩ : Vector), (⟨0, 0, -1⟩ : Vector)), (⟨0, 1, 1⟩, ⟨0, -1, 1⟩), (⟨0, 0, 1⟩, ⟨0, 0, 1⟩)].map fun (a, b) =>
      .bool (isOutline (turn mode.crease).1 ⟨0, 0, 1⟩ a b)))]

def ofSection (section' : CrossSection) (points : List Vector) : Json :=
  .obj [("center", ofVector section'.center), ("across", ofVector (section'.normal turn)), ("opacity", .str (near section'.opacity)),
    ("color", numbers section'.color), ("line", if section'.showsLine then numbers section'.lineColor else .null),
    ("rest", .bool section'.showsRest),
    ("closed", .bool section'.isClosed), ("plane", .bool section'.showsPlane),
    ("cuts", .arr (points.map fun p => .bool (section'.cuts turn p)))]

def ofSystem : CoordinateSystem → Json
  | .epsg isProjected code => .arr [.bool isProjected, .num code]
  | .text isProjected text => .arr [.bool isProjected, .str text]

def ofMeasurement (one : Measurement) : Json :=
  .obj [("type", .str one.type), ("text", .str one.text), ("color", numbers one.color), ("points", .arr (one.points.map ofVector)),
    ("lines", .arr (one.lines.map fun (p, q) => .arr [ofVector p, ofVector q])),
    ("arcs", .arr (one.arcs.map fun (center, p, q) => .arr [ofVector center, ofVector p, ofVector q])),
    ("at", ofVector one.textAt), ("right", ofVector one.textRight), ("up", ofVector one.textUp), ("size", .str (near one.textSize)),
    ("extension", .str (near one.extension)), ("stands", match one.textPoint with
      | .lowerLeft => .str "lower left"
      | .leftMiddle => .str "left"
      | .nearestTo p => .arr [.str "nearest to", ofVector p]),
    ("box", orNull (fun (n, m) => .arr [.num n, .num m]) one.textBox), ("nodes", words one.nodes), ("name", orNull .str one.name),
    ("comment", ofIdentifier one.comment)]

/-- Where a model is on the earth (12.10.2). -/
def ofPlaces (places : ModelPlaces) : Json :=
  let triples (all : List (Rat × Rat × Rat)) : Json := .arr (all.map fun (x, y, z) => numbers [x, y, z])
  .obj [("system", orNull ofSystem places.system), ("earth", triples places.earth), ("points", triples places.points)]

/-- Where points of the model are on the page: by the camera, and then by how it sees, for what is seen between a near and a far end of
them. -/
def seenBy (view : View) (box : Rectangle) (points : List Vector) : Json :=
  let camera : Matrix := match view.camera with
    | .matrix m => m
    | .path _ | .ofModel => ⟨⟨1, 0, 0⟩, ⟨0, 1, 0⟩, ⟨0, 0, 1⟩, ⟨0, 0, 0⟩⟩
  -- The camera a quarter further around its point, as a user turns it.
  let turned := view.orbit.map fun distance => orbited camera distance ⟨⟨0, 0, -1⟩, ⟨0, 1, 0⟩, ⟨1, 0, 0⟩, ⟨0, 0, 0⟩⟩
  let project (camera : Matrix) : Json := match toCamera? ⟨⟨1, 0, 0⟩, ⟨0, 1, 0⟩, ⟨0, 0, 1⟩, ⟨0, 0, 0⟩⟩ camera with
    | none => .null
    | some way =>
      let own := points.map way.apply
      let depths := own.map (·.z)
      let (nearest, farthest) := (depths.foldl min (depths.headD 0), depths.foldl max (depths.headD 0))
      let planes := view.projection.planes nearest farthest
      let tangent : Rat := match view.projection.scaling with
        | .perspective angle _ => let (c, s) := turn (angle / 2); if c = 0 then 0 else s / c
        | .orthographic .. => 1
      let (width, height) := (box.width, box.height)
      let most (of : Vector → Rat) : Rat := own.foldl (fun all p => max all (if of p < 0 then -(of p) else of p)) 0
      .arr (own.map fun p => orNull (fun (q : Raster.Point) => numbers [q.x, q.y])
        (view.projection.project? planes tangent width height (2 * most (·.x), 2 * most (·.y)) p))
  .obj [("from", ofMatrix camera), ("places", project camera), ("turned", orNull project turned)]

/-- A view of a model (13.6.4, table 315). `now` are the states of its nodes before it is shown. -/
def ofView (place : Place) (box : Rectangle) (points : List Vector) (now : List (String × Model.Node)) (view : View) : Json :=
  let camera : Json := match view.camera with
    | .matrix m => ofMatrix m
    | .path nodes => words nodes
    | .ofModel => .null
  let nodes := nodesFor [] now view.restoresNodes view.nodes
  let ofNode : String × Model.Node → Json := fun (name, node) => .obj [("name", .str name),
    ("opacity", orNull (fun x => .str (near x)) node.opacity),
    ("visible", orNull .bool node.isVisible), ("matrix", orNull ofMatrix node.matrix), ("mode", orNull ofMode node.mode)]
  -- How light a white face is that is turned to the camera, and one that is turned away from it.
  let lights := view.lights.map fun lights => [(⟨0, 0, 1⟩ : Vector), ⟨0, 0, -1⟩].map (lit lights [1, 1, 1] · ⟨0, 0, -1⟩)
  let measured := view.measurements.filterMap fun object => Measurement.read? place (place.follow object).entries
  .obj [("name", .str view.name), ("internal", .str view.internalName), ("camera", camera),
    ("orbit", orNull (fun n => .str (near n)) view.orbit), ("projection", .str (nameOf view.projection)),
    ("background", numbers view.background),
    ("whole", .bool view.isBackgroundWhole), ("mode", orNull ofMode view.mode), ("lights", orNull (fun all => .arr (all.map numbers)) lights),
    ("sections", .arr (view.sections.map (ofSection · points))), ("nodes", .arr (nodes.map ofNode)),
    ("measured", .arr (measured.map ofMeasurement)),
    ("seen", if points.isEmpty then .null else seenBy view box points)]

/-! ## Annotations with something of the kind -/

/-- Where a model that moves by itself is after some seconds (13.6.3.2), on a timeline from 0 to 10. -/
def ofMotion (motion : Motion) (times : List Rat) : Json :=
  let pi : Rat := 3141592653589793 / 1000000000000000
  let cosine (x : Rat) : Rat := (turn (x * 180 / pi)).1
  .obj [("style", .str motion.style), ("count", orNull (fun (n : Nat) => .num n) motion.count), ("speed", .str (near motion.speed)),
    ("at", .arr (times.map fun t => orNull (fun x => .str (near x)) (motion.at? cosine pi 0 10 t)))]

def models (request : Json) (file : File) (page : Page) : Json :=
  let place := page.place file
  let list (name : String) : List Json := ((request.field? name).bind Json.arr?).getD []
  let points := (list "points").filterMap fun | .arr [.num x, .num y, .num z] => some (⟨x, y, z⟩ : Vector) | _ => none
  let times := (list "times").filterMap fun one => one.int?.map fun n => (n : Rat) / 100
  let all := page.annotations file
  -- The comments of the page that are about a model, each with whether it is seen beside a view, and whether the model is still the same.
  let comments (one : Annotation) (view : Option View) (model : ByteArray) : Json := .arr (all.filterMap fun other => do
    let (type, data) ← other.externalData? place
    guard (type == "Markup3D")
    let (isSeen, isSame) := commentState place data one (view.bind (·.identifier)) model
    return .arr [.str (other.contents place), .bool isSeen, orNull .bool isSame])
  let scenes := all.filterMap fun one => if one.type == "3D" then Scene.read? place one else none
  let language := (textOf? (Gen.Catalog.get place file.catalog Gen.Catalog.Lang)).getD ""
  let isWhole := !has request "hidden"
  let states (activation : Activation) : Json := .arr ([(true, true, false, false), (true, false, false, false), (true, true, true, false),
    (true, true, false, true)].map fun (isOpen, isSeen, isAsked, isPrinting) => .bool (activation.isActive isOpen isSeen isAsked isPrinting))
  .arr (all.filterMap fun annotation => match annotation.type with
    | "3D" => (Scene.read? place annotation).map fun scene => orStop id do
      let some model ← Model.read? place limits scene.model | return .null
      let view ← model.firstView? place limits scene.view
      -- The next view after the first one (12.6.4.16).
      let index := (view.bind fun own => model.views.findIdx? (·.internalName == own.internalName))
      let next := Action.viewAfter "N" index 0 model.views.length
      -- One that has the model for itself decides about it alone (13.6.3.3).
      let sharing := (if scene.sharedAs.isSome then scenes.filter (·.sharedAs = scene.sharedAs) else [scene]).filter fun other =>
        other.activation.isActive isWhole isWhole false false
      return .obj [("format", .str model.format), ("known", .bool (isFormat place false model.format)), ("size", .num model.data.size),
        ("views", .arr (model.views.map (ofView place scene.box points []))), ("first", orNull (ofView place scene.box points []) view),
        ("next", .num next),
        ("activation", .str (nameOf scene.activation)), ("active", states scene.activation),
        ("life", .str (wordOf (lifeOf (sharing.map (·.activation))))),
        ("motion", ofMotion model.motion times), ("box", ofRectangle scene.box),
        ("units", let (name, factor) := unitsOf place scene.units; .arr [.str name, .str (near factor)]),
        ("earth", orNull ofPlaces (modelPlaces? place annotation.entries)),
        ("comments", comments annotation view model.data)]
    | "RichMedia" => some <| orStop id do
      let media ← RichMedia.read place limits annotation
      let presentation := ["RichMediaSettings", "Activation", "Presentation"].foldl (init := annotation.entries) fun entries key =>
        (((place.find? entries key).map place.follow).map Object.entries).getD []
      let asked := match media.view with | some view => view.parameters | none => []
      return .obj [("type", .str media.type), ("assets", .arr (media.assets.map fun (name, file) =>
        .arr [.str name, .bool (isAssetName name), ofFile place file])),
        ("views", .arr (media.views.map (ofView place annotation.area points []))),
        ("first", orNull (ofView place annotation.area points []) media.view),
        ("configuration", orNull .str media.configuration), ("configurations", words media.configurations),
        ("earth", orNull ofPlaces (modelPlaces? place annotation.entries)),
        ("starts", .str media.starts), ("stops", .str media.stops), ("motion", ofMotion media.motion times),
        ("window", if media.isWindowed then
          ofRectangle (richWindow place presentation ⟨0, 0, 1000, 1000⟩ (isRightToLeft language)) else .null),
        -- What the parts answer that a view has something for, which is their state in a view that is made now.
        ("parts", .arr ((stateFor (media.parts.map (·.1)) fun part => asked.lookup part).map fun ((number, _), state) =>
          .arr [.num number, .str state]))]
    | _ => none)

/-! ## Measures (12.9, 12.10) -/

def ofGeospatial (measure : GeospatialMeasure) (u v : Rat) : Json :=
  let pairs (all : List (Rat × Rat)) : Json := numbers (all.flatMap fun (x, y) => [x, y])
  .obj [("system", orNull ofSystem measure.system), ("shownIn", orNull ofSystem measure.display), ("units", words measure.units),
    ("bounds", pairs measure.bounds),
    ("matrix", orNull numbers measure.matrix), ("at", orNull (fun (x, y) => numbers [x, y]) (measure.at? u v))]

/-- The measures of a page, with what a way and an area on it are in their units: two sides of a square of an inch, from the point that a
request asks about, `"at"`, in hundredths of a point, or from the corner of the part. -/
def measures (request : Json) (file : File) (page : Page) : Json :=
  let place := page.place file
  let ports := page.viewports file
  let asked : Option Raster.Point := match request.field? "at" with
    | some (.arr [.num x, .num y]) => some ⟨(x : Rat) / 100, (y : Rat) / 100⟩
    | _ => none
  let ports := match asked with | some p => (viewportAt? ports p).toList | none => ports
  let ofData (objects : List Object) : Json := .arr (objects.map fun object => let (names, rows) := pointData place object
    .arr [words names, .arr (rows.map fun row => .arr (row.map ofObject))])
  let ofPort (port : Viewport) : Json :=
    let start := asked.getD ⟨port.box.left, port.box.bottom⟩
    let own : List (String × Json) := if isOfEarth place port.measure then
        let unit (x low size : Rat) : Rat := if size = 0 then 0 else (x - low) / size
        [("earth", ofGeospatial (.read place port.measure) (unit start.x port.box.left port.box.width)
          (unit start.y port.box.bottom port.box.height))]
      else
        let measure := Measure.read place port.measure port.axes
        let (right, top) : Raster.Point × Raster.Point := (⟨start.x + 72, start.y⟩, ⟨start.x + 72, start.y + 72⟩)
        let said (format : List NumberFormat) (value : Option Rat) : Json := orNull (fun x => .str (NumberFormat.text format x)) value
        let degrees (x y : Rat) : Rat := ((Function.angleOf y x).toOption).getD 0
        [("scale", .str measure.scale), ("inch", said measure.distance (measure.length? [start, right])),
          ("way", said measure.distance (measure.length? [start, right, top])),
          ("area", said measure.area (measure.areaOf? [start, right, top])),
          ("slope", said measure.slope (measure.slopeOf? start top)),
          ("angle", said measure.angle (measure.angleBetween? degrees start right top)),
          ("at", let (x, y) := measure.coordinates port.axes start; numbers [x, y])]
    .obj ([("name", .str port.name), ("box", ofRectangle port.box)] ++ own ++ [("data", ofData port.points)])
  -- Images and forms can have a measure of their own.
  let ofXobjects := (place.allResources (.dictionary (page.resources file))).filterMap fun (category, object) =>
    let (measure, points) := place.measureOf (place.follow object).entries
    if category != "XObject" || measure.isEmpty && points.isEmpty then none
    else some (Json.obj [("earth", .bool (isOfEarth place measure)), ("data", ofData points)])
  .obj [("ports", .arr (ports.map ofPort)), ("xobjects", .arr ofXobjects)]

end Pdf.Run.Models
