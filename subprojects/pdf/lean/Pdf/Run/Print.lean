import Pdf.Graphics.Separation
import Pdf.Interactive.Reference
import Pdf.Interchange.Production
import Pdf.Run.Annotations

/-!
# What a page has for a printer (spec 070 FR13, FR14, FR25)

The boxes of a page, its marks, plates and traps, the press that the document was made for, and pictures that stand for larger ones.
`"device"` says what the page is made for in place of a screen:
`{"space": "gray", "rgb" or "cmyk", "inks": […], "steps": 1, "screen": {…}, "byObject": false}`. Then `"dots"` has what a device with so few
steps makes of it, pixel by pixel, by the halftones of the page or by the one of the request, and `"proof"` what its inks look like together
on a screen.
-/

namespace Pdf.Run.Printed

open Protocol (Json)
open Pdf.Production

/-! ## What the document says to those who print it (14.11) -/

def ofGuideline (one : Guideline) : Json :=
  .obj [("color", numbers one.color), ("width", .str (near one.width)), ("dashed", .bool one.isDashed), ("dashes", numbers one.dashes)]

def ofIntent (place : Place) (one : OutputIntent) : Json :=
  let profile := one.profile.bind fun object => match object with
    | .stream entries data => (decoded place entries data limits).toOption
    | _ => none
  .obj [("type", .str one.type), ("condition", .str one.condition), ("identifier", .str one.identifier), ("registry", .str one.registry),
    ("information", .str one.information), ("profile", orNull (fun bytes => .num bytes.size) profile),
    ("elsewhere", orNull (fun own => .obj [("sum", orNull (fun bytes => .str (digits bytes)) own.checksum), ("inks", words own.inks),
      ("version", orNull (fun bytes => .str (digits bytes)) own.version), ("space", orNull .str own.space), ("name", orNull .str own.name),
      ("files", .arr (own.files.map (ofFile place)))]) one.profileElsewhere),
    ("mixing", .num one.mixing.length), ("spectra", .num one.spectra.length)]

def ofInks : ProxyInks → Json
  | .fullColor => .str "all colors"
  | .registration => .str "all plates"
  | .monochrome inks => .arr (inks.map fun (name, tint) => .arr [.str name, .str (near tint)])

def ofPair : Option (Rat × Rat) → Json := orNull fun (a, b) => numbers [a, b]

/-- A picture that stands for a larger one (14.11.7). -/
def ofProxy (place : Place) (one : Proxy) : Json :=
  .obj [("version", .str one.version), ("file", orNull (ofFile place) one.file),
    ("identifier", orNull (fun bytes => .str (textOf bytes)) one.identifier),
    ("comments", orNull .str one.comments), ("size", ofPair one.size), ("resolution", ofPair one.resolution),
    ("crop", orNull (fun (l, t, r, b) => numbers [l, t, r, b]) one.crop), ("position", numbers one.position),
    ("matrix", orNull OnPages.ofTransform one.matrix?), ("color", orNull (fun (values, name) => .arr [numbers values, .str name]) one.color),
    ("colorType", .str one.colorType), ("tint", .str (near one.tint)), ("overprints", .bool one.overprints),
    ("transparent", .bool one.isTransparent),
    ("samples", orNull (fun (n, bits) => .arr [.num n, .num bits]) one.samples), ("grays", .num one.grays.length),
    ("tags", .num one.tags.length),
    ("inks", orNull ofInks one.inks), ("included", orNull (fun (w, h) => .arr [.num w, .num h]) one.includedSize),
    ("quality", orNull (fun (n : Nat) => .num n) one.includedQuality)]

/-- What a page and its annotations say of printing. -/
def production (file : File) (page : Page) : Json :=
  let place := page.place file
  let resources := page.resources file
  let boxes := ["MediaBox", "CropBox", "BleedBox", "TrimBox", "ArtBox"]
  let forms := (page.annotations file).filterMap fun one => (one.appearance? place .normal).map fun (form, _) => (one, form)
  let modified := (textOf? ((place.find? page.entries "LastModified").map place.follow)).bind date?
  let ofTraps (one : TrapNetwork) : Json := .obj [("process", .str one.process), ("inks", words one.inks),
    ("regions", .num one.regions.length),
    ("description", .str one.description), ("modified", orNull ofDate one.modified),
    ("current", .bool (one.isCurrent place page.entries modified (page.annotations file)))]
  let ofMark (one : PrinterMark) : Json := .obj [("name", .str one.name), ("style", .str one.style), ("inks", words (one.inks.map (·.1)))]
  let xobjects := (place.allResources (.dictionary resources)).filterMap fun (category, object) =>
    if category == "XObject" then some (place.follow object).entries else none
  .obj [("guides", .obj (boxes.filterMap fun box => (page.guideline? file box).map fun own => (box, ofGuideline own))),
    ("sets", words (procedureSetsOf place resources)),
    ("plate", orNull (fun (own : Separation) => .obj [("ink", .str own.colorant), ("pages", .arr (own.pages.map fun (n, _) => .num n)),
      ("space", orNull ofObject own.space)]) (separation? place page.entries)),
    ("intents", .arr ((outputIntents file page.entries).map (ofIntent place))),
    ("marks", .arr (forms.filterMap fun (one, form) => (PrinterMark.read? place one form).map ofMark)),
    ("traps", .arr (forms.filterMap fun (one, form) => (TrapNetwork.read? place one form).map ofTraps)),
    ("proxies", .arr (xobjects.filterMap fun entries => (proxy? place entries).map (ofProxy place)))]

/-! ## Pages of other documents (8.10.4) -/

/-- A reading for which somebody has other documents, by the names that a page has for them. -/
def readingWith (file : File) (others : List (String × File)) (reading : Page.Reading) : Page.Reading :=
  reading.withDocuments file fun reference => match reference.file.embedded with
    | some own => ((own.contents file.place limits).toOption).bind fun bytes => (File.read bytes).toOption
    | none => match reference.file.target with
      | .name name => others.lookup name.url
      | .url url => others.lookup url
      | .other _ => none

/-! ## A device that is no screen (clause 10) -/

/-- The device of a request, and in how many steps it has each component. -/
def deviceOf (json : Json) : Except String (Device × Nat) := do
  let inks := (((json.field? "inks").bind Json.arr?).getD []).filterMap Json.str?
  let steps := ((json.field? "steps").bind Json.nat?).getD 1
  let device ← match json.field? "space" with
    | some (.str "gray") => pure { Screen.device with space := .gray, inks, supportsOverprint := !inks.isEmpty }
    | some (.str "rgb") => pure { Screen.device with inks, supportsOverprint := !inks.isEmpty }
    | some (.str "cmyk") | none => pure (Plate.press Screen.device inks)
    | _ => throw "`space` is none of `gray`, `rgb` and `cmyk`"
  return (device, max steps 1)

/-- The halftone of a request for where the page has none, by the name of a spot function of table 126. -/
def halftoneOf (json : Json) : Except Stop Halftone := do
  let some own := json.field? "screen" | return .default
  let hundredths (name : String) (default : Rat) : Rat := (((own.field? name).bind Json.int?).map fun n => (n : Rat) / 100).getD default
  match ← Halftone.namedSpot? (((own.field? "spot").bind Json.str?).getD "SimpleDot") with
  | some function => return .one (.spot (hundredths "frequency" 60) (hundredths "angle" 45) function) none
  | none => throw (.unsupported "a spot function that table 126 does not have")

/-- The light that an amount of an ink of the process leaves on the white of the screen: what the screen gives for it alone. -/
def lightOfInk (inks : Nat) (which : Nat) (amount : Rat) : Except FunctionFailure Xyz := do
  let color := (List.range inks).map fun i => if i = which then amount else 0
  let rgb ← Screen.device.convert {} .rgb .cmyk color
  lightOfScreen rgb
where
  /-- From the values of a screen to its light: the lights of its three colors, each by the curve of T.800, I.5.3.3. -/
  lightOfScreen (rgb : List Rat) : Except FunctionFailure Xyz := do
    let straight (x : Rat) : Except FunctionFailure Rat :=
      if x ≤ 4045 / 100000 then .ok (x / (1292 / 100)) else Function.power ((x + 55 / 1000) / (1055 / 1000)) (24 / 10)
    match ← rgb.mapM straight with
    | [r, g, b] =>
      let rows := Screen.rowsOf Screen.lights
      return rows.apply ⟨r, g, b⟩
    | _ => return Screen.white

/-- The plates of a press, for a page as it would be printed (10.8.3): the four inks of the process, and those with names as a gray that is
as dark as the ink that nobody has said anything about. -/
def platesOf (place : Place) (page : Dictionary) (device : Device) : List Plate :=
  let process := (["Cyan", "Magenta", "Yellow", "Black"].zipIdx).map fun (name, i) => { name, light := lightOfInk 4 i : Plate }
  let ofNamed (name : String) : Plate := match (separation? place page).bind (·.space) with
    | some object => match ColorSpace.read place [] object limits with
      | .ok space => Plate.ofSpace name space fun space color => ((space.light? color).toOption.join).getD Screen.white
      | .error _ => { name, light := lightOfInk 4 3 }
    | none => { name, light := lightOfInk 4 3 }
  process ++ device.inks.map ofNamed

/-- The page on a device with few steps for each component: a line of numbers for each row of pixels. -/
def dots (page : Page) (file : File) (others : List (String × File)) (request own : Json) : Except String (Except Stop Json) := do
  let (device, steps) ← deviceOf own
  let approach : Page.Approach := if has own "byObject" then .byObject else .topmost
  let resolution : Rat := (((request.field? "resolution").bind Json.nat?).getD 72 : Nat)
  return do
    let halftone ← halftoneOf own
    let sheet ← page.sheetOfAll file { readingWith file others reading with occasion := .print } device (resolution / 72) true
    let wrong : FunctionFailure → Stop | .wrong stop => stop | _ => .wrong ⟨0, .function⟩
    let place := page.place file
    let plates := platesOf place page.entries device
    let pixel (y x : Nat) (color : List Rat) : Except Stop (List Nat × List Rat) := do
      -- What the device gets, and what it makes of it where it has a halftone.
      let given ← (sheet.toDevice [Except.ok] (Render.middle x y) color halftone approach).mapError wrong
      let made ← match halftone with
        | .default => pure (given.map fun value =>
          let light : Rat := if device.space.isSubtractive then 1 - value else value
          (light * steps + 1 / 2).floor.toNat)
        | _ => (sheet.pixel [Except.ok] halftone resolution x y color steps approach).mapError wrong
      let proof ← if device.space.isSubtractive then (Plate.shown Screen.device Screen.white plates given).mapError wrong else pure []
      return (made, proof)
    let rows ← (List.range sheet.height).mapM fun (y : Nat) =>
      let colorAt := sheet.colorsOf y
      (List.range sheet.width).mapM fun (x : Nat) => do pixel y x (← colorAt x)
    return .obj [("width", .num sheet.width), ("height", .num sheet.height),
      ("dots", .arr (rows.map fun row => .arr (row.flatMap fun (made, _) => made.map fun (n : Nat) => .num n))),
      ("proof", .str (String.join (rows.flatMap fun row => row.map fun (_, proof) => digits ⟨(proof.map Picture.byteOf).toArray⟩)))]

/-! ## The answer -/

/-- `{"print": {"file": "<path>", "index": 0, "device": {…}, "others": {"<name>": "<path>"}}}`: a page as it is printed, with the pages of
other documents that stand in forms of it (8.10.4). -/
def answer (request : Json) : Except String (IO Json) := do
  let file ← fileOf request
  let own := (request.field? "device").getD (.obj [])
  let index := ((request.field? "index").bind Json.nat?).getD 0
  let paths : List (String × String) := match request.field? "others" with
    | some (.obj fields) => fields.filterMap fun (name, path) => path.str?.map (name, ·)
    | _ => []
  -- What is wrong with the device is said before anything is read.
  let _ ← deviceOf own
  return do
    let others ← paths.filterMapM fun (name, path) => do return ((File.read (← IO.FS.readBinFile (path : String))).toOption).map (name, ·)
    let file ← file
    return orStop id do
      let file ← file
      let some page := (← file.pages)[index]? | throw (.wrong ⟨0, .node⟩)
      match dots page file others request own with
      | .ok made => made
      | .error why => return .obj [("error", .str why)]

end Pdf.Run.Printed
