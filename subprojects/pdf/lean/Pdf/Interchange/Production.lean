import Pdf.Gen.Data.Structure
import Pdf.Graphics.Separation
import Pdf.Interactive.Annotation
import Pdf.Interchange.Metadata

/-!
# For printing (ISO 32000-2, 14.2 and 14.11.3 to 14.11.7)

What a document says to those who print it: marks around the page, pages that are one plate each, the press that its colors were made for,
traps between inks, and pictures that stand for larger ones. A viewer paints these as they are, and a printer can ask here for the rest.

Told to whoever writes files: 14.11.3: 0xca940e78, 0x6e3c98b4, 0x47d2f3b5; 14.11.4: 0x3f47c321, 0xae806656, 0x29340a5b; 14.11.5: 0x2f37be4c,
0xfaab12d1; 14.11.6.1: 0xb916a5da, 0x10b9ada8, 0xa26b65e6, 0x23743706; 14.11.6.2: 0xecb5de62, 0xec5c27f1, 0xc1eb17a4, 0x00898d1b,
0x818dd904; 14.11.6.3, 0x5d14fd98; 14.11.7: 0x230ba6dd, 0x6f223142, 0x7914d6f7, 0x5a3016b5; tables 400 to 407: 0xbc7f05b0, 0x547d6905,
0xfe35f9f3, 0x3337e51d, 0xe5de98ca, 0x1252b8df, 0xa0ac5215.
-/

namespace Pdf

namespace Production

/-- Procedure sets (14.2: 0x20902478, 0x90196a2e; table 346) are for old printers with PostScript, and nothing here asks for them: a name of
theirs says which kinds of content there are. -/
def procedureSetsOf (place : Place) (resources : Dictionary) : List String := match (place.find? resources "ProcSet").map place.follow with
  | some (.array items) => (items.map fun item => nameIn (some (place.follow item))).filter
      fun name => Gen.procedureSets.any (·.name == name)
  | _ => []

/-- A mark beside the page (14.11.3: 0x00a7e09c, 0xc6cb09cf; tables 398 and 399): what it is for, by whose rules, and the inks that it is
of. How it looks is its appearance, as with every annotation. -/
structure PrinterMark where
  name : String
  style : String
  /-- Each ink with its space. -/
  inks : List (String × Object)

def PrinterMark.read? (place : Place) (annotation : Annotation) (form : Dictionary) : Option PrinterMark :=
  if annotation.type != "PrinterMark" then none
  else
    let get := Gen.PrinterMarkForm.get place form
    some { name := nameIn (Gen.PrinterMarkAnnotation.get place annotation.entries Gen.PrinterMarkAnnotation.MN)
           style := (textOf? (get Gen.PrinterMarkForm.MarkStyle)).getD ""
           inks := ((get Gen.PrinterMarkForm.Colorants).map Object.entries).getD [] }

/-- A page that is only one ink of a page (14.11.4, 0xeb6c7f12; table 400: 0xc216d9eb, 0x3fe8ed82, 0x712557bd, 0x91c4d1c6): all pages that
belong together, its ink, and a space that shows what that looks like. A gray of the page is how much of the ink there is not. -/
structure Separation where
  pages : List (Nat × Nat)
  colorant : String
  space : Option Object

/-- Table 31, 0x4ff5a76a. -/
def separation? (place : Place) (page : Dictionary) : Option Separation := do
  let entries := (((← place.find? page "SeparationInfo") |> place.follow)).entries
  let get := Gen.Separation.get place entries
  let colorant ← match get Gen.Separation.DeviceColorant with
    | some (.name name) => some name
    | some object => textOf? (some object)
    | none => none
  return { pages := match get Gen.Separation.Pages with | some (.array items) => items.filterMap place.identifier?
                                                        | _ => [], colorant, space := get Gen.Separation.ColorSpace }

/-- An ICC profile that is elsewhere (table 402: 0xcbd6832a, 0x180ed892, 0xbb19236a, 0x6e231778, 0xb6b08eef, 0xf4ca5dfc): its MD5 sum, its
inks in their order, its version and its space as its header has them, its name, and where to get it. -/
structure ProfileReference where
  checksum : Option ByteArray
  inks : List String
  version : Option ByteArray
  space : Option String
  name : Option String
  files : List FileSpecification

def ProfileReference.read (place : Place) (entries : Dictionary) : ProfileReference :=
  let get := Gen.DestOutputProfileReference.get place entries
  let list (entry : Entry) : List Object := match get entry with | some (.array items) => items | _ => []
  let bytes (entry : Entry) : Option ByteArray := match get entry with | some (.string bytes) => some bytes | _ => none
  { checksum := bytes Gen.DestOutputProfileReference.CheckSum, version := bytes Gen.DestOutputProfileReference.ICCVersion
    inks := (list Gen.DestOutputProfileReference.ColorantTable).map fun item => nameIn (some (place.follow item))
    space := textOf? (get Gen.DestOutputProfileReference.ProfileCS), name := textOf? (get Gen.DestOutputProfileReference.ProfileName)
    files := (list Gen.DestOutputProfileReference.URLs).filterMap place.fileSpecification? }

/-- The press that a document or a page was made for (14.11.5; tables 401 and 402). -/
structure OutputIntent where
  /-- `GTS_PDFX`, `GTS_PDFA1`, `ISO_PDFE1` or another one. -/
  type : String
  condition : String
  identifier : String
  registry : String
  information : String
  /-- An ICC profile, or what is known of one that is elsewhere (table 401, 0x3e7d6e70). -/
  profile : Option Object
  profileElsewhere : Option ProfileReference
  /-- How the inks look on each other, and their spectra by ISO 17972-4 (0xb84099c2, 0x38fa6602). -/
  mixing : Dictionary
  spectra : Dictionary

def OutputIntent.read (place : Place) (entries : Dictionary) : OutputIntent :=
  let get := Gen.OutputIntent.get place entries
  let text (entry : Entry) : String := (textOf? (get entry)).getD ""
  let part (entry : Entry) : Option Dictionary := (get entry).map Object.entries
  let identifier := text Gen.OutputIntent.OutputConditionIdentifier
  -- Table 401, 0xcc0f083a
  { type := nameIn (get Gen.OutputIntent.S), condition := (textOf? (get Gen.OutputIntent.OutputCondition)).getD identifier, identifier
    registry := text Gen.OutputIntent.RegistryName, information := text Gen.OutputIntent.Info
    profile := get Gen.OutputIntent.DestOutputProfile
    profileElsewhere := (part Gen.OutputIntent.DestOutputProfileRef).map (.read place)
    mixing := (part Gen.OutputIntent.MixingHints).getD [], spectra := (part Gen.OutputIntent.SpectralData).getD [] }

/-- The output intents that count for a page (0xbb3bc879, 0x83565b7a): its own, and those of the document for one without any. Tables 29 and
31: 0xd5663212, 0xaa2e1bd7. -/
def outputIntents (file : File) (page : Dictionary) : List OutputIntent :=
  let list (entries : Dictionary) : List OutputIntent := match (file.place.find? entries "OutputIntents").map file.place.follow with
    | some (.array items) => items.map fun item => .read file.place (file.place.follow item).entries
    | _ => []
  match list page with | [] => list file.catalog | own => own

/-- Traps of a page (14.11.6.2: 0x034e3482, 0x557e9d4e, 0xfccf0889, 0xebcf4166; tables 403 and 404): the last annotation of its page has
them, so that they are painted on all else. -/
structure TrapNetwork where
  modified : Option Date
  objects : Option (List (Nat × Nat))
  states : List (Option String)
  /-- The process whose inks it was made for, and all inks: those of the process are there by themselves, with those that are named (table 404: 0x4ecdf9a9,
  0x38cb8255). -/
  process : String
  inks : List String
  regions : List Object
  description : String
  /-- The fonts that others stood for when it was made (table 403, 0xc03ff6c5), by their objects: with the right ones it is another page. -/
  replaced : List (Nat × Nat)

def TrapNetwork.read? (place : Place) (annotation : Annotation) (form : Dictionary) : Option TrapNetwork :=
  if annotation.type != "TrapNet" then none
  else
    let (of, get) := (Gen.TrapNetworkAnnotation.get place annotation.entries, Gen.TrapNetworkAppearance.get place form)
    let list : Option Object → List Object | some (.array items) => items | _ => []
    let process := nameIn (get Gen.TrapNetworkAppearance.PCM)
    let implied := match process with
      | "DeviceGray" => ["Black"]
      | "DeviceRGB" => ["Red", "Green", "Blue"]
      | "DeviceCMYK" => ["Cyan", "Magenta", "Yellow", "Black"]
      | "DeviceCMY" => ["Cyan", "Magenta", "Yellow"]
      | _ => []
    some {
      modified := (textOf? (of Gen.TrapNetworkAnnotation.LastModified)).bind date?
      objects := (of Gen.TrapNetworkAnnotation.Version).map fun own => (list (some own)).filterMap place.identifier?
      states := (list (of Gen.TrapNetworkAnnotation.AnnotStates)).map fun item => match place.follow item with
        | .name name => some name
        | _ => none
      process, inks := (implied ++ (list (get Gen.TrapNetworkAppearance.SeparationColorNames)).map fun item =>
        nameIn (some (place.follow item))).eraseDups
      regions := list (get Gen.TrapNetworkAppearance.TrapRegions)
      replaced := (list (of Gen.TrapNetworkAnnotation.FontFauxing)).filterMap place.identifier?
      description := (textOf? (get Gen.TrapNetworkAppearance.TrapStyles)).getD "" }

/-- The objects of a page that a trap network depends on (table 403, 0xee01425d): its contents, all resources but the procedure sets, those
of its forms, and the dictionaries for pictures from elsewhere. -/
def objectsOf (place : Place) (page : Dictionary) : List (Nat × Nat) :=
  let of (object : Object) : List (Nat × Nat) := (place.identifier? object).toList
  let contents := match place.find? page "Contents" with
    | some own => match place.follow own with | .array items => items.flatMap of | _ => of own
    | none => []
  let resources := ((Gen.Page.Resources.find? place page).map place.allResources).getD []
  contents ++ resources.flatMap fun (category, object) =>
    if category == "ProcSet" then []
    else
      let pictures := if category == "XObject" then (place.find? (place.follow object).entries "OPI").map place.follow else none
      of object ++ ((pictures.map Object.entries).getD []).flatMap fun (_, own) => of own

/-- Whether traps still belong to their page (0x99b0529b, 0x50219bfb; table 403: 0x2d5eb312, 0xf2343391): by the date, or by the objects of
the page in any order and the states of its other annotations. -/
def TrapNetwork.isCurrent (network : TrapNetwork) (place : Place) (page : Dictionary) (modified : Option Date)
    (annotations : List Annotation) : Bool := match network.objects with
  | some objects =>
    let now := objectsOf place page
    let states := (annotations.filter (·.type != "TrapNet")).map fun one => match (place.find? one.entries "AS").map place.follow with
      | some (.name name) => some name
      | _ => none
    now.all objects.contains && objects.all now.contains && (network.states.isEmpty || network.states = states)
  | none => match network.modified, modified with
    | some made, some changed => !isLater changed made
    | _, none => true
    | none, some _ => false
where
  /-- By the clock of Greenwich. -/
  isLater (a b : Date) : Bool :=
    let minutes (d : Date) : Int :=
      -- Days since the first of March of the year 0.
      let (y, m) := if d.month ≤ 2 then (d.year - 1, d.month + 9) else (d.year, d.month - 3)
      let days := 365 * y + y / 4 - y / 100 + y / 400 + (153 * m + 2) / 5 + d.day
      (((days * 24 + d.hour) * 60 + d.minute : Nat) : Int) - d.offset
    minutes a > minutes b || minutes a = minutes b && a.second > b.second

/-- With which inks a large picture is printed (table 407: 0xf1762cfe, 0xa13163f7, 0xcd751ec8): with its own colors, on each plate alike, or
as a gray with some inks and how much there is of each. -/
inductive ProxyInks where
  | fullColor
  | registration
  | monochrome (inks : List (String × Rat))
deriving Repr, DecidableEq, Inhabited

/-- A picture that stands for a larger one (14.11.7: 0x59c61ef7, 0xde6dbead, 0xcfbb4113; tables 405 to 407: 0x585fea7d, 0x19076659,
0x879f2f9b, 0x165a49c4). What is painted here is the small one, and who has the other one takes it instead. -/
structure Proxy where
  /-- `1.3` or `2.0`. -/
  version : String
  /-- The large picture for 1.3 (0xcffa7250), and the small one for 2.0 (0x972eb65e). -/
  file : Option FileSpecification
  /-- What the large one is called, or where it is (0x967dcdb5, 0x2e3eeb41), and what somebody has to do with it (0x9a524761). -/
  identifier : Option ByteArray
  comments : Option String
  size : Option (Rat × Rat)
  /-- How many samples an inch has along both axes (0x67c0e383). -/
  resolution : Option (Rat × Rat)
  /-- The part that is used, from the upper left corner of the picture on: left, top, right and bottom (0xb480d6d8, 0x5c548261,
  0x658f750c). -/
  crop : Option (Rat × Rat × Rat × Rat)
  /-- For 1.3, the corners in the space of the page: lower left, upper left, upper right and lower right (0xb17390c4). -/
  position : List Rat
  /-- For 1.3 and a picture in gray: the ink that it has, black where nothing is said, its cyan, magenta, yellow, black and name
  (0x9509a2fc, 0x1bbabba7), of which kind it is, `Process`, `Spot` or `Separation` (0xa938ff34), and how much of it. -/
  color : Option (List Rat × String)
  colorType : String
  tint : Rat
  overprints : Bool
  /-- White is not painted (0xfb17c2bb). -/
  isTransparent : Bool
  /-- For 1.3: how many samples a pixel has, how many bits a sample (0x3f027d77), and what each gray is after somebody has changed it, from
  0 to 65,535 (0x99d2169c). -/
  samples : Option (Nat × Nat)
  grays : List Nat
  /-- The tags of a TIFF file, or what the picture says otherwise. -/
  tags : List (Object × Object)
  /-- For 2.0: its inks, and the size and the quality of the small picture, from 1 on (0x6c295f01, 0x3affe339). -/
  inks : Option ProxyInks
  includedSize : Option (Nat × Nat)
  includedQuality : Option Nat

def proxy? (place : Place) (xobject : Dictionary) : Option Proxy := do
  let versions := (place.follow (← place.find? xobject "OPI")).entries
  let (version, own) ← versions.head?
  guard (["1.3", "2.0"].contains version)
  let isOld := version == "1.3"
  let entries := (place.follow own).entries
  let (old, new) := (Gen.Opi13.get place entries, Gen.Opi20.get place entries)
  let either (first second : Entry) : Option Object := if isOld then old first else new second
  let numbers (object : Option Object) : List Rat := (object.bind (Function.numbers? place)).getD []
  let pair (object : Option Object) : Option (Rat × Rat) := match numbers object with | [a, b] => some (a, b) | _ => none
  let whole (object : Option Object) : Option (Nat × Nat) := (pair object).map fun (a, b) => (a.floor.toNat, b.floor.toNat)
  let bytes (object : Option Object) : Option ByteArray := match object with | some (.string bytes) => some bytes | _ => none
  let rec pairs : List Object → List (Object × Object)
    | a :: b :: rest => (a, b) :: pairs rest
    | _ => []
  let monochrome (items : List Object) : List (String × Rat) := (pairs items).map fun (name, tint) =>
    ((textOf? (some (place.follow name))).getD "", ColorSpace.unit.clip (((place.follow tint).number?).getD 0))
  let color (items : List Object) : Option (List Rat × String) := match items with
    | [c, m, y, k, name] => ([c, m, y, k].mapM fun one => (place.follow one).number?).map
        fun all => (all.map ColorSpace.unit.clip, (textOf? (some (place.follow name))).getD "")
    | _ => none
  let flag (object : Option Object) : Bool := object == some (.boolean true)
  return {
    version, file := (place.find? entries "F").bind place.fileSpecification?
    identifier := bytes (either Gen.Opi13.ID Gen.Opi20.MainImage), comments := if isOld then textOf? (old Gen.Opi13.Comments) else none
    size := pair (either Gen.Opi13.Size Gen.Opi20.Size), resolution := if isOld then pair (old Gen.Opi13.Resolution) else none
    crop := match numbers (either Gen.Opi13.CropFixed Gen.Opi20.CropRect) with | [l, t, r, b] => some (l, t, r, b) | _ => none
    position := if isOld then numbers (old Gen.Opi13.Position) else []
    color := if !isOld then none else match old Gen.Opi13.Color with
      | some (.array items) => color items
      | _ => some ([0, 0, 0, 1], "Black")
    colorType := if isOld then nameIn (old Gen.Opi13.ColorType) else ""
    tint := if isOld then ColorSpace.unit.clip (((old Gen.Opi13.Tint).bind Object.number?).getD 1) else 1
    overprints := flag (either Gen.Opi13.Overprint Gen.Opi20.Overprint)
    isTransparent := isOld && flag (old Gen.Opi13.Transparency)
    samples := if isOld then whole (old Gen.Opi13.ImageType) else none
    grays := if isOld then (numbers (old Gen.Opi13.GrayMap)).map (·.floor.toNat) else []
    tags := match either Gen.Opi13.Tags Gen.Opi20.Tags with | some (.array items) => pairs items | _ => []
    inks := if isOld then none else match new Gen.Opi20.Inks with
      | some (.name "full_color") => some .fullColor
      | some (.name "registration") => some .registration
      | some (.array (_ :: items)) => some (.monochrome (monochrome items))
      | _ => none
    includedSize := if isOld then none else whole (new Gen.Opi20.IncludedImageDimensions)
    includedQuality := if isOld then none else match new Gen.Opi20.IncludedImageQuality with
      | some (.integer n) => if 1 ≤ n && n ≤ 3 then some n.toNat else none
      | _ => none }

/-- Whether the four corners of a picture are a parallelogram, and the transformation from the unit square to it. -/
def Proxy.matrix? (proxy : Proxy) : Option Raster.Transform := match proxy.position with
  | [llx, lly, ulx, uly, urx, ury, lrx, lry] =>
    if ulx - llx = urx - lrx && uly - lly = ury - lry then some ⟨lrx - llx, lry - lly, ulx - llx, uly - lly, llx, lly⟩ else none
  | _ => none

/-- spec 070 FR25: the transformation of a picture that stands upright leads the corners of the unit square to its own. -/
theorem corners_of_a_proxy (l b r t : Rat) :
    let m : Raster.Transform := ⟨r - l, 0, 0, t - b, l, b⟩
    m.apply ⟨0, 0⟩ = ⟨l, b⟩ ∧ m.apply ⟨1, 1⟩ = ⟨r, t⟩ := by
  simp only [Raster.Transform.apply, Raster.Point.mk.injEq]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> grind

end Production

end Pdf
