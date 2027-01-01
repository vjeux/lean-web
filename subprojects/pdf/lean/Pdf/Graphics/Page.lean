import Pdf.Gen.Interchange
import Pdf.Graphics.Render

/-!
# A page (ISO 32000-2, 7.7.3.3, 7.8 and 14.11.2)

A page has content streams, resources, and boxes that say what of it is shown. Its space is turned into that of a device by its `Rotate` and
its `UserUnit`, and by how many pixels an inch has.
-/

namespace Pdf

open Raster (Point Transform)

namespace Page

/-- The content of a page (table 31: 0x13cdda3c, 0x0d485dd8, 0x45308066, 0x175f8429, 0x81090b29; 7.8.2, 0x1b4c88d5): one stream, or several
that are one with a space between them, or nothing. -/
def content (page : Page) (file : File) (limits : Limits := {}) : Except Stop ByteArray := do
  let place := page.place file
  let one (object : Object) : Except Stop ByteArray := match place.follow object with
    | .stream entries data => decoded place entries data limits
    | _ => .error (.wrong ⟨0, .object⟩)
  match page.get file Gen.Page.Contents with
  | none => return .empty
  | some (.array items) => items.foldlM (init := .empty) fun all item => return (all.push 0x20) ++ (← one item)
  | some object => one object

/-- The resources of its content: its own, or those of a node above it (table 31: 0x824b68e1, 0xca03ceb6; 7.8.3: 0x47c5732b, 0x361fe3da). -/
def resources (page : Page) (file : File) : Dictionary := ((page.get file Gen.Page.Resources).map Object.entries).getD []

/-- The box that is as large as the paper (table 31, 0xd272c0bc). A page has to have one. -/
def mediaBox? (page : Page) (file : File) : Option Rectangle := (page.get file Gen.Page.MediaBox).bind (page.place file).rectangle?

/-- Another box of a page, which is nowhere larger than the paper (14.11.2.1: 0x1318eb70, 0x86d51765): `CropBox`, or `BleedBox`, `TrimBox`
and `ArtBox`, which are where that one is without a place of their own (table 31: 0x07bb76c0, 0x34009f3e, 0xfe974060; 14.11.2.1,
0xe81623bd). What these three are for is told to whoever prints. -/
def box? (page : Page) (file : File) (entry : Entry) : Option Rectangle := do
  let media ← page.mediaBox? file
  let own := (page.get file entry).bind (page.place file).rectangle?
  return (own.getD media).intersection media

/-- What of a page is shown (table 31: 0xb1e74265, 0x0a000429; 14.11.2.1: 0xabe687e9, 0x711baba5; 8.3.2.3, 0x3059671f; 8.5.1, 0x0660d7dd;
8.5.4, 0x2c3fba6b): its crop box, unless the document names another box for a screen or for paper, and beside it the box that clips it there
(table 147: 0x8d0fcda8, 0xc4ee8b52, 0xf917fe58, 0x826b33a6, 0x50b8ed3e, 0x4fc1e4ce). -/
def shownBoxes? (page : Page) (file : File) (occasion : OptionalContent.Occasion := .view) : Option (Rectangle × Rectangle) := do
  let place := file.place
  let preferences := ((Gen.Catalog.get place file.catalog Gen.Catalog.ViewerPreferences).map Object.entries).getD []
  let named (entry : Entry) : Option Rectangle := page.box? file (match Gen.ViewerPreferences.get place preferences entry with
    | some (.name "MediaBox") => Gen.Page.MediaBox
    | some (.name "BleedBox") => Gen.Page.BleedBox
    | some (.name "TrimBox") => Gen.Page.TrimBox
    | some (.name "ArtBox") => Gen.Page.ArtBox
    | _ => Gen.Page.CropBox)
  match occasion with
  | .view => return (← named Gen.ViewerPreferences.ViewArea, ← named Gen.ViewerPreferences.ViewClip)
  | .print => return (← named Gen.ViewerPreferences.PrintArea, ← named Gen.ViewerPreferences.PrintClip)
  | .export => return (← page.box? file Gen.Page.CropBox, ← page.box? file Gen.Page.CropBox)

def shownBox? (page : Page) (file : File) (occasion : OptionalContent.Occasion := .view) : Option Rectangle :=
  (page.shownBoxes? file occasion).map (·.1)

/-- How many quarters a page is turned clockwise (table 31: 0x73b2c44e, 0xcfa0255c). An angle between two quarters, which no page may have,
counts as none, and in Chromium's viewer as the quarter before it (`docs/open-points.md`). -/
def quarters (page : Page) (file : File) (profile : Profile) : Nat := match page.get file Gen.Page.Rotate with
  | some (.integer angle) => if angle % 90 = 0 || profile = .chromium then ((angle.tdiv 90) % 4).toNat else 0
  | _ => 0

/-- How many points a unit of its space has, 1 where it says nothing (table 31: 0x21c595e7, 0x863fa783), and always in Chromium's viewer. -/
def userUnit (page : Page) (file : File) (profile : Profile) : Rat :=
  match (page.get file Gen.Page.UserUnit).bind Object.number? with
  | some unit => if 0 < unit && profile != .chromium then unit else 1
  | none => 1

/-- From the space of a box to a device whose y axis goes down, with the upper left corner of the turned box at `(0, 0)` and so many pixels
for a unit, and how wide and high it is there. -/
def toDevice (box : Rectangle) (quarters : Nat) (scale : Rat) : Transform × Rat × Rat :=
  let (w, h) := (box.width * scale, box.height * scale)
  let (l, b, r, t) := (box.left * scale, box.bottom * scale, box.right * scale, box.top * scale)
  match quarters with
  | 0 => (⟨scale, 0, 0, -scale, -l, t⟩, w, h)
  | 1 => (⟨0, scale, scale, 0, -b, -l⟩, h, w)
  | 2 => (⟨-scale, 0, 0, scale, r, -b⟩, w, h)
  | _ => (⟨0, -scale, -scale, 0, t, r⟩, h, w)

/-- spec 070 FR14: the box comes to lie between `(0, 0)` and its size, however the page is turned, and its corners go around clockwise. -/
theorem box_is_at_the_origin (box : Rectangle) (scale : Rat) :
    (toDevice box 0 scale).1.apply ⟨box.left, box.top⟩ = ⟨0, 0⟩
        ∧ (toDevice box 0 scale).1.apply ⟨box.right, box.bottom⟩ = ⟨(toDevice box 0 scale).2.1, (toDevice box 0 scale).2.2⟩ ∧
    (toDevice box 1 scale).1.apply ⟨box.left, box.bottom⟩ = ⟨0, 0⟩
        ∧ (toDevice box 1 scale).1.apply ⟨box.right, box.top⟩ = ⟨(toDevice box 1 scale).2.1, (toDevice box 1 scale).2.2⟩ ∧
    (toDevice box 2 scale).1.apply ⟨box.right, box.bottom⟩ = ⟨0, 0⟩
        ∧ (toDevice box 2 scale).1.apply ⟨box.left, box.top⟩ = ⟨(toDevice box 2 scale).2.1, (toDevice box 2 scale).2.2⟩ ∧
    (toDevice box 3 scale).1.apply ⟨box.right, box.top⟩ = ⟨0, 0⟩
        ∧ (toDevice box 3 scale).1.apply ⟨box.left, box.bottom⟩ = ⟨(toDevice box 3 scale).2.1, (toDevice box 3 scale).2.2⟩ := by
  simp only [toDevice, Transform.apply, Rectangle.width, Rectangle.height, Point.mk.injEq]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> grind

/-! ## What is painted -/

/-- What a page is read with beside the file. -/
structure Reading where
  /-- A program for a font: its own, or one that stands for it. For the fourteen fonts it has all characters of annex D.2 (D.1,
  0x7dd54f77). -/
  program : Font → Except Stop Program
  unicode : Font.GlyphList
  predefined : String → Option CMap := fun _ => none
  /-- Who looks at the page and how, where somebody has said it. The viewers of browsers ask for none of it. -/
  surroundings : Option OptionalContent.Surroundings := none
  /-- The configuration of optional content that a user has chosen among those of the document, by its place, where 0 is the one that it opens with
  (8.11.4.2). -/
  configuration : Nat := 0
  /-- For what the page is shown: on a screen, on paper, or in another format. -/
  occasion : OptionalContent.Occasion := .view
  /-- The groups of optional content that a user or an action has switched. -/
  byHand : GroupStates := []
  /-- What is painted in place of a form that stands for a page of another document (`Context.elsewhere`), which `PageReference.elsewhere`
  makes of the documents that somebody has. -/
  elsewhere : (form : Dictionary) → Transform → Clip → (budget : Nat) → Except Stop (Option (List Mark) × Nat) :=
    fun _ _ _ budget => .ok (none, budget)
  /-- What becomes of pairs of operators that are not nested: the standards profile refuses them, and a viewer's does what that does (spec
  070 FR4). -/
  pairing : Pairing := .nested
  /-- Who shows it, for all else that the viewers of browsers do in ways of their own (spec 070 FR17). -/
  profile : Profile := .standard
  /-- The page is shown as on the device of its output intent, whoever shows it: a program can choose to (14.11.5, 0xbb3bc879; 11.4.7, 0xfbf624a5; P,
  0x7709416f), and no viewer of a browser does. -/
  followsIntents : Bool := false
  /-- The device can leave inks as they are, which whoever makes a sheet for it says (`Device.supportsOverprint`). -/
  overprints : Bool := false
  /-- And that it is a screen (`Device.isScreen`). -/
  isForScreen : Bool := false
  hasImages : Bool := true
  limits : Limits := {}

/-- The type of a form XObject (table 93, 0xe7367f0b): there is only one, 1, whose entries are those of the table. Nobody knows here what one
of another type has. -/
def _root_.Pdf.Place.isKnownForm (place : Place) (form : Dictionary) : Bool :=
  Gen.FormXObject.get place form Gen.FormXObject.FormType == some (.integer 1)

/-- The states of the optional content when a document is shown (8.11.4.5; 8.11.4.1, 0xd1b2aa2e): those of the configuration that it opens with,
then those of another one if somebody has chosen that, whose `Unchanged` leaves them as they were (table 99, 0x740411fc), and then what the usage
of the groups says for looking at it. When that changes, as the size does, they are asked again (0x32fcda3e), and a group that was switched by
hand stays as it was (0x2644f3c4). For printing and for another format it is the same on top of these states, for as long as that takes
(0xb005689b, 0x5af187b3; 0x29d870c2, 0x01c83ac7). -/
def statesFor (place : Place) (properties configuration : Dictionary) (isChosen : Bool) (occasion : OptionalContent.Occasion)
    (surroundings : OptionalContent.Surroundings) (byHand : GroupStates) : GroupStates :=
  let adjusted := OptionalContent.adjusted place properties configuration
  let first := OptionalContent.initial place properties
  let first := if isChosen then OptionalContent.applied place properties configuration first else first
  let seen := (adjusted .view surroundings first).map fun (group, isOn) => (group, (byHand.lookup group).getD isOn)
  if occasion = .view then seen else adjusted occasion surroundings seen

/-- How the optional content of a document is looked at: nothing where it has none. -/
def viewing? (file : File) (reading : Reading) : Option OptionalContent.Viewing := do
  let place := file.place
  let properties ← OptionalContent.properties? place file.catalog
  let chosen := (OptionalContent.configurations place properties)[reading.configuration]?
  let configuration := (chosen.map (·.2)).getD []
  return {
    properties, configuration, occasion := reading.occasion, byHand := reading.byHand
    states := statesFor place properties configuration (reading.configuration != 0) reading.occasion (reading.surroundings.getD {}) reading.byHand
    isOfText := reading.configuration != 0 || reading.surroundings.isSome }

/-- With what the content of a page is read, for a transformation to the device. As a part of another page it is clipped to what `clip`
says and not to its box. -/
def context (page : Page) (file : File) (reading : Reading) (matrix : Transform) (box : Rectangle) (clip : Option Clip := none) : Context :=
  let place := page.place file
  let first := GraphicsState.initial matrix box
  let first := match clip with | some clip => { first with clip } | none => first
  Context.withFonts {
    place, resources := page.resources file, first, atPage := first, limits := reading.limits, program := reading.program
    unicode := reading.unicode
    predefined := reading.predefined
    optional := viewing? file reading
    occasion := reading.occasion, elsewhere := reading.elsewhere, pairing := reading.pairing, profile := reading.profile
    overprints := reading.overprints, isForScreen := reading.isForScreen, hasImages := reading.hasImages }

/-- The marks of a page, and how many operators remain in its budget. -/
def marks (page : Page) (file : File) (reading : Reading) (matrix : Transform) (box : Rectangle) (clip : Option Clip := none) : Except Stop
    (Machine × Context × List Mark × Nat) := do
  let context := page.context file reading matrix box clip
  let (marks, left) ← Machine.runStream context reading.limits.depth reading.limits.operators context.first false
      (← page.content file reading.limits)
  return ({ state := context.first }, context, marks, left)

/-- A page that is read, to be asked for the color of any point (table 31, 0xb351c942; 11.6.6): its layers, and what its own group says. -/
structure Sheet where
  layers : List Layer
  isKnockout : Bool
  space : Option ColorSpace
  target : Target
  /-- How many pixels it has along both axes, rounded up. -/
  width : Nat
  height : Nat

/-- The output intents that count for a page (0xbb3bc879, 0x83565b7a): its own, and those of the document for one without any. Tables 29 and
31: 0xd5663212, 0xaa2e1bd7. -/
def _root_.Pdf.intentsFor (file : File) (page : Dictionary) : List Dictionary :=
  let list (entries : Dictionary) : List Dictionary := match (file.place.find? entries "OutputIntents").map file.place.follow with
    | some (.array items) => items.map fun item => (file.place.follow item).entries
    | _ => []
  match list page with | [] => list file.catalog | own => own

/-- The space of the device that the output intents of a page describe (14.11.5): that of the first one with a profile. The space is the
profile's (table 401, 0x5c81e1e1), so colors can be mixed in it. -/
def intendedSpace? (page : Page) (file : File) (limits : Limits) : Except Stop (Option ColorSpace) := do
  let place := file.place
  match (intentsFor file page.entries).filterMap (place.find? · "DestOutputProfile") with
  | [] => return none
  | profile :: _ => (ColorSpace.read place [] (.array [.name "ICCBased", profile]) limits).map some

/-- A page as a sheet. With `asPixels` it is asked for its pixels as the text turns shapes into them (`Target.asPixels`). `more` are marks on
its content, such as those of its annotations, for what the content has left of the budget. -/
def sheet (page : Page) (file : File) (reading : Reading) (device : Device) (pixelsPerPoint : Rat) (asPixels : Bool := false)
    (more : Transform → Rectangle → Machine → Context → (left : Nat) → Except Stop (List Mark × Nat) := fun _ _ _ _ left => .ok ([], left))
    : Except Stop Sheet := do
  let some (box, clip) := page.shownBoxes? file reading.occasion | throw (.wrong ⟨0, .node⟩)
  let (matrix, width, height) := toDevice box (page.quarters file reading.profile) (pixelsPerPoint * page.userUnit file reading.profile)
  let (machine, context, marks, left) ←
    page.marks file { reading with overprints := device.supportsOverprint, isForScreen := device.isScreen } matrix clip
  let (others, left) ← more matrix clip machine context left
  let group ← Machine.groupOf context context.resources (page.get file Gen.Page.Group)
  -- A group that says no space has that of the device, or of the one that an output intent describes (P, 0x7709416f).
  let space ← match group.bind (·.2.2) with
    | some own => pure (some own)
    | none => if reading.followsIntents then page.intendedSpace? file reading.limits else pure none
  return {
    layers := (← Layer.ofMarks context reading.limits.depth left (marks ++ others)).1, isKnockout := (group.map (·.2.1)).getD false
    space
    target := { device, place := context.place, limits := reading.limits, profile := reading.profile, asPixels }, width := width.ceil.toNat, height := height.ceil.toNat }

/-- The color of a point of the device, or of the pixel that has it. -/
def Sheet.at (sheet : Sheet) (medium : List Rat) (p : Point) : Except FunctionFailure (List Rat) :=
  let p := if sheet.target.asPixels then Render.middle p.x.floor p.y.floor else p
  Render.pageAt sheet.target medium sheet.isKnockout sheet.space sheet.layers p

/-! ## The last object at a point (11.7.5.2, annex N) -/

/-- What an object says of the device's work at a point: its look, whether it has a color of `DeviceGray`, and which components of the
device it is opaque for. -/
structure Topmost where
  look : LayerLook
  isGray : Bool
  isOpaque : (component : Nat) → Bool

/-- An object that lets nothing through by its state (0xe18119e7: 0x1f39575e, 0x386a3141, 0xe632dd65). -/
def isPlain (look : LayerLook) (mask : Option Masking) : Bool := look.alpha = 1 && look.blend = .normal && mask.isNone

/-- Whether all of an object is so (0x3c8a46f2): no image among those in it has a soft mask of its own (0xb2772385), and all objects of a
pattern's cell are so as well. -/
def isOpaque : Layer → Bool
  | .object shape (.tiling _ _ layers _) look mask => isPlain look mask && isWhole shape && layers.all isOpaque
  | .object shape _ look mask => isPlain look mask && isWhole shape
  | .group _ _ _ layers look mask => isPlain look mask && layers.all isOpaque
where
  isWhole : Placed → Bool
    | .image image _ => image.soft.isNone
    | _ => true

/-- The components of the device that an object which overprints leaves as they are. Behind those of the process stand the inks of the device. In
a group with another space each component of the process has something of every one of these. -/
def leftAlone (sheet : Sheet) (mixing : Mixing) (look : LayerLook) (source : Source) (sample : Sample)
    : Except FunctionFailure (Nat → Bool) := do
  let (color, inking) ← Render.inkingOf sheet.target mixing look source sample
  let leaves (i : Nat) : Bool := leavesInk inking look.overprintMode mixing.isCmyk (i < mixing.space.size) i (color.getD i 0)
  let n := sheet.target.device.space.size
  return fun i => if n ≤ i then leaves (mixing.space.size + (i - n))
    else if mixing.space.size = n && Mixing.isOfDevice mixing.space then leaves i
    else (List.range mixing.space.size).any leaves

/-- The topmost object at a point with what it says of the device's work (0x26af791e, 0xf407ff19, 0x6dfea946, 0xa06f0ee7): the groups around
it have to let nothing through either (0x0d70ad37). Where it overprints it is opaque only for the components that get its own color
(0x9e357951, 0x750faa3d). -/
def topmost? (sheet : Sheet) (p : Point) (mixing : Mixing) (isAlone : Bool) (layers : List Layer) : Except FunctionFailure (Option Topmost) :=
  layers.attach.reverse.findSomeM? fun ⟨layer, isThere⟩ => do
    match layer, isThere with
    | .object shape source look mask, _ =>
      let some sample ← Render.shapeAt shape look (fun _ => Render.colorOf sheet.target mixing p source) p sheet.target.asPixels
        | return none
      if sample.shape = 0 then return none
      let isWhole := isAlone && isOpaque (.object shape source look mask) && sample.alpha = 1
      let isGray := match source with | .color .gray _ => true | _ => false
      if !(look.overprint && sheet.target.device.supportsOverprint) then return some { look, isGray, isOpaque := fun _ => isWhole }
      let isLeft ← leftAlone sheet mixing look source sample
      return some { look, isGray, isOpaque := fun i => isWhole && !isLeft i }
    | .group isIsolated _ space layers look mask, isThere =>
      have := List.sizeOf_lt_of_mem isThere
      if Render.clipHas sheet.target.asPixels look.regions p then
        topmost? sheet p (mixing.below isIsolated (sheet.target.spaceOf space)) (isAlone && isPlain look mask) layers
      else return none
termination_by layers
decreasing_by simp at this; omega

/-- The objects at a point that are not fully transparent there, the topmost one first, each with the components that it marks (N.3:
0x4930d059, 0xf7037474). One is transparent where it has no shape, by its own state (0x85c74578) or by that of a group around it (0xe387a339),
and where its constant for the opacity is 0 and no group around it is a knockout group (0xf50bf906). That is asked for each point by itself,
with its soft mask and the cells of its pattern (0xf8090696, 0x641d0601, 0x8b25f88b, 0x80512562). -/
def seenAt (sheet : Sheet) (p : Point) (mixing : Mixing) (isInKnockout : Bool) (layers : List Layer) : Except FunctionFailure (List Topmost) :=
  layers.attach.reverse.flatMapM fun ⟨layer, isThere⟩ => do
    match layer, isThere with
    | .object shape source look mask, _ =>
      let some sample ← Render.shapeAt shape look (fun _ => Render.colorOf sheet.target mixing p source) p sheet.target.asPixels
        | return []
      let own ← Render.inputs sheet.target mixing p look mask
      if sample.shape * own.maskShape * own.constantShape = 0 || look.alpha = 0 && !isInKnockout then return []
      let isGray := match source with | .color .gray _ => true | _ => false
      -- An object that doesn't overprint counts for all components, also for those that it has nothing of (0x3be7551d).
      if !(look.overprint && sheet.target.device.supportsOverprint) then return [{ look, isGray, isOpaque := fun _ => true }]
      let isLeft ← leftAlone sheet mixing look source sample
      return [{ look, isGray, isOpaque := fun i => !isLeft i }]
    | .group isIsolated isKnockout space layers look mask, isThere =>
      have := List.sizeOf_lt_of_mem isThere
      if !Render.clipHas sheet.target.asPixels look.regions p then return []
      let own ← Render.inputs sheet.target mixing p look mask
      if own.maskShape * own.constantShape = 0 then return []
      seenAt sheet p (mixing.below isIsolated (sheet.target.spaceOf space)) (isInKnockout || isKnockout) layers
termination_by layers
decreasing_by simp at this; omega

/-- Whose halftone and whose function count where objects lie on each other, for which annex N has two ways (N.1: 0xf1f85691, 0x081f8558). -/
inductive Approach where
  /-- Those of the topmost object, if it is opaque and so all that is seen (11.7.5.2; N.2, 0x976c9de3). -/
  | topmost
  /-- Those of the topmost object that isn't fully transparent, be it opaque or not (N.3, 0x55587fea). -/
  | byObject
deriving Repr, DecidableEq, Inhabited

/-- The object that says how a component is made at a point, or none, and then the page's own halftone and function count (0x2ce592b5; N.2,
0x460e2f16; N.3, 0x9f0896bb). Where objects overprint, each component has the topmost one that marks it (N.2, 0x69ac08c5; N.3: 0x144a294c,
0xc7e968d2), and one that nothing marks has that of the topmost object (N.3, 0xdd1d0233). -/
def Sheet.workerAt? (sheet : Sheet) (approach : Approach) (p : Point) (component : Nat) : Except FunctionFailure (Option Topmost) := do
  let device := sheet.target.device
  let mixing : Mixing := { space := (sheet.target.spaceOfPage sheet.space).getD device.space, inks := device.inks }
  match approach with
  | .topmost => return (← topmost? sheet p mixing true sheet.layers).filter (·.isOpaque component)
  | .byObject =>
    let all ← seenAt sheet p mixing false sheet.layers
    return all.find? (·.isOpaque component) <|> all.head?

/-- What the device does with a component at a point: the function and the screen of the object that counts there, and otherwise its own. A
halftone's function comes before that of the graphics state (10.5, 0xed435d41; N.3, 0x6e2e0117), and its screens are by the names of the
components (10.6.5.6: 0x6d8d71f9, 0x64d027e2). -/
def Sheet.workAt (sheet : Sheet) (ownTransfer : List Tone) (ownScreen : Halftone) (p : Point) (component : Nat) (approach : Approach := .topmost)
    : Except FunctionFailure (Tone × Halftone × Point × Bool) := do
  let device := sheet.target.device
  let name := device.components.getD component ""
  let functionOf (tones : List Tone) (halftone : Halftone) (isGray : Bool) : Tone := match halftone.forInk name with
    | .one _ (some transfer) => transfer
    | _ => if isGray && device.space.size = 4 && component < 4 then transferFor tones 1 0 else transferFor tones device.space.size component
  match ← sheet.workerAt? approach p component with
  | some one =>
    let halftone ← match one.look.halftone with
      | none => pure ownScreen
      | some object => match Halftone.read sheet.target.place sheet.target.limits 3 object with
        | .ok .default => pure ownScreen
        | .ok own => pure own
        | .error stop => throw (.wrong stop)
    return (functionOf (one.look.transferTones.getD ownTransfer) halftone one.isGray, halftone.forInk name,
      one.look.halftoneOrigin.getD ⟨0, 0⟩, one.isGray)
  | none => return (functionOf ownTransfer ownScreen false, ownScreen.forInk name, ⟨0, 0⟩, false)

/-- What the device gets for a color of its space (10.5): each component through its transfer function (11.7.5.2: 0x2ce592b5, 0x9e357951). A
gray that goes to four inks uses the function for gray alone, and the three others stay 0 (10.5: 0x02853307, 0xd1f78206, 0x454f2b30). -/
def Sheet.toDevice (sheet : Sheet) (ownTransfer : List Tone) (p : Point) (color : List Rat) (ownScreen : Halftone := .default)
    (approach : Approach := .topmost) : Except FunctionFailure (List Rat) := do
  let device := sheet.target.device
  color.zipIdx.mapM fun (x, i) => do
    let (function, _, _, isGray) ← sheet.workAt ownTransfer ownScreen p i approach
    if isGray && device.space.size = 4 && i < 3 then return x
    let isInk := device.space.isSubtractive || device.space.size ≤ i
    let light ← transferred function isInk x
    return if isInk then 1 - light else light

/-- A pixel of a device that has each component in `steps` steps from nothing to all of its light, as in one with only two of them
(10.6.1: 0x35b7bb92, 0x0a49b268, 0xd0c04056; 10.6.2, 0xff12036e; 10.6.4, 0xb422cd16), from its color by `toDevice`: how many steps of its
light there are, by the screen of the topmost object, which begins at the origin that this says (table 57: 0x6cc7a50a, 0xc0319439; table 52,
0xb728f166). `ownScreen` is the device's, and has to be one. `resolution` is how many pixels an inch has. -/
def Sheet.pixel (sheet : Sheet) (ownTransfer : List Tone) (ownScreen : Halftone) (resolution : Rat) (x y : Int) (color : List Rat)
    (steps : Nat := 1) (approach : Approach := .topmost) : Except FunctionFailure (List Nat) := do
  let device := sheet.target.device
  let p := Render.middle x y
  (← sheet.toDevice ownTransfer p color ownScreen approach).zipIdx.mapM fun (own, i) => do
    let light := if device.space.isSubtractive || device.space.size ≤ i then 1 - own else own
    let (_, halftone, origin, _) ← sheet.workAt ownTransfer ownScreen p i approach
    match halftone with
    | .one screen _ => Halftone.level screen resolution steps light (x - origin.x.floor) (y - origin.y.floor)
    | _ => throw .undefinedResult

end Page

/-! ## Guidelines for the boxes of a page (14.11.2.2) -/

/-- How the border of a box is drawn on a screen (table 397). Table 397: 0x8d63d5c5, 0x5f63c651, 0x22ff0c68, 0x75195e58. -/
structure Guideline where
  color : List Rat
  width : Rat
  isDashed : Bool
  dashes : List Rat
deriving Repr, DecidableEq

/-- What `BoxColorInfo` says for a box by its name (table 31: 0xef8cee8f, 0xa33aceed; 14.11.2.2, 0x2cb53918), or nothing, and then whoever
shows it knows it. -/
def Page.guideline? (page : Page) (file : File) (box : String) : Option Guideline := do
  let place := page.place file
  let entries := (← page.get file Gen.Page.BoxColorInfo).entries
  let own := (place.follow (← place.find? entries box)).entries
  -- Table 396: 0xb7306003, 0x796b04e2, 0xd79ffaba, 0x0850788c
  guard (place.find? page.entries box).isSome
  let get := Gen.BoxStyle.get place own
  let numbers (entry : Entry) := ((get entry).bind (Function.numbers? place)).getD []
  return { color := numbers Gen.BoxStyle.C, width := ((get Gen.BoxStyle.W).bind Object.number?).getD 1
           isDashed := get Gen.BoxStyle.S == some (.name "D"), dashes := numbers Gen.BoxStyle.D }

end Pdf
