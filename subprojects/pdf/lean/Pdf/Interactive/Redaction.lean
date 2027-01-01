import Pdf.Graphics.Extent
import Pdf.Interactive.Change
import Pdf.Interactive.Comment
import Pdf.Graphics.Cutting
import Pdf.Interactive.Look
import Pdf.Interchange.Structure
import Pdf.Reach
import Std.Data.HashMap

/-!
# A document whose redactions are applied (ISO 32000-2, 12.5.6.23)

An annotation marks what is to go, and whoever applies it gets a document that has nothing of that any more. The streams of the page are
written again without it, with the images and the forms that they show, and what is beside a region stays as it was.

- **A glyph** goes as a whole if it has anything in a region, for its code says all of it. The text moves as far as it would have. What a
  glyph has is the box of its outline and that of its line, so a space goes, too.
- **A filled path**, **a line** and **a path that clips** keep what of them is outside. Curves are the lines that a fill takes for them, and
  a line that is cut ends so far from the region that its width doesn't reach into it.
- **An image** keeps its other samples. Those in a region are 0, in its masks as well, and no other copy of them stays.
- **A form** or **an image** gets an object of its own for the place where it is painted, since it can be painted at others.
- **A shading** says nothing but its colors, which are the same beside the region, so it is only clipped.
- **What says the content in another way** goes with it: texts of marked content and of the tree of structure, other annotations, the value
  of a field, small pictures and what programs keep for themselves. So do resources that nothing is painted with any more.

A cell of a pattern, a mesh and a soft mask have content of their own that is painted in other places, too. What loses something while one
of them has a part in it is refused by name. What nobody can connect with a place of the page is not touched: files in the document,
scripts, the titles of its outline, its metadata, and the glyphs that a font has.
-/

namespace Pdf

open Raster (FillRule Point Transform)

namespace Redaction

/-! ## What is written -/

/-- The kind of resource that an operator takes by a name, and that name: the last operand, for the first one of marked content is its tag.
-/
def resourceOf? (operator : String) (operands : List Object) : Option (String × String) := do
  let kind ← match operator with
    | "Tf" => some "Font" | "gs" => some "ExtGState" | "Do" => some "XObject" | "sh" => some "Shading" | "scn" | "SCN" => some "Pattern"
    | "BDC" | "DP" => some "Properties" | _ => none
  match if operator == "Tf" then operands.head? else operands.getLast? with
  | some (.name name) => some (kind, name)
  | _ => none

/-- An operator with its operands, in a line of its own. -/
def operatorOf? (operator : String) (operands : List Object) : Option ByteArray := do
  let operands ← operands.mapM Write.object?
  return ⟨(operands.flatMap (· ++ [32]) ++ Write.ascii operator ++ [10]).toArray⟩

/-- What is written for one content stream. -/
structure Written where
  /-- The operators, the last first, and how many they are. -/
  operators : List ByteArray := []
  count : Nat := 0
  /-- Whether all of them could be written. -/
  isWhole : Bool := true
  /-- The resources that they name, and the patterns and fonts that something is painted with. All others don't stay. -/
  used : List (String × String) := []
  painted : List Object := []
  /-- The resources that are new, each with its kind and its name. -/
  renamed : List (String × String × Object) := []
  /-- The new objects of the document, and the number that the next one gets. -/
  objects : List (Nat × Object) := []
  next : Nat

def Written.raw (written : Written) (operator : ByteArray) : Written :=
  { written with operators := operator :: written.operators, count := written.count + 1 }

def Written.say (written : Written) (operator : String) (operands : List Object := []) : Written :=
  let used := (resourceOf? operator operands).toList.filter (!written.used.contains ·) ++ written.used
  match operatorOf? operator operands with
  | some own => { written with used }.raw own
  | none => { written with isWhole := false }

/-- Something stays that is painted with these. -/
def Written.paints (written : Written) (objects : List Object) : Written :=
  { written with painted := objects.filter (!written.painted.contains ·) ++ written.painted }

/-- The resources of a kind. -/
def ofKind (place : Place) (resources : Dictionary) (kind : String) : Dictionary :=
  ((place.find? resources kind).map fun object => (place.follow object).entries).getD []

def Written.object (written : Written) (object : Object) : Written × Object :=
  ({ written with objects := written.objects ++ [(written.next, object)], next := written.next + 1 }, .reference written.next 0)

/-- An object of the document among the resources of the stream, by a name that none of them has. -/
def Written.naming (written : Written) (context : Context) (kind : String) (object : Object) : Written × String :=
  let taken := (ofKind context.place context.resources kind).map (·.1) ++ written.renamed.map fun (_, name, _) => name
  let names := (List.range (taken.length + 1)).map fun k => s!"Redacted{k}"
  let name := (names.find? (!taken.contains ·)).getD ""
  ({ written with renamed := written.renamed ++ [(kind, name, object)] }, name)

/-- The same for a new one. -/
def Written.named (written : Written) (context : Context) (kind : String) (object : Object) : Written × String :=
  let (written, reference) := written.object object
  written.naming context kind reference

/-- A number with ten digits behind the point. -/
def number (x : Rat) : Object := .real (((x * 10 ^ 10 + 1 / 2).floor : Rat) / 10 ^ 10)

/-- A path of straight lines, by points of the device, with the way back to user space. -/
def Written.path (written : Written) (back : Transform) (all : List (List Point × Bool)) : Written :=
  all.foldl (init := written) fun written (corners, isClosed) => match corners.map back.apply with
    | [] => written
    | first :: rest =>
      let line (written : Written) (operator : String) (p : Point) : Written := written.say operator [number p.x, number p.y]
      let written := rest.foldl (init := line written "m" first) fun written p => line written "l" p
      if isClosed then written.say "h" else written

/-- A cell with nothing in it, for a pattern that a stream sets and paints nothing with any more. -/
def emptyCell : Object :=
  .stream [("PatternType", .integer 1), ("PaintType", .integer 1), ("TilingType", .integer 1), ("BBox", .array ([0, 0, 1, 1].map .integer)),
    ("XStep", .integer 1), ("YStep", .integer 1), ("Resources", .dictionary []), ("Length", .integer 0)] .empty

/-- A font for one that a stream sets and shows nothing with any more, since the glyphs of that one say which letters stood there. -/
def otherFont : Object := .dictionary [("Type", .name "Font"), ("Subtype", .name "Type1"), ("BaseFont", .name "Helvetica")]

/-- The resources of a stream with those that are new and without all that its operators don't name, for what they painted could be read
there. Spaces of colors say nothing but colors, and an image in the stream can name one. -/
def Written.resources (written : Written) (context : Context) : Written × Dictionary :=
  let place := context.place
  let isLeft (kind : String) (object : Object) : Bool := !["Pattern", "Font"].contains kind || written.painted.contains object
  let kinds := (context.resources.map (·.1) ++ written.renamed.map (·.1)).eraseDups
  let (written, cell) := written.object emptyCell
  (written, kinds.filterMap fun kind =>
    if ["ColorSpace", "ProcSet"].contains kind then (place.find? context.resources kind).map (kind, ·)
    else
      let own := (ofKind place context.resources kind).filter fun (name, _) => written.used.contains (kind, name)
      let own := own.map fun (name, object) => (name, if isLeft kind object then object else if kind == "Font" then otherFont else cell)
      let new := written.renamed.filterMap fun (of, name, object) => if of == kind then some (name, object) else none
      if own.isEmpty && new.isEmpty then none else some (kind, .dictionary (own ++ new)))

/-- A stream without a filter. -/
def plainStream (entries : Dictionary) (data : ByteArray) : Object :=
  .stream (Write.set (entries.filter fun (key, _) => !["Filter", "DecodeParms", "F", "FFilter", "FDecodeParms", "DL"].contains key)
    [("Length", .integer data.size)]) data

def Written.stream? (written : Written) (entries : Dictionary) : Except Stop Object :=
  if written.isWhole then .ok (plainStream entries (written.operators.reverse.foldl (· ++ ·) .empty)) else .error (.wrong ⟨0, .object⟩)

/-! ## What is in a region -/

def isIn (regions : List (List Point)) (corners : List Point) : Bool := regions.any fun region => Cutting.meets region corners

/-- The corners of a contour, with its curves as the lines that a fill takes for them (10.7.2). -/
def cornersOf (contour : Raster.Contour) : List Point :=
  let all := (linesOf [contour]).foldl (init := [contour.start]) fun before line =>
    if before.head? = some line.b then before else line.b :: before
  let all := all.reverse
  -- A fill closes every contour, and its last line leads back to the beginning.
  let stop := (contour.segments.getLast?.map Raster.Segment.stop).getD contour.start
  if 1 < all.length && (contour.closed || stop ≠ contour.start) && all.getLast? = some contour.start then all.dropLast else all

/-- Whether a line of a path goes through a region. Where none does, the path has all of the region or nothing of it. -/
def crosses (regions : List (List Point)) (lines : List (List Point)) : Bool :=
  lines.any fun corners => (corners.zip (corners.drop 1 ++ corners.take 1)).any fun (p, q) => isIn regions [p, q]

/-- What a glyph has on the device: the box of its outline or of what its stream paints, and that of its line from as deep as letters go to
as high. -/
def glyphCorners (glyph : Option Machine.ShownGlyph) (painted : Option Rectangle) (text : ShownText) (isVertical : Bool) : List (List Point) :=
  let box : Option Rectangle := match glyph with | some (.outline path) => pathExtent? path | _ => painted
  let own : List (List Point) := box.toList.map (·.corners)
  let (low, high) : Rat × Rat := (-1 / 4, 3 / 4)
  let line : List Point := if isVertical then [⟨-1 / 2, 0⟩, ⟨1 / 2, 0⟩, ⟨1 / 2, text.advance⟩, ⟨-1 / 2, text.advance⟩]
    else [⟨0, low⟩, ⟨text.advance, low⟩, ⟨text.advance, high⟩, ⟨0, high⟩]
  line.map text.matrix.apply :: own

/-- An image without what the regions have of it, and with masks that have nothing of it either: its dictionary, and its data without a
filter. Another image for the printer, and what somebody says about the data, go. -/
def imageWithout (place : Place) (limits : Limits) (matrix : Transform) (regions : List (List Point)) :
    (depth : Nat) → (entries : Dictionary) → (data : ByteArray) → (components : Nat) → Except Stop (Dictionary × ByteArray)
  | 0, _, _, _ => .error (.limit "masks of images in each other")
  | depth + 1, entries, data, components => do
    let (entries, data, colors) ← Filter.Jpx.withoutFilter place entries data limits
    let isMask := Image.flag place entries Gen.Image.ImageMask
    let bits := match Gen.Image.get place entries Gen.Image.BitsPerComponent with | some (.integer n) => n.toNat | _ => 1
    let (components, bits) := if isMask then (1, 1) else (colors.getD components, bits)
    let samples ← Image.readSamples place entries data components bits limits
    let mask (key : String) : Except Stop (Option (String × Object)) := match (place.find? entries key).map place.follow with
      | some (.stream own data) => do
        let (own, data) ← imageWithout place limits matrix regions depth own data 1
        return some (key, plainStream own data)
      -- The colors that are left out are the same for all samples.
      | some (.array colors) => return some (key, .array colors)
      | _ => return none
    let masks := (← mask "SMask").toList ++ (← mask "Mask").toList
    let others := ["SMask", "Mask", "Filter", "DecodeParms", "Alternates", "OPI", "Metadata", "ID", "Measure", "PtData", "AF"]
    -- A stencil paints nothing there, which is a 1 unless it says the other way round.
    let isOne := isMask && ((Gen.Image.get place entries Gen.Image.Decode).bind (Function.numbers? place)) != some [1, 0]
    let own := Annotation.withoutRegions { samples, space := .gray, decode := [] } matrix regions isOne
    return (entries.filter (fun (key, _) => !others.contains key) ++ masks, own.samples.data)

/-! ## Which resources a stream uses -/

/-- The resources that the operators of a stream name, as far as it can be read. -/
def usedIn (context : Context) (bytes : ByteArray) : (fuel pos : Nat) → List (String × String) → List (String × String)
  | 0, _, all => all
  | fuel + 1, pos, all => match objectsAt bytes pos false context.limits.depth with
    | .ok ((_, .word "BI"), next) => match objectsAt bytes next false context.limits.depth with
      | .ok ((objects, _), next) =>
        let entries := Image.inlineEntries ((Machine.inlineDictionary objects).getD []) context.spaces
        match Machine.inlineData bytes next entries (Machine.plainSize context.place entries) with
        | .ok (_, next) => usedIn context bytes fuel next all
        | .error _ => all
      | .error _ => all
    | .ok ((operands, .word operator), next) => usedIn context bytes fuel next ((resourceOf? operator operands).toList ++ all)
    | _ => all

/-- The resources that a stream needs: those that it names, and those that forms and glyphs without any of their own take from it (7.8.3).
-/
def neededBy (context : Context) : (depth : Nat) → (bytes : ByteArray) → List (String × String)
  | 0, _ => []
  | depth + 1, bytes =>
    let place := context.place
    let ofStream (object : Object) : List (String × String) := match place.follow object with
      | .stream entries data => if (place.find? entries "Resources").isSome then []
        else match decoded place entries data context.limits with | .ok bytes => neededBy context depth bytes | .error _ => []
      | _ => []
    let own := (usedIn context bytes (bytes.size + 1) 0 []).eraseDups
    own ++ own.flatMap fun (kind, name) => match kind, (ofKind place context.resources kind).lookup name with
      | "XObject", some object => ofStream object
      | "Font", some font =>
        let entries := (place.follow font).entries
        if (place.find? entries "Resources").isSome then [] else (ofKind place entries "CharProcs").flatMap fun (_, glyph) => ofStream glyph
      | _, _ => []

/-- With what the glyphs need that are shown. What they paint with stays as well. -/
def Written.withGlyphs (written : Written) (context : Context) : Written :=
  let place := context.place
  let fonts := (ofKind place context.resources "Font").filter fun (name, font) =>
    written.used.contains ("Font", name) && written.painted.contains font
  let used := fonts.flatMap fun (_, font) =>
    let entries := (place.follow font).entries
    if (place.find? entries "Resources").isSome then [] else (ofKind place entries "CharProcs").flatMap fun (_, glyph) => match place.follow glyph with
      | .stream own data => if (place.find? own "Resources").isSome then []
        else match decoded place own data context.limits with | .ok bytes => neededBy context context.limits.depth bytes | .error _ => []
      | _ => []
  { written with used := used ++ written.used }.paints (used.filterMap fun (kind, name) => (ofKind place context.resources kind).lookup name)

/-! ## A walk through one stream -/

/-- Marked content that is open: whether something was taken out of it since it began, the place of its operator among those that are
written, and its operands, with the properties as they are. -/
structure Marked where
  hasLost : Bool := false
  place : Nat
  tag : Option Object
  name : Option Object
  entries : Dictionary

/-- The machine as the operators left it, what is written, and the marked content that is open, the innermost first. -/
structure Walk where
  machine : Machine
  written : Written
  marked : List Marked := []
  /-- The operators that remain. -/
  budget : Nat
  hasLost : Bool := false
  /-- Whether the text object that is open had letters for the clip, which all can be gone. -/
  hadClip : Bool := false
  /-- The sequences that have lost something, by their stream, which is none for this one, and their number; and the forms and images that
  others stand for, each with the number of that one. -/
  sequences : List (Option (Nat × Nat) × Nat) := []
  replaced : List ((Nat × Nat) × Nat) := []

/-- Something was taken out: every mark around it has lost something, and so has the stream. -/
def Walk.lost (walk : Walk) : Walk :=
  { walk with hasLost := true, marked := walk.marked.map ({ · with hasLost := true }) }

def Walk.say (walk : Walk) (operator : String) (operands : List Object := []) : Walk :=
  { walk with written := walk.written.say operator operands }

/-- Properties of marked content, or entries of an element, without what they say of its text: another text, one that stands for it, and an
expansion (14.9.3 to 14.9.5). Nobody knows which part of the content it is about, so it goes wherever that has lost something. -/
def withoutTexts (entries : Dictionary) : Dictionary := entries.filter fun (key, _) => 
  !["ActualText", "Alt", "E", "Contents", "T", "Phoneme", "AF"].contains key

/-- The end of marked content. Where something was taken out of it its operator gets properties without texts, and otherwise it names those
that it has named. -/
def Walk.closed (walk : Walk) : Walk := match walk.marked with
  | [] => walk
  | one :: rest =>
    let walk := { walk with marked := rest }
    let written := walk.written
    let number := ((one.entries.find? (·.1 == "MCID")).map (·.2)).bind Object.natural?
    let less := withoutTexts one.entries
    let isOther := one.hasLost && less.length < one.entries.length
    let walk := if one.hasLost then { walk with sequences := number.toList.map (none, ·) ++ walk.sequences } else walk
    let operands := one.tag.toList ++ if isOther then [.dictionary less] else one.name.toList
    match one.tag, one.name, operatorOf? "BDC" operands with
    | some _, some name, some own =>
      let used := if isOther then written.used else (resourceOf? "BDC" [name]).toList ++ written.used
      let place := written.count - 1 - one.place
      { walk with written := { written with used, operators := written.operators.set place own } }
    | some _, some _, none => { walk with written := { written with isWhole := false } }
    | _, _, _ => walk

/-- The end of a stream: what is still open is closed, for whoever reads pairs that are not nested (`Pairing`). -/
def Walk.ended (walk : Walk) : Walk :=
  let walk := walk.machine.pairs.foldl (init := walk) fun walk pair => walk.say (match pair with
    | .saved .. => "Q" | .text _ => "ET" | .compatibility => "EX" | .content .. => "EMC")
  walk.marked.foldl (fun walk _ => walk.closed) walk

/-! ## Text -/

/-- Everything that the walk needs beside itself: how the stream is read, the regions, the letters of a clip that is cut, and how many
streams can be in each other. -/
structure Around where
  context : Context
  regions : List (List Point)

/-- A string that is shown, without the glyphs that are in a region: parts of it, and for what is gone a move as long as it, in thousandths
of the size (9.4.3). `none` where nothing is gone. -/
def partsOf (machine : Machine) (shown : List (Bool × Font.Shown)) : Option (List Object) :=
  let text := machine.state.text
  if shown.all fun (isGone, _) => !isGone then none
  else some ((shown.foldl (init := ([] : List Object)) fun before (isGone, one) =>
    if isGone then
      let along := one.advance * text.size + text.charSpacing + (if one.isSpace then text.wordSpacing else 0)
      let move : Rat := if text.size = 0 then 0 else -along / text.size * 1000
      match before with
      | .real x :: rest => .real (x + move) :: rest
      | _ => .real move :: before
    else match before with
      | .string bytes :: rest => .string (bytes ++ ⟨one.code.toArray⟩) :: rest
      | _ => .string ⟨one.code.toArray⟩ :: before).reverse.map fun | .real x => number x | object => object)

/-- A string as it is written, what its glyphs add to a clip without those that are gone, and the machine behind it. -/
def shownIn (around : Around) (depth budget : Nat) (machine : Machine) (string : ByteArray) :
    Except Stop (Option (List Object) × Raster.Path × Machine) := do
  let context := around.context
  let some object := machine.state.text.font | throw (.wrong ⟨0, .font⟩)
  let (font, program) ← context.font object
  let (all, clip, next) ← (← font.glyphsOf program context.unicode string).foldlM (init := (([] : List (Bool × Font.Shown)),
      ([] : List Raster.Path), machine)) fun (before, clip, machine) one => do
    let (glyphs, texts, next) := machine.glyphsAt font program [one]
    let painted ← match glyphs with
      | [.content stream matrix] =>
        -- A glyph that isn't painted says what it is all the same.
        let text := { machine.state.text with mode := 0 }
        let seen := { machine with marks := [], textClip := [], state := { machine.state with clip := [], text } }
        (Machine.paintGlyphs context depth budget seen font [.content stream matrix]).map fun (painted, _) => extentOf painted.marks
      | _ => pure none
    let isGone := (glyphCorners glyphs.head? painted (texts.headD default) font.isVertical).any (isIn around.regions)
    let outlines := if isGone then [] else glyphs.filterMap fun | .outline path => some path | _ => none
    return ((isGone, one) :: before, outlines ++ clip, next)
  return (partsOf machine all.reverse, if 4 ≤ machine.state.text.mode then clip.reverse.flatten else [], next)

/-- The objects that the current colors paint with, and the font of what is shown. -/
def paintsOf (state : GraphicsState) (fills draws : Bool) : List Object :=
  (if fills then state.nonstroking.pattern.toList else []) ++ if draws then state.stroking.pattern.toList else []

/-- An operator that shows text, without the glyphs that are in a region. What sets a parameter or goes to the next line first does so by
itself where something is gone. `after` is the walk behind the operator as it stands. -/
def showText (around : Around) (depth : Nat) (walk after : Walk) (operator : String) (operands : List Object) : Except Stop Walk := do
  let context := around.context
  let before : List (String × List Object) := match operator, operands with
    | "'", _ => [("T*", [])]
    | "\"", [word, character, _] => [("Tw", [word]), ("Tc", [character]), ("T*", [])]
    | _, _ => []
  let items := match operands.getLast? with | some (.array items) => items | some string => [string] | none => []
  let depth := depth + 1
  let machine ← before.foldlM (init := walk.machine) fun machine (operator, operands) =>
    (Machine.step context depth walk.budget machine operator operands).map (·.1)
  let isVertical := match machine.state.text.font with
    | some object => ((context.font object).toOption.map (·.1.isVertical)).getD false
    | none => false
  let (all, clip, _) ← items.foldlM (init := (([] : List (Option (List Object) × Object)), walk.machine.textClip, machine))
    fun (all, clip, machine) item => match item, item.number? with
      | .string string, _ => do
        let (parts, own, next) ← shownIn around depth walk.budget machine string
        return ((parts, item) :: all, clip ++ own, next)
      | _, some amount => return ((none, item) :: all, clip, machine.adjusted isVertical amount)
      | _, none => return ((none, item) :: all, clip, machine)
  let hadClip := after.hadClip || !after.machine.textClip.isEmpty
  let after := { after with hadClip, machine := { after.machine with textClip := clip } }
  let mode := walk.machine.state.text.mode
  -- A glyph that is a stream takes both colors in any mode but the one that shows nothing.
  let paints := paintsOf walk.machine.state (mode != 3) (mode != 3) ++ walk.machine.state.text.font.toList
  let keeps (walk : Walk) : Walk := { walk with written := walk.written.paints paints }
  if all.all fun (parts, _) => parts.isNone then return (keeps after).say operator operands
  let left := all.reverse.flatMap fun (parts, item) => parts.getD [item]
  let after := if left.any fun | .string bytes => !bytes.isEmpty | _ => false then keeps after else after
  return ((before.foldl (fun after (operator, operands) => after.say operator operands) after).say "TJ" [.array left]).lost

/-! ## Paths -/

/-- A line that stands for a part of a curve (`Stroke.pointsOf`): which curve of a path it is, the curve, the part, and the ends. -/
structure Chord where
  number : Nat
  curve : Raster.Cubic
  first : Rat
  last : Rat
  start : Point
  stop : Point

/-- The lines that stand for the curves of a path, by each of their ends. -/
abbrev Chords := Std.HashMap (Int × Nat × Int × Nat) (List Chord)

def keyOf (p : Point) : Int × Nat × Int × Nat := (p.x.num, p.x.den, p.y.num, p.y.den)

/-- The part of a curve that a line from one point to another stands for, if it does: a chord, or a part of one that has an end of it, for a
dash or a region begins anywhere. A part without an end of it is a line by itself. -/
def Chords.find? (chords : Chords) (p q : Point) : Option (Nat × Raster.Cubic × Rat × Rat) :=
  let place? (chord : Chord) (x : Point) : Option Rat :=
    let (dx, dy, x, y) := (chord.stop.x - chord.start.x, chord.stop.y - chord.start.y, x.x - chord.start.x, x.y - chord.start.y)
    let s := (x * dx + y * dy) / (dx * dx + dy * dy)
    if x * dy = y * dx && 0 ≤ s && s ≤ 1 then some s else none
  (chords.getD (keyOf p) [] ++ chords.getD (keyOf q) []).findSome? fun chord => match place? chord p, place? chord q with
    | some s, some t => if s < t && (s = 0 || t = 1) then
        let along (s : Rat) : Rat := chord.first + s * (chord.last - chord.first)
        some (chord.number, chord.curve, along s, along t)
      else none
    | _, _ => none

/-- A path that is filled, without what the regions have of it. Its parts have nothing in common, so they are one path and painted once. -/
def Written.filled (written : Written) (machine : Machine) (path : Raster.Path) (regions : List (List Point)) (rule : FillRule) : Written :=
  let back := (Matrix.inverse? machine.state.matrix).getD {}
  match (Cutting.outsideAll regions (path.map cornersOf)).flatten with
  | [] => written
  | parts => ((written.paints (paintsOf machine.state true false)).path back (parts.map (·, true))).say (if rule = .nonzero then "f" else "f*")

/-- A path as it stands, with its curves. -/
def Written.whole (written : Written) (back : Transform) (path : Raster.Path) : Written :=
  let point (p : Point) : List Object := let p := back.apply p; [number p.x, number p.y]
  path.foldl (init := written) fun written contour =>
    let start := (written.say "m" (point contour.start), contour.start)
    let (written, _) : Written × Point := contour.segments.foldl (init := start) fun (written, before) segment => match segment with
      | .line p => (written.say "l" (point p), p)
      | .quad c p =>
        let near (q : Point) : Point := ⟨(q.x + 2 * c.x) / 3, (q.y + 2 * c.y) / 3⟩
        (written.say "c" (point (near before) ++ point (near p) ++ point p), p)
      | .cubic c₁ c₂ p => (written.say "c" (point c₁ ++ point c₂ ++ point p), p)
    if contour.closed then written.say "h" else written

/-- Where the lines are that stand for the curves of a path. -/
def chordsOf (space : Transform) (path : Raster.Path) : Chords :=
  let curves := path.flatMap fun contour =>
    (contour.segments.foldl (init := (([] : List Raster.Cubic), contour.start)) fun (all, before) segment => match segment with
      | .line p => (all, p)
      | .quad c p => (.ofQuad before c p :: all, p)
      | .cubic c₁ c₂ p => (⟨before, c₁, c₂, p⟩ :: all, p)).1
  curves.zipIdx.foldl (init := ∅) fun all (curve, number) =>
    let n := Stroke.parts space curve
    let at' (i : Nat) : Point := cubicAt curve.p₀ curve.p₁ curve.p₂ curve.p₃ ((i : Rat) / n)
    (List.range n).foldl (init := all) fun all (i : Nat) =>
      let one : Chord := { number, curve, first := (i : Rat) / n, last := ((i + 1 : Nat) : Rat) / n, start := at' i, stop := at' (i + 1) }
      if one.start = one.stop then all
      else [one.start, one.stop].foldl (init := all) fun all p => all.insert (keyOf p) (one :: all.getD (keyOf p) [])

/-- A part of a curve, as a curve. -/
def partOf (c : Raster.Cubic) (first last : Rat) : Raster.Segment :=
  let way (t : Rat) (p q : Point) : Point := ⟨p.x + t * (q.x - p.x), p.y + t * (q.y - p.y)⟩
  -- The blossom of the curve: three steps of the algorithm by which curves are cut, each at a place of its own (8.5.2.2).
  let at' (r s t : Rat) : Point :=
    let (a, b, c) := (way r c.p₀ c.p₁, way r c.p₁ c.p₂, way r c.p₂ c.p₃)
    way t (way s a b) (way s b c)
  .cubic (at' first first last) (at' first last last) (at' last last last)

/-- A line through some corners, with curves for those of its sides that stand for curves. So a place in a curve is no corner, where a pen
could draw a tip (`Stroke.Line`). -/
def asCurves (chords : Chords) (corners : List Point) (isClosed : Bool) : Raster.Contour :=
  let sides := corners.zip (corners.drop 1 ++ if isClosed then corners.take 1 else [])
  let parts := sides.foldl (init := ([] : List (Raster.Segment ⊕ (Nat × Raster.Cubic × Rat × Rat)))) fun all (p, q) =>
    match chords.find? p q, all with
    | some (k, c, first, last), .inr (j, c', first', last') :: rest =>
      if k = j && last' = first then .inr (k, c, first', last) :: rest else .inr (k, c, first, last) :: .inr (j, c', first', last') :: rest
    | some found, _ => .inr found :: all
    | none, _ => .inl (.line q) :: all
  { start := corners.headD ⟨0, 0⟩, closed := isClosed
    segments := parts.reverse.map fun | .inl segment => segment | .inr (_, c, first, last) => partOf c first last }

/-- Whether a pen has anything in a region with one of the pieces that it paints (`Stroke.Piece`). -/
def hasPiece (regions : List (List Point)) (half : Rat) (pieces : List Stroke.Piece) : Bool := pieces.any fun
  | .polygon corners => isIn regions corners
  | .disk p ahead => regions.any fun region =>
    let own := ahead.foldl (fun own way => Cutting.clipped (.ahead p way) own) region
    !Cutting.isFlat own && Cutting.meetsDisk own p half

/-- What a pen follows without what it has in the regions, in its own space and without dashes, for each of them is a line of its own here:
nothing where no region has anything of it. Where a part of a curve is a curve of its own it has other lines than the whole curve
(`Stroke.parts`), and the end of a wide line stands across the last of them. So the lines end a little earlier where they would still reach
into a region, and one that does so all the same goes. -/
def tracesOutside? (pen : Pen) (space : Transform) (path : Raster.Path) (traces : List Stroke.Trace) (regions : List (List Point)) :
    Option Raster.Path :=
  let half := pen.width / 2
  let cap := if pen.cap = .butt then 0 else half
  let corners (own : Stroke.Line) : List Point := own.points.map (·.1)
  let left (more : Rat) : List (List (List Point × Bool) × List (List Point × Bool)) := traces.map fun
    | .line own =>
      let inCurves := (own.points.filter (·.2)).map (·.1)
      let meetsJoin (p q r : Point) : Bool := hasPiece regions half (Stroke.joinPieces (if inCurves.contains q then .round else pen.join)
        pen.miterLimit half q (Stroke.minus q p) (Stroke.minus r q))
      (Cutting.linesOutside (half + more) (cap + more) regions meetsJoin (corners own) own.isClosed, [(corners own, own.isClosed)])
    | .place p direction =>
      (if hasPiece regions half (Stroke.Trace.pieces pen (.place p direction)) then [] else [([p, p], false)], [([p, p], false)])
  if (left 0).all fun (left, all) => left == all then none
  else
    let chords := chordsOf space path
    let plain := { pen with dashes := [] }
    let reaches (contour : Raster.Contour) : Bool := hasPiece regions half (Stroke.contourPieces plain space contour)
    let drawn (more : Rat) : Raster.Path := (left more).flatMap fun (left, _) =>
      left.map fun (corners, isClosed) => asCurves chords corners isClosed
    let all := [0, 1 / 64, 1 / 16, 1 / 4, 1].map fun (part : Rat) => part * max half 1
    some ((all.findSome? fun more => let own := drawn more; if own.any reaches then none else some own).getD
      ((drawn 0).filter (!reaches ·)))

/-- A path that is drawn, without what the pen has in the regions. Nothing where no region has anything of it. -/
def Written.drawn? (written : Written) (machine : Machine) (path : Raster.Path) (regions : List (List Point)) : Option Written := do
  let state := machine.state
  let (pen, space, back, traces) ← state.pen.traced? state.matrix path
  let toUser ← Matrix.inverse? state.matrix
  let left ← tracesOutside? pen space (path.transform back) traces (regions.map (·.map back.apply))
  if left.isEmpty then return written
  let written := (written.paints (paintsOf state false true)).say "q"
  let written := if pen.dashes.isEmpty then written else written.say "d" [.array [], .integer 0]
  return ((written.whole toUser (left.transform space)).say "S").say "Q"

/-- A path without an area, which as a clip leaves nothing. -/
def Written.nothing (written : Written) : Written :=
  let origin : List Object := [.integer 0, .integer 0]
  ((written.say "m" origin).say "l" origin).say "h"

/-- A path as a clip. Where one of its lines goes through a region only what is outside of the regions stays of it, since nothing is painted
in there any more: a clip by letters would show them. An empty clip is a path without an area. -/
def Written.clip (written : Written) (back : Transform) (path : Raster.Path) (regions : List (List Point)) (rule : FillRule) : Written × Bool :=
  let all := path.map cornersOf
  let written' := if !crosses regions all then written.whole back path
    else match (Cutting.outsideAll regions all).flatten with
      | [] => written.nothing
      | parts => written.path back (parts.map (·, true))
  (written'.say (if rule = .nonzero then "W" else "W*"), crosses regions all)

/-- An operator that paints the path, and ends it. The path is written only here, since what becomes of it depends on that. -/
def paintPath (around : Around) (walk after : Walk) (operator : String) : Except Stop Walk := do
  let machine := walk.machine
  let state := machine.state
  let path := (if ["s", "b", "b*"].contains operator then machine.path.close else machine.path).contours
  let rule : Option FillRule := if ["f", "F", "B", "b"].contains operator then some .nonzero
    else if ["f*", "B*", "b*"].contains operator then some .evenodd else none
  let isDrawn := ["S", "s", "B", "B*", "b", "b*"].contains operator
  let back := (Matrix.inverse? state.matrix).getD {}
  let meets := isIn around.regions
  let filled := rule.any fun _ => path.any fun contour => meets (cornersOf contour)
  let drawn := if isDrawn then walk.written.drawn? machine path around.regions else none
  let clipRule : Option FillRule := machine.clipRule
  let clipped (written : Written) : Written × Bool := match clipRule with
    | some (rule : FillRule) => written.clip back path around.regions rule
    | none => (written, false)
  if !filled && drawn.isNone then
    let written := walk.written.paints (paintsOf state rule.isSome isDrawn)
    -- The path itself is the clip, so it can't be another one for what it paints.
    let (_, isCut) := clipped written
    if !isCut then
      let written := written.whole back path
      let written := (clipRule.map fun rule => written.say (if rule = FillRule.nonzero then "W" else "W*")).getD written
      return { after with written := written.say operator }
    else
      let painted := if operator == "n" then written else (written.whole back path).say operator
      return { after with written := (clipped painted).1.say "n" }.lost
  else
    let look := state.look
    -- Both are painted as one object (11.7.4.4), which two operators are not where something shines through.
    if rule.isSome && isDrawn && (look.alpha != 1 || (state.look true).alpha != 1 || look.blend != .normal) then
      throw (.unsupported "a redaction of a path that is filled and drawn and isn't opaque (12.5.6.23)")
    let written := match rule with
      | some rule => walk.written.filled machine path around.regions rule
      | none => walk.written
    let written := if isDrawn then
        (written.drawn? machine path around.regions).getD (((written.paints (paintsOf state false true)).whole back path).say "S")
      else written
    return { after with written := if clipRule.isSome then (clipped written).1.say "n" else written }.lost

/-! ## The operators one after the other -/

/-- Whether a color paints with content that is painted in other places, too: a cell, or a shading whose colors stand at places of their
own, which is every type but those along an axis and between circles. -/
def isPicture (place : Place) (color : Color) : Bool := color.pattern.any fun object =>
  let entries := (place.follow object).entries
  let number (entries : Dictionary) (key : String) : Option Object := (place.find? entries key).map place.follow
  if number entries "PatternType" == some (.integer 1) then true
  else
    let shading := ((place.find? entries "Shading").map fun object => (place.follow object).entries).getD []
    ![some (.integer 2), some (.integer 3)].contains (number shading "ShadingType")

/-- What something is painted with by an operator that has content of its own, which nobody has cut. -/
def paintsWithPicture (context : Context) (state : GraphicsState) (operator : String) : Bool :=
  let (fills, draws) : Bool × Bool := match operator with
    | "f" | "F" | "f*" => (true, false)
    | "S" | "s" => (false, true)
    | "B" | "B*" | "b" | "b*" => (true, true)
    | "Tj" | "TJ" | "'" | "\"" => (![3, 7].contains state.text.mode, [1, 2, 5, 6].contains state.text.mode)
    | _ => (false, false)
  operator != "n" && state.softMask.isSome || fills && isPicture context.place state.nonstroking || draws
    && isPicture context.place state.stroking

def refusal : Stop := .unsupported "a redaction of what a cell of a pattern, a mesh or a soft mask has a part in (12.5.6.23)"

/-- An image that is painted on the unit square, without what the regions have of it. -/
def paintImage (around : Around) (walk : Walk) (entries : Dictionary) (data : ByteArray) : Except Stop Walk := do
  let context := around.context
  let state := walk.machine.state
  if Image.flag context.place entries Gen.Image.ImageMask && isPicture context.place state.nonstroking then throw refusal
  let components ← match Gen.Image.get context.place entries Gen.Image.ColorSpace with
    | some space => (ColorSpace.read context.place context.spaces space context.limits).map (·.size)
    | none => pure 1
  let (own, data) ← imageWithout context.place context.limits state.matrix around.regions 3 entries data components
  let kind : Dictionary := [("Type", .name "XObject"), ("Subtype", .name "Image")]
  let (written, name) := walk.written.named context "XObject" (plainStream (Write.set own kind) data)
  return ({ walk with written := written.paints (paintsOf state true false) }.say "Do" [.name name]).lost

def unitSquare (matrix : Transform) : List Point := ([⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨0, 1⟩] : List Point).map matrix.apply

/-- Whether an operator ends a pair that isn't open: then it says nothing (`Pairing`), and isn't written. -/
def endsNothing (machine : Machine) (operator : String) : Bool :=
  let isOpen (of : OpenPair → Bool) : Bool := machine.pairs.any of
  match operator with
  | "Q" => !isOpen fun | .saved .. => true | _ => false
  | "ET" => !isOpen fun | .text _ => true | _ => false
  | "EX" => !isOpen fun | .compatibility => true | _ => false
  | "EMC" => !isOpen fun | .content .. => true | _ => false
  | _ => false

mutual

/-- One operator. What paints nothing is written as it was, but for a path, which is written when it is painted. -/
def walkOne (around : Around) (depth : Nat) (walk : Walk) (operator : String) (operands : List Object) : Except Stop Walk := do
  let after ← walkEach around depth { walk with hasLost := false } operator operands
  if after.hasLost && paintsWithPicture around.context walk.machine.state operator then throw refusal
  return { after with hasLost := after.hasLost || walk.hasLost }

/-- See `walkOne`. -/
def walkEach (around : Around) : (depth : Nat) → (walk : Walk) → (operator : String) → (operands : List Object) → Except Stop Walk
  | 0, _, _, _ => .error (.limit "content streams in each other")
  | depth + 1, walk, operator, operands => do
    let context := around.context
    let machine := walk.machine
    if let ("Do", [.name name]) := (operator, operands) then
      if walk.budget = 0 then throw (.limit "operators")
      let walk := { walk with budget := walk.budget - 1 }
      let object ← context.resource "XObject" name
      let .stream entries data := context.place.follow object | throw (.wrong ⟨0, .form⟩)
      let kept := { walk with written := walk.written.paints (paintsOf machine.state true true) }.say operator operands
      let replaces (walk : Walk) : Walk := match context.place.identifier? object with
        | some identifier => { walk with replaced := (identifier, walk.written.next - 1) :: walk.replaced }
        | none => walk
      match (context.place.find? entries "Subtype").map context.place.follow with
      | some (.name "Image") =>
        if isIn around.regions (unitSquare machine.state.matrix) then return replaces (← paintImage around walk entries data) else return kept
      | some (.name "Form") =>
        let (own, inner) ← walkForm around depth walk entries data
        if !inner.hasLost then return { kept with budget := inner.budget }
        let written := { walk.written with objects := inner.written.objects, next := inner.written.next }
        let (written, name) := written.named context "XObject" own
        let replaced := inner.replaced ++ walk.replaced
        let sequences := inner.sequences.map (fun (stream, number) => (stream <|> context.place.identifier? object, number))
          ++ walk.sequences
        return (replaces ({ walk with written, replaced, sequences, budget := inner.budget }.say "Do" [.name name])).lost
      | _ => throw (.wrong ⟨0, .form⟩)
    let (next, budget) ← Machine.step { context with hasImages := false } (depth + 1) walk.budget machine operator operands
    let after := { walk with machine := { next with marks := [] }, budget }
    match operator, operands with
    | "Tj", [.string _] | "'", [.string _] | "\"", [_, _, .string _] | "TJ", [.array _] =>
      showText around depth walk after operator operands
    | "BMC", [_] => return { after.say operator operands with
        marked := { place := walk.written.count, tag := none, name := none, entries := [] } :: walk.marked }
    | "BDC", [tag, properties] =>
      let entries := match Machine.properties? context properties with | .ok (some (_, entries)) => entries | _ => []
      -- Its name counts only at its end.
      let after := { after.say operator operands with
        marked := { place := walk.written.count, tag := some tag, name := some properties, entries } :: walk.marked }
      return { after with written := { after.written with used := walk.written.used } }
    | "EMC", [] => return if endsNothing machine operator then after else (after.say operator).closed
    | "BT", [] => return { after with hadClip := false }.say operator
    | "ET", [] =>
      if endsNothing machine operator then return after
      if !(walk.hadClip && machine.textClip.isEmpty) then return after.say operator
      -- All letters of the clip are gone, and without any there would be no clip (9.3.6).
      let nothing : Raster.Path := [{ start := ⟨0, 0⟩, segments := [.line ⟨0, 0⟩], closed := true }]
      let after := { after with machine := after.machine.withState (·.clipped .nonzero nothing) }
      return { after with written := (((after.written.say operator).nothing).say "W").say "n" }
    | "sh", [.name name] =>
      let area := (Clip.extent? machine.state.clip).getD ⟨-20000, -20000, 20000, 20000⟩
      if !isIn around.regions area.corners then return after.say operator operands
      let shading := (context.place.follow (← context.resource "Shading" name)).entries
      if ![some (.integer 2),
        some (.integer 3)].contains ((context.place.find? shading "ShadingType").map context.place.follow) then throw refusal
      let back := (Matrix.inverse? machine.state.matrix).getD {}
      let parts := (Cutting.outsideAll around.regions [area.corners]).flatten
      let written := ((walk.written.say "q").path back (parts.map (·, true))).say "W"
      return if parts.isEmpty then after.lost else { after with written := ((written.say "n").say "sh" operands).say "Q" }.lost
    | _, _ =>
      if endsNothing machine operator || Level.isIn operator .pathConstruction || ["W", "W*"].contains operator then return after
      else if Level.isIn operator .pathPainting then paintPath around walk after operator
      else return after.say operator operands

/-- All of a stream. -/
def walkAll (around : Around) (depth : Nat) (bytes : ByteArray) : (fuel pos : Nat) → (walk : Walk) → Except Stop Walk
  | 0, pos, _ => .error (.wrong ⟨pos, .object⟩)
  | fuel + 1, pos, walk => do
    let context := around.context
    let ((operands, ending), next) ← objectsAt bytes pos false context.limits.depth
    match ending with
    | .dataEnd => if operands.isEmpty then return walk else throw (.wrong ⟨pos, .operands ""⟩)
    | .word "BI" =>
      let ((objects, ending), next) ← objectsAt bytes next false context.limits.depth
      let some own := Machine.inlineDictionary objects | throw (.wrong ⟨next, .image⟩)
      if ending != .word "ID" || walk.budget = 0 then throw (.wrong ⟨next, .misplaced "BI"⟩)
      let entries := Image.inlineEntries own context.spaces
      let (data, stop) ← Machine.inlineData bytes next entries (Machine.plainSize context.place entries)
      let state := walk.machine.state
      let walk := { walk with budget := walk.budget - 1 }
      if isIn around.regions (unitSquare state.matrix) then
        if state.softMask.isSome then throw refusal
        walkAll around depth bytes fuel stop (← paintImage around walk entries data)
      else
        let written := walk.written.paints (paintsOf state true false)
        walkAll around depth bytes fuel stop { walk with written := written.raw (bytes.extract pos stop ++ "\n".toUTF8) }
    | .word operator =>
      -- What nobody knows could be anything, and is skipped by all who read it (7.8.2).
      if !isOperator operator && walk.machine.isCompatible then walkAll around depth bytes fuel next walk
      else if !isOperator operator then throw (.wrong ⟨pos, .operator operator⟩)
      else walkAll around depth bytes fuel next (← walkOne around depth walk operator operands)

/-- A form where it is painted: the object that stands in its place there, and the walk through it, whose objects follow those of the stream
around it. -/
def walkForm (around : Around) : (depth : Nat) → (walk : Walk) → (entries : Dictionary) → (data : ByteArray) → Except Stop (Object × Walk)
  | 0, _, _, _ => .error (.limit "content streams in each other")
  | depth + 1, walk, entries, data => do
    let context := around.context
    let get := Gen.FormXObject.get context.place entries
    let some box := (get Gen.FormXObject.BBox).bind context.place.rectangle? | throw (.wrong ⟨0, .form⟩)
    let some matrix := (get Gen.FormXObject.Matrix).bind context.place.matrix? | throw (.wrong ⟨0, .form⟩)
    let resources := ((get Gen.FormXObject.Resources).map Object.entries).getD context.resources
    let state := walk.machine.state.concatenated matrix
    let state := state.clipped .nonzero (box.path state.matrix)
    let state := if (← Machine.groupOf context resources (get Gen.FormXObject.Group)).isSome then state.forGroup else state
    let bytes ← decoded context.place entries data context.limits
    let around := { around with context := { context with resources, first := state } }
    let start : Walk := {
      machine := { state, isUncolored := walk.machine.isUncolored }, budget := walk.budget
      written := { objects := walk.written.objects, next := walk.written.next } }
    let walk := (← walkAll around depth bytes (bytes.size + 1) 0 start).ended
    -- A page of another file would show what it has there (8.10.4).
    let isElsewhere := (context.place.find? entries "Ref").isSome && isIn around.regions (box.corners.map state.matrix.apply)
    let walk := if isElsewhere then walk.lost else walk
    if !walk.hasLost then return (.null, walk)
    let (written, resources) := (walk.written.withGlyphs around.context).resources around.context
    let others := ["PieceInfo", "Metadata", "LastModified", "Ref", "OPI", "AF"]
    let form ← written.stream? (Write.set (entries.filter fun (key, _) => !others.contains key) [("Resources", .dictionary resources)])
    return (form, { walk with written })

end

/-! ## A page and its document -/

/-- What stands in the place of what was taken out (table 195: 0xe981301a, 0xf1a16b67, 0x9c5fcefd, 0xeab956e1): a form, or a color and in
each region a text, once or as often as it fits. `resources` are those of the form of the document, which has the font. -/
def overlaid (context : Context) (resources : Dictionary) (annotation : Annotation) (regions : List (List Point)) (written : Written) :
    Except Stop Written := do
  match annotation.overlay context.place with
  | .form form m =>
    let (written, name) := written.naming context "XObject" form
    return (((written.say "q").say "cm" ([m.a, m.b, m.c, m.d, m.e, m.f].map number)).say "Do" [.name name]).say "Q"
  | .plain color text =>
    let filled := match color with
      | some color =>
        let operator := match color.values.length with | 1 => "g" | 3 => "rg" | _ => "k"
        (((written.say "q").say operator (color.values.map number)).path {} (regions.map (·, true))).say "f" |>.say "Q"
      | none => written
    let some (appearance, text, quadding, isRepeated) := text | return filled
    let own ← TextAppearance.read appearance quadding context.limits
    let resources := withFont context.place resources own.font
    regions.foldlM (init := filled) fun written region => do
      let some box := Rectangle.around region | return written
      let setting : Setting := if isRepeated then .filled text else .lines text
      let (form, data) := madeForm resources box.width box.height 0 (← setting.content context resources own box.width box.height 0)
      let (written, name) := written.named context "XObject" (.stream form data)
      let written := (((written.say "q").path {} [(region, true)]).say "W").say "n"
      let matrix : List Object := [1, 0, 0, 1].map .integer ++ [number box.left, number box.bottom]
      return ((written.say "cm" matrix).say "Do" [.name name]).say "Q"

/-- The attributes of an element without texts (14.7.6): a short form of a cell and a summary of a table say what stood there, and so do the
properties that a user has given it. -/
def attributesWithoutTexts (place : Place) (object : Object) : Object :=
  let one (object : Object) : Object := match place.follow object with
    | .dictionary own =>
      let isOfUser := (place.find? own "O").map place.follow == some (.name "UserProperties")
      .dictionary ((own.filter fun (_, value) => match place.follow value with | .string _ => false | _ => true).map fun (key, value) =>
        (key, if isOfUser && key == "P" then .array [] else value))
    | _ => object
  match place.follow object with
  | .array items => .array (items.map one)
  | _ => one object

/-- The tree of structure without the texts of those elements that have lost something, themselves or in an element below: a sequence by its
stream, which is none for that of the page, and its number, or an object. -/
def withoutElements (file : File) (limits : Limits) (page : Nat × Nat) (sequences : List (Option (Nat × Nat) × Nat)) (objects : List (Nat × Nat)) :
    Except Stop File := do
  let some tree ← file.structure? limits | return file
  let isLost : Structure.ContentItem → Bool
    | .sequence own stream number _ => own.all (· = page) && sequences.contains (stream, number)
    | .object own identifier => own.all (· = page) && objects.contains identifier
  return tree.all.foldl (init := file) fun file (element, _) => match element.identifier with
    | some identifier =>
      if !(element.items []).any (fun (item, _) => isLost item) then file
      else file.withEntries identifier ((withoutTexts element.entries).map fun (key, value) =>
        (key, if key == "A" then attributesWithoutTexts file.place value else value))
    | none => file

/-- An object without what refers to some others: items of its arrays and entries of its dictionaries. -/
def without (gone : List (Nat × Nat)) : (depth : Nat) → Object → Object
  | 0, object => object
  | depth + 1, object =>
    let isGone : Object → Bool | .reference number generation => gone.contains (number, generation) | _ => false
    let entries (own : Dictionary) : Dictionary :=
      (own.filter fun (_, value) => !isGone value).map fun (key, value) => (key, without gone depth value)
    match object with
    | .array items => .array ((items.filter (!isGone ·)).map (without gone depth))
    | .dictionary own => .dictionary (entries own)
    | .stream own data => .stream (entries own) data
    | object => object

/-- A part of the tree of structure that refers to a form or an image on a page leads to the one that stands there now. What says that it is
about another page keeps the old one. -/
def moved (place : Place) (page : Nat × Nat) (replaced : List ((Nat × Nat) × Nat)) : (depth : Nat) → Object → Object
  | 0, object => object
  | depth + 1, object => match object with
    | .reference number generation => match replaced.lookup (number, generation) with
      | some other => .reference other 0
      | none => object
    | .array items => .array (items.map (moved place page replaced depth))
    | .dictionary own =>
      if (own.lookup "Pg").any fun other => place.identifier? other != some page then object
      else .dictionary (own.map fun (key, value) => (key, moved place page replaced depth value))
    | object => object

def withMoved (file : File) (limits : Limits) (page : Nat × Nat) (replaced : List ((Nat × Nat) × Nat)) : File :=
  if replaced.isEmpty then file
  else { file with objects := file.objects.foldl (init := file.objects) fun all key object => match object with
    | .dictionary own =>
      let isElement := (own.lookup "S").isSome && (own.lookup "P").isSome
        || ["StructElem", "MCR", "OBJR"].any fun type => own.lookup "Type" == some (.name type)
      if isElement then all.insert key (moved file.place page replaced limits.depth object) else all
    | _ => all }

/-- Widgets that go, with the fields that have none left then, for their values say what stood there (12.7.4.1). -/
def withFields (place : Place) : (fuel : Nat) → List (Nat × Nat) → List (Nat × Nat)
  | 0, gone => gone
  | fuel + 1, gone =>
    let entries (one : Nat × Nat) : Dictionary := (place.objects.getD one .null).entries
    let above := (gone.filterMap fun one => (place.find? (entries one) "Parent").bind place.identifier?).eraseDups
    let more := above.filter fun field => !gone.contains field && match (place.find? (entries field) "Kids").map place.follow with
      | some (.array kids) => kids.all fun kid => (place.identifier? kid).any gone.contains
      | _ => false
    if more.isEmpty then gone else withFields place fuel (more ++ gone)

/-- Objects that the resources of a page led to and that it has lost: other pages and forms can have them among theirs without a use, for
many files have one dictionary for all pages. So whoever has one that it doesn't need gets resources without it. A node above the pages has
none any more then, since each page below has its own. -/
def withoutUnused (file : File) (context : Context) (pages : List Page) (lost : List (Nat × Nat)) : File :=
  let place := file.place
  let isLost (object : Object) : Bool := (place.identifier? object).any lost.contains
  let kinds := ["XObject", "Font", "Pattern", "Shading", "ExtGState", "Properties"]
  let hasLost (resources : Dictionary) : Bool := kinds.any fun kind => (ofKind place resources kind).any fun (_, object) => isLost object
  -- The resources without what is lost and not needed, for the streams that have them.
  let left (resources : Dictionary) (streams : List ByteArray) : Dictionary :=
    let needed := streams.flatMap (neededBy { context with place, resources } context.limits.depth)
    resources.map fun (kind, object) => if !kinds.contains kind then (kind, object)
      else (kind, .dictionary ((ofKind place resources kind).filter fun (name, one) => !isLost one || needed.contains (kind, name)))
  let bytesOf (object : Object) : List ByteArray := match place.follow object with
    | .stream entries data => (decoded place entries data context.limits).toOption.toList
    | _ => []
  let resourcesOf (entries : Dictionary) : Option Dictionary := (place.find? entries "Resources").map fun object => (place.follow object).entries
  let ofPages := pages.foldl (init := file) fun after page =>
    let resources := page.resources file
    if !hasLost resources then after
    else match page.content file context.limits with
      | .error _ => after
      | .ok bytes =>
        -- An appearance without resources takes those of its page.
        let looks := (page.annotations file).flatMap fun one => (ofKind place one.entries "AP").flatMap fun (_, object) =>
          match place.follow object with
          | .dictionary states => states.map (·.2)
          | _ => [object]
        let streams := bytes :: (looks.filter fun look => (resourcesOf (place.follow look).entries).isNone).flatMap bytesOf
        let entries := (after.objects.getD page.identifier (.dictionary page.entries)).entries
        after.withEntries page.identifier (Write.set entries [("Resources", .dictionary (left resources streams))])
  { ofPages with objects := ofPages.objects.foldl (init := ofPages.objects) fun all key object =>
      match resourcesOf object.entries with
      | none => all
      | some resources => if !hasLost resources then all else match object with
        | .stream entries _ => all.insert key (match object with
          | .stream _ data => .stream (Write.set entries [("Resources", .dictionary (left resources (bytesOf object)))]) data
          | other => other)
        | .dictionary entries =>
          if (place.find? entries "Kids").isSome then all.insert key (.dictionary (entries.filter (·.1 != "Resources")))
          else if (place.find? entries "CharProcs").isSome then
            let glyphs := (ofKind place entries "CharProcs").flatMap fun (_, glyph) => bytesOf glyph
            all.insert key (.dictionary (Write.set entries [("Resources", .dictionary (left resources glyphs))]))
          else all
        | _ => all }

/-- A document with the objects alone that its trailer leads to, for what was taken out would stand in the others. -/
def onlyReached (file : File) : File :=
  let reached := file.place.visit (fun _ _ _ => some ()) (file.trailer.map fun (_, object) => ((), object))
  let found := reached.foldl (init := (∅ : Std.TreeSet Nat)) fun all (_, object) =>
    match object.reference? with | some (number, _) => all.insert number | none => all
  { file with objects := file.objects.foldl (init := file.objects) fun all key _ => if found.contains key.1 then all else all.erase key }

/-- The objects that the resources of a stream led to and others don't any more. -/
def lostFrom (context : Context) (after : Dictionary) : List (Nat × Nat) :=
  let all (resources : Dictionary) : List (Nat × Nat) := ["XObject", "Font", "Pattern", "Shading", "Properties"].flatMap fun kind =>
    (ofKind context.place resources kind).filterMap fun (_, object) => context.place.identifier? object
  let left := all after
  (all context.resources).filter (!left.contains ·)

/-- The entries of a page that show its content or say it in another way: a small picture, what programs have kept for themselves, and files
that belong to it. -/
def ofPage : List String := ["Thumb", "PieceInfo", "Metadata", "LastModified", "AF"]

/-- Where else a document can say what one of its pages has shown, which nothing connects with a place of that page. Whoever applies a
redaction has to look there (0x67fb4836). -/
def otherPlaces (file : File) : List String :=
  let place := file.place
  let names := ((place.find? file.catalog "Names").map fun object => (place.follow object).entries).getD []
  let has (entries : Dictionary) (key name : String) : List String := if (place.find? entries key).isSome then [name] else []
  has file.trailer "Info" "information" ++ has file.catalog "Metadata" "metadata" ++ has file.catalog "Outlines" "outline"
    ++ has file.catalog "Threads" "threads" ++ has names "JavaScript" "scripts" ++ has names "EmbeddedFiles" "files"
    ++ has file.catalog "PieceInfo" "programs"

end Redaction

/-- The document after the redactions of a page were applied (0xf7c4bc47, 0xa3acc4c9, 0x978d9556, 0xb126af7b, 0x67fb4836, 0x81ceba19,
0x03641ee4), all of them or those whose objects are asked for: the content of the page without what is in their regions, with their overlays
on top and without these annotations. Any other annotation that has something in a region goes as a whole. What no object leads to any more
isn't in it, and a document like this is written as a whole (`Pdf.Write.file?`), for an update would keep what was there. -/
def File.redacted (file : File) (page : Page) (reading : Page.Reading) (which : Nat × Nat → Bool := fun _ => true) : Except Stop File := do
  let place := file.place
  let limits := reading.limits
  let (own, others) := (page.annotations file).partition fun one => one.type == "Redact" && one.identifier.all which
  if own.isEmpty then return file
  let some box := page.mediaBox? file | throw (.wrong ⟨0, .node⟩)
  let regionsOf (one : Annotation) : List (List Point) := (one.redacted place reading.profile).flatMap Cutting.convexParts
  let regions := own.flatMap regionsOf
  let context := page.context file { reading with occasion := .view } {} box (some [])
  let bytes ← page.content file limits
  let start : Redaction.Walk :=
    { machine := { state := context.first }, budget := limits.operators,
      written := ({ next := file.firstFree } : Redaction.Written).say "q" }
  let walk := (← Redaction.walkAll { context, regions } limits.depth bytes (bytes.size + 1) 0 start).ended
  -- Widgets go with their fields, whose values an XFA form has once more.
  let hidden := own ++ others.filter fun one => !["Popup", "Redact"].contains one.type && Redaction.isIn regions one.area.corners
  let gone := hidden.filterMap (·.identifier)
  let widgets := (hidden.filter (·.type == "Widget")).filterMap (·.identifier)
  let form ← file.form? limits reading.profile
  if !widgets.isEmpty && form.any fun form => (place.find? form.entries "XFA").isSome then
    throw (.unsupported "a redaction of a field of an XFA form (annex K)")
  let windows := gone.filterMap fun identifier => (place.find? (file.objects.getD identifier .null).entries "Popup").bind place.identifier?
  let gone := gone ++ windows ++ Redaction.withFields place limits.depth widgets
  let resources := (form.map (·.resources place)).getD []
  let written ← own.foldlM (init := (walk.written.withGlyphs context).say "Q") fun written one =>
    Redaction.overlaid context resources one (regionsOf one) written
  let (written, resources) := written.resources context
  let (written, contents) := written.object (← written.stream? [])
  let items := match page.get file Gen.Page.Annots with | some (.array items) => items | _ => []
  let left := items.filter fun item => match place.identifier? item with
    | some identifier => !gone.contains identifier
    -- One that stands in the array itself.
    | none => !hidden.any fun one => one.identifier.isNone && one.entries == (place.follow item).entries
  let entries := (file.objects.getD page.identifier (.dictionary page.entries)).entries
  let entries := Write.set (entries.filter fun (key, _) => !Redaction.ofPage.contains key)
    [("Contents", contents), ("Resources", .dictionary resources), ("Annots", .array left)]
  let file := (file.withObjects written.objects).withEntries page.identifier entries
  let file ← Redaction.withoutElements file limits page.identifier walk.sequences (walk.replaced.map (·.1) ++ gone)
  let file := Redaction.withMoved file limits page.identifier walk.replaced
  let others := (← file.pages).filter (·.identifier != page.identifier)
  let file := Redaction.withoutUnused file context others (walk.replaced.map (·.1) ++ Redaction.lostFrom context resources)
  let left := gone.foldl (·.erase ·) file.objects
  let objects := left.foldl (init := left) fun all key object => all.insert key (Redaction.without gone limits.depth object)
  return Redaction.onlyReached { file with objects }

end Pdf
