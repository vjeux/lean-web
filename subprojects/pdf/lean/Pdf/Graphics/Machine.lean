import Pdf.Graphics.Amiss
import Pdf.Graphics.LayersInViewers
import Pdf.Graphics.Order
import Pdf.Graphics.State
import Pdf.Reader

/-!
# What a content stream paints (ISO 32000-2, 7.8, 8.4 to 8.6 and 14.6)

The operators of a content stream are done one after the other (7.8.2: 0x3ab88b76, 0xd916b544, 0x2637c757; 8.2, 0x90d1f05b), and what comes
out is a list of marks in the order in which they are painted. Each has all of the graphics state that it depends on, as that was when it
was painted (8.2: 0x4e948fc9, 0x4fd1fb82, 0x0b226552), and says nothing about how the operators stood (0x1087029c).
-/

namespace Pdf

open Raster (Point Transform FillRule)

/-- What gives a shape its color (8.6.2, 0xe6b89115). -/
inductive Paint where
  | color (space : ColorSpace) (values : List Rat)
  /-- The cells of a pattern, with the state at the beginning of the content stream that has it (8.7.3.1). `color` is for one without colors
  of its own. -/
  | tiling (cell : TilingPattern) (first : GraphicsState) (color : Option (ColorSpace × List Rat))
  /-- A shading as a pattern, with the parameters of the graphics state that count for it (11.6.7: 0x95f83304, 0x966796f3, 0xbc8b302a). -/
  | shading (shading : Shading) (matrix : Transform) (intent : Intent) (blackPoint : String)
  /-- The image has the colors itself. -/
  | own

/-- Where something is painted. -/
inductive Shape where
  | fill (rule : FillRule) (path : Raster.Path)
  | stroke (pen : Pen) (matrix : Transform) (path : Raster.Path)
  /-- `matrix` leads from the unit square to the device. -/
  | image (image : Image) (matrix : Transform)
  | stencil (stencil : Stencil) (matrix : Transform)
  /-- `sh`: all that the clip leaves (8.7.4.2; table 76, 0xc5689dd9). -/
  | shading (shading : Shading) (matrix : Transform)

/-- The parameters that count when something is painted onto what is there. -/
structure Look where
  clip : Clip
  blend : BlendMode := .normal
  alpha : Rat := 1
  alphaIsShape : Bool := false
  softMask : Option SoftMask := none
  overprint : Bool := false
  overprintMode : Int := 0
  intent : Intent := .relative
  blackPoint : String := "Default"
  /-- What the conversion of colors and the device need (11.7.5: 0xd9c9a678, 0xb007c036). -/
  blackGeneration : Option Object := none
  undercolorRemoval : Option Object := none
  transfer : Option Object := none
  halftone : Option Object := none
  halftoneOrigin : Option Point := none
  adjustsStrokes : Bool := false
  flatness : Rat := 1

/-- A glyph as text (9.10.1): what it says, the space of text at its origin, whose unit is the size of the font, and how far the line goes
on there. -/
structure ShownText where
  code : List UInt8
  text : Option String
  matrix : Transform
  advance : Rat
deriving Inhabited

/-- What some marks are together by the stream that they come from. That says nothing about how they are painted, but it says what a page is
about (14.6 to 14.9). -/
inductive Part where
  /-- `BMC` or `BDC`: a tag, and properties as an object and as its entries. -/
  | content (tag : String) (properties : Option (Object × Dictionary))
  /-- `MP` or `DP`: a point between two marks. -/
  | point (tag : String) (properties : Option (Object × Dictionary))
  /-- `Do`: a form or an image, whose stream has its own numbers for its sequences. -/
  | xobject (identifier : Option (Nat × Nat)) (entries : Dictionary)
  /-- A string that is shown, with its font. -/
  | text (font : Object) (isVertical : Bool) (glyphs : List ShownText)

/-- One thing that is painted: an object of 8.2, as a whole (11.6.2: 0x84f185ef, 0xf503d36e, 0xae2beee0), or a transparency group. -/
inductive Mark where
  | object (shape : Shape) (paint : Paint) (look : Look)
  | group (isIsolated isKnockout : Bool) (space : Option ColorSpace) (marks : List Mark) (look : Look)
  /-- Marks that are together in the stream. They are painted as if each stood alone, or not at all: hidden content still changes the state,
  but is not drawn (8.11.3.1: 0x050be512, 0x2d63227f, 0xe63cba33, 0x3aa908fa, 0x284ab9d3, 0xf593fcd1; 8.11.2.1: 0xd87e7a84, 0x98c0052b). -/
  | part (part : Part) (isVisible : Bool) (marks : List Mark)

/-- The look of a stroke, or of everything else (11.6.4.4, 0x76aebb55). -/
def GraphicsState.look (state : GraphicsState) (isStroke : Bool := false) : Look :=
  { clip := state.clip, blend := state.blend
    alpha := if isStroke then state.stroking.opacity.getD state.strokingAlpha else state.nonstroking.opacity.getD state.nonstrokingAlpha
    alphaIsShape := state.alphaIsShape
    softMask := state.softMask, overprint := if isStroke then state.strokingOverprint else state.nonstrokingOverprint
    overprintMode := state.overprintMode
    intent := state.intent, blackPoint := state.blackPoint, blackGeneration := state.blackGeneration
    undercolorRemoval := state.undercolorRemoval
    transfer := state.transfer, halftone := state.halftone, halftoneOrigin := state.halftoneOrigin, adjustsStrokes := state.adjustsStrokes
    flatness := state.flatness }

/-- A pair of operators that is open (7.8.2, 0xc03b945f; 8.4.2, 0x5228ce86; 9.4.1, 0xb248b1d9; 14.6.1: 0xd7c24655, 0xf071bf84, 0x529cee08):
each closes only when what is in it is closed. -/
inductive OpenPair where
  /-- `q`, with the state to come back to and, in a text object, both of its matrices (8.4.2: 0xad2e7255, 0x375a5eb5, 0x15b4505e; table 56:
  0x576165d3, 0x53a604fb). -/
  | saved (state : GraphicsState) (textMatrix lineMatrix : Transform)
  /-- `BT`, with what was painted before it. -/
  | text (before : List Mark)
  /-- `BX` (7.8.2, 0x92124eaa). -/
  | compatibility
  /-- `BMC` or `BDC`: its tag, its properties, whether what is in it is seen, and what was painted before it. -/
  | content (tag : String) (properties : Option (Object × Dictionary)) (isVisible : Bool) (before : List Mark)



/-- What a content stream is read with. -/
structure Context where
  place : Place
  /-- 7.8.3: 0xd51fb046, 0x6d92f170, 0x00fa5de8, 0x61e66f4b, 0x04b48bf9. -/
  resources : Dictionary
  /-- The state at the beginning of this stream, whose space is that of its patterns (8.7.2, 0x5fc56bf7). -/
  first : GraphicsState
  /-- The state at the beginning of the page. -/
  atPage : GraphicsState
  limits : Limits := {}
  /-- The program of a font: its own, or one that stands for it. -/
  program : Font → Except Stop Program
  unicode : Font.GlyphList
  predefined : String → Option CMap
  /-- The optional content of the document and which of it is on, or nothing (8.11.4.2). -/
  optional : Option OptionalContent.Viewing
  /-- For what it is shown: an image can have another one for the printer (8.9.5.4). -/
  occasion : OptionalContent.Occasion := .view
  /-- What is painted in place of a form that stands for a page of another document (8.10.4), for the matrix of the form, what it is
  clipped to, and the remaining operator budget; nothing where nobody has that page. -/
  elsewhere : (form : Dictionary) → Transform → Clip → (budget : Nat) → Except Stop (Option (List Mark) × Nat) :=
    fun _ _ _ budget => .ok (none, budget)

  profile : Profile := .standard
  /-- Whether the device that the page is for can leave inks as they are (`Device.supportsOverprint`). -/
  overprints : Bool := false
  /-- Whether it is a screen, on which a page looks as the viewers of both browsers show it (`Device.isScreen`). -/
  isForScreen : Bool := false
  /-- Whether images are painted. Who only wants to know what a page says needs none. -/
  hasImages : Bool := true
  /-- The glyphs that are content streams and are being painted now, by their objects: one that refers to itself is not painted in itself (remark 4134). -/
  glyphs : List (Nat × Nat) := []
  /-- The fonts of the document by their objects, each read when the first string is shown in it, and only once. -/
  fonts : Std.HashMap (Nat × Nat) (Thunk (Except Stop (Font × Program))) := {}

/-- The resources of a glyph that is a content stream (7.8.3, 0x383377d4): its own, then those of its font, and then those of the stream that
shows the glyph. By the text these last ones are the page's, which are others when that stream is a form or a pattern, and no viewer takes them
(`docs/spec-issues/pdf-resources-of-a-glyph.md`). -/
def Context.glyphResources (context : Context) (ofGlyph ofFont : Option Dictionary) : Dictionary :=
  (ofGlyph <|> ofFont).getD context.resources

/-- Read a font from the file, with its program. -/
def Context.readFont (context : Context) (object : Object) : Except Stop (Font × Program) := do
  let font ← Font.read context.place context.predefined object context.limits (if context.isForScreen then some context.profile else none)
  return (font, ← context.program font)

/-- A font that a string is shown in, with its program. -/
def Context.font (context : Context) (object : Object) : Except Stop (Font × Program) :=
  match (context.place.identifier? object).bind (context.fonts[·]?) with
  | some own => own.get
  | none => context.readFont object

/-- Whether an object says that it is a font. -/
def Place.isFont (place : Place) : Object → Bool
  | .dictionary entries => (entries.lookup "Type").map place.follow == some (.name "Font")
  | _ => false

/-- The fonts of a document, each to be read when somebody asks for it. -/
def Context.allFonts (context : Context) : Std.HashMap (Nat × Nat) (Thunk (Except Stop (Font × Program))) :=
  context.place.objects.foldl (init := {}) fun all key object =>
    if context.place.isFont object then all.insert key (Thunk.mk fun _ => context.readFont (.reference key.1 key.2)) else all

/-- The same context with the fonts of its document. One that is no object of its own is read for each string. They belong to `place`: who
puts another document there has to leave them out. -/
def Context.withFonts (context : Context) : Context := { context with fonts := context.allFonts }

/-! ### A font that is read once is the font -/

/-- What a reference leads to in the end is the object with the number and the generation that `identifier?` says. -/
theorem Place.follow_of_identifier (place : Place) {object : Object} {key : Nat × Nat} (h : place.identifier? object = some key)
    (isLast : ∀ number generation, place.objects.getD key .null ≠ .reference number generation) :
    place.follow object = place.objects.getD key .null := by
  suffices all : ∀ (fuel : Nat) (object : Object) (last : Option (Nat × Nat)),
      (last = some key → object = place.objects.getD key .null) → Place.identifier?.go place fuel object last = some key →
        Place.follow.go place fuel object = place.objects.getD key .null from all _ object none (by simp) h
  intro fuel
  induction fuel with
  | zero =>
    intro object last own h
    have same : last = some key := by cases object <;> simpa [Place.identifier?.go] using h
    have := own same
    cases object with
    | reference number generation => exact absurd this.symm (isLast number generation)
    | _ => rw [← this]; rfl
  | succ fuel ih =>
    intro object last own h
    cases object with
    | reference number generation => exact ih _ (some (number, generation)) (by rintro ⟨⟩; rfl) h
    | _ =>
      have same : last = some key := by simpa [Place.identifier?.go] using h
      rw [← own same]; rfl

/-- Reading a font asks for nothing but the object that is meant. -/
theorem Font.read_of_follow (place : Place) (predefined : String → Option CMap) (limits : Limits) (viewer : Option Profile) {a b : Object}
    (h : place.follow a = place.follow b) : Font.read place predefined a limits viewer = Font.read place predefined b limits viewer := by
  unfold Font.read
  rw [h]

private instance : Std.LawfulEqCmp (compareLex (compareOn (Prod.fst : Nat × Nat → Nat)) (compareOn (Prod.snd : Nat × Nat → Nat))) where
  eq_of_compare := by
    intro ⟨a1, a2⟩ ⟨b1, b2⟩ h
    simp only [compareLex, compareOn] at h
    cases hc : compare a1 b1 <;> simp only [hc, Ordering.then] at h <;> try contradiction
    rw [Std.LawfulEqCmp.eq_of_compare hc, Std.LawfulEqCmp.eq_of_compare h]

/-- That a table has fonts of the file as they are read, and nothing else. -/
def Context.AreRead (context : Context) (fonts : Std.HashMap (Nat × Nat) (Thunk (Except Stop (Font × Program)))) : Prop :=
  ∀ (key : Nat × Nat) (own : Thunk (Except Stop (Font × Program))), fonts[key]? = some own →
    own.get = context.readFont (.reference key.1 key.2) ∧ ∃ entries, context.place.objects[key]? = some (.dictionary entries)

theorem Context.allFonts_are_read (context : Context) : context.AreRead context.allFonts := by
  unfold Context.allFonts
  rw [Std.TreeMap.foldl_eq_foldl_toList]
  suffices all : ∀ (objects : List ((Nat × Nat) × Object)) (before : Std.HashMap (Nat × Nat) (Thunk (Except Stop (Font × Program)))),
      (∀ one ∈ objects, one ∈ context.place.objects.toList) → context.AreRead before →
      context.AreRead (objects.foldl (init := before) fun all one => if context.place.isFont one.2 then
        all.insert one.1 (Thunk.mk fun _ => context.readFont (.reference one.1.1 one.1.2)) else all) from
    all _ {} (fun _ h => h) (fun key own h => by simp at h)
  intro objects
  induction objects with
  | nil => intro before _ right; exact right
  | cons one rest ih =>
    intro before isThere right
    refine ih _ (fun other h => isThere other (List.mem_cons_of_mem _ h)) ?_
    intro key own h
    dsimp only at h
    split at h
    · rename_i isFont
      rw [Std.HashMap.getElem?_insert] at h
      split at h
      · rename_i same
        have same : one.1 = key := by simpa using same
        cases h
        subst same
        refine ⟨rfl, ?_⟩
        have here := Std.TreeMap.mem_toList_iff_getElem?_eq_some.1 (isThere one List.mem_cons_self)
        cases value : one.2 with
        | dictionary entries => exact ⟨entries, by rw [here, value]⟩
        | _ => simp [value, Place.isFont] at isFont
      · exact right key own h
    · exact right key own h

/-- spec 070 FR10, FR14: a font that is read once for all strings is the one that each of them would read, in every content stream of the
page, whatever its resources are and wherever it begins. -/
theorem Context.withFonts_font (context : Context) (resources : Dictionary) (first : GraphicsState) (object : Object) :
    ({ context.withFonts with resources, first } : Context).font object = context.readFont object := by
  show (match (context.place.identifier? object).bind (context.allFonts[·]?) with
    | some own => own.get
    | none => context.readFont object) = context.readFont object
  cases found : (context.place.identifier? object).bind (context.allFonts[·]?) with
  | none => rfl
  | some own =>
    obtain ⟨key, isKey, isOwn⟩ := Option.bind_eq_some_iff.1 found
    obtain ⟨read, entries, here⟩ := context.allFonts_are_read key own isOwn
    have value : context.place.objects.getD key .null = .dictionary entries := by
      rw [Std.TreeMap.getD_eq_getD_getElem?, here]; rfl
    have isLast : ∀ number generation, context.place.objects.getD key .null ≠ .reference number generation := by simp [value]
    have meant := context.place.follow_of_identifier isKey isLast
    have some' : 0 < context.place.objects.size := by
      cases size : context.place.objects.size with
      | zero => cases object <;> simp [Place.identifier?, Place.identifier?.go, size] at isKey
      | succ n => omega
    have byNumber : context.place.follow (.reference key.1 key.2) = context.place.objects.getD key .null := by
      unfold Place.follow
      obtain ⟨n, size⟩ : ∃ n, context.place.objects.size = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos some').symm⟩
      rw [size, Place.follow.go, value]
      cases n <;> rfl
    simp only [read, Context.readFont, Font.read_of_follow _ _ _ _ (byNumber.trans meant.symm)]


/-- Where a content stream is. -/
structure Machine where
  state : GraphicsState
  level : Level := .page
  pairs : List OpenPair := []
  path : CurrentPath := {}
  /-- `W` or `W*` before the operator that paints (8.5.4, 0x38d71148). -/
  clipRule : Option FillRule := none
  /-- `Tm` and `Tlm` (9.4.1: 0xcf8c4be3, 0x4cde361c, 0xa44f75a9; 9.4.2, 0x0a2b087d). By the text they are there in a text object only, as is the third one, `Trm`, which is made of these and of the
  state (9.3.1, 0x2bc892d1). Operators for text behind `ET` are wrong, and go on from what these were (`step`). -/
  textMatrix : Transform := {}
  lineMatrix : Transform := {}
  /-- The outlines that a text object gathers for the clip (9.3.6, 0x8c8d5a67). -/
  textClip : Raster.Path := []
  /-- Whether a glyph was shown for it, also one without an outline. -/
  hasTextClip : Bool := false
  /-- Operands that Firefox's viewer keeps for an operator that has too few, and those in front of a word that is no operator, which count for the next one (`Amiss`). -/
  kept : List Object := []
  waiting : List Object := []
  /-- The last first. -/
  marks : List Mark := []
  /-- Colors say nothing here: in a cell without its own (table 74, 0x7e0d6ff2), and in a glyph behind `d1` (8.6.8, 0xf991aac8; table 111,
  0xf7a0ab4d). -/
  isUncolored : Bool := false

namespace OpenPair

/-- The outermost of some pairs that have something painted before them gets something else in its place; nothing where there is none. -/
def rebased (f : List Mark → List Mark) : List OpenPair → Option (List OpenPair)
  | [] => none
  | pair :: rest => match rebased f rest, pair with
    | some rest, pair => some (pair :: rest)
    | none, .text before => some (.text (f before) :: rest)
    | none, .content tag properties isVisible before => some (.content tag properties isVisible (f before) :: rest)
    | none, _ => none

/-- What some marks are when all pairs around them are closed. -/
def closed : List OpenPair → List Mark → List Mark
  | [], marks => marks
  | .text before :: rest, marks => closed rest (marks ++ before)
  | .content tag properties isVisible before :: rest, marks =>
    closed rest (.part (.content tag properties) isVisible marks.reverse :: before)
  | _ :: rest, marks => closed rest marks

end OpenPair

namespace Machine

/-- The innermost open pair of a kind, with those that began in it and those around it. By the text pairs are nested (7.8.2, 0xc03b945f), and nothing says what a reader does with others.
Both viewers keep each kind by itself, so that two can cross, and let an end without its beginning say nothing (`docs/spec-issues/pdf-wrong-operators.md`). -/
def opened? {α : Type} (machine : Machine) (of : OpenPair → Option α) : Option (List OpenPair × α × List OpenPair) :=
  go [] machine.pairs
where
  go (inner : List OpenPair) : List OpenPair → Option (List OpenPair × α × List OpenPair)
    | [] => none
    | pair :: rest => match of pair with
      | some own => some (inner.reverse, own, rest)
      | none => go (pair :: inner) rest

def wrong (operator : String) : Stop := .wrong ⟨0, .operands operator⟩

/-- The box of Figure 9 behind an operator. Where by the text none can stand, both viewers take it all the same: a path, for instance, waits for the operator that paints it, whatever stands
between them (`docs/spec-issues/pdf-wrong-operators.md`). -/
def levelAfter (machine : Machine) (operator : String) : Level := (machine.level.after operator).getD machine.level

def paint (machine : Machine) (mark : Mark) : Machine := { machine with marks := mark :: machine.marks }

def withState (machine : Machine) (f : GraphicsState → GraphicsState) : Machine := { machine with state := f machine.state }

/-! ## Colors (8.6.8) -/

/-- An entry of a kind of resource (table 34; 7.8.3: 0x927b5769, 0xe5a96c7c, 0xc9961e55, 0x77e91074). -/
def _root_.Pdf.Context.resource (context : Context) (kind name : String) : Except Stop Object :=
  match (context.place.find? ((context.place.find? context.resources kind).map (context.place.follow ·) |>.map Object.entries
      |>.getD []) name) with
  | some object => .ok object
  | none => .error (.wrong ⟨0, .resource name⟩)

def _root_.Pdf.Context.spaces (context : Context) : Dictionary :=
  ((context.place.find? context.resources "ColorSpace").map fun object => (context.place.follow object).entries).getD []

/-- The spaces among the resources, without those that stand in for the device's where these don't count. By the text they do wherever a space of
the device is used (8.6.5.6). On a screen they never do for `g`, `rg`, `k` and the like, for a shading, and below another space, as in both viewers;
for what `cs` names itself and for images they don't in Firefox's (`docs/spec-issues/pdf-default-spaces-in-viewers.md`). -/
def _root_.Pdf.Context.spacesFor (context : Context) (isNamed : Bool) : Dictionary :=
  if !context.isForScreen || isNamed && context.profile != .firefox then context.spaces
  else context.spaces.filter fun (key, _) => !["DefaultGray", "DefaultRGB", "DefaultCMYK"].contains key

/-- Whether an object is the name of a color space and nothing more. -/
def _root_.Pdf.Place.isName (place : Place) (object : Object) : Bool := match place.follow object with | .name _ | .array [_] => true | _ => false

/-- Whether a color of this space paints nothing: one of the ink `None`, also through a table. On a screen both viewers paint the colors of a `DeviceN`
space with nothing but such inks by its tint transformation, and Firefox's those of a `Separation` as well
(`docs/spec-issues/pdf-inks-none-and-all.md`). -/
def _root_.Pdf.Context.discards (context : Context) (space : ColorSpace) : Bool :=
  let own := match space with | .indexed base .. => base | _ => space
  own.isInvisible && (!context.isForScreen || match own with | .separation .. => context.profile != .firefox | _ => false)

/-- The space of an image or of a shading as it is painted, or nothing where nothing is. In Chromium's viewer the ink `None` is black there. -/
def _root_.Pdf.Context.spaceFor (context : Context) (space : ColorSpace) : Option ColorSpace :=
  if !context.discards space then some space
  else if context.isForScreen && context.profile = .chromium then
    let black : ColorSpace := .separation "None" .gray (.exponential [ColorSpace.unit] none [0] [0] 1)
    some (match space with | .indexed _ last table => .indexed black last table | _ => black)
  else none

/-- What the current color paints with (8.7.3.1, 0xf8fbbb66; 8.7.2, 0xd89d04c4), or nothing for a pattern space without a pattern, and for
the ink `None`. A pattern without colors gets the one that came with it. -/
def _root_.Pdf.Context.paintOf (context : Context) (color : Color) : Except Stop (Option Paint) := do
  match color.space, color.pattern with
  | .pattern underlying, some object =>
    match ← Pattern.read context.place (context.spacesFor false) object context.limits with
    | .tiling cell =>
      let own ← match cell.isColored, underlying with
        | true, _ => pure none
        -- 8.7.3.3, 0x5575fcd8; table 73, 0x2e63cc9b
        | false, some space => if color.values.length
            = space.size then pure (some (space, space.nearest color.values)) else throw (wrong "scn")
        | false, none => throw (wrong "scn")
      return some (.tiling cell context.first own)
    | .shading shading matrix own =>
      let state := context.first.apply context.place context.atPage false false own
      let some space := context.spaceFor shading.space | return none
      return some (.shading { shading with space } (Matrix.concatenated matrix context.first.matrix) state.intent state.blackPoint)
  | .pattern _, none => return none
  | space, _ => return if context.discards space then none else some (.color space color.values)

def number? : Object → Option Rat := Object.number?

/-- `SC`, `SCN` and theirs for everything but strokes (table 73: 0x895fcdec, 0x21d3b1ba, 0x68c20633, 0x34f007ba, 0x374f5207, 0x2f79ded8,
0x6a7c2f9d; 8.6.3, 0x8203bdd3; 8.6.6.4, 0xe43903eb; 8.6.6.5: 0x73afabef, 0x51c1cdd9; 8.7.3.2: 0x1a18e3da, 0x9b3c4118, 0x16f7f946). -/
def withColor (context : Context) (operator : String) (operands : List Object) (color : Color) : Except Stop Color := do
  let some given := (operands.filter fun | .name _ => false | _ => true).mapM number? | throw (wrong operator)
  let numbers := Amiss.components context.profile (match color.space with | .pattern (some space) => space.size | .pattern none => 0 | space => space.size) given
  match color.space, operands.getLast? with
  | .pattern _, some (.name name) => return { color with values := numbers, pattern := some (← context.resource "Pattern" name), opacity := none }
  | .pattern _, _ => throw (wrong operator)
  | space, some (.name _) => let _ := space; throw (wrong operator)
  | space, _ =>
    if numbers.length = space.size then return { color with values := space.nearest numbers, opacity := none }
    throw (if numbers.isEmpty then wrong operator else .wrong ⟨0, .fewNumbers operator⟩)

/-- A color in one of the device's spaces, or in the one that stands for it (table 73: 0xaf9cd79c, 0x2593c49b, 0x44d459cb, 0x2ab00d2d,
0xa1ff1cfb; 8.6.3, 0x7f25d2fb; 8.6.4.2: 0x47c0950f, 0x978c37d3; 8.6.4.3: 0x9bb67342, 0xa708a41b; 8.6.4.4: 0x907fee69, 0xc8cf9b07; 8.6.5.6,
0xc85db545). -/
def deviceColor (context : Context) (name : String) (numbers : List Rat) : Except Stop Color := do
  let space ← ColorSpace.named context.place (context.spacesFor false) name context.limits
  return { space, values := space.nearest numbers }

/-! ## Paths (8.5) -/

/-- An operator that paints the path, and ends it (8.5.3.1, 0xb51fe798; 8.5.2.1, 0xd4c3a7e4; table 59). Behind it the clip is
what `W` asked for (8.5.4: 0x52e1a702, 0x0c7e888d, 0x652ee9b5; table 60: 0x86d93998, 0x60815e46). Table 59: 0x0495f607, 0x1b983c30. Without a
path it is left out (0xa41cf5ed). -/
def paintPath (context : Context) (machine : Machine) (operator : String) : Except Stop Machine := do
  if machine.path = {} then return machine
  let state := machine.state
  -- Table 59: 0x4358c2c5, 0x25c2d16f, 0xf03be7ac, 0xc5029cf2, 0xe10dcb79, 0xdc4be0c0
  let path := if ["s", "b", "b*"].contains operator then machine.path.close else machine.path
  let contours := path.contours
  -- Table 59: 0x1b4018d0, 0xa739929a, 0xbec9c23a, 0xaafe142d, 0xe0bf4b98, 0x212a50c8, 0x2c813aa1; 8.5.3.3.1: 0x6b7c8a3c, 0xfe7f9b25,
  -- 0x73c6950f, 0x97c0effd
  let rule : Option FillRule := if ["f", "F", "B", "b"].contains operator then some .nonzero
    else if ["f*", "B*", "b*"].contains operator then some .evenodd else none
  let strokes := ["S", "s", "B", "B*", "b", "b*"].contains operator
  let fill ← match rule with
    | some rule => (context.paintOf state.nonstroking).map (·.map fun paint => Mark.object (.fill rule contours) paint state.look)
    | none => pure none
  let stroke ← if strokes then (context.paintOf state.stroking).map (·.map fun paint =>
    Mark.object (.stroke state.pen state.matrix contours) paint (state.look true)) else pure none
  let machine := if contours.isEmpty then machine else match fill, stroke with
    | some fill, some stroke => machine.paint (both context.overprints context.profile state fill stroke)
    | some mark, none | none, some mark => machine.paint mark
    | none, none => machine
  -- 8.5.3.3.1, 0x08174b8a; 8.5.4, 0x959db14a
  let machine := match machine.clipRule with
    | some rule => machine.withState (·.clipped rule contours)
    | none => machine
  return { machine with path := {}, clipRule := none }
where
  /-- A fill and a stroke in one are one object (11.7.4.4: 0x517fb2ee, 0x442b84ec, 0xbb2c365a, 0xbfb5a056, 0x33fe2d52, 0xc4787038,
  0x49eb6df4; table 59, 0xb19af2da). On a device that can't overprint nobody asks whether it is to (8.6.7, 0x7f40278d). Firefox's viewer paints both one
  after the other. -/
  both (overprints : Bool) (profile : Profile) (state : GraphicsState) (fill stroke : Mark) : Mark :=
    let look := state.look
    let plain : Mark → Mark
      | .object shape paint look => .object shape paint { look with alpha := 1, blend := .normal, softMask := none }
      | mark => mark
    if overprints && state.strokingOverprint && state.nonstrokingOverprint && state.strokingAlpha = state.nonstrokingAlpha then
      .group false false none [plain fill, plain stroke] look
    else .group false (profile != .firefox) none [fill, stroke] { look with alpha := 1, blend := .normal, softMask := none }

/-- An operator that makes the path (table 58; 8.5.2.1, 0xbbbd2666): its points are moved to the device at once. -/
def makePath (machine : Machine) (operator : String) (numbers : List Rat) : Option CurrentPath :=
  let at' (x y : Rat) : Point := machine.state.matrix.apply ⟨x, y⟩
  match operator, numbers with
  | "m", [x, y] => some (machine.path.move (at' x y))
  | "l", [x, y] => machine.path.line (at' x y)
  | "c", [x₁, y₁, x₂, y₂, x₃, y₃] => machine.path.curve (at' x₁ y₁) (at' x₂ y₂) (at' x₃ y₃)
  | "v", [x₂, y₂, x₃, y₃] => machine.path.curveFromCurrent (at' x₂ y₂) (at' x₃ y₃)
  | "y", [x₁, y₁, x₃, y₃] => machine.path.curveToFinal (at' x₁ y₁) (at' x₃ y₃)
  | "h", [] => some machine.path.close
  | "re", [x, y, w, h] => some (machine.path.rectangle (at' x y) (at' (x + w) y) (at' (x + w) (y + h)) (at' x (y + h)))
  | _, _ => none

/-! ## Marked content and optional content (14.6, 8.11.3.2) -/

/-- The properties of a mark: a dictionary in the stream, or one among the resources (14.6.1, 0xd5768b1c; 14.6.2, 0x487f76a4; table 352,
0x2ec3fe8b). -/
def properties? (context : Context) : Object → Except Stop (Option (Object × Dictionary))
  | .dictionary entries => .ok (some (.dictionary entries, entries))
  | .name name => do
    let object ← context.resource "Properties" name
    return some (object, (context.place.follow object).entries)
  | _ => .error (wrong "BDC")

/-- Whether an object that belongs to optional content is seen (8.11.3.3, 0x0869e641; tables 87 and 93: 0xcb44ba95, 0xe1aeb712, 0x803de186,
0xe537eeb0). -/
def isVisible (context : Context) (object : Option Object) : Except Stop Bool :=
  match context.optional, object with
  | some viewing, some object => OptionalContent.isSeen context.place viewing context.profile object context.limits
  | _, _ => .ok true

end Machine

end Pdf
