import Pdf.Graphics.Compositing
import Pdf.Graphics.Font
import Pdf.Graphics.Halftone
import Pdf.Graphics.Image
import Pdf.Graphics.OptionalContent
import Pdf.Graphics.Shading
import Pdf.Graphics.Stroke

/-!
# The graphics state (ISO 32000-2, 8.4 and 9.3)

What the operators of a content stream set and the painting ones use (0x9edf1291; tables 51 and 52). A value is kept as it comes
(0x5cfad2af), but for one that can't be, which becomes the nearest that can (0x554eb395, 0xe70e999e, 0xb9636c0e); what the device can't do
makes no difference here (0x42758b45, 0xb0f1332b).
-/

namespace Pdf

open Raster (Point Transform)

/-- A color with what a pattern adds to it. -/
structure Color where
  space : ColorSpace := .gray
  /-- Numbers in the space, or for a pattern without its own color in the space below. -/
  values : List Rat := [0]
  /-- The pattern, with the number that its object has for `Pattern.read`; nothing is painted with a pattern space that has none (table 73,
  0x65aadab1). -/
  pattern : Option Object := none
  /-- The opacity that belongs to the color and not to the state: that of the text, where a glyph of a Type 3 font paints with the text's color on a screen. -/
  opacity : Option Rat := none
deriving Inhabited

/-- The parameters for text, and for nothing else (9.3.1, 0x0d937516): nine (0x63e94297; table 102; 9.3.1: 0x27a59ba2, 0x9ff9c1be). Lengths are in text space without its scale (0x90964afc). -/
structure TextState where
  /-- `Tc` (table 102, 0x7fe212a0; 9.3.2, 0xbf1f50fa; table 103, 0x8f4ef6db). -/
  charSpacing : Rat := 0
  /-- `Tw` (table 102, 0x770e3cd6; 9.3.3). -/
  wordSpacing : Rat := 0
  /-- `Th`, where 1 is the width as it is (table 102, 0xcd6956d6; 9.3.4, 0x858a6d88; table 103: 0x8b21c24f, 0x2069d0c6). -/
  scaling : Rat := 1
  /-- `Tl` (table 102, 0x69f96a73; 9.3.5, 0x28495c39). -/
  leading : Rat := 0
  /-- `Tf` (table 102, 0x2c945a6c): the object of the font. There is none in the beginning (table 103, 0x3fb064c6). -/
  font : Option Object := none
  /-- `Tfs` (table 102, 0x00deeaf7). -/
  size : Rat := 0
  /-- `Tmode` (table 102, 0x64f3728f; 9.3.6, table 104). -/
  mode : Nat := 0
  /-- `Trise` (table 102, 0x652d6da6; 9.3.7, 0x9f09c74a). -/
  rise : Rat := 0
  /-- `Tk` (table 102, 0x6311a6c4; 9.3.8: 0x96ba8704, 0xd754fdaa). -/
  knockout : Bool := true
deriving Repr, Inhabited

/-- The current soft mask (table 51, 0x8df63311; 11.6.4.3: 0x174495e0, 0x8802f178; 11.6.5.1): the dictionary, and the transformation at the
time when it was set (0xbcf71fc9). -/
structure SoftMask where
  entries : Dictionary
  matrix : Transform
deriving Inhabited

/-- What part of the page can be painted: an intersection of paths, each with its rule (8.5.4: 0x7d2eb95e, 0x46435166). -/
abbrev Clip := List (Raster.FillRule × Raster.Path)

structure GraphicsState where
  /-- `CTM`, from user space to the device (table 51: 0x37821c13, 0x66e14c26, 0xe4070799). -/
  matrix : Transform := {}
  clip : Clip := []
  /-- One color for strokes and one for everything else, black in the beginning (table 51: 0xe58f614d, 0xa0a18b02, 0xd878611f, 0xeb140832,
  0xc6ed6517, 0x6bacffb7). -/
  stroking : Color := {}
  nonstroking : Color := {}
  text : TextState := {}
  pen : Pen := {}
  intent : Intent := .relative
  /-- `UseBlackPtComp` (table 51: 0xce7487a8, 0x981e1138). -/
  blackPoint : String := "Default"
  /-- 10.7.5; table 51: 0x8d221c0d, 0x944566e5. -/
  adjustsStrokes : Bool := false
  blend : BlendMode := .normal
  softMask : Option SoftMask := none
  /-- `CA` and `ca` (table 51: 0x8f3f632b, 0x02968013; 11.6.4.4: 0x7c19dc5f, 0x41c10bfb). -/
  strokingAlpha : Rat := 1
  nonstrokingAlpha : Rat := 1
  /-- `AIS`: the mask and both constants are about the shape (table 51, 0xc79b77d1; table 57, 0x70f1de95; 11.6.4.4, 0xe38a1fac). -/
  alphaIsShape : Bool := false
  -- What depends on the device (table 52)
  strokingOverprint : Bool := false
  nonstrokingOverprint : Bool := false
  overprintMode : Int := 0
  /-- Functions, by their objects, or nothing for those of the device. -/
  blackGeneration : Option Object := none
  undercolorRemoval : Option Object := none
  transfer : Option Object := none
  halftone : Option Object := none
  halftoneOrigin : Option Point := none
  /-- 10.7.2, 0xa4357f78; table 52, 0xa061803a. -/
  flatness : Rat := 1
  /-- 10.7.3: 0xeb34ff5f, 0x7bd0d6de; table 52: 0x427863e9, 0x5b0f4bca. -/
  smoothness : Option Rat := none
deriving Inhabited

namespace GraphicsState

/-- The state at the beginning of a page (8.4.1, 0x8119d7c5; 8.3.2.3, 0x3a13d37d; 8.5.1, 0x44d2e913; table 51, 0x9cb37a08), for a
transformation from default user space to the device and the box that is painted. -/
def initial (matrix : Transform) (box : Rectangle) : GraphicsState := { matrix, clip := [(.nonzero, box.path matrix)] }

/-- `cm`: a transformation in front of the one that is there (table 56, 0xce86a958; 8.3.4, 0xf335f581). -/
def concatenated (state : GraphicsState) (matrix : Transform) : GraphicsState :=
  { state with matrix := Matrix.concatenated matrix state.matrix }

/-- One more path for the clip (8.5.4: 0xa89c4b5a, 0x8ca2d4a6). Table 51, 0x9ce2200f. -/
def clipped (state : GraphicsState) (rule : Raster.FillRule) (path : Raster.Path) : GraphicsState :=
  { state with clip := (rule, path) :: state.clip }


/-! ## Parameters by a dictionary (8.4.5) -/

/-- The first name of a value that is a name or an array of names. -/
def namesOf (place : Place) (object : Object) : List String := match place.follow object with
  | .name name => [name]
  | .array items => items.filterMap fun item => match place.follow item with | .name name => some name | _ => none
  | _ => []

/-- The keys about color that a glyph or a cell without a color of its own can't have (8.6.8, 0x65191ab3). -/
def colorKeys : List String := ["TR", "TR2", "HT", "BG", "BG2", "UCR", "UCR2", "UseBlackPtComp"]

/-- `gs` (table 56, 0xc3a7d36d; 8.4.5: 0xb9272a58, 0xff46b020, 0x7b67b589): each entry that the dictionary has sets its parameter, and all
others stay (table 57: 0xaa2a60e7, 0xaebde351, 0x1a2ac038, 0xcb8ca835, 0x5ace86e1, 0x902fa94a, 0xb560dd35, 0x1c28def5, 0xef6bb16d,
0x3bd7cfd0, 0x53a194b8, 0x115a48bf, 0x70f1de95, 0xcfea8df6). `atPage` are the parameters that the page began with, which `Default` means.
The knockout of text stays as it is inside of a text object (9.3.8: 0x185419b3; 9.3.1, 0x428ba812). Only `TK` here sets it, and no operator of its own (9.3.1, 0xb631c3ab; 9.3.8, 0xa125c028). -/
def apply (state : GraphicsState) (place : Place) (atPage : GraphicsState) (isInText isUncolored : Bool) (entries : Dictionary)
    : GraphicsState :=
  let entries := if isUncolored then entries.filter fun (key, _) => !colorKeys.contains key else entries
  let get := Gen.GraphicsState.get place entries
  let set {α : Type} (state : GraphicsState) (value : Option α) (f : GraphicsState → α → GraphicsState) : GraphicsState := match value with
    | some value => f state value
    | none => state
  let number (entry : Entry) := (get entry).bind Object.number?
  let flag (entry : Entry) : Option Bool := match get entry with | some (.boolean b) => some b | _ => none
  let part := ColorSpace.unit.clip
  -- `Default` is what the page began with, and a later kind of an entry comes before the older one.
  let device (old new : Entry) (before : Option Object) : Option (Option Object) := match get new, get old with
    | some (.name "Default"), _ => some before
    | some object, _ => some (some object)
    | none, some object => some (some object)
    | none, none => none
  let state := set state (number Gen.GraphicsState.LW) fun s w => { s with pen := { s.pen with width := max 0 w } }
  let state := set state ((get Gen.GraphicsState.LC).bind LineCap.of?) fun s cap => { s with pen := { s.pen with cap } }
  let state := set state ((get Gen.GraphicsState.LJ).bind LineJoin.of?) fun s join => { s with pen := { s.pen with join } }
  let state := set state (number Gen.GraphicsState.ML) fun s m => { s with pen := { s.pen with miterLimit := max 1 m } }
  let state := match get Gen.GraphicsState.D with
    | some (.array [dashes, phase]) => match Function.numbers? place dashes, (place.follow phase).number? with
      | some dashes, some phase => if Pen.areDashes dashes then { state with pen := { state.pen with dashes, phase } } else state
      | _, _ => state
    | _ => state
  let state := match get Gen.GraphicsState.RI with | some (.name name) => { state with intent := Intent.of name } | _ => state
  let state := set state (flag Gen.GraphicsState.OP) fun s b =>
    { s with strokingOverprint := b, nonstrokingOverprint := if (get Gen.GraphicsState.op).isSome then s.nonstrokingOverprint else b }
  let state := set state (flag Gen.GraphicsState.op) fun s b => { s with nonstrokingOverprint := b }
  let state := match get Gen.GraphicsState.OPM with | some (.integer mode) => { state with overprintMode := mode } | _ => state
  let state := match Gen.GraphicsState.Font.find? place entries |>.map place.follow with
    | some (.array [font, size]) => match (place.follow size).number? with
      | some size => { state with text := { state.text with font := some font, size } }
      | none => state
    | _ => state
  let state := set state (device Gen.GraphicsState.BG Gen.GraphicsState.BG2 atPage.blackGeneration) fun s o =>
    { s with blackGeneration := o }
  let state := set state (device Gen.GraphicsState.UCR Gen.GraphicsState.UCR2 atPage.undercolorRemoval) fun s o =>
    { s with undercolorRemoval := o }
  let state := set state (device Gen.GraphicsState.TR Gen.GraphicsState.TR2 atPage.transfer) fun s o => { s with transfer := o }
  let state := set state (device Gen.GraphicsState.HT Gen.GraphicsState.HT atPage.halftone) fun s o => { s with halftone := o }
  let state := match (get Gen.GraphicsState.HTO).bind (Function.numbers? place) with
    | some [x, y] => { state with halftoneOrigin := some (state.matrix.apply ⟨x, y⟩) }
    | _ => state
  let state := set state (number Gen.GraphicsState.FL) fun s x => { s with flatness := Range.clip (0, 100) x }
  let state := set state (number Gen.GraphicsState.SM) fun s x => { s with smoothness := some (part x) }
  let state := set state (flag Gen.GraphicsState.SA) fun s b => { s with adjustsStrokes := b }
  let state := set state (get Gen.GraphicsState.BM) fun s o => { s with blend := BlendMode.ofNames (namesOf place o) }
  let state := match get Gen.GraphicsState.SMask with
    -- 11.6.4.3: 0xac592f60, 0x323e6650
    | some (.name _) => { state with softMask := none }
    | some (.dictionary own) => { state with softMask := some ⟨own, state.matrix⟩ }
    | _ => state
  let state := set state (number Gen.GraphicsState.CA) fun s x => { s with strokingAlpha := part x }
  let state := set state (number Gen.GraphicsState.ca) fun s x => { s with nonstrokingAlpha := part x }
  let state := set state (flag Gen.GraphicsState.AIS) fun s b => { s with alphaIsShape := b }
  let state := set state (if isInText then none else flag Gen.GraphicsState.TK) fun s b => { s with text := { s.text with knockout := b } }
  match get Gen.GraphicsState.UseBlackPtComp with
  | some (.name name) => { state with blackPoint := name }
  | _ => state

/-- The parameters that a transparency group begins with (11.6.6, 0xb163316d; tables 51 and 57: 0xa2c47377). -/
def forGroup (state : GraphicsState) : GraphicsState := { state with blend := .normal, strokingAlpha := 1, nonstrokingAlpha := 1
                                                                     softMask := none }

end GraphicsState

end Pdf
