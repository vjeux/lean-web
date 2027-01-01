import Pdf.Graphics.Text

/-!
# The loop over a content stream (ISO 32000-2, 7.8, 8.8 to 8.10, 9.6.4)

One operator after the other with its operands before it. A form, a glyph of a font of type 3 and the cell of a pattern are content streams
of their own (7.8.2, 0x55fcf5f5; 8.10.1, 0x3390651f), each with its own resources, so one can lead to another; `depth` says how far.
-/

namespace Pdf

open Raster (Point Transform FillRule)

/-- Whether an operator is known at all: annex A has all of them (A.1, A.2; 7.8.2: 0x6514469d, 0x0185a547, 0xecf13eb8). -/
def isOperator (name : String) : Bool := Gen.contentOperators.any (·.name == name)

/-- A table describes an operator: one of those that clauses 7, 8, 9 and 14 have, each for a kind of operators. -/
def IsDescribed (name : String) : Prop :=
  ∃ one ∈ Gen.compatibilityOperators ++ Gen.graphicsStateOperators ++ Gen.pathConstructionOperators ++ Gen.pathPaintingOperators
    ++ Gen.clippingPathOperators ++ Gen.colorOperators ++ Gen.shadingOperators ++ Gen.xobjectOperators ++ Gen.inlineImageOperators
    ++ Gen.textStateOperators ++ Gen.textObjectOperators ++ Gen.textPositioningOperators ++ Gen.textShowingOperators ++ Gen.type3Operators
    ++ Gen.markedContentOperators, one.name = name

/-- spec 070 FR12: the operators that a content stream can have are those that the tables describe, and no others. -/
theorem isOperator_iff (name : String) : isOperator name = true ↔ IsDescribed name := by
  have same : ∀ a b : List String, (∀ x ∈ a, x ∈ b) → (∀ x ∈ b, x ∈ a) → (name ∈ a ↔ name ∈ b) := fun a b h h' => ⟨h name, h' name⟩
  have own : isOperator name = true ↔ name ∈ Gen.contentOperators.map (·.name) := by
    simp only [isOperator, List.any_eq_true, beq_iff_eq, List.mem_map]
  rw [own, IsDescribed, ← List.mem_map]
  exact same _ _ (by decide +kernel) (by decide +kernel)

namespace Machine

/-- The operators of table 73, which choose colors. Where colors say nothing they do nothing, whatever stands before them (8.6.8,
0x53f628e2): no name among the resources is looked for then, and no default space. -/
def setColor (context : Context) (machine : Machine) (operator : String) (operands : List Object) : Except Stop Machine := do
  if machine.isUncolored then return machine
  let numbers := operands.filterMap Object.number?
  let device (isStroke : Bool) (name : String) (count : Nat) : Except Stop Machine := do
    if numbers.length ≠ count || operands.length ≠ count then throw (wrong operator)
    color isStroke (← deviceColor context name numbers)
  match operator, operands with
  -- Table 73: 0x1b61d2e6, 0x245826cb; 8.6.3: 0x02044ad9, 0x35fb2a95
  | "CS", [.name name] | "cs", [.name name] =>
    let isNamed := ["DeviceGray", "DeviceRGB", "DeviceCMYK"].contains name
    let space ← ColorSpace.named context.place (context.spacesFor isNamed) name context.limits
    color (operator == "CS") { space, values := space.initial }
  -- 0xbc636dcc, 0x0f42aa81
  | "SC", _ | "SCN", _ => color true (← withColor context operator operands machine.state.stroking)
  | "sc", _ | "scn", _ => color false (← withColor context operator operands machine.state.nonstroking)
  -- 0x9de0b12c, 0x3674f6f3, 0x98bb7ae0, 0x38f2ab67
  | "G", _ => device true "DeviceGray" 1
  | "g", _ => device false "DeviceGray" 1
  | "RG", _ => device true "DeviceRGB" 3
  | "rg", _ => device false "DeviceRGB" 3
  | "K", _ => device true "DeviceCMYK" 4
  | "k", _ => device false "DeviceCMYK" 4
  | _, _ => throw (wrong operator)
where
  color (isStroke : Bool) (color : Color) : Except Stop Machine :=
    .ok (machine.withState fun state => if isStroke then { state with stroking := color } else { state with nonstroking := color })

/-- The operators for everything but text and colors (table 56; 8.4.4). -/
def setState (context : Context) (machine : Machine) (operator : String) (operands : List Object) : Except Stop Machine := do
  let numbers := operands.filterMap Object.number?
  let pen (f : Pen → Pen) : Machine := machine.withState fun state => { state with pen := f state.pen }
  match operator, operands with
  -- 8.4.2
  | "q", [] => return { machine with pairs := .saved machine.state machine.textMatrix machine.lineMatrix :: machine.pairs }
  | "Q", [] =>
    let saved? : OpenPair → Option (GraphicsState × Transform × Transform)
      | .saved state textMatrix lineMatrix => some (state, textMatrix, lineMatrix)
      | _ => none
    match machine.opened? context.pairing saved? with
    | some (inner, (state, textMatrix, lineMatrix), outer) => return { machine with state, textMatrix, lineMatrix, pairs := inner ++ outer }
    | none => machine.unopened context.pairing "Q"
  -- Table 56, 0x11b851f8
  | "cm", [_, _, _, _, _, _] => match numbers with
    | [a, b, c, d, e, f] => return machine.withState (·.concatenated ⟨a, b, c, d, e, f⟩)
    | _ => throw (wrong operator)
  -- 0xd7a2a861; 8.4.3.2, 0x78f73a20
  | "w", [_] => match numbers with | [w] => return pen fun p => { p with width := max 0 w } | _ => throw (wrong operator)
  -- 0xb595f6b8; 8.4.3.3, 0xe56df3fc
  | "J", [style] => match LineCap.of? style with | some cap => return pen fun p => { p with cap } | none => throw (wrong operator)
  -- 0x2afeafc5; 8.4.3.4, 0x3a76cd77
  | "j", [style] => match LineJoin.of? style with | some join => return pen fun p => { p with join } | none => throw (wrong operator)
  -- 0x63cc81b1
  | "M", [_] => match numbers with | [m] => return pen fun p => { p with miterLimit := max 1 m } | _ => throw (wrong operator)
  -- 0xd9d6c6d8
  | "d", [.array dashes, phase] => match dashes.mapM Object.number?, phase.number? with
    | some dashes, some phase => if Pen.areDashes dashes then return pen fun p => { p with dashes, phase } else throw (wrong operator)
    | _, _ => throw (wrong operator)
  -- 0xb7f79255; 8.6.5.8, 0x75c35dcf; 8.6.8, 0x53f628e2
  | "ri", _ => if machine.isUncolored then return machine else match operands with
    | [.name name] => return machine.withState fun state => { state with intent := Intent.of name }
    | _ => throw (wrong operator)
  -- 0x02552a8b
  | "i", [_] => match numbers with
    | [f] => return machine.withState fun state => { state with flatness := Range.clip (0, 100) f }
    | _ => throw (wrong operator)
  -- 8.4.5, 0x0efe2bd2
  | "gs", [.name name] =>
    let entries := (context.place.follow (← context.resource "ExtGState" name)).entries
    return machine.withState fun state => state.apply context.place context.atPage (machine.level == .text) machine.isUncolored entries
  | _, _ => throw (wrong operator)

/-- What an image paints (8.9.3, 0x8520d37a; 8.9.6.1, 0xd2c81a9e). `sh`, images and other things about color say nothing where colors do not
(8.6.8, 0x584c4fc1). -/
def paintImage (context : Context) (machine : Machine) (entries : Dictionary) (data : ByteArray) : Except Stop Machine := do
  if !context.hasImages then return machine
  let state := machine.state
  if Image.flag context.place entries Gen.Image.ImageMask then
    let stencil ← Image.readStencil context.place entries data context.limits
    match ← context.paintOf state.nonstroking with
    | some paint => return machine.paint (.object (.stencil stencil state.matrix) paint state.look)
    | none => return machine
  else if machine.isUncolored then return machine
  else
    let isNamed := (context.place.find? entries "ColorSpace").any context.place.isName
    let image ← Image.readImage context.place (context.spacesFor isNamed) entries data context.limits
    let some space := context.spaceFor image.space | return machine
    let image := { image with space }
    -- 11.6.4.3: 0x859fe4fe, 0xb18dc470; table 87, 0xe135c7e6. In Chromium's viewer only a soft mask takes the place of the other one.
    let hasOwn := image.soft.isSome || context.profile != .chromium && !(image.masking matches .nothing)
    let look := if hasOwn then { state.look with softMask := none } else state.look
    return machine.paint (.object (.image image state.matrix) .own { look with intent := image.intent.getD look.intent })

/-- The alternate image to show for one with `Alternates` (8.9.5.4: 0x3747c473, 0x05e0ef63, 0x6eb5e25e, 0x434cf069, 0x1ad2d96d, 0x0fc69269,
0x0aa759ef, 0x8d128d8d; table 89, 0x2fa80d4b): `none` where the base image is it. -/
def alternate? (context : Context) (entries : Dictionary) : Except Stop (Option Object) := do
  let get := Gen.Image.get context.place entries
  match get Gen.Image.Alternates, get Gen.Image.OC with
  | some (.array items), none =>
    let all := items.map fun item => (context.place.follow item).entries
    let forPrinting := all.find? fun one => Gen.AlternateImage.get context.place one Gen.AlternateImage.DefaultForPrinting
        == some (.boolean true)
    let image (one : Dictionary) := Gen.AlternateImage.get context.place one Gen.AlternateImage.Image
    match context.occasion, forPrinting with
    | .print, some one => return image one
    | _, _ =>
      for one in all do
        if let some group := context.place.find? one "OC" then if ← isVisible context (some group) then return image one
      return none
  | _, _ => return none

/-- The dictionary of an image in the stream, from the objects between `BI` and `ID` (8.9.7: 0x26c408f0, 0x06a1b5be). -/
def inlineDictionary : List Object → Option Dictionary
  | [] => some []
  | .name key :: value :: rest => do return (key, value) :: (← inlineDictionary rest)
  | _ => none

/-- The data of an image in the stream behind `ID`, and where the stream goes on behind `EI` (8.9.7: 0x72c126e3, 0x8b60ba4e, 0xbccd7dd9,
0x1f60fe08, 0xb26eccb9, 0x808a6efe; table 90: 0x43ff91b6, 0xf0997876, 0x221b6eed). `Length` says how many bytes they are. A file from before
that entry has none, and then they end at the first `EI` between white space that leaves enough of them (`docs/open-points.md`). -/
def inlineData (bytes : ByteArray) (pos : Nat) (entries : Dictionary) (atLeast : Nat) : Except Stop (ByteArray × Nat) := do
  let start := if bytes[pos]?.any isWhite then pos + 1 else pos
  let endsAt (stop : Nat) : Option Nat :=
    let next := skipWhite bytes bytes.size stop
    if bytes[next]? = some 'E'.toUInt8 && bytes[next + 1]? = some 'I'.toUInt8 && (bytes[next + 2]?.all (!isRegular ·)) then some (next + 2)
    else none
  match entries.lookup "Length" with
  | some length => match length.natural?.bind fun n => (endsAt (start + n)).map (n, ·) with
    | some (n, next) => return (bytes.extract start (start + n), next)
    | none => throw (.wrong ⟨pos, .length⟩)
  | _ =>
    let found := (List.range (bytes.size - start)).findSome? fun i =>
      if atLeast ≤ i && bytes[start + i]?.any isWhite then (endsAt (start + i)).map fun next => (bytes.extract start (start + i), next)
      else none
    match found with
    | some found => return found
    | none => throw (.wrong ⟨pos, .image⟩)

/-- How many bytes the samples of an image have that no filter made smaller. -/
def plainSize (place : Place) (entries : Dictionary) : Nat :=
  let number (key : String) : Nat := match (place.find? entries key).map place.follow with | some (.integer n) => n.toNat | _ => 0
  let components := match place.find? entries "ColorSpace" with
    | some (.name "DeviceRGB") => 3
    | some (.name "DeviceCMYK") => 4
    | _ => 1
  if (place.find? entries "Filter").isSome then 0
  else (number "Width" * components * max 1 (number "BitsPerComponent") + 7) / 8 * number "Height"

/-- The end of a content stream: all pairs are closed, and no object is half done (7.8.2, 0xc03b945f). -/
def finished (machine : Machine) (pairing : Pairing) : Except Stop (List Mark) :=
  match pairing, machine.pairs, machine.level with
  | .apart, pairs, _ => .ok (OpenPair.closed pairs machine.marks).reverse
  | .nested, [], .page => .ok machine.marks.reverse
  | .nested, pair :: _, _ => .error (.wrong ⟨0, .unbalanced (match pair with
    | .saved .. => "q"
    | .text _ => "BT"
    | .compatibility => "BX"
    | .content .. => "BMC")⟩)
  | .nested, [], _ => .error (.wrong ⟨0, .unbalanced "m"⟩)

/-- The end of a text object, `inner` being the pairs that began in it: marked content that is still open goes on behind it. -/
def closeText (machine : Machine) (inner : List OpenPair) (before : List Mark) (outer : List OpenPair) (isForScreen : Bool := false) : Machine :=
  match OpenPair.rebased (fun own => (endText { machine with marks := own } before isForScreen).marks) inner with
  | some inner => { (endText { machine with marks := [] } []) with marks := machine.marks, pairs := inner ++ outer }
  | none => endText { machine with pairs := inner ++ outer } before isForScreen

/-- The end of a marked-content sequence, where a text object that began in it goes on behind it. -/
def closeContent (machine : Machine) (inner : List OpenPair) (tag : String) (properties : Option (Object × Dictionary)) (isShown : Bool)
    (before : List Mark) (outer : List OpenPair) : Machine :=
  let sequence (marks : List Mark) : List Mark := .part (.content tag properties) isShown marks.reverse :: before
  match OpenPair.rebased (fun own => sequence (machine.marks ++ own)) inner with
  | some inner => { machine with pairs := inner ++ outer, marks := [] }
  | none => { machine with pairs := inner ++ outer, marks := sequence machine.marks }

/-- Whether a compatibility section is open (7.8.2: 0x1c025364, 0x2d9bc01c, 0x932b22bc; table 33: 0x2220f0d0, 0x3d005ec0). -/
def isCompatible (machine : Machine) : Bool := machine.pairs.any fun | .compatibility => true | _ => false

/-- The space in which a group mixes its colors, for the one that it names (`ColorSpace.canBlend`). A group with one in which none can be
mixed is wrong, and both viewers show it all the same: as if it had a space of the device with as many components. -/
def blendingSpace (profile : Profile) (own : ColorSpace) : Except Stop ColorSpace :=
  if own.canBlend then .ok own
  else if profile = .standard then .error (.wrong ⟨0, .colorSpace⟩)
  else .ok (if own.size = 1 then .gray else if own.size = 4 then .cmyk else .rgb)

/-- The group that a dictionary makes of a form or of a page (8.10.3: 0x841ccca6, 0x48124dcb, 0x3f9d8904; 11.6.6: 0x36a8cd8b, 0x93f95a5e;
table 145: 0x87fd1257, 0x2a07996d, 0x31b83d34): whether it is isolated and a knockout group, and its space. -/
def groupOf (context : Context) (resources : Dictionary) (object : Option Object) : Except Stop
    (Option (Bool × Bool × Option ColorSpace)) := do
  let some object := object | return none
  let entries := (context.place.follow object).entries
  if (context.place.find? entries "S").map context.place.follow != some (.name "Transparency") then return none
  let get := Gen.TransparencyGroup.get context.place entries
  let spaces := ((context.place.find? resources "ColorSpace").map fun object => (context.place.follow object).entries).getD []
  let space ← (get Gen.TransparencyGroup.CS).mapM fun object => do
    blendingSpace context.profile (← ColorSpace.read context.place spaces object context.limits)
  return some (get Gen.TransparencyGroup.I == some (.boolean true), get Gen.TransparencyGroup.K == some (.boolean true), space)

/-- All operators of a content stream from a place on (7.8.2: 0x2c709310, 0xf21e5aa2, 0x8c8a5731; 7.8.3, 0x9c501778). An unknown one is an
error (0x5357a55e), but not in a compatibility section, where it is left out with its operands (table 33, 0x434d9dcf): each that stands
between `BX` and the `EX` that closes it (0xb038bc2b), since this is asked while that is open. `budget` bounds the operators left for the
whole page, and each operator takes one from it. -/
def run (context : Context) (bytes : ByteArray) (step : Machine → Nat → String → List Object → Except Stop (Machine × Nat)) :
    (fuel pos budget : Nat) → (machine : Machine) → Except Stop (List Mark × Nat)
  | 0, pos, _, _ => .error (.wrong ⟨pos, .object⟩)
  | fuel + 1, pos, budget, machine => do
    let ((operands, ending), next) ← objectsAt bytes pos false context.limits.depth
    match ending with
    | .dataEnd => if operands.isEmpty then return (← machine.finished context.pairing, budget) else throw (.wrong ⟨pos, .operands ""⟩)
    | .word "BI" =>
      match budget with
      | 0 => .error (.limit "operators on a page")
      | budget + 1 => do
        if !operands.isEmpty || machine.level != .page then throw (.wrong ⟨pos, .misplaced "BI"⟩)
        let ((objects, ending), next) ← objectsAt bytes next false context.limits.depth
        let some own := inlineDictionary objects | throw (.wrong ⟨next, .image⟩)
        if ending != .word "ID" then throw (.wrong ⟨next, .misplaced "BI"⟩)
        let entries := Image.inlineEntries own context.spaces
        let (data, next) ← inlineData bytes next entries (plainSize context.place entries)
        if (← Filter.named context.place entries).any fun (name, _) => !Image.isForInline name then throw (.wrong ⟨pos, .image⟩)
        run context bytes step fuel next budget (← paintImage context machine entries data)
    | .word operator =>
      match budget with
      | 0 => .error (.limit "operators on a page")
      | budget + 1 => do
        if !isOperator operator && machine.isCompatible then run context bytes step fuel next budget machine
        else if !isOperator operator then throw (.wrong ⟨pos, .operator operator⟩)
        else
          let (machine, left) ← step machine budget operator operands
          run context bytes step fuel next left machine

mutual

/-- Do a form XObject (8.10.1: 0x4b85e4cb, 0x8d7bdf99, 0xd4962755, 0x161bd368, 0x61215ca6, 0x4376328b; 8.3.2.4, 0x368445ae; table 93:
0x669794f9, 0x04309d83, 0x1a6e5e30, 0xee20c4eb): its stream in its own space, clipped to its box, with the state that is there now, which
comes back behind it. One with a group is composited by itself (8.2, 0x8a10966a; 8.10.1, 0xcb46a9aa; 11.6.6: 0x8a477842, 0x6793baa8,
0x51a87586, 0x53ae1b9d, 0xf66ca574, 0xccd1c5c9, 0x3832fa0c). If somebody has the page of another file that it refers to, that is painted in
place of its stream, moved, clipped and in a group as the form is, and otherwise the form stands for it (8.10.4.1: 0x08a99b25, 0x00618dc5,
0x4d5fcde8, 0xadfe9309, 0x0cb62dab, 0x43e29f16, 0xf7fbf358). The dictionary says all about the form, whose type is 1, and the stream what it
paints (8.10.1, 0xbcebff83; 8.10.2, 0x1ef41b64). -/
def paintForm (context : Context) : (depth budget : Nat) → (machine : Machine) → (entries : Dictionary) → (data : ByteArray) → Except Stop (Machine × Nat)
  | 0, _, _, _, _ => .error (.limit "content streams in each other")
  | depth + 1, budget, machine, entries, data => do
    let get := Gen.FormXObject.get context.place entries
    let some box := (get Gen.FormXObject.BBox).bind context.place.rectangle? | throw (.wrong ⟨0, .form⟩)
    let some matrix := (get Gen.FormXObject.Matrix).bind context.place.matrix? | throw (.wrong ⟨0, .form⟩)
    -- 7.8.3: 0xfa64d649, 0x1afcfa2e; a form of an old file without resources has those around it (table 93, 0xebd37071).
    let resources := ((get Gen.FormXObject.Resources).map Object.entries).getD context.resources
    let state := machine.state.concatenated matrix
    let state := state.clipped .nonzero (box.path state.matrix)
    let group ← groupOf context resources (get Gen.FormXObject.Group)
    let inner := if group.isSome then state.forGroup else state
    let (marks, left) ← match ← context.elsewhere entries inner.matrix inner.clip budget with
      | (some marks, left) => pure (marks, left)
      | (none, left) =>
        let context := { context with resources, first := inner }
        runStream context depth left inner machine.isUncolored (← decoded context.place entries data
          context.limits)
    match group with
    | some (isIsolated, isKnockout, space) => return (machine.paint (.group isIsolated isKnockout space marks machine.state.look), left)
    | none => return ({ machine with marks := marks.reverse ++ machine.marks }, left)

/-- `Do` (table 86: 0x4848ac4d, 0x3fdda44b, 0x3a3b6b65, 0x48bf5a59; 8.10.1, 0x5a6deeef). -/
def paintObject (context : Context) : (depth budget : Nat) → (machine : Machine) → (object : Object) → Except Stop (Machine × Nat)
  | 0, _, _, _ => .error (.limit "content streams in each other")
  | depth + 1, budget, machine, object => do
    let .stream entries data := context.place.follow object | throw (.wrong ⟨0, .form⟩)
    let isSeen ← isVisible context (context.place.find? entries "OC")
    let own := { machine with marks := [] }
    let (painted, left) ← match (context.place.find? entries "Subtype").map context.place.follow with
      | some (.name "Image") => if !isSeen then pure (own, budget) else match ← alternate? context entries with
        | some other => match context.place.follow other with
          | .stream entries data => (·, budget) <$> paintImage context own entries data
          | _ => throw (.wrong ⟨0, .image⟩)
        | none => (·, budget) <$> paintImage context own entries data
      | some (.name "Form") => paintForm context depth budget own entries data
      | _ => throw (.wrong ⟨0, .form⟩)
    return ({ painted with marks := .part (.xobject (context.place.identifier? object) entries) isSeen painted.marks.reverse
                                :: machine.marks }, left)

/-- Paint what a string has shown: outlines, or the streams of a font of type 3, each with the state of now (9.6.4: 0x72afec16, 0x281f34f4,
0x01e21d8b, 0xba11e637, 0xdc2e70e9, 0x33fb0572; 9.3.6: 0xdfc9bb82, 0xc3d5de61). A glyph that refers to itself, by its own text or by what that paints, has
nothing in that place (remark 4134, `docs/open-points.md`). -/
def paintGlyphs (context : Context) : (depth budget : Nat) → (machine : Machine) → (font : Font) → List ShownGlyph → Except Stop (Machine × Nat)
  | 0, _, _, _, _ => .error (.limit "content streams in each other")
  | depth + 1, budget, machine, font, glyphs => do
    let state := machine.state
    let mode := state.text.mode
    -- Table 103, 0x0dff8369
    if state.text.size = 0 then return (machine, budget)
    let fill ← context.paintOf state.nonstroking
    let stroke ← context.paintOf state.stroking
    glyphs.foldlM (init := (machine, budget)) fun (machine, budget) glyph => match glyph with
      | .outline path =>
        let machine := (markOf context.overprints context.profile state fill stroke path).foldl paint machine
        return (if 4 ≤ mode then { machine with textClip := machine.textClip ++ path } else machine, budget)
      -- What is neither painted nor a part of the clip isn't needed.
      | .unread stop => if mode = 3 then return (machine, budget) else throw stop
      | .content stream matrix => do
        let own := context.place.identifier? stream
        if mode = 3 || mode = 7 || own.any context.glyphs.contains then return (machine, budget)
        let .stream entries data := context.place.follow stream | throw (.wrong ⟨0, .font⟩)
        -- 9.6.4, 0xa73ab9a9
        let ofFont := match font with | .type3 _ _ _ _ _ resources _ => resources | _ => none
        let resources := context.glyphResources ((context.place.find? entries "Resources").map fun object => (context.place.follow object).entries) ofFont
        let inner := { state with matrix }
        let (marks, left) ← runStream { context with resources, first := inner, glyphs := own.toList ++ context.glyphs } depth budget inner
            machine.isUncolored (← decoded context.place entries data context.limits)
        return ({ machine with marks := marks.reverse ++ machine.marks }, left)

/-- One operator with its operands (7.8.2: 0x1e55a231, 0xca4fc5e7). A text object begins with both matrices as they are in the beginning,
and its operators take strings like any others (9.4.2, 0x18805139; 9.4.3, 0xba34e713). -/
def step (context : Context) : (depth budget : Nat) → (machine : Machine) → (operator : String) → (operands : List Object) → Except Stop (Machine × Nat)
  | 0, _, _, _, _ => .error (.limit "content streams in each other")
  | depth + 1, budget, machine, operator, operands => do
    let some level := machine.level.after operator | throw (.wrong ⟨0, .misplaced operator⟩)
    let machine := { machine with level }
    let numbers := operands.filterMap Object.number?
    -- 9.2.2; table 107
    let shows (machine : Machine) (budget : Nat) (string : ByteArray) : Except Stop (Machine × Nat) := do
      let some object := machine.state.text.font | throw (.wrong ⟨0, .font⟩)
      let (font, program) ← context.font object
      let (glyphs, texts, next) := glyphsAt machine font program (← font.glyphsOf program context.unicode string)
      let (painted, left) ← paintGlyphs context depth budget { next with marks := [] } font glyphs
      return ({ painted with marks := .part (.text object font.isVertical texts) true painted.marks.reverse :: next.marks }, left)
    match operator, operands with
    -- Tables 105 and 33
    | "BT", [] => return ({ machine with pairs := .text machine.marks :: machine.pairs, marks := [], textMatrix := {}, lineMatrix := {}
                                         textClip := [] }, budget)
    | "ET", [] => match machine.opened? context.pairing fun | .text before => some before | _ => none with
      | some (inner, before, outer) => return (machine.closeText inner before outer context.isForScreen, budget)
      | none => (·, budget) <$> machine.unopened context.pairing "ET"
    | "BX", [] => return ({ machine with pairs := .compatibility :: machine.pairs }, budget)
    | "EX", [] => match machine.opened? context.pairing fun | .compatibility => some () | _ => none with
      | some (inner, _, outer) => return ({ machine with pairs := inner ++ outer }, budget)
      | none => (·, budget) <$> machine.unopened context.pairing "EX"
    -- Table 352: 0x676b0790, 0x74dbed7a, 0xace6e8c1, 0x1853dbe9, 0x2235af7e, 0x40cb6105, 0x0accce8a; 14.6.1: 0xaae62d6f, 0xbc22e4c4,
    -- 0x350256fd
    | "MP", [.name tag] => return (machine.paint (.part (.point tag none) true []), budget)
    | "DP", [.name tag, properties] => return (machine.paint (.part (.point tag (← properties? context properties)) true []), budget)
    | "BMC", [.name tag] => return ({ machine with pairs := .content tag none true machine.marks :: machine.pairs, marks := [] }, budget)
    | "BDC", [.name tag, properties] =>
      let found ← properties? context properties
      -- 8.11.3.2, 0x522c4ddb
      let isShown ← if tag == "OC" then isVisible context (found.map (·.1)) else pure true
      return ({ machine with pairs := .content tag found isShown machine.marks :: machine.pairs, marks := [] }, budget)
    | "EMC", [] =>
      let content? : OpenPair → Option (String × Option (Object × Dictionary) × Bool × List Mark)
        | .content tag properties isShown before => some (tag, properties, isShown, before)
        | _ => none
      match machine.opened? context.pairing content? with
      | some (inner, (tag, properties, isShown, before), outer) =>
        return (machine.closeContent inner tag properties isShown before outer, budget)
      | none => (·, budget) <$> machine.unopened context.pairing "EMC"
    -- 8.7.4.2; table 76: 0xf1daed80, 0x6a161193, 0x6054db74, 0xe9118849, 0x27b90423, 0x3e001f55
    | "sh", [.name name] =>
      if machine.isUncolored then return (machine, budget)
      let shading ← Shading.read context.place (context.spacesFor false) (← context.resource "Shading" name) context.limits
      let some space := context.spaceFor shading.space | return (machine, budget)
      return (machine.paint (.object (.shading { shading with space, background := none } machine.state.matrix) .own machine.state.look), budget)
    | "Do", [.name name] => paintObject context depth budget machine (← context.resource "XObject" name)
    -- Table 111: 0x88b73711, 0xbf513fdb, 0x19f432c6, 0x3b5f44a5, 0x29247de4, 0x1143fc05, 0xcd36f52c, 0xe36ef23f, 0xb882b329, 0x078d3e30,
    -- 0x50a4521a, 0x0b5f58ba, 0xaa2b510f, 0x853ed881; 9.6.4, 0x7fc9f3ba; table 110, 0x8f2d16ae
    | "d0", [_, _] => return (machine, budget)
    | "d1", [_, _, _, _, _, _] => return ({ machine with isUncolored := true }, budget)
    -- Table 107
    | "Tj", [.string string] => shows machine budget string
    -- 0x0aede9c7, 0x94ef157c, 0x6c1e9a19, 0x6f47b3fd
    | "'", [.string string] => shows (← setText context machine "T*" []) budget string
    -- 0x4e865415, 0x3861f4b4, 0xd04b299d, 0x0620039f, 0x8cac0068
    | "\"", [word, character, .string string] =>
      let machine ← setText context (← setText context machine "Tw" [word]) "Tc" [character]
      shows (← setText context machine "T*" []) budget string
    -- 0xc4a6543e, 0x4e68986c, 0xceb742bb
    | "TJ", [.array items] =>
      let isVertical ← match machine.state.text.font with
        | some object => (context.font object).map (·.1.isVertical)
        | none => pure false
      items.foldlM (init := (machine, budget)) fun (machine, budget) item => match item, item.number? with
        | .string string, _ => shows machine budget string
        | _, some amount => return (machine.adjusted isVertical amount, budget)
        | _, none => throw (wrong "TJ")
    | _, _ =>
      if ["W", "W*"].contains operator && operands.isEmpty then
        return ({ machine with clipRule := some (if operator == "W" then .nonzero else .evenodd) }, budget)
      else if Level.isIn operator .pathPainting then if operands.isEmpty then (·, budget) <$> paintPath context machine operator else
          throw (wrong operator)
      else if Level.isIn operator .pathConstruction then
        match if numbers.length = operands.length then makePath machine operator numbers else none with
        | some path => return ({ machine with path }, budget)
        | none => throw (wrong operator)
      else if Level.isIn operator .textState || Level.isIn operator .textPosition then
        (·, budget) <$> setText context machine operator operands
      else if Level.isIn operator .color then (·, budget) <$> setColor context machine operator operands
      else (·, budget) <$> setState context machine operator operands

/-- The marks of a content stream that begins with a state, and how many operators remain in the page's budget. -/
def runStream (context : Context) : (depth budget : Nat) → (state : GraphicsState) → (isUncolored : Bool) → (bytes : ByteArray) → Except Stop
    (List Mark × Nat)
  | 0, _, _, _, _ => .error (.limit "content streams in each other")
  | depth + 1, budget, state, isUncolored, bytes =>
    run context bytes (fun machine budget operator operands => step context depth budget machine operator operands)
      (bytes.size + 1) 0 budget { state, isUncolored }

end

end Machine

end Pdf
