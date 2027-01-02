import Pdf.Interactive.Change
import Pdf.Interactive.Comment

/-!
# What an annotation looks like that has no appearance for it (ISO 32000-2, 12.5.6.6, 12.5.6.22, 12.7.4.3 and 12.7.5)

The text of a field is not always in the file as an appearance, since a user changes it. Then a form is made from its value, its font and
its size, and this form is painted like any other appearance (12.7.4.3: 0xca6975a5, 0x50022c87, 0x4be06282, 0x023a523b). The same holds for
a text that stands on a page by itself (12.5.6.6, 0xb98b9c66).
-/

namespace Pdf

open Raster (Point Transform)

/-! ## Characters and lines -/

/-- The codes of a font with what each says, if anything does, and how far it goes at size 1: one byte, and for a composite font two as
well. -/
def Font.codes (font : Font) (program : Program) (unicode : Font.GlyphList) : Except Stop (List (Option String × ByteArray × Rat)) :=
  let ones := (List.range 256).map fun n => ByteArray.mk #[n.toUInt8]
  let all := match font with
    | .composite .. => ones ++ (List.range 65536).map fun n => ByteArray.mk #[(n / 256).toUInt8, (n % 256).toUInt8]
    | _ => ones
  all.filterMapM fun code => do match ← font.glyphsOf program unicode code with
    | [one] => return if one.glyph.isSome && one.code = code.toList then some (one.text, code, one.advance) else none
    | _ => return none

/-- How high a line of a font is at size 1, and how far its letters go below it (table 120): by its descriptor, or by its program where it
has none (9.6.2.2). A font that does not say it has three quarters above its line and one below it (`docs/open-points.md`). -/
def Font.lineMetrics (font : Font) (program : Program) : Rat × Rat :=
  let descriptor : Descriptor := match font with
    | .simple { descriptor, .. } | .composite _ _ descriptor .. => descriptor
    | .type3 .. => {}
  let ascent := if 0 < descriptor.ascent then descriptor.ascent / 1000 else if 0 < program.ascent then program.ascent / 1000 else 3 / 4
  let descent := if descriptor.descent < 0 then -descriptor.descent / 1000 else if program.descent < 0 then -program.descent / 1000 else 1 / 4
  (max (ascent + descent) (descriptor.leading / 1000), descent)

/-- A character with its code, and how wide it is at size 1. -/
structure SetCharacter where
  character : Char
  code : ByteArray
  width : Rat
deriving Inhabited

/-- A text in the codes of a font. What the font has no code for is taken as the code itself in a font of signs, such as the check mark of a
box, which files write as `4` (`docs/open-points.md`). Any other character that the font does not have stops it, since nothing says from
which other font it would come. -/
def setText (font : Font) (codes : List (Option String × ByteArray × Rat)) (text : String) : Except Stop (List SetCharacter) :=
  let isOfSigns : Bool := match font with
    | .simple { name, descriptor, .. } => descriptor.isSymbolic || name == "ZapfDingbats" || name == "Symbol"
    | _ => false
  text.toList.mapM fun c =>
    let c := if c == '\t' then ' ' else c
    let bySign := if isOfSigns && c.toNat < 256 then codes.find? (·.2.1 == ByteArray.mk #[c.toNat.toUInt8]) else none
    match codes.find? (·.1 == some (String.singleton c)) <|> bySign with
    | some (_, code, width) => .ok { character := c, code, width }
    | none => .error (.unsupported s!"character {c.toNat}, which the font of a field does not have (12.7.4.3)")

/-- A line that is cut into lines no wider than `widest`: before a word that doesn't fit any more, and in a word that is wider than a whole
line. -/
def brokenLines (widest : Rat) (all : List SetCharacter) : List (List SetCharacter) :=
  let widthOf (some' : List SetCharacter) : Rat := (some'.map (·.width)).sum
  let isInk (one : SetCharacter) : Bool := one.character != ' '
  -- A word with the spaces behind it, and the parts of one that is too wide.
  let words := all.splitBy fun a b => isInk a || !isInk b
  let parts := words.flatMap fun word => if widthOf (word.filter isInk) ≤ widest then [word]
    else (word.foldl (init := ([] : List (List SetCharacter))) fun parts one => match parts with
      | part :: before => if widthOf part + one.width ≤ widest then (part ++ [one]) :: before else [one] :: parts
      | [] => [[one]]).reverse
  let lines := parts.foldl (init := ([] : List (List SetCharacter))) fun lines part => match lines with
    | line :: before => if widthOf line + widthOf (part.filter isInk) ≤ widest then (line ++ part) :: before else part :: lines
    | [] => [part]
  if lines.isEmpty then [[]] else lines.reverse

/-! ## Texts -/

/-- What is to be set in a rectangle. -/
inductive Setting where
  /-- One line, or with `cells` one character in each of so many cells of the same width. -/
  | line (text : String) (cells : Option Nat := none)
  | lines (text : String)
  /-- The same text again and again, until the rectangle is full (table 195, 0xeab956e1). -/
  | filled (text : String)
  /-- The options of a list, and which of them are chosen. -/
  | options (all : List (String × Bool))
deriving Repr, DecidableEq

/-- The resources of a form with the font for a text (12.7.4.3, 0x6360ded9). Where they don't have it, Helvetica stands there by its name, as in both
viewers: many files name a font that no resources have (`docs/spec-issues/pdf-font-of-a-field.md`). -/
def withFont (place : Place) (resources : Dictionary) (name : String) : Dictionary :=
  let fonts := (((place.find? resources "Font").map place.follow).map Object.entries).getD []
  match (place.find? fonts name).map place.follow with
  | some (.dictionary _) => resources
  | _ =>
    let helvetica : Object := .dictionary [("Type", .name "Font"), ("Subtype", .name "Type1"), ("BaseFont", .name "Helvetica"), ("Encoding", .name "WinAnsiEncoding")]
    ("Font", .dictionary ((name, helvetica) :: fonts.filter (·.1 != name))) :: resources.filter (·.1 != "Font")

/-- The operators for a text in a rectangle whose corner is the origin (0x4be06282): its font by its name in the resources of the form
(`withFont`), and its size, which is as large as the text can be where the string says 0. -/
def Setting.content (setting : Setting) (context : Context) (resources : Dictionary) (appearance : TextAppearance)
    (width height padding : Rat) : Except Stop ByteArray := do
  let place := context.place
  let fonts := (((place.find? resources "Font").map place.follow).map Object.entries).getD []
  let some object := place.find? fonts appearance.font | throw (.wrong ⟨0, .font⟩)
  let font ← Font.read place context.predefined object context.limits (if context.isForScreen then some context.profile else none)
  let program ← context.program font
  let set := setText font (← font.codes program context.unicode)
  let (leading, descent) := font.lineMetrics program
  let lineOf (isChosen : Bool) (all : List SetCharacter) : TextLine :=
    { codes := all.map fun one => (one.code, one.width), width := (all.map (·.width)).sum, isChosen }
  let ended (text : String) : List String := ((text.replace "\r\n" "\n").replace "\r" "\n").splitOn "\n"
  let content (own : FieldText) (size : Rat) := own.content { appearance with size } width height leading descent padding
  match setting with
  -- Table 231, 0x20cf32a8: a field of one line has none of its line ends.
  | .line text cells => return content { lines := [lineOf false (← set (" ".intercalate (ended text)))], cells } appearance.size
  | .options all =>
    return content { lines := ← all.mapM fun (text, isChosen) => do return lineOf isChosen (← set text), isMultiline := true }
      (if appearance.size = 0 then 12 else appearance.size)
  | .filled text =>
    let size := if appearance.size = 0 then 12 else appearance.size
    -- A space between one and the next, where the font has it.
    let one := (← set (" ".intercalate (ended text))) ++ (set " ").toOption.getD []
    let across := max 1 (width / (size * (one.map (·.width)).sum)).ceil.toNat
    let many := (height / (leading * size)).ceil.toNat * across
    if context.limits.operators < many * one.length then throw (.limit "a text that fills a rectangle")
    let all := (List.replicate many one).flatten
    return content { lines := (brokenLines (width / size) all).map (lineOf false), isMultiline := true } size
  | .lines text =>
    let all ← (ended text).mapM set
    let at' (size : Rat) : List TextLine := (all.flatMap (brokenLines ((width - 2 * padding) / size))).map (lineOf false)
    let size := if appearance.size ≠ 0 then appearance.size
      -- From 12 down to 4 by halves.
      else (((List.range 17).map fun (i : Nat) => (12 : Rat) - i / 2).find? fun size =>
        (at' size).length * leading * size ≤ height - 2 * padding).getD 4
    return content { lines := at' size, isMultiline := true } size

/-- A form as large as the rectangle that it is for, turned by quarters against the clock (12.7.4.3: 0x07eeab95, 0xd3356b50, 0xfe1264f4,
0x65477e13; table 192, 0xbe59e1ce). -/
def madeForm (resources : Dictionary) (width height : Rat) (turns : Nat) (content : ByteArray) : Dictionary × ByteArray :=
  let numbers (all : List Rat) : Object := .array (all.map .real)
  let matrix : List Rat := match turns % 4 with
    | 1 => [0, 1, -1, 0, 0, 0]
    | 2 => [-1, 0, 0, -1, 0, 0]
    | 3 => [0, -1, 1, 0, 0, 0]
    | _ => [1, 0, 0, 1, 0, 0]
  ([("Type", .name "XObject"), ("Subtype", .name "Form"), ("BBox", numbers [0, 0, width, height]), ("Matrix", numbers matrix),
    ("Resources", .dictionary resources), ("Length", .integer content.size)], content)

/-! ## Fields -/

/-- The string `DA` and the place of its text (tables 224 and 228: 0x9b218f3e, 0x64502e29, 0x87e167d8, 0xfeb72d57): those of the widget, of
the field, of one above it, or of the form. Without any the text is black, in Helvetica and in a size that fits, as in both viewers
(`docs/spec-issues/pdf-font-of-a-field.md`). -/
def Field.textAppearance (field : Field) (place : Place) (widget : Dictionary) (limits : Limits) : Except Stop TextAppearance := do
  let get (key : String) (entry : Entry) : Option Object :=
    ((place.find? widget key).map place.follow) <|> field.get place Gen.VariableTextField entry
  let own := match get "DA" Gen.VariableTextField.DA with | some (.string own) => own | _ => .empty
  let quadding := match get "Q" Gen.VariableTextField.Q with | some (.integer n) => n.toNat | _ => 0
  TextAppearance.read own quadding limits

/-- What a field is to say in its widget: its text (12.7.5.3, 0x416f6a4c), a sign for each character of a password (table 231: 0x8fafede7,
0xc187ce82), the option that is chosen in a combo box, or all options of a list from the first that is seen on (table 234: 0xb53a8b3b,
0xc2b87ebd; 12.7.5.4: 0x4a4f1610, 0x6919ab87, 0xd0a77178). `shown` is what a script wants a text or the choice of a combo box to look like
(`Session.shows`). -/
def Field.setting? (field : Field) (place : Place) (limits : Limits) (shown : Option String := none) : Except Stop (Option Setting) := do
  match field.type place with
  | "Tx" =>
    let text := (shown <|> (← field.text? place limits)).getD ""
    let text := if field.has place "Password" then String.ofList (text.toList.map fun _ => '*') else text
    return if text == "" then none else if field.has place "Multiline" then some (.lines text) else some (.line text (field.cells? place))
  | "Ch" =>
    let options := field.options place
    let selected := field.selected place
    if field.has place "Combo" then
      let own ← match shown, selected with
        | some text, _ => pure (some text)
        | none, i :: _ => pure ((options[i]?).map (·.1))
        | none, [] => field.text? place limits
      return own.map (.line ·)
    else
      let first := match field.get place Gen.ChoiceField Gen.ChoiceField.TI with | some (.integer n) => n.toNat | _ => 0
      let all := (options.mapIdx fun i (text, _) => (text, selected.contains i)).drop first
      return if all.isEmpty then none else some (.options all)
  | _ => return none

/-- The parts of a button for its caption and for its icon, whose sizes are those of the caption (table 192, `TP`). -/
def ButtonLook.parts (look : ButtonLook) (width height captionWidth captionHeight : Rat) : Rectangle × Rectangle :=
  let whole : Rectangle := ⟨0, 0, width, height⟩
  match look.captionPlace with
  | .alone | .iconOnly | .over => (whole, whole)
  | .below => ({ whole with top := captionHeight }, { whole with bottom := captionHeight })
  | .above => ({ whole with bottom := height - captionHeight }, { whole with top := height - captionHeight })
  | .right => ({ whole with left := width - captionWidth }, { whole with right := width - captionWidth })
  | .left => ({ whole with right := captionWidth }, { whole with left := captionWidth })

/-- An icon that `IF` fits into a part of a rectangle: its name in the resources and how it is painted. -/
def iconContent? (place : Place) (icon : Object) (fit : Dictionary) (whole : Rectangle) (border : Rat) : Option (Dictionary × ByteArray) := do
  let entries := (place.follow icon).entries
  let box ← (Gen.FormXObject.get place entries Gen.FormXObject.BBox).bind place.rectangle?
  let matrix ← (Gen.FormXObject.get place entries Gen.FormXObject.Matrix).bind place.matrix?
  let m := iconMatrix place fit (← Annotation.turned box matrix) whole border
  return ([("XObject", .dictionary [("Icon", icon)])],
    s!"q {decimal m.a} 0 0 {decimal m.d} {decimal m.e} {decimal m.f} cm /Icon Do Q\n".toUTF8)

/-- What a screen looks like that has no appearance: the icon `I` of its `MK`, which its appearance is made of (table 190: 0x509e09f7,
0x53cd3615). What a viewer draws then is its own, and both browsers' viewers draw nothing (`docs/open-points.md`). -/
def Annotation.screenLook? (annotation : Annotation) (place : Place) : Option (Dictionary × ByteArray) := do
  let own := (((place.find? annotation.entries "MK").map place.follow).map Object.entries).getD []
  let get := Gen.AppearanceCharacteristics.get place own
  let icon ← place.find? own "I"
  let (_, _, turns) := widgetFrame place annotation.entries
  let (width, height) := if turns % 2 = 1 then (annotation.area.height, annotation.area.width) else (annotation.area.width, annotation.area.height)
  let fit := ((get Gen.AppearanceCharacteristics.IF).map Object.entries).getD []
  let (resources, content) ← iconContent? place icon fit ⟨0, 0, width, height⟩ 0
  return madeForm resources width height turns content

/-- What a widget says that has no appearance, or whose appearance is to be made anew, on top of its background and its border: a form for
its rectangle, or nothing where there is nothing to say. `touch` is what a user does with it. The text of a button stands in its middle, and
that of a check box or a radio button is seen while it is on (`docs/open-points.md`). -/
def Field.madeLook? (field : Field) (context : Context) (form : Form) (annotation : Annotation) (touch : Annotation.Touch := .normal)
    (shown : Option String := none) : Except Stop (Option (Dictionary × ByteArray)) := do
  let place := context.place
  let limits := context.limits
  let widget := annotation.entries
  let appearance ← field.textAppearance place widget limits
  let resources := withFont place (form.resources place) appearance.font
  let (_, _, turns) := widgetFrame place widget
  let area := annotation.area
  let (width, height) := if turns % 2 = 1 then (area.height, area.width) else (area.width, area.height)
  let border := (annotation.border place).width
  let padding := 2 * border
  if field.type place != "Btn" then
    let some setting ← field.setting? place limits shown | return none
    return some (madeForm resources width height turns (← setting.content context resources appearance width height padding))
  let look := field.buttonLook place widget touch
  let isPush := field.has place "Pushbutton"
  let caption := if isPush || field.stateOf place widget != "Off" then look.caption.filter (· != "") else none
  let icon := if isPush then look.icon else none
  if caption.isNone && icon.isNone then return none
  let beside := [CaptionPlace.right, .left].contains look.captionPlace
  let (own, icons) := look.parts width height (if beside then width / 2 else width) (if beside then height else height / 3)
  let text ← match caption with
    | none => pure .empty
    | some caption =>
      let content ← (Setting.line caption).content context resources { appearance with quadding := 1 } own.width own.height
        (min padding (own.height / 4))
      pure (s!"q 1 0 0 1 {decimal own.left} {decimal own.bottom} cm\n".toUTF8 ++ content ++ "Q\n".toUTF8)
  let (resources, content) := match icon.bind (iconContent? place · look.fit icons border) with
    | some (own, painted) => (withResources place own resources, painted ++ text)
    | none => (resources, text)
  return some (madeForm resources width height turns content)

/-! ## An appearance that is there (0xe8c24332) -/

/-- Where the text of a field stands in the content of an appearance: from the operands of the first `BMC` with the tag `Tx` to behind the
`EMC` that closes it. -/
def markedText? (place : Place) (bytes : ByteArray) (limits : Limits) : (fuel pos : Nat) → (open' : Option (Nat × Nat))
    → Except Stop (Option (Nat × Nat))
  | 0, pos, _ => .error (.wrong ⟨pos, .object⟩)
  | fuel + 1, pos, open' => do
    let ((operands, ending), next) ← objectsAt bytes pos false limits.depth
    match ending with
    | .dataEnd => return none
    | .word "BI" =>
      -- The data of an image can have anything in them.
      let ((objects, _), next) ← objectsAt bytes next false limits.depth
      let entries := Image.inlineEntries ((Machine.inlineDictionary objects).getD []) []
      let (_, next) ← Machine.inlineData bytes next entries (Machine.plainSize place entries)
      markedText? place bytes limits fuel next open'
    | .word operator => match operator, open' with
      | "BMC", none | "BDC", none =>
        let start := skipWhite bytes bytes.size pos
        markedText? place bytes limits fuel next (if operands.head? == some (.name "Tx") then some (start, 0) else none)
      | "BMC", some (start, depth) | "BDC", some (start, depth) => markedText? place bytes limits fuel next (some (start, depth + 1))
      | "EMC", some (start, 0) => return some (start, next)
      | "EMC", some (start, depth + 1) => markedText? place bytes limits fuel next (some (start, depth))
      | _, _ => markedText? place bytes limits fuel next open'

/-- The document with the looks of some fields of its form made anew after their values have changed (0x023a523b, 0x730fe2c8, 0x7fde5e8f,
0xe8c24332): in the appearance that a widget has, the text and the resources that it needs, and for one without any the whole form. The
buttons have their states already, and those of them that look as their values say keep their appearances. `shown` is a text in place of their
values (`Session.shows`). -/
def File.withLooks (file : File) (context : Context) (form : Form) (isChanged : Field → Bool) (shown : Option String := none) : Except Stop File := do
  form.fields.foldlM (init := file) fun file field => do
    if !isChanged field || field.type file.place == "Btn" then return file
    field.widgets.foldlM (init := file) fun file (identifier, widget) => do
      let place := file.place
      let some identifier := identifier | return file
      let some area := (place.find? widget "Rect").bind place.rectangle? | return file
      let annotation : Annotation := { identifier, type := "Widget", entries := widget, area }
      let made ← field.madeLook? { context with place, fonts := {} } form annotation .normal shown
      let ofText := ((made.bind (·.1.lookup "Resources")).map Object.entries).getD (form.resources place)
      let own := (((place.find? widget "AP").map place.follow).map Object.entries).getD []
      let look : Option (Dictionary × ByteArray) ← match annotation.appearance? place .normal with
        | some (entries, data) => do
          let before ← decoded place entries data context.limits
          let text := (made.map (·.2)).getD .empty
          let content := replaceText before (← markedText? place before context.limits (before.size + 1) 0 none) text
          let resources := (((place.find? entries "Resources").map place.follow).map Object.entries).getD []
          let entries := entries.filter fun (key, _) => !["Filter", "DecodeParms", "Length", "Resources", "F", "FFilter"].contains key
          pure (some (entries ++ [("Resources", .dictionary (withResources place resources ofText)),
            ("Length", .integer content.size)], content))
        | none => pure made
      match look with
      | none => return file.withEntries identifier (widget.filter (·.1 != "AP"))
      | some (entries, data) =>
        let number := file.firstFree
        let file := file.withObjects [(number, .stream entries data)]
        let looks := ("N", Object.reference number 0) :: own.filter (·.1 != "N")
        return file.withEntries identifier (("AP", .dictionary looks) :: widget.filter (·.1 != "AP"))

/-! ## All that an annotation shows -/

/-- The medium that a page is printed on, for a watermark of a fixed size (12.5.6.22): how large it is, and where the page is on it. -/
structure Paper where
  width : Rat
  height : Rat
  /-- From the space of the page to the medium, whose origin is its lower left corner. -/
  toPaper : Transform

/-- What an annotation is painted with, beside the context of its page. -/
structure Canvas where
  form : Option Form
  /-- How many quarters the page is turned, and by how much it is larger, for what stays as it is (12.5.3). -/
  quarters : Nat
  zoom : Rat
  isPrinting : Bool
  paper : Paper

/-- The marks of an annotation: those of its appearance, or what is made for one that has none, and for a widget also where the form says
that all are to be made anew (table 224, 0x57886bfe). -/
def Annotation.allMarks (annotation : Annotation) (context : Context) (state : GraphicsState) (canvas : Canvas) (budget : Nat)
    : Except Stop (List Mark × Nat) := do
  let place := context.place
  let isWidget := annotation.type == "Widget"
  let isAnew := isWidget && canvas.form.any (·.needsAppearances place)
  let appearance := annotation.appearance? place .normal
  let isOn ← Machine.isVisible context (place.find? annotation.entries "OC")
  if !annotation.isShown place canvas.isPrinting appearance.isSome isOn context.profile then return ([], budget)
  -- 12.5.6.22: a watermark of a fixed size has its place on the medium, and not on the page.
  let fixed := if annotation.type == "Watermark" then
      annotation.fixedArea? place canvas.paper.width canvas.paper.height canvas.paper.toPaper else none
  let (between, area) := fixed.getD (annotation.unscaled place canvas.quarters canvas.zoom, annotation.area)
  let field := if isWidget then canvas.form.bind fun form => form.fields.find? fun field =>
    field.widgets.any fun (identifier, _) => identifier.isSome && identifier = annotation.identifier else none
  -- Chromium's viewer paints a widget only as a part of its field.
  if isWidget && field.isNone && context.profile = .chromium then return ([], budget)
  -- A signature says nothing by itself (12.7.5.5).
  let isMade := isAnew && field.any (·.type place != "Sig")
  match appearance with
  | some form => if !isMade then return ← Annotation.marks context state between form area budget
  | none => pure ()
  let frame := annotation.drawnMarks place (state.concatenated between) context.profile
  match canvas.form, field, annotation.type with
  | some form, some field, "Widget" => match ← field.madeLook? context form annotation with
    | some made =>
      let (own, left) ← Annotation.marks context state between made area budget
      return (frame ++ own, left)
    | none => return (frame, budget)
  | form, _, "FreeText" =>
    let some (appearance, text, inner) ← annotation.freeText? place context.limits | return (frame, budget)
    if text == "" then return (frame, budget)
    let resources := withFont place ((form.map (·.resources place)).getD []) appearance.font
    let padding := 2 * (annotation.border place).width
    let content ← (Setting.lines text).content context resources appearance inner.width inner.height padding
    let (own, left) ← Annotation.marks context state between (madeForm resources inner.width inner.height 0 content) inner budget
    return (frame ++ own, left)
  | _, _, "Screen" => match annotation.screenLook? place, context.profile with
    | some made, .standard => Annotation.marks context state between made area budget
    | _, _ => return ([], budget)
  | _, _, _ => return (frame, budget)

end Pdf
