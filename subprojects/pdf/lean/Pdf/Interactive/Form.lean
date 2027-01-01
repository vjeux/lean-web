import Pdf.Interactive.Action
import Pdf.Write
/-!
# Forms (ISO 32000-2, 12.7.1 to 12.7.7)

A form has fields, which users fill in, and each field lies on pages as widget annotations. What a field says is not always in the file as
an appearance, and then one is made from it.

Told to whoever writes files: 12.7.2, 0x03dc497c; 12.7.3, 0xb63dbab5; 12.7.4.1, 0x7d3bb009; 12.7.4.2: 0x0bacb3be, 0x2bf3ac0a, 0x1fd2b1d2;
12.7.4.3: 0xa313bd87, 0x857be407, 0xec7b3069; 12.7.5.2.2, 0xeca43897; 12.7.5.2.3, 0x503bbe16; 12.7.5.5: 0x29d36359, 0x902b3d3b, 0x9819b246,
0x4bcbc6e6; 12.7.6.2, 0x0d41b99e; 12.7.6.3, 0x7d3bb009; tables 224 and 226: 0x46d7f51a, 0x9143e9cb.
-/

namespace Pdf

open Raster (Transform)

/-- A field with its widgets (0x0a3505b0, 0xbf883584, 0x74c7770f): one that has fields below it only gives them what they lack, and is not
here itself (table 226: 0x9257012d, 0x1448e1d3). -/
structure Field where
  identifier : Option (Nat × Nat)
  /-- The names from the root on with periods between them (12.7.4.2, 0xa9f96b68). -/
  name : String
  entries : Dictionary
  /-- The fields above it, the nearest first, and then the form, whose `DA` and `Q` are for all. -/
  above : List Dictionary
  /-- Its annotations, each with its object. -/
  widgets : List (Option (Nat × Nat) × Dictionary)

namespace Field

def place (field : Field) (place : Place) : Place := { place with above := some field.above }

def get (field : Field) (place : Place) (table : Table) (entry : Entry) : Option Object := table.get (field.place place) field.entries entry

/-- `Btn`, `Tx`, `Ch` or `Sig` (12.7.5.3, 0x41cc5309; 12.7.5.4, 0x9ee03863; 12.7.5.5, 0xd9bdba17). -/
def type (field : Field) (place : Place) : String := nameIn (field.get place Gen.Field Gen.Field.FT)

/-- The flags that a field can have: those of table 227, and those of its type. -/
def flags (field : Field) (place : Place) : List Flag := Gen.fieldFlags ++ match field.type place with
  | "Btn" => Gen.buttonFieldFlags
  | "Tx" => Gen.textFieldFlags
  | "Ch" => Gen.choiceFieldFlags
  | _ => []

/-- Whether one of its flags is set, by its name in tables 227, 229, 231 and 233 (12.7.5.2.1: 0x4859bbe6, 0xc77811bf; 12.7.5.3,
0x7a2a7056). What they mean is for whoever shows the field: 1 and 2 (0x80a8e0b7, 0x42404009, 0x1f2bc26d), 3 (0x9bbf4c74), 13 to 26 for text
(0x20cf32a8, 0x8fafede7, 0xc187ce82, 0xb0eeaa15, 0x61f79a8a, 0x8183e0de, 0x4d6a19bf, 0x03739d5f), 18 to 27 for a choice (0xe12332d7,
0x9cd36d2b, 0x7c533e8d, 0x0c96e971), and 15 for a radio button (0x5cd44884). -/
def has (field : Field) (place : Place) (name : String) : Bool :=
  ((field.get place Gen.Field Gen.Field.Ff).bind Object.flags?).any (Flag.isSet (field.flags place) name)

/-- Whether the widgets of a field answer a user, who can't change its value otherwise either (table 227, `ReadOnly`: 0x80a8e0b7,
0x42404009). In Firefox's viewer a push button does its action all the same. -/
def canInteract (field : Field) (place : Place) (profile : Profile) : Bool :=
  !field.has place "ReadOnly" || profile = .firefox && field.type place == "Btn" && field.has place "Pushbutton"

/-- Whether another field is this one: it has the same name, or it is the same object among those without a name. -/
def isSame (a b : Field) : Bool := a.name == b.name && (a.name != "" || a.identifier == b.identifier)

/-- What is around a widget of a field, for the tables about it: whether that is a button, a push button, or a choice. -/
def around (field : Field) (place : Place) : Place :=
  let isButton := field.type place == "Btn"
  let isPush := isButton && field.has place "Pushbutton"
  let isChoice := field.type place == "Ch"
  { field.place place with isSo := fun
    | .isButtonField => some isButton
    | .isPushButton => some isPush
    | .isChoiceField => some isChoice
    | fact => place.isSo fact }

def value? (field : Field) (place : Place) : Option Object := field.get place Gen.Field Gen.Field.V

/-- What is said to people in place of its name (table 226, 0x74eee228). -/
def shownName (field : Field) (place : Place) : String := (textOf? (field.get place Gen.Field Gen.Field.TU)).getD field.name
/-- What it is called when its value leaves the document (table 226, 0xa06f1d4e). -/
def mappingName (field : Field) (place : Place) : String := (textOf? (field.get place Gen.Field Gen.Field.TM)).getD field.name

/-- The fields at and below some objects of the tree (12.7.2), each with the dictionaries above it. What has no `T` of its own is no field but
a widget (12.7.4.2, 0x092dbcac): below a field it is one of that field, and at the top of the tree it is nobody's. For Firefox's viewer it is a
field there as well. -/
def readFrom (place : Place) (limits : Limits) (above : List Dictionary) (objects : List Object) (profile : Profile) :
    Except Stop (List Field) := do
  let step (around : String × List Dictionary) (object : Object) : Except Stop (Step (String × List Dictionary) (List Field)) := .ok <|
    let (name, above) := around
    let entries := (place.follow object).entries
    if (place.find? entries "T").isNone && profile != .firefox then .nothing else
    let own := (textOf? ((place.find? entries "T").map place.follow)).getD ""
    let full := if name == "" then own else if own == "" then name else name ++ "." ++ own
    let kids := match (place.find? entries "Kids").map place.follow with | some (.array kids) => kids | _ => []
    let isField (kid : Object) : Bool := (place.find? (place.follow kid).entries "T").isSome
    let fields := kids.filter isField
    let widgets := (kids.filter (!isField ·)).map fun kid => (place.identifier? kid, (place.follow kid).entries)
    let isWidget := nameIn ((place.find? entries "Subtype").map place.follow) == "Widget"
    if fields.isEmpty then
      .single [{ identifier := place.identifier? object, name := full, entries, above
                 widgets := if isWidget then [(place.identifier? object, entries)] else widgets }]
    else .around (fields.map ((full, entries :: above), ·)) List.flatten
  return (← place.nested limits "fields of a form" .copied step (objects.map (("", above), ·))).flatten

end Field

/-- The form of a document (12.7.3, 0xe0aab791; table 224), and all of its fields. -/
structure Form where
  entries : Dictionary
  fields : List Field

/-- Resources for the text of fields (table 224: 0x855a21e0, 0xa26b88ba). -/
def Form.resources (form : Form) (place : Place) : Dictionary :=
  ((Gen.InteractiveForm.get place form.entries Gen.InteractiveForm.DR).map Object.entries).getD []

/-- Whether the appearances of all fields are to be made anew, whatever the file has of them (table 224, 0x57886bfe). -/
def Form.needsAppearances (form : Form) (place : Place) : Bool :=
  Gen.InteractiveForm.get place form.entries Gen.InteractiveForm.NeedAppearances == some (.boolean true)

/-- What `SigFlags` says of the document (12.7.3: 0xecafb8cf, 0x06f4b40e; table 225): that it has a field for a signature (0x704d0c37), and
that whoever saves it only appends to it, since a signature could be lost otherwise (0x88d158cc). -/
def Form.signatures (form : Form) (place : Place) : Bool × Bool :=
  let bits := ((Gen.InteractiveForm.get place form.entries Gen.InteractiveForm.SigFlags).bind Object.flags?).getD 0
  (Flag.isSet Gen.signatureFlags "SignaturesExist" bits, Flag.isSet Gen.signatureFlags "AppendOnly" bits)

/-- The form of a document, or none where it has no field. A widget on a page can belong to a field that the form doesn't list. Nothing says what
that is, and both viewers take it for a field like any other (`docs/open-points.md`): so it is one for whoever asks with that page. -/
def File.form? (file : File) (limits : Limits := {}) (profile : Profile := .standard) (page : Option Page := none) :
    Except Stop (Option Form) := do
  let place := file.place
  let form := Gen.Catalog.get place file.catalog Gen.Catalog.AcroForm
  let entries := (form.map Object.entries).getD []
  let roots := match Gen.InteractiveForm.get place entries Gen.InteractiveForm.Fields with | some (.array items) => items | _ => []
  -- `DA` and `Q` of the form hold for all fields, and nothing else of it does.
  let own := entries.filter fun (key, _) => key == "DA" || key == "Q"
  let listed := roots.filterMap place.identifier?
  let others := (← ((page.map (·.annotations file)).getD []).filterMapM fun annotation => do
    if annotation.type != "Widget" then return none
    let some (number, generation) := annotation.identifier | return none
    let top := (← place.chain (fun _ => some "Parent") (some (.reference number generation))).getLast?
    return (top.bind place.identifier?).filter (!listed.contains ·)).eraseDups.map fun (number, generation) => Object.reference number generation
  let fields ← Field.readFrom place limits [own] (roots ++ others) profile
  return if form.isNone && fields.isEmpty then none else some { entries, fields }

namespace Form

def field? (form : Form) (name : String) : Option Field := form.fields.find? (·.name == name)

/-- The fields that a list means (12.7.6.2: 0x6cb05666, 0xc72272ec, 0x1f7df55d): by an object or by a name, each with all that are below it;
all where there is no list, and with the flag all others. Tables 239 to 242: 0x73e509e2, 0x081263cd, 0x465a063c, 0x4dab390d, 0xe97026f0,
0xeceac3db. In Chromium's viewer a name means only the first field at or below it, and an object none; a list in which nothing is a field is none. -/
def chosen (form : Form) (place : Place) (list : Option Object) (isExcluding : Bool) (profile : Profile := .standard) : List Field :=
  match list with
  | some (.array items) =>
    let isMeant (item : Object) (field : Field) : Bool := match place.follow item with
      | .string name => let name := textOf name; field.name == name || field.name.startsWith (name ++ ".")
      | .dictionary entries => profile != .chromium && ((field.identifier.isSome && place.identifier? item = field.identifier) || field.above.contains entries)
      | _ => false
    if profile = .chromium then
      let listed := items.filterMap fun item => form.fields.find? (isMeant item)
      if listed.isEmpty then form.fields else form.fields.filter fun field => listed.any (·.isSame field) != isExcluding
    else form.fields.filter fun field => items.any (isMeant · field) != isExcluding
  | _ => form.fields

end Form

/-! ## Values -/

namespace Field

/-- The text of a text field or of a choice (12.7.5.3, 0x416f6a4c). -/
def text? (field : Field) (place : Place) (limits : Limits := {}) : Except Stop (Option String) :=
  Action.longText? place (field.value? place) limits

/-- How many characters its text has at most (table 232, 0x9bc49ec5). By the text it can be 0, and then both viewers take any number of them, so
that is no limit (`docs/spec-issues/pdf-no-characters-at-most.md`). -/
def mostCharacters? (field : Field) (place : Place) : Option Nat :=
  ((field.get place Gen.TextField Gen.TextField.MaxLen).bind Object.natural?).filter (0 < ·)

/-- How many cells of the same width the text of a field is laid out in, one for each character (table 231: 0x8183e0de, 0xcee70f51): only
where it says how many characters it has at most, and is neither of several lines, nor a password, nor the name of a file. -/
def cells? (field : Field) (place : Place) : Option Nat :=
  if field.type place == "Tx" && field.has place "Comb" && !["Multiline", "Password", "FileSelect"].any (field.has place) then
    field.mostCharacters? place else none

/-- The options of a choice: what is shown of each, and what it is outside of the document (12.7.5.4: 0x4a4f1610, 0x092830e1; table 234:
0xb53a8b3b, 0x4226cac3, 0xa6566405). -/
def options (field : Field) (place : Place) : List (String × String) := match field.get place Gen.ChoiceField Gen.ChoiceField.Opt with
  | some (.array items) => items.filterMap fun item => match place.follow item with
    | .string text => some (textOf text, textOf text)
    | .array [value, text] => match place.follow value, place.follow text with
      | .string value, .string text => some (textOf text, textOf value)
      | _, _ => none
    | _ => none
  | _ => []

/-- Which options are chosen, by their places (table 234: 0x3c852db5, 0x12a085d3): `V` has them, and `I` tells apart those that are called
the same where it does not say something else. -/
def selected (field : Field) (place : Place) : List Nat :=
  let values : List String := match field.value? place with
    | some (.string text) => [textOf text]
    | some (.array items) => items.filterMap fun item => textOf? (some (place.follow item))
    | _ => []
  let options := field.options place
  let isIt (i : Nat) (value : String) : Bool := (options[i]?).any fun (shown, outside) => shown == value || outside == value
  let named := match field.get place Gen.ChoiceField Gen.ChoiceField.I with
    | some (.array items) => (items.mapM fun item => (place.follow item).natural?).getD []
    | _ => []
  if !named.isEmpty && named.length = values.length && named.all (fun i => values.any (isIt i)) then named
  else values.filterMap fun value => (List.range options.length).find? (isIt · value)

/-- The value of a choice field after a user has chosen some of its options (12.7.5.4: 0x7b0873a1, 0x1f9700de), by their places: one of them
unless the field takes more (table 233, `MultiSelect`, 0x271126be), and no value at all where none is chosen (0xe58fe2e1). `I` has the places,
so that options with the same text are told apart (table 234, 0x12a085d3). -/
def chosen (field : Field) (place : Place) (which : List Nat) : Dictionary :=
  let options := field.options place
  let which := (which.filter (· < options.length)).eraseDups.mergeSort
  let which := if field.has place "MultiSelect" then which else which.take 1
  let texts := which.filterMap fun i => (options[i]?).map fun (shown, _) => Write.text shown
  let value : List (String × Object) := match texts with
    | [] => []
    | [text] => [("V", text)]
    | texts => [("V", .array texts)]
  value ++ if which.isEmpty then [] else [("I", .array (which.map fun (i : Nat) => .integer i))]

/-- Whether a user can type a text into a field: into one for text, and into a combo box with a place for it (table 233, `Edit`: 0x0c04c7ae,
0xa8cf83a7; 12.7.5.4, 0x74d2dc36). -/
def takesText (field : Field) (place : Place) : Bool :=
  field.type place == "Tx" || field.type place == "Ch" && field.has place "Combo" && field.has place "Edit"

/-- What is left of a text that a user has typed: a field of one line has no line ends (table 231, `Multiline`, 0x20cf32a8), and no field has
more characters than it says (table 232, 0x9bc49ec5). -/
def typed (field : Field) (place : Place) (text : String) : String :=
  let all := text.toList
  let all := if field.type place == "Tx" && !field.has place "Multiline" then all.filter fun c => c != '\n' && c != '\r' else all
  .ofList (match field.mostCharacters? place with | some most => all.take most | none => all)

/-! ### Buttons (12.7.5.2) -/

/-- The name of the state in which a widget is on: that of its normal appearances which is not `Off` (12.7.5.2.3 and 12.7.5.2.4: 0x47e7aaa7,
0xe4a1ee66). -/
def onState? (place : Place) (widget : Dictionary) : Option String := do
  let all := (← Gen.Annotation.get place widget Gen.Annotation.AP).entries
  let .dictionary states ← Gen.Appearance.get place all Gen.Appearance.N | none
  (states.map (·.1)).find? (· != "Off")

/-- The state of a widget: `AS`, and otherwise `V` of the field (0x7e18d417, 0x2a82fa3a, 0xac113172). -/
def stateOf (field : Field) (place : Place) (widget : Dictionary) : String :=
  match (place.find? widget "AS").map place.follow with
  | some (.name name) => name
  | _ => nameIn (field.value? place) "Off"

/-- What a check box or a radio button is outside of the document when it is on (table 230, 0x07ae2ceb; 12.7.5.2.3, 0xa5090bbf). -/
def exportValue (field : Field) (place : Place) : String :=
  let state := nameIn (field.value? place) "Off"
  match field.get place Gen.CheckBoxRadioButtonField Gen.CheckBoxRadioButtonField.Opt with
  | some (.array names) => match (field.widgets.findIdx? fun (_, widget) => onState? place widget == some state).bind (names[·]?) with
    | some name => (textOf? (some (place.follow name))).getD state
    | none => state
  | _ => state

/-- The value of a field for text with a style of its own, and the style that holds where it says nothing (table 228: 0x8cc9acf5,
0x51495324; table 231, 0x03739d5f): XHTML by the specification of XFA 3.3, which nobody reads here (0x2b943236). The text of `V` is the same
without any style. -/
def richValue? (field : Field) (place : Place) (limits : Limits := {}) : Except Stop (Option (String × String)) := do
  if !field.has place "RichText" then return none
  let some text ← Action.longText? place (field.get place Gen.VariableTextField Gen.VariableTextField.RV) limits | return none
  return some (text, (textOf? (field.get place Gen.VariableTextField Gen.VariableTextField.DS)).getD "")

/-- The states of all widgets of a field after a click on one of them, and the value that the field has then. A push button keeps none. A
check box is the other one, with all that have the same name (0xdf544764); a radio button turns the others off (0x5dc94ac5), but for those
with its name where `RadiosInUnison` is set, and stays on if one of them has to be (0x52eb9a6a). That none of them is turned off but by
another one (0x7022a6cb) is said of all of them, and what the flag says (0xe55eb5ba) comes after it. -/
def clicked (field : Field) (place : Place) (which : Nat) : List String × String :=
  let states := field.widgets.map fun (_, widget) => field.stateOf place widget
  let names := field.widgets.map fun (_, widget) => (onState? place widget).getD "Yes"
  let before := nameIn (field.value? place) "Off"
  let isOn := (states[which]?.getD "Off") != "Off"
  let name := names[which]?.getD "Yes"
  let isRadio := field.has place "Radio"
  if field.has place "Pushbutton" then (states, before)
  else if isOn && isRadio && field.has place "NoToggleToOff" then (states, before)
  else
    let next := if isOn then "Off" else name
    let states := names.mapIdx fun i own =>
      let isSame := own == name && (!isRadio || field.has place "RadiosInUnison")
      if i = which || isSame then next else if isRadio then "Off" else if next == "Off" then states[i]?.getD "Off" else "Off"
    (states, next)

end Field

/-! ## The appearance of text (12.7.4.3) -/

/-- What the string `DA` sets: its operators, the font by its name, and the size, where 0 asks for one that fits
(0x82c0cee4). -/
structure TextAppearance where
  operators : ByteArray
  font : String
  size : Rat
  /-- `Tm` of the string, if it has one (0xef8e75c7). -/
  matrix : Option Transform := none
  /-- `Q`: at the left, in the middle, or at the right (table 228, 0x64502e29). -/
  quadding : Nat := 0

namespace TextAppearance

/-- The operators of a string one by one. -/
def operatorsOf (bytes : ByteArray) (limits : Limits) : (fuel pos : Nat) → Except Stop (List (List Object × String))
  | 0, pos => .error (.wrong ⟨pos, .object⟩)
  | fuel + 1, pos => do
    let ((operands, ending), next) ← objectsAt bytes pos false limits.depth
    match ending with
    | .dataEnd => return []
    | .word operator => return (operands, operator) :: (← operatorsOf bytes limits fuel next)

def read (bytes : ByteArray) (quadding : Nat) (limits : Limits := {}) : Except Stop TextAppearance := do
  let all ← operatorsOf bytes limits (bytes.size + 1) 0
  let fontOf : List Object × String → Option (String × Rat)
    | ([.name font, size], "Tf") => size.number?.map (font, ·)
    | _ => none
  -- A string without `Tf` has Helvetica in a size that fits, as in both viewers (`docs/spec-issues/pdf-font-of-a-field.md`).
  let (font, size) := (all.reverse.findSome? fontOf).getD ("Helvetica", 0)
  let matrix := all.findSome? fun (operands, operator) => if operator == "Tm" then match operands.mapM Object.number? with
    | some [a, b, c, d, e, f] => some ⟨a, b, c, d, e, f⟩
    | _ => none else none
  return { operators := bytes, font, size, matrix, quadding }

end TextAppearance

/-- A number for a content stream, with four digits behind the point. -/
def decimal (x : Rat) : String :=
  let n := (x * 10000 + 1 / 2).floor
  let digits := toString (n.natAbs % 10000)
  (if n < 0 then "-" else "") ++ toString (n.natAbs / 10000) ++ "." ++ String.ofList (List.replicate (4 - digits.length) '0') ++ digits

/-- One line of text: the code of each of its characters with its width, and how wide it is together, at size 1. -/
structure TextLine where
  codes : List (ByteArray × Rat)
  width : Rat
  /-- It is one of the options that are chosen. -/
  isChosen : Bool := false
deriving Inhabited

/-- What of a field is written into its widget: the lines, and in how many cells its characters stand, one in each (`Field.cells?`). -/
structure FieldText where
  lines : List TextLine
  isMultiline : Bool := false
  cells : Option Nat := none

/-- A size that fits where `DA` has 0: the text is as wide or as high as its rectangle, and never larger than 12 (`docs/open-points.md`). -/
def FieldText.autoSize (text : FieldText) (width height leading : Rat) : Rat :=
  let widest := (text.lines.map (·.width)).foldl max 0
  let byHeight := height / (leading * max 1 (text.lines.length : Rat))
  let byWidth := if widest = 0 then byHeight else width / widest
  max 1 (min 12 (min byHeight byWidth))

/-- The content of a form for the text of a field (0x4be06282, 0xa71c69a9, 0x39646f8e; 12.7.5.3, 0x2b35b642): `/Tx BMC q BT`, the string
`DA`, and for each line its place and its characters. The box of the form is that of the widget with its corner at the origin, and its
resources those of the form (0x07eeab95). `leading` is the height of a line and `descent` how far letters go below it, both at size 1. How
an option looks that is chosen is a choice of ours. -/
def FieldText.content (text : FieldText) (appearance : TextAppearance) (width height leading descent padding : Rat) : ByteArray :=
  let size := if appearance.size = 0 then text.autoSize (width - 2 * padding) (height - 2 * padding) leading else appearance.size
  let hex (codes : List (ByteArray × Rat)) : String := "<" ++ String.join ((codes.flatMap (·.1.toList)).map fun c =>
    String.ofList [Nat.digitChar (c.toNat / 16), Nat.digitChar (c.toNat % 16)]) ++ ">"
  let at' (line : TextLine) : Rat := match appearance.quadding with
    | 1 => (width - line.width * size) / 2
    | 2 => width - padding - line.width * size
    | _ => padding
  -- One line is in the middle of its height, and several begin at the top.
  let first := if text.isMultiline then height - padding - (leading - descent) * size else (height - leading * size) / 2 + descent * size
  let matrix (x y : Rat) : String := match appearance.matrix with
    | some m => s!"{decimal m.a} {decimal m.b} {decimal m.c} {decimal m.d} {decimal x} {decimal y} Tm"
    | none => s!"1 0 0 1 {decimal x} {decimal y} Tm"
  let chosen := String.join (text.lines.mapIdx fun i line => if !line.isChosen then ""
    else s!"0.6 0.75 0.85 rg 0 {decimal (first - i * leading * size - descent * size)} {decimal width} {decimal (leading * size)} re f\n")
  let shown := match text.cells, text.lines with
    -- Each character is in the middle of its cell, and `Q` is for whole cells (`docs/open-points.md`).
    | some cells, line :: _ =>
      let cell := width / max 1 (cells : Rat)
      let free := cells - line.codes.length
      let before := match appearance.quadding with | 1 => free / 2 | 2 => free | _ => 0
      String.join (line.codes.mapIdx fun i (code, width) => s!"{matrix (cell * (before + i) + (cell - width * size) / 2) first} {hex [(code, width)]} Tj\n")
    | _, lines => String.join (lines.mapIdx fun i line => s!"{matrix (at' line) (first - i * leading * size)} {hex line.codes} Tj\n")
  let font : ByteArray := ⟨((Write.object? (.name appearance.font)).getD []).toArray⟩
  s!"/Tx BMC\nq\n{chosen}BT\n".toUTF8 ++ appearance.operators ++ "\n".toUTF8 ++ font
    ++ s!" {decimal size} Tf\n{shown}ET\nQ\nEMC\n".toUTF8

/-- A new text in a content stream that is there (0xe8c24332): what stands from `/Tx BMC` to its `EMC` is replaced, or it is put at the end
where there is none. The places come from whoever has read the stream. -/
def replaceText (before : ByteArray) (place : Option (Nat × Nat)) (content : ByteArray) : ByteArray := match place with
  | some (start, stop) => before.extract 0 start ++ content ++ before.extract stop before.size
  | none => before ++ "\n".toUTF8 ++ content

/-- Resources of a form together with those that its text needs (0x730fe2c8, 0x7fde5e8f): one that is there already stays. -/
def withResources (place : Place) (own fromForm : Dictionary) : Dictionary :=
  let kinds := (own.map (·.1) ++ fromForm.map (·.1)).eraseDups
  kinds.map fun kind =>
    let entries (all : Dictionary) := (((place.find? all kind).map place.follow).map Object.entries).getD []
    let (a, b) := (entries own, entries fromForm)
    if a.isEmpty && b.isEmpty then (kind, (own.lookup kind <|> fromForm.lookup kind).getD .null)
    else (kind, .dictionary (a ++ b.filter fun (name, _) => (a.lookup name).isNone))

/-! ## Icons of buttons (table 250) -/

/-- Where the icon of a button goes in its rectangle, for the size of its form (table 192, 0x0db03af5, 0xac145af2): whether it is made
larger or smaller, whether both ways alike, and where the space that is left is. Table 250: 0x40ef91c0, 0x7f3ac248, 0xd3728b90, 0x2886ff26,
0xe7217eb5, 0xe1097f55. The rectangle is what the border leaves, unless `FB` says that the border does not count (0x3b1c54e4). -/
def iconMatrix (place : Place) (fit : Dictionary) (box whole : Rectangle) (border : Rat) : Transform :=
  let get := Gen.IconFit.get place fit
  let area : Rectangle := if get Gen.IconFit.FB == some (.boolean true) then whole
    else ⟨whole.left + border, whole.bottom + border, whole.right - border, whole.top - border⟩
  let (sx, sy) := (if box.width = 0 then 1 else area.width / box.width, if box.height = 0 then 1 else area.height / box.height)
  let isLarger := area.width < box.width || area.height < box.height
  let scales := match nameIn (get Gen.IconFit.SW) "A" with
    | "N" => false
    | "B" => isLarger
    | "S" => !isLarger
    | _ => true
  let (sx, sy) := if !scales then (1, 1) else if nameIn (get Gen.IconFit.S) "P" == "A" then (sx, sy) else (min sx sy, min sx sy)
  let (ax, ay) := match (get Gen.IconFit.A).bind (Function.numbers? place) with | some [x, y] => (x, y) | _ => (1 / 2, 1 / 2)
  ⟨sx, 0, 0, sy, area.left + (area.width - sx * box.width) * ax - sx * box.left,
      area.bottom + (area.height - sy * box.height) * ay - sy * box.bottom⟩

/-- Where the caption of a push button is, seen from its icon (table 192: 0x91b166d2, 0xb9cc1efb, 0xed86891f, 0xe8faad66, 0xa405d858,
0xeabdf12b, 0xdc785c28, 0x6cf2e104): there is no icon, or no caption, or it is on one side of the icon or on the icon itself. -/
inductive CaptionPlace where
  | alone
  | iconOnly
  | below
  | above
  | right
  | left
  | over
deriving Repr, DecidableEq, Inhabited

/-- What a button shows. -/
structure ButtonLook where
  caption : Option String
  icon : Option Object
  captionPlace : CaptionPlace
  /-- How its icon fits, for all three of them. -/
  fit : Dictionary

/-- What a button shows for what a user does with it (tables 191 and 192: 0xc4028bca, 0x22e80585, 0x9a716a51, 0x8e067d0f, 0x7ff5801d,
0xda62cc1e, 0x30721944), from its `MK`. The caption `CA` is for every button, and all else of it for push buttons alone (0x51fed146). Of
caption and icon there is what `TP` has a place for, and without it that is the caption. -/
def Field.buttonLook (field : Field) (place : Place) (widget : Dictionary) (touch : Annotation.Touch) : ButtonLook :=
  let place := field.around place
  let own := (((place.find? widget "MK").map place.follow).map Object.entries).getD []
  let get := Gen.AppearanceCharacteristics.get place own
  let (caption, icon) := (textOf? (get Gen.AppearanceCharacteristics.CA), get Gen.AppearanceCharacteristics.I)
  let (caption, icon) := match touch with
    | .normal => (caption, icon)
    | .rollover => (textOf? (get Gen.AppearanceCharacteristics.RC) <|> caption, get Gen.AppearanceCharacteristics.RI <|> icon)
    | .down => (textOf? (get Gen.AppearanceCharacteristics.AC) <|> caption, get Gen.AppearanceCharacteristics.IX <|> icon)
  let captionPlace : CaptionPlace := match get Gen.AppearanceCharacteristics.TP with
    | some (.integer 1) => .iconOnly
    | some (.integer 2) => .below
    | some (.integer 3) => .above
    | some (.integer 4) => .right
    | some (.integer 5) => .left
    | some (.integer 6) => .over
    | _ => .alone
  { caption := if captionPlace = .iconOnly then none else caption, icon := if captionPlace = .alone then none else icon, captionPlace
    fit := ((get Gen.AppearanceCharacteristics.IF).map Object.entries).getD [] }

/-- The background and the border of a widget, and how it is turned (table 192: 0xbe59e1ce, 0x9b12a0c3, 0x30d32e1a): against the clock. -/
def widgetFrame (place : Place) (widget : Dictionary) : Option Color × Option Color × Nat :=
  let own := (((place.find? widget "MK").map place.follow).map Object.entries).getD []
  let get := Gen.AppearanceCharacteristics.get place own
  let turns := match get Gen.AppearanceCharacteristics.R with | some (.integer n) => ((n / 90) % 4).toNat | _ => 0
  (Annotation.color? place (get Gen.AppearanceCharacteristics.BG), Annotation.color? place (get Gen.AppearanceCharacteristics.BC), turns)

/-- What a widget or a link looks like while it is pressed (tables 176 and 191: 0x5c5ea588, 0x167a9588, 0x1398325d, 0x8f6777a4). -/
inductive Highlight where
  | nothing
  /-- Every component of its colors is `1 - x`, in all of it or only in its border. -/
  | inverted (isBorderOnly : Bool)
  /-- The appearance for `D`, or without one all that is there a little lower. -/
  | pushed (hasDown : Bool)
deriving Repr, DecidableEq

def highlightOf (place : Place) (annotation : Annotation) : Highlight :=
  match nameIn ((place.find? annotation.entries "H").map place.follow) "I" with
  | "N" => .nothing
  | "O" => .inverted true
  | "P" | "T" => .pushed (((annotation.get place Gen.Annotation.AP).map Object.entries).any fun all => (place.find? all "D").isSome)
  | _ => .inverted false

/-! ## Signature fields (12.7.5.5) -/

/-- Whether a signature is seen (0xaa9a5e81, 0x5f2454ab, 0x3df4ec42): not in a rectangle without a width and a height, and not with one of
two flags. What it looks like says nothing about whether it holds (0xa3f32917). -/
def isSignatureShown (place : Place) (annotation : Annotation) : Bool :=
  !(annotation.area.width = 0 && annotation.area.height = 0) && !annotation.has place .hidden && !annotation.has place .noView

/-- What a signature field asks for: the fields that it locks, and what its author wishes of a signer (12.7.5.5; table 235: 0x9c036cf7,
0xbe8fd690). -/
def Field.signing (field : Field) (place : Place) : Option Dictionary × Option Dictionary :=
  let get (entry : Entry) := (field.get place Gen.SignatureField entry).map Object.entries
  (get Gen.SignatureField.Lock, get Gen.SignatureField.SV)

/-- The fields that are locked when a signature is made (0x0be4716b; tables 235 and 236: 0xfcbc58bd, 0x6ad9a71d), and what may be changed in
the document from then on (0xa7033334, 0xa212ab98, 0xa253ed51, 0xf858dab0, 0x131c3db8): 1 nothing, 2 filling in and signing, 3 annotations
as well. A later one never allows more than one before it (0x0b4d7401). -/
def lockedBy (form : Form) (place : Place) (lock : Dictionary) (before : Option Nat) : List Field × Option Nat :=
  let get := Gen.SignatureFieldLock.get place lock
  let fields := match nameIn (get Gen.SignatureFieldLock.Action) with
    | "All" => form.fields
    | "Include" => form.chosen place (get Gen.SignatureFieldLock.Fields) false
    | "Exclude" => form.chosen place (get Gen.SignatureFieldLock.Fields) true
    | _ => []
  -- A number that is none of the three has no effect, as an entry that is not there has none (0x131c3db8).
  let permission := match ((get Gen.SignatureFieldLock.P).bind Object.natural?).filter fun n => 1 ≤ n && n ≤ 3, before with
    | some own, some before => some (min own before)
    | some own, none => some own
    | none, before => before
  (fields, permission)

/-! ## Actions of forms (12.7.6) -/

/-- What a submission sends to a URL (12.7.6.2, 0x9b4d5a91). Table 240: 0x87c5f935, 0xb4c92c60, 0x597b8008, 0xd150b21e, 0xc734c533,
0x3af845f5, 0xc02a159b, 0x12883815. -/
inductive SubmitFormat where
  /-- `x-www-form-urlencoded` of HTML, by `GET` or by `POST`. -/
  | html (isGet : Bool)
  | fdf
  | xfdf
  /-- The whole document (0xafdb0f68), by `GET` or by `POST`. -/
  | pdf (isGet : Bool)
deriving Repr, DecidableEq

/-- What a field sends. -/
inductive SubmittedValue where
  /-- Only its name (0xcbb315da). -/
  | none
  | text (text : String)
  /-- The state of a check box or a radio button, which is a name (12.7.5.2.3, 0x7e18d417). -/
  | state (name : String)
  /-- The contents of the file that its text names (12.7.5.3: 0xe4ddcf10, 0x6d2ce5ee, 0xa2e51a85, 0xd78ca6f2). -/
  | file (path : String)
  /-- What a push button looks like (0x87b127df). -/
  | appearance (states : Dictionary)

/-- What of the document goes with a submission in FDF, by the flags 7, 8, 11, 12 and 14 (table 240: 0x44374626, 0xe2f4d1f2, 0xf5a6b416,
0x630e1c4d, 0x34578b9b). -/
structure Accompaniment where
  hasUpdates : Bool := false
  hasAnnotations : Bool := false
  /-- Only those of the user. -/
  ofUserOnly : Bool := false
  hasFile : Bool := true
  /-- The file itself, and not only its name. -/
  embedsFile : Bool := false
deriving Repr, DecidableEq

structure Submission where
  file : Option FileSpecification
  format : SubmitFormat
  /-- Names and values (0x97492e09). -/
  values : List (String × SubmittedValue)
  /-- Where on the button the mouse was, down and to the right of its upper left corner (table 240, 5). -/
  coordinates : Option (Int × Int)
  charset : Option String
  accompaniment : Accompaniment
  /-- Values that are dates are written as 7.9.4 says (0x75087c60). Only a script knows which are. -/
  hasPlainDates : Bool

/-- The type of what is sent, which whoever sends it says of it: that of a PDF for the whole document (0x3af845f5; RFC 8118, §5 and §8),
that of FDF (12.7.8.1, 0xe6b4cb9e), and those of a form of HTML (0xb6227387), with a file among the values the other one (12.7.5.3,
0xa2e51a85). With `GET` such a form is a part of the URL, and nothing has a type. -/
def Submission.contentType? (submission : Submission) : Except Stop (Option String) := match submission.format with
  | .html true => .ok none
  | .html false =>
    .ok (some (if submission.values.any (·.2 matches .file _) then "multipart/form-data" else "application/x-www-form-urlencoded"))
  | .fdf => .ok (some "application/fdf")
  | .xfdf => .error (.unsupported "data of a form in XFDF (ISO 19444-1)")
  | .pdf _ => .ok (some mediaType)

/-- A bit of a flag word, by its number from 1 on (12.7.6.2: 0x429bd472, 0x60a1ae62; 12.7.6.3, 0x07830c17). -/
def flagBit (object : Option Object) (bit : Nat) : Bool := (object.bind Object.flags?).any (·.testBit (bit - 1))

/-- Whether a field has a value for Chromium's viewer when a form is sent: a text or a name of its own that isn't empty. -/
def Field.hasOwnText (field : Field) (place : Place) : Bool := match (place.find? field.entries "V").map place.follow with
  | some (.string bytes) => bytes.size != 0
  | some (.name name) => name != ""
  | none | some .null | some (.array _) | some (.dictionary _) | some (.stream ..) => false
  | some _ => true

/-- The fields that an action would send and that have to have a value then, but have none (table 227, `Required`, 0x1f2bc26d): while there are some
nothing is sent. Buttons have one always, their state or none at all. In Chromium's viewer a list and a check box need none, and a text that is empty is
none (`docs/disagreements.md`). -/
def Form.withoutValues (form : Form) (place : Place) (action : Dictionary) (profile : Profile := .standard) : List Field :=
  let get := Gen.SubmitFormAction.get place action
  let isExcluding := ((get Gen.SubmitFormAction.Flags).bind Object.flags?).any (Flag.isSet Gen.submitFormFlags "Include/Exclude")
  (form.chosen place (get Gen.SubmitFormAction.Fields) isExcluding profile).filter fun field =>
    let type := field.type place
    field.has place "Required" && !field.has place "NoExport" && if profile = .chromium
      then !(type == "Btn" && !field.has place "Radio" || type == "Ch" && !field.has place "Combo") && !field.hasOwnText place
      else type != "Btn" && (field.value? place).isNone

/-- What a submit-form action sends (12.7.6.2; tables 239 and 240). A field that is not to leave the document does not (0x7d7d3ebb). A push
button has no value, but in FDF the look of its widget, and only if the action says itself which fields it sends (0x906246b3). A field that
names a file sends nothing in XFDF (0xe8da4486). With the flag for the whole document no other one counts but that for `GET`
(0xc02a159b). Chromium's viewer always sends FDF by `POST`, with the names of fields without a value and without push buttons, and looks at no flag
but the first one (`docs/disagreements.md`). -/
def Form.submission (form : Form) (place : Place) (action : Dictionary) (click : Option (Rectangle × Raster.Point))
    (limits : Limits := {}) (profile : Profile := .standard) : Except Stop Submission := do
  let get := Gen.SubmitFormAction.get place action
  let has (name : String) : Bool := if profile = .chromium && name != "Include/Exclude" then name == "IncludeNoValueFields"
    else ((get Gen.SubmitFormAction.Flags).bind Object.flags?).any (Flag.isSet Gen.submitFormFlags name)
  let format : SubmitFormat := if has "SubmitPDF" then .pdf (has "GetMethod") else if has "XFDF" then .xfdf
    else if has "ExportFormat" then .html (has "GetMethod") else .fdf
  let list := get Gen.SubmitFormAction.Fields
  let fields := if format matches .pdf _ then []
    else (form.chosen place list (has "Include/Exclude") profile).filter fun field => !field.has place "NoExport"
      && (profile != .chromium || !(field.type place == "Btn" && field.has place "Pushbutton") && (!field.has place "Required" || field.hasOwnText place))
  let isFdf := format = .fdf
  let value (field : Field) : Except Stop (Option SubmittedValue) := match field.type place with
    | "Btn" => return if field.has place "Pushbutton" then (if !isFdf || list.isNone then none
        else (field.widgets.findSome? fun (_, widget) => (place.find? widget "AP").map place.follow).map fun own => .appearance own.entries)
      else match field.value? place with
        | none => if profile = .chromium then some (.state "Off") else none
        -- 12.7.5.2.3, 0xa5090bbf: with `Opt` it is one of its texts.
        | some value => if (place.find? field.entries "Opt").isSome then some (.text (field.exportValue place))
          else some (.state (nameIn (some value) "Off"))
    | "Ch" =>
      let options := field.options place
      return match field.selected place with
        | [] => (textOf? (field.value? place)).map .text
        | places => some (.text (",".intercalate (places.filterMap fun i => (options[i]?).map (·.2))))
    | "Tx" => return (← field.text? place limits).bind fun text =>
        if !field.has place "FileSelect" then some (.text text) else if format = .xfdf then none else some (.file text)
    | _ => return (← field.text? place limits).map .text
  let values ← fields.filterMapM fun field => do
    let isPushButton := field.type place == "Btn" && field.has place "Pushbutton"
    return match ← value field with
      | some value => some (field.name, value)
      | none => if has "IncludeNoValueFields" && !isPushButton then some (field.name, .none) else none
  return {
    file := (get Gen.SubmitFormAction.F).bind place.fileSpecification?, format, values
    charset := textOf? (get Gen.SubmitFormAction.CharSet), hasPlainDates := has "CanonicalFormat" && !(format matches .pdf _)
    accompaniment := if isFdf then {
        hasUpdates := has "IncludeAppendSaves", hasAnnotations := has "IncludeAnnotations", hasFile := !has "ExclFKey"
        ofUserOnly := has "IncludeAnnotations" && has "ExclNonUserAnnots", embedsFile := has "EmbedForm" && !has "ExclFKey" }
      else { hasFile := false }
    coordinates := match has "SubmitCoordinates" && format matches .html _, click with
      | true, some (area, p) => some ((p.x - area.left).floor, (area.top - p.y).floor)
      | _, _ => none }

/-- A field whose widgets are in the state that its value says (12.7.5.2.3, 0x2a82fa3a; 12.7.5.2.4, 0xc8e71b61): that of a check box or a
radio button is `AS`, which would count before the value (0xac113172). -/
def Field.settled (field : Field) (place : Place) : Field :=
  if field.type place != "Btn" || field.has place "Pushbutton" then field
  else
    let value := nameIn (field.value? place) "Off"
    { field with widgets := field.widgets.map fun (identifier, widget) =>
        let state := if Field.onState? place widget == some value then value else "Off"
        (identifier, ("AS", .name state) :: widget.filter (·.1 != "AS")) }

/-- A field after a reset-form action (12.7.6.3: 0x0d9ef5a2, 0x3de8a6a2): with its default value, or without any. A push button stays as it
is. -/
def Field.reset (field : Field) (place : Place) : Field :=
  if field.type place == "Btn" && field.has place "Pushbutton" then field
  else
    let entries := field.entries.filter (·.1 != "V")
    let next := match field.get place Gen.Field Gen.Field.DV with | some value => ("V", value) :: entries | none => entries
    { field with entries := next }.settled place

/-- The form after it (tables 241 and 242). -/
def Form.reset (form : Form) (place : Place) (action : Dictionary) : Form :=
  let get := Gen.ResetFormAction.get place action
  let isExcluding := ((get Gen.ResetFormAction.Flags).bind Object.flags?).any (Flag.isSet Gen.resetFormFlags "Include/Exclude")
  let chosen := (form.chosen place (get Gen.ResetFormAction.Fields) isExcluding).map (·.name)
  { form with fields := form.fields.map fun field => if chosen.contains field.name then field.reset place else field }

/-- The fields whose values are computed again when one changes, in their order (table 199, 0xd6f7be62), each with its script. -/
def Form.calculations (form : Form) (place : Place) : List (Field × Object) :=
  match Gen.InteractiveForm.get place form.entries Gen.InteractiveForm.CO with
  | some (.array items) => items.filterMap fun item => do
    let field ← form.fields.find? fun field => field.identifier.isSome && field.identifier = place.identifier? item
    return (field, ← Action.triggered? place field.entries .calculate)
  | _ => []

/-! ## Named pages (12.7.7) -/

/-- The pages of a document that have names (0xf757beb4), and those that are only there to be copied, which are in no tree of pages
(0xa4957f03, 0xa0295a51; table 31: 0xa3fc6493, 0xdf54efaa). -/
def File.namedPages (file : File) : Except Fault (List (ByteArray × Object) × List (ByteArray × Object)) := do
  return (← file.namesOf "Pages", ← file.namesOf "Templates")

end Pdf
