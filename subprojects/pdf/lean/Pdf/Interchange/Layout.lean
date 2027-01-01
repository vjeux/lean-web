import Pdf.Interchange.Structure

/-!
# How the parts of a document lie on a page (ISO 32000-2, 14.8.3, 14.8.4.8 and 14.8.5.4 to 14.8.5.8)

A program that makes something else of a document, or fits it to a small screen, lays its parts out again by their attributes. Lengths go
along the blocks and along the lines, whichever way these run.

Told to whoever writes files: 14.8.4.8.5: 0x935896af, 0x5e510083, 0xebacedb2; 14.8.4.8.6: 0x4710e6b2, 0x63d7700a; tables 366 to 374:
0x43bd5ba6, 0x50c8166e, 0x5a7fe09b, 0xe437ea6b, 0xad454c46, 0xd5104582, 0x40ca4b92, 0x36b42dc1, 0xf9c85a7e, 0xeb8e3125; tables 379 to 385:
0x3b055c6e, 0xcdc45fa8, 0x8ec9bb3a, 0x592d9607, 0xb87714ce, 0x4a72a5fb, 0x783a4a27; 14.8.5.4.7, 0xd9f1ddec; 14.8.5.5, 0x5dcd7d18.
-/

namespace Pdf

namespace Structure

/-! ## Directions (table 378) -/

inductive Direction where
  | right
  | left
  | down
  | up
deriving Repr, DecidableEq, Inhabited

/-- Where a line goes on, and where the next one is (0x08954fc0, 0xf5b0daa1). -/
def directionsOf : String → Direction × Direction
  | "RlTb" => (.left, .down)
  | "TbRl" => (.down, .left)
  | "TbLr" => (.down, .right)
  | "LrBt" => (.right, .up)
  | "RlBt" => (.left, .up)
  | "BtRl" => (.up, .left)
  | "BtLr" => (.up, .right)
  | _ => (.right, .down)

/-- A box in an area of the page: `b` behind its first edge along the blocks and `i` behind that along the lines. -/
def boxIn (mode : Direction × Direction) (area : Rectangle) (b i depth length : Rat) : Rectangle :=
  let span (direction : Direction) (first size : Rat) (r : Rectangle) : Rectangle := match direction with
    | .right => { r with left := area.left + first, right := area.left + first + size }
    | .left => { r with left := area.right - first - size, right := area.right - first }
    | .down => { r with top := area.top - first, bottom := area.top - first - size }
    | .up => { r with bottom := area.bottom + first, top := area.bottom + first + size }
  span mode.1 i length (span mode.2 b depth area)

/-- One value for each edge, in the order in which an array has them. -/
structure Edges (α : Type) where
  before : α
  after : α
  start : α
  stop : α
deriving Repr, DecidableEq, Inhabited

/-- Four values for four edges, or one for all of them (table 379, 0x7d02f5b1). -/
def Edges.read {α : Type} (place : Place) (one : Object → α) (default : α) (object : Option Object) (isOne : List Object → Bool :=
  fun _ => false) : Edges α := match object with
  | some (.array items) =>
    let all := items.map place.follow
    match all with
    | [a, b, c, d] => if isOne all then let x := one (.array items); ⟨x, x, x, x⟩ else ⟨one a, one b, one c, one d⟩
    | _ => let x := one (.array items); ⟨x, x, x, x⟩
  | some object => let x := one object; ⟨x, x, x, x⟩
  | none => ⟨default, default, default, default⟩

/-! ## The attributes of an element -/

/-- All attributes of a table for the layout that an element has, however it got them; those that it has not have the values of the table.
-/
def Tree.resolved (tree : Tree) (forFormat : List String) (above : List Element) (element : Element) (table : Table) : Dictionary :=
  table.entries.filterMap fun entry => match entry.key with
    | .name key => (tree.attribute? forFormat "Layout" key above element).map (key, ·)
    | _ => none

/-- How an element is to be laid out (14.8.5.4; tables 378 to 381). -/
structure Layout where
  /-- `Block`, `Inline`, `Before`, `Start` or `End`: one in a line that has another one than `Inline` is a block (0xf45c7a96). -/
  placement : String
  mode : Direction × Direction
  /-- Nothing is seen through (0xf07492ed). -/
  background : Option (List Rat)
  /-- `none` is the color of the text at the beginning (0x5827e00a), and `some none` an edge that is not drawn (0xdb3c094f; 0xab9e9ae3). -/
  borderColor : Edges (Option (Option (List Rat)))
  borderStyle : Edges String
  /-- 0 is no border (0x2228d792). -/
  borderWidth : Edges Rat
  /-- Above 0 the background is larger than the content, and below smaller (0xb15276eb). -/
  padding : Edges Rat
  color : Option (List Rat)
  spaceBefore : Rat
  spaceAfter : Rat
  startIndent : Rat
  endIndent : Rat
  textIndent : Rat
  textAlign : String
  /-- What encloses all that is seen of it (0x4060492d). -/
  box : Option Rectangle
  /-- Nothing is `Auto`: as large as the content (0x0459276b, 0x4ea6ce16). -/
  width : Option Rat
  height : Option Rat
  blockAlign : String
  inlineAlign : String
  baselineShift : Rat
  lineHeight : Rat ⊕ String
  textPosition : String
  /-- `None`, `Underline`, `Overline` or `LineThrough`, with a color and a thickness where they are said, and otherwise those of the text
  and of a stroke at the beginning (0xfdac7792, 0x5e52a195, 0x48ed4689). -/
  decoration : String × Option (List Rat) × Option Rat
  rubyAlign : String
  rubyPosition : String
  /-- Degrees, or nothing for what the characters are (0x0bf567ac). -/
  orientation : Option Int
  columns : Nat
  gaps : List Rat
  widths : List Rat

/-- The style of a border (table 378): `null` is an edge that is not drawn (0xdb3c094f). -/
def borderStyleOf : Object → String
  | .null => "None"
  | object => nameIn (some object)

/-- How thick a border is beside its style: one that has none, or is hidden, has no thickness, whatever `BorderThickness` says (table 378: 0x43b853e6,
0x0ab4b99b). -/
def thicknessOf (style : String) (width : Rat) : Rat := if style == "None" || style == "Hidden" then 0 else width

/-- What the attributes say of an element (14.8.5.4.3, 0xae8ddfd8), which is a block or not by its type and what it is in. Those that only a
cell or a picture has are not there for others (0x0fccbcd6, 0x1bd5500b, 0x26039739), and a cell's own come before those of its table
(0x68aab7e0, 0x788bb59e, 0x054d543e). Tables 378 and 380, 0x710959aa: colors are red, green and blue. -/
def Tree.layout (tree : Tree) (forFormat : List String) (above : List Element) (element : Element) : Layout :=
  let place := tree.place
  let type := (tree.role element).1
  let isBlock := levelOf type (above.map fun one => (tree.role one).1) != .inline
  let of (table : Table) : Entry → Option Object := table.get place (tree.resolved forFormat above element table)
  let (general, blocks, lines, columns) := (of Gen.LayoutAttributes, of Gen.BlockLayoutAttributes, of Gen.InlineLayoutAttributes,
      of Gen.ColumnAttributes)
  let number (object : Object) : Rat := object.number?.getD 0
  let color (object : Object) : Option (List Rat) := (Function.numbers? place object).map fun all => all.map ColorSpace.unit.clip
  let numbers (object : Option Object) : List Rat := match object with
    | some (.array items) => items.map fun item => number (place.follow item)
    | some object => [number object]
    | none => []
  let isCell := type == "TH" || type == "TD"
  let isSized := isCell || ["Figure", "Formula", "Form", "Table"].contains type

  let own (key : String) : Bool := (tree.attribute? forFormat "Layout" key above element).isSome
  let placement := match general Gen.LayoutAttributes.Placement with
    | some (.name name) => name
    | _ => if isBlock then "Block" else "Inline"
  let borderStyle : Edges String := if isCell && !own "BorderStyle" then
      .read place borderStyleOf "None" (blocks Gen.BlockLayoutAttributes.TBorderStyle)
    else .read place borderStyleOf "None" (general Gen.LayoutAttributes.BorderStyle)
  let thickness : Edges Rat := .read place number 0 (general Gen.LayoutAttributes.BorderThickness)
  { placement
    mode := directionsOf (nameIn (general Gen.LayoutAttributes.WritingMode))
    background := (general Gen.LayoutAttributes.BackgroundColor).bind color
    borderColor := match general Gen.LayoutAttributes.BorderColor with
      | none => ⟨none, none, none, none⟩
      | object => .read place (fun one => some (color one)) none object (fun all => all.all (·.number?.isSome))
    borderStyle
    borderWidth := ⟨thicknessOf borderStyle.before thickness.before, thicknessOf borderStyle.after thickness.after,
      thicknessOf borderStyle.start thickness.start, thicknessOf borderStyle.stop thickness.stop⟩
    padding := if isCell && !own "Padding" then .read place number 0 (blocks Gen.BlockLayoutAttributes.TPadding)
      else .read place number 0 (general Gen.LayoutAttributes.Padding)
    color := (general Gen.LayoutAttributes.Color).bind color, spaceBefore :=
      ((blocks Gen.BlockLayoutAttributes.SpaceBefore).map number).getD 0
    spaceAfter := ((blocks Gen.BlockLayoutAttributes.SpaceAfter).map number).getD 0
    startIndent := ((blocks Gen.BlockLayoutAttributes.StartIndent).map number).getD 0
    endIndent := ((blocks Gen.BlockLayoutAttributes.EndIndent).map number).getD 0
    -- 0x5479d922
    textIndent := if ["P", "H", "LI", "TH", "TD", "Title", "FENote"].contains type || (headingLevel? type).isSome then
      ((blocks Gen.BlockLayoutAttributes.TextIndent).map number).getD 0 else 0
    textAlign := nameIn (blocks Gen.BlockLayoutAttributes.TextAlign) "Start"
    box := (blocks Gen.BlockLayoutAttributes.BBox).bind place.rectangle?
    width := if isSized then (blocks Gen.BlockLayoutAttributes.Width).bind Object.number? else none
    height := if isSized then (blocks Gen.BlockLayoutAttributes.Height).bind Object.number? else none
    blockAlign := if isCell then nameIn (blocks Gen.BlockLayoutAttributes.BlockAlign) "Before" else "Before"
    inlineAlign := if isCell then nameIn (blocks Gen.BlockLayoutAttributes.InlineAlign) "Start" else "Start"
    -- For a picture it says where its last edge is beside the base line, and only for one that is in a line or floats at its side
    -- (14.8.5.4.6, 0xb12549cb).
    baselineShift := if ["Figure", "Form", "Formula"].contains type && !["Inline", "Start", "End"].contains placement then 0
      else ((lines Gen.InlineLayoutAttributes.BaselineShift).map number).getD 0
    lineHeight := match lines Gen.InlineLayoutAttributes.LineHeight with
      | some (.name name) => .inr name
      | some object => .inl (number object)
      | none => .inr "Normal"
    textPosition := nameIn (lines Gen.InlineLayoutAttributes.TextPosition) "Normal"
    decoration := (nameIn (lines Gen.InlineLayoutAttributes.TextDecorationType) "None",
        (lines Gen.InlineLayoutAttributes.TextDecorationColor).bind color,
            (lines Gen.InlineLayoutAttributes.TextDecorationThickness).map number)
    rubyAlign := nameIn (lines Gen.InlineLayoutAttributes.RubyAlign) "Distribute"
    rubyPosition := nameIn (lines Gen.InlineLayoutAttributes.RubyPosition) "Before"
    orientation := match lines Gen.InlineLayoutAttributes.GlyphOrientationVertical with | some (.integer n) => some n | _ => none
    columns := match columns Gen.ColumnAttributes.ColumnCount with | some (.integer n) => max 1 n.toNat | _ => 1
    gaps := numbers (columns Gen.ColumnAttributes.ColumnGap), widths := numbers (columns Gen.ColumnAttributes.ColumnWidths) }

/-! ## The layout model (14.8.3.3) -/

/-- Something that is laid out behind something else: how long it is in that direction, and how much has to be free around it. -/
structure Piece where
  size : Rat
  before : Rat := 0
  after : Rat := 0
deriving Repr, DecidableEq, Inhabited

/-- Where pieces begin that are put one behind the other into areas of a size (0x8748d7b8, 0x3a202887, 0x6cf214fc): what does not fit begins
the next area. Of two spaces between two of them the larger one counts, and there is none before the first and behind the last (table 379:
0xd1fa1db2, 0x6287a800, 0x8897cc76, 0xbe4ab3b1). Lines are filled the same way with what is in them, whether that is an element or not
(0x5d377d43, 0x4e60f3cc, 0x36f37acf, 0x8e3cd41f, 0xc1828ae4), and `used` is then the indent of the first one, which can be negative
(0x8021a03e). -/
def packed (size : Rat) : (pieces : List Piece) → (used : Rat) → (last : Option Rat) → (area : List Rat) → List (List Rat)
  | [], _, _, area => [area.reverse]
  | one :: rest, used, last, area =>
    let start := used + match last with | none => 0 | some after => max after one.before
    if area.isEmpty || start + one.size ≤ size then packed size rest (start + one.size) (some one.after) (start :: area)
    else area.reverse :: packed size rest one.size (some one.after) [0]

/-- spec 070 FR25: of three pieces the last one begins the next area, and between the two others is the larger one of their spaces. -/
theorem packed_example : packed 10 [⟨3, 1, 2⟩, ⟨3, 1, 0⟩, ⟨4, 0, 0⟩] 0 none [] = [[0, 5], [0]] := by decide +kernel

/-- How far to move what fills only `used` of an area, and how much more space is between two pieces of it (table 379: 0xdd716b15 for
`Justify` in the last line of a paragraph; 0x4ea4d0b0, 0x00e89f23, 0x4c7b3493, 0xdf1c2a31 in a cell, which is the area for all that is in
it, 0xfdecec7e). -/
def aligned (how : String) (isLast : Bool) (size used : Rat) (count : Nat) : Rat × Rat :=
  let free := size - used
  match how with
  | "Center" | "Middle" => (free / 2, 0)
  | "End" | "After" => (free, 0)
  | "Justify" => if isLast || count ≤ 1 then (0, 0) else (0, free / ((count - 1 : Nat) : Rat))
  | _ => (0, 0)

/-- Where a block begins and ends along the lines of an area (14.8.3.2, 0xc49490fb; table 379: 0x0d2bf3fa, 0x43c74df9, 0x1cabef0a,
0x40d21e43, 0x33332a9f): its indents count only if it stands at that side, and what floats there takes its place if it is wider. -/
def extentIn (layout : Layout) (size : Rat) (floatingAtStart floatingAtEnd : Rat) : Rat × Rat :=
  let isAt (side : String) : Bool := ["Block", side].contains layout.placement
  let start := max (if isAt "Start" then layout.startIndent else 0) floatingAtStart
  let stop := max (if isAt "End" then layout.endIndent else 0) floatingAtEnd
  (if floatingAtStart = 0 && isAt "Start" then layout.startIndent else start, size - if floatingAtEnd = 0
      && isAt "End" then layout.endIndent else stop)

/-- Whether an element leaves the row of the others and goes to an edge of the area, where text flows around it (table 378: 0xebad3f7f,
0x378bafca, 0xad64cbb7, 0x9536c913). -/
def Layout.floats (layout : Layout) : Bool := ["Before", "Start", "End"].contains layout.placement

/-! ## The size of an element (14.8.5.4.5) -/

/-- How high a line is that says it, or for `Normal` and `Auto` about 1.2 times its font (table 380: 0x72b8f2a4, 0xe977d808, 0xbbfb6501,
0x8dd17599, 0x601d9fe7), where only `Normal` adds how far the text is moved (0x103366ee). -/
def heightOfLine (asked : Rat ⊕ String) (fontSize shift : Rat) : Rat := match asked with
  | .inl height => height
  | .inr "Auto" => 6 / 5 * fontSize
  | .inr _ => 6 / 5 * fontSize + if shift < 0 then -shift else shift

/-- How far something reaches above and below the base line of its parent when it is moved against the direction of the blocks (0x1ec92c5d;
table 380: 0x194e0d13, 0x54401c21, 0x0e73982a, 0x82185be6, 0xd314d6ab): the extremes of all that is in a line. `above` and `below` are those
of a text, or the height and 0. -/
def extentOfLine (parts : List (Rat × Rat × Rat)) : Rat × Rat := match parts with
  | [] => (0, 0)
  | (shift, above, below) :: rest => rest.foldl (fun (top, bottom) (shift, above, below) =>
    (max top (shift + above), min bottom (shift - below))) (shift + above, shift - below)

/-- What the content of an element is, to know how large it is. -/
inductive Contents where
  /-- Blocks one below the other, and how long the longest is. -/
  | blocks (pieces : List Piece) (length : Rat)
  /-- Text, with the size of its font and how far all of its characters go. -/
  | text (fontSize : Rat) (widths : List Rat)
  /-- What a picture or a table covers. -/
  | picture (depth length : Rat)
  /-- Several things in a line. -/
  | mixed (parts : List (Rat × Rat × Rat)) (widths : List Rat)

/-- How deep and how long the content of an element is (14.8.3.3: 0xb5907f28, 0xa082e87e, 0x5c6eda3b; 14.8.5.4.5: 0x76069d2a, 0xddef318e,
0x8ea0b14a, 0x0490baa4, 0x964653a8, 0xb4ce123e), unless its attributes say it. For a picture in the row of the blocks the height that is
said is all that is known, and in a line the width (14.8.5.4.6: 0xd37493fd, 0x6b36994b, 0x5b4690b6, 0x2dc4fc61, 0x77441992). -/
def contentSize (layout : Layout) (contents : Contents) : Rat × Rat :=
  let sum (all : List Rat) : Rat := all.foldl (· + ·) 0
  let (depth, length) : Rat × Rat := match contents with
    | .blocks pieces length =>
      let rec total : List Piece → Option Rat → Rat
        | [], _ => 0
        | one :: rest, last => (match last with | none => 0 | some after => max after one.before) + one.size + total rest (some one.after)
      (total pieces none, length)
    | .text fontSize widths => (heightOfLine layout.lineHeight fontSize layout.baselineShift, sum widths)
    | .picture depth length => (depth, length)
    | .mixed parts widths => let (top, bottom) := extentOfLine parts; (top - bottom, sum widths)
  (layout.height.getD depth, layout.width.getD length)

/-- What an element takes of its area: a block has its spaces around it as well, and what stands in a line has nothing (0xebd0daee,
0xff10848d, 0xc2008e44, 0xdee39e0a). `before` and `after` are how much its lines need more at both ends (table 379: 0x63ad19a7,
0xd62541f2). -/
def allocation (layout : Layout) (depth before after : Rat) : Piece :=
  if layout.placement == "Inline" then { size := depth } else { size := depth + before + after, before := layout.spaceBefore
                                                                after := layout.spaceAfter }

/-- The columns of an element that has several (table 381: 0xe3b07859, 0x22e6cf5e, 0xfaccc622, 0xbe006fa4): where each begins and how wide
it is. The last number of a list is for all others, and without widths they are all the same. -/
def columnsOf (layout : Layout) (size : Rat) : List (Rat × Rat) :=
  let n := layout.columns
  let at' (all : List Rat) (i : Nat) : Option Rat := all[i]? <|> all.getLast?
  let gap (i : Nat) : Rat := if i + 1 < n then (at' layout.gaps i).getD 0 else 0
  let whole := (List.range n).foldl (fun sum i => sum + gap i) 0
  let width (i : Nat) : Rat := (at' layout.widths i).getD ((size - whole) / n)
  ((List.range n).foldl (init := ((0 : Rat), ([] : List (Rat × Rat)))) fun (x, all) i =>
    (x + width i + gap i, (x, width i) :: all)).2.reverse

/-! ## Rubies, and lines from top to bottom (table 380) -/

/-- Where the characters of the shorter line of a ruby begin beside the longer one (0x98ca2b86, 0xfeb3944d, 0x1449b986, 0xf6ded83b,
0x73475967, 0x595ae8ea, 0x54c5045f, 0x8553a4a6, 0x73917a43): at one end, in the middle, or spread, with half a space at both ends unless
that is an end of the line of text. -/
def rubyPlaces (how : String) (isAtLineStart isAtLineEnd : Bool) (size : Rat) (widths : List Rat) : List Rat :=
  let n : Rat := widths.length
  let free := size - widths.foldl (· + ·) 0
  let (start, between) : Rat × Rat := match how with
    | "Center" => (free / 2, 0)
    | "End" => (free, 0)
    | "Justify" => (0, if n ≤ 1 then 0 else free / (n - 1))
    | "Distribute" => if n = 0 then (0, 0) else if isAtLineStart then (0, free / n) else if isAtLineEnd then (free / n, free / n)
      else (free / (2 * n), free / n)
    | _ => (0, 0)
  (widths.foldl (init := (start, ([] : List Rat))) fun (x, all) width => (x + width + between, x :: all)).2.reverse

/-- spec 070 FR25: the room beside a short text with `Distribute`: half a space at each end, but none where the line of text ends. -/
theorem ruby_ratios : rubyPlaces "Distribute" false false 12 [2, 2] = [2, 8] ∧ rubyPlaces "Distribute" true false 12 [2, 2] = [0, 6]
    ∧ rubyPlaces "Distribute" false true 12 [2, 2] = [4, 10] := by decide +kernel

/-- What becomes of the text of a ruby (0xce7e80c3, 0x568f6a65, 0x84a9f9a9, 0x63b9a703; table 369: 0x523dacbf, 0xe717f9de): small beside its
base, before it or behind it, or in the line behind the base: in two small lines, or in parentheses. Only then its punctuation is shown. -/
inductive RubyForm where
  | beside (isBefore : Bool)
  | warichu
  | inline
deriving Repr, DecidableEq

def rubyForm : String → RubyForm
  | "After" => .beside false
  | "Warichu" => .warichu
  | "Inline" => .inline
  | _ => .beside true

/-- By how much a glyph is turned clockwise in a line from top to bottom, and how far it goes along that (0x591b7ff0, 0x46908428,
0x2c53d202, 0xbdff575c, 0x9233c5c5, 0x8b84c194): one that is as wide as it is high stands upright, and the others lie. An ideograph takes
the form for such lines that its font has. -/
def orientationOf (asked : Option Int) (isFullWidth : Bool) (width height : Rat) : Int × Rat :=
  let angle := match asked with | some angle => (angle % 360 / 90) * 90 | none => if isFullWidth then 0 else 90
  (angle, if angle % 180 = 0 then height else width)

/-- Which children the line of a decoration is under, over or in (0x02156a26, 0xd468300a, 0xcaa97d8a): one line for all text that is in the
element or in others of its line, and none for blocks in it and for pictures. -/
def isDecorated (isText : Bool) (between : List Level) : Bool := isText && between.all (· == .inline)

/-- How a border is drawn (table 378: 0xcccbd7e8, 0xce3c6aa5), on top of the background: the parts of its width from outside to inside with
how light each is, 1 for the color itself. `Groove` and `Inset` are dark where the light comes from. -/
def borderBands (style : String) (isLit : Bool) : List (Rat × Rat × Rat) :=
  let (dark, light) : Rat × Rat := (1 / 2, 1)
  match style with
  | "None" | "Hidden" => []
  | "Double" => [(0, 1 / 3, 1), (2 / 3, 1, 1)]
  | "Groove" => if isLit then [(0, 1 / 2, dark), (1 / 2, 1, light)] else [(0, 1 / 2, light), (1 / 2, 1, dark)]
  | "Ridge" => if isLit then [(0, 1 / 2, light), (1 / 2, 1, dark)] else [(0, 1 / 2, dark), (1 / 2, 1, light)]
  | "Inset" => [(0, 1, if isLit then dark else light)]
  | "Outset" => [(0, 1, if isLit then light else dark)]
  | _ => [(0, 1, 1)]

end Structure

end Pdf
