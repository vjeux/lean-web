import Pdf.Gen.Data.Interaction
import Pdf.Gen.Interactive
import Pdf.Gen.Interchange
import Pdf.Graphics.Page
import Pdf.Reach

/-!
# How a document is shown (ISO 32000-2, 12.2, 12.3.2 to 12.3.4 and 12.4)

What a document says of the window that it is in, and which parts of it belong together. A viewer shows this, and what of it a user changes
is the viewer's.

Told to whoever writes files: table 151, 0x1cd84d24 of table 150.
-/

namespace Pdf

/-! ## Preferences (12.2) -/

/-- A name of an entry, or the one that holds without it. -/
def nameIn (object : Option Object) (default : String := "") : String := match object with | some (.name name) => name | _ => default

def flagOf (object : Option Object) : Bool := object == some (.boolean true)

def textOf? (object : Option Object) : Option String := match object with | some (.string bytes) => some (textOf bytes) | _ => none

/-- The preferences of a document for its window and for a printer (0xe0c5e296; table 147). Without them a viewer does as its user likes
(0x4d93e6fb; table 29: 0x49a709b0, 0xf063ced6). 0xad70eca0 -/
structure Preferences where
  hidesToolbar : Bool
  hidesMenubar : Bool
  hidesControls : Bool
  fitsWindow : Bool
  centersWindow : Bool
  /-- The title of the document stands above its window, and otherwise the name of its file (0x33f7e143, 0x7c9d4389). -/
  showsTitle : Bool
  /-- What is beside the page when a viewer leaves the full screen: only for a document that has begun there (0x041ad955). -/
  modeAfterFullScreen : Option String
  isRightToLeft : Bool
  /-- The box that is shown and the one that clips it, on a screen and on paper (0x8d0fcda8, 0xf917fe58, 0x826b33a6, 0x50b8ed3e,
  0x4fc1e4ce). -/
  viewArea : String
  viewClip : String
  printArea : String
  printClip : String
  /-- Whether a printer may make the page larger or smaller at all (0x17b1defa, 0xd99c4718, 0x8e7215e3). -/
  scalesPrint : Bool
  duplex : Option String
  /-- The size of the pages says which tray to take (0xa8408051, 0x2df02f6e). -/
  traysBySize : Option Bool
  /-- The first and the last page of each part, where 1 is the first of the file (0xf3613eae, 0xc7db5fb5). -/
  printPages : List (Nat × Nat)
  copies : Nat
  /-- Those that a user can't change (0xb12e1046, 0x7365428c; 0x580b85f9). -/
  enforced : List String
deriving Repr, Inhabited

def File.preferences (file : File) : Preferences :=
  let place := file.place
  let entries := ((Gen.Catalog.get place file.catalog Gen.Catalog.ViewerPreferences).map Object.entries).getD []
  let get := Gen.ViewerPreferences.get place entries
  -- A pair with something that is no number of a page is left out.
  let rec pairs : List Object → List (Nat × Nat)
    | first :: last :: rest => match (place.follow first).natural?, (place.follow last).natural? with
      | some first, some last => (first, last) :: pairs rest
      | _, _ => pairs rest
    | _ => []
  let printPages := match get Gen.ViewerPreferences.PrintPageRange with | some (.array items) => pairs items | _ => []
  let isFull := nameIn (Gen.Catalog.get place file.catalog Gen.Catalog.PageMode) == "FullScreen"
  { hidesToolbar := flagOf (get Gen.ViewerPreferences.HideToolbar), hidesMenubar := flagOf (get Gen.ViewerPreferences.HideMenubar)
    hidesControls := flagOf (get Gen.ViewerPreferences.HideWindowUI), fitsWindow := flagOf (get Gen.ViewerPreferences.FitWindow)
    centersWindow := flagOf (get Gen.ViewerPreferences.CenterWindow), showsTitle := flagOf (get Gen.ViewerPreferences.DisplayDocTitle)
    modeAfterFullScreen := if isFull then some (nameIn (get Gen.ViewerPreferences.NonFullScreenPageMode) "UseNone") else none
    isRightToLeft := nameIn (get Gen.ViewerPreferences.Direction) == "R2L"
    viewArea := nameIn (get Gen.ViewerPreferences.ViewArea) "CropBox", viewClip := nameIn (get Gen.ViewerPreferences.ViewClip) "CropBox"
    printArea := nameIn (get Gen.ViewerPreferences.PrintArea) "CropBox", printClip := nameIn (get Gen.ViewerPreferences.PrintClip) "CropBox"
    scalesPrint := nameIn (get Gen.ViewerPreferences.PrintScaling) != "None"
    -- 0x89c8d973, 0xc3b94ee7
    duplex := (get Gen.ViewerPreferences.Duplex).map fun object => nameIn (some object)
    traysBySize := (get Gen.ViewerPreferences.PickTrayByPDFSize).map fun object => flagOf (some object)
    printPages, copies := ((get Gen.ViewerPreferences.NumCopies).bind Object.natural?).getD 1
    -- Table 148, 0x3fe49b7d: only what has a value of its own, which is not the one that leaves it to the viewer.
    enforced := match get Gen.ViewerPreferences.Enforce with
      | some (.array names) => (names.map fun name => nameIn (some (place.follow name))).filter fun name =>
          Gen.enforcedPreferences.any (·.name == name) && (Gen.ViewerPreferences.entry? name).any fun entry =>
            (place.find? entries name).any fun own => (entry.problems place own).isEmpty && place.follow own != .name "AppDefault"
      | _ => [] }

/-! ## Destinations (12.3.2) -/

/-- How a page is put into a window (table 149): the letters of `Fit…`, with `B` for what is painted in place of the page. -/
inductive Fit where
  /-- `XYZ`. What is `none` stays as it is, and so does the size for 0 (0x2193bdc9). -/
  | place (left top zoom : Option Rat)
  | whole (ofContent : Bool)
  /-- `FitH` and `FitBH` (0x909b58b2). -/
  | width (ofContent : Bool) (top : Option Rat)
  /-- `FitV` and `FitBV` (0x45b9901b). -/
  | height (ofContent : Bool) (left : Option Rat)
  | rectangle (area : Rectangle)
deriving Repr, DecidableEq

/-- What a window shows (12.3.2.1: 0x377a2221): the point of the page in its upper left corner, and by how much the page is larger there
than on paper. -/
structure Window where
  left : Rat
  top : Rat
  zoom : Rat
deriving Repr, DecidableEq

/-- The window for a destination (0x0b96f169), which has a size in pixels and has shown something before. `content` is the least box around
all that the page paints (`Page.contentBox?`), of which only the part in the crop box counts (0x0d3dbf3c). What has another shape than the
window is in its middle (0x17521c47). What is fitted is the page as it is seen, turned by its `quarters`, and `unit` is how many pixels a
unit of it has where it is as large as on paper. -/
def Fit.window (fit : Fit) (before : Window) (width height : Rat) (crop content : Rectangle) (quarters : Nat := 0) (unit : Rat := 1)
    : Window :=
  let box (ofContent : Bool) : Rectangle := (if ofContent then content.intersection crop else crop).quarterTurn quarters
  -- From the page as it is seen to a point of its own space.
  let back (corner : Raster.Point) : Raster.Point := quarterTurn (4 - quarters % 4) corner
  let at' (corner : Raster.Point) (pixels : Rat) : Window := let p := back corner; { left := p.x, top := p.y, zoom := pixels / unit }
  let around (area : Rectangle) : Window :=
    if area.width ≤ 0 || area.height ≤ 0 then before
    else
      let pixels := min (width / area.width) (height / area.height)
      at' ⟨(area.left + area.right) / 2 - width / pixels / 2, (area.bottom + area.top) / 2 + height / pixels / 2⟩ pixels
  match fit with
  | .place left top zoom => { left := left.getD before.left, top := top.getD before.top, zoom := match zoom with
    | some z => if z = 0 then before.zoom else z
    | none => before.zoom }
  | .whole ofContent => around (box ofContent)
  | .width ofContent top =>
    let area := box ofContent
    let edge := quarterTurn quarters ⟨(back ⟨area.left, area.top⟩).x, top.getD before.top⟩
    if area.width ≤ 0 then before else at' ⟨area.left, edge.y⟩ (width / area.width)
  | .height ofContent left =>
    let area := box ofContent
    let edge := quarterTurn quarters ⟨left.getD before.left, (back ⟨area.left, area.top⟩).y⟩
    if area.height ≤ 0 then before else at' ⟨edge.x, area.top⟩ (height / area.height)
  | .rectangle area => around (area.quarterTurn quarters)

/-- Whether a destination needs the box around the content of its page. -/
def Fit.isOfContent : Fit → Bool
  | .whole ofContent | .width ofContent _ | .height ofContent _ => ofContent
  | _ => false

/-- Which page a destination means. -/
inductive PageName where
  | object (identifier : Nat × Nat)
  /-- One of another document, where 0 is the first (12.6.4.3; table 203: 0x591c41f1, 0x9d850bb7). -/
  | index (index : Nat)
  /-- The one where the content of a structure element begins (12.3.2.3: 0xb241652c). -/
  | element (identifier : Nat × Nat)
  /-- The same for an element of another document, by its identifier (12.3.2.3, 0x0747c9ce; table 203, 0x81a5acbe). -/
  | elementNamed (identifier : ByteArray)
deriving DecidableEq

/-- A destination: a page, and what of it to show. -/
structure GoTo where
  page : PageName
  fit : Fit
deriving DecidableEq

namespace GoTo

/-- An array of table 149, with lengths in default user space (0x78ccddff). -/
def ofArray? (place : Place) (isStructure : Bool) (items : List Object) : Option GoTo := do
  let first :: kind :: rest := items | none
  let page ← match place.follow first with
    | .integer n => if 0 ≤ n then some (.index n.toNat) else none
    | .string identifier => some (.elementNamed identifier)
    | .dictionary _ => (place.identifier? first).map fun identifier => if isStructure then PageName.element identifier
      else PageName.object identifier
    | _ => none
  let number (i : Nat) : Option Rat := (rest[i]?).bind fun object => (place.follow object).number?
  let fit ← match nameIn (some (place.follow kind)) with
    | "XYZ" => some (.place (number 0) (number 1) (number 2))
    | "Fit" => some (.whole false)
    | "FitB" => some (.whole true)
    | "FitH" => some (.width false (number 0))
    | "FitBH" => some (.width true (number 0))
    | "FitV" => some (.height false (number 0))
    | "FitBV" => some (.height true (number 0))
    | "FitR" => (place.rectangle? (.array rest)).map .rectangle
    | _ => none
  return { page, fit }

/-- spec 070 FR16: the names of table 149 are all that is read. -/
theorem every_form_is_read :
    Gen.destinations.all (fun one =>
      (ofArray? { version := ⟨2, 0⟩ } false (.integer 0 :: .name one.name :: (one.parameters.map fun _ => Object.integer 1))).isSome)
          = true := by
  decide +kernel

/-- The value of a name of a destination: an array, or a dictionary with one in `D`, or in `SD` for a structure element (12.3.2.4,
0x8ddef3c1). -/
def ofValue? (place : Place) (object : Object) : Option GoTo :=
  match place.follow object with
  | .array items => ofArray? place false items
  | .dictionary entries =>
    match (place.find? entries "SD").map place.follow, (place.find? entries "D").map place.follow with
    | some (.array items), _ => ofArray? place true items
    | _, some (.array items) => ofArray? place false items
    | _, _ => none
  | _ => none

/-- A destination in a document: an array, a name in the dictionary `Dests` of the catalog (0xdc2107dc), or a string in the tree with that
name (0x932e1d1a). Names and strings are compared by their bytes (0xd4229e3e). -/
def read? (file : File) (object : Object) (isStructure : Bool := false) : Except Fault (Option GoTo) := do
  let place := file.place
  match place.follow object with
  | .array items => return ofArray? place isStructure items
  | .name name =>
    let entries := ((Gen.Catalog.get place file.catalog Gen.Catalog.Dests).map Object.entries).getD []
    return (place.find? entries name).bind (ofValue? place)
  | .string name => return ((← file.namesOf "Dests").lookup name).bind (ofValue? place)
  | _ => return none

/-- The page of a structure element (12.3.2.3: 0xb8de0fa6, 0x85c10c6e, 0xebd4bf03, 0xb3d4e33f, 0x5cc23d91, 0x00bfb14c, 0xca161142): that of
the first of its kids that is content or an object, however deep it is. An element that has been looked at already has none. -/
def pageOfElement? (place : Place) (limits : Limits) (element : Object) : Except Stop (Option (Nat × Nat)) := do
  let step (above : Option (Nat × Nat)) (object : Object) : Except Stop (Step (Option (Nat × Nat)) (Option (Nat × Nat))) := .ok <|
    match place.follow object with
    | .integer _ => .single above
    | .dictionary entries =>
      let own := (place.find? entries "Pg").bind place.identifier?
      let type := nameIn ((place.find? entries "Type").map place.follow)
      if type == "MCR" || type == "OBJR" then .single (own <|> above)
      else
        let kids := match (place.find? entries "K").map place.follow with
          | some (.array kids) => kids
          | some _ => (place.find? entries "K").toList
          | none => []
        .around (kids.map (own, ·)) (·.findSome? id)
    | _ => .nothing
  return (← place.nested limits "elements of a structure" .known step [(none, element)]).findSome? id

/-- The place of a page in its document, from 0 (12.4.2, 0xca3abc00). Content that is on none stands for the first one (12.3.2.3,
0x61b50d34). -/
def pageIndex? (goTo : GoTo) (file : File) (limits : Limits := {}) : Except Stop (Option Nat) := do
  let pages ← file.pages
  let indexOf (identifier : Nat × Nat) : Option Nat := pages.findIdx? (·.identifier = identifier)
  let ofElement (element : Object) : Except Stop Nat := do return ((← pageOfElement? file.place limits element).bind indexOf).getD 0
  match goTo.page with
  | .index n => return if n < pages.length then some n else none
  | .object identifier => return indexOf identifier
  | .element identifier => return some (← ofElement (.reference identifier.1 identifier.2))
  | .elementNamed name =>
    let root := ((Gen.Catalog.get file.place file.catalog Gen.Catalog.StructTreeRoot).map Object.entries).getD []
    ((← file.place.namesIn root "IDTree").lookup name).mapM ofElement

end GoTo

/-- What a document shows first (table 29: 0x0779e66f, 0x8b237f79, 0xbfa4b318; 12.3.2.1, 0xbc624806; 12.6.1, 0x23f0ad91):
a destination or an action, and without either of them the beginning of its first page. -/
def File.opening (file : File) : Except Fault (GoTo ⊕ Dictionary) := do
  let first : GoTo := { page := .index 0, fit := .place none none none }
  match Gen.Catalog.get file.place file.catalog Gen.Catalog.OpenAction with
  | some (.dictionary action) => return .inr action
  | some object => return .inl ((← GoTo.read? file object).getD first)
  | none => return .inl first

/-! ## The outline (12.3.3) -/

/-- An item of the outline (0xb2bf4f05; table 151): what it says (0x00739df3), where it leads (0x73628b18, 0xcf939cce), how it looks
(0xfdfc077b, 0xd997843d, 0x23a21d6a; table 152), whether it is open, and the items below it. -/
inductive OutlineItem where
  | mk (title : String) (goal : Option Object) (action : Option Dictionary) (element : Option Object) (color : List Rat)
      (isItalic isBold isOpen : Bool) (kids : List OutlineItem)

namespace OutlineItem

def isOpen : OutlineItem → Bool | mk _ _ _ _ _ _ _ isOpen _ => isOpen
def kids : OutlineItem → List OutlineItem | mk _ _ _ _ _ _ _ _ kids => kids

/-- The items of the lists that begin with some, each in the order of its list (0x4618cb88). What is above an item is the one that leads to it,
whatever its `Parent` says. -/
def readFrom (place : Place) (limits : Limits) (first : Option Object) : Except Stop (List OutlineItem) := do
  let list (first : Option Object) : Except Fault (List (Unit × Object)) :=
    return (← place.chain (fun _ => some "Next") first).map ((), ·)
  let step (_ : Unit) (object : Object) : Except Stop (Step Unit OutlineItem) := do
    let entries := (place.follow object).entries
    let get := Gen.OutlineItem.get place entries
    let flags := ((get Gen.OutlineItem.F).bind Object.flags?).getD 0
    let isOpen := match get Gen.OutlineItem.Count with | some (.integer n) => decide (0 < n) | _ => false
    return .around (← list (place.find? entries "First")) fun kids =>
      mk ((textOf? (get Gen.OutlineItem.Title)).getD "") (place.find? entries "Dest") ((get Gen.OutlineItem.A).map Object.entries)
          (place.find? entries "SE")
        (((get Gen.OutlineItem.C).bind (Function.numbers? place)).getD [0, 0, 0]) (Flag.isSet Gen.outlineFlags "Italic" flags)
        (Flag.isSet Gen.outlineFlags "Bold" flags) isOpen kids
  place.nested limits "items of an outline" .copied step (← list first)

mutual

/-- How many items are seen: an open one shows those below it (0xda9a8788, 0xfded2b57). -/
def visible : OutlineItem → Nat | mk _ _ _ _ _ _ _ isOpen kids => 1 + if isOpen then visibleAll kids else 0

def visibleAll : List OutlineItem → Nat
  | [] => 0
  | item :: rest => visible item + visibleAll rest

end

/-- `Count` for an item, by the steps of the text (table 151, 0xb765f3c9): all that is seen below it, and below 0 where it is closed. -/
def count (item : OutlineItem) : Int := if item.isOpen then visibleAll item.kids else -(visibleAll item.kids : Int)

/-- spec 070 FR16: an outline as in annex H.6, and the numbers beside its items: open, and with its third section closed (Figure H.3 and
Figure H.4). -/
theorem counts_of_the_examples :
    let item (title : String) (isOpen : Bool) (kids : List OutlineItem) : OutlineItem :=
      mk title none none none [0, 0, 0] false false isOpen kids
    let all (isOpen : Bool) : List OutlineItem :=
      [item "Document" true [item "Section 1" true [], item "Section 2" isOpen [item "Subsection 1" true []], item "Section 3" true []],
          item "Summary" true []]
    (all true).map count = [4, 0] ∧ visibleAll (all true) = 6 ∧ (all false).map count = [3, 0] ∧ visibleAll (all false) = 5
        ∧ ((all false).flatMap kids).map count = [0, -1, 0] := by decide +kernel

end OutlineItem

/-- The outline of a document (table 29, 0x93d3bb12; table 150). -/
def File.outline (file : File) (limits : Limits := {}) : Except Stop (List OutlineItem) :=
  match Gen.Catalog.get file.place file.catalog Gen.Catalog.Outlines with
  | some (.dictionary entries) => OutlineItem.readFrom file.place limits (file.place.find? entries "First")
  | _ => .ok []

/-- A small picture (12.3.4: 0xacb42f8f, 0x6c33dac5, 0x41a18ac6, 0x45ab7eca): an image of which only five entries count. A file (table 43,
0x64b8270d) and a folder (table 159, 0x99d992ba) can have one as well as a page. -/
def Place.thumbnail? (place : Place) (object : Option Object) (limits : Limits := {}) : Except Stop (Option Image) := do
  let some (.stream entries data) := object.map place.follow | return none
  let own := entries.filter fun (key, _) =>
    ["Width", "Height", "ColorSpace", "BitsPerComponent", "Decode", "Filter", "DecodeParms", "Length"].contains key
  let image ← Image.readImage place [] own data limits
  match image.space with
  | .gray | .rgb | .indexed .gray .. | .indexed .rgb .. => return some image
  | _ => throw (.wrong ⟨0, .image⟩)

/-- That of a page (table 31, 0x08716d9e). -/
def Page.thumbnail? (page : Page) (file : File) (limits : Limits := {}) : Except Stop (Option Image) :=
  (page.place file).thumbnail? (page.get file Gen.Page.Thumb) limits

/-! ## Page labels (12.4.2) -/

/-- A number in Roman numerals. -/
def roman (n : Nat) : String :=
  let table := [(1000, "m"), (900, "cm"), (500, "d"), (400, "cd"), (100, "c"), (90, "xc"), (50, "l"), (40, "xl"), (10, "x"), (9, "ix"),
      (5, "v"), (4, "iv"), (1, "i")]
  (table.foldl (init := (n, "")) fun (n, text) (value, letters) => (n % value, text ++ String.join (List.replicate (n / value) letters))).2

/-- A number as letters: `a` to `z`, then `aa` to `az`, and from there on each letter three times, four times, and so on
(`docs/open-points.md`). -/
def letters (n : Nat) : String :=
  let letter := Char.ofNat ('a'.toNat + (n - 1) % 26)
  if n = 0 then "" else if (n - 1) / 26 = 1 then .ofList ['a', letter] else .ofList (List.replicate ((n - 1) / 26 + 1) letter)

/-- The number of a page in a style (table 161: 0xbd8c26ed, 0x24f72208): without one it has none. -/
def numeral (style : Option String) (n : Nat) : String := match style with
  | some "D" => toString n
  | some "R" => (roman n).toUpper
  | some "r" => roman n
  | some "A" => (letters n).toUpper
  | some "a" => letters n
  | _ => ""

/-- spec 070 FR2: numbers as Roman numerals and as letters (table 161). -/
theorem numerals_of_the_table : [1, 4, 9, 14, 40, 1994].map roman = ["i", "iv", "ix", "xiv", "xl", "mcmxciv"]
    ∧ [1, 26, 27, 52, 53, 78, 79].map letters = ["a", "z", "aa", "az", "aaa", "zzz", "aaaa"] := by decide +kernel

/-- The label of a page by its index: that of the last range that begins before it, or a number from 1 on where there is none (table 161,
0xd1b82888). -/
def labelAt (place : Place) (ranges : List (Int × Object)) (index : Nat) : String :=
  match (ranges.filter fun (first, _) => first ≤ (index : Int)).getLast? with
  | none => toString (index + 1)
  | some (first, object) =>
    let get := Gen.PageLabel.get place (place.follow object).entries
    let start : Nat := (((get Gen.PageLabel.St).bind Object.natural?).filter (1 ≤ ·)).getD 1
    (textOf? (get Gen.PageLabel.P)).getD "" ++ numeral ((get Gen.PageLabel.S).map fun object =>
      nameIn (some object)) (start + (index - first.toNat))

/-- The labels of a document's pages in their order (0x36b7f647, 0x0d157095, 0x46f9918a, 0xe55a1728, 0xeedeb239, 0xea999dd4, 0xf2bf233d,
0x5be2f15a; table 29: 0x7fd1071e, 0xd3576fca, 0x5be2f15a): each range goes on from its first page to that of the next. -/
def File.pageLabels (file : File) (count : Nat) : Except Fault (List String) := do
  return (List.range count).map (labelAt file.place (← file.place.numbersIn file.catalog "PageLabels"))

/-! ## Articles (12.4.3) -/

/-- A part of an article: a rectangle on a page (0xe766a91b; table 163). -/
structure Bead where
  identifier : Nat × Nat
  page : Option (Nat × Nat)
  area : Option Rectangle
deriving Repr, DecidableEq

/-- An article: what is said about it, and its beads in the order in which it is read (0xf572b0e6; table 162, 0xcae604c2). -/
structure Article where
  information : Dictionary
  beads : List Bead

/-- The beads from one on, each leading to the next until the first one is there again (0x4fb3bab3; table 163: 0xf9ffd1ca, 0x49ae5ef0,
0x7645603a, 0x6f24580b). -/
def beadsFrom (place : Place) (first : Option Object) : Except Fault (List Bead) := do
  return (← place.chain (fun _ => some "N") first true).filterMap fun object => (place.identifier? object).map fun identifier =>
    let entries := (place.follow object).entries
    { identifier, page := (place.find? entries "P").bind place.identifier?, area := (place.find? entries "R").bind place.rectangle? }

/-- The articles of a document (table 29, 0x7bd01fa4). A page names the beads that are on it, in the order in which one reads them
(0xa5b5ccf0; table 31: 0x209d5fa2, 0xd9ab8749). -/
def File.articles (file : File) : Except Fault (List Article) :=
  let place := file.place
  match Gen.Catalog.get place file.catalog Gen.Catalog.Threads with
  | some (.array threads) => threads.mapM fun thread => do
    let entries := (place.follow thread).entries
    return { information := ((Gen.Thread.get place entries Gen.Thread.I).map Object.entries).getD []
             beads := ← beadsFrom place (place.find? entries "F") }
  | _ => .ok []

/-! ## Presentations (12.4.4) -/

/-- How one page takes the place of another (0x74bb2d6e; table 164: 0x28b27e94, 0x2eb215fc, 0x7f94fa61, 0x89543eed, 0xa21741c1). -/
structure Transition where
  style : String
  seconds : Rat
  /-- `Dm`: the lines are vertical. -/
  isVertical : Bool
  /-- `M`: from the middle to the sides. -/
  isOutward : Bool
  /-- Degrees against the clock from the way to the right, or nothing for `None` (0x94173def). -/
  direction : Option Rat
  /-- `SS`, for `Fly`: how large it is at the end that isn't on the page. -/
  scale : Rat
  /-- `B`, for `Fly`: all of the page flies, and not only what is on it (table 164, 0xe5b7fc07). -/
  isOpaque : Bool
deriving Repr, DecidableEq

def Transition.read (place : Place) (entries : Dictionary) : Transition :=
  let get := Gen.Transition.get place entries
  { style := nameIn (get Gen.Transition.S) "R", seconds := ((get Gen.Transition.D).bind Object.number?).getD 1
    isVertical := nameIn (get Gen.Transition.Dm) == "V"
    isOutward := nameIn (get Gen.Transition.M) == "O"
    -- It is 0 where nothing is said, and says nothing for a style that has none.
    direction := (get Gen.Transition.Di).bind Object.number?
    scale := ((get Gen.Transition.SS).bind Object.number?).getD 1, isOpaque := flagOf (get Gen.Transition.B) }

/-- A part of the window, from 0 to 1 along both axes, with y upwards. -/
structure Transition.Area where
  left : Rat
  bottom : Rat
  right : Rat
  top : Rat
deriving Repr, DecidableEq

/-- How much of the window the new page has after a part of the time from 0 to 1 (table 164), and where both pages lie then: a page is moved
by so much of the width and the height of the window. What moves on lies on top of the other one. How long a window takes to change, and
what a page that flies looks like besides, is for whoever shows it. -/
structure Transition.Frame where
  /-- Where the new page is seen. Elsewhere the old one is. -/
  seen : List Transition.Area
  old : Rat × Rat := (0, 0)
  new : Rat × Rat := (0, 0)
  /-- The old one lies on the new one, and is seen wherever it is. -/
  isOldOnTop : Bool := false
  /-- How much of the new page shines through the old one, or, where dots change one by one, how many of them have changed. -/
  share : Rat := 1
  /-- Each dot of the seen part is either of one page or of the other, chosen by chance. -/
  isByDots : Bool := false
deriving Repr, DecidableEq

/-- How many lines `Blinds` has, which the text leaves open (`docs/open-points.md`). -/
def Transition.blinds : Nat := 8

/-- How broad the band of `Glitter` is, as a part of its way (`docs/open-points.md`). -/
def Transition.band : Rat := 1 / 4

/-- What lies behind a line that goes across the window in a direction, in degrees against the clock from the way to the right, which is 0
(table 164: 0xe4a7c5b9, 0x3327766a, 0x03414300), from one part of its way to another. -/
def Transition.behind (degrees from' to' : Rat) : Transition.Area :=
  if degrees = 90 then ⟨0, from', 1, to'⟩
  else if degrees = 180 then ⟨1 - to', 0, 1 - from', 1⟩
  else if degrees = 270 then ⟨0, 1 - to', 1, 1 - from'⟩
  else ⟨from', 0, to', 1⟩

/-- The frame after a part of the time from 0 to 1, in each style of table 164. For a diagonal (0x5bac7e21) the band is said along it, from
the upper left corner. -/
def Transition.frameAt (transition : Transition) (part : Rat) : Transition.Frame :=
  let whole : List Transition.Area := [⟨0, 0, 1, 1⟩]
  let (near, far) := (part / 2, 1 - part / 2)
  let degrees := transition.direction.getD 0
  -- How far a page is moved that comes from outside or goes there.
  let way (t : Rat) : Rat × Rat := if degrees = 90 then (0, t) else if degrees = 180 then (-t, 0) else if degrees = 270 then (0,
    -t) else (t, 0)
  match transition.style with
  -- Two lines: from the sides inward, or from the middle outward (0xd397f220, 0x35caedb1; table 164: 0x395e67d4, 0xd5335680, 0xadbe06fb,
  -- 0x35ab1fd2).
  | "Split" =>
    let parts := if transition.isOutward then [(1 / 2 - near, 1 / 2 + near)] else [(0, near), (far, 1)]
    { seen := parts.map fun (a, b) => if transition.isVertical then ⟨a, 0, b, 1⟩ else ⟨0, a, 1, b⟩ }
  -- Many lines, all in one direction: those that lie go down, and those that stand go to the right (0xe12ea122, 0x78c01aa3, 0xdf263728).
  | "Blinds" =>
    { seen := (List.range blinds).map fun (i : Nat) =>
        let (a, b) : Rat × Rat := ((i : Rat) / blinds, ((i : Rat) + part) / blinds)
        if transition.isVertical then ⟨a, 0, b, 1⟩ else ⟨0, 1 - b, 1, 1 - a⟩ }
  -- A rectangle (0xc8f7a7d7). Inward, the new page is around it.
  | "Box" =>
    { seen := if transition.isOutward then [⟨1 / 2 - near, 1 / 2 - near, 1 / 2 + near, 1 / 2 + near⟩]
        else [⟨0, 0, near, 1⟩, ⟨far, 0, 1, 1⟩, ⟨near, 0, far, near⟩, ⟨near, far, far, 1⟩] }
  -- One line (0x7eb502ed).
  | "Wipe" => { seen := [behind degrees 0 part] }
  -- 0xca867b08
  | "Dissolve" => { seen := whole, share := part, isByDots := true }
  -- The same in a band that goes across the page (0x29e0c493): behind it the new page is whole.
  | "Glitter" =>
    let (front, back) := (part * (1 + band), part * (1 + band) - band)
    { seen := [behind degrees 0 (max 0 back), behind degrees (max 0 back) (min 1 front)], share := 1 / 2, isByDots := true }
  -- What is new or what is old comes or goes, and the other page stays (0x078bd801).
  | "Fly" => match transition.direction with
    | none => { seen := whole }
    | some _ => if transition.isOutward then { seen := [], old := way part, isOldOnTop := true } else { seen := whole, new := way (part - 1) }
  -- Both move (0x5f78005f), only the new one (0x5af5141b), or only the old one (0x86215511).
  | "Push" => { seen := whole, old := way part, new := way (part - 1) }
  | "Cover" => { seen := whole, new := way (part - 1) }
  | "Uncover" => { seen := [], old := way part, isOldOnTop := true }
  -- 0x85005dc6
  | "Fade" => { seen := whole, share := part }
  | _ => { seen := whole }

/-- spec 070 FR16: each style begins with the old page alone and ends with the new one alone, whatever its direction is, but for `R`,
which has no way between them, and for `Glitter`, whose band goes beyond the page. -/
def transitions_begin_and_end : Bool :=
  let all : List Transition := ["Split", "Blinds", "Box", "Wipe", "Push", "Cover", "Uncover", "Fade", "Dissolve", "Fly"].flatMap fun style =>
    [(false, false, some 0), (true, false, some 90), (false, true, some 180), (true, true, some 270)].map fun (isVertical, isOutward,
      direction) =>
      { style, seconds := 1, isVertical, isOutward, direction, scale := 1, isOpaque := false }
  let size (areas : List Transition.Area) : Rat := (areas.map fun one => (one.right - one.left) * (one.top - one.bottom)).sum
  -- How much of the window the new page has.
  let has (frame : Transition.Frame) : Rat :=
    if frame.isOldOnTop then let (x, y) := frame.old; if x = 0 && y = 0 then 0 else if x = 1 || x = -1 || y = 1 || y = -1 then 1 else 1 / 2
    else
      let (x, y) := frame.new
      if x = 1 || x = -1 || y = 1 || y = -1 then 0 else size frame.seen * frame.share
  all.all fun one => has (one.frameAt 0) = 0 && has (one.frameAt 1) = 1

#guard transitions_begin_and_end

/-- How long it takes: `R` has no effect, whatever `D` says (table 164, 0x3d60e95b). -/
def Transition.duration (transition : Transition) : Rat := if transition.style == "R" then 0 else transition.seconds

/-- How large what flies is after a part of the time from 0 to 1 (table 164: 0xed3c43c1, 0xa2066758). -/
def Transition.scaleAt (transition : Transition) (part : Rat) : Rat :=
  if transition.isOutward then 1 + part * (transition.scale - 1) else transition.scale + part * (1 - transition.scale)

/-- How a page is shown in a presentation: how long at most, or until the user goes on (0x53ffd366, 0xe16cd641; table 31: 0x9c002aaf,
0x86e52e62), and how it comes (table 31, 0x201d28da). -/
def Page.presentation (page : Page) (file : File) : Option Rat × Option Transition :=
  ((page.get file Gen.Page.Dur).bind Object.number?, (page.get file Gen.Page.Trans).map fun object =>
    Transition.read (page.place file) object.entries)

/-- A state of a page in a presentation (12.4.4.2; table 165): the actions on the way forward and back (0x36847e98, 0x34ad7dba), and the
nodes there. -/
structure NavigationNode where
  forward : Option Dictionary
  back : Option Dictionary
  next : Option Object
  previous : Option Object
  /-- After how many seconds it goes on by itself (0x2a8df5de, 0x38e909d4). -/
  seconds : Option Rat

def NavigationNode.read (place : Place) (object : Object) : NavigationNode :=
  let entries := (place.follow object).entries
  let get := Gen.NavigationNode.get place entries
  { forward := (get Gen.NavigationNode.NA).map Object.entries, back := (get Gen.NavigationNode.PA).map Object.entries
    next := place.find? entries "Next"
    previous := place.find? entries "Prev", seconds := (get Gen.NavigationNode.Dur).bind Object.number? }

/-- What a user asks for in a presentation. -/
inductive Move where
  | forward
  | back
  /-- To another page: from the one before it or from anywhere, or back from the one behind it. -/
  | toPage (page : Page) (isBack : Bool)

/-- What happens then: actions one after the other, the node that is the current one, and the page that is shown with its transition
(0x69d459a8, 0xd645cf84, 0x53d07c67, 0x11fe1240, 0x7fad8622, 0x3afcad9f, 0xaf52b1e9, 0x0121880e, 0x5bf38480, 0xf8b7bbf7, 0xd29e3f8d,
0x0b6fe137, 0xed6a0c2c, 0xfb35ec71, 0x7ef6bb60, 0x6024ac8b, 0x311bc50a; table 31, 0xbcb10dfa). A node without a next one leads to the page
behind it, unless one of its actions has gone to a page already, and at the last page it stays the current one. Without any node a viewer
goes to the next page as well. -/
def navigate (file : File) (current : Option Object) (index : Nat) (move : Move)
    : Except Fault (List Dictionary × Option Object × Option Page) := do
  let pages ← file.pages
  /- Whether some actions go to a page, or one of those that follow them. -/
  let leaves (actions : List Object) : Bool :=
    (file.place.visit (fun _ _ key => if key == "Next" then some () else none) (actions.map ((), ·))).any fun (_, action) =>
      ["GoTo", "GoToR", "GoToE", "GoToDp", "Thread", "Named"].contains
        (nameIn ((file.place.find? (file.place.follow action).entries "S").map file.place.follow))

  let toPage (page : Page) (isBack : Bool) : List Dictionary × Option Object × Option Page :=
    match (page.place file).find? page.entries "PresSteps" with
    | none => ([], none, some page)
    | some object =>
      let node := NavigationNode.read file.place object
      if isBack then (node.back.toList, node.previous <|> some object, some page)
      else (node.forward.toList, node.next <|> some object, some page)
  let step (isBack : Bool) : List Dictionary × Option Object × Option Page :=
    let other := if isBack then if index = 0 then none else pages[index - 1]? else pages[index + 1]?
    match current with
    | none => (other.map (toPage · isBack)).getD ([], none, none)
    | some object =>
      let node := NavigationNode.read file.place object
      let (actions, next) := if isBack then (node.back.toList, node.previous) else (node.forward.toList, node.next)
      match next, other with
      | some next, _ => (actions, some next, none)
      | none, some page => if leaves (actions.map .dictionary) then (actions, some object, none)
        else let (more, node, page) := toPage page isBack; (actions ++ more, node, page)
      | none, none => (actions, some object, none)
  return match move with
    | .forward => step false
    | .back => step true
    | .toPage page isBack => toPage page isBack

end Pdf
