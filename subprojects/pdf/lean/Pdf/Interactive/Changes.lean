import Pdf.Interactive.Signature

/-!
# What was changed since somebody signed (ISO 32000-2, 12.8.2)

An update can write any object again, and what an object says of itself is no proof of what it is: the content of a page can call itself an annotation. So both
revisions are walked side by side from their trailers on, and the way that leads to an object says what it is: a page, an annotation of one, a field of the form,
data for validation, or something else, which no rule allows to change. What neither revision leads to is no part of the document.
-/

namespace Pdf.Signature

/-- What has its own comparison: whatever else leads there is the same if it leads to the same one. -/
inductive Landmark where
  | catalog
  /-- A node of the tree of pages. -/
  | node
  | page
  /-- An annotation or a field. -/
  | onPage
deriving Repr, DecidableEq, Inhabited

/-- A revision with what it has of these, by their numbers. -/
structure Revision where
  file : File
  place : Place
  catalog : Dictionary
  nodes : List Node
  pages : List Page
  form : Dictionary
  fields : List Field
  /-- The annotations of each page, in their order. -/
  annotations : List (List Object)
  landmarks : Std.TreeMap (Nat × Nat) Landmark (compareLex (compareOn Prod.fst) (compareOn Prod.snd))
  /-- The field that an object is, or is a widget of. -/
  fieldOf : Std.HashMap (Nat × Nat) Field
  names : Std.HashSet String

/-- The entry of a dictionary that is an array. -/
private def itemsOf (place : Place) (entries : Dictionary) (key : String) : List Object :=
  match (place.find? entries key).map place.follow with | some (.array items) => items | _ => []

private def partOf (place : Place) (entries : Dictionary) (key : String) : Dictionary := (((place.find? entries key).map place.follow).map Object.entries).getD []

private def isWidget (place : Place) (object : Object) : Bool := nameIn ((place.find? (place.follow object).entries "Subtype").map place.follow) == "Widget"

/-- The numbers of a field and of its widgets. -/
private def numbersOf (field : Field) : List (Nat × Nat) := field.identifier.toList ++ field.widgets.filterMap (·.1)

def Revision.of (file : File) (limits : Limits) : Except Stop Revision := do
  let place := file.place
  let nodes ← place.nodes place.pageKids ((file.catalog.lookup "Pages").getD .null)
  let pages ← file.pages
  let fields := ((← file.form? limits).map (·.fields)).getD []
  let annotations := pages.map fun page => itemsOf place page.entries "Annots"
  let none' : Std.TreeMap (Nat × Nat) Landmark (compareLex (compareOn Prod.fst) (compareOn Prod.snd)) := {}
  -- What is several things at once is the last one of these here, for which the least is allowed.
  let marks := none'.insertMany ((annotations.flatten.filterMap place.identifier?).map (·, .onPage))
  let marks := marks.insertMany ((fields.flatMap numbersOf).map (·, .onPage))
  let marks := marks.insertMany (nodes.filterMap fun node => node.identifier.map (·, if node.isPage place then .page else .node))
  let marks := marks.insertMany (((file.trailer.lookup "Root").bind place.identifier?).map (·, Landmark.catalog)).toList
  return { file, place, catalog := file.catalog, nodes, pages, form := partOf place file.catalog "AcroForm", fields, annotations, landmarks := marks
           fieldOf := Std.HashMap.ofList (fields.flatMap fun field => (numbersOf field).map (·, field)), names := Std.HashSet.ofList (fields.map (·.name)) }

/-! ## Whether two things are the same -/

/-- What the entry is for that leads to an object. -/
inductive Way where
  /-- An annotation or a field. Where another entry leads to one, what is there is something else for it. -/
  | toAnnotation
  /-- What is drawn: the content of a page or the look of an annotation, with all that they need. An annotation or a node of the tree of pages that is among it is drawn
  as well, and has to stay as it is. -/
  | drawn
  | other
deriving Repr, DecidableEq, Hashable, Inhabited

/-- The way through an entry of a dictionary that stands at the end of another way. -/
def Way.through (way : Way) (key : String) : Way :=
  if way = .drawn || ["Contents", "Resources", "AP", "MK"].contains key then .drawn
  else if ["Parent", "Kids", "Popup", "IRT", "Obj", "AN", "T", "Annotation", "Fields", "CO"].contains key then .toAnnotation else .other

/-- Pairs of objects, one of each revision, that were found to be the same with all that they lead to, each with the way there: it says how much was compared. -/
abbrev Seen := Std.HashSet (Way × (Nat × Nat) × (Nat × Nat))

/-- Whether pairs of objects say the same with all that they lead to; `some` with the pairs that were met if so. A pair that was met before is the same if all
others are, so a ring ends. -/
def sameAll (before after : Revision) : (fuel : Nat) → List (Way × Object × Object) → Seen → Except Stop (Option Seen)
  | _, [], seen => .ok (some seen)
  | 0, _, _ => .error (.limit "objects to compare")
  | fuel + 1, (way, a, b) :: rest, seen =>
    let own := before.place.identifier? a
    let other := after.place.identifier? b
    let mark := own.bind (before.landmarks[·]?)
    let mark' := other.bind (after.landmarks[·]?)
    let ends (mark : Option Landmark) : Bool := match mark, way with
      | none, _ | some .onPage, .drawn | some .node, .drawn => false
      | some .onPage, way => way = .toAnnotation
      | some _, _ => true
    if ends mark || ends mark' then if own = other && mark = mark' then sameAll before after fuel rest seen else .ok none
    else
      let pair := do return (way, ← own, ← other)
      if pair.any seen.contains then sameAll before after fuel rest seen
      else
        let seen := pair.elim seen seen.insert
        let entries (place : Place) (own : Dictionary) : Dictionary := Object.byKeys (own.filter fun (_, value) => !(place.follow value matches .null))
        let parts (s t : Dictionary) : Option (List (Way × Object × Object)) :=
          let (s, t) := (entries before.place s, entries after.place t)
          if s.map (·.1) == t.map (·.1) then some ((s.zip t).map fun ((key, a), (_, b)) => (way.through key, a, b)) else none
        match before.place.follow a, after.place.follow b with
        | .array s, .array t =>
          if s.length = t.length then sameAll before after fuel ((s.zip t).map (way, ·) ++ rest) seen else .ok none
        | .dictionary s, .dictionary t => match parts s t with | some all => sameAll before after fuel (all ++ rest) seen | none => .ok none
        | .stream s x, .stream t y => match parts s t with
          | some all => if x == y then sameAll before after fuel (all ++ rest) seen else .ok none
          | none => .ok none
        | a, b => if a.saysSame b then sameAll before after fuel rest seen else .ok none

/-- A comparison, which keeps what was found to be the same. -/
abbrev Comparing := StateT Seen (Except Stop)

variable (before after : Revision) (limits : Limits)

/-- Whether two objects are the same. What was met on the way to a difference is forgotten, for nobody knows which of it is the same. -/
def areSame (a b : Object) (way : Way := .other) : Comparing Bool := do
  match ← sameAll before after limits.parts [(way, a, b)] (← get) with
  | some seen => set seen; return true
  | none => return false

/-- Whether two dictionaries are the same but for some entries. -/
def areSameBut (keys : List String) (a b : Dictionary) : Comparing Bool :=
  let without (entries : Dictionary) := entries.filter fun (key, _) => !keys.contains key
  areSame before after limits (.dictionary (without a)) (.dictionary (without b))

def isSameEntry (key : String) (a b : Dictionary) : Comparing Bool :=
  areSame before after limits ((a.lookup key).getD .null) ((b.lookup key).getD .null) (Way.other.through key)

/-! ## Fields -/

/-- What is written again when a field is filled in: its value, what it looks like with it, and when that was. -/
def filled : List String := ["V", "RV", "I", "AS", "AP", "M"]

/-- A field of one revision in the other one: by its object, or by its name where it is none. -/
def Revision.find? (revision : Revision) (field : Field) : Option Field := match field.identifier with
  | some number => (revision.fieldOf[number]?).filter (·.identifier = some number)
  | none => revision.fields.find? fun own => own.identifier.isNone && own.name == field.name

/-- Whether a field is seen anywhere, or can do something by itself. -/
def isSeen (place : Place) (field : Field) : Bool :=
  let does (entries : Dictionary) : Bool := (place.find? entries "A").isSome || (place.find? entries "AA").isSome
  does field.entries || field.widgets.any fun (identifier, widget) => does widget || match (place.find? widget "Rect").bind place.rectangle? with
    | some area => isSignatureShown place { identifier, type := "Widget", entries := widget, area }
    | none => false

/-- The signature that a field has, if it is one for a signature. -/
def signatureIn (place : Place) (field : Field) : Option Signature :=
  if field.type place == "Sig" then (field.value? place).map fun value => Signature.read place value.entries else none

/-- What it is to put a signature into a field: a time stamp of the document is no change if nobody sees it, and neither are its field and its widget
(12.8.5.2, 0xcfb427b6). A value that is no signature for this document signs nothing. -/
def signingOf? (field : Field) (isNew : Bool) : Option Change :=
  ((signatureIn after.place field).filter fun signature => signature.coversRevision after.file.bytes).map fun signature =>
    let isSeen := isSeen after.place field
    if signature.format = some .timestamp && !isSeen then .validationData
    else .signing field.name (if !isNew then .there else if isSeen then .seen else .unseen)

/-- What was done to a field that is in both revisions. -/
def changesOfField (a b : Field) : Comparing (List Change) := do
  if a.name != b.name then return [.fieldGone a.name, .fieldAdded b.name]
  let without := filled ++ ["Kids", "Parent"]
  let parent (place : Place) (entries : Dictionary) : Option (Nat × Nat) := (place.find? entries "Parent").bind place.identifier?
  -- All but what filling in changes: of the field, of what is above it in the tree, of what its own `Parent` leads to, and of its widgets.
  let (own, other) := (a.above ++ before.place.parents a.entries, b.above ++ after.place.parents b.entries)
  let mut isOther := own.length != other.length || a.widgets.map (·.1) != b.widgets.map (·.1)
  let mut isFilled := false
  let parts := (a.entries, b.entries) :: own.zip other ++ (a.widgets.map (·.2)).zip (b.widgets.map (·.2))
  for (own, other) in parts do
    if parent before.place own != parent after.place other || !(← areSameBut before after limits without own other) then isOther := true
    for key in filled do
      if !(← isSameEntry before after limits key own other) then isFilled := true
  let others := if isOther then [.other] else []
  let isPush := a.type before.place == "Btn" && a.has before.place "Pushbutton"
  if a.type before.place == "Sig" then
    let same ← areSame before after limits ((a.value? before.place).getD .null) ((b.value? after.place).getD .null)
    let signs : List Change := if (b.value? after.place).isNone then [] else [(signingOf? after b false).getD .other]
    match same, signatureIn before.place a with
    | true, _ => return (if isFilled then [.other] else []) ++ others
    | false, none => return signs ++ others
    | false, some _ => return .clearing a.name :: signs ++ others
  -- A push button has no value, and what it looks like belongs to the document.
  return (if !isFilled then [] else if isPush then [.other] else [.fieldValue a.name]) ++ others

/-- What was done to all fields. `made` has the widgets on pages that were made from a template, whose fields came with them. -/
def changesOfFields (made : List (Nat × Nat)) : Comparing (List Change) := do
  let gone := before.fields.filter fun field => (after.find? field).isNone
  let mut found := gone.map fun field => Change.fieldGone field.name
  -- The order in which they stand, and how often.
  let order (fields : List Field) (others : Revision) := (fields.filter fun field => (others.find? field).isSome).map fun field => (field.identifier, field.name)
  let numbers (all : List (Option (Nat × Nat) × String)) := all.map (·.1)
  if numbers (order before.fields after) != numbers (order after.fields before) then found := .other :: found
  for b in after.fields do
    match before.find? b with
    | some a => found := found ++ (← changesOfField before after limits a b)
    | none =>
      -- A second field with the name of one that was there has a value for that one, too.
      if before.names.contains b.name then found := found ++ [.fieldValue b.name]
      let numbers := numbersOf b
      if numbers.isEmpty || !numbers.all made.contains then found := found ++ [(signingOf? after b true).getD (.fieldAdded b.name)]
  return found

/-- What was done to the form beside its fields. Resources under names that nobody had before are for new looks of its fields, and where there was no field nothing
was there. -/
def changesOfForm : Comparing (List Change) := do
  let (a, b) := (before.form, after.form)
  let bits (place : Place) (form : Dictionary) : Bool × Bool := Form.signatures { entries := form, fields := [] } place
  let (had, has) := (bits before.place a, bits after.place b)
  let (own, other) := (partOf before.place a "DR", partOf after.place b "DR")
  let mut isSame := (!had.1 || has.1) && (!had.2 || has.2)
  let mut found : List Change := []
  if before.fields.isEmpty && !before.annotations.any (·.any (isWidget before.place)) then isSame := isSame && (← isSameEntry before after limits "XFA" a b)
  else
    isSame := isSame && (← areSameBut before after limits ["Fields", "SigFlags", "DR", "NeedAppearances"] a b)
    -- Who has made the looks of all fields says so, and who leaves it to others makes them look otherwise than the signer saw them.
    match Form.needsAppearances { entries := a, fields := [] } before.place, Form.needsAppearances { entries := b, fields := [] } after.place with
    | true, false => found := .looksMade :: found
    | false, true => isSame := false
    | _, _ => pure ()
    let isWhole (place : Place) (entries : Dictionary) (key : String) : Bool := ((place.find? entries key).map place.follow).any fun | .dictionary _ => false | _ => true
    for (key, value) in own do
      if isWhole before.place own key then isSame := isSame && (← isSameEntry before after limits key own other)
      else
        let names := partOf after.place other key
        for (name, _) in (before.place.follow value).entries do
          isSame := isSame && (← areSame before after limits (((before.place.follow value).entries.lookup name).getD .null) ((names.lookup name).getD .null) .drawn)
    if !(← isSameEntry before after limits "DR" a b) then found := .looksMade :: found
  return if isSame then found else .other :: found

/-! ## Pages and annotations -/

/-- The entries of a page with those that it has from above it, but without what leads there, without its annotations, and without the time of its last change. -/
def ofPage (place : Place) (page : Page) : Dictionary :=
  let inherited := ["Resources", "MediaBox", "CropBox", "Rotate"].filterMap fun key =>
    if (place.find? page.entries key).isSome then none else (page.above.findSome? (place.find? · key)).map (key, ·)
  page.entries.filter (fun (key, _) => !["Parent", "Annots", "LastModified"].contains key) ++ inherited

/-- What was done to the annotations of a page that is in both revisions. Those of fields have their own comparison. -/
def changesOfAnnotations (own other : List Object) : Comparing (List Change) := do
  let fieldOf (revision : Revision) (number : Nat × Nat) : Option Field := revision.fieldOf[number]?
  let numbers (place : Place) (all : List Object) : List (Nat × Nat) := all.filterMap place.identifier?
  let (had, has) := (numbers before.place own, numbers after.place other)
  let (oldOnes, newOnes) := (Std.HashSet.ofList had, Std.HashSet.ofList has)
  let mut found : List Change := []
  -- The order in which they lie on each other.
  if had.filter newOnes.contains != has.filter oldOnes.contains then found := [.annotation .modify]
  let direct (place : Place) (all : List Object) := all.filter fun object => (place.identifier? object).isNone
  let (d, e) := (direct before.place own, direct after.place other)
  if !(← areSame before after limits (.array d) (.array e)) then
    let doing : Doing := if d.length < e.length then .create else if e.length < d.length then .delete else .modify
    found := (if d.any (isWidget before.place) || e.any (isWidget after.place) then .other else .annotation doing) :: found
  for number in had do
    let a := Object.reference number.1 number.2
    let field := fieldOf before number
    if !newOnes.contains number then match field with
      | some field => if (after.find? field).isSome then found := .other :: found
      | none => found := (if isWidget before.place a then .other else .annotation .delete) :: found
    else match field, fieldOf after number with
      | some _, some _ => pure ()
      | none, none =>
        if !(← areSame before after limits a a) then
          found := (if isWidget before.place a || isWidget after.place a then .other else .annotation .modify) :: found
      | _, _ => found := .other :: found
  for number in has do
    if !oldOnes.contains number then match fieldOf after number with
      | some field => if (before.find? field).isSome then found := .other :: found
      | none => found := (if isWidget after.place (.reference number.1 number.2) then .fieldAdded "" else .annotation .create) :: found
  return found

/-- Whether a new page is one of the templates that the document had (table 257, 0xa253ed51; 12.7.7): the same but for its type, the node above it, and the
names of its fields. They can be filled in by the same update, and these come with it. -/
def fromTemplate? (templates : List Dictionary) (page : Page) (annotations : List Object) : Comparing (Option (List (Nat × Nat))) := do
  let own := ofPage after.place page
  for template in templates do
    let its := itemsOf before.place template "Annots"
    let mut isSame ← areSameBut before after limits ["Type", "TemplateInstantiated", "Parent", "Annots"] template own
    isSame := isSame && its.length = annotations.length
    let mut fillings : List (Nat × Nat) := []
    for (own, other) in its.zip annotations do
      let (a, b) := ((before.place.follow own).entries, (after.place.follow other).entries)
      let without := ["P", "T", "Parent"]
      if !(← areSameBut before after limits without a b) then
        isSame := isSame && (after.place.identifier? other).any after.fieldOf.contains && (← areSameBut before after limits (without ++ filled) a b)
        fillings := fillings ++ (after.place.identifier? other).toList
    if isSame then return some fillings
  return none

/-- The nodes of the tree of pages that say something wrong: that other pages are below them than there are, or that another node is above them. A viewer can go by
either. -/
def Revision.oddNodes (revision : Revision) : List (Nat × Nat) :=
  let place := revision.place
  let above : Std.HashMap (Nat × Nat) (Nat × Nat) := Std.HashMap.ofList (revision.nodes.flatMap fun node =>
    (itemsOf place node.entries "Kids").filterMap fun kid => do return (← place.identifier? kid, ← node.identifier))
  -- From the last node to the first, with how many pages each part has that no node has taken yet, and how deep it is.
  (revision.nodes.foldr (init := (([] : List (Nat × Nat)), ([] : List (Nat × Nat)))) fun node (found, parts) =>
    let depth := node.above.length
    let (below, others) := parts.span (·.1 > depth)
    let isPage := node.isPage place
    let count : Nat := if isPage then 1 else below.foldl (fun sum (_, own) => sum + own) 0
    let isCounted := isPage || (place.find? node.entries "Count").map place.follow == some (.integer count)
    let isBelow := (place.find? node.entries "Parent").bind place.identifier? = node.identifier.bind (above[·]?)
    (if isCounted && isBelow then found else node.identifier.toList ++ found, (depth, count) :: others)).1

/-- What was done to the pages, and the annotations on those that were made from a template. -/
def changesOfPages : Comparing (List Change × List (Nat × Nat)) := do
  let (own, other) := (before.pages.map (·.identifier), after.pages.map (·.identifier))
  let known := Std.HashSet.ofList own
  let mut found : List Change := if other.filter known.contains == own then [] else [.other]
  let mut made : List (Nat × Nat) := []
  let templates := ((before.file.namesOf "Templates").toOption.getD []).map fun (_, object) => (before.place.follow object).entries
  let befores : Std.HashMap (Nat × Nat) (Page × List Object) := Std.HashMap.ofList ((before.pages.zip before.annotations).map fun (page, all) => (page.identifier, page, all))
  for (b, annotations) in after.pages.zip after.annotations do
    match befores[b.identifier]? with
    | some (a, its) =>
      if !(← areSame before after limits (.dictionary (ofPage before.place a)) (.dictionary (ofPage after.place b))) then found := .other :: found
      found := found ++ (← changesOfAnnotations before after limits its annotations)
    | none =>
      match ← fromTemplate? before after limits templates b annotations with
      | some fillings =>
        found := .pageFromTemplate :: (fillings.filterMap (after.fieldOf[·]?)).map (fun field => .fieldValue field.name) ++ found
        made := made ++ annotations.filterMap after.place.identifier?
      | none => found := .other :: found
  let oddBefore := Std.HashSet.ofList before.oddNodes
  if after.oddNodes.any (!oddBefore.contains ·) then found := .other :: found
  let inNode := ["Kids", "Count", "Parent", "Resources", "MediaBox", "CropBox", "Rotate"]
  let nodes : Std.HashMap (Nat × Nat) Dictionary := Std.HashMap.ofList (before.nodes.filterMap fun node => node.identifier.map (·, node.entries))
  for node in after.nodes do
    if let (false, some entries) := (node.isPage after.place, node.identifier.bind (nodes[·]?)) then
      if !(← areSameBut before after limits inNode entries node.entries) then found := .other :: found
  return (found, made)

/-! ## The rest of a document -/

/-- What was done to the files that are in the document by their names, and to all other names of it. -/
def changesOfNames : Comparing (List Change) := do
  let (a, b) := (partOf before.place before.catalog "Names", partOf after.place after.catalog "Names")
  let mut found : List Change := if ← areSameBut before after limits ["EmbeddedFiles"] a b then [] else [.other]
  let own : List (ByteArray × Object) ← (before.place.namesIn a "EmbeddedFiles" : Except Fault _)
  let other : List (ByteArray × Object) ← (after.place.namesIn b "EmbeddedFiles" : Except Fault _)
  for (name, file) in own do
    match (other.find? (·.1 == name)).map (·.2) with
    | none => found := .embeddedFile .delete :: found
    | some now => if !(← areSame before after limits file now) then found := .embeddedFile .modify :: found
  if other.any fun (name, _) => !own.any (·.1 == name) then found := .embeddedFile .create :: found
  return found

/-- Metadata without what a program writes anew whenever it saves a file: the times of its last change and of theirs, and the identifier of this state of it. After
one of these names all goes that such a value can be made of, and nothing else, so that nobody can hide anything there. -/
def withoutTimes (bytes : ByteArray) : ByteArray :=
  let names := ["xmp:ModifyDate", "xmp:MetadataDate", "xmpMM:InstanceID"].flatMap fun name => [name ++ "=\"", name ++ "='", name ++ ">"].map String.toUTF8
  go names bytes.size 0 .empty
where
  isPart (c : UInt8) : Bool := isDigit c || 'a'.toUInt8 ≤ c && c ≤ 'z'.toUInt8 || 'A'.toUInt8 ≤ c && c ≤ 'Z'.toUInt8 || [0x2B, 0x2D, 0x2E, 0x3A].contains c
  go (names : List ByteArray) : (fuel pos : Nat) → ByteArray → ByteArray
    | 0, _, before => before
    | fuel + 1, pos, before => match bytes[pos]? with
      | none => before
      | some c => match if c = 'x'.toUInt8 then names.find? fun name => bytes.extract pos (pos + name.size) == name else none with
        | some name =>
          let rec ends : Nat → Nat → Nat
            | 0, at' => at'
            | fuel + 1, at' => if (bytes[at']?).any isPart then ends fuel (at' + 1) else at'
          go names fuel (ends fuel (pos + name.size)) (before ++ name)
        | none => go names fuel (pos + 1) (before.push c)

/-- Whether the metadata of the document say the same but for that. -/
def isSameMetadata (limits : Limits) : Comparing Bool := do
  let of (revision : Revision) : Option (Dictionary × ByteArray) := match (revision.place.find? revision.catalog "Metadata").map revision.place.follow with
    | some (.stream entries data) => some (entries.filter fun (key, _) => !["Length", "Filter", "DecodeParms", "DL"].contains key,
        withoutTimes (((decoded revision.place entries data limits).toOption).getD data))
    | _ => none
  match of before, of after with
  | some (a, x), some (b, y) => return x == y && (← areSame before after limits (.dictionary a) (.dictionary b))
  | _, _ => isSameEntry before after limits "Metadata" before.catalog after.catalog

/-- What was done to the catalog and to the trailer beside all that. Data for validation can come with a later version, and with the extension that they are one of
(7.12), which say nothing of what is shown. Of the trailer nothing else belongs to the document than what table 15 has, and a file gets another second
identifier with each update (14.4) and another time of its last change (table 349): that one alone says nothing that anybody signed. -/
def changesOfCatalog : Comparing (List Change) := do
  let (a, b) := (before.catalog, after.catalog)
  let information (revision : Revision) : Dictionary := partOf revision.place revision.file.trailer "Info"
  let first (revision : Revision) : Option Object := (itemsOf revision.place revision.file.trailer "ID").head?
  let mut isSame ← areSameBut before after limits ["Pages", "AcroForm", "Names", "DSS", "Extensions", "Version", "Metadata"] a b
  isSame := isSame && (← isSameMetadata before after limits)
  isSame := isSame && (← isSameEntry before after limits "Encrypt" before.file.trailer after.file.trailer)
  -- An update can give a file that had none its first identifier.
  if (first before).isSome then isSame := isSame && (← areSame before after limits ((first before).getD .null) ((first after).getD .null))
  isSame := isSame && (← areSameBut before after limits ["ModDate"] (information before) (information after))
  let mut found : List Change := []
  for key in ["DSS", "Extensions"] do
    if !(← isSameEntry before after limits key a b) then
      if (after.place.find? b key).isSome then found := [.validationData] else isSame := false
  if !(← isSameEntry before after limits "Version" a b) then
    if (compare before.place.version after.place.version).isGT then isSame := false else found := [.validationData]
  return if isSame then found else .other :: found

/-- What is different in a later revision of a document (12.8.2.2.2, 0x85f0fc72): `before` is the one that was signed. An object that is written again and says
the same, such as with its entries in another order, is no change (7.3.7: 0x1997937d, 0xbb5a3830). Something that can't be read has an unknown content, and another
reader could show it: with more of it than the signed document has nobody can tell what was changed. -/
def changes (before after : File) (limits : Limits := {}) : Except Stop (List Change) := do
  if let some fault := after.faults.find? (!before.faults.contains ·) then throw (.wrong fault)
  let before ← Revision.of before limits
  let after ← Revision.of after limits
  let all : Comparing (List Change) := do
    let (ofPages, made) ← changesOfPages before after limits
    return ofPages ++ (← changesOfFields before after limits made) ++ (← changesOfForm before after limits) ++ (← changesOfNames before after limits)
      ++ (← changesOfCatalog before after limits)
  return (← all.run' {}).eraseDups

end Pdf.Signature
