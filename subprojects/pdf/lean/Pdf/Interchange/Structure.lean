import Pdf.Gen.Constants
import Pdf.Gen.Data.Structure
import Pdf.Interchange.Metadata
import Std.Data.HashMap

/-!
# What the parts of a document are (ISO 32000-2, 14.7, 14.8.4 to 14.8.6 and annexes L and M)

A document has a tree beside its pages that says which of their content is a heading, a paragraph or a table (14.7.1: 0x60ea425a,
0x253ef281, 0x13d51bb4, 0x76a0bb96, 0x50d14c19; 14.7.2: 0x2b67430b, 0xa911d5d4).

Told to whoever writes files: 14.7.3: 0x613ef174, 0x830011ff; 14.7.5.1.1: 0x2ac58c10, 0x486805f2, 0xbe30a6f8; 14.7.5.2: 0x943f3014,
0x236d292a, 0xebc026c6, 0x884d1428, 0x0db126fd; 14.7.5.4: 0x5362faea, 0xe290fe21, 0x41ed1839; 14.7.6.3: 0xd95092f4, 0x9729eef1; 14.7.6.4,
0xa3f5dc13; 14.8.6.3: 0x62ac79a9, 0xcbe721ad; tables 354 to 356, 360 and 362: 0xc68d925c, 0x1ce03221, 0x704428db, 0x80f78af6, 0xdf803712,
0x83edae25, 0xdf323e2f.
-/

namespace Pdf

namespace Structure

/-- What something in the tree is found by: a sequence of a page, a form or an annotation by its number, or a whole object. -/
inductive ContentItem where
  /-- A marked-content sequence with its number (14.7.5.2: 0xfe1ef6f6, 0x2042a7e7): in a stream of its own (table 357: 0x32a9a331,
  0x101b6a2c), or in that of the page. `owner` is the object that the stream belongs to, such as the annotation whose appearance it is
  (0xc0a7724b). -/
  | sequence (page stream : Option (Nat × Nat)) (number : Nat) (owner : Option (Nat × Nat) := none)
  /-- An annotation or an XObject (14.7.5.3, 0x70b6750c). -/
  | object (page : Option (Nat × Nat)) (identifier : Nat × Nat)
deriving Repr, DecidableEq, Inhabited

/-- An element of the tree (0x0f8c4089; table 355), with its type as it stands there and as one of the standard ones. -/
inductive Element where
  | mk (identifier : Option (Nat × Nat)) (type : String) (namespace' : Option (Nat × Nat)) (entries : Dictionary)
      (kids : List (Element ⊕ ContentItem))

namespace Element

def identifier : Element → Option (Nat × Nat) | mk identifier .. => identifier
def type : Element → String | mk _ type .. => type
def namespace' : Element → Option (Nat × Nat) | mk _ _ own .. => own
def entries : Element → Dictionary | mk _ _ _ entries _ => entries
def kids : Element → List (Element ⊕ ContentItem) | mk _ _ _ _ kids => kids

end Element

/-- What some objects of `K` are (14.7.2, 0xdf78db3e; 14.7.5.1.1: 0xfb26da04, 0x98aabac7; 14.7.5.1, 0x18aace1c; table 355: 0x0c7942d3,
0x637ee9ed, 0x9b407c2a): an element, a number, or a dictionary that says which one it is. The page of an item is the one that is said
nearest to it (tables 355, 357 and 358: 0xbaec12b9, 0x0a35f978, 0x1abf2166, 0x9ee608a0, 0x6d3db87d). -/
def readKids (place : Place) (limits : Limits) (objects : List Object) : Except Stop (List (Element ⊕ ContentItem)) :=
  let step (page : Option (Nat × Nat)) (object : Object) : Except Stop (Step (Option (Nat × Nat)) (Element ⊕ ContentItem)) := .ok <|
    match place.follow object with
    | .integer n => ((Object.integer n).natural?.map fun number => .single (.inr (.sequence page none number))).getD .nothing
    | .dictionary entries =>
      let own := ((place.find? entries "Pg").bind place.identifier?) <|> page
      match nameIn ((place.find? entries "Type").map place.follow) with
      | "MCR" => match (Gen.MarkedContentReference.get place entries Gen.MarkedContentReference.MCID).bind Object.natural? with
        | some number =>
          let of (entry : Entry) : Option (Nat × Nat) := (entry.own? place entries).bind place.identifier?
          .single (.inr (.sequence own (of Gen.MarkedContentReference.Stm) number (of Gen.MarkedContentReference.StmOwn)))
        | _ => .nothing
      | "OBJR" => match (place.find? entries "Obj").bind place.identifier? with
        | some identifier => .single (.inr (.object own identifier))
        | none => .nothing
      | _ =>
        let kids := match (place.find? entries "K").map place.follow with
          | some (.array items) => items
          | some _ => (place.find? entries "K").toList
          | none => []
        .around (kids.map (own, ·)) fun kids =>
          .inl (.mk (place.identifier? object) (nameIn ((place.find? entries "S").map place.follow))
            ((place.find? entries "NS").bind place.identifier?) entries kids)
    | _ => .nothing
  place.nested limits "elements of a structure" .copied step (objects.map (none, ·))

/-- What the maps of roles say of a type, in the namespace of its element or in that of the root: another type, and the namespace that this
one is in. -/
abbrev Roles := Std.HashMap (String × Option (Nat × Nat)) (String × Option (Nat × Nat))

/-- The tree of a document. -/
structure Tree where
  place : Place
  root : Dictionary
  roles : Roles := {}

  /-- The elements below its root (14.7.2, 0x42d3adce; table 354: 0x6ad7e8aa, 0x8b52b5a4). -/
  elements : List Element
  /-- Whether the document says that it is tagged by the rules of 14.8 (0x6dc48e63), that it has properties of users, and that some tags are
  doubtful. -/
  isTagged : Bool
  hasUserProperties : Bool
  isDoubtful : Bool

end Structure

/-- All maps of roles, that of the root and those of the namespaces (tables 354 and 356: 0x275b589a, 0xfc67312b, 0xab4933d0, 0x24c4f1f8;
14.8.6.2: 0xf354ec6f, 0x427df1bf). -/
def Structure.rolesOf (place : Place) (root : Dictionary) : Roles :=
  let add (space : Option (Nat × Nat)) (entries : Dictionary) (key : String) (all : Roles) : Roles :=
    ((((place.find? entries key).map place.follow).map Object.entries).getD []).foldl (init := all) fun all (type, value) =>
      match place.follow value with
      | .name name => all.insertIfNew (type, space) (name, none)
      | .array [name, target] => all.insertIfNew (type, space) (nameIn (some (place.follow name)), place.identifier? target)
      | _ => all
  place.objects.foldl (init := add none root "RoleMap" {}) fun all identifier object => add (some identifier) object.entries "RoleMapNS" all

/-- Table 29, 0xb4789340. -/

def File.structure? (file : File) (limits : Limits := {}) : Except Stop (Option Structure.Tree) := do
  let place := file.place
  let some object := place.find? file.catalog "StructTreeRoot" | return none
  let root := (place.follow object).entries
  let own := ((Gen.Catalog.get place file.catalog Gen.Catalog.MarkInfo).map Object.entries).getD []
  let get := Gen.MarkInformation.get place own
  let kids := match (place.find? root "K").map place.follow with
    | some (.array items) => items
    | some _ => (place.find? root "K").toList
    | none => []
  return some { place, root, roles := Structure.rolesOf place root, isTagged := flagOf (get Gen.MarkInformation.Marked)
                hasUserProperties := flagOf (get Gen.MarkInformation.UserProperties), isDoubtful := flagOf (get Gen.MarkInformation.Suspects)
                elements := (← Structure.readKids place limits kids).filterMap fun | .inl element => some element | .inr _ => none }

namespace Structure

mutual

/-- An element and all below it with those above each, the nearest first, in logical order: first an element and then what is in it
(14.8.2.5.1, 0x9168f5be). -/
def Element.all (above : List Element := []) : Element → List (Element × List Element)
  | .mk identifier type space entries kids =>
    let self := Element.mk identifier type space entries kids
    (self, above) :: Element.allOf (self :: above) kids

def Element.allOf (above : List Element) : List (Element ⊕ ContentItem) → List (Element × List Element)
  | [] => []
  | .inl element :: rest => element.all above ++ Element.allOf above rest
  | .inr _ :: rest => Element.allOf above rest

end

def Tree.all (tree : Tree) : List (Element × List Element) := tree.elements.flatMap (·.all)

mutual

/-- What an element has of the content, and what those in it have, each item with the elements that it is in, the nearest first. This is the
logical order too, so what is in an element comes before what stands behind that (14.8.2.5.1, 0x9168f5be). -/
def Element.items (above : List Element := []) : Element → List (ContentItem × List Element)
  | .mk identifier type space entries kids => Element.itemsOf (.mk identifier type space entries kids :: above) kids

def Element.itemsOf (above : List Element) : List (Element ⊕ ContentItem) → List (ContentItem × List Element)
  | [] => []
  | .inl element :: rest => element.items above ++ Element.itemsOf above rest
  | .inr item :: rest => (item, above) :: Element.itemsOf above rest

end

/-- All items of a tree in logical order. -/
def Tree.items (tree : Tree) : List (ContentItem × List Element) := tree.elements.flatMap (·.items)

/-- An element by its name (table 354). -/
def Tree.named? (tree : Tree) (name : ByteArray) : Except Fault (Option (Nat × Nat)) := do
  return ((← tree.place.namesIn tree.root "IDTree").lookup name).bind tree.place.identifier?

/-- The element that a sequence or an object belongs to, by the tree of numbers (14.7.5.4: 0x47639a83, 0xb0fa9064, 0x904d0955, 0x05a90b6a,
0x8352b034, 0x6199b1ff, 0xdac8ade2, 0xbcba4a33, 0x1a253308, 0x71634aa8, 0xf74538be, 0x4dfcff9a, 0x9af16787, 0xbda30daf, 0xa23d3bf1; table
354: 0x7a4cfd55, 0x0faeb842, 0xc05cfc69, 0x2cb53193). `entries` are those of the object itself, or of the page or the form whose stream has
the sequence. A form is one item, or has sequences that are (table 93, 0xf3d55f37). -/
def Tree.parentOf? (tree : Tree) (entries : Dictionary) (sequence : Option Nat) : Except Fault (Option (Nat × Nat)) := do
  let numbers ← tree.place.numbersIn tree.root "ParentTree"
  let own (name : String) : Option Object := match (tree.place.find? entries name).map tree.place.follow with
    | some (.integer n) => numbers.lookup n
    | _ => none
  return match sequence with
    | none => (own "StructParent").bind tree.place.identifier?
    | some n => match (own "StructParents").map tree.place.follow with
      | some (.array items) => (items[n]?).bind tree.place.identifier?
      | _ => none

/-! ## What the type of an element is (14.7.3, 14.7.4, 14.8.6) -/

/-- Which list of types an element is of in the end. -/
inductive Space where
  /-- `http://iso.org/pdf/ssn` (14.8.6.1: 0xe2dabb8d, 0xc58453f4), that of all elements that say nothing (table 355, 0xbfe3a8d2). -/
  | older
  /-- `http://iso.org/pdf2/ssn` (0x18c0417b). -/
  | newer
  /-- MathML, which needs no other name (14.8.6.3: 0x3d20cdb7, 0xd685f4ec). -/
  | math
  | other (name : String)
deriving Repr, DecidableEq, Inhabited

/-- The name of a namespace (14.7.4.2: 0xe7673cca, 0x63b07dfb). -/
def Tree.spaceOf (tree : Tree) (identifier : Option (Nat × Nat)) : Space := match identifier with
  | none => .older
  | some identifier =>
    match textOf? (Gen.Namespace.get tree.place ((tree.place.objects[identifier]?.map Object.entries).getD []) Gen.Namespace.NS) with
    | some "http://iso.org/pdf/ssn" => .older
    | some "http://iso.org/pdf2/ssn" => .newer
    | some "http://www.w3.org/1998/Math/MathML" => .math
    | name => .other (name.getD "")

/-- The file that says what is in a namespace, if it names one (table 356, 0xc2ea9e42): a schema, for whoever checks elements of a type that
is none of the standard ones. -/
def Tree.schema? (tree : Tree) (identifier : Nat × Nat) : Option FileSpecification :=
  (Gen.Namespace.get tree.place ((tree.place.objects[identifier]?.map Object.entries).getD []) Gen.Namespace.Schema).bind
    tree.place.fileSpecification?

/-- What an element is called, for people (table 355, 0xc1408298). -/
def Tree.title? (tree : Tree) (element : Element) : Option String :=
  textOf? (Gen.StructureElement.get tree.place element.entries Gen.StructureElement.T)

/-- `H` with a number from 1 on, without zeros before it (table 366, 0xa8ba6079). -/
def headingLevel? (type : String) : Option Nat := match type.toList with
  | 'H' :: first :: rest =>
    if first != '0' && (first :: rest).all Char.isDigit then some ((first :: rest).foldl (fun n c => 10 * n + (c.toNat - 48)) 0) else none
  | _ => none

/-- The types of tables 364 to 375. -/
def standardTypes : List StructureType :=
  Gen.documentStructureTypes ++ Gen.groupingStructureTypes ++ Gen.blockStructureTypes ++ Gen.subBlockStructureTypes
      ++ Gen.inlineStructureTypes ++ Gen.rubyStructureTypes ++ Gen.listStructureTypes ++ Gen.tableStructureTypes
    ++ Gen.captionStructureTypes ++ Gen.figureStructureTypes ++ Gen.formulaStructureTypes ++ Gen.artifactStructureTypes

/-- Whether a namespace has a type (annex M): the older one has what the newer one has not, and lacks what only that has. In a tagged
document each element is of one of these (14.8.6.2, 0x67d81ded). -/
def isStandard (space : Space) (type : String) : Bool :=
  let isIn (all : List (String × Option Nat)) : Bool := all.any fun (name, greater) => match greater with
    | none => name == type
    | some n => (headingLevel? type).any (n < ·)
  let isKnown := standardTypes.any (·.name == type) || (headingLevel? type).isSome
  match space with
  | .newer => isKnown && type != "Hn"
  | .older => isIn Gen.onlyInOlderNamespace || isKnown && type != "Hn" && !isIn Gen.onlyInNewerNamespace
  | .math => true
  | .other _ => false

theorem Roles.size_erase_lt {left : Roles} {one : String × Option (Nat × Nat)} (is : left.contains one = true) :
    (left.erase one).size < left.size := by
  have some : 0 < left.size := by
    rcases Nat.eq_zero_or_pos left.size with none | some
    · have empty : left.isEmpty = true := by rw [Std.HashMap.isEmpty_eq_size_eq_zero]; simp [none]
      rw [Std.HashMap.contains_of_isEmpty empty] at is
      contradiction
    · exact some
  rw [Std.HashMap.size_erase, ite_eq_left (Std.HashMap.contains_iff_mem.mp is)]
  omega

/-- The type of an element after the maps of roles (14.7.3: 0x7713e435, 0xa0001fc2, 0x3b8fa123, 0x9d8e8d6c, 0x1fe376e4; 14.8.6.1,
0xaee07cc7; 14.8.6.2, 0xf22e2669; 14.8.4.1, 0xae1e901b): one that is mapped always is, also if it is a standard one. From then on each step
goes from a name to another one, in the same namespace or in another, up to a standard type or one that was there before (14.7.3, remark 2:
0xc09cd50c). -/
def Tree.role (tree : Tree) (element : Element) : String × Space :=
  let (type, space) := go tree.roles (element.type, element.namespace')
  (type, tree.spaceOf space)
where
  /-- `left` has the steps that were not taken yet. -/
  go (left : Roles) (one : String × Option (Nat × Nat)) : String × Option (Nat × Nat) :=
    if is : left.contains one then
      have := Roles.size_erase_lt is
      match left[one]? with
      | some next => if isStandard (tree.spaceOf next.2) next.1 then next else go (left.erase one) next
      | none => one
    else one
  termination_by left.size

/-- How an element stands on a page: a type that can be a part of a line is that inside of a block, and a block elsewhere, and others are
always blocks (14.8.4.1: 0x0b931d13, 0x3704476f, 0xff8760b6). -/
inductive Level where
  | document
  | grouping
  | block
  | inline
  /-- The parts of lists, tables and the like. -/
  | inner
deriving Repr, DecidableEq, Inhabited

def levelOf (type : String) (above : List String) : Level :=
  let levels : List StandardLevel := if (headingLevel? type).isSome then [.block]
    else ((standardTypes.find? (·.name == type)).map (·.levels)).getD
      (if ["Quote", "Note", "Reference", "BibEntry", "Code"].contains type then [.inline] else [.grouping])
  let blocks := ["P", "H", "Title", "Sub", "Lbl", "LBody", "TH", "TD", "Caption"]
  let isInBlock := above.any fun one => blocks.contains one || (headingLevel? one).isSome
  if .document ∈ levels then .document
  else if .inline ∈ levels && isInBlock then .inline
  else if .block ∈ levels || .inline ∈ levels then .block
  else if .grouping ∈ levels then .grouping
  else .inner

mutual

/-- What an element is for who makes another document of it (table 365: 0x07b9f7fa, 0x6ce02ddd): a `NonStruct` says nothing, so its kids
stand in its place. -/
def Tree.exportedAs (tree : Tree) : Element → List (Element ⊕ ContentItem)
  | .mk identifier type space entries kids =>
    let self := Element.mk identifier type space entries kids
    if (tree.role self).1 == "NonStruct" then tree.exported kids else [.inl self]

/-- The same for what is in one. -/
def Tree.exported (tree : Tree) : List (Element ⊕ ContentItem) → List (Element ⊕ ContentItem)
  | [] => []
  | .inl kid :: rest => tree.exportedAs kid ++ tree.exported rest
  | .inr item :: rest => .inr item :: tree.exported rest

end

/-! ## Which element can be in which (14.8.4.2, annex L) -/

/-- Whether an element can have another one inside (L, 0x1d98c880; 14.8.4.2, 0xd9ea48a9; 14.8.4.3: 0x819a876f, 0x390bd0ff), and how often.
`kids` are the names of all that is in it, and `above` the types above it: `Part`, `Div` and `NonStruct` can have what the element above
them can have (table 365: 0x31ecd818, 0x1aa205e5, 0xfb07f08e, 0x01f589c1, 0x49a8f21a, 0x0048652c). -/
def canHave (type : String) (above : List String) (kid : String) (count : Nat) (parentIsGrouping : Bool) : Bool :=
  let plain (type : String) : String := if (headingLevel? type).isSome then "Hn" else type
  let isPassing (type : String) : Bool := ["Part", "Div", "NonStruct"].contains type
  let outer := if isPassing type then (above.find? (!isPassing ·)).getD type else type
  match (Gen.structureRelations.find? (·.name == plain outer)).bind (·.children.lookup (plain kid)) with
  | some .any | some .asDescribed | some .inRuby | some .inWarichu => true
  | some .atMostOnce | some .once => count ≤ 1
  | some .whereGrouping => parentIsGrouping
  | none => false

/-- What is wrong with the kids of an element beside that: a caption is the first or the last (tables 370 to 372: 0x92d1841b, 0x2384eee7,
0x837d97e6), a ruby and a warichu have their three parts in order (table 369: 0xde5d0cb2, 0xcfb996a1), a heading without a number is alone
and first (table 366: 0x18618fa8, 0x0178ae39), where one kid is a part of a block all are (table 367, 0xd83caa83), a title is there once
(table 366, 0x18fe6f44), and nested lists are in the list itself or in a division (14.8.4.8.2, 0x9ffba757). -/
def kidProblems (type : String) (kids : List String) : List String :=
  let isAtEnd (name : String) : Bool := !(kids.drop 1).dropLast.contains name && kids.count name ≤ 1
  let isHeading (name : String) : Bool := name == "H" || (headingLevel? name).isSome
  (if kids.contains "Caption" && !isAtEnd "Caption" then ["Caption"] else [])
    ++ (if type == "Ruby" && ![["RB", "RT"], ["RB", "RP", "RT", "RP"]].contains kids then ["Ruby"] else [])
    ++ (if type == "Warichu" && kids != ["WP", "WT", "WP"] then ["Warichu"] else [])
    ++ (if kids.contains "H" && (kids.head? != some "H" || (kids.filter isHeading).length > 1) then ["H"] else [])
    ++ (if kids.contains "Sub" && kids.any (!["Sub", "Lbl"].contains ·) then ["Sub"] else [])
    ++ (if kids.count "Title" > 1 then ["Title"] else [])
    ++ (if type == "LI" && kids.contains "L" then ["L"] else [])

/-- Whether a link leads to one goal only, as it has to where several annotations are in it (issue #133: 0x7524c46c, 0x06a31037,
0xf7c9f069; 14.8.4.7.2): all of them have the same action, destination and action of Web Capture. No other link is in it. -/
def Tree.isOneLink (tree : Tree) (link : Element) : Bool :=
  let goal (entries : Dictionary) : List (Option Object) :=
    ["A", "Dest", "PA"].map fun key => (tree.place.find? entries key).map tree.place.follow
  let goals := link.items.filterMap fun
    | (.object _ identifier, _) => (tree.place.objects[identifier]?).map (goal ·.entries)
    | _ => none
  !link.kids.any (fun | .inl kid => (tree.role kid).1 == "Link" | .inr _ => false) && goals.all fun own => some own == goals.head?

/-- Whether the headings of a logical document are of two kinds, `H` and `Hn` (14.8.4.3, 0x390bd0ff): those in another document in it have their own. -/
def Tree.mixesHeadings (tree : Tree) (document : Element) : Bool :=
  let isDocument (one : Element) : Bool := ["Document", "DocumentFragment"].contains (tree.role one).1
  let own := (document.all.filter fun (_, above) => !(above.dropLast.any isDocument)).map fun (one, _) => (tree.role one).1
  own.contains "H" && own.any fun type => (headingLevel? type).isSome

/-- All elements of a tree that are not where they can be, or whose namespace is none of those that the root lists (table 354, 0x96a22134),
each with what is wrong. -/
def Tree.problems (tree : Tree) : List (Element × List String) :=
  let listed : List (Nat × Nat) := match (tree.place.find? tree.root "Namespaces").map tree.place.follow with
    | some (.array items) => items.filterMap tree.place.identifier?
    | _ => []
  tree.all.filterMap fun (element, above) =>
    let name (element : Element) : String := (tree.role element).1
    let (own, outer) := (name element, above.map name)
    let kids := element.kids.map fun | .inl kid => name kid | .inr _ => contentItem
    let plain := kids.filter (· != contentItem)
    let isGrouping := [Level.document, .grouping].contains (levelOf own outer) || plain.any fun kid => levelOf kid [] == .grouping
    let wrong := kids.eraseDups.filter fun kid => (tree.role element).2 == .newer && !canHave own outer kid (kids.count kid) isGrouping
    let unknown := if tree.isTagged && !isStandard (tree.role element).2 own then [own] else []
    let space := if element.namespace'.all listed.contains then [] else ["NS"]
    let link := if own != "Link" || tree.isOneLink element then [] else ["Link"]
    let headings := if ["Document", "DocumentFragment"].contains own && tree.mixesHeadings element then ["H"] else []
    let all := (unknown ++ wrong ++ kidProblems own plain ++ space ++ link ++ headings).eraseDups
    if all.isEmpty then none else some (element, all)

/-! ## Attributes (14.7.6) -/

/-- An attribute object with its owner and its number of revision (14.7.6.1: 0x28540f24, 0x08af455d, 0x5b7ba384; tables 355 and 360:
0xd2ae7a4b, 0x0416825b): the name of `O`, or the namespace that `NS` leads to, and for some names both are the same (14.7.4.2: 0x1647ec27,
0x03c8c323). -/
structure Attributes where
  owner : String
  entries : Dictionary
  revision : Nat := 0
  /-- Whether it came through a class. -/
  isOfClass : Bool := false
deriving Inhabited

/-- Things of which each can have a number behind it (14.7.6.3: 0xe7ed4347, 0x30c0794e, 0x825c91dd, 0x84c1cc42, 0x1995db60; table 355:
0x31c9db8f, 0xeee4cbcd). -/
def withRevisions (place : Place) : List Object → List (Object × Nat)
  | [] => []
  | [object] => [(object, 0)]
  | object :: next :: rest => match place.follow next with
    | .integer n => (object, n.toNat) :: withRevisions place rest
    | _ => (object, 0) :: withRevisions place (next :: rest)

def attributeList (place : Place) (object : Option Object) : List (Object × Nat) := match object with
  | none => []
  | some object => match place.follow object with | .array items => withRevisions place items | _ => [(object, 0)]

/-- All attribute objects of an element: its own (0x42230aae) and those of its classes (14.7.6.2: 0x70af3dc4, 0x737e7ad7, 0x146407c5,
0x05cf26ff, 0x31838876, 0x1aa801fa; table 354, 0x7ccdfe2c), in the order in which they count: the last first, and its own before the others
(0x0f56d5c9, 0x69e2b8fd, 0x7c791290). -/
def Tree.attributes (tree : Tree) (element : Element) : List Attributes :=
  let place := tree.place
  let of (isOfClass : Bool) : Object × Nat → Option Attributes := fun (object, revision) =>
    let entries := (place.follow object).entries
    let get := Gen.AttributeObject.get place entries
    let owner := match nameIn (get Gen.AttributeObject.O) with
      | "NSO" => match tree.spaceOf ((place.find? entries "NS").bind place.identifier?) with
        | .other name => name
        | .math => "http://www.w3.org/1998/Math/MathML"
        | .older => "http://iso.org/pdf/ssn"
        | .newer => "http://iso.org/pdf2/ssn"
      | name => name
    if entries.isEmpty then none else some { owner, entries, revision, isOfClass }
  let classes := (((place.find? tree.root "ClassMap").map place.follow).map Object.entries).getD []
  let ofClasses := (attributeList place (place.find? element.entries "C")).flatMap fun (name, revision) => match place.follow name with
    | .name name => (attributeList place (place.find? classes name)).map fun (object, _) => (object, revision)
    | _ => []
  ((attributeList place (place.find? element.entries "A")).filterMap (of false)).reverse ++ (ofClasses.filterMap (of true)).reverse

/-- Attribute objects that were made for an older state of an element (14.7.6.3: 0x12da058c, 0xd13694fa, 0x8f8bf797; table 355,
0x39613ecb). -/
def Tree.outdated (tree : Tree) (element : Element) : List Attributes :=
  let own := match (tree.place.find? element.entries "R").map tree.place.follow with | some (.integer n) => n.toNat | _ => 0
  (tree.attributes element).filter (·.revision < own)

/-- What a user has written at an element (14.7.6.4: 0x974fd94e, 0x2b4e570e, 0x7bb3135c; table 362: 0xfc3a3bb6, 0xcbb9e1f7, 0x1c2d6ef6,
0xd893577a): names with a value, how that is to be shown where it says it, and whether nobody sees it. -/
structure UserProperty where
  name : String
  value : Object
  shown : String
  isHidden : Bool

def Tree.userProperties (tree : Tree) (element : Element) : List UserProperty :=
  let place := tree.place
  ((tree.attributes element).filter (·.owner == "UserProperties")).flatMap fun one =>
    match Gen.UserProperties.get place one.entries Gen.UserProperties.P with
    | some (.array items) => items.map fun item =>
      let get := Gen.UserProperty.get place (place.follow item).entries
      let value := (get Gen.UserProperty.V).getD .null
      let plain := match value with
        | .string bytes => textOf bytes
        | .integer n => toString n
        | .real x => toString x
        | .boolean b => toString b
        | _ => ""
      { name := (textOf? (get Gen.UserProperty.N)).getD "", value, shown := (textOf? (get Gen.UserProperty.F)).getD plain
        isHidden := flagOf (get Gen.UserProperty.H) }
    | _ => []

/-! ## Standard attributes (14.8.5) -/

/-- The owners of table 376 whose attributes every program knows. -/
def commonOwners : List String := ["Layout", "List", "PrintField", "Table", "Artifact"]

/-- Whether an owner has the attributes of one of the common ones: it is that one, or none of the five (14.8.5.4.1, 0x3c21f636; 14.8.5.5,
0x381a8490; 14.8.5.6, 0xcf467786; 14.8.5.7, 0x862bf10d; 14.8.5.8, 0x6fe3c7c2). -/
def mayOwn (common owner : String) : Bool := owner == common || !commonOwners.contains owner

/-- Whether an attribute goes down the tree: what its row says in tables 382 to 385, and for the layout in table 377. -/
def isInheritable (common name : String) : Bool :=
  let rows (table : Table) : Bool := table.entries.any fun entry =>
    entry.key == .name name && entry.needs.any fun | .inheritable => true | _ => false
  match common with
  | "Layout" => (Gen.layoutAttributes.find? (·.name == name)).any (·.isInheritable)
  | "List" => rows Gen.ListAttributes
  | "PrintField" => rows Gen.PrintFieldAttributes
  | "Table" => rows Gen.TableAttributes
  | "Artifact" => rows Gen.ArtifactAttributes
  | _ => false

/-- The value of an attribute of one of the common owners (14.8.5.1, 0x7bb44577; 14.8.5.2: 0xf1bc5530, 0x9b2416a9; 14.8.5.3: 0x73639b74,
0x35d98369; `mayOwn`): for a format that has owners of its own these come first, then the common one of the element, then those of its
classes, and for one that goes down the tree what the element above has. -/
def Tree.attribute? (tree : Tree) (forFormat : List String) (common name : String) : (above : List Element) → Element → Option Object
  | above, element =>
    let all := tree.attributes element
    let find (isGood : Attributes → Bool) : Option Object := (all.filter isGood).findSome? fun one =>
      (tree.place.find? one.entries name).map tree.place.follow
    let isOfFormat (one : Attributes) : Bool := forFormat.contains one.owner && mayOwn common one.owner
    let own := find (fun one => !one.isOfClass && isOfFormat one) <|> find (fun one => !one.isOfClass && one.owner == common)
      <|> find (fun one => one.isOfClass && (isOfFormat one || one.owner == common))
    own <|> match isInheritable common name, above with
      | true, parent :: rest => tree.attribute? forFormat common name rest parent
      | _, _ => none

end Structure

end Pdf
