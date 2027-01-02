import Mp4.Box
import Std.Data.HashMap

/-!
# Items (ISO/IEC 14496-12, 8.11)

A `MetaBox` has items: pieces of data with a number, a type, properties, and references to each other. A file with a still image has nothing else. `Meta` is what such a box says, and `Meta.bytes` finds the
data of an item, which can be in several pieces, in the box itself, in other items or in another file.
-/

namespace Mp4

open Raster Raster.Sdl Gen.Iso14496_12

/-! ## Where data are (8.7.2) -/

/-- What a data reference names. -/
inductive Source where
  /-- The file in which it stands. -/
  | own
  /-- Something with a URL, or with a URN and perhaps a URL. -/
  | elsewhere (name : Option ByteArray) (location : ByteArray)
  /-- The payload of the `IdentifiedMediaDataBox` with a number. -/
  | identified (number : Nat)
  /-- The one whose number is that of the movie fragment around what asks. -/
  | ofFragment
  /-- An entry of a type that is not known here. -/
  | other (type : Nat)
deriving DecidableEq, Inhabited

/-- An entry of the table (8.7.2.2). The lowest flag says that the data are in the same file, and then nothing else is there (8.7.2.3). [ISO/IEC 14496-12: 8.7.2.1/5; 8.7.2.3/3 to 7] -/
def Box.source (own : Box) (data : ByteArray) : Source :=
  -- One with another version still has its number (4.2.2).
  if !isKnown DataEntryBaseBox (own.version data) then .other own.type
  else if own.type == code "url " || own.type == code "urn " then
    if own.flags data % 2 = 1 then .own
    else if own.type == code "url " then .elsewhere none (((own.read data DataEntryUrlBox).map (·.get DataEntryUrlBox.location)).getD .empty)
    else match own.read data DataEntryUrnBox with
      | some fields => .elsewhere (some (fields.get DataEntryUrnBox.name)) (fields.get DataEntryUrnBox.location)
      -- The location is optional there (8.7.2.3).
      | none => .elsewhere ((Layout.zeroFrom data (own.stop - (own.payload + 4)) (own.payload + 4)).map (data.extract (own.payload + 4))) .empty
  else if own.type == code "imdt" then .identified (((own.read data DataEntryImdaBox).map (·.get DataEntryImdaBox.imda_ref_identifier)).getD 0)
  else if own.type == code "snim" then .ofFragment
  else .other own.type

/-- The table of a `DataInformationBox` (8.7.1.1, units 1 and 2; 8.7.2.1, units 1 to 4), whose entries have the numbers 1, 2 and so on. There are as many as it says itself, and a box behind them is none (8.7.2.3, units 1 and 2).
[ISO/IEC 14496-12: 8.7.1.2/1; 8.7.2.1/2; 8.7.2.3/1, 2] -/
def Box.sources (own : Box) (data : ByteArray) : List Source := match known? (own.inside data).all data "dref" DataReferenceBox with
  -- Version, flags and the number of entries stand before them.
  | some table => ((table.inside data 8).all.take (bigEndian data (table.payload + 4) 4)).map (·.source data)
  | none => []

/-! ## What a `MetaBox` says -/

/-- A piece of an item (8.11.3.2.4). -/
structure Extent where
  /-- Which of the item's references of type `iloc` it is about, for a piece of another item. Without the field it is the first one (8.11.3.2.3). -/
  reference : Nat := 1
  offset : Nat
  /-- 0 for all up to the end. -/
  length : Nat
deriving Repr, DecidableEq, Inhabited

/-- Where an item is (8.11.3). [ISO/IEC 14496-12: 8.11.3.4/7] -/
structure Location where
  /-- 0: in a file; 1: in the `ItemDataBox`; 2: in other items (8.11.3.2.2). -/
  method : Nat := 0
  /-- 0 for the same file, or the number of an entry of the data references. -/
  source : Nat := 0
  /-- What is added to each offset. -/
  base : Nat := 0
  extents : List Extent
deriving Repr, DecidableEq, Inhabited

/-- What an item is (8.11.6). -/
structure ItemInfo where
  id : Nat
  /-- 0, or the number of an entry of the `ItemProtectionBox`. -/
  protection : Nat := 0
  /-- Four characters. The first two versions of the box have none, and items with a MIME type. -/
  type : Nat := code "mime"
  name : ByteArray := .empty
  contentType : ByteArray := .empty
  contentEncoding : ByteArray := .empty
  uriType : ByteArray := .empty
  /-- Whether it is no part of what is shown (8.11.6.1). -/
  isHidden : Bool := false
  /-- What version 1 has more, for the delivery of files. -/
  extension? : Option Fields := none
deriving Inhabited

/-- References of one type from an item to others (8.11.12). -/
structure Reference where
  type : Nat
  from_ : Nat
  to : List Nat
deriving Repr, DecidableEq, Inhabited

/-- That an item has a property (8.11.14). -/
structure Association where
  /-- Whether nobody may read the item who does not know the property. -/
  isEssential : Bool
  /-- Its place in the list of properties, from 1. With 0 there is none. -/
  index : Nat
deriving Repr, DecidableEq, Inhabited

/-- Items, tracks and other groups that have something to do with each other (8.15). -/
structure Group where
  type : Nat
  id : Nat
  entities : List Nat
deriving Repr, DecidableEq, Inhabited

/-- What a `MetaBox` says. What is missing in a file is missing here. -/
structure Meta where
  box : Box
  /-- What the items are about: `pict` for images (8.4.3). -/
  handler : Option Nat := none
  primary : Option Nat := none
  sources : List Source := []
  locations : List (Nat × Location) := []
  infos : List ItemInfo := []
  protections : List Box := []
  references : List Reference := []
  properties : List Box := []
  associations : List (Nat × List Association) := []
  /-- The `ItemDataBox`. -/
  itemData : Option Box := none
  groups : List Group := []
  /-- The boxes in it, all of them. -/
  boxes : List Box := []
  /-- Whether there are bytes behind them that are none. -/
  isTorn : Bool := false
  /-- By their numbers, for a file can have many. -/
  locationOf : Std.HashMap Nat Location := {}
  infoOf : Std.HashMap Nat ItemInfo := {}
  associationsOf : Std.HashMap Nat (List Association) := {}
deriving Inhabited

/-! ## Its boxes -/

/-- The places of items by their numbers, from `iloc` (8.11.3.1, unit 1; 8.11.3.4, units 5 and 6). It says first how many bytes each of its fields has: none, 4 or 8 (8.11.3.2.1, units 1 and 2; 8.11.3.4, units 1 to 4), and with any
other number of them nobody knows what it says. A field without bytes is 0 (units 9 and 10; 8.11.3.2.5, unit 1). Each item has one extent or more (8.11.3.4, unit 11), so what has none is nowhere.
[ISO/IEC 14496-12: 8.11.3.2.1/1, 2; 8.11.3.2.5/1; 8.11.3.4/1 to 6, 9 to 11] -/
def locationsOf (own : Fields) : List (Nat × Location) :=
  if ![ItemLocationBox.offset_size, ItemLocationBox.length_size, ItemLocationBox.base_offset_size, ItemLocationBox.index_size].all fun size => [0, 4, 8].contains (own.get size) then []
  else (own.get ItemLocationBox.i).filterMap fun item =>
    let extents := (item.get ItemLocationBox.j).map fun part => {
      reference := (part.get? ItemLocationBox.item_reference_index).getD 1
      offset := part.get ItemLocationBox.extent_offset
      length := part.get ItemLocationBox.extent_length }
    if extents.isEmpty then none else some (item.get ItemLocationBox.item_ID, {
      method := item.get ItemLocationBox.construction_method
      source := item.get ItemLocationBox.data_reference_index
      base := item.get ItemLocationBox.base_offset
      extents })

/-- `infe` (8.11.6.2). [ISO/IEC 14496-12: 8.11.1.1/18; 8.11.6.1/3, 10, 12 to 14, 27, 29; 8.11.6.3/1 to 5, 7, 8] -/
def infoOf (box : Box) (data : ByteArray) (own : Fields) : ItemInfo where
  id := own.get ItemInfoEntry.item_ID
  protection := own.get ItemInfoEntry.item_protection_index
  type := (own.get? ItemInfoEntry.item_type).getD (code "mime")
  name := own.get ItemInfoEntry.item_name
  contentType := own.get ItemInfoEntry.content_type
  contentEncoding := own.get ItemInfoEntry.content_encoding
  uriType := own.get ItemInfoEntry.item_uri_type
  -- Only the versions from 2 on have the flag.
  isHidden := 2 ≤ box.version data && box.flags data % 2 = 1
  extension? := if own.get ItemInfoEntry.extension_type = code "fdel" then some own else none

/-- `iref` (8.11.12.2): the type of each box in it is that of the references. [ISO/IEC 14496-12: 8.11.12.1/1 to 4, 6; 8.11.12.3/1 to 4] -/
def referencesOf (own : Box) (data : ByteArray) : List Reference := (own.inside data 4).all.filterMap fun box =>
  if own.version data = 0 then (box.read data SingleItemTypeReferenceBox).map fun fields => {
    type := box.type, from_ := fields.get SingleItemTypeReferenceBox.from_item_ID
    to := (fields.get SingleItemTypeReferenceBox.j).map (·.get SingleItemTypeReferenceBox.to_item_ID) }
  else (box.read data SingleItemTypeReferenceBoxLarge).map fun fields => {
    type := box.type, from_ := fields.get SingleItemTypeReferenceBoxLarge.from_item_ID
    to := (fields.get SingleItemTypeReferenceBoxLarge.j).map (·.get SingleItemTypeReferenceBoxLarge.to_item_ID) }

/-- `ipma` (8.11.14.2). [ISO/IEC 14496-12: 8.11.14.1/2 to 4, 9; 8.11.14.3/1, 2] -/
def associationsOf (own : Fields) : List (Nat × List Association) := (own.get ItemPropertyAssociationBox.i).map fun item =>
  (item.get ItemPropertyAssociationBox.item_ID, (item.get ItemPropertyAssociationBox.j).map fun one =>
    { isEssential := one.get ItemPropertyAssociationBox.essential = 1, index := one.get ItemPropertyAssociationBox.property_index })

/-- `grpl` (8.15.2, 8.15.3): the type of each box in it is that of the group. A group can have more behind its entities, by its type. [ISO/IEC 14496-12: 8.15.1/1 to 3, 7; 8.15.2.1/1 to 3;
8.15.2.2/1; 8.15.3.1/1 to 4; 8.15.3.3/5] -/
def groupsOf (own : Box) (data : ByteArray) : List Group := (own.inside data).all.filterMap fun box => (box.read data EntityToGroupBox).map fun fields => {
  type := box.type, id := fields.get EntityToGroupBox.group_id
  entities := (fields.get EntityToGroupBox.i).map (·.get EntityToGroupBox.entity_id) }

/-- By their numbers: the first one counts, for a number is that of one item only (8.11.1.1). [ISO/IEC 14496-12: 8.11.1.1/20, 21] -/
def byNumber {α : Type} (all : List (Nat × α)) : Std.HashMap Nat α := all.foldl (init := {}) fun out (n, x) => out.insertIfNew n x

/-- What a `MetaBox` says (8.11.1). A box that it can have once is read where it stands first. [ISO/IEC 14496-12: 8.4.3.1/5; 8.4.3.3/4; 8.11.1.1/8, 16, 19; 8.11.1.1/1/1 to 3; 8.11.1.2/1;
8.11.4.1/1; 8.11.4.3/1; 8.11.5.1/1, 2; 8.11.5.2/1; 8.11.6.1/1, 6; 8.11.11.1/1, 2; 8.11.11.2/1; 8.11.14.1/1, 5, 6; 8.15.1/5, 6] -/
def Box.meta? (own : Box) (data : ByteArray) : Option Meta := do
  guard (own.type == code "meta" && own.payload + 4 ≤ own.stop && isKnown MetaBox (own.version data))
  let found := own.inside data 4
  let one := read? found.all data
  let locations := ((one "iloc" ItemLocationBox).map fun (_, fields) => locationsOf fields).getD []
  -- Its entries stand behind their number, which has 16 bits or 32.
  let entries := match known? found.all data "iinf" ItemInfoBox with
    | some box => if box.version data = 0 then (box.inside data 6).all else (box.inside data 8).all
    | none => []
  let infos := entries.filterMap fun box => if box.type == code "infe" then (box.read data ItemInfoEntry).map (infoOf box data) else none
  let properties := (first? found.all "iprp").map (·.inside data)
  let container := properties.bind fun all => first? all.all "ipco"
  let associations := ((properties.map (ofType ·.all "ipma")).getD []).flatMap fun box => ((box.read data ItemPropertyAssociationBox).map associationsOf).getD []
  return {
    box := own, boxes := found.all, isTorn := found.problem.isSome
    handler := (one "hdlr" HandlerBox).map fun (_, fields) => fields.get HandlerBox.handler_type
    primary := (one "pitm" PrimaryItemBox).map fun (_, fields) => fields.get PrimaryItemBox.item_ID
    sources := ((first? found.all "dinf").map (·.sources data)).getD []
    locations, infos, associations
    protections := ((known? found.all data "ipro" ItemProtectionBox).map fun box => (box.inside data 6).all).getD []
    references := ((known? found.all data "iref" ItemReferenceBox).map (referencesOf · data)).getD []
    properties := (container.map fun box => (box.inside data).all).getD []
    itemData := first? found.all "idat"
    groups := ((first? found.all "grpl").map (groupsOf · data)).getD []
    locationOf := byNumber locations, infoOf := byNumber (infos.map fun own => (own.id, own)), associationsOf := byNumber associations }

namespace Meta

/-- What an item refers to by a type, in its order (8.11.12.1). -/
def refersTo (own : Meta) (item : Nat) (type : String) : List Nat :=
  ((own.references.find? fun one => one.from_ == item && one.type == code type).map (·.to)).getD []

/-- The items that refer to one by a type, in the order of the box. -/
def referring (own : Meta) (item : Nat) (type : String) : List Nat :=
  own.references.filterMap fun one => if one.type == code type && one.to.contains item then some one.from_ else none

/-- The properties of an item in the order in which it has them (8.11.14.1), each with whether it is essential. A number without a box, and 0, stand for none (8.11.14.3), and so does that of a
`FreeSpaceBox`, which only keeps a place free (8.11.14.1). [ISO/IEC 14496-12: 8.1.2.2/1; 8.1.2.3/1; 8.11.14.1/7; 8.11.14.3/3] -/
def propertiesOf (own : Meta) (item : Nat) : List (Bool × Box) :=
  let all := own.properties.toArray
  let isFree (box : Box) : Bool := box.type == code "free" || box.type == code "skip"
  ((own.associationsOf[item]?).getD []).filterMap fun one =>
    if one.index = 0 then none else ((all[one.index - 1]?).filter (!isFree ·)).map (one.isEssential, ·)

/-- The first property of an item with a type, by its class. -/
def property? (own : Meta) (item : Nat) (data : ByteArray) (type : String) (class_ : Class) : Option Fields := do
  let (_, box) ← (own.propertiesOf item).find? fun (_, box) => box.type == code type && isKnown class_ (box.version data)
  box.read data class_

end Meta

/-! ## The data of an item -/

/-- What stands around a `MetaBox`. [ISO/IEC 14496-12: 8.7.2.3/9] -/
structure Around where
  file : ByteArray
  /-- The movie fragment that the box is in: where it begins, and its number. -/
  fragment : Option (Nat × Nat) := none
  /-- Other files, by the name and the location that a data reference has. -/
  other : Option ByteArray → ByteArray → Option ByteArray := fun _ _ => none

/-- Why there are no data. -/
inductive NoData where
  /-- The item has no entry in the `ItemLocationBox`. -/
  | noLocation
  /-- A way to construct an item that the text does not have. -/
  | method
  /-- A number that no reference has. -/
  | reference
  /-- They are in another file, which is not here. -/
  | elsewhere
  /-- There is no box with them. -/
  | noBox
  /-- They would be outside of what they are in. -/
  | range
  /-- An item is made of itself. -/
  | cycle
deriving Repr, DecidableEq, Inhabited

/-- The bytes in which an extent is, and from where to where (8.11.3.2.4.2). [ISO/IEC 14496-12: 7.2.2/1; 8.1.1.1/1, 9; 8.1.1.2/1; 8.1.4.1/1 to 3; 8.1.4.2/1; 8.7.2.1/9 to 14; 8.7.2.3/10, 11;
8.11.3.2.4.2/4 to 6, 8] -/
def Around.region (own : Around) (source : Source) : Except NoData (ByteArray × Nat × Nat) :=
  let identified (number : Nat) : Except NoData (ByteArray × Nat × Nat) :=
    match (fileBoxes own.file).all.find? fun box => box.type == code "imda" && box.payload + 4 ≤ box.stop && bigEndian own.file box.payload 4 = number with
    | some box => .ok (own.file, box.payload, box.stop)
    | none => .error .noBox
  match source with
  | .own => .ok (own.file, (own.fragment.map (·.1)).getD 0, own.file.size)
  | .elsewhere name location => match own.other name location with
    | some file => .ok (file, 0, file.size)
    | none => .error .elsewhere
  | .identified number => identified number
  | .ofFragment => match own.fragment with
    | some (_, number) => identified number
    | none => .error .noBox
  | .other _ => .error .reference

/-- One extent of a region. Without a length it goes to the end (8.11.3.2.4.3). [ISO/IEC 14496-12: 8.11.3.2.4.3/3 to 7; 8.11.3.4/13 to 16] -/
def pieceOf (region : ByteArray × Nat × Nat) (base : Nat) (own : Extent) : Except NoData ByteArray :=
  let (data, origin, stop) := region
  let start := origin + base + own.offset
  let last := if own.length = 0 then stop else start + own.length
  if start ≤ last && last ≤ stop then .ok (data.extract start last) else .error .range

/-- The bytes of an item, its extents one behind the other as `iloc` lists them (8.11.3.2.4.1). An item that is made of other items asks for theirs, and so does each of those. Behind as many steps as there are items one of
them has come again. [ISO/IEC 14496-12: 8.11.3.2.2/2 to 5; 8.11.3.2.4.1/2, 3; 8.11.3.2.4.2/7, 9; 8.11.3.4/8, 12; 8.11.4.1/2; 8.11.11.3/1; 8.11.12.1/5] -/
def Meta.bytes (own : Meta) (around : Around) (item : Nat) : Except NoData ByteArray := go (own.locations.length + 1) item
where
  go : Nat → Nat → Except NoData ByteArray
    | 0, _ => .error .cycle
    | steps + 1, item => do
      let some place := own.locationOf[item]? | throw .noLocation
      let all := fun (piece : Extent → Except NoData ByteArray) =>
        place.extents.foldlM (init := ByteArray.empty) fun out extent => return out ++ (← piece extent)
      match place.method with
      | 0 =>
        let some source := if place.source = 0 then some .own else own.sources[place.source - 1]? | throw .reference
        let region ← around.region source
        all (pieceOf region place.base)
      | 1 =>
        let some box := own.itemData | throw .noBox
        all (pieceOf (around.file, box.payload, box.stop) place.base)
      | 2 => all fun extent => do
        let some other := (if extent.reference = 0 then none else (own.refersTo item "iloc")[extent.reference - 1]?) | throw .reference
        let data ← go steps other
        pieceOf (data, 0, data.size) place.base extent
      | _ => throw .method

end Mp4
