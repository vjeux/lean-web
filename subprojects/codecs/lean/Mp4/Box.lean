import Mp4.Gen.Av1Isobmff
import Mp4.Gen.Iso14496_12

/-!
# Boxes (ISO/IEC 14496-12, 4.2)

A file is boxes one after the other. Each has its size and its type, and some have boxes inside. What stands in one is said by a class of the text (`Raster.Sdl`), which `Box.read` finds
by its name and not by its type, for a type can mean something else in another box.
-/

namespace Mp4

open Raster Raster.Sdl

/-- The number that four characters are, a byte for each: the type of a box, a brand, and other names (4.2.2). [ISO/IEC 14496-12: 4.2.2/6 to 8; 4.2.3/1] -/
def code (own : String) : Nat := (codeNumber own).toNat

/-- The characters of such a number. -/
def characters (own : Nat) : String := .ofList ((bigEndianBytes 4 own).toList.map fun b => Char.ofNat b.toNat)

/-- What the classes of the text ask that it says beside them: the values of flags by their names, and functions. -/
def outside : Outside where
  functions := Gen.Iso14496_12.functions

def language : Language := .of (Gen.Iso14496_12.classes ++ Gen.Av1Isobmff.classes) outside

/-- A box: where its header begins, where its payload does, and where it ends. [ISO/IEC 14496-12: 4.2.2/17, 18, 36 to 38] -/
structure Box where
  type : Nat
  /-- The 16 bytes that are the type of a box whose `type` is `uuid` (4.2.3). -/
  usertype : Option ByteArray := none
  start : Nat
  payload : Nat
  stop : Nat
deriving Repr, DecidableEq, Inhabited

/-- Why there is no box where one should begin. -/
inductive NoBox where
  /-- There are fewer bytes than a header has. -/
  | header
  /-- Its size is smaller than its header, or leads out of what it stands in. -/
  | size
deriving Repr, DecidableEq

/-- The box that begins at a place (4.2.2). Its size counts the header; 1 says that it stands in 64 bits behind the type, and 0 that the box goes to the end of the file, which only one can that stands
in no other. [ISO/IEC 14496-12: 4.2.2/1 to 3, 10, 12, 13, 15; 4.2.3/7, 8; 8.1.1.1/7; 8.11.14.1/8] -/
def boxAt (data : ByteArray) (isOutermost : Bool) (i stop : Nat) : Except NoBox Box := do
  if stop < i + 8 then throw .header
  let size := bigEndian data i 4
  let type := bigEndian data (i + 4) 4
  let isLarge := size = 1
  if isLarge && stop < i + 16 then throw .header
  let after := i + if isLarge then 16 else 8
  let size := if isLarge then bigEndian data (i + 8) 8 else if size = 0 && isOutermost then stop - i else size
  let isUser := type = code "uuid"
  let payload := after + if isUser then 16 else 0
  if i + size < payload || stop < i + size then throw .size
  return { type, usertype := if isUser then some (data.extract after payload) else none, start := i, payload, stop := i + size }

/-- Boxes one after the other, and why they do not go on to the end, if they do not. -/
structure Boxes where
  all : List Box
  problem : Option NoBox := none
deriving Repr, DecidableEq, Inhabited

/-- The boxes from one place to another. Every one has 8 bytes at least, so there are no more than there are bytes. -/
def boxes (data : ByteArray) (isOutermost : Bool) (i stop : Nat) : Boxes := go (stop - i) i []
where
  go : Nat → Nat → List Box → Boxes
    | 0, _, before => { all := before.reverse }
    | count + 1, i, before =>
      if stop ≤ i then { all := before.reverse }
      else match boxAt data isOutermost i stop with
        | .ok own => go count own.stop (own :: before)
        | .error why => { all := before.reverse, problem := some why }

/-- The boxes of a file (4.2.2). -/
def fileBoxes (data : ByteArray) : Boxes := boxes data true 0 data.size

/-- Of these boxes the first one of a type that has no version. [ISO/IEC 14496-12: 4.2.2/19; 4.2.3/15; 8.1.2.1/1, 2] -/
def first? (all : List Box) (type : String) : Option Box := all.find? (·.type == code type)

/-- The greatest version of each class whose version is a parameter: what the class does with it, and what its text says of it besides. [ISO/IEC 14496-12: 4.2.2/26; 8.5.2.3/2; 8.15.3.3/1] -/
def versions : List (String × Nat) := [
  ("MovieHeaderBox", 1), ("TrackHeaderBox", 1), ("TrackGroupTypeBox", 0), ("MediaHeaderBox", 1),
  -- "1" is read as 0 (8.5.2.3).
  ("SampleDescriptionBox", 1), ("CompositionOffsetBox", 1), ("CompositionToDecodeBox", 1), ("EditListBox", 1),
  ("SubSampleInformationBox", 2), ("SampleAuxiliaryInformationSizesBox", 2), ("SampleAuxiliaryInformationOffsetsBox", 1), ("MovieExtendsHeaderBox", 1), ("TrackRunBox", 1),
  ("TrackFragmentRandomAccessBox", 1), ("MovieFragmentRandomAccessOffsetBox", 0), ("TrackFragmentBaseMediaDecodeTimeBox", 1), ("AlternativeStartupSequencePropertiesBox", 1),
  -- 3 is a group that a reader has to know (8.9.3.1).
  ("SampleToGroupBox", 1), ("SampleGroupDescriptionBox", 3), ("CompactSampleToGroupBox", 0),
  ("ItemLocationBox", 2), ("PrimaryItemBox", 1), ("ItemInfoBox", 1), ("ItemInfoEntry", 3), ("ItemReferenceBox", 1), ("ItemPropertyAssociationBox", 1), ("ItemFullProperty", 0),
  ("FilePartitionBox", 1), ("FECReservoirBox", 1), ("FileReservoirBox", 1), ("SegmentIndexBox", 1), ("ProducerReferenceTimeBox", 1),
  -- 0 unless the type of a group says something else (8.15.3.3).
  ("EntityToGroupBox", 0), ("SRTPProcessBox", 0), ("ChannelLayout", 1), ("DownMixInstructions", 1), ("LoudnessBaseBox", 2)]

/-- Whether the text has a version of a class. A box with another one is passed over, as if it were not there (4.2.2). [ISO/IEC 14496-12: 4.2.2/25, 39] -/
def isKnown (class_ : Class) (version : Nat) : Bool := match versions.lookup class_.name <|> class_.parent.bind (versions.lookup ·.class_) with
  | some greatest => version ≤ greatest
  | none => (class_.parent.bind fun call => if call.class_ == "FullBox" then call.version? {} {} else none).all (· == Int.ofNat version)

/-- All of a type, in their order. -/
def ofType (all : List Box) (type : String) : List Box := all.filter (·.type == code type)

namespace Box

/-- The boxes that a box has behind its fields, which end at a place. -/
def inside (own : Box) (data : ByteArray) (fields : Nat := 0) : Boxes := boxes data false (own.payload + fields) own.stop

/-- The version of a `FullBox` and its flags (4.2.2). [ISO/IEC 14496-12: 4.2.2/20, 21, 23, 24] -/
def version (own : Box) (data : ByteArray) : Nat := bigEndian data own.payload 1
def flags (own : Box) (data : ByteArray) : Nat := bigEndian data (own.payload + 1) 3

/-- The value of a box by the class of its type. None if its bytes are none of the class: they have a version that the text does not have, which means the box is to be skipped (4.2.2), or are fewer. What stands
behind the fields of the class is passed over, for a later text can have put it there. [ISO/IEC 14496-12: 4.2.2/34, 42; 4.2.4/1] -/
def read (own : Box) (data : ByteArray) (class_ : Class) (known : Known := {}) : Option Fields :=
  if isKnown class_ (own.version data) then class_.read language data own.payload own.stop known else none

end Box

/-- Of these boxes the first one of a type, by its class: one with a version that the text does not have is as if it were not there, and the next one counts (4.2.2). [ISO/IEC 14496-12:
8.11.1.1/17] -/
def known? (all : List Box) (data : ByteArray) (type : String) (class_ : Class) : Option Box := all.find? fun box => box.type == code type && isKnown class_ (box.version data)

/-- That box and its fields. None if it has too few bytes, too. -/
def read? (all : List Box) (data : ByteArray) (type : String) (class_ : Class) : Option (Box × Fields) := do
  let box ← known? all data type class_
  return (box, ← box.read data class_)

/-- A box with its header, from its type and its payload (4.2.2). -/
def boxBytes (type : String) (payload : ByteArray) : ByteArray :=
  let size := payload.size + 8
  if size < 2 ^ 32 then bigEndianBytes 4 size ++ bigEndianBytes 4 (code type) ++ payload
  else bigEndianBytes 4 1 ++ bigEndianBytes 4 (code type) ++ bigEndianBytes 8 (size + 8) ++ payload

/-! ## The type of a file (5) -/

/-- The brands of a file: the one that says best what it is, with its version, and all that it keeps to (5.2). [ISO/IEC 14496-12: 5.2.1/8; 5.2.3/3 to 5] -/
structure FileType where
  major : Nat
  minor : Nat
  compatible : List Nat
deriving Repr, DecidableEq

/-- A file without this box is read as if it said that it is `mp41` (5.2.1). [ISO/IEC 14496-12: 5.2.1/4] -/
def FileType.unsaid : FileType := { major := code "mp41", minor := 0, compatible := [code "mp41"] }

open Gen.Iso14496_12 in
/-- The type of a file, or of a part of one (5.2.2). -/
def Box.fileType? (own : Box) (data : ByteArray) : Option FileType := do
  let fields ← own.read data GeneralTypeBox
  return { major := fields.get GeneralTypeBox.major_brand, minor := fields.get GeneralTypeBox.minor_version, compatible := numbers (fields.get GeneralTypeBox.compatible_brands) }

/-- The type of a file with these boxes at its outermost level: what its box says, and without one what is read instead. None for a box that is too short. [ISO/IEC 14496-12: 5.2.1/1] -/
def fileType? (data : ByteArray) (all : List Box) : Option FileType := match first? all "ftyp" with
  | some box => box.fileType? data
  | none => some .unsaid

/-- Whether a file says that it keeps to what a brand asks for. The major brand is one of them, whether the list has it again or not, as it should (5.2.1). [ISO/IEC 14496-12: 5.2.1/9;
5.2.3/1] -/
def FileType.has (own : FileType) (brand : String) : Bool := own.major == code brand || own.compatible.contains (code brand)

end Mp4
