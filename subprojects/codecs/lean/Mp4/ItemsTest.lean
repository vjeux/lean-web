import Mp4.Items

/-!
# Tests of boxes and of items (ISO/IEC 14496-12, 4.2, 5, 8.11 and 8.15)

Boxes are put together here from numbers. Where a browser was asked the same, the comment names the file in `tests/profiles/heif/features.txt`.
-/

namespace Mp4.ItemsTest

open Raster Mp4

def u8 (n : Nat) : ByteArray := ⟨#[n.toUInt8]⟩
def u16 (n : Nat) : ByteArray := bigEndianBytes 2 n
def u32 (n : Nat) : ByteArray := bigEndianBytes 4 n
def u64 (n : Nat) : ByteArray := bigEndianBytes 8 n
def join (all : List ByteArray) : ByteArray := all.foldl (· ++ ·) .empty
def full (type : String) (version flags : Nat) (body : ByteArray) : ByteArray := boxBytes type (u32 (version * 2 ^ 24 + flags) ++ body)
def bytes (all : List UInt8) : ByteArray := ⟨all.toArray⟩

/-- spec 068 FR1 (4.2.2, 4.2.3): sizes in 32 and 64 bits, one that goes to the end, a type of 16 bytes, and what is no box. File 007. -/
def boxes_have_sizes : Bool :=
  let of (data : ByteArray) (isOutermost : Bool := true) := let all := boxes data isOutermost 0 data.size; (all.all.map fun box => (characters box.type, box.payload, box.stop), all.problem)
  let lid := boxBytes "lidd" (bytes [1, 2])
  of (lid ++ boxBytes "free" .empty) == ([("lidd", 8, 10), ("free", 18, 18)], none) && of (join [u32 1, u32 (code "lidd"), u64 17, u8 7] ++ lid) == ([("lidd", 16, 17), ("lidd", 25, 27)], none) &&
  of (lid ++ join [u32 0, u32 (code "mdat"), bytes [1, 2, 3]]) == ([("lidd", 8, 10), ("mdat", 18, 21)], none) && of (lid ++ join [u32 0, u32 (code "mdat")]) false == ([("lidd", 8, 10)], some .size) &&
  of (join [u32 24, u32 (code "uuid"), bytes (List.replicate 16 9)]) == ([("uuid", 24, 24)], none) && of (join [u32 12, u32 (code "uuid"), bytes [1, 2, 3, 4]]) == ([], some .size) &&
  of (join [u32 11, u32 (code "lidd"), bytes [1, 2]]) == ([], some .size) && of (lid ++ bytes [0, 0, 0]) == ([("lidd", 8, 10)], some .header) && of (join [u32 7, u32 (code "lidd")]) == ([], some .size) && of (u32 1 ++ u32 (code "lidd")) == ([], some .header) &&
  ((boxAt (join [u32 24, u32 (code "uuid"), bytes (List.replicate 16 9)]) true 0 24).toOption.bind (·.usertype)) == some (bytes (List.replicate 16 9))

/-- spec 068 FR1 (5.2): the brands of a file, and those of one that does not say them. -/
def files_have_brands : Bool :=
  let of (data : ByteArray) : Option FileType := fileType? data (fileBoxes data).all
  let own := of (boxBytes "ftyp" (join [u32 (code "avif"), u32 7, u32 (code "mif1"), u32 (code "miaf")]))
  own == some { major := code "avif", minor := 7, compatible := [code "mif1", code "miaf"] } && own.any (·.has "avif") && own.any (·.has "miaf") && !own.any (·.has "heic") &&
  (of (boxBytes "ftyp" (u32 1))).isNone && of (boxBytes "free" .empty) == some { major := code "mp41", minor := 0, compatible := [code "mp41"] }

/-- A file whose `MetaBox` has these boxes, with what stands behind it. -/
def file (inside : List ByteArray) (behind : ByteArray := .empty) : ByteArray := full "meta" 0 0 (join inside) ++ behind
def metaOf (data : ByteArray) : Meta := ((first? (fileBoxes data).all "meta").bind (·.meta? data)).getD { box := default }
def dataOf (data : ByteArray) (item : Nat) (around : Around := { file := data }) : Except NoData (List UInt8) := ((metaOf data).bytes around item).map (·.toList)

deriving instance BEq for Except

/-- The place of one item: offsets and lengths of 4 bytes, no base, no index. -/
def iloc (item method source : Nat) (extents : List (Nat × Nat)) : ByteArray :=
  full "iloc" 1 0 (join ([bytes [0x44, 0], u16 1, u16 item, u16 method, u16 source, u16 extents.length] ++ extents.map fun (offset, length) => u32 offset ++ u32 length))

/-- spec 068 FR1 (8.11.3): the bytes of an item, its pieces in the order of the list, in the file, in `idat`, and out of other items. Files 005, 006, 008 and 009. -/
def items_have_bytes : Bool :=
  let behind := bytes [10, 11, 12, 13, 14, 15]
  let at_ (extents : Nat → List (Nat × Nat)) := let start := (file [iloc 1 0 0 (extents 0)]).size; file [iloc 1 0 0 (extents start)] behind
  dataOf (at_ fun s => [(s + 1, 2)]) 1 == .ok [11, 12] && dataOf (at_ fun s => [(s + 4, 2), (s, 1)]) 1 == .ok [14, 15, 10] && dataOf (at_ fun s => [(s + 4, 0)]) 1 == .ok [14, 15] &&
  dataOf (at_ fun s => [(s + 4, 3)]) 1 == .error .range && dataOf (at_ fun s => [(s, 1)]) 2 == .error .noLocation &&
  dataOf (file [boxBytes "idat" (bytes [1, 2, 3]), iloc 1 1 0 [(1, 2)]]) 1 == .ok [2, 3] && dataOf (file [boxBytes "idat" (bytes [1, 2, 3]), iloc 1 1 0 [(1, 0)]]) 1 == .ok [2, 3] && dataOf (file [iloc 1 1 0 [(1, 2)]]) 1 == .error .noBox &&
  dataOf (file [iloc 1 5 0 [(1, 2)]]) 1 == .error .method

/-- spec 068 FR1 (8.11.3): an item of pieces of two others, by the number of its reference, one that is made of itself, and one that no reference names. -/
def items_are_made_of_items : Bool :=
  let two (extents : List (Nat × Nat × Nat)) (to : List Nat) := file [boxBytes "idat" (bytes [1, 2, 3, 4, 5]),
    -- Version 1 with an index of 4 bytes for each piece.
    full "iloc" 1 0 (join ([bytes [0x44, 4], u16 3, u16 1, u16 2, u16 0, u16 extents.length] ++ (extents.map fun (index, offset, length) => join [u32 index, u32 offset, u32 length]) ++
      [u16 2, u16 1, u16 0, u16 1, u32 0, u32 0, u32 2, u16 3, u16 1, u16 0, u16 1, u32 0, u32 2, u32 3])),
    full "iref" 0 0 (boxBytes "iloc" (join ([u16 1, u16 to.length] ++ to.map u16)))]
  dataOf (two [(2, 1, 2), (1, 0, 0)] [2, 3]) 1 == .ok [4, 5, 1, 2] && dataOf (two [(3, 0, 0)] [2, 3]) 1 == .error .reference && dataOf (two [(1, 0, 0)] [1]) 1 == .error .cycle && dataOf (two [(0, 0, 0)] [2]) 1 == .error .reference

/-- spec 068 FR1 (8.7.2, 8.11.3): data in the same file by a reference, in another one, and in a box with a number, whose payload has that number itself in front. Files 010, 011 and 269. -/
def items_are_elsewhere : Bool :=
  let dinf (entries : List ByteArray) := boxBytes "dinf" (full "dref" 0 0 (join (u32 entries.length :: entries)))
  let imda := boxBytes "imda" (join [u32 9, bytes [21, 22, 23]])
  let elsewhere := file [dinf [full "url " 0 0 ("a.bin".toUTF8.push 0)], iloc 1 0 1 [(1, 2)]]
  let numbered := file [dinf [full "url " 0 1 .empty, full "imdt" 0 0 (u32 9)], iloc 1 0 2 [(1, 0)]] imda
  dataOf elsewhere 1 == .error .elsewhere && dataOf elsewhere 1 { file := elsewhere, other := fun name location => if name.isNone && location == "a.bin".toUTF8 then some (bytes [7, 8, 9]) else none } == .ok [8, 9] &&
  dataOf numbered 1 == .ok [0, 0, 9, 21, 22, 23] && dataOf (file [dinf [full "imdt" 0 0 (u32 9)], iloc 1 0 1 [(1, 0)]]) 1 == .error .noBox && dataOf (file [iloc 1 0 1 [(1, 0)]]) 1 == .error .reference &&
  dataOf (file [dinf [full "url " 0 1 .empty], iloc 1 0 1 [(0, 4)]]) 1 == .ok ((file [dinf [full "url " 0 1 .empty], iloc 1 0 1 [(0, 4)]]).toList.take 4)

/-- spec 068 FR1 (8.11.3.3): the three versions of the list of places, with sizes of 0, 4 and 8 bytes. -/
def places_have_versions : Bool :=
  let of (box : ByteArray) := (metaOf (file [box])).locations.map fun (item, own) => (item, own.method, own.source, own.base, own.extents.map fun one => (one.offset, one.length))
  of (full "iloc" 0 0 (join [bytes [0x48, 0x80], u16 1, u16 5, u16 0, u64 100, u16 1, u32 3, u64 4])) == [(5, 0, 0, 100, [(3, 4)])] &&
  of (full "iloc" 0 0 (join [bytes [0x04, 0x00], u16 2, u16 5, u16 0, u16 1, u32 4, u16 6, u16 2, u16 2, u32 7, u32 8])) == [(5, 0, 0, 0, [(0, 4)]), (6, 0, 2, 0, [(0, 7), (0, 8)])] &&
  of (full "iloc" 2 0 (join [bytes [0x44, 0x00], u32 1, u32 70000, u16 1, u16 0, u16 1, u32 3, u32 4])) == [(70000, 1, 0, 0, [(3, 4)])] && of (full "iloc" 3 0 (join [bytes [0x44, 0x00], u32 0])) == []

/-- spec 068 FR1 (8.11.3.2.1, units 1 and 2; 8.11.3.4, units 1 to 4 and 11): a size is 0, 4 or 8, and with another one the box says nothing that anybody can read. An item without an extent is nowhere. FFmpeg 9.1 takes 1 and 2, too. -/
def places_have_sizes_and_extents : Bool :=
  let of (box : ByteArray) := (metaOf (file [box])).locations.map fun (item, own) => (item, own.base, own.extents.map fun one => (one.reference, one.offset, one.length))
  let small (sizes : List UInt8) (numbers : List ByteArray) (version : Nat := 0) := of (full "iloc" version 0 (join ([bytes sizes, u16 1, u16 5] ++ (if version = 0 then [] else [u16 2]) ++ [u16 0] ++ numbers)))
  small [0x44, 0x40] [u32 1, u16 1, u32 2, u32 3] == [(5, 1, [(1, 2, 3)])] && small [0x44, 0x08] [u16 1, u64 4, u32 2, u32 3] 1 == [(5, 0, [(4, 2, 3)])] &&
  small [0x24, 0x40] [u32 1, u16 1, u16 2, u32 3] == [] && small [0x41, 0x40] [u32 1, u16 1, u32 2, u8 3] == [] && small [0x44, 0x20] [u16 1, u16 1, u32 2, u32 3] == [] && small [0x44, 0x02] [u16 1, u16 4, u32 2, u32 3] 1 == [] &&
  small [0x44, 0x02] [u16 1, u32 2, u32 3] == [(5, 0, [(1, 2, 3)])] &&
  of (full "iloc" 0 0 (join [bytes [0x44, 0], u16 2, u16 5, u16 0, u16 0, u16 6, u16 0, u16 1, u32 2, u32 3])) == [(6, 0, [(1, 2, 3)])] && dataOf (file [full "iloc" 0 0 (join [bytes [0x44, 0], u16 1, u16 5, u16 0, u16 0])]) 5 == .error .noLocation

/-- spec 068 FR1 (8.7.2.3, units 1 and 2): a table of data references has as many entries as it says, and what stands behind them has no number. -/
def references_are_counted : Bool :=
  let of (count : Nat) := (metaOf (file [boxBytes "dinf" (full "dref" 0 0 (join [u32 count, full "url " 0 1 .empty, full "imdt" 0 0 (u32 9)]))])).sources
  of 2 == [.own, .identified 9] && of 1 == [.own] && of 0 == [] && of 7 == [.own, .identified 9]

/-- spec 068 FR1 (8.11.6): what an item is, by the versions of its entry, and whether it is to be seen. Files 002 and 003. -/
def items_say_what_they_are : Bool :=
  let of (entries : List ByteArray) (version : Nat := 0) := (metaOf (file [full "iinf" version 0 (join ((if version = 0 then u16 else u32) entries.length :: entries))])).infos
  let text (own : String) := own.toUTF8.push 0
  let own := of [full "infe" 2 1 (join [u16 1, u16 2, u32 (code "av01"), text "a"]), full "infe" 3 0 (join [u32 70000, u16 0, u32 (code "mime"), text "", text "a/b", text "gzip"]), full "infe" 2 0 (join [u16 3, u16 0, u32 (code "uri "), text "", text "urn:x"]),
    full "infe" 0 0 (join [u16 4, u16 0, text "n", text "a/c"])]
  own.map (fun one => (one.id, one.protection, characters one.type, one.isHidden)) == [(1, 2, "av01", true), (70000, 0, "mime", false), (3, 0, "uri ", false), (4, 0, "mime", false)] &&
  own.map (fun one => [one.name, one.contentType, one.contentEncoding, one.uriType].map fun own => String.fromUTF8! own) == [["a", "", "", ""], ["", "a/b", "gzip", ""], ["", "", "", "urn:x"], ["n", "a/c", "", ""]] &&
  (of [full "infe" 2 0 (join [u16 1, u16 0, u32 (code "av01"), text ""])] 1).length == 1

/-- spec 068 FR1 (8.11.12, 8.11.14, 8.15.3): references with 16 and 32 bits, properties by their numbers, of which one is of no meaning, and groups. Files 013 to 017. -/
def items_refer_and_have_properties : Bool :=
  let small := metaOf (file [full "iref" 0 0 (join [boxBytes "dimg" (join [u16 1, u16 2, u16 3, u16 2]), boxBytes "auxl" (join [u16 4, u16 1, u16 1])]), full "pitm" 0 0 (u16 7), full "hdlr" 0 0 (join [u32 0, u32 (code "pict"), u32 0, u32 0, u32 0, u8 0])])
  let large := metaOf (file [full "iref" 1 0 (boxBytes "dimg" (join [u32 70000, u16 1, u32 70001])), full "pitm" 1 0 (u32 70000)])
  let ipco := boxBytes "ipco" (join [boxBytes "aaaa" .empty, boxBytes "free" .empty, boxBytes "bbbb" (u8 1)])
  let of (ipma : List ByteArray) (item : Nat) := ((metaOf (file [boxBytes "iprp" (join (ipco :: ipma))])).propertiesOf item).map fun (isEssential, box) => (isEssential, characters box.type)
  let grpl := metaOf (file [boxBytes "grpl" (join [full "altr" 0 0 (join [u32 9, u32 2, u32 4, u32 1]), full "ster" 0 0 (join [u32 8, u32 0])])])
  small.refersTo 1 "dimg" == [3, 2] && small.referring 1 "auxl" == [4] && small.refersTo 1 "auxl" == [] && small.primary == some 7 && small.handler == some (code "pict") &&
  large.refersTo 70000 "dimg" == [70001] && large.primary == some 70000 && large.handler == none &&
  of [full "ipma" 0 0 (join [u32 1, u16 1, u8 4, u8 0x83, u8 1, u8 0, u8 2])] 1 == [(true, "bbbb"), (false, "aaaa")] && of [full "ipma" 1 1 (join [u32 1, u32 1, u8 1, u16 0x8003])] 1 == [(true, "bbbb")] &&
  of [full "ipma" 0 0 (join [u32 1, u16 1, u8 1, u8 9])] 1 == [] && of [full "ipma" 0 0 (join [u32 1, u16 1, u8 1, u8 1]), full "ipma" 0 1 (join [u32 1, u16 2, u8 1, u16 3])] 2 == [(false, "bbbb")] &&
  grpl.groups == [{ type := code "altr", id := 9, entities := [4, 1] }, { type := code "ster", id := 8, entities := [] }]

/-- spec 068 FR1 (4.2.2): what is about items in a box whose version the text does not have is as if it were not there, and the next box of the type counts. Files 319 to 321 and 323. -/
def boxes_of_unknown_versions_are_passed_over : Bool :=
  let pitm (version item : Nat) := full "pitm" version 0 (if version = 0 then u16 item else u32 item)
  let iinf (version item : Nat) := full "iinf" version 0 (join [if version = 0 then u16 1 else u32 1, full "infe" 2 0 (join [u16 item, u16 0, u32 (code "av01"), u8 0])])
  let iref (version item : Nat) := full "iref" version 0 (boxBytes "dimg" (if version = 0 then join [u16 1, u16 1, u16 item] else join [u32 1, u16 1, u32 item]))
  let hdlr (version : Nat) (type : String) := full "hdlr" version 0 (join [u32 0, u32 (code type), u32 0, u32 0, u32 0, u8 0])
  let dinf (all : List ByteArray) := boxBytes "dinf" (join all)
  let url (version : Nat) := full "url " version 1 .empty
  let iprp (version : Nat) := boxBytes "iprp" (join [boxBytes "ipco" (boxBytes "aaaa" .empty), full "ipma" version 0 (join [u32 1, u16 1, u8 1, u8 1])])
  let altr (version : Nat) := boxBytes "grpl" (full "altr" version 0 (join [u32 9, u32 1, u32 4]))
  (metaOf (file [pitm 2 7])).primary == none && (metaOf (file [pitm 2 7, pitm 1 8, pitm 0 9])).primary == some 8 &&
  (metaOf (file [iinf 2 7])).infos.length == 0 && (metaOf (file [iinf 2 7, iinf 0 8])).infos.map (·.id) == [8] &&
  (metaOf (file [iref 2 7])).references == [] && (metaOf (file [iref 2 7, iref 1 8])).refersTo 1 "dimg" == [8] &&
  (metaOf (file [hdlr 1 "pict"])).handler == none && (metaOf (file [hdlr 1 "vide", hdlr 0 "pict"])).handler == some (code "pict") &&
  (metaOf (file [dinf [full "dref" 1 0 (u32 1 ++ url 0), full "dref" 0 0 (u32 2 ++ url 1 ++ url 0)]])).sources == [.other (code "url "), .own] &&
  ((metaOf (file [iprp 2])).propertiesOf 1).length == 0 && ((metaOf (file [iprp 0])).propertiesOf 1).length == 1 && (metaOf (file [altr 1])).groups == [] && (metaOf (file [altr 0])).groups.length == 1 &&
  -- The box around them, too.
  (metaOf (full "meta" 1 0 (pitm 0 7))).primary == none

/-- spec 068 FR1 (4.2.2): the text has each class whose version is a parameter in the list of the versions, by its name, and no other. -/
def versions_are_those_of_the_classes : Bool :=
  let own := Gen.Iso14496_12.classes.filter fun class_ => class_.parent.any fun call => call.class_ == "FullBox" && (call.arguments[1]?).any fun (_, value) => value matches .name _
  own.all (fun class_ => (versions.lookup class_.name).isSome) && versions.all (fun (name, _) => own.any (·.name == name)) && (versions.map (·.1)).Nodup

end Mp4.ItemsTest

open Mp4.ItemsTest

#guard boxes_have_sizes
#guard files_have_brands
#guard items_have_bytes
#guard items_are_made_of_items
#guard items_are_elsewhere
#guard places_have_versions
#guard places_have_sizes_and_extents
#guard references_are_counted
#guard items_say_what_they_are
#guard items_refer_and_have_properties
#guard boxes_of_unknown_versions_are_passed_over
#guard versions_are_those_of_the_classes
