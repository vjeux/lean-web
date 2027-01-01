import Raster.Color.Icc.Gen.V2
import Raster.Color.Icc.Gen.V4
import Raster.Color.Icc.Tags

/-!
# What a profile breaks (ICC.1:2022, 7 to 10; ICC.1:2001-04, 6)

Whoever makes a profile has to keep many rules, and whoever reads one can take it all the same, as browsers do with most that is wrong. `Profile.problems` names what the text asks for and a profile doesn't have.
-/

namespace Raster.Icc

namespace Profile

/-! ## What a profile has to have -/

/-- What one of the two versions gives names to. -/
structure Names where
  tags : List (String × List String)
  classes : List String
  spaces : List String
  platforms : List String

/-- By the first number of the version. -/
def names (own : Profile) : Names :=
  if own.header.major ≤ 2 then { tags := Gen.V2.tags, classes := Gen.V2.classes, spaces := Gen.V2.spaces, platforms := Gen.V2.platforms }
  else { tags := Gen.V4.tags, classes := Gen.V4.classes, spaces := Gen.V4.spaces, platforms := Gen.V4.platforms }

/-- The tags that a profile of its class has to have (8; version 2, 6.3). A device of three colors can be said by a matrix or by tables, and the matrix is for X, Y and Z alone: it is the one that is asked for where a profile has no table. That of a white
that was adapted is asked for where one was, which nobody can see (8.2). -/
def required (own : Profile) : List String :=
  let has (name : String) : Bool := (own.tag? name).isSome
  let isGray := own.header.space = code "GRAY"
  let isNamed (space : Nat) : Bool := (characters space).endsWith "CLR"
  let byMatrix := own.header.connection = code "XYZ " && !has "A2B0"
  if own.header.major ≤ 2 then match characters own.header.class_ with
    | "scnr" => if isGray then Gen.V2.Required.inputGray else if byMatrix then Gen.V2.Required.inputMatrix else Gen.V2.Required.inputTables
    -- The text has no table for a display with tables and says in 6.3.2.2 that such a tag has to be there.
    | "mntr" => if isGray then Gen.V2.Required.displayGray else if own.header.connection = code "XYZ " then Gen.V2.Required.displayMatrix else Gen.V2.Required.inputTables
    | "prtr" => if isGray then Gen.V2.Required.outputGray else Gen.V2.Required.outputTables
    | "link" => Gen.V2.Required.link
    | "spac" => Gen.V2.Required.space
    | "abst" => Gen.V2.Required.abstract_
    | "nmcl" => Gen.V2.Required.named
    | _ => []
  else
    let common := Gen.V4.Required.common.filter (· != "chad")
    match characters own.header.class_ with
    | "scnr" => common ++ if isGray then Gen.V4.Required.inputGray else if byMatrix then Gen.V4.Required.inputMatrix else Gen.V4.Required.inputTables
    | "mntr" => common ++ if isGray then Gen.V4.Required.displayGray else if byMatrix then Gen.V4.Required.displayMatrix else Gen.V4.Required.displayTables
    | "prtr" => common ++ if isGray then Gen.V4.Required.outputGray else Gen.V4.Required.outputTables.filter fun name => name != "clrt" || isNamed own.header.space
    | "link" => Gen.V4.Required.link.filter fun name => (name != "clrt" || isNamed own.header.space) && (name != "clot" || isNamed own.header.connection)
    | "spac" => common ++ Gen.V4.Required.space
    | "abst" => common ++ Gen.V4.Required.abstract_
    | "nmcl" => common ++ Gen.V4.Required.named
    | _ => common

/-- What can be wrong with a profile that can be read. -/
inductive Problem where
  /-- The size of the header is no multiple of 4, or the bytes that were there are more (7.1.2, 7.2.2). -/
  | size
  | version
  | class_
  | space
  | connection
  | created
  | platform
  | flags
  | attributes
  | intent
  /-- The light of the connection space is not D50 (7.2.16; version 2, 6.1, Table 9). -/
  | illuminant
  /-- Bytes that have to be 0. -/
  | reserved
  /-- Two lines of the table with one name. -/
  | twice (tag : String)
  /-- The data begin at no multiple of 4. -/
  | place (tag : String)
  /-- The data share bytes with those of another tag, and are not the same ones. -/
  | overlap (tag : String)
  /-- Between the table, the data of the tags in the order of their places, and the end stands something else than up to three bytes of value 0. -/
  | gap
  /-- The tag has a type that the text does not give it. -/
  | type (tag : String)
  | missing (tag : String)
  /-- The data of a tag are not what its type asks for. -/
  | contents (tag : String)
deriving Repr, DecidableEq

/-- What the header breaks (7.2; version 2, 6.1). -/
def problemsOfHeader (own : Profile) : List Problem :=
  let h := own.header
  let isNamed (all : List String) (n : Nat) : Bool := all.contains (characters n)
  let isTime : Bool := match h.created with
    | [year, month, day, hours, minutes, seconds] => year ≠ 0 && 1 ≤ month && month ≤ 12 && 1 ≤ day && day ≤ 31 && hours ≤ 23 && minutes ≤ 59 && seconds ≤ 59
    | _ => false
  -- Rounded to four places (7.2.16).
  let near (a b : Rat) : Bool := -1 ≤ 20000 * (a - b) && 20000 * (a - b) ≤ 1
  let isOld := h.major ≤ 2
  let when_ (isWrong : Bool) (what : Problem) : List Problem := if isWrong then [what] else []
  when_ (h.size % 4 ≠ 0) .size ++ when_ (h.major ≠ 2 && h.major ≠ 4 || h.version % 2 ^ 16 ≠ 0) .version ++ when_ (!isNamed own.names.classes h.class_) .class_ ++
  when_ (!isNamed own.names.spaces h.space) .space ++
  when_ (!if own.isOf "link" then isNamed own.names.spaces h.connection else isNamed ["XYZ ", "Lab "] h.connection) .connection ++
  when_ (!isTime) .created ++
  when_ (h.platform ≠ 0 && !isNamed own.names.platforms h.platform) .platform ++ when_ (2 ≤ h.flags % 2 ^ 16 / 2) .flags ++ when_ (h.attributes % 2 ^ 32 / 16 ≠ 0) .attributes ++
  when_ (3 < h.intent) .intent ++ when_ (!(near h.illuminant.1 white.1 && near h.illuminant.2.1 white.2.1 && near h.illuminant.2.2 white.2.2)) .illuminant ++
  -- Version 2 knows nothing of the sum and keeps all 44 bytes.
  when_ ((h.behind.extract (if isOld then 0 else 16) 44).toList.any (· ≠ 0)) .reserved

/-- What the table breaks (7.1.2, 7.3; version 2, 6.2). -/
def problemsOfTags (own : Profile) : List Problem :=
  let isSame (a b : Tag) : Bool := a.offset = b.offset && a.size = b.size
  let each := own.tags.zipIdx.flatMap fun (tag, k) =>
    let before := own.tags.take k
    let name := characters tag.signature
    (if before.any (·.signature = tag.signature) then [.twice name] else []) ++ (if tag.offset % 4 ≠ 0 then [.place name] else []) ++
    (if before.any fun one => !isSame one tag && one.offset < tag.offset + tag.size && tag.offset < one.offset + one.size then [.overlap name] else [])
  let places := (own.tags.map fun tag => (tag.offset, tag.size)).eraseDups.mergeSort fun a b => a.1 ≤ b.1
  -- The data follow each other, each with zeros up to the next multiple of 4.
  let ends := places.foldl (init := some (132 + 12 * own.tags.length)) fun at_ (offset, size) =>
    at_.bind fun at_ => if offset = at_ && (own.data.extract (offset + size) (aligned (offset + size))).toList.all (· = 0) then some (aligned (offset + size)) else none
  each ++ if ends = some own.data.size || own.header.major ≤ 2 then [] else [.gap]

/-- What is missing, and what has another type than it should (8, 9.2; version 2, 6.3, 6.4). Of a tag that is in no list, as anybody may add one, nothing is known. -/
def problemsOfTypes (own : Profile) : List Problem :=
  (own.tags.filterMap fun tag =>
    let name := characters tag.signature
    (own.names.tags.find? (·.1 = name)).bind fun (_, types) => if 8 ≤ tag.size && types.contains (characters (own.typeOf tag)) then none else some (.type name)) ++
  (own.tags.filterMap fun tag => if 8 ≤ tag.size && bigEndian own.data (tag.offset + 4) 4 = 0 then none else some .reserved).take 1 ++
  (own.required.filter fun name => (own.tag? name).isNone).map .missing

/-- Whether the data of a tag can be read as what its type says, and keep what that asks for (10). -/
def problemsOfContents (own : Profile) : List Problem :=
  let h := own.header
  let (space, connection) := (channels? h.space, channels? h.connection)
  let isXyz (n : Nat) : Bool := n = code "XYZ "
  let of (tag : Tag) : Bool :=
    let (data, name) := (own.dataOf tag, characters tag.signature)
    let byte (i : Nat) := bigEndian data i 1
    let isForward := name.startsWith "A2B" || name.startsWith "D2B" || name = "pre0"
    -- What goes in and what comes out (Table 25): a preview goes from the connection space to itself, and a gamut has one channel.
    let ends := if name.startsWith "A2B" || name.startsWith "D2B" then (space, connection) else if name.startsWith "B2A" || name.startsWith "B2D" then (connection, space)
      else if name = "gamt" then (connection, some 1) else (connection, connection)
    let fits (ins outs : Nat) : Bool := some ins = ends.1 && some outs = ends.2
    match characters (own.typeOf tag) with
    | "curv" => (Curve.read? data 0).isSome
    | "para" => (Curve.read? data 0).isSome && bigEndian data 10 2 = 0
    | "mft1" | "mft2" =>
      let isIdentity := (List.range 9).all fun k => fixed data (12 + 4 * k) = if k % 4 = 0 then 1 else 0
      (Element.older? data false).isSome && fits (byte 8) (byte 9) && byte 11 = 0 && (isIdentity || isXyz (if isForward then h.space else h.connection))
    | "mAB " | "mBA " =>
      let places := (List.range 5).map fun k => bigEndian data (12 + 4 * k) 4
      let grid := places[3]?.getD 0
      (Element.newer? data (own.typeOf tag = code "mAB ")).isSome && fits (byte 8) (byte 9) && bigEndian data 10 2 = 0 && places.all (· % 4 = 0) &&
        (grid = 0 || (data.extract (grid + byte 8) (grid + 16)).toList.all (· = 0) && bigEndian data (grid + 17) 3 = 0)
    | "mpet" =>
      let count := bigEndian data 12 4
      let places := (List.range (min count (data.size / 8))).map fun k => bigEndian data (16 + 8 * k) 4
      (Element.many? data).isSome && fits (bigEndian data 8 2) (bigEndian data 10 2) && places.all (fun i => i % 4 = 0 && 16 + 8 * count ≤ i) && places.contains (16 + 8 * count)
    | "cicp" => match own.codePoints? with
      | some (_, _, matrix, isFull) =>
        -- The numbers have a matrix when the channels are luma and chroma, and the tag is for images alone (9.2.17, 10.3).
        isFull ≤ 1 && (own.isOf "scnr" || own.isOf "mntr") && if h.space = code "YCbr" then matrix ≠ 0 else (h.space = code "RGB " || isXyz h.space) && matrix = 0
      | none => false
    | "sf32" => name ≠ "chad" || (own.adaptation?.bind Matrix3.inverse?).isSome
    | "ncl2" => own.named?.isSome && bigEndian data 16 4 = if bigEndian data 16 4 = 0 then 0 else space.getD 0
    | "XYZ " => (name ≠ "wtpt" || !own.isOf "mntr" || h.major ≤ 2 || own.point? "wtpt" = some h.illuminant) && 20 ≤ tag.size && tag.size % 12 = 8
    | _ => true
  own.tags.filterMap fun tag => if tag.size < 8 || of tag then none else some (.contents (characters tag.signature))

/-- Everything that a profile breaks. -/
def problems (own : Profile) : List Problem := own.problemsOfHeader ++ own.problemsOfTags ++ own.problemsOfTypes ++ own.problemsOfContents

end Profile

end Raster.Icc
