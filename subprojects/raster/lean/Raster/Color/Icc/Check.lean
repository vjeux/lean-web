import Raster.Color.Icc.Gen.V2
import Raster.Color.Icc.Gen.V4
import Raster.Color.Icc.Named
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
  -- [ICC.1:2001-04: 6.1.4/4, 16; 6.1.5/2, 3; 6.1.7/3; 6.4.1/1; 6.4.2/1; 6.4.3/1; 6.4.4/1; 6.4.5/1; 6.4.6/1; 6.4.7/1; 6.4.8/1; 6.4.9/1; 6.4.10/1; 6.4.11/1; 6.4.12/1; 6.4.13/1; 6.4.14/1; 6.4.15/1; 6.4.16/1; 6.4.17/1; 6.4.18/1; 6.4.19/1; 6.4.20/1; 6.4.21/1; 6.4.22/1; 6.4.23/1; 6.4.24/1; 6.4.25/1; 6.4.26/1; 6.4.27/1; 6.4.28/1; 6.4.29/1; 6.4.30/1; 6.4.31/1; 6.4.32/1; 6.4.33/1; 6.4.34/1; 6.4.35/1; 6.4.36/1; 6.4.37/1; 6.4.38/1; 6.4.39/1; 6.4.40/1; 6.4.41/1; 6.4.42/1; 6.4.43/1; 6.4.44/1; 6.4.45/1; 6.4.46/1; 6.4.47/1]
  if own.header.major ≤ 2 then { tags := Gen.V2.tags, classes := Gen.V2.classes, spaces := Gen.V2.spaces, platforms := Gen.V2.platforms }
  -- [ICC.1:2022: 7.2.5/6; 7.2.6/2, 5; 7.2.10/4; 9.2.1/1; 9.2.2/1; 9.2.3/1; 9.2.4/1; 9.2.5/1; 9.2.6/1; 9.2.7/1; 9.2.8/1; 9.2.9/1; 9.2.10/1; 9.2.11/1; 9.2.12/1; 9.2.13/1; 9.2.14/1; 9.2.15/1; 9.2.16/1; 9.2.17/1; 9.2.18/1; 9.2.19/1; 9.2.20/1; 9.2.21/1; 9.2.22/1; 9.2.23/1; 9.2.24/1; 9.2.25/1; 9.2.26/1; 9.2.27/1; 9.2.28/1; 9.2.29/1; 9.2.30/1; 9.2.31/1; 9.2.32/1; 9.2.33/1; 9.2.34/1; 9.2.35/1; 9.2.36/1; 9.2.37/1; 9.2.38/1; 9.2.39/1; 9.2.40/1; 9.2.41/1; 9.2.42/1; 9.2.43/1; 9.2.44/1; 9.2.45/1; 9.2.46/1; 9.2.47/1; 9.2.48/1; 9.2.49/1; 9.2.50/1; 9.2.51/1]
  else { tags := Gen.V4.tags, classes := Gen.V4.classes, spaces := Gen.V4.spaces, platforms := Gen.V4.platforms }

/-- The tags that a profile has to have (8; version 2, 6.3). Its class has up to three kinds: one channel by a curve, three by a matrix for X, Y and Z alone, and any number of them by tables. A profile keeps to the text when it has all tags of one
of its kinds. Where it has not, these are those of the first kind of which it has any. That of a white that was adapted is asked for where one was, which nobody can see (8.2). [ICC.1:2022: 9.1/7] -/
def required (own : Profile) : List String :=
  -- [ICC.1:2022: 7.1.2/1]
  let has (name : String) : Bool := (own.tag? name).isSome
  let space := channels? own.header.space
  let isXyz : Bool := own.header.connection = code "XYZ "
  let isNamed (space : Nat) : Bool := (characters space).endsWith "CLR"
  -- A space that the text doesn't have says nothing of the kind.
  let of (gray matrix tables : List String) : List (List String) := (if space.all (· = 1) then [gray] else []) ++ (if space.all (· = 3) && isXyz then [matrix] else []) ++ [tables]
  let kinds : List (List String) :=
    -- [ICC.1:2001-04: 6.3/4]
    if own.header.major ≤ 2 then match characters own.header.class_ with
      -- [ICC.1:2001-04: 6.3.1.1/1 to 3; 6.3.1.2/3 to 5, 24; 6.3.1.3/1 to 3]
      | "scnr" => of Gen.V2.Required.inputGray Gen.V2.Required.inputMatrix Gen.V2.Required.inputTables
      -- The text has no table for a display with tables and says in 6.3.2.2 that such a tag has to be there.
      -- [ICC.1:2001-04: 6.3.2.1/1 to 3; 6.3.2.2/1 to 3, 21]
      | "mntr" => [if space = some 1 then Gen.V2.Required.displayGray else if isXyz then Gen.V2.Required.displayMatrix else Gen.V2.Required.inputTables]
      -- [ICC.1:2001-04: 6.3.3.1/1 to 3; 6.3.3.2/1 to 3]
      | "prtr" => [if space = some 1 then Gen.V2.Required.outputGray else Gen.V2.Required.outputTables]
      -- [ICC.1:2001-04: 6.3.4.1/4 to 7]
      | "link" => [Gen.V2.Required.link]
      -- [ICC.1:2001-04: 6.3.4.2/4 to 8]
      | "spac" => [Gen.V2.Required.space]
      -- [ICC.1:2001-04: 6.3.4.3/4 to 8]
      | "abst" => [Gen.V2.Required.abstract_]
      -- [ICC.1:2001-04: 6.3.4.4/6 to 8]
      | "nmcl" => [Gen.V2.Required.named]
      | _ => []
    -- [ICC.1:2022: 8.1/1]
    else match characters own.header.class_ with
      -- [ICC.1:2022: 8.3.2/1, 2; 8.3.3/1 to 7, 14; 8.3.4/1, 2; F.3/18]
      | "scnr" => of Gen.V4.Required.inputGray Gen.V4.Required.inputMatrix Gen.V4.Required.inputTables
      -- [ICC.1:2022: 8.4.2/1 to 3; 8.4.3/1 to 7, 15; 8.4.4/1, 2]
      | "mntr" => of Gen.V4.Required.displayGray Gen.V4.Required.displayMatrix Gen.V4.Required.displayTables
      -- [ICC.1:2022: 8.5.2/1 to 10; 8.5.3/1, 2]
      | "prtr" => (if space = some 1 then [Gen.V4.Required.outputGray] else []) ++ [Gen.V4.Required.outputTables.filter fun name => name != "clrt" || isNamed own.header.space]
      -- [ICC.1:2022: 8.2/8; 8.6/1 to 7, 14, 16]
      | "link" => [Gen.V4.Required.link.filter fun name => (name != "clrt" || isNamed own.header.space) && (name != "clot" || isNamed own.header.connection)]
      -- [ICC.1:2022: 8.7/1 to 3]
      | "spac" => [Gen.V4.Required.space]
      -- [ICC.1:2022: 8.8/1, 2]
      | "abst" => [Gen.V4.Required.abstract_]
      -- [ICC.1:2022: 8.9/1, 2]
      | "nmcl" => [Gen.V4.Required.named]
      | _ => []
  -- [ICC.1:2022: 8.2/1 to 4]
  let common := if own.header.major ≤ 2 || own.isOf "link" then [] else Gen.V4.Required.common.filter (· != "chad")
  -- What only some of the kinds have says which one it is.
  let apart (kind : List String) : List String := kind.filter fun name => !kinds.all (·.contains name)
  common ++ (((kinds.find? fun kind => (apart kind).all has).or (kinds.find? fun kind => (apart kind).any has)).or kinds.head?).getD []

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
  /-- The number of the profile is not the sum of its bytes (7.2.18). -/
  | number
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
    -- [ICC.1:2022: 4.2/5; ICC.1:2001-04: 5.3.1/4]
    | [year, month, day, hours, minutes, seconds] => year ≠ 0 && 1 ≤ month && month ≤ 12 && 1 ≤ day && day ≤ 31 && hours ≤ 23 && minutes ≤ 59 && seconds ≤ 59
    | _ => false
  -- Rounded to four places (7.2.16).
  -- [ICC.1:2022: 7.2.16/2]
  let near (a b : Rat) : Bool := -1 ≤ 20000 * (a - b) && 20000 * (a - b) ≤ 1
  let isOld := h.major ≤ 2
  let when_ (isWrong : Bool) (what : Problem) : List Problem := if isWrong then [what] else []
  -- [ICC.1:2022: 7.2.4/1; ICC.1:2001-04: 6.1.3/5]
  let isDecimal := (List.range 8).all fun k => h.version / 16 ^ k % 16 ≤ 9
  let isConnection (n : Nat) : Bool := isNamed ["XYZ ", "Lab "] n
  -- [ICC.1:2022: 7.2.2/1; 7.2.4/3, 5; 7.2.5/1; ICC.1:2001-04: 6.1.3/5]
  when_ (h.size % 4 ≠ 0) .size ++ when_ (h.major ≠ 2 && h.major ≠ 4 || h.version % 2 ^ 16 ≠ 0 || !isDecimal) .version ++ when_ (!isNamed own.names.classes h.class_) .class_ ++
  -- Both sides of an abstract profile are a connection space.
  -- [ICC.1:2022: 8.8/4; ICC.1:2001-04: 6.3.4.3/2]
  when_ (!isNamed own.names.spaces h.space || own.isOf "abst" && !isConnection h.space) .space ++
  -- [ICC.1:2022: 7.2.7/1, 2; ICC.1:2001-04: 6.1.6/2 to 4]
  when_ (!if own.isOf "link" then isNamed own.names.spaces h.connection else isConnection h.connection) .connection ++
  when_ (!isTime) .created ++
  -- [ICC.1:2022: 3.1/13; 7.2.10/2, 3; 7.2.11/3, 4, 7, 8; 7.2.14/2, 6, 8; ICC.1:2001-04: 6.1.7/4; 6.1.8/2, 4, 5; 6.1.10/2, 4]
  when_ (h.platform ≠ 0 && !isNamed own.names.platforms h.platform) .platform ++ when_ (2 ≤ h.flags % 2 ^ 16 / 2) .flags ++ when_ (h.attributes % 2 ^ 32 / 16 ≠ 0) .attributes ++
  -- Of version 2 the lower half alone belongs to the text.
  -- [ICC.1:2022: 7.2.15/6; ICC.1:2001-04: 6.1/21; 6.1.11/2; A.1/19]
  when_ (3 < if isOld then h.intent % 2 ^ 16 else h.intent) .intent ++ when_ (!(near h.illuminant.1 white.1 && near h.illuminant.2.1 white.2.1 && near h.illuminant.2.2 white.2.2)) .illuminant ++
  -- Version 2 knows nothing of the sum and keeps all 44 bytes.
  -- [ICC.1:2022: 7.2.1/12; 7.2.19/1; ICC.1:2001-04: 6.1/23]
  when_ ((h.behind.extract (if isOld then 0 else 16) 44).toList.any (· ≠ 0)) .reserved

/-- What the table breaks (7.1.2, 7.3; version 2, 6.2). -/
def problemsOfTags (own : Profile) : List Problem :=
  -- [ICC.1:2022: 7.3.1/12]
  let isSame (a b : Tag) : Bool := a.offset = b.offset && a.size = b.size
  let each := own.tags.zipIdx.flatMap fun (tag, k) =>
    let before := own.tags.take k
    let name := characters tag.signature
    -- [ICC.1:2022: 7.3.1/9; 7.3.4/3; ICC.1:2001-04: 6.2/4; 6.2.2/4, 5]
    (if before.any (·.signature = tag.signature) then [.twice name] else []) ++ (if tag.offset % 4 ≠ 0 then [.place name] else []) ++
    -- [ICC.1:2022: 7.3.1/10, 11; ICC.1:2001-04: 6.3/15]
    (if before.any fun one => !isSame one tag && one.offset < tag.offset + tag.size && tag.offset < one.offset + one.size then [.overlap name] else [])
  -- [ICC.1:2022: 7.3.1/4; ICC.1:2001-04: 6.2/3]
  let places := (own.tags.map fun tag => (tag.offset, tag.size)).eraseDups.mergeSort fun a b => a.1 ≤ b.1
  -- The data follow each other, each with zeros up to the next multiple of 4.
  -- [ICC.1:2022: 7.1.2/7]
  let ends := places.foldl (init := some (132 + 12 * own.tags.length)) fun at_ (offset, size) =>
    -- [ICC.1:2022: 7.1.2/8, 9; 7.3.1/8; 7.4/1]
    at_.bind fun at_ => if offset = at_ && (own.data.extract (offset + size) (aligned (offset + size))).toList.all (· = 0) then some (aligned (offset + size)) else none
  -- [ICC.1:2022: 7.2.2/1]
  each ++ if ends = some own.data.size || own.header.major ≤ 2 then [] else [.gap]

/-- What is missing, and what has another type than it should (8, 9.2; version 2, 6.3, 6.4). Of a tag that is in no list, as anybody may add one, nothing is known. -/
def problemsOfTypes (own : Profile) : List Problem :=
  (own.tags.filterMap fun tag =>
    let name := characters tag.signature
    -- [ICC.1:2022: 9.1/3; 9.2.1/2; 9.2.2/3; 9.2.3/2; 9.2.4/2; 9.2.5/2; 9.2.6/2; 9.2.7/2; 9.2.8/2; 9.2.9/2; 9.2.10/2; 9.2.11/2; 9.2.12/2; 9.2.13/2; 9.2.14/2; 9.2.15/2; 9.2.16/2; 9.2.17/2; 9.2.18/2; 9.2.19/2; 9.2.20/2; 9.2.21/2; 9.2.22/2; 9.2.23/2; 9.2.24/2; 9.2.25/2; 9.2.26/2; 9.2.27/2; 9.2.28/2; 9.2.29/2; 9.2.30/3; 9.2.31/2; 9.2.32/2; 9.2.33/2; 9.2.34/2; 9.2.35/2; 9.2.36/2; 9.2.37/2; 9.2.38/2; 9.2.39/2; 9.2.40/2; 9.2.41/2; 9.2.42/2; 9.2.43/2; 9.2.44/2; 9.2.45/2; 9.2.46/2; 9.2.47/2; 9.2.48/2; 9.2.49/2; 9.2.50/2; 9.2.51/2; 10.1/8; ICC.1:2001-04: 6.3.3/2; 6.4/4; 6.4.1/1; 6.4.2/1; 6.4.3/1; 6.4.4/1; 6.4.5/1; 6.4.6/1; 6.4.7/1; 6.4.8/1; 6.4.9/1; 6.4.10/1; 6.4.11/1; 6.4.12/1; 6.4.13/1; 6.4.14/1; 6.4.15/1; 6.4.16/1; 6.4.17/1; 6.4.18/1; 6.4.19/1; 6.4.20/1; 6.4.21/1; 6.4.22/1; 6.4.23/1; 6.4.24/1; 6.4.25/1; 6.4.26/1; 6.4.27/1; 6.4.28/1; 6.4.29/1; 6.4.30/1; 6.4.31/1; 6.4.32/1; 6.4.33/1; 6.4.34/1; 6.4.35/1; 6.4.36/1; 6.4.37/1; 6.4.38/1; 6.4.39/1; 6.4.40/1; 6.4.41/1; 6.4.42/1; 6.4.43/1; 6.4.44/1; 6.4.45/1; 6.4.46/1; 6.4.47/1]
    (own.names.tags.find? (·.1 = name)).bind fun (_, types) => if 8 ≤ tag.size && types.contains (characters (own.typeOf tag)) then none else some (.type name)) ++
  -- [ICC.1:2022: 10.1/3; 10.3/3; 10.10/11; 10.11/10; 10.12.1/26; 10.13.1/27; 10.16.1/15; 10.17/15; 10.18/4; ICC.1:2001-04: 6.5/8; 6.5.3/4; 6.5.7/7; 6.5.8/7; 6.5.11/12; 6.5.14/4]
  (own.tags.filterMap fun tag => if 8 ≤ tag.size && bigEndian own.data (tag.offset + 4) 4 = 0 then none else some .reserved).take 1 ++
  (own.required.filter fun name => (own.tag? name).isNone).map .missing

/-- How many bytes a type has at least, in front of those whose number it says itself. -/
def leastOf (type : String) : Nat := match type with
  | "mft1" | "mft2" => 48
  | "mAB " | "mBA " => 32
  | _ => 8

/-- Whether the curves and the table of `lutAToBType` or `lutBToAType` have nothing but 0 behind them up to the next multiple of 4, where something else can begin. -/
def isPadded (data : ByteArray) : Bool :=
  let isForward := bigEndian data 0 4 = code "mAB "
  let (inputs, outputs) := (bigEndian data 8 1, bigEndian data 9 1)
  let (near, far) := if isForward then (outputs, inputs) else (inputs, outputs)
  let place (k : Nat) := bigEndian data (12 + 4 * k) 4
  let isBehind (stop : Nat) : Bool := isZero data stop (aligned stop - stop)
  let areCurves (k count : Nat) : Bool := place k = 0 || (several (fun i => (Curve.read? data i).bind fun (_, stop) => if isBehind stop then some ((), aligned stop) else none) count (place k)).isSome
  let values := (List.range inputs).foldl (fun n k => n * bigEndian data (place 3 + k) 1) outputs
  areCurves 0 near && areCurves 2 near && areCurves 4 far && (place 3 = 0 || isBehind (place 3 + 20 + bigEndian data (place 3 + 16) 1 * values))

/-- Whether the data of a tag can be read as what its type says, and keep what that asks for (10). -/
def problemsOfContents (own : Profile) : List Problem :=
  let h := own.header
  let (space, connection) := (channels? h.space, channels? h.connection)
  let isXyz (n : Nat) : Bool := n = code "XYZ "
  let of (tag : Tag) : Bool :=
    let (data, name) := (own.dataOf tag, characters tag.signature)
    let byte (i : Nat) := bigEndian data i 1
    -- A preview begins in the connection space.
    -- [ICC.1:2022: 10.10/45; 10.11/48; ICC.1:2001-04: 6.5.7/36; 6.5.8/38]
    let isForward := name.startsWith "A2B" || name.startsWith "D2B"
    -- What goes in and what comes out (Table 25): a preview goes from the connection space to itself, and a gamut has one channel.
    let ends := if name.startsWith "A2B" || name.startsWith "D2B" then (space, connection) else if name.startsWith "B2A" || name.startsWith "B2D" then (connection, space)
      -- [ICC.1:2022: 9.2.29/5; ICC.1:2001-04: 6.4.18/4]
      else if name = "gamt" then (connection, some 1) else (connection, connection)
    let fits (ins outs : Nat) : Bool := some ins = ends.1 && some outs = ends.2
    match characters (own.typeOf tag) with
    | "curv" => (Curve.read? data 0).isSome
    -- [ICC.1:2022: 10.18/7]
    | "para" => (Curve.read? data 0).isSome && bigEndian data 10 2 = 0
    | "mft1" | "mft2" =>
      let isIdentity := (List.range 9).all fun k => fixed data (12 + 4 * k) = if k % 4 = 0 then 1 else 0
      -- [ICC.1:2022: 10.10/14; 10.11/13; ICC.1:2001-04: 6.5.7/9; 6.5.8/9]
      (Element.older? data false).isSome && fits (byte 8) (byte 9) && byte 11 = 0 && (isIdentity || isXyz (if isForward then h.space else h.connection))
    | "mAB " | "mBA " =>
      let places := (List.range 5).map fun k => bigEndian data (12 + 4 * k) 4
      let grid := places[3]?.getD 0
      let isForward := own.typeOf tag = code "mAB "
      -- [ICC.1:2022: 10.12.1/26, 29; 10.13.1/27, 28]
      (Element.newer? data isForward).isSome && fits (byte 8) (byte 9) && bigEndian data 10 2 = 0 && places.all (· % 4 = 0) &&
        -- [ICC.1:2022: 10.12.1/30; 10.13.1/29]
        isPadded data &&
        -- [ICC.1:2022: 10.13.1/35]
        (isForward || isXyz h.connection || h.connection = code "Lab ") &&
        -- [ICC.1:2022: 10.12.3/13, 17; 10.13.5/12, 16]
        (grid = 0 || (data.extract (grid + byte 8) (grid + 16)).toList.all (· = 0) && bigEndian data (grid + 17) 3 = 0)
    | "mpet" =>
      -- [ICC.1:2022: 10.16.1/8, 9]
      (processElements data).isRight && fits (bigEndian data 8 2) (bigEndian data 10 2)
    | "cicp" => match own.codePoints? with
      | some (_, _, matrix, isFull) =>
        -- The numbers have a matrix when the channels are luma and chroma, and the tag is for images alone (9.2.17, 10.3).
        -- [ICC.1:2022: 9.2.17/6, 7; 10.3/7, 8]
        isFull ≤ 1 && (own.isOf "scnr" || own.isOf "mntr") && if h.space = code "YCbr" then matrix ≠ 0 else (h.space = code "RGB " || isXyz h.space) && matrix = 0
      | none => false
    -- [ICC.1:2022: 9.2.15/3]
    | "sf32" => name ≠ "chad" || (own.adaptation?.bind Matrix3.inverse?).isSome
    -- [ICC.1:2022: 10.17/4, 5; ICC.1:2001-04: 6.5.11/4, 5]
    | "ncl2" => (namedColors data).isRight && (bigEndian data 16 4 = 0 || some (bigEndian data 16 4) = space)
    -- [ICC.1:2022: 6.2.3/8; 9.2.36/7; 10.31/2; ICC.1:2001-04: 6.5.26/2]
    | "XYZ " => (name ≠ "wtpt" || !own.isOf "mntr" || h.major ≤ 2 || own.point? "wtpt" = some h.illuminant) && 20 ≤ tag.size && tag.size % 12 = 8
    | _ => true
  own.tags.filterMap fun tag => if tag.size < 8 || leastOf (characters (own.typeOf tag)) ≤ tag.size && of tag then none else some (.contents (characters tag.signature))

/-- Everything that a profile breaks. Whether its number is that of its bytes only somebody can say who has the MD5 of these. -/
def problems (own : Profile) (md5? : Option (ByteArray → ByteArray) := none) : List Problem :=
  -- [ICC.1:2022: 7.2.18/1]
  (if md5?.all own.hasItsNumber then [] else [.number]) ++ own.problemsOfHeader ++ own.problemsOfTags ++ own.problemsOfTypes ++ own.problemsOfContents

end Profile

end Raster.Icc
