import Raster.Color.Icc.Check

/-!
# Tests of ICC profiles

The profiles are made here, byte by byte, by what the texts say of them. Numbers in the comments are clauses of ICC.1:2022, and with "version 2" in front of ICC.1:2001-04.
-/

namespace Raster.IccTest

open Raster Raster.Icc
open Raster.Real (Interval)

/-! ## Making profiles -/

def u8 (n : Nat) : ByteArray := bigEndianBytes 1 n
def u16 (n : Nat) : ByteArray := bigEndianBytes 2 n
def u32 (n : Nat) : ByteArray := bigEndianBytes 4 n
def join (all : List ByteArray) : ByteArray := all.foldl (· ++ ·) .empty
def zeros (n : Nat) : ByteArray := join (List.replicate n (u8 0))

/-- `s15Fixed16Number` and `float32Number`. -/
def s15 (q : Rat) : ByteArray := u32 (((q * 65536 + 1 / 2).floor % 2 ^ 32).toNat)
def float (q : Rat) : ByteArray := u32 (Real.binary32.bitsOf (Real.binary32.nearest (q.toDyadic 200)))

/-- The data of a type: its name, four zeros and the rest. -/
def typed (type : String) (body : List ByteArray) : ByteArray := join ([type.toUTF8, u32 0] ++ body)

def padded (data : ByteArray) : ByteArray := data ++ zeros (aligned data.size - data.size)

def xyz (x y z : Rat) : ByteArray := typed "XYZ " [s15 x, s15 y, s15 z]
def gamma (g : Rat) : ByteArray := typed "curv" [u32 1, u16 (g * 256).floor.toNat]
def table (values : List Nat) : ByteArray := typed "curv" (u32 values.length :: values.map u16)
def para (kind : Nat) (values : List Rat) : ByteArray := typed "para" (u16 kind :: u16 0 :: values.map s15)

/-- What the header of a profile says. -/
structure Said where
  version : Nat := 0x04400000
  class_ : String := "mntr"
  space : String := "RGB "
  connection : String := "XYZ "
  intent : Nat := 0
  flags : Nat := 0
  attributes : Nat := 0
  platform : String := "\x00\x00\x00\x00"
  created : List Nat := [2026, 12, 31, 23, 59, 58]
  light : Rat × Rat × Rat := white
  behind : ByteArray := zeros 44

/-- A profile whose tags stand in their order, each at a multiple of 4. Two with the same data have them once. -/
def made (said : Said) (tags : List (String × ByteArray)) : ByteArray :=
  let start := 132 + 12 * tags.length
  let (rows, data) := tags.foldl (init := (([] : List (String × ByteArray × Nat)), ByteArray.empty)) fun (rows, data) (name, own) =>
    match rows.find? (·.2.1 = own) with
    | some (_, _, place) => (rows ++ [(name, own, place)], data)
    | none => (rows ++ [(name, own, start + data.size)], data ++ padded own)
  join ([u32 (start + data.size), u32 0, u32 said.version, said.class_.toUTF8, said.space.toUTF8, said.connection.toUTF8] ++ said.created.map u16 ++
    ["acsp".toUTF8, said.platform.toUTF8, u32 said.flags, u32 0, u32 0, bigEndianBytes 8 said.attributes, u32 said.intent, s15 said.light.1, s15 said.light.2.1, s15 said.light.2.2, u32 0, said.behind, u32 tags.length] ++
    rows.flatMap (fun (name, own, place) => [name.toUTF8, u32 place, u32 own.size]) ++ [data])

/-- Some bytes in the place of others. -/
def changed (data : ByteArray) (i : Nat) (own : ByteArray) : ByteArray := data.extract 0 i ++ own ++ data.extract (i + own.size) data.size

def text : ByteArray := typed "mluc" [u32 1, u32 12, "enUS".toUTF8, u32 2, u32 28, u16 65]
def common : List (String × ByteArray) := [("desc", text), ("cprt", text), ("wtpt", xyz white.1 white.2.1 white.2.2)]
def columns : List (String × ByteArray) := [("rXYZ", xyz (4361 / 10000) (2225 / 10000) (139 / 10000)), ("gXYZ", xyz (3851 / 10000) (7169 / 10000) (971 / 10000)), ("bXYZ", xyz (1431 / 10000) (606 / 10000) (7139 / 10000))]
def curves (own : ByteArray) : List (String × ByteArray) := [("rTRC", own), ("gTRC", own), ("bTRC", own)]
def display : List (String × ByteArray) := common ++ columns ++ curves (gamma (22 / 10))

def read (said : Said) (tags : List (String × ByteArray)) : Option Profile := Profile.read? (made said tags)

/-- Whether a number is between these bounds, and the bounds are near each other. -/
def near (x : Interval) (q : Rat) (by_ : Rat := 1 / 1000000) : Bool := (q - by_ ≤ x.low.toRat && x.high.toRat ≤ q + by_)
def allNear (all : List Interval) (wanted : List Rat) (by_ : Rat := 1 / 1000000) : Bool := all.length = wanted.length && (all.zip wanted).all fun (x, q) => near x q by_
def light (own : Light) : List Interval := [own.1, own.2.1, own.2.2]
def given_ (all : List Rat) : List Interval := all.map (Real.ofRat 60)

/-! ## The header and the tags -/

/-- spec 065 FR14: the header and the table are read with all their fields, and a profile that is cut short, has another signature or a tag outside of its bytes is none. What stands behind its size is no part of it. -/
def profiles_are_read_whole : Bool :=
  let said : Said := { intent := 3, flags := 3, attributes := 2 ^ 40 + 5, platform := "APPL" }
  let data := made said display
  let own := Profile.read? data
  let h := own.map (·.header)
  h.map (·.size) = some data.size && h.map (·.major) = some 4 && h.map (·.version) = some 0x04400000 && h.map (characters ·.class_) = some "mntr" && h.map (characters ·.space) = some "RGB " &&
  h.map (characters ·.connection) = some "XYZ " && h.map (·.created) = some said.created && h.map (characters ·.platform) = some "APPL" && h.map (·.flags) = some 3 && h.map (·.attributes) = some (2 ^ 40 + 5) &&
  h.map (·.intent) = some 3 && h.map (·.illuminant.2.1) = some 1 && own.map (fun own => own.tags.map fun tag => characters tag.signature) = some (display.map (·.1)) &&
  (own.bind (·.tag? "bTRC")).map (·.size) = some 14 && (own.bind (·.tag? "gTRC")).map (·.offset) = (own.bind (·.tag? "rTRC")).map (·.offset) &&
  Profile.read? (data ++ u32 7) = own && (Profile.read? (data.extract 0 (data.size - 1))).isNone && (Profile.read? (data.extract 0 131)).isNone && (Profile.read? (changed data 36 "acsq".toUTF8)).isNone &&
  (Profile.read? (changed data 128 (u32 9999))).isNone && (Profile.read? (changed data 140 (u32 data.size))).isNone && (Profile.read? .empty).isNone

#guard profiles_are_read_whole

/-- spec 065 FR14: every rule that the header, the table and the tags of a profile break is named, and a right one breaks none. -/
def problems_are_named : Bool :=
  let problems (said : Said) (tags : List (String × ByteArray)) := ((read said tags).map (·.problems)).getD [.size]
  -- A tag with a table, of which only the name counts here.
  let any : ByteArray := typed "mAB " []
  let missing (said : Said) (tags : List String) : List Profile.Problem := (problems said (common ++ tags.map (·, any))).filter (· matches .missing _)
  let after (i : Nat) (own : ByteArray) := ((Profile.read? (changed (made {} display) i own)).map (·.problems)).getD [.size]
  let row (k field : Nat) : Nat := 132 + 12 * k + 4 * field
  let withOut (name : String) := problems {} (display.filter (·.1 != name))
  problems {} display = [] && problems { version := 0x04400001 } display = [.version] && problems { version := 0x05000000 } display = [.version] &&
  problems { class_ := "scnr" } display = [] && problems { class_ := "abcd" } display = [.class_] && problems { space := "RGBA" } display = [.space] && problems { connection := "Luv " } display = [.connection, .missing "A2B0", .missing "B2A0"] &&
  [[0, 1, 1, 0, 0, 0], [2026, 0, 1, 0, 0, 0], [2026, 13, 1, 0, 0, 0], [2026, 1, 32, 0, 0, 0], [2026, 1, 0, 0, 0, 0], [2026, 1, 1, 24, 0, 0], [2026, 1, 1, 0, 60, 0], [2026, 1, 1, 0, 0, 60]].all
    (fun created => problems { created } display = [.created]) &&
  problems { platform := "TGNT" } display = [.platform] && problems { platform := "MSFT", flags := 0xFFFF0003 } display = [] && problems { flags := 4 } display = [.flags] &&
  problems { attributes := 16 } display = [.attributes] && problems { intent := 4 } display = [.intent] && problems { intent := 0x10001 } display = [.intent] &&
  problems { light := (95 / 100, 1, 109 / 100) } display = [.illuminant, .contents "wtpt"] && problems { behind := zeros 16 ++ u8 1 ++ zeros 27 } display = [.reserved] && problems { behind := u8 1 ++ zeros 43 } display = [] &&
  after (row 0 0) "cprt".toUTF8 = [.twice "cprt", .missing "desc"] && after (row 2 1) (u32 1) = [.place "wtpt", .gap, .type "wtpt", .reserved] && after (row 3 2) (u32 24) = [.overlap "gXYZ", .gap, .contents "rXYZ"] &&
  after (made {} display).size (u32 1) = [] && after 0 (u32 ((made {} display).size - 2)) = [.size, .gap] && ["desc", "cprt", "wtpt", "rXYZ", "gTRC"].all (fun name => withOut name = [.missing name]) &&
  problems {} (common ++ columns ++ curves (typed "data" [u32 0])) = [.type "rTRC", .type "gTRC", .type "bTRC"] && problems {} (("priv", typed "priv" []) :: display) = [] &&
  problems {} (common ++ columns ++ curves ("curv".toUTF8 ++ u32 1 ++ u32 0)) = [.reserved] &&
  -- What a class has to have.
  problems { class_ := "prtr", space := "CMYK", connection := "Lab " } common = ["A2B0", "A2B1", "A2B2", "B2A0", "B2A1", "B2A2", "gamt"].map .missing &&
  problems { class_ := "prtr", space := "5CLR", connection := "Lab " } common = ["A2B0", "A2B1", "A2B2", "B2A0", "B2A1", "B2A2", "gamt", "clrt"].map .missing &&
  problems { class_ := "prtr", space := "GRAY" } common = [.missing "kTRC"] && problems { class_ := "scnr", space := "GRAY" } common = [.missing "kTRC"] && problems { space := "GRAY" } common = [.missing "kTRC"] &&
  problems { connection := "Lab " } common = [.missing "A2B0", .missing "B2A0"] && problems { class_ := "scnr", connection := "Lab " } common = [.missing "A2B0"] &&
  problems { class_ := "link", space := "3CLR", connection := "7CLR" } [] = ["desc", "cprt", "pseq", "A2B0", "clrt", "clot"].map .missing && problems { class_ := "link", connection := "CMYK" } [] = ["desc", "cprt", "pseq", "A2B0"].map .missing &&
  problems { class_ := "spac" } common = [.missing "B2A0", .missing "A2B0"] && problems { class_ := "abst", space := "Lab " } common = [.missing "A2B0"] && problems { class_ := "abst" } common = [.space, .missing "A2B0"] &&
  problems { class_ := "nmcl" } common = [.missing "ncl2"] &&
  -- Of its kinds the one counts of which it has something, and a class with one channel can have tables in the place of the curve.
  problems { class_ := "scnr", space := "4CLR" } display = [.missing "A2B0"] && missing { space := "2CLR" } ["A2B0"] = [.missing "B2A0"] && missing { class_ := "scnr", space := "GRAY" } ["A2B0"] = [] &&
  missing { class_ := "prtr", space := "GRAY" } ["A2B1"] = ["A2B0", "A2B2", "B2A0", "B2A1", "B2A2", "gamt"].map .missing && missing {} ["rXYZ", "A2B0", "B2A0"] = [] && missing {} ["rXYZ", "A2B0"] = ["gXYZ", "bXYZ", "rTRC", "gTRC", "bTRC"].map .missing &&
  -- Version 2 has other types and other tags, and no rule on gaps.
  problems { version := 0x02400000 } display = [.type "desc", .type "cprt"] && problems { version := 0x02100000, platform := "TGNT" } [] = ["desc", "rXYZ", "gXYZ", "bXYZ", "rTRC", "gTRC", "bTRC", "wtpt", "cprt"].map .missing &&
  problems { version := 0x02100000, class_ := "prtr", space := "CMYK", connection := "Lab " } [] = ["desc", "A2B0", "B2A0", "gamt", "A2B1", "B2A1", "A2B2", "B2A2", "wtpt", "cprt"].map .missing &&
  problems { version := 0x02100000, behind := u8 1 ++ zeros 43, space := "GRAY" } [] = .reserved :: ["desc", "kTRC", "wtpt", "cprt"].map .missing

#guard problems_are_named

/-- spec 065 FR14: a color space has the number of channels that its name says (7.2.6, 10.10). -/
def spaces_have_their_channels : Bool :=
  Gen.V4.spaces.map (fun name => channels? (code name)) = [3, 3, 3, 3, 3, 3, 1, 3, 3, 4, 3, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15].map some && Gen.V2.spaces = Gen.V4.spaces &&
  channels? (code "1CLR") = none && channels? (code "GCLR") = none && channels? (code "abcd") = none

#guard spaces_have_their_channels

/-! ## Curves -/

def curve (data : ByteArray) : Option Icc.Curve := (Curve.read? data 0).map (·.1)
def value (own : Option Icc.Curve) (x : Rat) : Option Interval := own.bind (·.at_ 60 (Real.ofRat 60 x))
def back (own : Option Icc.Curve) (y : Rat) : Option Interval := own.bind (·.inverse? 60 (Real.ofRat 60 y))
def is (x : Option Interval) (q : Rat) (by_ : Rat := 1 / 1000000) : Bool := x.any (near · q by_)

/-- spec 065 FR14: a curve is a line without a number, a power with one, and with more the lines between them (10.6), and the five formulas have their two parts (10.18, Table 68). What is outside of 0 and 1 is cut. -/
def curves_have_their_values : Bool :=
  let line := curve (table [])
  let power := curve (gamma (5 / 2))
  let sampled := curve (table [0, 13107, 65535])
  let of (kind : Nat) (values : List Rat) := curve (para kind values)
  is (value line (3 / 10)) (3 / 10) && is (value power (1 / 4)) (1 / 32) && is (value power 1) 1 && is (value power 0) 0 &&
  is (value sampled 0) 0 && is (value sampled (1 / 4)) (1 / 10) && is (value sampled (1 / 2)) (1 / 5) && is (value sampled (3 / 4)) (3 / 5) && is (value sampled 1) 1 && is (value sampled 2) 1 && is (value sampled (-1)) 0 &&
  is (value (of 0 [2]) (3 / 10)) (9 / 100) && is (value (of 1 [2, 2, -1]) (3 / 4)) (1 / 4) && is (value (of 1 [2, 2, -1]) (1 / 4)) 0 && is (value (of 2 [2, 2, -1, 1 / 4]) (3 / 4)) (1 / 2) && is (value (of 2 [2, 2, -1, 1 / 4]) (1 / 4)) (1 / 4) &&
  is (value (of 3 [2, 1 / 2, 1 / 2, 1 / 8, 1 / 2]) (1 / 4)) (1 / 32) && is (value (of 3 [2, 1 / 2, 1 / 2, 1 / 8, 1 / 2]) (1 / 2)) (9 / 16) &&
  is (value (of 4 [2, 1 / 2, 1 / 2, 1 / 8, 1 / 2, 1 / 16, 1 / 32]) (1 / 2)) (5 / 8) && is (value (of 4 [2, 1 / 2, 1 / 2, 1 / 8, 1 / 2, 1 / 16, 1 / 32]) (1 / 4)) (1 / 16) &&
  is (value (of 2 [1, 2, 0, 0]) (3 / 4)) 1 && is (value (of 2 [1, 1, 0, -1 / 2]) (1 / 4)) 0 && is (value (of 0 [0]) (1 / 2)) 1 && is (value (of 0 [-1]) (1 / 2)) 1 && (value (of 0 [-1]) 0).isNone &&
  (of 1 [2, 0, 1]).isNone && (of 5 [1]).isNone && (of 3 [1, 1, 0]).isNone && (curve (table [1, 2, 3] |>.extract 0 17)).isNone && (curve ((gamma 2).extract 0 12)).isNone && (curve (typed "data" [u32 0])).isNone &&
  (Curve.read? (gamma 2 ++ u16 0 ++ para 1 [1, 1, 0]) 16).map (·.2) = some 40

#guard curves_have_their_values

/-- spec 065 FR14: the inverse of a curve takes the last number of a part that is flat, but the first one where that part is at the end, and the nearest value where there is none (F.1). A curve that rises and falls, or never does, has none. -/
def curves_are_inverted : Bool :=
  let flat := curve (table [0, 32768, 32768, 65535])
  let early := curve (table [6553, 6553, 65535])
  let late := curve (table [0, 65535, 65535])
  let falling := curve (table [65535, 32768, 32768, 0])
  let srgb := curve (para 3 [24 / 10, 1000 / 1055, 55 / 1055, 100 / 1292, 4045 / 100000])
  is (back flat (32769 / 65535)) (2 / 3) (1 / 30000) && is (back flat (32767 / 65535)) (1 / 3) (1 / 30000) && is (back (curve (table [0, 0, 65535])) 0) (1 / 2) && is (back flat (16384 / 65535)) (1 / 6) && is (back flat 1) 1 && is (back flat 0) 0 && is (back early 0) (1 / 2) && is (back early (6553 / 65535)) (1 / 2) && is (back late 1) (1 / 2) &&
  is (back falling 1) 0 && is (back falling (32767 / 65535)) (2 / 3) (1 / 30000) && is (back falling 0) 1 &&
  (back (curve (table [0, 9, 8, 65535])) (1 / 2)).isNone && (back (curve (table [7, 7, 7])) (1 / 2)).isNone && is (back (curve (gamma 2)) (1 / 4)) (1 / 2) && (back (curve (gamma 0)) (1 / 4)).isNone &&
  [0, 1 / 1000, 3 / 1000, 1 / 100, 1 / 2, 999 / 1000, 1].all (fun y => ((back srgb y).bind fun x => srgb.bind (·.at_ 60 x)).any (near · y (1 / 10000))) &&
  is (back (curve (para 2 [2, 1, 0, 1 / 4])) (1 / 8)) 0 && is (back (curve (para 2 [2, 1, 0, 1 / 4])) (1 / 2)) (1 / 2) && is (back (curve (para 4 [1, 1, 0, 0, 1 / 2, 0, 1 / 4])) (1 / 4)) (1 / 2) &&
  (back (curve (para 4 [2, 1, 0, -1, 1 / 2, 0, 1])) (1 / 4)).isNone && (back (curve (para 0 [0])) (1 / 4)).isNone

#guard curves_are_inverted

/-! ## Steps -/

def isSteps (own : Option (List Element)) (color wanted : List Rat) (by_ : Rat := 1 / 1000000) : Bool := ((own.bind (Element.runAll 60 · (given_ color))).any (allNear · wanted by_))

/-- The nine numbers of a matrix that changes nothing, and of one that turns the channels. -/
def one : List Rat := [1, 0, 0, 0, 1, 0, 0, 0, 1]
def turning : List Rat := [0, 1, 0, 0, 0, 1, 1, 0, 0]

def lut8 (ins outs grid : Nat) (numbers : List Rat) (before : List (Nat → Nat)) (values : List Nat) (behind : List (Nat → Nat)) : ByteArray :=
  let curve (f : Nat → Nat) : ByteArray := ⟨(Array.range 256).map fun k => (f k).toUInt8⟩
  typed "mft1" ([u8 ins, u8 outs, u8 grid, u8 0] ++ numbers.map s15 ++ before.map curve ++ values.map u8 ++ behind.map curve)
def lut16 (ins outs grid : Nat) (numbers : List Rat) (before : List (List Nat)) (values : List Nat) (behind : List (List Nat)) : ByteArray :=
  typed "mft2" ([u8 ins, u8 outs, u8 grid, u8 0] ++ numbers.map s15 ++ [u16 (before.head?.getD []).length, u16 (behind.head?.getD []).length] ++ before.flatMap (·.map u16) ++ values.map u16 ++ behind.flatMap (·.map u16))

/-- spec 065 FR14: `lut8Type` and `lut16Type` have a matrix for XYZ alone, curves, a table whose last channel changes first, and curves again (10.10, 10.11; version 2, 6.5.7, 6.5.8). -/
def older_tables_have_four_steps : Bool :=
  let straight : List (List Nat) := List.replicate 3 [0, 65535]
  -- At each corner the first channel is that of the last axis, the second that of the middle one, and the third that of the first one.
  let corners : List Nat := (List.range 8).flatMap fun k => [k % 2 * 65535, k / 2 % 2 * 65535, k / 4 * 65535]
  let wide := lut16 3 3 2 turning straight corners [[0, 0, 65535], [65535, 0, 0], [0, 65535, 65535]]
  let small := lut8 2 1 3 one [id, (255 - ·)] [0, 51, 102, 0, 51, 102, 255, 204, 153] [id]
  isSteps (Element.older? wide false) [1 / 4, 1 / 2, 3 / 4] [1 / 2, 0, 1 / 2] && isSteps (Element.older? wide false) [1 / 2, 1 / 4, 1] [1, 1 / 2, 1] &&
  isSteps (Element.older? wide true) [1 / 4, 1 / 2, 1] [0, 0, 1] &&
  -- On two axes with three numbers each, the second one turned around by its curve.
  isSteps (Element.older? small false) [0, 1] [0] && isSteps (Element.older? small false) [0, 0] [2 / 5] && isSteps (Element.older? small false) [3 / 4, 1] [1 / 2] && isSteps (Element.older? small false) [3 / 4, 3 / 4] [1 / 2] && isSteps (Element.older? small false) [1, 0] [3 / 5] &&
  (Element.older? (wide.extract 0 (wide.size - 1)) false).isNone && (Element.older? (lut16 3 3 1 one straight [1, 2, 3] straight) false).isNone && (Element.older? (lut16 1 1 2 one [[0]] [0, 1] [[0, 1]]) false).isNone &&
  (Element.older? (lut16 0 1 2 one [] [0] [[0, 1]]) false).isNone && (Element.older? (lut16 1 0 2 one [[0, 1]] [] []) false).isNone && (Element.older? (lut16 1 1 2 one [[0, 65535]] [0, 65535] [(List.range 4097).map fun _ => 0]) false).isNone

#guard older_tables_have_four_steps

/-- A tag of `lutAToBType` or `lutBToAType` with the steps that are there: its curves "B", the curves "M" with the matrix, and the curves "A" with the table. -/
def newer (type : String) (ins outs : Nat) (b : List ByteArray) (m : Option (List ByteArray × List Rat)) (a : Option (List ByteArray × List Nat × Nat × List Nat)) : ByteArray :=
  let inOne (all : List ByteArray) : ByteArray := join (all.map padded)
  let first := inOne b
  let matrix := (m.map fun (_, numbers) => join (numbers.map s15)).getD .empty
  let second := (m.map fun (all, _) => inOne all).getD .empty
  let clut := (a.map fun (_, grid, width, values) => padded (join (grid.map u8 ++ [zeros (16 - grid.length), u8 width, zeros 3] ++ values.map (bigEndianBytes width)))).getD .empty
  let third := (a.map fun (all, _) => inOne all).getD .empty
  let at_ (k : Nat) := 32 + ([first, matrix, second, clut].take k).foldl (fun n own => n + own.size) 0
  typed type ([u8 ins, u8 outs, u16 0, u32 (at_ 0), u32 (if m.isSome then at_ 1 else 0), u32 (if m.isSome then at_ 2 else 0), u32 (if a.isSome then at_ 3 else 0), u32 (if a.isSome then at_ 4 else 0), first, matrix, second, clut, third])

/-- spec 065 FR14: `lutAToBType` has its steps in the order A, table, M, matrix, B, and `lutBToAType` the other way round, in the four combinations that the text allows, with a matrix whose sums are cut to 0 and 1 (10.12, 10.13). -/
def newer_tables_have_up_to_five_steps : Bool :=
  let (line, square) := (table [], gamma 2)
  let half : List Rat := [1 / 2, 0, 0, 0, 1 / 2, 0, 0, 0, 1 / 2]
  let more : List Rat := [1 / 4, 3 / 4, -1]
  let axes : List Nat := (List.range 6).flatMap fun k => [k / 3 * 255, k % 3 * 51, 255]
  let forward (b : List ByteArray) m a := Element.newer? (newer "mAB " 3 3 b m a) true
  let backward (b : List ByteArray) m a := Element.newer? (newer "mBA " 3 3 b m a) false
  isSteps (forward [square, line, line] none none) [1 / 2, 1 / 2, 1] [1 / 4, 1 / 2, 1] && isSteps (backward [square, line, line] none none) [1 / 2, 1 / 2, 1] [1 / 4, 1 / 2, 1] &&
  -- M, matrix, B, and B, matrix, M: the sums are 3/8, 1 and 0 in one, and the squares come first or last.
  isSteps (forward [line, line, line] (some ([square, line, line], half ++ more)) none) [1 / 2, 1, 1] [3 / 8, 1, 0] && isSteps (forward [square, line, line] (some ([line, line, line], half ++ more)) none) [1 / 2, 1, 1] [1 / 4, 1, 0] &&
  isSteps (backward [line, line, line] (some ([square, line, line], half ++ more)) none) [1 / 2, 1, 1] [1 / 4, 1, 0] && isSteps (backward [square, line, line] (some ([line, line, line], half ++ more)) none) [1 / 2, 1, 1] [3 / 8, 1, 0] &&
  -- A table for two channels with two and three numbers, which gives three.
  isSteps (Element.newer? (newer "mAB " 2 3 [line, line, gamma 1] none (some ([square, line], [2, 3], 1, axes))) true) [1 / 2, 3 / 4] [1 / 4, 3 / 10, 1] &&
  isSteps (Element.newer? (newer "mAB " 2 3 [line, line, line] (some ([line, line, line], turning ++ [0, 0, 0])) (some ([line, line], [2, 3], 2, axes.map (257 * ·)))) true) [1 / 2, 3 / 4] [3 / 10, 1, 1 / 2] &&
  isSteps (Element.newer? (newer "mBA " 3 4 [line, line, line] (some ([line, line, line], turning ++ [0, 0, 0])) (some ([line, line, line, square], [2, 2, 2], 1, (List.range 8).flatMap fun k => [k / 4 * 255, k / 2 % 2 * 255, k % 2 * 255, 255 - k / 4 * 255]))) false)
    [1 / 4, 1 / 2, 3 / 4] [1 / 2, 3 / 4, 1 / 4, 1 / 4] &&
  -- What is no such combination.
  (Element.newer? (newer "mAB " 2 3 [line, line, line] none none) true).isNone && (Element.newer? (newer "mAB " 3 3 [line, line, line] none none) false).isNone && (Element.newer? (changed (newer "mAB " 3 3 [line, line, line] none none) 12 (u32 0)) true).isNone &&
  (Element.newer? (changed (newer "mAB " 3 3 [line, line, line] (some ([line, line, line], one ++ more)) none) 20 (u32 0)) true).isNone && (Element.newer? (changed (newer "mAB " 3 3 [line, line, line] (some ([line, line, line], one ++ more)) none) 16 (u32 0)) true).isNone &&
  (Element.newer? (changed (newer "mAB " 2 3 [line, line, line] none (some ([line, line], [2, 3], 1, axes))) 28 (u32 0)) true).isNone && (Element.newer? (newer "mAB " 2 3 [line, line, line] none (some ([line, line], [2, 3], 3, axes))) true).isNone &&
  (Element.newer? (newer "mAB " 2 3 [line, line, line] none (some ([line, line], [2, 1], 1, axes))) true).isNone && (Element.newer? (newer "mAB " 2 2 [line, line] (some ([line, line], one ++ more)) none) true).isNone

#guard newer_tables_have_up_to_five_steps

/-! ### `multiProcessElementsType` -/

def formula (kind : Nat) (values : List Rat) : ByteArray := typed "parf" ([u16 kind, u16 0] ++ values.map float)
def samples (values : List Rat) : ByteArray := typed "samf" (u32 values.length :: values.map float)
def pieces (breaks : List Rat) (all : List ByteArray) : ByteArray := typed "curf" ([u16 all.length, u16 0] ++ breaks.map float ++ all)
def element (type : String) (ins outs : Nat) (body : List ByteArray) : ByteArray := typed type ([u16 ins, u16 outs] ++ body)

/-- A set of curves, each at its place. -/
def set (all : List ByteArray) : ByteArray :=
  let start := 12 + 8 * all.length
  let places := (List.range all.length).map fun k => start + ((all.take k).map padded).foldl (fun n own => n + own.size) 0
  element "cvst" all.length all.length ((places.zip all).flatMap (fun (place, own) => [u32 place, u32 own.size]) ++ all.map padded)

def many (ins outs : Nat) (all : List ByteArray) : ByteArray :=
  let start := 16 + 8 * all.length
  let places := (List.range all.length).map fun k => start + ((all.take k).map padded).foldl (fun n own => n + own.size) 0
  typed "mpet" ([u16 ins, u16 outs, u32 all.length] ++ (places.zip all).flatMap (fun (place, own) => [u32 place, u32 own.size]) ++ all.map padded)

/-- spec 065 FR14: `multiProcessElementsType` has curves of several pieces, matrices and tables in any order, and nothing of it is cut but what goes into a table (10.16). With a kind that nobody knows it isn't used. -/
def elements_come_in_any_order : Bool :=
  let read? (own : ByteArray) : Option (List Element) := (processElements own).value?
  let run (ins outs : Nat) (all : List ByteArray) := isSteps (read? (many ins outs all))
  let only (own : ByteArray) (x y : Rat) : Bool := run 1 1 [set [own]] [x] [y]
  let line := formula 0 [1, 1, 0, 0]
  -- Below 0 a line, from there to 1 values at 1/4, 2/4, 3/4 and 1, and above it another formula.
  let three := pieces [0, 1] [formula 0 [1, 2, 0, 1 / 2], samples [1, 2, 3, 3], formula 0 [2, 1, 0, 2]]
  only (pieces [] [formula 0 [2, 3, 1, -1]]) (-1) 3 && only (pieces [] [formula 1 [2, 3, 99, 1, 5]]) 1 11 && only (pieces [] [formula 2 [2, 4, 1, 1 / 2, 1]]) 1 17 &&
  only three (-1) (-3 / 2) && only three 0 (1 / 2) && only three (1 / 8) (3 / 4) && only three (1 / 4) 1 && only three (5 / 8) (5 / 2) && only three 1 3 && only three 2 6 &&
  only (pieces [1 / 2] [line, formula 0 [1, 0, 0, 7]]) (1 / 2) (1 / 2) && only (pieces [1 / 2] [line, formula 0 [1, 0, 0, 7]]) (3 / 4) 7 &&
  -- Of two break-points at one place the samples behind them begin at the last one of those between them.
  only (pieces [0, 0, 1] [line, samples [9], samples [5], line]) (1 / 2) 7 &&
  run 2 3 [element "matf" 2 3 ([1, 2, 3, 4, 5, 6, 10, 20, 30].map float)] [1, -1] [9, 19, 29] && run 2 1 [element "clut" 2 1 ([u8 2, u8 3, zeros 14] ++ [0, 10, 20, 100, 110, 120].map float)] [1 / 2, 3 / 4] [65] &&
  run 2 1 [element "clut" 2 1 ([u8 2, u8 3, zeros 14] ++ [0, 10, 20, 100, 110, 120].map float)] [7, -1] [100] &&
  run 1 2 [element "bACS" 1 1 [u32 0], element "matf" 1 2 ([2, 3, 0, 0].map float), element "eACS" 2 2 [u32 0], set [pieces [] [formula 0 [1, 1, 0, 1]], pieces [] [line]]] [1 / 2] [2, 3 / 2] &&
  [many 1 1 [element "abcd" 1 1 [u32 0]], many 2 1 [element "matf" 1 1 ([1, 0].map float)], many 1 2 [element "matf" 1 1 ([1, 0].map float)], many 1 1 [element "matf" 1 2 ([1, 1, 0, 0].map float), element "matf" 1 1 ([1, 0].map float)],
    many 1 1 [], many 1 1 [set [pieces [] [samples [1]]]], many 1 1 [set [pieces [1, 0] [line, line, line]]], many 1 1 [element "clut" 1 1 ([u8 1, zeros 15] ++ [float 0])], many 1 1 [element "matf" 1 1 [float 1, u32 0x7F800000]]].all fun own => (read? own).isNone

#guard elements_come_in_any_order

/-- spec 065 FR14: some of what the text asks for makes a tag wrong, and it can be read all the same: bytes that have to be 0, sizes, and the first place. Where the rest is broken, nothing is read (10.16). -/
def wrong_elements_are_read_all_the_same : Bool :=
  let of (own : ByteArray) : Bool × Bool := ((processElements own).value?.isSome, (processElements own).isRight)
  let line := formula 0 [1, 1, 0, 0]
  let matrix := element "matf" 1 1 ([1, 0].map float)
  let own := many 1 1 [matrix]
  let curve := many 1 1 [set [pieces [] [line]]]
  let middle := many 1 1 [set [pieces [0, 1] [line, samples [1], line]]]
  let colors := many 1 1 [element "clut" 1 1 ([u8 2, zeros 15] ++ [0, 1].map float)]
  [own, curve, middle, colors, many 1 1 [matrix, element "bACS" 1 1 [u32 7]]].all (of · = (true, true)) &&
  -- The reserved bytes of the element, of a set of curves, of a curve, its segment and its samples, and what a table has for channels that are not there.
  [changed own 28 (u32 1), changed curve 28 (u32 1), changed curve 48 (u32 1), changed curve 54 (u16 1), changed curve 60 (u32 1), changed curve 66 (u16 1), changed middle 96 (u32 1), changed colors 37 (u8 2)].all (of · = (true, false)) &&
  -- A size that is not that of what stands there, for the element and for a curve.
  [many 1 1 [matrix ++ u32 0], changed curve 40 (u32 32), many 1 1 [element "bACS" 1 1 [u32 7, u32 0], matrix]].all (of · = (true, false)) &&
  -- A place behind the first one that is free, and one that is no multiple of 4.
  of (changed (changed (many 1 1 [zeros 4 ++ matrix]) 16 (u32 28)) 20 (u32 20)) = (true, false) && of (changed (many 1 1 [matrix, zeros 2 ++ matrix]) 24 (u32 54)) = (true, false) &&
  -- What cannot be read: a place outside, and a kind that the text does not have.
  [changed own 16 (u32 28), changed own 24 "matg".toUTF8, changed curve 56 "parg".toUTF8, changed curve 64 (u16 3)].all (of · = (false, false))

#guard wrong_elements_are_read_all_the_same

/-- spec 065 FR14: an interval that goes over break-points has the values of all segments that it touches, and with two break-points at one place the samples behind them begin at what the last of those segments says (10.16.2.2). -/
def curves_go_from_segment_to_segment : Bool :=
  let samples (values : List Rat) : Piece := .sampled { data := join (values.map float), start := 0, width := 4, count := values.length }
  let curve : Pieces := { breaks := [0, 0, 1], pieces := [.power 1 1 0 0, samples [3 / 4], samples [1 / 4, 1], .power 1 1 0 0] }
  let at_ (low high : Rat) : Option Interval := curve.at_ 60 ⟨(Real.ofRat 60 low).low, (Real.ofRat 60 high).high⟩
  let holds (own : Option Interval) (low high : Rat) : Bool := own.any fun own => near ⟨own.low, own.low⟩ low && near ⟨own.high, own.high⟩ high
  holds (at_ (1 / 4) (1 / 4)) (1 / 2) (1 / 2) && holds (at_ 1 1) 1 1 && holds (at_ 0 0) 0 0 && holds (at_ 2 2) 2 2 &&
  -- From before the one place to behind the other: from -1 to 2, and between the samples down to 1/4.
  holds (at_ (-1) 2) (-1) 2 && holds (at_ (1 / 4) (3 / 4)) (1 / 4) (5 / 8) && holds (at_ (1 / 2) 2) (1 / 4) 2

#guard curves_go_from_segment_to_segment

/-! ## The connection space -/

/-- spec 065 FR14: X, Y and Z are L*, a* and b* of their part of white and go back (A.3), below 0 on the line too (6.4), and have their numbers in each encoding: those of the text's own example (D.6.3), of white (Table 14) and of the darkest color (Table 16). -/
def connection_spaces_are_one : Bool :=
  let of (x y z : Rat) : Light := (Real.ofRat 60 x, Real.ofRat 60 y, Real.ofRat 60 z)
  let isLab (color : Light) (wanted : List Rat) (by_ : Rat) : Bool := (toLab? 60 color).any fun own => allNear (light own) wanted by_
  let isNumbers (encoding : Encoding) (color : Light) (wanted : List Rat) : Bool := (encoding.encode 60 color).any (allNear · (wanted.map (· / 65535)) (1 / 65535))
  let (snow, coal, ink) := (of white.1 white.2.1 white.2.2, of (134 / 10000) (138 / 10000) (116 / 10000), of darkest.1 darkest.2.1 darkest.2.2)
  isLab snow [100, 0, 0] (1 / 1000000) && isLab coal [118 / 10, 28 / 100, -3 / 10] (1 / 10) && isLab ink [31373 / 10000, 0, 0] (1 / 50) && isLab (of 0 (-1 / 10) 0) [-9033 / 100, 38935 / 100, -15574 / 100] (1 / 100) &&
  isNumbers .xyz snow [0x7B6B, 0x8000, 0x6996] && isNumbers .lab snow [0xFFFF, 0x8080, 0x8080] && isNumbers .older snow [0xFF00, 0x8000, 0x8000] && isNumbers .xyz coal [439, 452, 380] && isNumbers .lab (toXyz 60 (of (118 / 10) (28 / 100) (-3 / 10))) [7733, 32968, 32819] && isNumbers .xyz ink [0x6E, 0x72, 0x5E] &&
  (Encoding.lab.decode 60 (given_ [0x0808 / 65535, 0x8080 / 65535, 0x8080 / 65535])).any (fun own => allNear (light own) [darkest.1, darkest.2.1, darkest.2.2] (1 / 100000)) &&
  isNumbers .xyz (of (-1) 3 (1 / 2)) [0, 0xFFFF, 0x4000] && isNumbers .lab (of 0 1 0) [0xFFFF, 0, 0xFFFF] &&
  (Encoding.older.decode 60 (given_ [1, 32768 / 65535, 32768 / 65535])).any (fun own => allNear (light own) [white.1, 1, white.2.2] (1 / 100000)) &&
  [(1 / 2, 1 / 3, 1 / 5), (1 / 1000, 1 / 500, 0), (-1 / 10, 1 / 100, 3)].all fun (x, y, z) => ((toLab? 60 (of x y z)).map (toXyz 60)).any fun own => allNear (light own) [x, y, z]

#guard connection_spaces_are_one

/-! ## Which tag counts -/

/-- A table of `lut16Type` for one channel, whose three values are the same for every color. -/
def flat (a b c : Nat) : ByteArray := lut16 1 3 2 one [[0, 65535]] [a, b, c, a, b, c] (List.replicate 3 [0, 65535])

/-- spec 065 FR14: a tag with `float32Number`s comes before the tables, the table of an intent before that of the perceptual one, and that before the curves (8.10.2, 9.1). A tag that can't be used is as if it weren't there, and a link and an abstract profile have one tag each. -/
def intents_choose_their_tags : Bool :=
  let gray : Said := { space := "GRAY" }
  let way (said : Said) (tags : List (String × ByteArray)) (intent : Intent) : Option (List Interval) := ((read said tags).bind fun own => own.connected? 60 intent (given_ [1])).map light
  let isWay (said : Said) (tags : List (String × ByteArray)) (intent : Intent) (wanted : Rat) : Bool := (way said tags intent).any fun own => near (own[1]?.getD default) wanted (1 / 10000)
  let direct (y : Rat) : ByteArray := many 1 3 [element "matf" 1 3 ([0, 0, 0, 0, y, 0].map float)]
  let curve := ("kTRC", table [0, 32768])
  let tables := [("A2B0", flat 0 3277 0), ("A2B1", flat 0 6554 0), ("A2B2", flat 0 9830 0)]
  let all := curve :: tables
  let reals := [("D2B0", direct (1 / 20)), ("D2B1", direct (1 / 40)), ("D2B2", direct (1 / 50)), ("D2B3", direct (1 / 80))]
  -- A profile that changes the connection space, and has one tag for that whatever the intent is.
  let all3 (k : Nat) : List Nat := (List.range 8).flatMap fun _ => [0, k, 0]
  let whole (k : Nat) : ByteArray := lut16 3 3 2 one (List.replicate 3 [0, 65535]) (all3 k) (List.replicate 3 [0, 65535])
  let fixed (y : Rat) : ByteArray := many 3 3 [element "matf" 3 3 ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, y, 0].map float)]
  let isChange (tags : List (String × ByteArray)) (wanted : Rat) : Bool :=
    ((read { class_ := "abst", space := "XYZ " } tags).bind fun own => own.changed? 60 (Real.ofRat 60 (1 / 2), Real.ofRat 60 (1 / 3), Real.ofRat 60 (1 / 4))).any fun color => near color.2.1 wanted (1 / 10000)
  isWay gray [curve] .perceptual (1 / 2) && isWay gray [curve] .absolute (1 / 2) &&
  isWay gray all .perceptual (1 / 10) && isWay gray all .relative (1 / 5) && isWay gray all .absolute (1 / 5) && isWay gray all .saturation (3 / 10) &&
  isWay gray (all.take 2) .relative (1 / 10) && isWay gray (all.take 2) .saturation (1 / 10) && isWay gray [curve, ("A2B1", flat 0 6554 0)] .perceptual (1 / 2) &&
  isWay gray (all ++ reals) .perceptual (1 / 20) && isWay gray (all ++ reals) .relative (1 / 40) && isWay gray (all ++ reals) .saturation (1 / 50) && isWay gray (all ++ reals) .absolute (1 / 80) &&
  isWay gray (all ++ reals.take 1) .relative (1 / 5) && isWay gray (("D2B0", many 1 3 [element "abcd" 1 3 []]) :: all) .perceptual (1 / 10) &&
  isChange [("A2B0", whole 3277), ("D2B0", fixed (1 / 20)), ("D2B1", fixed (1 / 40))] (1 / 20) && isChange [("A2B0", whole 3277), ("A2B1", whole 6554)] (1 / 10) && !isChange [("A2B1", whole 3277)] (1 / 10) &&
  (way { gray with class_ := "abst" } tables .relative).isNone && ((read gray all).bind fun own => own.changed? 60 (.point 0, .point 0, .point 0)).isNone &&
  (way { gray with connection := "Lab " } [curve] .relative).any (fun own => allNear own [white.1 * (18419 / 100000), 18419 / 100000, white.2.2 * (18419 / 100000)] (1 / 10000)) &&
  (way {} display .relative).isNone && ((read {} display).bind fun own => own.way? .backward .relative).isSome && ((read { connection := "Lab " } display).bind fun own => own.way? .forward .relative).isNone &&
  [0, 1, 2, 3, 4].map Intent.ofNumber? = [some .perceptual, some .relative, some .saturation, some .absolute, none]

#guard intents_choose_their_tags

/-! ## From device to device -/

/-- spec 065 FR14: a color of one device becomes that of another through the connection space; with the same matrix on both sides it is what their curves say (F.3), one that the other device doesn't have is cut, and gray takes what Y says (F.2). The absolute intent keeps the
colors of the paper, by the white of each medium (6.3.2.2), and a link has the numbers of the other device itself (8.6). -/
def colors_go_from_device_to_device : Bool :=
  let isOn (a b : Option Profile) (intent : Intent) (color wanted : List Rat) (by_ : Rat := 1 / 100000) : Bool := (do convert? (← a) (← b) intent color 60).any (allNear · wanted by_)
  let of (g : Rat) := read {} (common ++ columns ++ curves (gamma g))
  let turned := read {} (common ++ (columns.drop 1 ++ columns.take 1).zipWith (fun (_, own) (name, _) => (name, own)) columns ++ curves (gamma 1))
  let gray := read { space := "GRAY" } (common ++ [("kTRC", gamma 2)])
  let paper (y : Rat) := read { class_ := "scnr", space := "GRAY" } [("desc", text), ("cprt", text), ("wtpt", xyz (white.1 * y) y (white.2.2 * y)), ("kTRC", gamma 1)]
  isOn (of 1) (of 2) .relative [1 / 4, 1 / 9, 1] [1 / 2, 1 / 3, 1] && isOn (of 2) (of 1) .perceptual [1 / 2, 1 / 3, 1] [1 / 4, 1 / 9, 1] && isOn (of 1) turned .saturation [1 / 4, 1 / 2, 1] [1 / 2, 1, 1 / 4] &&
  isOn (of 1) gray .relative [0, 1, 0] [8467 / 10000] (1 / 1000) && isOn gray (of 1) .relative [1 / 2] [1 / 4, 1 / 4, 1 / 4] (1 / 1000) &&
  isOn (paper (1 / 2)) (paper (3 / 4)) .relative [3 / 10] [3 / 10] && isOn (paper (1 / 2)) (paper (3 / 4)) .absolute [3 / 10] [1 / 5] (1 / 10000) && isOn (paper 1) (paper (1 / 2)) .absolute [3 / 4] [1] &&
  ((read { class_ := "link", space := "GRAY", connection := "CMYK" } [("A2B0", lut16 1 4 2 one [[0, 65535]] [0, 1, 2, 3, 65535, 32768, 2, 3] (List.replicate 4 [0, 65535]))]).bind (·.linked? [1 / 2] 60)).any (allNear · [1 / 2, 32769 / 131070, 2 / 65535, 3 / 65535] (1 / 100000)) &&
  ((of 1).bind (·.linked? [1, 1, 1])).isNone

#guard colors_go_from_device_to_device

/-- spec 065 FR14: the darkest color of the perceptual intent is 0 in version 2 and not in version 4, so what goes from tables of one to tables of the other is scaled between it and white; with a matrix, and for the other intents, it stays (6.3.4.3). -/
def black_is_scaled_between_versions : Bool :=
  let to (said : Said) (name : String) := read { said with space := "GRAY" } [(name, lut16 3 1 2 one (List.replicate 3 [0, 65535]) [0, 0, 65535, 65535, 0, 0, 65535, 65535] [[0, 65535]])]
  let from_ (said : Said) (name : String) (y : Nat) := read { said with space := "GRAY" } [(name, flat 0 y 0)]
  let (two, four) : Said × Said := ({ version := 0x02400000 }, {})
  let isOn (a b : Option Profile) (intent : Intent) (wanted : Rat) : Bool := (do convert? (← a) (← b) intent [0] 60).any (allNear · [wanted * 32768 / 65535] (1 / 100000))
  isOn (from_ two "A2B0" 0) (to four "B2A0") .perceptual darkest.2.1 && isOn (from_ two "A2B0" 32768) (to four "B2A0") .perceptual 1 && isOn (from_ four "A2B0" 114) (to two "B2A0") .perceptual 0 && isOn (from_ four "A2B0" 32768) (to two "B2A0") .perceptual 1 &&
  isOn (from_ four "A2B0" 114) (to four "B2A0") .perceptual (114 / 32768) && isOn (from_ two "A2B0" 114) (to two "B2A0") .perceptual (114 / 32768) && isOn (from_ two "A2B1" 114) (to four "B2A1") .relative (114 / 32768) &&
  isOn (read { two with space := "GRAY" } [("kTRC", table [0, 65535])]) (to four "B2A0") .perceptual 0

#guard black_is_scaled_between_versions

/-! ## Other tags -/

/-- spec 065 FR14: the numbers of H.273, the matrix of the light that a device was measured under, the colors with names, and the sum over a profile are where the text has them (7.2.18, 9.2.15, 9.2.17, 10.17). -/
def other_tags_are_read : Bool :=
  let adapted := typed "sf32" ([10478 / 10000, 229 / 10000, -502 / 10000, 296 / 10000, 9905 / 10000, -171 / 10000, -92 / 10000, 151 / 10000, 7521 / 10000].map s15)
  let name (s : String) : ByteArray := s.toUTF8 ++ zeros (32 - s.utf8ByteSize)
  let inks := typed "ncl2" ([u32 0, u32 2, u32 3, name "ICC ", name " C", name "red"] ++ [0x8000, 0xFF00, 0x8000, 65535, 0, 13107].map u16 ++ [name "blue"] ++ [0xFF00, 0x8000, 0x8000, 0, 0, 65535].map u16)
  let own := read {} (display ++ [("chad", adapted), ("cicp", typed "cicp" [u8 9, u8 16, u8 0, u8 1])])
  let named := read { class_ := "nmcl", connection := "Lab " } (common ++ [("ncl2", inks)])
  let sum (data : ByteArray) : ByteArray := ⟨(Array.range 16).map fun k => (data.toList.zipIdx.foldl (fun n ((b, i) : UInt8 × Nat) => if i % 16 = k then n + b.toNat else n) 0).toUInt8⟩
  -- A list of colors that says more than it has, and one whose first name goes on without an end.
  let list (own : ByteArray) := (read { class_ := "nmcl", connection := "Lab " } (common ++ [("ncl2", own)])).map fun own => (own.named?.isSome, own.problems)
  let with_ (behind : ByteArray) (flags intent : Nat) := read { behind, flags, intent } display
  own.map (·.problems) = some [] && own.bind (·.codePoints?) = some (9, 16, 0, 1) && (read {} display).bind (·.codePoints?) = none &&
  (own.bind (·.measuredWhite?)).any (fun (x, y, z) => allNear (given_ [x, y, z]) [9505 / 10000, 1, 1089 / 1000] (1 / 1000)) && ((read {} display).bind (·.adaptation?)).isNone &&
  (read {} (display ++ [("chad", typed "sf32" ((List.replicate 9 (1 / 2)).map s15))])).map (·.problems) = some [.contents "chad"] && (read { class_ := "prtr", space := "GRAY" } (common ++ [("kTRC", gamma 1), ("cicp", typed "cicp" [u8 1, u8 1, u8 0, u8 1])])).map (·.problems) = some [.contents "cicp"] &&
  (read {} (display ++ [("cicp", typed "cicp" [u8 1, u8 1, u8 1, u8 1])])).map (·.problems) = some [.contents "cicp"] &&
  list (changed inks 12 (u32 3)) = some (false, [.contents "ncl2"]) && list (inks ++ u16 0) = some (true, [.contents "ncl2"]) && list (changed inks 84 (join (List.replicate 32 (u8 65)))) = some (true, [.contents "ncl2"]) &&
  list (changed inks 20 (u8 201)) = some (true, [.contents "ncl2"]) &&
  (named.bind (·.named?)).map (·.map fun one => (one.name, one.device)) = some [("ICC red C", [1, 0, 1 / 5]), ("ICC blue C", [0, 0, 1])] && named.map (·.problems) = some [] &&
  ((named.bind fun own => (own.named?.bind (·[1]?)).bind (own.placeOf? · 60)).any fun own => allNear (light own) [white.1, 1, white.2.2] (1 / 100000)) &&
  ((with_ (zeros 44) 0 0).bind (·.number?)) = none && ((with_ (zeros 44) 0 0).bind fun own => (with_ (sum own.data ++ zeros 28) 3 2).map fun given => given.number? = some (sum given.hashed) && given.hashed = own.data) = some true &&
  ((with_ (u8 1 ++ zeros 43) 0 0).map fun own => own.number? = some (u8 1 ++ zeros 15) && own.problems (some sum) = [.number] && own.problems = []) = some true &&
  ((with_ (zeros 44) 0 0).bind fun own => (with_ (sum own.data ++ zeros 28) 3 2).map fun given => given.problems (some sum) = [] && own.problems (some sum) = []) = some true

#guard other_tags_are_read

/-- spec 065 FR14: the data of a tag are looked at too: the channels that go in and out, bytes that have to be 0, places at multiples of 4, and a matrix that is the identity for other colors than XYZ (10). -/
def contents_are_looked_at : Bool :=
  let gray : Said := { class_ := "scnr", space := "GRAY" }
  let broken (said : Said) (tags : List (String × ByteArray)) (name : String) : Bool := (read said (common ++ tags)).map (·.problems) = some (if name = "" then [] else [.contents name])
  let line := table []
  let forward := newer "mAB " 1 3 [line, line, line] none (some ([line], [2], 1, [0, 1, 2, 3, 4, 5]))
  let curve := [("kTRC", line)]
  broken gray (curve ++ [("A2B0", flat 1 2 3)]) "" && broken gray (curve ++ [("A2B0", lut16 2 3 2 one (List.replicate 2 [0, 1]) (List.replicate 12 0) (List.replicate 3 [0, 1]))]) "A2B0" && broken gray (curve ++ [("B2A0", flat 1 2 3)]) "B2A0" &&
  broken gray (curve ++ [("A2B0", changed (flat 1 2 3) 11 (u8 1))]) "A2B0" && broken gray (curve ++ [("A2B0", changed (flat 1 2 3) 16 (u32 1))]) "A2B0" && broken gray (curve ++ [("A2B0", (flat 1 2 3).extract 0 70)]) "A2B0" &&
  broken gray (curve ++ [("A2B0", forward)]) "" && broken gray (curve ++ [("A2B0", changed forward 10 (u8 1))]) "A2B0" && broken gray (curve ++ [("A2B0", changed forward (32 + 36 + 1) (u8 2))]) "A2B0" && broken gray (curve ++ [("A2B0", changed forward (32 + 36 + 17) (u8 2))]) "A2B0" &&
  broken gray (curve ++ [("gamt", lut16 3 1 2 one (List.replicate 3 [0, 1]) (List.replicate 8 0) [[0, 1]])]) "" && broken gray (curve ++ [("gamt", flat 1 2 3)]) "gamt" && broken gray (curve ++ [("pre1", lut16 3 3 2 turning (List.replicate 3 [0, 1]) (List.replicate 24 0) (List.replicate 3 [0, 1]))]) "" &&
  broken gray (curve ++ [("D2B0", many 1 3 [element "matf" 1 3 ([0, 0, 0, 0, 0, 0].map float)])]) "" && broken gray (curve ++ [("D2B0", many 1 1 [element "matf" 1 1 ([0, 0].map float)])]) "D2B0" &&
  broken gray [("kTRC", changed (para 0 [1]) 10 (u16 1))] "kTRC" && broken gray [("kTRC", (table [1, 2, 3]).extract 0 16)] "kTRC"

#guard contents_are_looked_at

end Raster.IccTest
