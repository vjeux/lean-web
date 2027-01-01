import Pdf.Jpeg2000.Extension

/-!
# The headers of a codestream (ITU-T T.800, A.3 to A.9)

The main header is about the whole image. A tile comes in one or more parts, each with a header of its own, and what that says goes before
what the main header says (A.6).
-/

namespace Pdf.Jpeg2000

open Gen (Marker Need Parameter)

/-! ## How components are coded (A.6.1, A.6.2) -/

/-- How the bits of a code-block are coded beside the usual way (table A.19). -/
structure BlockStyle where
  /-- From the fifth bit-plane on, two of the three passes have their bits as they are (D.6). -/
  bypasses : Bool := false
  /-- The contexts begin anew with each pass. -/
  resets : Bool := false
  /-- Each pass has data of its own (D.4). -/
  terminates : Bool := false
  /-- Nothing of the next four rows is looked at (D.7). -/
  isCausal : Bool := false
  isPredictable : Bool := false
  /-- Four bits that are known stand behind each bit-plane (D.5). -/
  hasSymbols : Bool := false
deriving Repr, DecidableEq, Inhabited

/-- What there is for a component (table A.15). -/
structure Coding where
  levels : Nat
  /-- The exponents of the largest size of a code-block. -/
  xcb : Nat
  ycb : Nat
  style : BlockStyle := {}
  isReversible : Bool
  /-- The exponents of the size of a precinct, for each resolution level from the lowest one on. Without them all are 15. -/
  precincts : Option (List (Nat × Nat)) := none
deriving Repr, DecidableEq, Inhabited

/-- What stands behind the coding style, for a component (table A.15), and for tables A.18 to A.21 the values in it. The upper four bits for the size of
a block are none of its value: they have to be 0, and a decoder ignores them (A.1.3/15, 16; table A.18). So it does with the upper two of the style, but where
the stream needs another text, whose coder has blocks of its own there. -/
def readCoding (extension : Option String) (hasPrecincts : Bool) : Reader Coding := do
  let levels ← number 1
  if 32 < levels then refuse "A.6.1"
  let (wide, high) := (← number 1, ← number 1)
  note "A.1.3" (16 ≤ wide || 16 ≤ high)
  let (xcb, ycb) := (wide % 16 + 2, high % 16 + 2)
  if 10 < xcb || 10 < ycb || 12 < xcb + ycb then refuse "A.6.1"
  let style ← number 1
  reserved "A.6.1" extension (64 ≤ style)
  let isReversible ← match ← number 1 with
    | 0 => pure false
    | 1 => pure true
    | _ => refuse "A.6.1"
  let precincts ← if hasPrecincts then some <$> (List.range (levels + 1)).mapM fun r => do
      let own ← number 1
      if 0 < r && (own % 16 = 0 || own / 16 = 0) then refuse "B.6"
      return (own % 16, own / 16)
    else pure none
  note "A.6.1" (0 < (← left))
  return {
    levels, xcb, ycb, isReversible, precincts
    style := {
      bypasses := style.testBit 0, resets := style.testBit 1, terminates := style.testBit 2, isCausal := style.testBit 3
      isPredictable := style.testBit 4, hasSymbols := style.testBit 5 } }

/-- In which order the packets of a tile come (table A.16), by the letters of 4.1: layer, resolution level, component and position. -/
inductive Progression where
  | LRCP
  | RLCP
  | RPCL
  | PCRL
  | CPRL
deriving Repr, DecidableEq, Inhabited

def readProgression : Reader Progression := do
  match ← number 1 with
  | 0 => return .LRCP
  | 1 => return .RLCP
  | 2 => return .RPCL
  | 3 => return .PCRL
  | 4 => return .CPRL
  | _ => refuse "A.6.1"

/-- COD (A.6.1, tables A.12 to A.14, A.17). -/
structure Style where
  /-- Whether a packet can have a marker in front of it, and whether each header has one behind it (A.8). -/
  marksPackets : Bool := false
  marksHeaders : Bool := false
  progression : Progression := .LRCP
  layers : Nat := 1
  /-- Whether the first three components were transformed together (annex G). -/
  isTransformed : Bool := false
  /-- Whether others come out of the components by arrays (see T.801, table A.8). -/
  hasArrays : Bool := false
  coding : Coding
deriving Repr, DecidableEq, Inhabited

def readStyle (extension : Option String) : Reader Style := do
  let style ← number 1
  let extended := (← get).extended
  if extended.isSome then stopForStyle style
  reserved "A.6.1" extension (8 ≤ style)
  let progression ← readProgression
  let layers ← number 2
  if layers = 0 then refuse "A.6.1"
  let (isTransformed, hasArrays) ← match ← number 1, usesArrays extended with
    | 0, _ => pure (false, false)
    | 1, _ => pure (true, false)
    | 2, true => pure (false, true)
    | 4, true | 6, true => stopFor "wavelets across the components (J.3.2)"
    | _, _ => refuse "A.6.1"
  return {
    marksPackets := style.testBit 1, marksHeaders := style.testBit 2, progression, layers, isTransformed, hasArrays
    coding := ← readCoding extension (style.testBit 0) }

/-- Which component a segment is about: one byte, or two where there are more than 256 of them. -/
def readComponent (count : Nat) (part : String) : Reader Nat := do
  let own ← number (if count < 257 then 1 else 2)
  if own < count then return own else refuse part

/-- COC (A.6.2). -/
def readComponentStyle (extension : Option String) (count : Nat) : Reader (Nat × Coding) := do
  let component ← readComponent count "A.6.2"
  let style ← number 1
  note "A.6.2" (2 ≤ style)
  return (component, ← readCoding extension (style.testBit 0))

/-- RGN (A.6.3): by how many bits the coefficients of a region stand above the others (annex H). -/
def readRegion (count : Nat) : Reader (Nat × Nat) := do
  let component ← readComponent count "A.6.3"
  if (← number 1) ≠ 0 then refuse "A.6.3"
  let shift ← number 1
  note "A.6.3" (0 < (← left))
  return (component, shift)

/-! ## Quantization (A.6.4, A.6.5) -/

/-- The steps of the sub-bands (table A.28), each as an exponent and a mantissa (tables A.29, A.30). -/
inductive Steps where
  /-- Nothing was quantized, and each sub-band has only an exponent, which says how many bits its coefficients can have. -/
  | none (exponents : Array Nat)
  /-- That of the lowest sub-band, from which those of the others are made. -/
  | derived (exponent mantissa : Nat)
  | expounded (steps : Array (Nat × Nat))
deriving Repr, DecidableEq, Inhabited

structure Quantization where
  guardBits : Nat
  steps : Steps
  /-- Whether the indices were chosen along a trellis, and the lowest bit of each says nothing to whoever doesn't follow that (see T.801, D.4.2). -/
  isTrellis : Bool := false
deriving Repr, DecidableEq, Inhabited

/-- What QCD has, and QCC behind its component. How many steps there are follows from the length. Along a trellis the steps stand as they do without one, and a decoder can
take them as such, which is only less exact (see T.801, A.2.1, A.2.4, D.4.2). -/
def readQuantization : Reader Quantization := do
  let style ← number 1
  let count ← left
  let isTrellis := usesTrellis (← get).extended && (style % 32 = 9 || style % 32 = 10)
  let steps ← match if isTrellis then style % 32 - 8 else style % 32 with
    | 0 => do
      let own ← many (number 1) count
      note "A.6.4" (own.any fun value => value % 8 ≠ 0)
      pure (.none (own.map (· / 8)).toArray)
    | 1 => do
      let own ← number 2
      note "A.6.4" (0 < (← left))
      pure (.derived (own / 2048) (own % 2048))
    | 2 => do
      let own ← many (number 2) count
      pure (.expounded (own.map fun value => (value / 2048, value % 2048)).toArray)
    | _ => refuse "A.6.4"
  return { guardBits := style / 32, steps, isTrellis }

/-! ## The order of the packets (A.6.6) -/

/-- One order, and the packets that come in it: the resolution levels and the components from the first one on and in front of the last one, and
the layers in front of one. -/
structure Change where
  firstLevel : Nat
  firstComponent : Nat
  lastLayer : Nat
  lastLevel : Nat
  lastComponent : Nat
  progression : Progression
deriving Repr, DecidableEq, Inhabited

/-- One entry of POC (table A.32). The end of the components can be 0 for 256, which has no room in one byte. -/
def readChange (count : Nat) : Reader Change := do
  let size := if count < 257 then 1 else 2
  let firstLevel ← parameter .RSpoc 1 "A.6.6"
  let firstComponent ← number size
  let lastLayer ← parameter .LYEpoc 2 "A.6.6"
  let lastLevel ← number 1
  let last ← number size
  let lastComponent := if last = 0 then 256 else last
  note "A.6.6" (lastLevel ≤ firstLevel || 33 < lastLevel || lastComponent ≤ firstComponent)
  return { firstLevel, firstComponent, lastLayer, lastLevel, lastComponent, progression := ← readProgression }

/-! ## Lengths (A.7.1 to A.7.3) -/

/-- What stands in a segment that is one of several, with the number that says which one of them it is. -/
abbrev Piece := Nat × ByteArray

def readPiece : Reader Piece := do
  let which ← number 1
  let s ← get
  set { s with pos := s.stop }
  return (which, s.data.extract s.pos s.stop)

/-- The pieces behind each other, by their numbers (A.7.1 to A.7.5). -/
def joined (pieces : List Piece) : ByteArray :=
  (pieces.mergeSort fun a b => a.1 ≤ b.1).foldl (init := .empty) fun all (_, own) => all ++ own

/-- An entry of TLM (table A.33): the tile, where it is said, and how long the tile-part is. -/
def readTilePartLength (tileBytes lengthBytes : Nat) : Reader (Option Nat × Nat) := do
  let tile ← if tileBytes = 0 then pure none else some <$> number tileBytes
  return (tile, ← number lengthBytes)

/-- TLM (A.7.1), with its own number. How large the values are stands in one byte (table A.34). -/
def readTilePartLengths : Reader (Nat × List (Option Nat × Nat)) := do
  let which ← number 1
  let sizes ← number 1
  let tileBytes := sizes / 16 % 4
  if tileBytes = 3 then refuse "A.7.1"
  note "A.7.1" (sizes % 16 ≠ 0 || 128 ≤ sizes)
  return (which, ← many (readTilePartLength tileBytes (if sizes.testBit 6 then 4 else 2)) (← left))

/-- The lengths of packets (table A.36): seven bits in each byte, the highest ones first, and a 1 in front of all but the last ones. -/
def packetLengths (data : ByteArray) : List Nat :=
  let (all, _) := data.toList.foldl (init := (([] : List Nat), 0)) fun (all, value) byte =>
    let value := 128 * value + byte.toNat % 128
    if byte.toNat < 128 then (value :: all, 0) else (all, value)
  all.reverse

/-- What stands behind each other in several parts, each behind a number that says how long it is (PLM and PPM: A.7.2, A.7.4), and whether they are over exactly where
the data are. -/
def counted (data : ByteArray) (bytes : Nat) : (fuel pos : Nat) → List ByteArray × Bool
  | 0, _ => ([], false)
  | fuel + 1, pos =>
    if data.size < pos + bytes then ([], pos = data.size)
    else
      let count := bytes.fold (init := 0) fun i _ value => 256 * value + (data[pos + i]?.getD 0).toNat
      let (rest, isWhole) := counted data bytes fuel (pos + bytes + count)
      (data.extract (pos + bytes) (pos + bytes + count) :: rest, isWhole)

/-! ## A header (A.3) -/

/-- What a header says, but for the size of the image. -/
structure Settings where
  style : Option Style := none
  codings : List (Nat × Coding) := []
  regions : List (Nat × Nat) := []
  quantization : Option Quantization := none
  quantizations : List (Nat × Quantization) := []
  changes : Option (List Change) := none
  /-- TLM, by the numbers of its segments. -/
  tileParts : List (Nat × List (Option Nat × Nat)) := []
  /-- PLM or PLT. -/
  lengths : List Piece := []
  /-- PPM or PPT: the headers of the packets, where they don't stand in front of these (A.7.4, A.7.5). -/
  packed : List Piece := []
  /-- CRG (A.9.1): how far the samples of each component stand from their points of the grid, right and down, in 65,536ths of what lies between them. -/
  registration : Option (List (Nat × Nat)) := none
  /-- COM (A.9.2): what a comment is made of, and its bytes. -/
  comments : List (Nat × ByteArray) := []
  capabilities : List (Nat × Nat) := []
  /-- Whether `Rsiz` says that CAP names what a decoder needs (A.5.1, table A.10), and the text that it names. -/
  isExtended : Bool := false
  extension : Option String := none
  profile : Option Nat := none
  /-- The markers that T.800 does not have, whose segments were passed over (A.1), each with the place and the bytes of its segment for who reads another text. -/
  unknown : List (Nat × Nat × ByteArray) := []
  /-- The markers that were there, the last one in front. -/
  markers : List Marker := []
deriving Inhabited

/-- What a segment says of one component, of which a header has one for each at most. -/
def addFor {α : Type} (all : List (Nat × α)) (own : Nat × α) (part : String) : Reader (List (Nat × α)) :=
  if all.any (·.1 = own.1) then refuse part else return own :: all

/-- One segment behind its length, in an image of so many components. -/
def readSegment (count : Nat) (marker : Marker) (all : Settings) : Reader Settings := do
  let once (part : String) : Reader Unit := if all.markers.contains marker then refuse part else pure ()
  let all := { all with markers := marker :: all.markers }
  match marker with
  | .CAP =>
    once "A.5.2"
    note "A.5.2" (all.markers.length ≠ 1)
    let own ← readCapabilities
    let extension := textOf (own.map (·.1))
    -- A decoder without what is named here can't decode the stream (A.5.1/14, 48; A.5.2/31).
    if let (true, some what) := (all.isExtended, extension) then throw (.unsupported what)
    return { all with capabilities := own, extension }
  | .PRF =>
    once "A.5.3"
    note "A.5.3" (all.markers.any fun own => own ≠ .PRF && own ≠ .CAP)
    return { all with profile := some (← readProfile) }
  | .COD => once "A.6.1"; return { all with style := some (← readStyle all.extension) }
  | .COC => return { all with codings := ← addFor all.codings (← readComponentStyle all.extension count) "A.6.2" }
  | .RGN => return { all with regions := ← addFor all.regions (← readRegion count) "A.6.3" }
  | .QCD => once "A.6.4"; return { all with quantization := some (← readQuantization) }
  | .QCC =>
    let component ← readComponent count "A.6.5"
    return { all with quantizations := ← addFor all.quantizations (component, ← readQuantization) "A.6.5" }
  | .POC => once "A.6.6"; return { all with changes := some (← many (readChange count) (← left)) }
  | .TLM => return { all with tileParts := (← readTilePartLengths) :: all.tileParts }
  | .PLM | .PLT => return { all with lengths := (← readPiece) :: all.lengths }
  | .PPM | .PPT => return { all with packed := (← readPiece) :: all.packed }
  | .CRG =>
    once "A.9.1"
    let own ← (List.range count).mapM fun _ => return (← number 2, ← number 2)
    note "A.9.1" (0 < (← left))
    return { all with registration := some own }
  | .COM =>
    let kind ← number 2
    note "A.9.2" (1 < kind)
    let s ← get
    set { s with pos := s.stop }
    return { all with comments := (kind, s.data.extract s.pos s.stop) :: all.comments }
  | _ => return all

/-- How long a segment can be, by the table of its section. -/
def lengthIn : Marker → Option (Parameter × String)
  | .CAP => some (.Lcap, "A.5.2")
  | .PRF => some (.Lprf, "A.5.3")
  | .COD => some (.Lcod, "A.6.1")
  | .COC => some (.Lcoc, "A.6.2")
  | .RGN => some (.Lrgn, "A.6.3")
  | .QCD => some (.Lqcd, "A.6.4")
  | .QCC => some (.Lqcc, "A.6.5")
  | .POC => some (.Lpoc, "A.6.6")
  | .TLM => some (.Ltlm, "A.7.1")
  | .PLM => some (.Lplm, "A.7.2")
  | .PLT => some (.Lplt, "A.7.3")
  | .PPM => some (.Lppm, "A.7.4")
  | .PPT => some (.Lppt, "A.7.5")
  | .CRG => some (.Lcrg, "A.9.1")
  | .COM => some (.Lcom, "A.9.2")
  | _ => none

/-- The markers that no list of segments has: they begin and end the parts of a codestream, or stand among the packets (A.3, A.8). -/
def outside : List Marker := [.SOC, .SOT, .SOD, .EOC, .SIZ, .SOP, .EPH]

/-- The segments of a header up to a marker that ends it, which is given back. A marker that T.800 doesn't have is passed over with its segment, and
those from 0xFF30 to 0xFF3F have none (A.1.3). -/
def readSettings (count : Nat) (isMain : Bool) (ends : List Marker) : (fuel : Nat) → Settings → Reader (Settings × Marker)
  | 0, _ => refuse "A.3"
  | fuel + 1, all => do
    let code ← number 2
    if code < 0xFF01 || code = 0xFFFF then refuse "A.1"
    if 0xFF30 ≤ code && code ≤ 0xFF3F then readSettings count isMain ends fuel all
    else
      let marker := markerOf? code
      if let some marker := marker then
        if ends.contains marker then return ({ all with markers := all.markers.reverse }, marker)
        let need := ((Gen.markers.find? (·.1 = marker)).map (·.2.2)).getD (.optional, .optional)
        if (if isMain then need.1 else need.2) = .notAllowed || outside.contains marker then refuse "A.2"
      let length ← number 2
      if length < 2 then refuse "A.1"
      if let some (parameter, part) := marker.bind lengthIn then note part (!parameter.allows length)
      let all ← within (length - 2) <| match marker with
        | some marker => readSegment count marker all
        | none => do return { all with unknown := (code, (← get).pos, ← rest) :: all.unknown }
      readSettings count isMain ends fuel all

end Pdf.Jpeg2000
