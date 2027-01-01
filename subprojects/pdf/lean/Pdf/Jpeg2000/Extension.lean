import Pdf.Jpeg2000.Segment

/-!
# What a stream has beside T.800 (ITU-T T.801, A.2.1, A.3.6 to A.3.10)

A PDF can have the images that a reader of T.801's baseline takes (M.9.2.3). Beside T.800 that needs two things of a codestream: components that are made from others by
arrays of factors, and curves that go over the samples at the end. Their segments are read here, and `Jpeg2000.Arrays` does what they say. Everything else that T.801 adds
stops by its name where the stream says that it can't be decoded without.
-/

namespace Pdf.Jpeg2000

open Gen (Extension MoreParameter)

/-- What a section of T.801 doesn't allow, beside those of T.800. -/
def ofT801 (section_ : String) : String := "T.801 " ++ section_

/-! ## What `Rsiz` says (A.2.1, table A.2) -/

/-- The bits of `Rsiz` for what T.801 adds, if the stream says that it has something of it. -/
def extendedBy (capabilities : Nat) : Option Nat := if capabilities.testBit 15 then some (capabilities % 2 ^ 12) else none

/-- What is not built, by the bit that says that nothing can be decoded without it. Two others of T.801 only make the image better: quantization along a trellis and visual
masking. -/
def unbuilt : List (Nat × String) := [
  (0, "another offset for each component (annex B)"), (1, "quantization with another interval around 0 (annex C)"),
  (4, "blocks that overlap by one sample (annex I)"), (5, "other decompositions (annex F)"), (6, "other filters (annex H)"),
  (7, "symmetric filters of other lengths (annex G)"), (10, "regions with a shape of their own (annex L)"), (11, "steps for each precinct (A.3.11)")]

def stopFor {α : Type} (what : String) : Reader α := throw (.unsupported s!"JPEG 2000 with {what} of ITU-T T.801")

/-- Stop where a stream needs what is not built. -/
def checkExtensions (extended : Option Nat) : Reader Unit :=
  match unbuilt.find? fun (bit, _) => (extended.getD 0).testBit bit with
  | some (_, what) => stopFor what
  | none => pure ()

def usesArrays (extended : Option Nat) : Bool := (extended.getD 0).testBit 8
def usesTrellis (extended : Option Nat) : Bool := (extended.getD 0).testBit 2

/-- Stop where `Scod` of T.800's own segment says something of T.801 that is not built (table A.5). -/
def stopForStyle (style : Nat) : Reader Unit := do
  if style.testBit 3 || style.testBit 4 then stopFor "code-blocks that begin one sample further (annex I)"
  if style.testBit 5 then stopFor "another order of the bits that are not coded (annex P)"

/-- Whether a parameter can have a value (tables A.29 to A.41). -/
def _root_.Pdf.Jpeg2000.Gen.MoreParameter.allows (parameter : MoreParameter) (value : Nat) : Bool :=
  parameter.ranges.any fun (least, most) => least ≤ value && value ≤ most

/-- The marker of T.801 with a code (table A.19). -/
def extensionOf? (code : Nat) : Option Extension := (Gen.extensions.find? (·.2.1 = code)).map (·.1)

def codeOfExtension (marker : Extension) : Nat := ((Gen.extensions.find? (·.1 = marker)).map (·.2.1)).getD 0

/-! ## Curves (A.3.10) -/

/-- A curve that goes over the samples of a component (table A.44), from the values in the stream to those of the image (K.2). -/
inductive Curve where
  /-- None, where the main header or the default has one. -/
  | none
  /-- A line near 0, and a power behind it: the exponent, the slope, where the line ends, and `A` and `B` (table A.45). -/
  | power (exponent slope threshold a b : Rat)
  /-- From the least to the largest value, as parts of `2 ^ 32 - 1`, the values at places that are as far from each other, in so many bits (table A.46). -/
  | table (least most bits : Nat) (values : Array Nat)
  /-- Values below 0 stand as a sign and how large they are, and not as a complement. -/
  | signAndMagnitude
deriving Repr, DecidableEq, Inhabited

/-- A curve, and the bits of what comes out with whether these have a sign. -/
structure Bent where
  curve : Curve
  bits : Nat
  isSigned : Bool
deriving Repr, DecidableEq, Inhabited

/-- A number with eight bits in front of the point and sixteen behind it, which are parts of 65,535 (table A.45). -/
def readParameter : Reader Rat := do
  let whole ← number 1
  return whole + (← number 2 : Nat) / 65535

/-- How many bytes a value of so many bits has in a table (A-7). -/
def bytesOfValue (bits : Nat) : Nat := if bits ≤ 8 then 1 else if bits ≤ 16 then 2 else 4

/-- NLT: the component of the image, or 65,535 for all of them, and its curve. How long it is follows from its kind by equation A-7, which has 6 for two of them, though table A.41 begins with
12 (`docs/spec-issues/jpeg2000-extension-slips.md`). -/
def readCurve : Reader (Nat × Bent) := do
  let part := ofT801 "A.3.10"
  let component ← number 2
  if 16383 < component && component ≠ 65535 then refuse part
  let (bits, isSigned) := depthOf (← number 1)
  if mostBits < bits then refuse part
  let curve ← match ← number 1 with
    | 0 => pure .none
    | 1 => do
      let (e, s) := (← readParameter, ← readParameter)
      let (t, a) := (← readParameter, ← readParameter)
      let b ← readParameter
      if e = 0 || s = 0 || a = 0 then refuse part
      pure (.power e s t a b)
    | 2 => do
      let count ← number 2
      if count = 0 || 8191 < count then refuse part
      let (least, most) := (← number 4, ← number 4)
      if most ≤ least then refuse (ofT801 "K.2.2")
      let bits ← number 1
      if bits = 0 || 32 < bits then refuse part
      pure (.table least most bits (← (List.range (count + 1)).mapM fun _ => number (bytesOfValue bits)).toArray)
    | 3 => pure .signAndMagnitude
    | _ => refuse part
  note part (0 < (← left))
  return (component, { curve, bits, isSigned })

/-! ## Arrays (A.3.6 to A.3.9) -/

/-- CBD: the bits of each component that comes out of the arrays, and whether it has a sign. -/
def readDepths : Reader (List (Nat × Bool)) := do
  let part := ofT801 "A.3.6"
  let own ← number 2
  let count := own % 2 ^ 15
  if count = 0 || 16384 < count then refuse part
  let read : Reader (Nat × Bool) := do
    let depth := depthOf (← number 1)
    if mostBits < depth.1 then refuse part else return depth
  let all ← if own.testBit 15 then do
      let depth ← read
      pure (List.replicate count depth)
    else (List.range count).mapM fun _ => read
  note part (0 < (← left))
  return all

/-- What a header has of T.801. An array and a list of collections can go over several segments, which are kept as they are, each with its number (A.3.7, A.3.8). -/
structure Extended where
  depths : Option (List (Nat × Bool)) := none
  /-- By the twelve bits for the index, the kind and how the elements are written (table A.33). -/
  arrays : List (Nat × Nat × ByteArray) := []
  /-- By their indices. -/
  collections : List (Nat × Nat × ByteArray) := []
  /-- MCO: the collections of each stage, by their indices. -/
  stages : Option (List Nat) := none
  curves : List (Nat × Bent) := []
  /-- The markers that were there. -/
  markers : List Extension := []
deriving Inhabited


/-- The section about a segment, and the bits of `Rsiz` of which one has to be there for it (A.3.1 to A.3.14; table A.1). -/
def aboutExtension : Extension → String × List Nat
  | .DCO => ("A.3.1", [0])
  | .VMS => ("A.3.2", [3])
  | .DFS => ("A.3.3", [5])
  | .ADS => ("A.3.4", [5])
  | .ATK => ("A.3.5", [6, 7])
  | .CBD => ("A.3.6", [8])
  | .MCT => ("A.3.7", [8])
  | .MCC => ("A.3.8", [8])
  | .MCO => ("A.3.9", [8])
  | .NLT => ("A.3.10", [9])
  | .QPD => ("A.3.11", [1, 2, 11])
  | .QPC => ("A.3.12", [1, 2, 11])
  | .RLT => ("A.3.14", List.range 12)

/-- One segment of T.801 behind its length. By `Rsiz` nobody needs one whose bit isn't set there, so that it is passed over. Visual masking and
the lengths of precincts are, too, for an image can be decoded without them (A.2.1). -/
def readExtension (extended : Option Nat) (isMain : Bool) (marker : Extension) (all : Extended) : Reader Extended := do
  let (own, bits) := aboutExtension marker
  let part := ofT801 own
  let need := ((Gen.extensions.find? (·.1 = marker)).map (·.2.2)).getD (.optional, .optional)
  if (if isMain then need.1 else need.2) = .notAllowed then refuse part
  if !bits.any (extended.getD 0).testBit then
    note part
    return all
  let once : Reader Unit := if all.markers.contains marker then refuse part else pure ()
  let all := { all with markers := marker :: all.markers }
  match marker with
  | .CBD =>
    once
    if !isMain then refuse part
    return { all with depths := some (← readDepths) }
  | .MCT =>
    let place ← number 2
    let index ← number 2
    return { all with arrays := (index % 4096, place, ← rest) :: all.arrays }
  | .MCC =>
    let place ← number 2
    let index ← number 1
    return { all with collections := (index, place, ← rest) :: all.collections }
  | .MCO =>
    once
    let count ← number 1
    let stages ← (List.range count).mapM fun _ => number 1
    note part (0 < (← left))
    return { all with stages := some stages }
  | .NLT =>
    let own ← readCurve
    if all.curves.any (·.1 = own.1) then refuse part
    return { all with curves := own :: all.curves }
  | .QPD | .QPC => stopFor "steps for each precinct (A.3.11)"
  | _ => return all

/-- The length that the table of a segment allows (A.3.6 to A.3.9). -/
def lengthOfExtension : Extension → Option MoreParameter
  | .CBD => some .Lcbd
  | .MCT => some .Lmct
  | .MCC => some .Lmcc
  | .MCO => some .Lmco
  | _ => none

/-- Read something from bytes that stood at a place, as if they stood there: what is wrong with them is wrong there. -/
def standingAt {α : Type} (place : Nat) (bytes : ByteArray) (read : Reader α) : Reader α := fun s =>
  match read { data := bytes, stop := bytes.size } with
  | .ok (own, other) => .ok (own, { s with faults := other.faults.map (fun fault => { fault with place }) ++ s.faults })
  | .error (.wrong fault) => .error (.wrong { fault with place })
  | .error stop => .error stop

/-- What a header has of T.801, from the segments that T.800 passes over (A.1), each with its marker, its place and its bytes, the last one in front. -/
def readExtensions (extended : Option Nat) (isMain : Bool) (segments : List (Nat × Nat × ByteArray)) : Reader Extended :=
  if extended.isNone then return {}
  else segments.reverse.foldlM (init := {}) fun all (code, place, data) =>
    match extensionOf? code with
    | none => return all
    | some marker => standingAt place data do
      note (ofT801 (aboutExtension marker).1) ((lengthOfExtension marker).any fun own => !own.allows (data.size + 2))
      readExtension extended isMain marker all

/-! ## Series of segments (A.3.7, A.3.8, J.2) -/

/-- The pieces with an index as one, in the order of their numbers, which go from 0 on without a gap (J.2). -/
def series (index : Nat) (all : List (Nat × Nat × ByteArray)) : Option ByteArray :=
  let own := ((all.filter (·.1 = index)).map (·.2)).mergeSort fun a b => a.1 ≤ b.1
  if own.isEmpty || own.zipIdx.any fun ((place, _), i) => place ≠ i then none
  else
    let whole := own.foldl (init := .empty) fun all (_, data) => all ++ data
    -- The first one says which is the last one.
    let last := 256 * (whole[0]?.getD 0).toNat + (whole[1]?.getD 0).toNat
    if whole.size < 2 || last + 1 ≠ own.length then none else some (whole.extract 2 whole.size)

/-- The same for bytes that stand elsewhere: what is wrong with them is wrong here. -/
def elsewhere {α : Type} (bytes : ByteArray) (read : Reader α) : Reader α := do standingAt (← get).pos bytes read

/-- An element of an array, by the two bits for how it is written (table A.33): whole numbers of 16 and 32 bits, and numbers with a point of 32 and 64. -/
def readElement (kind : Nat) : Reader Float := do
  let signed (bits value : Nat) : Int := if 2 ^ (bits - 1) ≤ value then (value : Int) - 2 ^ bits else value
  match kind with
  | 0 => return Float.ofInt (signed 16 (← number 2))
  | 1 => return Float.ofInt (signed 32 (← number 4))
  | 2 => return (Float32.ofBits (← number 4).toUInt32).toFloat
  | _ => return Float.ofBits (← number 8).toUInt64

/-- What an array is for (table A.33). -/
inductive ArrayKind where
  | dependency
  | decorrelation
  | offset
deriving Repr, DecidableEq, Inhabited

def ArrayKind.code : ArrayKind → Nat
  | .dependency => 0
  | .decorrelation => 1
  | .offset => 2

/-- The array with an index and a kind, which has to have so many elements (J.3.1). One in the header of the tile goes before one of the main header. -/
def arrayOf (main own : Extended) (kind : ArrayKind) (index count : Nat) : Reader FloatArray := do
  let part := ofT801 "A.3.7"
  let isOne (key : Nat) : Bool := key % 1024 = 256 * kind.code + index
  let found := [own, main].findSome? fun header => (header.arrays.find? (isOne ·.1)).map fun (key, _) => (key, series key header.arrays)
  let some (key, some data) := found | refuse part
  let size := [2, 4, 4, 8][key / 1024]?.getD 8
  if data.size < count * size then refuse part
  note part (count * size < data.size)
  elsewhere data <| count.foldM (init := FloatArray.emptyWithCapacity count) fun _ _ all => return all.push (← readElement (key / 1024))

/-- How some components of a stage become others (J.2.3, J.3.1.1.1): which go in and which come out, the factors row by row if they aren't those that change nothing, and what is
added to each in the end. -/
structure Collection where
  inputs : List Nat
  outputs : List Nat
  factors : Option FloatArray := none
  offsets : Option FloatArray := none
deriving Inhabited

/-- The numbers of components of a collection: how many, and with how many bytes each (tables A.36, A.37). -/
def readNumbers (part : String) : Reader (List Nat) := do
  let own ← number 2
  let count := own % 2 ^ 15
  if count = 0 || 16384 < count then refuse part
  (List.range count).mapM fun _ => do
    let own ← number (if own.testBit 15 then 2 else 1)
    if 16383 < own then refuse part else return own

/-- The collections of a stage (A.3.8). Of the kinds that there are, the baseline of JPX has one, factors whose results needn't be whole numbers; the others stop by their
names, but for what changes nothing. -/
def readCollections (main own : Extended) : Reader (List Collection) := do
  let part := ofT801 "A.3.8"
  let count ← number 2
  let all ← (List.range count).mapM fun _ => do
    let kind := (← number 1) % 4
    if kind = 2 then refuse part
    if kind = 3 then stopFor "wavelets across the components (J.3.2)"
    let inputs ← readNumbers part
    let outputs ← readNumbers part
    let way ← number 3
    let (transform, offset, isReversible) := (way % 256, way / 256 % 256, way.testBit 16)
    if transform ≠ 0 && kind = 0 then stopFor "components that follow from those before them (J.3.1.2)"
    if transform ≠ 0 && isReversible then stopFor "arrays that can be undone exactly (J.3.1.1.2 to J.3.1.1.4)"
    if (kind = 0 || isReversible) && inputs.length ≠ outputs.length then refuse part
    let factors ← if transform = 0 then pure none
      else some <$> arrayOf main own .decorrelation transform (outputs.length * inputs.length)
    let offsets ← if offset = 0 then pure none else some <$> arrayOf main own .offset offset outputs.length
    return { inputs, outputs, factors, offsets }
  note part (0 < (← left))
  -- No component comes out twice (A.3.8, J.2.3.3).
  let out := all.flatMap (·.outputs)
  if out.eraseDups.length ≠ out.length then refuse (ofT801 "J.2.3.3")
  return all

/-- The stages of a tile, from its own header and the main one (A.3.9, J.2.1). -/
def stagesOf (main own : Extended) : Reader (List (List Collection)) := do
  let some stages := own.stages <|> main.stages | refuse (ofT801 "J.2.1")
  stages.mapM fun index => do
    let found := [own, main].findSome? fun header =>
      if header.collections.any (·.1 = index) then some (series index header.collections) else none
    let some (some data) := found | refuse (ofT801 "A.3.8")
    elsewhere data (readCollections main own)

/-- The curve of a component: what the tile says of it, what it says of all, and then the same of the main header (A.3.10). -/
def curveOf (main own : Extended) (component : Nat) : Option Bent :=
  own.curves.lookup component <|> own.curves.lookup 65535 <|> main.curves.lookup component <|> main.curves.lookup 65535

end Pdf.Jpeg2000
