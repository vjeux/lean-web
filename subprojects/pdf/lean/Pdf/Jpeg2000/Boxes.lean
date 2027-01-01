import Pdf.Jpeg2000.Segment

/-!
# JP2 files (ITU-T T.800, annex I)

A JP2 file is a row of boxes around a codestream. Those in front of it say what the components are: which of them are colors, and in which space, which one
is an index into a palette, and which one says how much of the others is there.
-/

namespace Pdf.Jpeg2000

open Gen (Box Parameter)

/-! ## Boxes (I.4) -/

def boxOf? (code : Nat) : Option Box := (Gen.boxes.find? (·.2 = code)).map (·.1)

/-- The length of what a box has, and its type, from its first bytes (table I.1). Without a length it goes to the end of everything. -/
def readBoxHeader : Reader (Nat × Option Box) := do
  let length ← number 4
  let kind := boxOf? (← number 4)
  if length = 0 then return (← left, kind)
  if length = 1 then
    let length ← number 8
    if length < 16 then refuse "I.4"
    return (length - 16, kind)
  if !Parameter.LBox.allows length then refuse "I.4"
  return (length - 8, kind)

/-- Each box of a row, given to `read` with nothing but its own bytes to read. One whose bytes are cut off has what is there of them. -/
def boxes {σ : Type} (read : Option Box → σ → Reader σ) : (fuel : Nat) → σ → Reader σ
  | 0, own => return own
  | fuel + 1, own => do
    if (← left) < 8 then
      note "I.2.2" (0 < (← left))
      return own
    let (length, kind) ← readBoxHeader
    let there ← left
    note "I.4" (there < length)
    boxes read fuel (← within (min length there) (read kind own))

/-! ## What the header says (I.5.3) -/

/-- How numbers stand for a color in CIELAB, as a file of JPX can say it: of each of the three its range and its offset, and what it was measured under (see T.801, M.11.7.4.1). -/
structure LabCode where
  l : Nat × Nat
  a : Nat × Nat
  b : Nat × Nat
  illuminant : Nat
deriving Repr, DecidableEq, Inhabited

/-- How the color of an image is said (I.5.3.3, table I.9). -/
inductive ColorMethod where
  | enumerated (space : Nat)
  | profile (icc : ByteArray)
  /-- CIELAB in a file of JPX, and how its numbers stand there if that is said. -/
  | lab (code : Option LabCode)
  /-- One that T.800 leaves to others, with what stands there. -/
  | other (method : Nat) (data : ByteArray)
deriving DecidableEq, Inhabited

structure ColorSpecification where
  precedence : Int
  approximation : Nat
  method : ColorMethod
deriving DecidableEq, Inhabited

/-- The values that an index stands for (I.5.3.4): of each column its bits and whether it has a sign, and the entries, each with a value of each column. -/
structure Palette where
  columns : List (Nat × Bool)
  entries : Array (Array Int)
deriving Repr, DecidableEq, Inhabited

/-- Where a channel comes from (I.5.3.5): from a component as it is, or through a column of the palette. -/
structure Mapping where
  component : Nat
  column : Option Nat
deriving Repr, DecidableEq, Inhabited

/-- What a channel is (I.5.3.6, tables I.16 and I.17). -/
structure Channel where
  index : Nat
  kind : Nat
  association : Nat
deriving Repr, DecidableEq, Inhabited

/-- How many points of the reference grid are on a meter, down and across (I.5.3.7). -/
abbrev Resolution := Rat × Rat

/-- What the boxes of a file say of rights: whether one of them is about these (I.6), and whether there are boxes that T.800 doesn't have, for such a one can be in
them, too (I.6/7, I.8). -/
structure RightsBoxes where
  isThere : Bool := false
  canBe : Bool := false
deriving Inhabited

namespace RightsBoxes

/-- With one more box. -/
def and (own : RightsBoxes) (kind : Option Box) : RightsBoxes :=
  { isThere := own.isThere || kind = some .jp2i, canBe := own.canBe || kind = none }

/-- What the boxes of two places say together. -/
def or (a b : RightsBoxes) : RightsBoxes := { isThere := a.isThere || b.isThere, canBe := a.canBe || b.canBe }

/-- Whether they can be what the image header says of the file (I.5.3.1/57, 58). -/
def agree (own : RightsBoxes) (said : Bool) : Bool := if said then own.isThere || own.canBe else !own.isThere

end RightsBoxes

structure FileHeader where
  height : Nat := 0
  width : Nat := 0
  components : Nat := 0
  /-- The bits of each component and whether it has a sign, or `none` where a box of its own says them. -/
  depth : Option (Nat × Bool) := none
  depths : Option (List (Nat × Bool)) := none
  isUnknown : Bool := false
  hasRights : Bool := false
  colors : List ColorSpecification := []
  palette : Option Palette := none
  mappings : Option (List Mapping) := none
  channels : Option (List Channel) := none
  capture : Option Resolution := none
  display : Option Resolution := none
  rights : RightsBoxes := {}
  /-- The boxes that were there, the last one in front, with `none` for one that T.800 doesn't have. -/
  seen : List (Option Box) := []
deriving Inhabited

/-- The image header (I.5.3.1, table I.5). -/
def readImageHeader (header : FileHeader) : Reader FileHeader := do
  note "I.5.3.1" ((← left) ≠ 14)
  let height ← parameter .HEIGHT 4 "I.5.3.1"
  let width ← parameter .WIDTH 4 "I.5.3.1"
  let components ← parameter .NC 2 "I.5.3.1"
  let bits ← number 1
  let compression ← number 1
  if !Parameter.C.allows compression then refuse "I.5.3.1"
  let unknown ← number 1
  let rights ← number 1
  note "I.5.3.1" (!Parameter.Unk.allows unknown || !Parameter.IPR.allows rights)
  return { header with
    height, width, components, depth := if bits = 255 then none else some (depthOf bits), isUnknown := unknown = 1, hasRights := rights = 1 }

/-- A color specification (I.5.3.3, table I.11). What precedence and approximation say is for others than a reader by T.800. -/
def readColor : Reader ColorSpecification := do
  let method ← number 1
  let precedence ← number 1
  let approximation ← number 1
  let method ← match method with
    | 1 => do
      let own ← number 4
      note "I.5.3.3" (0 < (← left))
      pure (.enumerated own)
    | _ => do
      let s ← get
      set { s with pos := s.stop }
      let own := s.data.extract s.pos s.stop
      pure (if method = 2 then .profile own else .other method own)
  return { precedence := if precedence < 128 then precedence else (precedence : Int) - 256, approximation, method }

/-- A value of so many bits in as many bytes as it needs, in the low bits of these. The others are 0 (I.5.3.4/26). -/
def readValue (bits : Nat) (isSigned : Bool) : Reader Int := do
  let all ← number ((bits + 7) / 8)
  note "I.5.3.4" (2 ^ bits ≤ all)
  let own := all % 2 ^ bits
  return if isSigned && 2 ^ (bits - 1) ≤ own then (own : Int) - 2 ^ bits else own

/-- The palette (I.5.3.4, table I.12). -/
def readPalette : Reader Palette := do
  let count ← parameter .NE 2 "I.5.3.4"
  let wide ← parameter .NPC 1 "I.5.3.4"
  let columns ← (List.range wide).mapM fun _ => return depthOf (← number 1)
  if columns.any fun (bits, _) => mostBits < bits then refuse "I.5.3.4"
  let entries ← count.foldM (init := #[]) fun _ _ all => return all.push (← columns.mapM fun (bits, isSigned) => readValue bits isSigned).toArray
  note "I.5.3.4" (0 < (← left))
  return { columns, entries }

/-- One entry of the component mapping (I.5.3.5, tables I.14 and I.15). -/
def readMapping : Reader Mapping := do
  let component ← number 2
  let kind ← parameter .MTYP 1 "I.5.3.5"
  let column ← number 1
  note "I.5.3.5" (kind = 0 && column ≠ 0)
  return { component, column := if kind = 1 then some column else none }

/-- The channel definitions (I.5.3.6, table I.19). -/
def readChannels : Reader (List Channel) := do
  let count ← parameter .N 2 "I.5.3.6"
  let own ← (List.range count).mapM fun _ => return { index := ← number 2, kind := ← number 2, association := ← number 2 }
  note "I.5.3.6" (0 < (← left))
  return own

/-- A resolution (I.5.3.7.1, equations I-4 and I-5; I.5.3.7.2, I-6 and I-7): two fractions, each with a power of ten. -/
def readResolution (part : String) : Reader Resolution := do
  let vn ← parameter .VRcN 2 part
  let vd ← parameter .VRcD 2 part
  let hn ← parameter .HRcN 2 part
  let hd ← parameter .HRcD 2 part
  let v ← readValue 8 true
  let h ← readValue 8 true
  let of (n d : Nat) (e : Int) : Rat := (n : Rat) / d * (10 : Rat) ^ e
  return (of vn vd v, of hn hd h)

/-- A box within the header. Of most there is one, and further ones say nothing, as an image header does that isn't the first box. One that T.800 doesn't have is passed
over (I.8/2), but it can't stand in front of the image header or between two color specifications either (I.5.3/14, 25). -/
def readHeaderBox (kind : Option Box) (header : FileHeader) : Reader FileHeader := do
  let before := header.seen
  let header := { header with seen := kind :: before, rights := header.rights.and kind }
  let some kind := kind | return header
  let isFirst := !before.contains (some kind)
  if before.all (·.isNone) then
    if kind ≠ .ihdr then refuse "I.5.3.1"
    note "I.5.3.1" !before.isEmpty
    return ← readImageHeader header
  if kind = .colr then
    -- A color specification can be one of several, which stand together (I.5.3).
    note "I.5.3" (header.colors ≠ [] && before.head? ≠ some (some .colr))
    let own ← readColor
    return { header with colors := header.colors ++ [own] }
  let isOwn := [Box.bpcc, .pclr, .cmap, .cdef, .res].contains kind
  if !isOwn then return header
  note "I.5.3" !isFirst
  if !isFirst then return header
  match kind with
  | .bpcc => return { header with depths := some ((← many (number 1) (← left)).map depthOf) }
  | .pclr => return { header with palette := some (← readPalette) }
  | .cmap => return { header with mappings := some (← many readMapping (← left)) }
  | .cdef => return { header with channels := some (← readChannels) }
  | _ =>
    let read (kind : Option Box) (header : FileHeader) : Reader FileHeader := match kind with
      | some .resc => do return { header with capture := ← passedOver "I.5.3.7.1" none (some <$> readResolution "I.5.3.7.1") }
      | some .resd => do return { header with display := ← passedOver "I.5.3.7.2" none (some <$> readResolution "I.5.3.7.2") }
      | _ => return { header with rights := header.rights.and kind }
    boxes read ((← left) + 1) header

/-- What the parts of a header have to say together: components that aren't alike need a box for their bits, and others have none (I.5.3.2/2), a palette and a mapping
need each other, and there is a color specification. -/
def checkHeader (header : FileHeader) : Reader Unit := do
  if header.seen.isEmpty then refuse "I.5.3"
  note "I.5.3.2" (header.depth.isSome = header.depths.isSome ||
    header.depths.any fun all => all.length ≠ header.components || all.eraseDups.length = 1)
  if header.mappings.isNone && header.palette.isSome then refuse "I.5.3.4"
  note "I.5.3.4" (header.mappings.isSome && header.palette.isNone)
  note "I.5.3" header.colors.isEmpty

/-! ## The file (I.2.2, I.5) -/

/-- What boxes of a file say that has nothing to do with its image (I.7): the documents and the data of others, with the numbers that say whose they are, and
where more is written about these. -/
structure Notes where
  documents : List ByteArray := []
  data : List (Nat × ByteArray) := []
  /-- The numbers, and the address. -/
  links : List (List Nat × ByteArray) := []
deriving Inhabited

structure JpFile where
  /-- What it is by itself, and what else it can be read as (table I.4). -/
  brand : Nat := 0
  minor : Nat := 0
  compatible : List Nat := []
  header : Option FileHeader := none
  /-- Where the first codestream is. -/
  codestream : Option (Nat × Nat) := none
  notes : Notes := {}
  rights : RightsBoxes := {}
  /-- How many boxes there were. -/
  count : Nat := 0
deriving Inhabited

/-- A box of the file itself. -/
def readFileBox (kind : Option Box) (file : JpFile) : Reader JpFile := do
  let place := file.count
  let file := { file with count := place + 1, rights := file.rights.and kind }
  match kind with
  -- The first two are the signature and the type (I.5.1, I.5.2).
  | some .jP =>
    let isRight := place = 0 && (← number 4) = 0x0D0A870A && (← left) = 0
    if isRight then return file else refuse "I.5.1"
  | some .ftyp =>
    note "I.5.2" (place ≠ 1)
    let brand ← number 4
    let minor ← number 4
    let compatible ← many (number 4) (← left)
    return { file with brand, minor, compatible }
  | some .jp2h =>
    note "I.5.3" (file.header.isSome || file.codestream.isSome)
    if file.header.isSome then return file
    let header ← boxes readHeaderBox ((← left) + 1) {}
    checkHeader header
    return { file with header := some header, rights := file.rights.or header.rights }
  | some .jp2c =>
    let s ← get
    return if file.codestream.isSome then file else { file with codestream := some (s.pos, s.stop) }
  | some .xml => return { file with notes := { file.notes with documents := file.notes.documents ++ [← rest] } }
  | some .uuid =>
    let some own ← passedOver "I.7.2" none (some <$> number 16) | return file
    return { file with notes := { file.notes with data := file.notes.data ++ [(own, ← rest)] } }
  | some .uinf =>
    let read (kind : Option Box) (own : (List Nat × ByteArray) × RightsBoxes) : Reader ((List Nat × ByteArray) × RightsBoxes) := match kind with
      | some .ulst => do
        let count ← number 2
        let all ← (List.range count).mapM fun _ => number 16
        note "I.7.3.1" (0 < (← left))
        return ((all, own.1.2), own.2)
      | some .url => do
        note "I.7.3.2" (!Parameter.VERS.allows (← number 1) || !Parameter.FLAG.allows (← number 3))
        -- An address in UTF-8 with a 0 behind it (I.7.3.2/17).
        let all ← rest
        let address : ByteArray := ⟨all.data.takeWhile (· ≠ 0)⟩
        note "I.7.3.2" (address.size + 1 ≠ all.size || (String.fromUTF8? address).isNone)
        return ((own.1.1, address), own.2)
      | _ => return (own.1, own.2.and kind)
    let some (own, rights) ← passedOver "I.7.3" none (some <$> boxes read ((← left) + 1) (([], .empty), {})) | return file
    return { file with notes := { file.notes with links := file.notes.links ++ [own] }, rights := file.rights.or rights }
  | _ => return file

/-- Whether some bytes begin as a JP2 file does, with its first box (I.5.1), and not as a codestream. -/
def isFile (data : ByteArray) : Bool :=
  data.extract 0 12 = ⟨#[0, 0, 0, 12, 0x6A, 0x50, 0x20, 0x20, 0x0D, 0x0A, 0x87, 0x0A]⟩

/-- The brand of JP2 itself (table I.3). -/
def ownBrand : Nat := 0x6A703220

/-- Whether a color specification is one that a JP2 file can have in the first place (I.5.3.3/29, 62; tables I.9 and I.10). -/
def ColorSpecification.isOwn (own : ColorSpecification) : Bool :=
  match own.method with
  | .enumerated space => [16, 17, 18].contains space
  | .profile _ => true
  | _ => false

/-- A JP2 file up to its codestream, which stands behind the header (I.5.4). -/
def readFile : Reader JpFile := do
  let file ← boxes readFileBox ((← left) + 1) {}
  note "I.5.2" (!file.compatible.contains ownBrand || file.minor ≠ 0)
  note "I.5.3.1" (file.header.any fun header => !file.rights.agree header.hasRights)
  note "I.5.3.3" (file.compatible.contains ownBrand && file.header.any fun header => header.colors.head?.any fun own => !own.isOwn)
  if file.header.isNone then refuse "I.5.3"
  if file.codestream.isNone then refuse "I.5.4"
  return file

end Pdf.Jpeg2000
