import Pdf.Fault
import Pdf.Itu.Gen.Jpeg2000

/-!
# The marker segments of JPEG 2000 (ITU-T T.800, annex A)

A codestream says in its headers how the image was cut and coded: once for all of it, and for a tile where that is coded otherwise. Each
marker is two bytes, 0xFF and a second one, and most have a segment behind them whose first two bytes are its length (A.1).
-/

namespace Pdf.Jpeg2000

open Gen (Marker Parameter)

/-! ## Reading -/

/-- Where the reader of a codestream is, up to where it may read, and what was wrong so far and left nothing open, the last one in front. -/
structure State where
  data : ByteArray
  pos : Nat := 0
  stop : Nat
  faults : List Fault := []
  /-- What `Rsiz` says that a codestream has of T.801, by which some of its fields mean more (see T.801, A.2.1). -/
  extended : Option Nat := none
deriving Inhabited

abbrev Reader := StateT State (Except Stop)

/-- What stands there can't be, by a section of T.800, and what is meant is open. -/
def refuse {α : Type} (part : String) : Reader α := fun s => .error (.wrong ⟨s.pos, .jpeg2000 part⟩)

/-- What stands there can't be, but what is meant is clear: the reader says so and goes on. -/
def note (part : String) (isWrong : Bool := true) : Reader Unit :=
  if isWrong then modify fun s => { s with faults := ⟨s.pos, .jpeg2000 part⟩ :: s.faults } else pure ()

/-- Bits that T.800 has nothing for. Where CAP names another text, here by its `extension`, that one can give them a meaning (A.5.2/29), and nobody here knows it. Else
they are ignored, and no encoder should have set them (A.6.1/39, 73, 74). -/
def reserved (part : String) (extension : Option String) (areSet : Bool) : Reader Unit :=
  match areSet, extension with
  | true, some what => throw (.unsupported what)
  | _, _ => note part areSet

/-- Some bytes as a number, the first one the highest (A.1.3). -/
def number (count : Nat) : Reader Nat := fun s =>
  if s.pos + count ≤ s.stop then
    .ok (count.fold (init := 0) fun i _ value => 256 * value + (s.data[s.pos + i]?.getD 0).toNat, { s with pos := s.pos + count })
  else .error (.wrong ⟨s.pos, .dataEnd⟩)

/-- How many bytes are left. -/
def left : Reader Nat := do
  let s ← get
  return s.stop - s.pos

def rest : Reader ByteArray := do
  let s ← get
  set { s with pos := s.stop }
  return s.data.extract s.pos s.stop

/-- Whether a parameter can have a value (the tables of annexes A and I). -/
def _root_.Pdf.Jpeg2000.Gen.Parameter.allows (parameter : Parameter) (value : Nat) : Bool :=
  parameter.ranges.any fun (least, most) => least ≤ value && value ≤ most

/-- The value of a parameter, which can't be meant where its table doesn't have it. -/
def parameter (parameter : Parameter) (bytes : Nat) (part : String) : Reader Nat := do
  let value ← number bytes
  if parameter.allows value then return value else refuse part

/-- The marker with a code (table A.2). -/
def markerOf? (code : Nat) : Option Marker := (Gen.markers.find? (·.2.1 = code)).map (·.1)

def codeOf (marker : Marker) : Nat := ((Gen.markers.find? (·.1 = marker)).map (·.2.1)).getD 0

/-- Read something from the next bytes alone. The reader stands behind them afterwards, however many of them it took. -/
def within {α : Type} (count : Nat) (read : Reader α) : Reader α := do
  let s ← get
  if s.stop < s.pos + count then throw (.wrong ⟨s.pos, .dataEnd⟩)
  set { s with stop := s.pos + count }
  let value ← read
  modify fun own => { own with pos := s.pos + count, stop := s.stop }
  return value

/-- What says nothing of the image can't stop it: where it can't be read, that is said, and `without` stands in its place. -/
def passedOver {α : Type} (part : String) (without : α) (read : Reader α) : Reader α := fun s =>
  match read s with
  | .ok own => .ok own
  | .error _ => .ok (without, { s with pos := s.stop, faults := ⟨s.pos, .jpeg2000 part⟩ :: s.faults })

/-- As many of something as there is room for. -/
def many {α : Type} (read : Reader α) : (fuel : Nat) → Reader (List α)
  | 0 => return []
  | fuel + 1 => do
    if (← left) = 0 then return []
    let own ← read
    return own :: (← many read fuel)

/-! ## The image (A.5) -/

/-- What a sample of a component is, and how far its samples stand apart on the reference grid (table A.11, A.5.1). -/
structure Component where
  bits : Nat
  isSigned : Bool
  dx : Nat
  dy : Nat
deriving Repr, DecidableEq, Inhabited

/-- What a byte says of the values of a component: one less than their bits, and in front whether they have a sign (tables A.11, I.6, I.8, I.13). -/
def depthOf (byte : Nat) : Nat × Bool := (byte % 128 + 1, 128 ≤ byte)

def mostBits : Nat := 38

/-- SIZ (A.5.1): the reference grid, the part of it that the image is, and its tiles. -/
structure Size where
  capabilities : Nat := 0
  x : Nat
  y : Nat
  xo : Nat := 0
  yo : Nat := 0
  xt : Nat
  yt : Nat
  xto : Nat := 0
  yto : Nat := 0
  components : Array Component
deriving Repr, DecidableEq, Inhabited

/-- SIZ, behind its length. The tiles have to begin at the image or in front of it, and the first one has to have a part of it (B.3, B-3, B-4). -/
def readSize : Reader Size := do
  let capabilities ← number 2
  let x ← parameter .Xsiz 4 "A.5.1"
  let y ← parameter .Ysiz 4 "A.5.1"
  let xo ← parameter .XOsiz 4 "A.5.1"
  let yo ← parameter .YOsiz 4 "A.5.1"
  let xt ← parameter .XTsiz 4 "A.5.1"
  let yt ← parameter .YTsiz 4 "A.5.1"
  let xto ← parameter .XTOsiz 4 "A.5.1"
  let yto ← parameter .YTOsiz 4 "A.5.1"
  let count ← parameter .Csiz 2 "A.5.1"
  let components ← count.foldM (init := #[]) fun _ _ all => do
    let (bits, isSigned) := depthOf (← number 1)
    if mostBits < bits then refuse "A.5.1"
    return all.push { bits, isSigned, dx := ← parameter .XRsiz 1 "A.5.1", dy := ← parameter .YRsiz 1 "A.5.1" }
  if x ≤ xo || y ≤ yo then refuse "B.2"
  if xo < xto || yo < yto || xt + xto ≤ xo || yt + yto ≤ yo then refuse "B.3"
  note "A.5.1" (0 < (← left))
  return { capabilities, x, y, xo, yo, xt, yt, xto, yto, components }

/-- What CAP says beside that (A.5.2): which of 32 parts of the standard a decoder needs, each with a number of its own, and nothing behind them (A.5.2/13). -/
def readCapabilities : Reader (List (Nat × Nat)) := do
  let all ← number 4
  let own ← ((List.range 32).filter fun i => all.testBit (31 - i)).mapM fun i => return (i + 1, ← number 2)
  note "A.5.2" (0 < (← left))
  return own

/-- What a stream needs beside T.800, by the parts of the standard that CAP names. The number of T.814 there is 15 (T.803, 6.4). Of T.801, which is the
second part, each segment says by itself what it has. -/
def textOf (parts : List Nat) : Option String :=
  let parts := parts.filter (· ≠ 2)
  if parts.isEmpty then none
  else if parts = [15] then some "JPEG 2000 with high throughput (ITU-T T.814)"
  else some s!"JPEG 2000 with what its parts {parts} have beside ITU-T T.800 (A.5.2)"

/-- PRF (A.5.3): the number of a profile that has no place in `Rsiz`, in words of 16 bits, the lowest one first. -/
def readProfile : Reader Nat := do
  let words ← many (number 2) (← left)
  note "A.5.3" (words.getLast? = some 0 || words.isEmpty)
  return 4095 + (words.zipIdx.map fun (word, i) => word * 2 ^ (16 * i)).sum

end Pdf.Jpeg2000
