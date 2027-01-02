import IsoC.Floating.Encoding
import IsoC.Layout

/-!
# Values and their bytes

What the bytes of an object say of its value, and which bytes a value has (C23 6.2.6). A byte of an object can be a part of a pointer, and then it keeps where that is from (TS 6010); or nobody knows what it is.
-/

namespace IsoC

/-- Where a pointer value is from (TS 6010 5.1.2.5): the object, or the allocation, whose storage it may be used for, by the number of that. -/
inductive Origin where
  /-- It is from nothing that exists, as a null pointer, or one that was made from an integer. -/
  | none
  | storage (number : Nat)
  /-- The address is the end of one and the beginning of the other, and it was made from an integer: it is from that one of the two for which it is used first. -/
  | either (one other : Nat)
  | function (number : Nat)
deriving DecidableEq, Repr, Inhabited, Hashable

/-- The value of a pointer. -/
structure Pointer where
  origin : Origin := .none
  address : Nat
  /-- The array that it points into, by where that begins and how many bytes it has, as far as that is known: arithmetic must not leave it (C23 6.5.7p9/5). -/
  range : Option (Nat × Nat) := .none
  /-- The restricted pointers that it is based on (C23 6.7.4.2p3/1, 6.7.4.2p3/2), by the numbers that a run gives them: a pointer comes from the value of one of these. The number 0 is for one that was made from an integer, of which nobody
  has followed what it is based on. -/
  based : List Nat := []
  /-- The storage instance of the identifier by which a program has come to it: that one's block is the one that `restrict` is for (C23 6.7.4.2p1, 6.7.4.2p2/1 to 6.7.4.2p2/3). -/
  root : Option Nat := .none
deriving DecidableEq, Repr, Inhabited, Hashable

/-- A byte of an object. -/
inductive Byte where
  /-- Nothing was stored there, or something without a value (C23 3.23p1/2). -/
  | indeterminate
  /-- Only the bits of `known` have values: of a bit-field, or of an integer beside its padding bits. They are those of `own`, which is 0 in the other ones. Those of `stays` have one, too, that the text leaves unspecified and that nobody has asked for
  yet: as soon as somebody does it is there, and the same for everybody (C23 3.22.2p1/2, 6.2.6.1p6/1). All others are indeterminate. -/
  | partly (own known stays : UInt8)
  /-- C23 3.6p1/2 -/
  | value (own : UInt8)
  /-- The byte with this number, counted from the lowest one, of the address of a pointer. -/
  | pointer (own : Pointer) (number : Nat)
deriving DecidableEq, Repr, Inhabited

/-- A value. What is stored in a structure or a union is its bytes, for a union has no other (C23 3.22p1/2). -/
inductive Value where
  /-- Of `void`, which has none. -/
  | nothing
  /-- Of an integer type: in the range of that. -/
  | integer (n : Int)
  | floating (x : Floating.Number)
  | complex (re im : Floating.Number)
  | imaginary (x : Floating.Number)
  | pointer (own : Pointer)
  | nullptr
  | bytes (all : List Byte)
deriving DecidableEq, Repr, Inhabited

/-- A number as bytes, the lowest one first. -/
def toBytes (size n : Nat) : List UInt8 :=
  (List.range size).map fun i => UInt8.ofNat (n / 256 ^ i % 256)

/-- The number that such bytes are. -/
def ofBytes (bytes : List UInt8) : Nat :=
  bytes.foldr (fun byte rest => byte.toNat + 256 * rest) 0

/-- The bytes in the order of the addresses, and back. -/
def Profile.ordered {α : Type} (profile : Profile) (bytes : List α) : List α :=
  match profile.storage.order with
  | .little => bytes
  | .big => bytes.reverse
  | .other placeOf => let all := bytes.toArray; (List.range all.size).filterMap fun at_ => all[placeOf all.size at_]?

/-- A byte with a value that nobody knows, and that stays as it is. -/
def Byte.unspecified : Byte := .partly 0 0 255

/-- The bytes of a real floating number. Of a format that has fewer bits than its type, the rest is padding (C23 6.2.6.1p4). -/
def floatingBytes (profile : Profile) (type : FloatingType) (x : Floating.Number) : List Byte :=
  let size := (floatingExtent profile type).size
  let format := profile.format type
  let (bits, used) :=
    if format.base = 10 then (Floating.bitsOfDecimal profile.storage.packsDecimals format (8 * size) x, size)
    else if format = .extended80 then (Floating.bitsOfBinary format true 15 x, 10)
    else (Floating.bitsOfBinary format false (8 * size - format.precision) x, size)
  profile.ordered ((toBytes used bits).map Byte.value ++ List.replicate (size - used) .unspecified)

/-- The number that such bytes are. -/
def floatingOfBytes (profile : Profile) (type : FloatingType) (bytes : List UInt8) : Floating.Number :=
  let size := (floatingExtent profile type).size
  let format := profile.format type
  let bits := ofBytes bytes
  if format.base = 10 then Floating.decimalOfBits profile.storage.packsDecimals format (8 * size) bits
  else if format = .extended80 then Floating.binaryOfBits format true 15 (bits % 2 ^ 80)
  else Floating.binaryOfBits format false (8 * size - format.precision) bits

/-- A byte of which so much is known. -/
def Byte.of (own known stays : UInt8) : Byte := if known = 255 then .value own else if known = 0 && stays = 0 then .indeterminate else .partly (own &&& known) known stays

/-- Whether some of it has no value. -/
def Byte.isOpen : Byte → Bool
  | .indeterminate | .partly .. => true
  | _ => false

/-- The bits of an integer in its byte with this number, counted from the lowest one; the others are padding. Of a `bool` all count: another one than 0 and 1 is a non-value representation here (C23 6.2.6.2p1/1, 6.2.6.2p1/3, 6.2.6.2p1/5,
6.2.6.2p1/6). -/
def valueBits (profile : Profile) (type : IntegerType) (number : Nat) : UInt8 :=
  if type = .bool then 255 else let width := profile.integers.width type; if 8 * (number + 1) ≤ width then 255 else UInt8.ofNat (2 ^ (width - 8 * number) - 1)

/-- The bytes of an integer: its bits, two's complement for a negative one (C23 6.2.6.2p2). Nobody knows its padding bits (C23 6.2.6.2p3/1), so that it has more than one representation (C23 6.2.6.1p8/2, 6.2.5p11/1, 6.2.6.1p3). -/
def integerBytes (profile : Profile) (type : IntegerType) (n : Int) : List Byte :=
  let size := (integerExtent profile type).size
  profile.ordered ((toBytes size (n % 256 ^ size).toNat).zipIdx.map fun (byte, number) => let known := valueBits profile type number; .of byte known (known ^^^ 255))

/-- The integer that some bytes are, without the padding bits. None where the bits of a `bool` are neither 0 nor 1, which is a non-value representation (C23 6.2.6.1p5, 6.2.6.2p2/1, 6.2.6.2p2/3 to 6.2.6.2p2/7, 6.2.6.2p3/2, 6.2.6.2p3/3). -/
def integerOfBytes (profile : Profile) (type : IntegerType) (bytes : List UInt8) : Option Int :=
  let bits := ofBytes bytes
  if type = .bool then (if bits = 0 then some 0 else if bits = 1 then some 1 else none)
  else
    let width := profile.integers.width type
    let own := bits % 2 ^ width
    some (if profile.integers.isSigned type && 2 ^ (width - 1) ≤ own then (own : Int) - 2 ^ width else own)

/-- The object representation of a value of a type (C23 6.2.6.1p4/2). What is padding has no value (C23 6.2.6.1p6/1, 6.2.6.1p4/1). -/
def bytesOf (profile : Profile) (tags : Tags) (type : Ty) (value : Value) : Option (List Byte) :=
  match value, type.nonAtomic with
  | .integer n, own => (tags.integer own).map fun own => integerBytes profile own n
  | .floating x, .floating own => some (floatingBytes profile own x)
  | .complex re im, .complex own => some (floatingBytes profile own re ++ floatingBytes profile own im)
  | .imaginary x, .imaginary own => some (floatingBytes profile own x)
  | .pointer own, .pointer _ =>
    let size := profile.storage.pointer.1
    some (profile.ordered ((List.range size).map fun i =>
      -- A null pointer is as good as its address.
      if own.origin = .none then .value (UInt8.ofNat (own.address / 256 ^ i % 256)) else .pointer own i))
  | .nullptr, .nullptr | .nullptr, .pointer _ => some (profile.ordered ((toBytes profile.storage.pointer.1 profile.storage.null).map .value))
  | .bytes all, _ => some all
  | _, _ => none

/-- The number that a byte has, also where it is a part of an address. -/
def Byte.number? : Byte → Option UInt8
  | .indeterminate | .partly .. => none
  | .value own => some own
  | .pointer own number => some (UInt8.ofNat (own.address / 256 ^ number % 256))

/-- The pointer that some bytes are all of, in their order (C23 6.2.6.1p4). -/
def pointerOf? : List Byte → Option Pointer
  | .pointer own 0 :: rest => if rest.zipIdx.all fun (byte, at_) => byte = .pointer own (at_ + 1) then some own else none
  | _ => none

/-- What some bytes are, read as a type. -/
inductive Decoded where
  | value (own : Value)
  /-- Some of them are indeterminate, or don't represent a value (C23 3.24p1/2, 6.2.6.1p5/1, 6.2.6.1p5/4). -/
  | noValue
deriving DecidableEq, Repr, Inhabited

/-- The value of an object representation (C23 6.2.5p1/1). Bytes of a pointer that are read as a pointer are that pointer; other ones are their address, from nothing (TS 6010 6.2.6.1) (C23 6.2.6.1p6/2, 6.2.6.1p8/1, 7.21.3p3/3). -/
def decode (profile : Profile) (tags : Tags) (type : Ty) (bytes : List Byte) : Decoded :=
  let all := (profile.ordered bytes).mapM Byte.number?
  let of {α : Type} (f : α → Value) : Option α → Decoded
    | some own => .value (f own)
    | none => .noValue
  let floatingOf (own : FloatingType) (bytes : List Byte) : Option Floating.Number :=
    let used := if profile.format own = .extended80 then 10 else bytes.length
    (((profile.ordered bytes).take used).mapM Byte.number?).map (floatingOfBytes profile own)
  match type.nonAtomic with
  | .floating own => of .floating (floatingOf own bytes)
  | .imaginary own => of .imaginary (floatingOf own bytes)
  | .complex own =>
    let half := bytes.length / 2
    match floatingOf own (bytes.take half), floatingOf own (bytes.drop half) with
    | some re, some im => .value (.complex re im)
    | _, _ => .noValue
  | .pointer _ =>
    match pointerOf? (profile.ordered bytes) with
    | some own => .value (.pointer own)
    | none => of (fun all => .pointer { address := ofBytes all }) all
  -- C23 7.21.3p3: only the representation of a null pointer.
  | .nullptr => if (all.map ofBytes) = some profile.storage.null then .value .nullptr else .noValue
  | .record _ | .array .. => .value (.bytes bytes)
  | own => match tags.integer own with
    | some own =>
      let bytes := (profile.ordered bytes).zipIdx.mapM fun (byte, number) => match byte with
        | .partly value known _ => let wanted := valueBits profile own number; if wanted &&& known = wanted then some value else none
        | .indeterminate => if valueBits profile own number = 0 then some 0 else none
        | byte => byte.number?
      of .integer (bytes.bind (integerOfBytes profile own))
    | none => .noValue

/-! ## Parts of an object -/

/-- Where a part of an object is: so many bits behind its beginning, and how many bits a bit-field has (C23 6.2.6.1p4/3, 6.2.6.1p4/4). -/
structure Part where
  offset : Nat
  bits : Option Nat := none
  type : Ty
deriving DecidableEq, Repr, Inhabited

/-- The bits of some bytes as one number, in the order in which bit-fields have them, and back (C23 6.7.3.2p13/4). -/
def Profile.bitOf (profile : Profile) (byte : UInt8) (at_ : Nat) : Bool :=
  (byte.toNat / 2 ^ (if profile.storage.isLowFirst then at_ else 7 - at_)) % 2 = 1

/-- A bit-field of an object: so many bits behind the first one, and its width. None where one of them is indeterminate. The first bit is the lowest one of the number where the first bit-field of a unit has its lowest bits (C23 6.2.6.1p4/3, 6.2.6.1p4/4). -/
def readBits (profile : Profile) (bytes : Array Byte) (offset width : Nat) : Option Nat := do
  let bits ← (List.range width).mapM fun i => do
    match ← bytes[(offset + i) / 8]? with
    | .partly own known _ => if profile.bitOf known ((offset + i) % 8) then return profile.bitOf own ((offset + i) % 8) else none
    | byte => return profile.bitOf (← byte.number?) ((offset + i) % 8)
  let ordered := if profile.storage.isLowFirst then bits.reverse else bits
  return ordered.foldl (fun n bit => 2 * n + (if bit then 1 else 0)) 0

/-- The bytes with these bits in them. Of a byte that was indeterminate nobody knows the other ones. -/
def writeBits (profile : Profile) (bytes : Array Byte) (offset width n : Nat) : Array Byte :=
  (List.range width).foldl (fun bytes i =>
    let bit := n / 2 ^ (if profile.storage.isLowFirst then i else width - 1 - i) % 2
    let place := 2 ^ (if profile.storage.isLowFirst then (offset + i) % 8 else 7 - (offset + i) % 8)
    bytes.modify ((offset + i) / 8) fun byte =>
      let (own, known, stays) := match byte with
        | .indeterminate => (0, 0, 0)
        | .partly own known stays => (own.toNat, known, stays)
        | byte => (((byte.number?).getD 0).toNat, 255, 0)
      .of (UInt8.ofNat (own - own / place % 2 * place + bit * place)) (known ||| UInt8.ofNat place) (stays &&& (UInt8.ofNat place ^^^ 255))) bytes

/-- The value of a bit-field of a type, which is as wide as it says (C23 6.7.3.2p12/1, 6.7.3.2p12/2). -/
def bitFieldValue (profile : Profile) (tags : Tags) (type : Ty) (width n : Nat) : Int :=
  match tags.integer type with
  | some own => if own ≠ .bool && profile.integers.isSigned own && 2 ^ (width - 1) ≤ n then (n : Int) - 2 ^ width else n
  | none => n

/-- The bytes of an object with a value in one of its parts (C23 6.2.6.1p4). -/
def writePart (profile : Profile) (tags : Tags) (bytes : Array Byte) (part : Part) (value : Value) : Option (Array Byte) :=
  match part.bits with
  | some width => match value with
    | .integer n => some (writeBits profile bytes part.offset width (n % 2 ^ width).toNat)
    | _ => none
  | none => (bytesOf profile tags part.type value).map fun own =>
    own.zipIdx.foldl (fun bytes (byte, at_) => bytes.setIfInBounds (part.offset / profile.integers.byteBits + at_) byte) bytes

/-- The value that a part of an object has. -/
def readPart (profile : Profile) (tags : Tags) (bytes : Array Byte) (part : Part) (size : Nat) : Decoded :=
  match part.bits with
  | some width => match readBits profile bytes part.offset width with
    | some n => .value (.integer (bitFieldValue profile tags part.type width n))
    | none => .noValue
  | none =>
    let start := part.offset / profile.integers.byteBits
    decode profile tags part.type (bytes.extract start (start + size)).toList

end IsoC
