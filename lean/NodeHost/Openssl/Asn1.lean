import Crypto.Asn1.Time
import Crypto.Ber.Decode
import NodeHost.Openssl.Bio
import NodeHost.Openssl.Numbers
import NodeHost.Openssl.Objects

/-!
# Values of ASN.1, as Node's C++ gets them

An `ASN1_STRING` is the one type here into which C++ looks by itself, so it is a structure in its memory: how long it is, its kind by the number of X.680's table 1, where its octets are, and flags. What the octets say is by X.680 and X.690
(`Crypto.Asn1`, `Crypto.Ber`), what a caller sees of it by ASN1_STRING_length(3), ASN1_INTEGER_get_int64(3) and ASN1_TIME_set(3), and the errors by
[`crypto/asn1/a_strex.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/asn1/a_strex.c), [`crypto/asn1/a_mbstr.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/asn1/a_mbstr.c),
[`crypto/asn1/a_int.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/asn1/a_int.c) and [`crypto/asn1/a_time.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/asn1/a_time.c).
-/

namespace NodeHost.Openssl.Asn1

open Node.Cpp (M Ptr alloc load store undefined)
open Crypto.Asn1 (GeneralTime daysOf isLeap)
open Crypto.Ber (Tlv)
open NodeProgram.Gen (at_tm_tm_sec at_tm_tm_min at_tm_tm_hour at_tm_tm_mday at_tm_tm_mon at_tm_tm_year at_tm_tm_wday at_tm_tm_yday size_of_tm)

/-- `ERR_LIB_ASN1` -/
def ofAsn1 : Nat := 13

/-! ## Strings -/

/-- `V_ASN1_NEG`, which an INTEGER below zero has beside its kind. -/
def below : Int32 := 0x100
/-- `ASN1_STRING_FLAG_BITS_LEFT` -/
def hasUnused : Int64 := 8

/-- A new string with its octets, and a zero behind them that doesn't count. -/
def newString (kind : Int32) (own : ByteArray) (flags : Int64 := 0) : M Ptr := do
  let p ← alloc 24
  let to_ ← Node.Cpp.allocWith ((own.push 0).data.map .number)
  store p (Int32.ofNat own.size)
  store (p +ₚ 4) kind
  store (p +ₚ 8) to_
  store (p +ₚ 16) flags
  return p
/-- `ASN1_STRING_free(3)` -/
def freeString (p : Ptr) : M Unit := do
  if p == .null then return
  Node.Cpp.free (← load Ptr (p +ₚ 8))
  Node.Cpp.free p
/-- `ASN1_STRING_length(3)`, `ASN1_STRING_type(3)`, `ASN1_STRING_get0_data(3)` -/
def length (p : Ptr) : M Int32 := load Int32 p
def kind (p : Ptr) : M Int32 := load Int32 (p +ₚ 4)
def data (p : Ptr) : M Ptr := load Ptr (p +ₚ 8)
def octets (p : Ptr) : M ByteArray := do readBytes (← data p) (← length p).toNatClampNeg

/-- An INTEGER: its size without its sign, which the kind has. -/
def newInteger (own : Int) : M Ptr :=
  newString (if own < 0 then 2 ||| below else 2) (if own = 0 then ⟨#[0]⟩ else Crypto.ofNatBE ((Crypto.Number.len own.natAbs + 7) / 8) own.natAbs)
/-- A BIT STRING: bits that don't count are zero, and how many there are stands in the flags. -/
def newBits (own : List Bool) : M Ptr :=
  newString 3 (Crypto.Asn1.octetsOfBits own) (hasUnused ||| Int64.ofNat ((8 - own.length % 8) % 8))

/-- What a kind of string has for its characters: so many octets each, or UTF-8 (`tag2nbyte`). -/
def widthOf (kind : Int32) : Option Nat :=
  if kind == 12 then some 0 else if [18, 19, 20, 22, 23, 24, 26].contains kind then some 1 else if kind == 30 then some 2 else if kind == 28 then some 4 else none

/-- The characters of a string in UTF-8, or the reason why there are none. -/
def utf8Of (kind : Int32) (own : ByteArray) : Except (Option Nat) ByteArray := do
  let some width := widthOf kind | throw none
  if width = 0 then if (String.fromUTF8? own).isSome then return own else throw (some 134)  -- `ASN1_R_INVALID_UTF8STRING`
  if own.size % width ≠ 0 then throw (some (if width = 2 then 129 else 133))  -- `ASN1_R_INVALID_BMPSTRING_LENGTH`, `ASN1_R_INVALID_UNIVERSALSTRING_LENGTH`
  let codes := (List.range (own.size / width)).map fun i => Crypto.toNatBE (own.extract (width * i) (width * i + width))
  if codes.any fun c => c ≥ 0x110000 || (0xD800 ≤ c && c < 0xE000) then throw (some 124)  -- `ASN1_R_ILLEGAL_CHARACTERS`
  return (String.ofList (codes.map Char.ofNat)).toUTF8

/-- `ASN1_STRING_to_UTF8(3)`: how many octets there are, and a new place for them, or a number below zero. -/
def toUtf8 (to_ p : Ptr) : M Int32 := do
  if p == .null then return -1
  match utf8Of (← kind p) (← octets p) with
  | .error why =>
    if let some reason := why then raise ofAsn1 reason
    return -1
  | .ok own =>
    store to_ (← Node.Cpp.allocWith ((own.push 0).data.map .number))
    return Int32.ofNat own.size

/-- `ASN1_INTEGER_to_BN(3)` -/
def toNumber (p to_ : Ptr) : M Ptr := do
  let kind ← kind p
  if kind &&& ~~~below != 2 then
    raise ofAsn1 225  -- `ASN1_R_WRONG_INTEGER_TYPE`
    return .null
  let to_ ← if to_ == .null then Numbers.new else pure to_
  let _ ← Numbers.put to_ (Crypto.toNatBE (← octets p)) (kind &&& below != 0)
  return to_

/-! ## A value from its encoding -/

/-- Whether an encoding is one of a value, whatever its type is, by X.690, 8.2 to 8.25: where RFC 5280 says ANY, it is a value all the same. What is inside of a constructed one has to be values too, for its tags say so. A number of the
universal class that X.680 has no type for says nothing, and one of 2 ^ 31 on is none here. -/
def isValue : (fuel : Nat) → Tlv → Bool
  | 0, _ => false
  | fuel + 1, own =>
    let isOk {α : Type} (found : Except Crypto.Asn1.Fault α) : Bool := found.toOption.isSome
    let alone (read : List UInt8 → Bool) : Bool := match own with | .primitive _ _ contents => read contents | .constructed .. => false
    let inside : Bool := match own with | .constructed _ _ parts => parts.all (isValue fuel) | .primitive .. => true
    let string (width : Nat) : Bool := match Crypto.Ber.octetsIn fuel own with | .ok all => all.length % width = 0 | .error _ => false
    if own.tag.class != .universal then own.tag.number < 2 ^ 31 && inside
    else match own.tag.number with
      | 1 => alone fun own => isOk (Crypto.Ber.readBoolean own)
      | 2 | 10 => alone fun own => isOk (Crypto.Ber.readInteger own)
      | 3 => isOk (Crypto.Ber.bitsIn fuel own)
      | 5 => alone (·.isEmpty)
      | 6 => alone fun own => isOk (Crypto.Ber.readArcs own)
      | 9 => alone fun own => isOk (Crypto.Ber.readReal own)
      | 13 => alone fun own => isOk (Crypto.Ber.readRelativeArcs own)
      | 4 | 12 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 => string 1
      | 28 => string 4
      | 30 => string 2
      | 8 | 11 | 16 | 17 => match own with | .constructed .. => inside | .primitive .. => false
      | n => n < 2 ^ 31 && inside

/-- The contents of a string, which can stand in pieces. -/
def contentsOf (own : Tlv) : M ByteArray := match Crypto.Ber.octetsIn 1000 own with
  | .ok all => return toBytes all
  | .error _ => undefined "pieces of a string that are none"
def integerOf (own : Tlv) : M Int := do match Crypto.Ber.readInteger (← contentsOf own).toList with
  | .ok n => return n
  | .error _ => undefined "a whole number that is none"
def bitsOf (own : Tlv) : M (List Bool) := match Crypto.Ber.bitsIn 1000 own with
  | .ok all => return all
  | .error _ => undefined "bits that are none"
def objectOf (own : Tlv) : M Ptr := do Objects.ofOctets (← contentsOf own)
def wholeOf (own : Tlv) : ByteArray := toBytes own.write

/-- A value of any type, by its kind and with what `ASN1_TYPE` has for it: a SEQUENCE, a SET and what isn't of the universal class are a string with all of their octets, and the last is `V_ASN1_OTHER`. -/
def anyOf (own : Tlv) : M (Int32 × Ptr) := do
  let n := own.tag.number
  if own.tag.class != .universal then return (-3, ← newString (-3) (wholeOf own))
  match n with
  | 1 => return (1, .address ((← contentsOf own).toList.headD 0).toNat)
  | 2 | 10 => do
    let p ← newInteger (← integerOf own)
    if n = 10 then store (p +ₚ 4) ((← kind p) + 8)
    return (Int32.ofNat n, p)
  | 3 => return (3, ← newBits (← bitsOf own))
  | 5 => return (5, .null)
  | 6 => return (6, ← objectOf own)
  | 16 | 17 => return (Int32.ofNat n, ← newString (Int32.ofNat n) (wholeOf own))
  | _ => return (Int32.ofNat n, ← newString (Int32.ofNat n) (← contentsOf own))
/-- The end of such a value. -/
def freeAny (kind : Int32) (value : Ptr) : M Unit := if kind == -1 || kind == 1 || kind == 5 then pure () else if kind == 6 then Objects.free value else freeString value

/-! ## Times -/

/-- A time in Greenwich: the year, the month and the day from 1 on, the hour, the minute and the second, and the digits behind it. -/
structure Moment where
  (year month day hour minute second : Nat)
  fraction : List Nat := []

def dayBefore (year month day : Nat) : Nat × Nat × Nat :=
  if 1 < day then (year, month, day - 1) else if 1 < month then (year, month - 1, daysOf year (month - 1)) else (year - 1, 12, 31)
def dayAfter (year month day : Nat) : Nat × Nat × Nat :=
  if day < daysOf year month then (year, month, day + 1) else if month < 12 then (year, month + 1, 1) else (year + 1, 1, 1)

/-- What a UTCTime or a GeneralizedTime says (X.680, 46 and 47). "Where YY is greater than or equal to 50, the year SHALL be interpreted as 19YY" (RFC 5280, 4.1.2.5.1), and 20YY else. A time of a place that nobody names has none in
Greenwich. -/
def momentOf (kind : Int32) (own : ByteArray) : Option Moment := do
  let isUtc := kind == 23
  guard (isUtc || kind == 24)
  let time ← GeneralTime.read isUtc (own.toList.map fun b => Char.ofNat b.toNat)
  let year := if !isUtc then time.year else if 50 ≤ time.year then 1900 + time.year else 2000 + time.year
  let ahead ← match time.clock.zone with
    | .utc => some 0
    | .difference minutes => some minutes
    | .local => none
  let minutes := (60 * time.clock.hour + time.clock.minute.getD 0 : Int) - ahead
  let (year, month, day) := if minutes < 0 then dayBefore year time.month time.day else if 1440 ≤ minutes then dayAfter year time.month time.day else (year, time.month, time.day)
  let minutes := (minutes % 1440).toNat
  return { year, month, day, hour := minutes / 60, minute := minutes % 60, second := time.clock.second.getD 0, fraction := time.clock.fraction }

def momentAt (p : Ptr) : M (Option Moment) := do return momentOf (← kind p) (← octets p)

/-- `ASN1_TIME_check(3)` -/
def check (p : Ptr) : M Int32 := do return if (← momentAt p).isSome then 1 else 0

/-- The days of a year before one of its days. -/
def Moment.dayOfYear (own : Moment) : Nat := ((List.range (own.month - 1)).map fun m => daysOf own.year (m + 1)).sum + own.day - 1
/-- The day of the week, from Sunday on. The calendar begins again after 400 years, so that there is a year before each one. -/
def Moment.weekday (own : Moment) : Nat :=
  let before := own.year + 399
  (1 + 365 * before + before / 4 - before / 100 + before / 400 + own.dayOfYear) % 7

def putMoment (to_ : Ptr) (own : Moment) : M Unit := do
  Node.Cpp.zero size_of_tm to_
  for (at_, n) in [(at_tm_tm_sec, (own.second : Int)), (at_tm_tm_min, own.minute), (at_tm_tm_hour, own.hour), (at_tm_tm_mday, own.day), (at_tm_tm_mon, own.month - 1), (at_tm_tm_year, own.year - 1900),
      (at_tm_tm_wday, own.weekday), (at_tm_tm_yday, own.dayOfYear)] do
    store (to_ +ₚ at_) (Int32.ofInt n)

/-- `ASN1_TIME_to_tm(3)`. "If s is NULL, then the current time is converted" is for a clock, which nobody here asks for. -/
def toParts (p to_ : Ptr) : M Int32 := do
  if p == .null then undefined "the time of no time"
  let some own ← momentAt p | return 0
  if to_ != .null then putMoment to_ own
  return 1

def monthNames : List String := ["Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec"]
/-- "It will be of the format MMM DD HH:MM:SS[.s*] YYYY GMT" (ASN1_TIME_set(3)) -/
def Moment.text (own : Moment) : String :=
  let two (fill : Char) (n : Nat) := if n < 10 then s!"{fill}{n}" else toString n
  let fraction := if own.fraction.isEmpty then "" else "." ++ String.join (own.fraction.map toString)
  s!"{monthNames.getD (own.month - 1) ""} {two ' ' own.day} {two '0' own.hour}:{two '0' own.minute}:{two '0' own.second}{fraction} {own.year} GMT"

/-- `ASN1_TIME_print(3)`, which has words for what is no time and says that it is an error. -/
def print (asked : Asked) (bio p : Ptr) : M Int32 := do
  let own ← momentAt p
  let text := (own.map (·.text)).getD "Bad time value"
  let from_ ← C.newText text
  let n ← Bio.write asked bio from_ (Int32.ofNat text.length)
  Node.Cpp.free from_
  return if own.isSome && n > 0 then 1 else 0

/-! ## Values as octets, by the distinguished encoding rules -/

def integerAt (p : Ptr) : M Int := do
  let size := Crypto.toNatBE (← octets p)
  return if (← kind p) &&& below != 0 then -(size : Int) else size
/-- A BIT STRING: how many bits don't count is in the flags, or else all zeros at the end don't. -/
def bitOctets (p : Ptr) : M ByteArray := do
  let own ← octets p
  let flags ← load Int64 (p +ₚ 16)
  if flags &&& hasUnused != 0 then return Crypto.Der.tlv 3 ((⟨#[(flags &&& 7).toNatClampNeg.toUInt8]⟩ : ByteArray) ++ own)
  let bits := (own.toList.flatMap fun b => (List.range 8).map fun i => b.toNat.testBit (7 - i)).reverse.dropWhile (!·)
  return Crypto.Der.tlv 3 (toBytes (Crypto.Ber.writeBits bits.reverse))

/-- A value of any type, as `anyOf` has it. A SEQUENCE, a SET and what isn't of the universal class are the octets that came. -/
def anyOctets (kind : Int32) (value : Ptr) : M ByteArray := do
  if kind == 1 then return ⟨#[1, 1, match value with | .address n => n.toUInt8 | _ => 0]⟩
  if kind == 5 then return Crypto.Der.null
  if kind == 6 then return Crypto.Der.tlv 6 (← Objects.octetsAt value)
  let bare := kind &&& ~~~below
  if bare == 2 || bare == 10 then return Crypto.Der.tlv bare.toNatClampNeg.toUInt8 (toBytes (Crypto.Ber.writeInteger (← integerAt value)))
  if kind == 3 then return ← bitOctets value
  if [16, 17, -3].contains kind then return ← octets value
  return Crypto.Der.tlv kind.toNatClampNeg.toUInt8 (← octets value)

/-! ## Octets for who asks -/

/-- What every `i2d_…` does with its octets (d2i_X509(3)): with no place for them it says how many there are; where the place is null it gives a new one, and else it writes there and moves the pointer behind them. -/
def handOut (own : ByteArray) (to_ : Ptr) : M Int32 := do
  if to_ != .null then
    let place ← load Ptr to_
    if place == .null then
      let place ← newMemory (UInt64.ofNat own.size)
      putBytes place own
      store to_ place
    else
      putBytes place own
      store to_ (place +ₚ own.size)
  return Int32.ofNat own.size

end NodeHost.Openssl.Asn1
