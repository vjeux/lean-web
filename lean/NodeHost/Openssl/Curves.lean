import Crypto.Curve.Gen.OpenSsl
import NodeHost.Openssl.Numbers
import NodeHost.Openssl.Objects

/-!
# OpenSSL's curves and their points

`EC_GROUP_new(3)`, `EC_GROUP_copy(3)`, `EC_POINT_new(3)`, `EC_POINT_add(3)` and `ECDSA_SIG_new(3)`, over the curves that OpenSSL has by name, whose numbers `curve-gen` reads from the library's list (`Crypto.Ec.OpenSsl`), and over
`Crypto`'s points, which are from SEC 1. Which error there is when a string of bytes is no point is from [`ecp_oct.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/ec/ecp_oct.c), [`ec2_oct.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/ec/ec2_oct.c) and
[`ec_lib.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/ec/ec_lib.c), and how a curve begins from [`ec_curve.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/ec/ec_curve.c). `NodeHost.Calls.CurvesTest` holds it to the release.
-/

namespace NodeHost.Openssl.Curves

open Node.Cpp (M Ptr load store undefined)
open Crypto.Ec (Domain Point BaseField)
open Crypto.Number (len)
open NodeProgram.Gen (at_EC_builtin_curve_nid size_of_EC_builtin_curve)

/-- The part of the library that raises these errors, `ERR_LIB_EC`, and its reasons, `EC_R_…` of `openssl/ecerr.h`. -/
def ofCurves : Nat := 16
def tooSmall : Nat := 100
def incompatible : Nat := 101
def invalidEncoding : Nat := 102
def invalidForm : Nat := 104
def atInfinity : Nat := 106
def notOnCurve : Nat := 107
def invalidCompressionBit : Nat := 109
def invalidCompressedPoint : Nat := 110
def unknownGroup : Nat := 129

/-! ## Curves by their names -/

/-- Each curve of `EC_get_builtin_curves(3)` with its parameters. -/
def all : Array (Gen.Curve × Domain) := (Gen.curves.zip (Crypto.Ec.OpenSsl.curves.map (·.2))).toArray
-- Both lists are of the same curves in the same order.
#guard (Gen.curves.map fun own => (objectsByNumber[own.nid]?).map (·.short)) = Crypto.Ec.OpenSsl.curves.map fun own => some own.1

def curveAt (group : Ptr) : M Nat := do match ← itemAt group with
  | .curve own => return own
  | _ => undefined "a curve that is none"
def saysAt (group : Ptr) : M (Gen.Curve × Domain) := do match all[← curveAt group]? with
  | some own => return own
  | none => undefined "a curve that is none"
def domainAt (group : Ptr) : M Domain := return (← saysAt group).2

/-- `EC_get_builtin_curves(3)`: the number of each, and behind it in the second 8 bytes a text about it. -/
def putAll (to_ : Ptr) (n : UInt64) : M UInt64 := do
  if to_ != .null then
    for ((own, _), i) in (all.toList.take n.toNat).zipIdx do
      let p := to_ +ₚ size_of_EC_builtin_curve * i
      store (p +ₚ at_EC_builtin_curve_nid) (Int32.ofNat own.nid)
      store (p +ₚ 8) (← textOf own.comment)
  return UInt64.ofNat all.size
/-- `EC_curve_nid2nist`, `EC_curve_nist2nid`: NIST's names for some of them. -/
def nistName (n : Int32) : M Ptr := match (Gen.curves.find? fun own => (own.nid : Int) = n.toInt).bind (·.nist) with
  | some name => textOf name
  | none => return .null
def ofNistName (name : Ptr) : M Int32 := do
  let name ← C.pathAt name
  return Int32.ofNat (((Gen.curves.find? (·.nist == some name)).map (·.nid)).getD 0)

/-- `EC_GROUP_new_by_curve_name(3)` -/
def ofName (n : Int32) : M Ptr := do match all.findIdx? fun (own, _) => (own.nid : Int) = n.toInt with
  | some i => newItem (.curve i)
  | none =>
    -- For a number that no object has there is an error of its own.
    -- The library makes room for this error, asks for the name, and then fills the latest one: when nothing has the number, that is the error of the other part, and this one stays without a number.
    newFault {}
    let name := ((← Objects.find n).map (·.short)).getD "<NULL>"
    onLatest fun own => { own with code := packed ofCurves unknownGroup, text := asText s!"name={name}" }
    return .null
/-- `EC_GROUP_dup(3)` -/
def copyGroup (group : Ptr) : M Ptr := do if group == .null then return .null else newItem (.curve (← curveAt group))
/-- `EC_GROUP_get_curve_name(3)`, `EC_GROUP_get_degree(3)`, `EC_GROUP_order_bits(3)` -/
def nameOf (group : Ptr) : M Int32 := return Int32.ofNat (← saysAt group).1.nid
def degree (group : Ptr) : M Int32 := return Int32.ofNat (← domainAt group).field.bits
def orderBits (group : Ptr) : M Int32 := return Int32.ofNat (len (← domainAt group).n)
/-- `EC_GROUP_get_asn1_flag(3)`: 1, a curve by its name, unless the name has no identifier. -/
def isNamed (group : Ptr) : M Int32 := return if (objectsByNumber[(← saysAt group).1.nid]?).any (·.arcs ≠ []) then 1 else 0
/-- `EC_GROUP_get_order(3)` -/
def order (group to_ _context : Ptr) : M Int32 := do return Numbers.ofBool (← Numbers.put to_ (← domainAt group).n false)

/-! ## Points -/

def pointAt (p : Ptr) : M (Nat × Point) := do match ← itemAt p with
  | .point curve own => return (curve, own)
  | _ => undefined "a point that is none"
def refuse {α : Type} (reason : Nat) (none_ : α) : M α := do
  raise ofCurves reason
  return none_
/-- Points that have all to be of one curve. -/
def pointsOn (group : Ptr) (points : List Ptr) : M (Option (Domain × List Point)) := do
  let curve ← curveAt group
  let all ← points.mapM pointAt
  if all.any (·.1 ≠ curve) then return ← refuse incompatible none
  return some (← domainAt group, all.map (·.2))

/-- `EC_POINT_new(3)`: the point at infinity. -/
def newPoint (group : Ptr) : M Ptr := do if group == .null then refuse (fatal 258) .null else newItem (.point (← curveAt group) .infinity)
/-- `EC_POINT_dup(3)` -/
def copyPoint (p group : Ptr) : M Ptr := do
  if p == .null then return .null
  let some (_, [own]) ← pointsOn group [p] | return .null
  newItem (.point (← curveAt group) own)
/-- `EC_POINT_cmp(3)`: 0 for the same point. -/
def comparePoints (group p q _context : Ptr) : M Int32 := do
  let some (_, [p, q]) ← pointsOn group [p, q] | return -1
  return if p = q then 0 else 1
/-- `EC_POINT_is_on_curve(3)` -/
def isOnCurve (group p _context : Ptr) : M Int32 := do
  let some (curve, [own]) ← pointsOn group [p] | return 0
  return Numbers.ofBool (curve.isOn own)
/-- `EC_POINT_get_affine_coordinates(3)` -/
def coordinates (group p x y _context : Ptr) : M Int32 := do
  let some (_, [own]) ← pointsOn group [p] | return 0
  let .affine a b := own | refuse atInfinity 0
  for (place, n) in [(x, a), (y, b)] do
    if place != .null then if !(← Numbers.put place n false) then return 0
  return 1

/-- A multiple, also by a number below zero. -/
def times (curve : Domain) (n : Int) (q : Point) : Point := if n < 0 then curve.neg (curve.mul n.natAbs q) else curve.mul n.toNat q
/-- `EC_POINT_mul(3)`: a multiple of the base point, one of another point, or their sum. What a number alone for the other point gives depends on the curve, and some end the process. -/
def multiply (group to_ n q m _context : Ptr) : M Int32 := do
  let some (curve, points) ← pointsOn group (if q == .null then [to_] else [to_, q]) | return 0
  if n == .null && q == .null && m != .null then undefined "a multiple of a point that isn't there"
  let one ← if n == .null then pure Point.infinity else pure (times curve (← Numbers.valueAt n) curve.base)
  let other ← match points, m == .null with
    | [_, q], false => pure (times curve (← Numbers.valueAt m) q)
    | _, _ => pure Point.infinity
  setItem to_ (.point (← curveAt group) (curve.add one other))
  return 1

/-! ## Points as strings of bytes -/

def formOf (form : UInt32) : Option Crypto.Ec.Domain.Form := match form with
  | 2 => some .compressed
  | 4 => some .uncompressed
  | 6 => some .hybrid
  | _ => none
/-- `EC_POINT_point2oct(3)`, and without a place only how many bytes it needs. -/
def putPoint (group p : Ptr) (form : UInt32) (to_ : Ptr) (n : UInt64) (_context : Ptr) : M UInt64 := do
  if p == .null then return ← refuse (fatal 258) 0
  let some (curve, [own]) ← pointsOn group [p] | return 0
  let some form := formOf form | refuse invalidForm 0
  let bytes := curve.encode form own
  if to_ != .null then
    if n.toNat < bytes.size then return ← refuse tooSmall 0
    putBytes to_ bytes
  return UInt64.ofNat bytes.size
/-- `EC_POINT_point2buf(3)`: in a place that the caller gives back. -/
def newBytes (group p : Ptr) (form : UInt32) (to_ context : Ptr) : M UInt64 := do
  let n ← putPoint group p form .null 0 context
  if n == 0 then return 0
  let place ← newMemory n
  if place == .null then return 0
  let n ← putPoint group p form place n context
  store to_ place
  return n

/-- The point with an x and a bit (`…_simple_set_compressed_coordinates`): over a binary field there is only one for 0, whatever the bit says. -/
def withX (curve : Domain) (x bit : Nat) : M (Option Point) := do
  if let some own := curve.withX x bit then return some own
  let .prime p := curve.field | refuse invalidCompressedPoint none
  refuse (if curve.right x = 0 && Crypto.Number.jacobi x p = 1 then invalidCompressionBit else invalidCompressedPoint) none

/-- The point that octets are (SEC 1, 2.3.4), which can have the hybrid form too, and whether it is one of the curve. -/
def pointIn (curve : Domain) (bytes : ByteArray) : M (Option (Point × Bool)) := do
  let some first := bytes[0]? | refuse tooSmall none
  let (form, bit) := (first.toNat / 2 * 2, first.toNat % 2)
  if form ∉ [0, 2, 4, 6] || (bit = 1 && (form = 0 || form = 4)) then return ← refuse invalidEncoding none
  if form = 0 then return ← if bytes.size = 1 then pure (some (.infinity, true)) else refuse invalidEncoding none
  let size := curve.field.bytes
  if bytes.size ≠ (if form = 2 then 1 + size else 1 + 2 * size) then return ← refuse invalidEncoding none
  let some x := curve.field.decode (bytes.extract 1 (1 + size)) | refuse invalidEncoding none
  if form = 2 then return (← withX curve x bit).map (·, true)
  let some y := curve.field.decode (bytes.extract (1 + size) (1 + 2 * size)) | refuse invalidEncoding none
  if form = 6 && curve.bitOf x y ≠ bit then return ← refuse invalidEncoding none
  if curve.isOn (.affine x y) then return some (.affine x y, true) else refuse notOnCurve (some (.affine x y, false))

/-- `EC_POINT_oct2point(3)`. Coordinates that are on no point of the curve are refused, and stay all the same. -/
def readPoint (group p from_ : Ptr) (n : UInt64) (_context : Ptr) : M Int32 := do
  let some (curve, _) ← pointsOn group [p] | return 0
  let some (own, isRight) ← pointIn curve (← readBytes from_ n.toNat) | return 0
  setItem p (.point (← curveAt group) own)
  return Numbers.ofBool isRight

/-! ## Signatures: [`ec_asn1.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/ec/ec_asn1.c) -/

def signatureAt (p : Ptr) : M (Ptr × Ptr) := do match ← itemAt p with
  | .signature r s => return (r, s)
  | _ => undefined "a signature that is none"
/-- `ECDSA_SIG_new(3)`, `ECDSA_SIG_free(3)`, `ECDSA_SIG_get0(3)`, `ECDSA_SIG_set0(3)` -/
def newSignature : M Ptr := newItem (.signature .null .null)
def freeSignature (p : Ptr) : M Unit := do
  if p == .null then return
  let (r, s) ← signatureAt p
  Numbers.free r
  Numbers.free s
  freeItem p
def numbersOf (p r s : Ptr) : M Unit := do
  let (one, other) ← signatureAt p
  if r != .null then store r one
  if s != .null then store s other
def setNumbers (p r s : Ptr) : M Int32 := do
  if r == .null || s == .null then return 0
  let (one, other) ← signatureAt p
  Numbers.free one
  Numbers.free other
  setItem p (.signature r s)
  return 1

end NodeHost.Openssl.Curves
