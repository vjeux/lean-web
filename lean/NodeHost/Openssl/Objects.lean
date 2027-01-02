import NodeHost.Openssl.Basic

/-!
# OpenSSL's objects

`OBJ_nid2obj(3)`: what has an identifier of ASN.1 has a number in this library, and two names. An object that has a number is a constant here, by that number.
-/

namespace NodeHost.Openssl.Objects

open Node.Cpp (M Ptr missing)

/-- The reason `OBJ_R_UNKNOWN_NID`. -/
def unknownNumber : Nat := 101

/-- What has a number; for another one there is an error. -/
def find (n : Int32) : M (Option Gen.Object) := do
  match if n < 0 then none else objectsByNumber[n.toNatClampNeg]? with
  | some own => return some own
  | none => raise ofObjects unknownNumber; return none

/-- `OBJ_nid2obj()` -/
def ofNumber (n : Int32) : M Ptr := do match ← find n with
  | some own => return constant object own.nid
  | none => return .null
/-- `OBJ_nid2sn()` -/
def shortName (n : Int32) : M Ptr := do match ← find n with
  | some own => textOf own.short
  | none => return .null
/-- `OBJ_nid2ln()` -/
def longName (n : Int32) : M Ptr := do match ← find n with
  | some own => textOf own.long
  | none => return .null
/-- `OBJ_sn2nid()`: 0 for a name that nothing has, without an error. -/
def ofShortName (name : Ptr) : M Int32 := do return Int32.ofNat (((objectsByShort[← C.pathAt name]?).map (·.nid)).getD 0)

/-- The object that a pointer leads to. -/
def objectAt (p : Ptr) : M Gen.Object := match constant? object p with
  | some n => return (objectsByNumber[n]?).getD default
  | none => missing "an object of OpenSSL without a number"

/-- `OBJ_obj2nid()` -/
def number (p : Ptr) : M Int32 := if p == .null then return 0 else return Int32.ofNat (← objectAt p).nid

/-- The octets of an identifier (X.690, 8.19). -/
def octetsOf (arcs : List Nat) : ByteArray := match arcs with
  | x :: y :: rest => rest.foldl (fun bytes arc => bytes ++ Crypto.Der.subidentifier arc) (Crypto.Der.subidentifier (40 * x + y))
  | _ => .empty

/-- `OBJ_length()` -/
def length (p : Ptr) : M UInt64 := do return UInt64.ofNat (octetsOf (← objectAt p).arcs).size

/-- `OBJ_obj2txt()`: how long the text is, and as much of it as there is room for. An object without an identifier has no text. -/
def text (to_ : Ptr) (size : Int32) (p : Ptr) (onlyNumbers : Int32) : M Int32 := do
  let own ← if p == .null then pure default else objectAt p
  let whole := if own.arcs.isEmpty then "" else if onlyNumbers == 0 then own.long else dotted own.arcs
  if to_ != .null && size > 0 then C.putText to_ (.ofList (whole.toList.take (size.toNatClampNeg - 1)))
  return Int32.ofNat whole.length

end NodeHost.Openssl.Objects
