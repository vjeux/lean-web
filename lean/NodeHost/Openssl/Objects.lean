import Crypto.Ber.Contents
import Crypto.Der.Write
import NodeHost.Openssl.Basic

/-!
# OpenSSL's objects

`OBJ_nid2obj(3)`: what has an identifier of ASN.1 has a number in this library, and two names. An object that has a number is a constant here, by that number.
-/

namespace NodeHost.Openssl.Objects

open Node.Cpp (M Ptr undefined)

/-- The reason `OBJ_R_UNKNOWN_NID`. -/
def unknownNumber : Nat := 101

/-- What has a number; for another one there is an error. -/
def find (n : Int32) : M (Option Gen.Object) := do
  match if n < 0 then none else objectsByNumber[n.toNatClampNeg]? with
  | some own => return some own
  | none => raise ofObjects unknownNumber; return none

/-- `OBJ_nid2obj(3)` -/
def ofNumber (n : Int32) : M Ptr := do match ← find n with
  | some own => return constant object own.nid
  | none => return .null
/-- `OBJ_nid2sn(3)` -/
def shortName (n : Int32) : M Ptr := do match ← find n with
  | some own => textOf own.short
  | none => return .null
/-- `OBJ_nid2ln(3)` -/
def longName (n : Int32) : M Ptr := do match ← find n with
  | some own => textOf own.long
  | none => return .null
/-- `OBJ_sn2nid(3)`: 0 for a name that nothing has, without an error. -/
def ofShortName (name : Ptr) : M Int32 := return Int32.ofNat (numberOf (← C.pathAt name))

/-- The object that a pointer leads to. -/
def objectAt (p : Ptr) : M Gen.Object := match constant? object p with
  | some n => return (objectsByNumber[n]?).getD default
  | none => undefined "an object that is none"

/-- The octets of an identifier (X.690, 8.19). -/
def octetsOf (arcs : List Nat) : ByteArray := match arcs with
  | x :: y :: rest => rest.foldl (fun bytes arc => bytes ++ Crypto.Der.subidentifier arc) (Crypto.Der.subidentifier (40 * x + y))
  | _ => .empty

/-- The identifier of an object, with a number or without one. -/
def octetsAt (p : Ptr) : M ByteArray := do
  if (constant? object p).isSome then return octetsOf (← objectAt p).arcs
  match ← itemAt p with
  | .object own => return own
  | _ => undefined "an object that is none"

/-- `OBJ_obj2nid(3)` -/
def number (p : Ptr) : M Int32 := if p == .null || (constant? object p).isNone then return 0 else return Int32.ofNat (← objectAt p).nid

def comesBefore (a b : List UInt8) : Bool := a.length < b.length || (a.length == b.length && compare a b == .lt)
/-- The identifiers of all that have a number, the shorter ones first (`obj_objs` of [`crypto/objects/obj_dat.pl`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/objects/obj_dat.pl)). -/
-- Those whose identifier has no octets stand in front. Nobody finds them, and where the halves are depends on them.
def byIdentifier : Array (List UInt8 × Nat) :=
  let all : List (List UInt8 × Nat) := Gen.bareObjects.map (([], ·)) ++ (Gen.objects.filter (!·.arcs.isEmpty)).map fun own => ((octetsOf own.arcs).toList, own.nid)
  all.mergeSort (fun a b => comesBefore a.1 b.1 || (a.1 == b.1 && a.2 ≤ b.2)) |>.toArray
/-- The number of an identifier, found by halves: {iso(1) identified-organization(3)} has two. -/
def numberOfOctets? (own : List UInt8) : Option Nat := if own.isEmpty then none else go 64 0 byIdentifier.size
where
  go : Nat → (from_ to_ : Nat) → Option Nat
    | 0, _, _ => none
    | fuel + 1, from_, to_ =>
      if from_ ≥ to_ then none else
        let i := from_ + (to_ - from_) / 2
        let (one, n) := byIdentifier[i]!
        if one == own then some n else if comesBefore own one then go fuel from_ i else go fuel (i + 1) to_

/-- The object with an identifier: the library's own, or a new one that somebody has to free. -/
def ofOctets (own : ByteArray) : M Ptr := match numberOfOctets? own.toList with
  | some n => return constant object n
  | none => newItem (.object own)
/-- `ASN1_OBJECT_free(3)`: an object of the library's tables stays. -/
def free (p : Ptr) : M Unit := if (constant? object p).isSome then pure () else freeItem p

/-- `OBJ_length(3)` -/
def length (p : Ptr) : M UInt64 := do if p == .null then return 0 else return UInt64.ofNat (← octetsAt p).size

/-- `OBJ_obj2txt(3)`: how long the text is, and as much of it as there is room for. An object without an identifier has no text. -/
def text (to_ : Ptr) (size : Int32) (p : Ptr) (onlyNumbers : Int32) : M Int32 := do
  let whole ← if p == .null then pure "" else if (constant? object p).isSome then do
      let own ← objectAt p
      pure (if own.arcs.isEmpty then "" else if onlyNumbers == 0 then own.long else dotted own.arcs)
    else do
      let own ← octetsAt p
      -- One with more octets has no text here ([`crypto/objects/obj_dat.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/objects/obj_dat.c)).
      if 586 < own.size then return -1
      match Crypto.Ber.readArcs own.toList with
      | .ok arcs => pure (dotted arcs)
      | .error _ => undefined "an identifier that is none"
  if to_ != .null && size > 0 then C.putText to_ (.ofList (whole.toList.take (size.toNatClampNeg - 1)))
  return Int32.ofNat whole.length

end NodeHost.Openssl.Objects
