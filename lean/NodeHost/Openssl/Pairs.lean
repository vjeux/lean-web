import Crypto.Der.Write
import NodeHost.Openssl.Curves

/-!
# Two numbers, as DSA, ECDSA and SM2 write a signature

A `Dss-Sig-Value` and an `ECDSA-Sig-Value` are a SEQUENCE of two INTEGERs (RFC 3279, 2.2.2 and 2.2.3), by the distinguished encoding rules (X.690, 8.3, 8.9 and 10.1). `i2d_ECDSA_SIG` and `d2i_ECDSA_SIG` say where they go and where they stop
(d2i_X509(3), [`crypto/ec/ec_asn1.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/ec/ec_asn1.c), and for what is refused
[`crypto/asn1_dsa.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/asn1_dsa.c)).
-/

namespace NodeHost.Openssl.Pairs

open Node.Cpp

/-- A number that isn't below zero, as an INTEGER. -/
def integer (n : Nat) : ByteArray :=
  let bytes := Crypto.ofNatBE (Crypto.Number.len n / 8 + 1) n
  Crypto.Der.tlv 0x02 bytes

def write (r s : Nat) : ByteArray := Crypto.Der.sequence [integer r, integer s]

/-- What stands behind an identifier from a place on, and where it ends: a length of one byte, or of the one or two that follow it, and no other. -/
def contents? (identifier : UInt8) (bytes : ByteArray) (i : Nat) : Option (Nat × Nat) := do
  if (← bytes[i]?) != identifier then none
  let first := (← bytes[i + 1]?).toNat
  let (from_, size) ← if first < 0x80 then some (i + 2, first)
    else if first = 0x81 then some (i + 3, (← bytes[i + 2]?).toNat)
    else if first = 0x82 then some (i + 4, (← bytes[i + 2]?).toNat * 256 + (← bytes[i + 3]?).toNat)
    else none
  if from_ + size ≤ bytes.size then some (from_, from_ + size) else none

/-- An INTEGER that isn't below zero and has no byte too many. -/
def integer? (bytes : ByteArray) (i : Nat) : Option (Nat × Nat) := do
  let (from_, to_) ← contents? 0x02 bytes i
  let own := bytes.extract from_ to_
  let first ← own[0]?
  if first ≥ 0x80 || (first = 0 && (own[1]?).any (· < 0x80)) then none else some (Crypto.toNatBE own, to_)

/-- Both numbers, and how many bytes they have taken. -/
def read? (bytes : ByteArray) : Option (Nat × Nat × Nat) := do
  let (from_, to_) ← contents? 0x30 bytes 0
  let (r, i) ← integer? bytes from_
  let (s, i) ← integer? bytes i
  if i = to_ then some (r, s, to_) else none

#guard write 1 255 == ⟨#[0x30, 7, 2, 1, 1, 2, 2, 0, 255]⟩
#guard read? (write 0 (2 ^ 1030) ++ ⟨#[5]⟩) = some (0, 2 ^ 1030, 138)
#guard read? ⟨#[0x30, 8, 2, 2, 0, 1, 2, 2, 0, 255]⟩ = none

/-- `i2d_ECDSA_SIG(3)`: how many bytes, and with a place they go there, which is moved behind them; a place that is null gets memory of its own. -/
def toDer (own to_ : Ptr) : M Int32 := do
  let (r, s) ← Curves.signatureAt own
  if r == .null || s == .null then undefined "a signature without its numbers"
  let (r, s) := (← Numbers.at_ r, ← Numbers.at_ s)
  if r.isNegative || s.isNegative then return -1
  let bytes := write r.magnitude s.magnitude
  if to_ != .null then
    let place ← load Ptr to_
    if place == .null then
      let place ← newMemory (UInt64.ofNat bytes.size)
      if place == .null then return -1
      putBytes place bytes
      store to_ place
    else
      putBytes place bytes
      store to_ (place +ₚ bytes.size)
  return Int32.ofNat bytes.size

/-- `d2i_ECDSA_SIG(3)`: reads from the front, moves the place behind what it has read, and gives the numbers to a signature that is there already, or to a new one. -/
def ofDer (to_ from_ : Ptr) (n : Int64) : M Ptr := do
  if n < 0 then return .null
  let place ← load Ptr from_
  let own ← if to_ == .null then pure .null else load Ptr to_
  let some (r, s, size) := read? (← readBytes place n.toNatClampNeg) | return .null
  let own ← if own == .null then Curves.newSignature else pure own
  let (before, after) ← Curves.signatureAt own
  let (before, after) := (← if before == .null then Numbers.new else pure before, ← if after == .null then Numbers.new else pure after)
  setItem own (.signature before after)
  let _ ← Numbers.put before r false
  let _ ← Numbers.put after s false
  store from_ (place +ₚ size)
  if to_ != .null then store to_ own
  return own

end NodeHost.Openssl.Pairs
