import Crypto.Curve.Ecdh
import Crypto.Curve.Encoding
import Crypto.Curve.Nist
import Crypto.Curve.X448
import Crypto.Lattice.MlKem
import Net.Gen.Registries.Tls
import Net.Gen.Tls.Tls13
import Net.Tls.Grease

/-!
# How the two sides of TLS agree on a secret

The key shares of RFC 9846, 4.3.8, and what comes out of them (RFC 9846, 7.4): finite fields, elliptic curves, X25519, ML-KEM,
and the pairs of RFC 10024. What a side keeps of a share is its secret, which is an argument here: no function asks for a random
number.
-/

namespace Net.Tls13

open Crypto Crypto.Curves

/-- What a group is made of. In a pair the share of each side is that of both parts, one behind the other, and so is the
secret. -/
inductive Part where
  /-- A group over a finite field: the numbers below the prime `p`, and the one whose powers are taken (RFC 7919, A). -/
  | field (p g : Nat)
  | curve (own : Curve)
  | x25519
  | x448
  | mlKem (own : MlKem.Params)

/-- The parts of a group in the order of its bytes. X25519MLKEM768 has ML-KEM first: "the order of shares in the concatenation
has been […] reversed. This is due to historical reasons" (RFC 10024, 4.1); the pairs with secp256r1 and secp384r1 have the
curve first. -/
def partsOf (group : Tls.NamedGroup) : List Part :=
  match group with
  | .x25519 => [.x25519]
  | .x448 => [.x448]
  | .secp256r1 => [.curve P256]
  | .secp384r1 => [.curve P384]
  | .secp521r1 => [.curve P521]
  | .X25519MLKEM768 => [.mlKem MlKem.mlKem768, .x25519]
  | .SecP256r1MLKEM768 => [.curve P256, .mlKem MlKem.mlKem768]
  | .SecP384r1MLKEM1024 => [.curve P384, .mlKem MlKem.mlKem1024]
  | _ => (finiteFields.find? (·.2.1 = group.value)).elim [] fun (_, _, g, p) => [.field p g]

/-- Whether a group can be used here. -/
def isGroup (group : Tls.NamedGroup) : Bool :=
  !(partsOf group).isEmpty

/-- How many bytes of a share are for a part: a number of a finite field is "padded to the left with zeros to the size of p in
bytes" (RFC 9846, 4.3.8.1); "For P-256, this means that each of X and Y use 32 octets, padded on the left by zeros if necessary.
For P-384, they take 48 octets each. For P-521, they take 66 octets each", with the byte 4 before them (RFC 9846, 4.3.8.2); "32
bytes for X25519 and 56 bytes for X448"; of ML-KEM the encapsulation key from the client, and the ciphertext from the server
(RFC 10024, 4.1 and 4.2). [RFC 10024: 4.1/2, 8, 11; 4.2/2, 4, 6] -/
def Part.size (isFromClient : Bool) : Part → Nat
  | .field p _ => (p.log2 + 8) / 8
  | .curve own => 1 + 2 * own.fieldSize
  | .x25519 => 32
  | .x448 => 56
  | .mlKem own => if isFromClient then 384 * own.k + 32 else own.ciphertextSize

/-- How many random bytes a side needs for a part: for a finite field as many as its prime has, for a curve a number from 1 to n
- 1, for X25519 32 bytes and for X448 56, for ML-KEM the seeds d and z of a key pair on the client's side, and the message m on
  the server's (FIPS 203, 7.1 and 7.2). -/
def Part.randomSize (isFromClient : Bool) : Part → Nat
  | .field p _ => (p.log2 + 8) / 8
  | .curve own => own.fieldSize
  | .x25519 => 32
  | .x448 => 56
  | .mlKem _ => if isFromClient then 64 else 32

/-- How many random bytes a share of a group needs. "The key_exchange values for each KeyShareEntry MUST be generated
independently", and "Clients and Servers MUST NOT reuse a key share for multiple connections" (RFC 9846, 4.3.8): whoever gives
them gives new ones. -/
def randomSize (isFromClient : Bool) (group : Tls.NamedGroup) : Nat :=
  ((partsOf group).map (·.randomSize isFromClient)).sum

/-- The private key of a curve in random bytes: as many of their last bits as the order of the group has, for of P-521 the 66
bytes have seven more. A number that is 0 or not below the order is no key, and others have to be tried (see FIPS 186-5, A.2.2). -/
def scalarOf (own : Curve) (random : Bytes) : Nat :=
  toNatBE random % 2 ^ (own.n.log2 + 1)

/-- Whether random bytes are good for a share of a group: for each curve in it a number from 1 to n - 1. Whoever gives the bytes can
ask that, and give others. -/
def hasScalar (group : Tls.NamedGroup) (random : Bytes) (isFromClient : Bool := false) : Bool :=
  go (partsOf group) random
where
  go : List Part → Bytes → Bool
    | [], left => left.size = 0
    | part :: more, left =>
      let size := part.randomSize isFromClient
      size ≤ left.size && go more (left.extract size left.size) && match part with
        | .curve own => 0 < scalarOf own (left.extract 0 size) && scalarOf own (left.extract 0 size) < own.n
        | _ => true

/-- What a client sends for a part and what it keeps. [RFC 10024: 4.1/7, 10] -/
def Part.offer (random : Bytes) : Part → Option Bytes
  -- "the Diffie-Hellman public value (Y = g^X mod p) for the specified group […] encoded as a big-endian integer" (RFC 9846,
  -- 4.3.8.1)
  | .field p g => some (ofNatBE ((p.log2 + 8) / 8) (Nat.powMod g (toNatBE random) p))
  | .curve own => (own.publicKey (scalarOf own random)).map (·.encode false)
  | .x25519 => X25519.derive random X25519.basePoint
  | .x448 => X448.derive random X448.basePoint
  | .mlKem own => (MlKem.keyGen own (random.extract 0 32) (random.extract 32 64)).map (·.1)

/-- A share is one of a point on its curve: "peers MUST validate each other's public value Q by ensuring that the point is a
valid point on the elliptic curve", which are three steps: "(1) verify that Q is not the point at infinity (O), (2) verify that
for Q = (x, y) both integers x and y are in the correct interval, and (3) ensure that (x, y) is a correct solution to the
elliptic curve equation" (RFC 9846, 4.3.8.2). Its first byte is 4: no other form is one of TLS 1.3 (RFC 9846, 4.3.8.2). [RFC 10024: 4.2/10] -/
def pointOf (own : Curve) (share : Bytes) : Option (Point own) := do
  guard (share.size = 1 + 2 * own.fieldSize)
  match ← Point.decode share with
  | .infinity => none
  | point => some point

/-- The secret of a part from what a side has kept and what the other one sent: for a curve "the x-coordinate of the ECDH shared
secret elliptic curve point represented as an octet string", whose "leading zeros […] MUST NOT be truncated"; for X25519 and
X448 the output "is used raw, with no processing", and "[i]mplementations MUST check whether the computed Diffie-Hellman shared
secret is the all-zero value and abort if so" (RFC 9846, 7.4.2); for ML-KEM what the client decapsulates (RFC 10024, 4.3).

Whatever is wrong with a share ends the handshake with `illegal_parameter`. The length of a ciphertext is looked at before (`agree`). "If ML-KEM decapsulation fails for any other reason, the connection MUST be aborted
with an internal_error alert" (RFC 10024, 4.2): that is for a key of our own that is none, for a ciphertext that nobody has made gives a
secret that the other side hasn't, and no error. [RFC 10024: 4.2/10; 4.3/4, 7, 9] -/
def Part.agree (random share : Bytes) : Part → Except Tls.AlertDescription Bytes
  -- "Peers MUST validate each other's public key Y by ensuring that 1 < Y < p-1" (RFC 9846, 4.3.8.1), and the secret is
  -- "left-padded with zeros up to the size of the prime" (RFC 9846, 7.4.1).
  | .field p _ =>
    let theirs := toNatBE share
    of (if 1 < theirs && theirs < p - 1 then some (ofNatBE ((p.log2 + 8) / 8) (Nat.powMod theirs (toNatBE random) p)) else none)
  | .curve own => of do Ecdh.derive own (scalarOf own random) (← pointOf own share)
  | .x25519 => of ((X25519.derive random share).filter fun secret => !X25519.isAllZero secret)
  | .x448 => of ((X448.derive random share).filter fun secret => !X25519.isAllZero secret)
  | .mlKem own =>
    match (MlKem.keyGen own (random.extract 0 32) (random.extract 32 64)).bind fun (_, private_) => MlKem.decaps own private_ share with
      | some secret => .ok secret
      | none => .error .internal_error
where
  of (secret : Option Bytes) : Except Tls.AlertDescription Bytes := secret.elim (.error .illegal_parameter) .ok

/-- What a server sends for a part of a client's share, and the secret. A client needs it only to play the other side in tests;
of ML-KEM "the server MUST perform the encapsulation key check described in Section 7.2 of [NIST-FIPS-203]", which `encaps` does
(RFC 10024, 4.2). -/
def Part.respond (random share : Bytes) : Part → Option (Bytes × Bytes)
  | .mlKem own => (MlKem.encaps own share random).map fun (secret, ciphertext) => (ciphertext, secret)
  | part => do return (← part.offer random, ← (part.agree random share).toOption)

/-- Bytes cut into pieces of these sizes, when they have just as many. -/
def cut : List Nat → Bytes → Option (List Bytes)
  | [], own => if own.size = 0 then some [] else none
  | size :: more, own => if own.size < size then none
    else (cut more (own.extract size own.size)).map (own.extract 0 size :: ·)

/-- All pieces one behind the other. -/
def together (pieces : List Bytes) : Bytes :=
  pieces.foldl (· ++ ·) .empty

/-- The key share of a client for a group (RFC 9846, 4.3.8; RFC 10024, 4.1), from `randomSize` random bytes, which are also what
it has to keep. `none` for another number of bytes, and when they are no number for the curve: then others have to be tried. For a
group of nobody "the "key_exchange" field MAY be any value" (RFC 8701, 3.1), which is one byte 0 here, as in Chromium. [RFC 10024: 4.1/1, 6, 9] -/
def offer (group : Tls.NamedGroup) (random : Bytes) : Option KeyShareEntry := do
  if Tls.isGrease group.value then return { group, key_exchange := ⟨#[0]⟩ }
  let parts := partsOf group
  guard (!parts.isEmpty)
  let pieces ← cut (parts.map (·.randomSize true)) random
  let shares ← (parts.zip pieces).mapM fun (part, own) => part.offer own
  return { group, key_exchange := together shares }

/-- The shared secret of a client from what it kept and the server's share (RFC 9846, 7.4; RFC 10024, 4.3). For a share that is too
long or too short, or that is no point, "abort with an illegal_parameter alert" (RFC 10024, 4.2); what else can fail is in `Part.agree`, and
what the client kept is of its own making. [RFC 10024: 4.2/1, 3, 5; 4.3/1 to 3, 5, 6, 8] -/
def agree (group : Tls.NamedGroup) (random share : Bytes) : Except Tls.AlertDescription Bytes := do
  let parts := partsOf group
  if parts.isEmpty then throw .internal_error
  let some own := cut (parts.map (·.randomSize true)) random | throw .internal_error
  let some theirs := cut (parts.map (·.size false)) share | throw .illegal_parameter
  return together (← ((parts.zip own).zip theirs).mapM fun ((part, own), theirs) => part.agree own theirs)

/-- The server's side: its share for a client's, and the secret. -/
def respond (group : Tls.NamedGroup) (random share : Bytes) : Option (KeyShareEntry × Bytes) := do
  let parts := partsOf group
  guard (!parts.isEmpty)
  let own ← cut (parts.map (·.randomSize false)) random
  let theirs ← cut (parts.map (·.size true)) share
  let both ← ((parts.zip own).zip theirs).mapM fun ((part, own), theirs) => part.respond own theirs
  return ({ group, key_exchange := together (both.map (·.1)) }, together (both.map (·.2)))

end Net.Tls13
