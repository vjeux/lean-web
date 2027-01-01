import Crypto.Hash.Blake2
import Crypto.Hash.TurboShake
import Crypto.Http.WebPush
import Crypto.Kdf.Argon2
import Crypto.Kdf.Scrypt
import Crypto.Mac.SipHash
import Crypto.Run.Request

/-! # More hash functions, codes and derivations, and the content coding of Web Push -/

namespace Crypto.Run

open Protocol (Json)
open Request

/-- A string of bits that a request has: `name`, and how many of its bits count in `name length`. -/
def bitString (r : Json) (name : String) : Except String Sha3.BitString := do
  if (r.field? name).isNone then return .ofBytes .empty
  let all ← bytes r name
  return ⟨all, (nat? r s!"{name} length").getD (8 * all.size)⟩

def strengthOf (r : Json) : Except String Sha3.Strength := do
  match ← nat r "strength" with
  | 128 => return .s128
  | 256 => return .s256
  | other => throw s!"no strength of {other} bits"

def cshake (r : Json) : Answer := do
  return value "output" (Sha3.cshake (← strengthOf r) (← bitString r "message") (← nat r "bits") (← bitString r "name") (← bitString r "customization"))

def kmac (r : Json) : Answer := do
  return value "mac" (Sha3.kmac (← strengthOf r) (← bitString r "key") (← bitString r "message") (← nat r "bits") (← bitString r "customization") (flag r "any length"))

/-- What NIST's test of cSHAKE gives that chains, after `rounds` thousand calls: the message of each call is how the output before begins, and its last 16 bits say how long the next output is and go into the customization. -/
def cshakeChain (r : Json) : Answer := do
  let strength ← strengthOf r
  let (least, most, step) := (← nat r "least", ← nat r "most", ← nat r "step")
  let mut output ← bytes r "message"
  let mut length := most / 8 * 8
  let mut customization := ByteArray.empty
  for _ in [0 : 1000 * (← nat r "rounds")] do
    let inner := (output ++ zeros (16 - output.size)).extract 0 16
    output := Sha3.cshake strength (.ofBytes inner) length (.ofBytes .empty) (.ofBytes customization)
    -- The last byte of an output that ends in it has its bits in the low places (see FIPS 202, B.1). The test moves them up, and reads the last 16 bits as a number.
    let part := length % 8
    let all := toNatBE (output.extract (output.size - 3) output.size)
    let last := if part = 0 then all % 2 ^ 16 else ((all / 256) * 2 ^ part + all % 2 ^ part) % 2 ^ 16
    length := least + last % (most - least + 1) / step * step
    customization := (inner ++ ofNatBE 2 last).data.foldl (fun (all : ByteArray) b => all.push (b % 26 + 65)) .empty
  return value "output" output

/-- The first `n` bytes of the pattern 00 01 … FA over and over, ptn(n) (RFC 9861, 5). -/
def pattern (n : Nat) : ByteArray := tabulate n fun i => (i % 251).toUInt8

/-- A message, or `pattern`: how many bytes of ptn(n) it is. -/
def patterned (r : Json) : Except String ByteArray :=
  match nat? r "pattern" with
  | some n => .ok (pattern n)
  | none => bytes r "message"

/-- The `last` bytes of an output, where a request asks for no more. -/
def lastOf (r : Json) (output : ByteArray) : ByteArray := output.extract (output.size - (nat? r "last").getD output.size) output.size

def turboShake (r : Json) : Answer := do
  let d := ((nat? r "domain").getD 0x1f).toUInt8
  return value? "output" ((TurboShake.turboShake (← strengthOf r) (← patterned r) (← nat r "size") d).map (lastOf r)) "no output, or no domain that there is"

def kangaroo (r : Json) : Answer := do
  let (strength, message, size) := (← strengthOf r, ← patterned r, ← nat r "size")
  let customization := (← bitString r "customization").bytes
  let key := (← bitString r "key").bytes
  let out := if (r.field? "key").isSome then TurboShake.hopMac strength key message customization size else TurboShake.kt strength message size customization
  return value? "output" (out.map (lastOf r)) "no output"

/-- BLAKE2b or BLAKE2s, with what else goes in. -/
def blake2 (r : Json) : Answer := do
  let own := fun (name : String) => do return (← bitString r name).bytes
  let p : Blake2.Parameters := { key := ← own "key", salt := ← own "salt", personalization := ← own "personalization" }
  let (size, message) := (← nat r "size", ← bytes r "message")
  let digest ← match ← string r "function" with
    | "BLAKE2b" => pure (Blake2.blake2b size message p)
    | "BLAKE2s" => pure (Blake2.blake2s size message p)
    | other => throw s!"no function `{other}`"
  return value? "digest" digest "a size that there is not"

def sipHash (r : Json) : Answer := do
  return value? "mac" (SipHash.mac (← nat r "c") (← nat r "d") (← bytes r "key") (← bytes r "message") (flag r "long")) "no key of 16 bytes"

def scrypt (r : Json) : Answer := do
  let out := Scrypt.derive (← bytes r "password") (← bytes r "salt") (← nat r "cost") (← nat r "block size") (← nat r "parallelism") (← nat r "size")
  return value? "key" out "parameters that there are not"

/-- Argon2d, Argon2i or Argon2id. -/
def kindOf (r : Json) : Except String Argon2.Kind := do
  match ← string r "kind" with
  | "d" => return .d
  | "i" => return .i
  | "id" => return .id
  | other => throw s!"no kind `{other}`"

def argon2 (r : Json) : Answer := do
  let kind ← kindOf r
  let p : Argon2.Parameters := {
    kind, lanes := ← nat r "lanes", memory := ← nat r "memory", passes := ← nat r "passes", tagLength := ← nat r "size",
    secret := (← bitString r "secret").bytes, data := (← bitString r "data").bytes }
  return value? "tag" (Argon2.derive p (← bytes r "password") (← bytes r "salt")) "parameters that there are not"

/-- A body with the content coding `aes128gcm` (RFC 8188), read or written. -/
def contentCoding (r : Json) : Answer := do
  let (ikm, body) := (← bytes r "ikm", ← bytes r "body")
  if flag r "decode" then return value? "content" (Aes128Gcm.decode (fun _ => some ikm) body) "no body of this coding, or of another key"
  let h : Aes128Gcm.Header := ⟨← bytes r "salt", ← nat r "record size", (← bitString r "key id").bytes⟩
  let padding := ((r.field? "padding").bind Json.arr?).getD []
  return value? "body" (Aes128Gcm.encode h ikm body fun i => ((padding[i]?).bind Json.nat?).getD 0) "a header that there is not"

/-- A message of Web Push (RFC 8291), read by the user agent or written by an application server. -/
def webPush (r : Json) : Answer := do
  let (d, body, auth, ua) := (toNatBE (← bytes r "d"), ← bytes r "body", ← bytes r "authentication secret", ← bytes r "user agent")
  if flag r "decode" then return value? "content" (WebPush.decrypt ⟨d, ua, auth⟩ body) "no message for this key"
  return value? "body" (WebPush.encrypt d (← bytes r "salt") ua auth body ((nat? r "padding").getD 0) ((nat? r "record size").getD 4096)) "a record that is too small, or no keys"

end Crypto.Run
