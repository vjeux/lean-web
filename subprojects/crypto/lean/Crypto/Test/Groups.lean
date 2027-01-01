import Crypto.Curve.Gen.Groups
import Crypto.Curve.Gen.OpenSsl
import Crypto.Kdf.Hkdf
import Crypto.Pkix.Agreement
import Crypto.Pkix.Formats
import Crypto.Test.Jose

/-!
# Diffie-Hellman in groups modulo a prime

The groups that texts give names to, PKCS #3, and the keys that it has in the formats of `Crypto.Pkix`.
-/

namespace Crypto.Test.Groups

open Crypto.Group Crypto.Pkix
open Crypto.Test.Jose (every)

/-- spec 063 FR19: each group of RFC 2409, RFC 3526 and RFC 7919 is the one of its formula, and its generator has the order (p - 1)/2; and the digits of both constants are right, by numbers that other texts take from them: the first 128 bits
behind the point of π are the first round constants of Blowfish, and those of e the key of an example for AES (see FIPS 197, B). Names are taken in any case. -/
def named_groups (_ : Unit) : Bool := every [
  printed.length = 13, printed.all (·.isRight), (printed.map (·.p)).eraseDups.length = 13, printed.all fun own => own.domain.isPublicKey own.g && !own.domain.isPublicKey (own.p - own.g),
  Constant.pi.floor? 64 == some 0x3243f6a8885a308d3, Constant.e.floor? 124 == some 0x2b7e151628aed2a6abf7158809cf4f3c, (Constant.pi.floor? 0, Constant.e.floor? 0) == (some 3, some 2),
  (List.range 40).all fun n => [Constant.pi, .e].all fun own => let (low, high) := own.bounds (n + 64); low < high && high - low < 2 ^ 16,
  (named? "MODP14").map (·.number) == some 14, (named? "ffdhe2048").map (·.number) == some 256, (named? "modp3").isNone]

/-- Parameters of PKCS #3 with a small prime, of which 5 generates all numbers. -/
def small (l : Option Nat := none) : Pkcs3 := { p := 23, g := 5, l }

/-- spec 063 FR19: PKCS #3, 6: an odd prime, a base from 1 to p - 1, and a length with 2^{l-1} ≤ p; and the length of the prime in octets. -/
def pkcs3_parameters : Bool := every [
  (small).canBeValid, (small (some 5)).canBeValid, !(small (some 6)).canBeValid, !({ p := 24, g := 5 } : Pkcs3).canBeValid, !({ p := 23, g := 0 } : Pkcs3).canBeValid, !({ p := 23, g := 23 } : Pkcs3).canBeValid,
  ({ p := 23, g := 22 } : Pkcs3).canBeValid, (small).size = 1, ({ p := 255, g := 2 } : Pkcs3).size = 1, ({ p := 257, g := 2 } : Pkcs3).size = 2, ({ p := 65537, g := 3 } : Pkcs3).size = 3]

#guard pkcs3_parameters

/-- spec 063 FR19: both phases of PKCS #3 (7 and 8): which private values there are with a length and without one, a public value and a secret with as many octets as the prime, the same secret on both sides, and none for a public value out of
the range, for one of another length, or where the secret is 1 or p - 1. -/
def pkcs3_phases : Bool :=
  let all := List.range 24
  let first (x : Nat) : Option Nat := ((small).publicValue x).map toNatBE
  let long : Pkcs3 := { p := 65537, g := 3 }
  every [
    all.filter (small).isPrivateValue == (List.range 21).map (· + 1), all.filter (small (some 4)).isPrivateValue == [8, 9, 10, 11, 12, 13, 14, 15],
    all.all fun x => first x == if 0 < x && x < 22 then some (5 ^ x % 23) else none,
    all.all fun x => all.all fun y => match first x, first y with
      | some a, some b => let (one, two) := ((small).secretKey x (ofNatBE 1 b), (small).secretKey y (ofNatBE 1 a)); let z := 5 ^ (x * y) % 23
        if [1, 22].contains a || [1, 22].contains b then one.isNone || two.isNone else one == two && one.isSome == (z != 1 && z != 22) && one.all (toNatBE · = z)
      | _, _ => true,
    [0, 1, 22, 23, 24].all fun y => ((small).secretKey 3 (ofNatBE 1 y)).isNone, ((small).secretKey 3 (ofNatBE 2 5)).isNone, ((small).secretKey 3 .empty).isNone,
    long.publicValue 1 == some ⟨#[0, 0, 3]⟩, long.secretKey 2 ⟨#[0, 0, 3]⟩ == some ⟨#[0, 0, 9]⟩, (long.publicValue 65536).isNone]

#guard pkcs3_phases

/-- A key as Node 26.15.1 writes it: `generateKeyPairSync("dh", { primeLength: 512, generator: 2 })`. -/
def written : ByteArray := ofNatBE 157 0x30819a305306092a864886f70d0103013046024100f963e419ef9d6b3ceb8b129eb3356567c8983f11182cee8c1704f51fbf433ec917da18d5282b42df765495831b3a9c9756566f53b852275a1cb757d8da02b177020102034300024029979941fef85f02953f32b3f345a3b1fc1455124fe83bdca8a9f0ed44179f13d3bd3dd3b2e1577a482ccaae7a36de8f4e776743ef868861f1668cc737de7d36

/-- spec 063 FR9, FR19: keys with PKCS #3's parameters are read and written in the formats of all others, with a length and without one; two of them make a secret when prime and base are the same, whatever their lengths; and none is made
with a key that has X9.42's parameters. -/
def pkcs3_keys (_ : Unit) : Bool :=
  let of (l : Option Nat := none) : Pkcs3 := { modp5.pkcs3 with l }
  let half (own : PrivateKey) : PublicKey := own.publicKey?.getD (.dhKeyAgreement (of) 0)
  let (a, b) := (PrivateKey.dhKeyAgreement (of) (2 ^ 199 + 1), PrivateKey.dhKeyAgreement (of (some 225)) (2 ^ 224 + 7))
  let secret := agree? a (half b)
  let back (own : PrivateKey) : Bool := match own.toDer >>= (privateKeyOfInfo ·), own with
    | .ok (.dhKeyAgreement p x), .dhKeyAgreement q y => p = q && x = y
    | _, _ => false
  let backPublic (own : PublicKey) : Bool := match own.toDer >>= (publicKeyOfInfo ·), own with
    | .ok (.dhKeyAgreement p x), .dhKeyAgreement q y => p = q && x = y
    | _, _ => false
  every [
    (match publicKeyOfInfo written with | .ok own@(.dhKeyAgreement p y) => p.g = 2 && Number.len p.p = 512 && p.l.isNone && Group.isInRange p.p y && own.toDer.toOption == some written | _ => false),
    back a, back b, backPublic (half a), backPublic (half b), secret.any (·.size = 192), secret == agree? b (half a),
    (agree? a (.dhKeyAgreement { (of) with g := 3 } 4)).isNone, (agree? a (.dhKeyAgreement ffdhe2048.pkcs3 4)).isNone, (agree? a (.dh { p := modp5.p, g := 2, q := modp5.domain.q } 4)).isNone,
    [0, 1, modp5.p - 1, modp5.p, modp5.p + 2].all fun y => (agree? a (.dhKeyAgreement (of) y)).isNone,
    (PrivateKey.dhKeyAgreement { p := 24, g := 2 } 5).publicKey?.isNone, (usesOf false (half a)).map (·.1) == some "RFC 3279, 2.3.3"]

/-- spec 063 FR19: the (Cofactor) Ephemeral Unified Model of SP 800-56A, 6.1.2.2, on a curve with the cofactor 1 and on one with the cofactor 4: both parties derive the same, a public key that is none gives nothing, and nothing comes out where
the derivation gives nothing. -/
def ephemeral_pairs (_ : Unit) : Bool :=
  ["prime256v1", "sect233k1"].all fun name => match Ec.OpenSsl.curves.lookup name with
    | none => false
    | some T => match T.publicKey 12345, T.publicKey 67890 with
      | some p, some q =>
        -- Each side gets the public key that the other one sends.
        let one := T.ephemeralUnified 12345 (fun own => if own == p then some q else none) (Hkdf.derive .sha256 · .empty .empty 32)
        every [one.isSome, one == T.ephemeralUnified 67890 (fun own => if own == q then some p else none) (Hkdf.derive .sha256 · .empty .empty 32),
          T.ephemeralUnified 12345 (fun _ => q) some == T.agree 12345 q (cofactor := true), (T.ephemeralUnified 12345 (fun _ => q) fun _ => none).isNone, (T.ephemeralUnified 12345 (fun _ => none) some).isNone,
          (T.ephemeralUnified 12345 (fun _ => some .infinity) some).isNone, (T.ephemeralUnified 12345 (fun _ => some (.affine 1 1)) some).isNone, (T.ephemeralUnified 0 (fun _ => q) some).isNone]
      | _, _ => false

/-- spec 063 FR8: octets from bits, of every length up to two octets and a bit: each bit at its place, and zeros behind the last one (see X.680, 23.6). -/
def octets_of_bits : Bool :=
  (List.range 18).all fun n => [0, 0x15a5a, 0x3ffff].all fun own =>
    let bits := Asn1.bitsOf n own
    Asn1.octetsOfBits bits == ofNatBE ((n + 7) / 8) (own % 2 ^ n * 2 ^ ((8 - n % 8) % 8)) && Number.ofBits bits = own % 2 ^ n

#guard octets_of_bits

end Crypto.Test.Groups
