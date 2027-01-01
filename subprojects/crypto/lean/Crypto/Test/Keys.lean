import Crypto.Lattice.Bits
import Crypto.Lattice.MlDsa
import Crypto.Pkix.Agreement
import Crypto.Pkix.Passwords

/-!
# Keys in their formats, made for one rule each

What is right, and beside it the same with one thing changed. The suites have real keys of every kind; these cases are the rules that none of them breaks. The compiled program says whether they hold (`Crypto.Test.Held`).
-/

namespace Crypto.Test.Keys

open Crypto.Asn1 Crypto.Ber Crypto.Pkix

def refuses {α : Type} (own : Result α) : Bool := !own.toBool

/-- The DER of an element: a tag and contents of fewer than 128 octets. -/
def element (tag : UInt8) (own : ByteArray) : ByteArray := ⟨#[tag, UInt8.ofNat own.size]⟩ ++ own
def sequence (all : List ByteArray) : ByteArray := element 0x30 (all.foldl (· ++ ·) .empty)

def seed : ByteArray := ofNatBE 32 (2 ^ 200 + 7)
/-- The algorithm Ed25519. -/
def ed25519 : ByteArray := sequence [element 6 ⟨#[43, 101, 112]⟩]
def half : Thunk ByteArray := .mk fun _ => (Ed25519.publicKey seed).getD .empty

/-- A PrivateKeyInfo of Ed25519 with this version, this algorithm, and what comes behind the key. -/
def info (version : UInt8) (algorithm : ByteArray := ed25519) (key : ByteArray := element 4 seed) (rest : List ByteArray := []) : ByteArray :=
  sequence ([element 2 ⟨#[version]⟩, algorithm, element 4 key] ++ rest)

/-- spec 063 FR9: versions, attributes and public keys of PKCS #8 (RFC 5958, 2; RFC 8410, 7 and A). -/
def private_key_info_cases (_ : Unit) : Bool :=
  let half' := element 0x81 (ByteArray.empty.push 0 ++ half.get)
  let attributes := element 0xa0 (sequence [element 6 ⟨#[43, 1]⟩, element 0x31 (element 5 .empty)])
  (privateKeyOfInfo (info 0)).toBool && (privateKeyOfInfo (info 1)).toBool && refuses (privateKeyOfInfo (info 2)) &&
  -- A public key is for the second version alone, and has to be the one of the private key.
  (privateKeyOfInfo (info 1 (rest := [half']))).toBool && refuses (privateKeyOfInfo (info 0 (rest := [half']))) && refuses (privateKeyOfInfo (info 1 (rest := [element 0x81 (ByteArray.empty.push 0 ++ seed)]))) &&
  -- Attributes stand before it, in both versions, and are written back.
  (privateKeyOfInfo (info 0 (rest := [attributes]))).toBool && (privateKeyOfInfo (info 1 (rest := [attributes, half']))).toBool &&
  -- What stands behind it is an addition that nobody knows, for the type ends with `...`: no attributes of ours.
  ((privateKeyInfoOf (info 1 (rest := [half', attributes]))).toOption.map fun own => (own.attributes.length, own.publicKey.isSome)) == some (0, true) &&
  (do (← privateKeyInfoOf (info 1 (rest := [attributes, half']))).write : Result ByteArray).toOption == some (info 1 (rest := [attributes, half'])) &&
  -- The key has 32 octets inside of an OCTET STRING of its own, and the algorithm no parameters, not even NULL.
  refuses (privateKeyOfInfo (info 0 (key := seed))) && refuses (privateKeyOfInfo (info 0 (key := element 4 (seed.extract 0 31)))) && refuses (privateKeyOfInfo (info 0 (algorithm := sequence [element 6 ⟨#[43, 101, 112]⟩, element 5 .empty]))) &&
  -- Octets behind the key, and an algorithm that nobody has.
  refuses (privateKeyOfInfo (info 0 ++ ⟨#[0]⟩)) && refuses (privateKeyOfInfo (info 0 (algorithm := sequence [element 6 ⟨#[43, 101, 99]⟩])))

/-- RSAPrivateKey with these numbers, and with more primes where some are there, each with its exponent and its coefficient. -/
def rsa (version : Nat) (numbers : List Nat) (others : List (List Nat) := []) : ByteArray :=
  let number (n : Nat) : ByteArray := element 2 (ofNatBE (Nat.log2 n / 8 + 1 + if n.log2 % 8 = 7 then 1 else 0) n)
  sequence ((version :: numbers).map number ++ if others.isEmpty then [] else [sequence (others.map fun one => sequence (one.map number))])

/-- spec 063 FR9, FR15: the numbers of a private RSA key in DER, each of which has to be the one of the others (RFC 8017, 3.2 and A.1.2). They are n, e, d, p, q, dP, dQ and qInv. -/
def rsa_private_key_cases (_ : Unit) : Bool :=
  let takes (own : ByteArray) : Bool := (rsaPrivateKeyOf .any own).toBool
  let right := [187, 7, 23, 11, 17, 3, 7, 2]
  let other := [5, 3, 3]
  takes (rsa 0 right) && (List.range 8).all (fun i => !takes (rsa 0 (right.modify i (· + 2)))) && (List.range 8).all (fun i => !takes (rsa 0 (right.modify i fun _ => 0))) &&
    -- With e = 1 each exponent undoes it, and still no key has that; and d has to be below the modulus.
    !takes (rsa 0 [187, 1, 1, 11, 17, 1, 1, 2]) && !takes (rsa 0 [187, 7, 23 + 80 * 3, 11, 17, 3, 7, 2]) && takes (rsa 0 [187, 7, 23 + 80, 11, 17, 3, 7, 2]) &&
    -- A third prime comes with version 1, and only then.
    takes (rsa 1 (right.set 0 935) [other]) && !takes (rsa 0 (right.set 0 935) [other]) && !takes (rsa 1 right) && (List.range 3).all (fun i => !takes (rsa 1 (right.set 0 935) [other.modify i (· + 2)]))

/-- A private number on P-256 with its curve. -/
def number (d : Nat) (size : Nat := 32) : EcPrivateKey := { octets := ofNatBE size d }
def p256 : EcParameters := .named [1, 2, 840, 10045, 3, 1, 7]
def order : Nat := 0xffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551

/-- spec 063 FR9, FR19: ECPrivateKey with and without its parameters, its range and its length, and a curve that is written out (RFC 5915, 3; SEC 1, C.2 and C.4). -/
def ec_private_key_cases (_ : Unit) : Bool :=
  let key (d : Nat) (size : Nat := 32) : PrivateKey := .ec .any p256 (number d size)
  let domain := p256.domain?
  (key 1).publicKey?.isSome && (key (order - 1)).publicKey?.isSome && (key 0).publicKey?.isNone && (key order).publicKey?.isNone && (key 1 31).publicKey?.isNone && (key 1 33).publicKey?.isNone &&
  -- RFC 5915's own form always has the curve and the public key, and is read back; in PKCS #8 the curve stands beside it.
  (match (key 5).toOwnFormat with
    | .ok block => block.label == "EC PRIVATE KEY" && ((ecPrivateKeyOf block.octets).toOption.map fun own => (own.parameters == some p256, own.publicKey.isSome)) == some (true, true) && (ecPrivateKeyAlone block.octets).toBool
    | .error _ => false) &&
  (match (key 5).info with
    | .ok own => own.algorithm.algorithm == idEcPublicKey && own.algorithm.parameters.isSome && ((ecPrivateKeyOf own.key).toOption.map (·.parameters.isNone)) == some true && refuses (ecPrivateKeyAlone own.key)
    | .error _ => false) &&
  -- Parameters that are not the same in both places.
  (match writeEcPrivateKey { number 5 with parameters := some p256 }, writeEcPrivateKey { number 5 with parameters := some (.named [1, 3, 132, 0, 34]) }, writeEcParameters p256 with
    | .ok same, .ok other, .ok parameters =>
      let at_ (key : ByteArray) : Result PrivateKey := (({ algorithm := { algorithm := idEcPublicKey, parameters := some parameters }, key } : PrivateKeyInfo).key?).getD (.error ⟨"", ""⟩)
      (at_ same).toBool && refuses (at_ other)
    | _, _, _ => false) &&
  -- The same curve by its name and written out agree; without its cofactor a public key gives no secret.
  (match domain with
    | none => false
    | some domain =>
      let written (hasCofactor : Bool) : EcParameters := .written domain hasCofactor
      let point := (domain.publicKey 7).map (domain.encode .uncompressed ·)
      point.any fun point => (agree? (key 5) (.ec .any (written true) point)).isSome && agree? (key 5) (.ec .any (written true) point) == agree? (key 5) (.ec .any p256 point) && (agree? (key 5) (.ec .any (written false) point)).isNone &&
        (agree? (key 5) (.ec .mqv p256 point)).isNone && (agree? (.ec .dh p256 (number 5)) (.ec .any p256 point)).isSome &&
        ((writeEcParameters (written true) >>= (ecParametersOf ·)).toOption == some (written true)))

/-- spec 063 FR9, FR19: every curve that has a name here, written out with and without its cofactor and read again (SEC 1, C.2; RFC 3279, 2.3.5). -/
def curves_written_out (_ : Unit) : Bool :=
  namedCurves.length = 80 && namedCurves.all fun (_, domain) => [true, false].all fun hasCofactor => (writeEcParameters (.written domain hasCofactor) >>= (ecParametersOf ·)).toOption == some (.written domain hasCofactor)

/-- A group of 23 with its subgroup of order 11, which 2 generates. -/
def small (p : Nat := 23) : DhParameters := { p, g := 2, q := 11 }

/-- spec 063 FR19: two keys of Diffie-Hellman have the same secret both ways, and a key outside of the group gives none (SP 800-56A, 5.6.2.3.1 and 5.7.1.1). -/
def groups_cases (_ : Unit) : Bool :=
  let half (x : Nat) : PublicKey := ((PrivateKey.dh small x).publicKey?).getD (.dh small 0)
  (List.range 11).all (fun x => (List.range 11).all fun y =>
    let (own, other) := (agree? (.dh small x) (half y), agree? (.dh small y) (half x))
    -- x y is no multiple of 11 but where one of them is 0: then the secret is 1, which is none.
    own == other && own.isSome == (x * y % 11 != 0)) &&
  -- 5 is no square modulo 23, and so not in the group; 0, 1, 22 and 23 are out of the range.
  [0, 1, 5, 22, 23, 25].all (fun y => (agree? (.dh small 3) (.dh small y)).isNone) && (agree? (.dh small 3) (.dh (small 47) 4)).isNone && agree? (.dh small 3) (.dh small 4) == some (ofNatBE 1 18)

/-- spec 063 FR9, FR19: PBES2 and PBMAC1 with their parameters written and read, and each of them that is not as it has to be (RFC 8018, A.2 to A.5 and B.2). -/
def password_cases (_ : Unit) : Bool :=
  let (password, salt) := ("password".toUTF8, ofNatBE 8 0x0102030405060708)
  let parameters (prf : List Nat := [1, 2, 840, 113549, 2, 9]) (length : Option Nat := none) (iterations : Nat := 3) (cipher : Cms.ContentCipher := .of (.of128 .aes 16) (zeros 16)) : Pbes2Parameters :=
    { derivation := .pbkdf2 { salt, iterations, length, prf }, cipher }
  let message := ofNatBE 20 (2 ^ 150 + 9)
  hmacs.all (fun (prf, _) => [none, some 16].all fun length =>
    let own := parameters prf length
    (own.identifier >>= (pbes2Of ·)).toOption == some own && ((own.encrypt password message).bind (own.decrypt password ·)) == some message) &&
  -- Every cipher (RFC 8018, B.2): RC2 needs a length of its key, and RC4 is none of them.
  (passwordCiphers.map (fun (one : List Nat × PasswordCipher) => let cipher := one.2; (Cms.ContentCipher.of cipher (zeros cipher.ivLength), (none : Option Nat))) ++ [(Cms.ContentCipher.des (zeros 8), none), (Cms.ContentCipher.rc2 40 (zeros 8), some 5), (Cms.ContentCipher.rc2 32 (zeros 8), some 16)]).all (fun (cipher, length) =>
    let own := parameters (length := length) (cipher := cipher)
    (own.identifier >>= (pbes2Of ·)).toOption == some own && ((own.encrypt password message).bind (own.decrypt password ·)) == some message) &&
  ((parameters (cipher := .rc2 40 (zeros 8))).encrypt password message).isNone && refuses ((parameters (length := some 16) (cipher := .rc4)).identifier >>= (pbes2Of ·)) &&
  -- A length that isn't the cipher's, no iteration, and a function that nobody has.
  ((parameters (length := some 24)).encrypt password message).isNone && ((parameters (iterations := 0)).encrypt password message).isNone && ((parameters (prf := [1, 2])).encrypt password message).isNone &&
  -- Another password gives another message or none.
  ((parameters).encrypt password message).all (fun own => (parameters).decrypt "passwore".toUTF8 own != some message) &&
  (match (parameters).identifier with
    | .ok own => refuses (pbes2Of { own with algorithm := idPbkdf2 }) && refuses (pbes2Of { own with parameters := none }) && refuses (pbkdf2Of own)
    | .error _ => false) &&
  refuses (hmacOf { algorithm := idHmacWithSha1 }) && (hmacOf { algorithm := idHmacWithSha1, parameters := some nullParameters }).toBool && refuses (hmacOf { algorithm := [1, 2], parameters := some nullParameters }) &&
  -- PBMAC1 says how long its key is.
  (match pbmac1Identifier { salt, iterations := 3, length := some 32, prf := idHmacWithSha1 } [1, 2, 840, 113549, 2, 9], pbmac1Identifier { salt, iterations := 3, prf := idHmacWithSha1 } [1, 2, 840, 113549, 2, 9] with
    | .ok own, .ok short =>
      (match pbmac1 own password message with
        | .ok code => code.size == 32 && pbmac1Verifies own password message code && !pbmac1Verifies own password salt code && !pbmac1Verifies own salt message code && !pbmac1Verifies own password message (code.extract 0 31)
        | .error _ => false) && refuses (pbmac1 short password message) && refuses (pbmac1 { own with algorithm := idPbes2 } password message)
    | _, _ => false) &&
  -- A private key under a password, and under another one.
  (match privateKeyOfInfo (info 0) with
    | .ok key => match key.encrypted (parameters) password with
      | .ok own => ((privateKeyOfEncrypted own password >>= (·.toDer)).toOption == some (info 0)) && refuses (privateKeyOfEncrypted own "passwore".toUTF8)
      | .error _ => false
    | .error _ => false)

/-- spec 063 FR7: bits and bytes as FIPS 203, 4.2.1 and FIPS 204, 7.1 write them: the text's own example is 11010001 for 139. -/
theorem bits_of_139 :
    Lattice.bitsToBytes [true, true, false, true, false, false, false, true] = ofNatBE 1 139 ∧ Lattice.bytesToBits (ofNatBE 2 0x8b01) = (Lattice.integerToBits 139 8) ++ Lattice.integerToBits 1 8 ∧
      Lattice.bitsToInteger [true, true, false, true, false, false, false, true] = 139 ∧ Lattice.bitsToBytes [true, true, true] = ofNatBE 1 7 := by decide +kernel

/-- spec 063 FR7: Montgomery's reduction at both ends of its range and around 0 (FIPS 204, Algorithm 49). -/
theorem montgomery_cases :
    ([0, 1, -1, 2 ^ 32, -2 ^ 32, 2 ^ 31 * 8380417 - 1, 1 - 2 ^ 31 * 8380417].map MlDsa.montgomeryReduce).map (fun r => (r * 2 ^ 32) % 8380417) =
      [0, 1, -1, 2 ^ 32, -2 ^ 32, 2 ^ 31 * 8380417 - 1, 1 - 2 ^ 31 * 8380417].map (· % (8380417 : Int)) := by decide +kernel

end Crypto.Test.Keys
