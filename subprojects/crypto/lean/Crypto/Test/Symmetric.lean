import Crypto.Cipher.Cfb
import Crypto.Cipher.Gcm
import Crypto.Cipher.GcmSiv
import Crypto.Cipher.Registry
import Crypto.Cipher.TripleDesWrap
import Crypto.Cipher.Xts
import Crypto.Hash.Blake2
import Crypto.Hash.Cshake
import Crypto.Hash.Function
import Crypto.Mac.Hmac

/-!
# What the texts of ciphers, hash functions and codes say in a few numbers

The suites have the long examples; here is what no file has.
-/

namespace Crypto.Test.Symmetric

open Crypto

/-- spec 063 FR19: the two parameter blocks that BLAKE2, 2.8 shows: BLAKE2b with a digest of 64 bytes, a key of 32, a salt of bytes 55 and a personalization of bytes ee, and BLAKE2s with a digest of 32 bytes and nothing else. -/
theorem blake2_parameter_blocks :
    Blake2.parameterBlock 8 64 { key := zeros 32, salt := tabulate 16 fun _ => 0x55, personalization := tabulate 16 fun _ => 0xee } =
      ofNatBE 32 0x4020010100000000000000000000000000000000000000000000000000000000 ++
        ofNatBE 32 0x55555555555555555555555555555555eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee ∧
      Blake2.parameterBlock 4 32 {} = ofNatBE 32 0x2000010100000000000000000000000000000000000000000000000000000000 := by decide +kernel

/-- Whether SHAKE of a message of so many bits takes in the same blocks as RawSHAKE of that message with two bits 1 after it (FIPS 202, 6.3). -/
def hasBlocksOfRaw (rate : Nat) (m : ByteArray) (length : Nat) : Bool :=
  let j := Sha3.BitString.append ⟨m, length⟩ ⟨ofNatBE 1 0b11, 2⟩
  j.length == length + 2 && Sha3.pad rate m length .xof == Sha3.pad rate j.bytes j.length .raw

/-- They do for messages of a few bits and of whole bytes, where the two bits begin a byte, end one and stand in two. -/
theorem blocks_of_no_message : hasBlocksOfRaw 168 .empty 0 = true := by decide +kernel
theorem blocks_of_five_bits : hasBlocksOfRaw 136 (ofNatBE 1 0x2c) 5 = true := by decide +kernel
theorem blocks_of_six_bits : hasBlocksOfRaw 168 (ofNatBE 1 0x2c) 6 = true := by decide +kernel
theorem blocks_of_seven_bits : hasBlocksOfRaw 136 (ofNatBE 1 0x7f) 7 = true := by decide +kernel
theorem blocks_of_three_bytes : hasBlocksOfRaw 168 (ofNatBE 3 0x616263) 24 = true := by decide +kernel

/-- spec 063 FR1: with the same blocks, SHAKE is RawSHAKE of the message with two bits 1 after it, for an output of any length. -/
theorem raw_shakes {m : ByteArray} {length d : Nat} :
    let j := Sha3.BitString.append ⟨m, length⟩ ⟨ofNatBE 1 0b11, 2⟩
    (hasBlocksOfRaw 168 m length = true → Sha3.shake128 m d length = Sha3.rawShake 168 j.bytes d j.length) ∧
      (hasBlocksOfRaw 136 m length = true → Sha3.shake256 m d length = Sha3.rawShake 136 j.bytes d j.length) := by
  simp only [hasBlocksOfRaw, Bool.and_eq_true]
  exact ⟨fun h => by rw [Sha3.shake128, Sha3.rawShake, Sha3.keccak, Sha3.keccak, eq_of_beq h.2], fun h => by rw [Sha3.shake256, Sha3.rawShake, Sha3.keccak, Sha3.keccak, eq_of_beq h.2]⟩

/-- spec 063 FR2: the first and the last row for each of the two short tags (SP 800-38D, C), on both sides of their limits, and that a longer tag has none. -/
theorem short_tags :
    Gcm.isWithinRow 4 32 (2 ^ 22) ∧ ¬Gcm.isWithinRow 4 33 (2 ^ 22) ∧ Gcm.isWithinRow 4 1024 2048 ∧ ¬Gcm.isWithinRow 4 1025 1 ∧ ¬Gcm.isWithinRow 4 1024 2049 ∧
      Gcm.isWithinRow 8 (2 ^ 25) (2 ^ 17) ∧ ¬Gcm.isWithinRow 8 (2 ^ 25 + 1) 1 ∧ ¬Gcm.isWithinRow 8 (2 ^ 15) (2 ^ 32 + 1) ∧ Gcm.isWithinRow 12 (2 ^ 36) (2 ^ 40) := by decide

/-- spec 063 FR15: AES-GCM-SIV has keys of 16 and 32 bytes (RFC 8452, 4), and one of 24 only for who asks for it. -/
theorem siv_keys (nonce : ByteArray) :
    GcmSiv.deriveKeys (zeros 24) nonce = none ∧ GcmSiv.deriveKeys (zeros 8) nonce true = none ∧
      (GcmSiv.encrypt (zeros 24) (zeros 12) .empty .empty).isNone ∧ (GcmSiv.encrypt (zeros 24) (zeros 12) .empty .empty true).isSome := by
  refine ⟨rfl, rfl, by decide +kernel, by decide +kernel⟩

/-- spec 063 FR1: the three examples of HMAC with MD5 in the sample of RFC 2104. -/
theorem hmac_examples :
    hmac .md5 (tabulate 16 fun _ => 0x0b) "Hi There".toUTF8 = ofNatBE 16 0x9294727a3638bb1c13f48ef8158bfc9d ∧
      hmac .md5 "Jefe".toUTF8 "what do ya want for nothing?".toUTF8 = ofNatBE 16 0x750c783e6ab0b503eaa86e310a5db738 ∧
      hmac .md5 (tabulate 16 fun _ => 0xaa) (tabulate 50 fun _ => 0xdd) = ofNatBE 16 0x56be34521d144c88dbb8c733f0e8b3f6 := by decide +kernel

/-- A string of bits, the first one the most significant of the number. -/
def string (n length : Nat) : List Bool :=
  let unused := (8 - length % 8) % 8
  Bits.toList ⟨ofNatBE ((length + 7) / 8) (n * 2 ^ unused), unused⟩

/-- spec 063 FR2: the strings of bits that the texts of the modes write as examples (see SP 800-38A, 5.4; SP 800-38B, 5.1; SP 800-38C, 5.5; SP 800-38D, 6.1; SP 800-38F, 4.5): one behind another, two added, the last three bits and the first four, a shift in
each direction, a length, zeros, and numbers as strings and back. -/
theorem strings_of_bits :
    string 0b001 3 ++ string 0b10111 5 = string 0b00110111 8 ∧ Cfb.xorBits (string 0b10011 5) (string 0b10101 5) = string 0b00110 5 ∧
      (string 0b111011010 9).drop 6 = string 0b010 3 ∧ (string 0b111011010 9).take 4 = string 0b1110 4 ∧
      (string 0b1101110 7 ++ [false]).drop 1 = string 0b1011100 7 ∧ (false :: string 0b0110111 7).take 7 = string 0b0011011 7 ∧ (string 0b00010 5).length = 5 ∧
      Bits.ofList (List.replicate 8 false) = ⟨zeros 1, 0⟩ ∧ Bits.ofList (string 0b00101101 8) = ⟨ofNatBE 1 45, 0⟩ ∧ Bits.ofList (string 0b00100111 8) = ⟨ofNatBE 1 39, 0⟩ ∧
      toNatBE (Bits.ofList (string 0b00011010 8)).bytes = 26 ∧ Bits.ofList (string 0b1010011001011001 16) = ⟨ofNatBE 2 0xa659, 0⟩ := by decide +kernel

/-- spec 063 FR1: the padding of a message of whole bytes (FIPS 202, B.2, Table 6): one byte, two, and more, for the hash functions and for SHAKE. -/
theorem sha3_padding :
    let added := fun (suffix : Sha3.Suffix) (m : Nat) => (Sha3.pad 72 (tabulate m fun _ => 0x5a) (8 * m) suffix).extract m (Sha3.pad 72 (tabulate m fun _ => 0x5a) (8 * m) suffix).size
    added .hash 71 = ofNatBE 1 0x86 ∧ added .hash 70 = ofNatBE 2 0x0680 ∧ added .hash 67 = ofNatBE 5 0x0600000080 ∧
      added .xof 71 = ofNatBE 1 0x9f ∧ added .xof 70 = ofNatBE 2 0x1f80 ∧ added .xof 67 = ofNatBE 5 0x1f00000080 := by decide +kernel

def block (n : Nat) : Block := Block.read (ofNatBE 16 n) 0

/-- mulX_POLYVAL (RFC 8452, A): an element of POLYVAL's field times x, where x^128 is x^127 + x^126 + x^121 + 1 (3). -/
def timesX (b : Block) : Block :=
  let n := 2 * toNatLE b.bytes
  Block.read (ofNatLE 16 (if n < 2 ^ 128 then n else (n - 2 ^ 128) ^^^ (2 ^ 127 + 2 ^ 126 + 2 ^ 121 + 1))) 0

/-- spec 063 FR19: an element times x in both fields (RFC 8452, A), the second one with the last digit of erratum 5854. -/
theorem times_x :
    GcmSiv.mulX (block 0x01000000000000000000000000000000) = block 0x00800000000000000000000000000000 ∧ timesX (block 0x01000000000000000000000000000000) = block 0x02000000000000000000000000000000 ∧
      GcmSiv.mulX (block 0x9c98c04df9387ded828175a92ba652d8) = block 0x4e4c6026fc9c3ef6c140bad495d3296c ∧
      timesX (block 0x9c98c04df9387ded828175a92ba652d8) = block 0x3931819bf271fada0503eb52574ca572 := by decide +kernel

/-- spec 063 FR19: POLYVAL by GHASH and GHASH by POLYVAL, on the key and the two blocks of RFC 8452, A. -/
theorem polyval_by_ghash :
    let (h, x1, x2) := (block 0x25629347589242761d31f826ba4b757b, block 0x4f4f95668c83dfb6401762bb2d01a262, block 0xd1a24ddd2721d006bbe45f20d3c9f362)
    let reversed := x1.reverse.bytes ++ x2.reverse.bytes
    GcmSiv.polyval h (x1.bytes ++ x2.bytes) = block 0xf7a3b47b846119fae5b7866cf5e5b77e ∧ h.reverse = block 0x7b754bba26f8311d7642925847936225 ∧
      GcmSiv.mulX h.reverse = block 0xdcbaa5dd137c188ebb21492c23c9b112 ∧
      (Gcm.ghashBlocks (GcmSiv.mulX h.reverse) reversed 2 0 .zero).reverse = block 0xf7a3b47b846119fae5b7866cf5e5b77e ∧
      Gcm.ghashBlocks h (x1.bytes ++ x2.bytes) 2 0 .zero = block 0xbd9b3997046731fb96251b91f9c99d7a ∧ timesX h.reverse = block 0xf6ea96744df0633aec8424b18e26c54a ∧
      (GcmSiv.polyval (timesX h.reverse) reversed).reverse = block 0xbd9b3997046731fb96251b91f9c99d7a := by decide +kernel

set_option maxRecDepth 100000 in
/-- spec 063 FR19: the example of RFC 8452, 8 step by step: "Hello world" with the additional data "example". -/
theorem siv_worked_example :
    let (key, nonce, text, aad) := (ofNatBE 16 0xee8e1ed9ff2540ae8f2ba9f50bc2f27c, ofNatBE 12 0x752abad3e0afb5f434dc4310, "Hello world".toUTF8, "example".toUTF8)
    let input := GcmSiv.tagInput text aad
    let s := block 0xad7fcf0b5169851662672f3c5f95138f
    GcmSiv.messageKeys key nonce = some (ofNatBE 16 0x310728d9911f1f3837b24316c3fab9a0, ofNatBE 16 0xa4c5ae6249963279c100be4d7e2c6edd) ∧
      input = ofNatBE 48 0x6578616d706c6500000000000000000048656c6c6f20776f726c64000000000038000000000000005800000000000000 ∧
      GcmSiv.polyval (block 0x310728d9911f1f3837b24316c3fab9a0) input = s ∧ GcmSiv.clearBit (GcmSiv.withNonce s nonce) = block 0xd85575d8b1c630e256bb6c2c5f95130f ∧
      GcmSiv.firstCounter (ofNatBE 16 0x4fbcdeb7e4793f4a1d7e4faa70100af1) = block 0x4fbcdeb7e4793f4a1d7e4faa70100af1 ∧
      (Aes.withKey (ofNatBE 16 0xa4c5ae6249963279c100be4d7e2c6edd)).map (fun c => (c.encrypt (block 0xd85575d8b1c630e256bb6c2c5f95130f), c.encrypt (block 0x4fbcdeb7e4793f4a1d7e4faa70100af1))) =
        some (block 0x4fbcdeb7e4793f4a1d7e4faa70100af1, block 0x1551f2c1787e81deac9a99f139540ab5) ∧
      GcmSiv.encrypt key nonce text aad = some (ofNatBE 27 0x5d349ead175ef6b1def6fd4fbcdeb7e4793f4a1d7e4faa70100af1) := by decide +kernel

/-- spec 063 FR19: the identifiers of hash functions are different ones, each with a function whose digest has the size that the texts say: BLAKE2b's four and BLAKE2s's (RFC 7693, 4), and SM3's. -/
theorem identifiers_of_hashes :
    (Hash.identifiers.map (·.1)).Nodup ∧
      ([(1, 5), (1, 8), (1, 12), (1, 16), (2, 4), (2, 5), (2, 7), (2, 8)] : List (Nat × Nat)).map (fun (kind, n) => (Hash.identifiers.lookup [1, 3, 6, 1, 4, 1, 1722, 12, 2, kind, n]).map (·.outputSize)) =
        [some 20, some 32, some 48, some 64, some 16, some 20, some 28, some 32] ∧
      (Hash.identifiers.lookup [1, 2, 156, 10197, 1, 401]).map (·.outputSize) = some 32 ∧ (Hash.identifiers.lookup [1, 3, 36, 3, 2, 1]).map (·.outputSize) = some 20 ∧
      [11, 12].map (fun n => (Hash.identifiers.lookup [2, 16, 840, 1, 101, 3, 4, 2, n]).map (·.outputSize)) = [some 32, some 64] ∧ (Hash.identifiers.lookup [1, 2, 3]).isNone := by decide

/-- spec 063 FR13: the registry of authenticated ciphers: each name once, each number once but for the two without one, a key between 1 and 255 octets (RFC 5116, 2.1), and for each an algorithm under a key of zeros, whose ciphertext is longer by what the name says. -/
theorem registry_of_aeads :
    (namedAeads.map (·.name)).Nodup ∧ ((namedAeads.map (·.number)).filter (· ≠ 0)).Nodup ∧ namedAeads.all (fun own => 1 ≤ own.keySize && own.keySize ≤ 255) ∧
      (namedAeads.map fun own => ((own.withKey (zeros own.keySize)).map fun a => (a.nonceSize, a.tagSize), (own.withKey (zeros (own.keySize + 1))).isNone)) =
        [16, 16, 16, 16, 8, 8, 16, 16, 16, 16, 12, 8, 16, 12, 8, 16, 12, 8, 16, 16, 16, 16, 16].map fun tag => (some (12, tag), true) := by decide +kernel

/-- spec 063 FR15: three keys are a bundle when they differ, two only for who takes what is there already, and the bits of parity make no difference (SP 800-67, 3.1); and a key of two keys doesn't wrap one of three (RFC 3217, 3). -/
theorem bundles :
    let (one, two, three) := (ofNatBE 8 0x0123456789abcdef, ofNatBE 8 0x23456789abcdef01, ofNatBE 8 0x456789abcdef0123)
    TripleDes.isBundle (one ++ two ++ three) ∧ ¬TripleDes.isBundle (one ++ two ++ one) ∧ TripleDes.isBundle (one ++ two ++ one) true ∧ ¬TripleDes.isBundle (one ++ two) ∧
      TripleDes.isBundle (one ++ two) true ∧ ¬TripleDes.isBundle (one ++ one ++ two) true ∧ ¬TripleDes.isBundle (one ++ one) true ∧ ¬TripleDes.isBundle one true ∧
      ¬TripleDes.isBundle (one ++ two ++ (tabulate 8 fun i => one[i]! ^^^ 1)) ∧
      TripleDesWrap.mayWrap (one ++ two ++ three) (one ++ two ++ three) ∧ ¬TripleDesWrap.mayWrap (one ++ two) (one ++ two ++ three) ∧ ¬TripleDesWrap.mayWrap (one ++ two ++ one) (one ++ two ++ three) ∧
      TripleDesWrap.mayWrap (one ++ two) (one ++ two ++ one) := by decide +kernel

/-- spec 063 FR15: a data unit of XTS has from 128 bits to 2^20 blocks (SP 800-38E, 4). -/
theorem data_units : Xts.supported 127 = false ∧ Xts.supported 128 ∧ Xts.supported (2 ^ 27) ∧ Xts.supported (2 ^ 27 + 1) = false := by decide

end Crypto.Test.Symmetric
