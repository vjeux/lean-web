import Crypto.Cms.Algorithms
import Crypto.Cipher.ChaCha20Poly1305
import Crypto.Cipher.Rc4
import Crypto.Http.WebPush
import Crypto.Mac.SipHash
import Crypto.Run.Codes
import Crypto.Run.Modes

/-!
# What is computed on the way

The texts print examples with the values between the input and the output. Here each algorithm gives them in the order in which its text has them, made with the functions that the library itself computes with, so that the suite
`crypto/printed` can ask for every number of an example (spec 063 FR6, FR19).
-/

namespace Crypto.Run

open Protocol (Json)
open Request

/-- Words as numbers, one after the other. -/
def words32 (all : List UInt32) : ByteArray := all.foldl push32BE .empty
@[inherit_doc words32] def words64 (all : List UInt64) : ByteArray := all.foldl push64BE .empty

/-- S2V (RFC 5297, 2.4) and what follows it: the code of zeros; for each string its doubled sum, its code and the new sum; for a short last string the doubled sum, the padded string and their sum, and for a long one its end with the
sum; the synthetic vector; for each block of the key stream the counter block and what it is encrypted to; the ciphertext, and both together. -/
def sivSteps (k1 k2 : BlockCipher) (data : List ByteArray) (text : ByteArray) : List ByteArray := Id.run do
  let mut d := Cmac.mac k1 (zeros 16)
  let mut out := [d]
  for own in data do
    let doubled := Siv.double d
    d := xor doubled (Cmac.mac k1 own)
    out := out ++ [doubled, Cmac.mac k1 own, d]
  if 16 ≤ text.size then
    d := Siv.xorEnd text d
    out := out ++ [d]
  else
    let (doubled, padded) := (Siv.double d, fillTo 16 (text.push 0x80))
    d := xor doubled padded
    out := out ++ [doubled, padded, d]
  let v := Cmac.mac k1 d
  out := out ++ [v]
  let mut counter := Siv.counter v
  for _ in [0 : Ctr.blockCount text] do
    out := out ++ [counter.bytes, (k2.encrypt counter).bytes]
    counter := counter.increment 128
  let sealed := (Siv.encrypt k1 k2 data text).getD .empty
  return out ++ [sealed.extract 16 sealed.size, sealed]

/-- AES-GCM-SIV (RFC 8452, 4): the two keys, what POLYVAL reads and gives, that with the nonce and with its bit cleared, the tag, the first counter block and its key stream, and the result. -/
def gcmSivSteps (key nonce text aad : ByteArray) : Option (List ByteArray) := do
  let (own, message) ← GcmSiv.messageKeys key nonce
  let (h, cipher) ← GcmSiv.deriveKeys key nonce
  let s := GcmSiv.polyval h (GcmSiv.tagInput text aad)
  let tag := GcmSiv.tag h cipher nonce text aad
  return [own, message, GcmSiv.tagInput text aad, s.bytes, (GcmSiv.withNonce s nonce).bytes, (GcmSiv.clearBit (GcmSiv.withNonce s nonce)).bytes, tag, (GcmSiv.firstCounter tag).bytes,
    (cipher.encrypt (GcmSiv.firstCounter tag)).bytes, ← GcmSiv.encrypt key nonce text aad]

/-- ARIA (RFC 5794, 2.2, 2.3.1): W0 to W3, the encryption round keys, the values between the rounds, and the ciphertext. -/
def ariaSteps (key : ByteArray) (text : Block) : Option (List ByteArray) := do
  let n := key.size / 4 + 8
  let (w0, w1, w2, w3) := Aria.generators key Aria.c1 Aria.c2 Aria.c3
  let keys := (Aria.encryptionKeys key Aria.c1 Aria.c2 Aria.c3).take (n + 1)
  let between := ((keys.take (n - 1)).zipIdx.foldl (fun (p, out) (own, i) =>
    let next := (if i % 2 = 0 then Aria.fo else Aria.fe) p (.ofBlock own)
    (next, out ++ [next.toBlock])) (Aes.State.ofBlock text, [])).2
  return ([w0, w1, w2, w3] ++ keys ++ between ++ [(← Aria.withKey key).encrypt text]).map (·.bytes)

/-- SM4 (7): each round key with the new word of its round, and the ciphertext. -/
def sm4Steps (key : ByteArray) (text : Block) : Option (List ByteArray) := do
  let keys := Sm4.roundKeys (.ofBlock (Block.read key 0))
  let rounds := (keys.foldl (fun (s, out) rk => (Sm4.round rk s, out ++ [words32 [rk, (Sm4.round rk s).x3]])) (Sm4.State.ofBlock text, [])).2
  return rounds ++ [((← Sm4.withKey key).encrypt text).bytes]

/-- SM3 (5): the padded message; of each block its words W_0 to W_67, W′_0 to W′_63, and the registers before the first round and after each; and the digest. -/
def sm3Steps (message : ByteArray) : List ByteArray := Id.run do
  let padded := paddedMessage 64 8 ⟨message, 0⟩
  let mut out := [padded]
  let mut v := Sm3.initial
  for b in [0 : padded.size / 64] do
    let w := (List.range 52).foldl (fun (w : Array UInt32) j => w.push (Sm3.nextWord w[j]! w[j + 3]! w[j + 7]! w[j + 10]! w[j + 13]!)) (Array.ofFn fun i : Fin 16 => read32BE padded (64 * b + 4 * i))
    let show_ := fun (s : Sha2.State UInt32) => [s.a, s.b, s.c, s.d, s.e, s.f, s.g, s.h]
    let (_, states) := Sm3.constants.zipIdx.foldl (fun (s, all) (own, j) =>
      let w := fun i => w.getD (j + i) 0
      let s := Sm3.rounds [own] (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6) (w 7) (w 8) (w 9) (w 10) (w 11) (w 12) (w 13) (w 14) (w 15) s
      (s, all ++ show_ s)) (v, show_ v)
    out := out ++ [words32 w.toList, words32 ((List.range 64).map fun j => w[j]! ^^^ w[j + 4]!), words32 states]
    v := Sm3.step v padded (64 * b)
  return out ++ [Sm3.digest ⟨message, 0⟩]

/-- BLAKE2 (RFC 7693, 3) of a message of one block without a key: its words, the working vector before the first round and after each, the state, and the digest. -/
def blake2Steps (W : Type) [Blake2.Words W] (toNat : W → Nat) (message : ByteArray) : List ByteArray :=
  let w := Blake2.Words.bytes W
  let size := 8 * w
  let padded := fillTo (16 * w) message
  let iv := Blake2.Words.iv (W := W)
  let word := fun i => Blake2.Words.read (W := W) (Blake2.parameterBlock w size {}) (w * i)
  let h : Sha2.State W := ⟨iv.a ^^^ word 0, iv.b ^^^ word 1, iv.c ^^^ word 2, iv.d ^^^ word 3, iv.e ^^^ word 4, iv.f ^^^ word 5, iv.g ^^^ word 6, iv.h ^^^ word 7⟩
  let m := fun k => Blake2.Words.read (W := W) padded (w * k)
  let numbers := fun (all : List W) => all.foldl (fun out own => out ++ ofNatBE w (toNat own)) .empty
  let vector := fun (v : Blake2.Work W) =>
    let columns := [v.c0, v.c1, v.c2, v.c3]
    numbers (columns.map (·.a) ++ columns.map (·.b) ++ columns.map (·.c) ++ columns.map (·.d))
  let first := Blake2.start h message.size true
  let out := Blake2.compress h padded 0 message.size true
  [numbers ((List.range 16).map m)] ++ (List.range (Blake2.Words.rounds W + 1)).map (fun i => vector (Blake2.rounds m i 0 first)) ++
    [numbers [out.a, out.b, out.c, out.d, out.e, out.f, out.g, out.h], Blake2.final W size {} message]

/-- CCM (SP 800-38C, 6.1): the formatted blocks, the code, each counter block with what it is encrypted to, and the ciphertext. -/
def ccmSteps (cipher : BlockCipher) (t : Nat) (nonce aad payload : ByteArray) : List ByteArray :=
  [Ccm.format t nonce aad payload, Ccm.code cipher t nonce aad payload] ++
    (List.range (Ctr.blockCount payload + 1)).flatMap (fun i => [(Ccm.counterBlock nonce i).bytes, (cipher.encrypt (Ccm.counterBlock nonce i)).bytes]) ++ [(Ccm.encrypt cipher t nonce payload aad).getD .empty]

/-- SipHash-c-d (2): the state at the start, for each word the state with it, after the rounds and with it again; that of the last with the constant; after the last rounds; and the code. -/
def sipHashSteps (c d : Nat) (key message : ByteArray) : Option (List ByteArray) := do
  let (k0, k1) := (read64LE key 0, read64LE key 8)
  let words := SipHash.padded message
  let show_ := fun (s : SipHash.State) => words64 [s.v0, s.v1, s.v2, s.v3]
  let start : SipHash.State := ⟨k0 ^^^ 0x736f6d6570736575, k1 ^^^ 0x646f72616e646f6d, k0 ^^^ 0x6c7967656e657261, k1 ^^^ 0x7465646279746573⟩
  let (s, out) := (List.range (words.size / 8)).foldl (fun (s, out) i =>
    let m := read64LE words (8 * i)
    let given : SipHash.State := { s with v3 := s.v3 ^^^ m }
    let next := SipHash.compress c words 1 (8 * i) s
    (next, out ++ [show_ given, show_ (SipHash.rounds c given), show_ next])) (start, [show_ start])
  let last : SipHash.State := { s with v2 := s.v2 ^^^ 0xff }
  return out ++ [show_ last, show_ (SipHash.rounds d last), words64 [read64LE (← SipHash.mac c d key message) 0]]

/-- ChaCha20 (RFC 8439, 2.3): the state with the key, after its rounds, their sum, and the key stream of the block. -/
def chaChaSteps (key : ByteArray) (counter : UInt32) (nonce : ByteArray) : List ByteArray :=
  let words := fun (s : ChaCha20.State) => [s.x0, s.x1, s.x2, s.x3, s.x4, s.x5, s.x6, s.x7, s.x8, s.x9, s.x10, s.x11, s.x12, s.x13, s.x14, s.x15]
  let s := ChaCha20.initial key counter nonce
  let t := ChaCha20.rounds 10 s.x0 s.x1 s.x2 s.x3 s.x4 s.x5 s.x6 s.x7 s.x8 s.x9 s.x10 s.x11 s.x12 s.x13 s.x14 s.x15
  let block := ChaCha20.block key counter nonce
  [words32 (words s), words32 (words t), words32 ((List.range 16).map fun i => read32LE block (4 * i)), block]

/-- The key schedule of AES (FIPS 197, 5.2), a string for each word that is made: the word before it; after ROTWORD(), SUBWORD(), the round constant and their sum, or after SUBWORD() alone, where there is that; the word Nk places
before it, and the new one. -/
def aesKeySteps (key : ByteArray) : List ByteArray := Id.run do
  let nk := key.size / 4
  let all := ((Aes.expandKey key (nk + 6)).flatMap fun s => [s.v0, s.v1, s.v2, s.v3]).toArray
  let w := fun (i : Nat) => all.getD i ⟨0, 0, 0, 0⟩
  let mut out := []
  let mut rcon : UInt8 := 1
  for i in [nk : all.size] do
    let temp := w (i - 1)
    let between ← if i % nk = 0 then
        let constant : Aes.Word := ⟨rcon, 0, 0, 0⟩
        rcon := Aes.xtimes rcon
        pure [temp.rot, temp.rot.sub, constant, temp.rot.sub.xor constant]
      else if 6 < nk ∧ i % nk = 4 then pure [temp.sub]
      else pure []
    out := out ++ [words32 ((temp :: between ++ [w (i - nk), w i]).map (·.toUInt32))]
  return out

/-- CFB with segments of `s` bits, or OFB where `s` is none (SP 800-38A, 6.3 and 6.4): for each segment the input and the output block, and its plaintext and ciphertext; and last all that comes out. -/
def chainSteps (cipher : BlockCipher) (s : Option Nat) (iv : Block) (text : Bits) (decrypts : Bool) : List ByteArray := Id.run do
  let size := s.getD 128
  let bytes := fun (own : List Bool) => (Bits.ofList own).bytes
  let mut (input, rest, out) := (Bits.toList ⟨iv.bytes, 0⟩, text.toList, [])
  for _ in [0 : (text.length + size - 1) / size] do
    let output := Cfb.onBits cipher input
    let (own, other) := (rest.take size, Cfb.xorBits (rest.take size) output)
    let (plain, sealed) := if decrypts then (other, own) else (own, other)
    out := out ++ [bytes input, bytes output, bytes plain, bytes sealed]
    input := if s.isSome then input.drop size ++ sealed else output
    rest := rest.drop size
  let whole := match s, decrypts with
    | none, _ => Ofb.applyBits cipher iv text
    | some s, false => (Cfb.encryptBits cipher s iv text).getD text
    | some s, true => (Cfb.decryptBits cipher s iv text).getD text
  return out ++ [whole.bytes]

/-- The wider test of RFC 7253, A: a key that ends in the length of the tag in bits, strings of zeros in every place, and a code of all that comes out. -/
def ocbSteps (keySize tagSize : Nat) : Option (List ByteArray) := do
  let cipher ← Aes.withKey (zeros (keySize - 1) |>.push (8 * tagSize).toUInt8)
  let sealed := fun (n : Nat) (a p : ByteArray) => Ocb.encrypt cipher tagSize (ofNatBE 12 n) p a
  let all ← (List.range 128).foldlM (fun all i => do
    let s := zeros i
    return all ++ (← sealed (3 * i + 1) s s) ++ (← sealed (3 * i + 2) .empty s) ++ (← sealed (3 * i + 3) s .empty)) ByteArray.empty
  return [← sealed 385 all .empty]

/-- Key wrap of Triple DES (RFC 3217, 3.1): ICV, CEKICV, TEMP1, TEMP2, TEMP3, and the result. -/
def tripleDesWrapSteps (kek : CipherOn UInt64) (iv : UInt64) (cek : ByteArray) : Option (List ByteArray) := do
  let icv := TripleDesWrap.checksum cek
  let temp1 ← Cbc.encrypt kek iv (cek ++ icv)
  let temp2 := push64BE .empty iv ++ temp1
  return [icv, cek ++ icv, temp1, temp2, TripleDesWrap.reverse temp2, ← TripleDesWrap.wrap kek iv cek]

/-- Key wrap of RC2 (RFC 3217, 4.1): LCEK, LCEKPAD, ICV, LCEKPADICV, TEMP1, TEMP2, TEMP3, and the result. -/
def rc2WrapSteps (kek : CipherOn UInt64) (iv : UInt64) (padding cek : ByteArray) : Option (List ByteArray) := do
  let sized := ByteArray.empty.push cek.size.toUInt8 ++ cek
  let padded := sized ++ padding
  let icv := TripleDesWrap.checksum padded
  let temp1 ← Cbc.encrypt kek iv (padded ++ icv)
  let temp2 := push64BE .empty iv ++ temp1
  return [sized, padded, icv, padded ++ icv, temp1, temp2, TripleDesWrap.reverse temp2, ← Rc2.wrap kek iv padding cek]

/-- The wrap of a key by a password's (RFC 3211, 2.3.1): the key with its length, its check value and its padding, and that encrypted once and twice. -/
def twiceSteps (kek : CipherOn UInt64) (iv : UInt64) (padding cek : ByteArray) : Option (List ByteArray) := do
  let text ← Cms.formatted 8 cek padding
  return [text, ← Cbc.encrypt kek iv text, ← Cms.encryptTwice kek iv text]

/-- The content coding (RFC 8188, 2.2 and 2.3): PRK, cek_info, CEK, nonce_info and NONCE. -/
def codingSteps (salt ikm : ByteArray) : Option (List ByteArray) := do
  let (cek, nonce) ← Aes128Gcm.keys salt ikm
  return [Hkdf.extract .sha256 salt ikm, Aes128Gcm.keyInfo, cek, Aes128Gcm.nonceInfo, nonce]

/-- Web Push (RFC 8291, 3): the secret of ECDH, PRK_key, key_info and IKM, and then those of the content coding. -/
def pushSteps (asPrivate : Nat) (ua auth salt : ByteArray) : Option (List ByteArray) := do
  let asPublic := Point.encode false (← Curves.P256.publicKey asPrivate)
  let secret ← WebPush.sharedSecret asPrivate ua
  let ikm ← WebPush.keyingMaterial secret auth ua asPublic
  return [asPublic, secret, Hkdf.extract .sha256 auth secret, WebPush.keyInfo ua asPublic, ikm] ++ (← codingSteps salt ikm)

/-- Argon2 (RFC 9106, 3.2): H_0, the words that are asked for, each by its pass, its block and its place there, and the tag. -/
def argon2Steps (p : Argon2.Parameters) (password salt : ByteArray) (asked : List (Nat × Nat × Nat)) : Option (List ByteArray) := do
  let h0 := Argon2.first p password salt
  let q := p.laneLength
  let passes := ((List.range p.passes).foldl (fun (memory, all) pass =>
    let memory := Argon2.onePass p q pass memory
    (memory, all ++ [memory])) (Argon2.firstMemory p h0 q, [])).2
  let words := asked.map fun (pass, block, place) => words64 [((passes.getD pass #[])[block]!)[place]!]
  return [h0] ++ words ++ [← Argon2.derive p password salt]

/-- Multiplication in POLYVAL's field (RFC 8452, 3): dot(a, b), and a * b, which is dot(dot(a, b), x^256). -/
def polyvalSteps (a b : ByteArray) : List ByteArray :=
  let dot := fun (a b : ByteArray) => (GcmSiv.polyval (Block.read b 0) a).bytes
  -- x^128 is x^127 + x^126 + x^121 + 1, so that x^256 is its square: dot(x^128, x^128) is x^128, and dot(x^128, 1) is 1.
  let x128 := ofNatLE 16 (2 ^ 127 + 2 ^ 126 + 2 ^ 121 + 1)
  let product := fun (a b : ByteArray) => dot (dot a b) (squared x128 dot)
  [xor a b, product a b, dot a b]
where
  /-- x^256: doubled 128 times from x^128, where x times a word is a shift to the left and the field's polynomial. -/
  squared (x128 : ByteArray) (_ : ByteArray → ByteArray → ByteArray) : ByteArray :=
    ofNatLE 16 ((List.range 128).foldl (fun own _ => if own ≥ 2 ^ 127 then (2 * own - 2 ^ 128) ^^^ (2 ^ 127 + 2 ^ 126 + 2 ^ 121 + 1) else 2 * own) (toNatLE x128))

/-- RC4 (draft-kaukonen-cipher-arcfour-03, 3). -/
def rc4 (r : Json) : Answer := do
  return value? "text" (Rc4.apply (← bytes r "key") (← bytes r "text")) "no key of 1 to 256 bytes"

/-- What one of these gives, each value by its number from 0. -/
def steps (r : Json) : Answer := do
  let given := fun (name : String) => do return (← bitString r name).bytes
  let (key, text, iv, aad) := (← given "key", ← given "text", ← given "iv", ← given "aad")
  let aes := Aes.withKey key
  let all : Option (List ByteArray) ← match ← string r "of" with
    | "siv" =>
      let data := (((r.field? "strings").bind Json.arr?).getD []).filterMap Json.hex?
      pure ((Siv.withKey Aes.withKey key).map fun (k1, k2) => sivSteps k1 k2 data text)
    | "gcm-siv" => pure (gcmSivSteps key iv text aad)
    | "aria" => pure (ariaSteps key (Block.read text 0))
    | "sm4" => pure (sm4Steps key (Block.read text 0))
    | "sm3" => pure (some (sm3Steps text))
    | "blake2b" => pure (some (blake2Steps UInt64 UInt64.toNat text))
    | "blake2s" => pure (some (blake2Steps UInt32 UInt32.toNat text))
    | "ccm" => pure (aes.map fun cipher => ccmSteps cipher ((nat? r "tag size").getD 16) iv aad text)
    | "siphash" => pure (sipHashSteps 2 4 key text)
    | "chacha20" =>
      let all := chaChaSteps key ((nat? r "counter").getD 0).toUInt32 iv
      -- And the one-time key of Poly1305, which is the first half of the last (RFC 8439, 2.6).
      pure (some (all ++ [(all.getLastD .empty).extract 0 32]))
    | "chacha20-poly1305" => pure (some [ChaCha20Poly1305.tagInput aad text])
    | "aes key" => pure (some (aesKeySteps key))
    | "chain" =>
      let length := (nat? r "length").getD (8 * text.size)
      pure (aes.map fun cipher => chainSteps cipher (nat? r "segment") (Block.read iv 0) (Bits.first length text) (flag r "decrypt"))
    | "ocb" => pure (ocbSteps (← nat r "key size") (← nat r "tag size"))
    | "triple des wrap" => pure ((TripleDes.withKey key).bind fun kek => tripleDesWrapSteps kek (read64BE iv 0) text)
    | "rc2 wrap" => pure ((Rc2.withKey key (← nat r "bits")).bind fun kek => rc2WrapSteps kek (read64BE iv 0) aad text)
    | "wrap twice" => pure ((if key.size = 8 then some (Des.cipher (read64BE key 0)) else TripleDes.withKey key).bind fun kek => twiceSteps kek (read64BE iv 0) aad text)
    | "content coding" => pure (codingSteps iv key)
    | "web push" => pure (pushSteps (toNatBE key) (← given "user agent") (← given "authentication secret") iv)
    | "argon2" =>
      let kind ← kindOf r
      let p : Argon2.Parameters := { kind, lanes := ← nat r "lanes", memory := ← nat r "memory", passes := ← nat r "passes", tagLength := ← nat r "size", secret := ← given "secret", data := aad }
      let asked := (((r.field? "words").bind Json.arr?).getD []).filterMap fun own => match (own.arr?.getD []).filterMap Json.nat? with
        | [pass, block, place] => some (pass, block, place)
        | _ => none
      pure (argon2Steps p text iv asked)
    | "polyval" => pure (some (polyvalSteps text key))
    | "salsa" => pure (some [Scrypt.toBytes ((Scrypt.salsa ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ (Scrypt.toWords text) 0).push #[])])
    | "block mix" => pure (some [Scrypt.toBytes (Scrypt.blockMix 1 (Scrypt.toWords text))])
    | "ro mix" => pure (some [Scrypt.toBytes (Scrypt.roMix 1 (← nat r "cost") (Scrypt.toWords text))])
    | other => throw s!"no steps of `{other}`"
  return match all with
    | some all => .obj (all.zipIdx.map fun (own, i) => (toString i, Json.ofHex own))
    | none => failed "no key or no length that there is"

end Crypto.Run
