import Crypto.Hpke.Context

/-!
# HPKE and hybrid key encapsulation on both sides of their limits

What an application can hand to HPKE and how long it can be (RFC 9180, 5.1, 5.2, 5.3 and 7.2.1), and, in the compiled program, every suite in every mode there and back, a change of each part, and the four frameworks of hybrid mechanisms.
-/

namespace Crypto.Test.Hpke

open Crypto.Hpke

/-! ## Limits -/

/-- spec 063 FR15: table 4 of RFC 9180, 7.2.1, in the order of its rows: how long a key that both sides have, its name, the application's info, the context of a secret and the input of a key pair can be, for the three hash functions. -/
theorem limits_of_inputs :
    ([(.sha256, 61), (.sha384, 125), (.sha512, 125)] : List (Hash × Nat)).map (fun (hash, bits) =>
      [2 ^ bits - longestExtracted hash 10 "secret", 2 ^ bits - longestExtracted hash 10 "psk_id_hash", 2 ^ bits - longestExtracted hash 10 "info_hash",
       2 ^ bits - longestExpanded hash 10 "sec", 2 ^ bits - longestExtracted hash 5 "dkp_prk"]) =
    [[88, 93, 91, 120, 84], [152, 157, 155, 200, 148], [152, 157, 155, 216, 148]] := by decide +kernel

/-- spec 063 FR15: a key that both sides have and its name are there together, and just in the modes that take them (RFC 9180, 5.1). -/
theorem psk_inputs :
    Mode.all.map (fun mode => [arePskInputs mode .empty .empty, arePskInputs mode ⟨#[1]⟩ ⟨#[2]⟩, arePskInputs mode ⟨#[1]⟩ .empty, arePskInputs mode .empty ⟨#[2]⟩]) =
    [[true, false, false, false], [false, true, false, false], [true, false, false, false], [false, true, false, false]] := by decide

/-- spec 063 FR15: the two bytes of a length say it up to 65,535 (see draft-ietf-hpke-hpke, 3). -/
theorem length_of_prefix : (lengthPrefixed (zeros 65535)).isSome ∧ (lengthPrefixed (zeros 65536)).isNone := by
  constructor <;> simp [lengthPrefixed, zeros]

/-- A context with a nonce of 12 bytes, at this message. -/
def contextAt (sequence : Nat) : Option (Context .sender) :=
  (suite? 0x20 1 1).map fun suite => { suite, keys := { key := zeros 16, baseNonce := zeros 12, exporterSecret := zeros 32 }, sequence }

/-- spec 063 FR15: the last message of a context has the number 2^96 - 2, and nothing is encrypted with the next one (RFC 9180, 5.2). -/
theorem last_message :
    ([2 ^ 96 - 2, 2 ^ 96 - 1] : List Nat).map (fun n => (contextAt n).bind fun own => (own.encrypt .empty ⟨#[1]⟩).map fun (_, next) => next.sequence) = [some (2 ^ 96 - 1), none] := by decide +kernel

/-- spec 063 FR15: how many bytes a secret for others can have: 255 digests, and 65,535 where it's derived in one step (RFC 9180, 5.3; see draft-ietf-hpke-hpke, 5.3). The lengths alone are compared, for a function that derives nothing. -/
theorem lengths_of_secrets :
    let derive := fun (_ : ByteArray) (length : Nat) => ByteArray.emptyWithCapacity length
    ((labeledDerive derive .empty .empty "sec" .empty 65535).isSome ∧ (labeledDerive derive .empty .empty "sec" .empty 65536).isNone) ∧
    ((labeledExpand .sha256 .empty .empty "sec" .empty (255 * 32 + 1)).isNone ∧ (labeledExpand .sha512 .empty .empty "sec" .empty (255 * 64 + 1)).isNone) := by decide +kernel

/-! ## In the compiled program -/

/-- Bytes that differ from place to place. -/
def bytes (size first : Nat) : ByteArray := (List.range size).foldl (fun out i => out.push (UInt8.ofNat (first + 7 * i))) .empty

def mechanism? (number : Nat) : Option Mechanism := mechanisms.find? fun own => own.id = number

/-- The key pairs of both sides of a mechanism, and random bytes for an encapsulation. -/
def sides (K : Mechanism) : Option ((ByteArray × ByteArray) × (ByteArray × ByteArray) × ByteArray) := do
  return (← K.deriveKeyPair (bytes 64 3), ← K.deriveKeyPair (bytes 40 5), bytes K.randomSize 11)

/-- What a mode takes: for the sender and for the recipient. -/
def inputsOf (mode : Mode) (sender : ByteArray × ByteArray) : Inputs × Inputs :=
  let own : Inputs := { info := "info".toUTF8, psk := if mode.hasPsk then bytes 32 1 else .empty, pskId := if mode.hasPsk then "name".toUTF8 else .empty }
  let key := fun (key : ByteArray) => if mode.hasSender then key else .empty
  ({ own with senderKey := key sender.1 }, { own with senderKey := key sender.2 })

/-- Whether a mode is one of a suite: the sender's key needs a mechanism for it (RFC 9180, 7.1, table 2) and a function of two steps. -/
def hasMode (S : Suite) (mode : Mode) : Bool := !mode.hasSender || (S.kem.authEncaps.isSome && S.kdf.isTwoStages)

/-- Whether two messages and a secret go from one side to the other in a suite and a mode, by the contexts and at once. -/
def givesBack (S : Suite) (mode : Mode) : Bool := (do
  let (recipient, sender, random) ← sides S.kem
  let (ours, theirs) := inputsOf mode sender
  let some (ciphertext, context) := setupSender S mode recipient.2 random ours | return !hasMode S mode
  let other ← setupRecipient S mode ciphertext recipient.1 theirs
  let secrets := (context.secretFor "a".toUTF8 40, other.secretFor "a".toUTF8 40, receiveExport S mode ciphertext recipient.1 "a".toUTF8 40 theirs)
  let apart := context.secretFor "b".toUTF8 40
  let sizes := ciphertext.size == S.kem.ciphertextSize && recipient.1.size == S.kem.privateSize && recipient.2.size == S.kem.publicSize && S.kem.publicOf recipient.1 == some recipient.2
  let all := hasMode S mode && sizes && secrets.1.isSome && secrets.1 == secrets.2.1 && secrets.1 == secrets.2.2 && apart != secrets.1 &&
    (sendExport S mode recipient.2 random "a".toUTF8 40 ours) == secrets.1.map (ciphertext, ·)
  if S.aead.isNone then return all && (context.encrypt .empty "text".toUTF8).isNone && (encrypt S mode recipient.2 random .empty "text".toUTF8 ours).isNone
  let (one, context) ← context.encrypt "data".toUTF8 "first".toUTF8
  let (two, _) ← context.encrypt .empty "second".toUTF8
  let (first, next) ← other.decrypt "data".toUTF8 one
  let (second, _) ← next.decrypt .empty two
  let answer ← other.encryptAnswer "test" ciphertext (bytes S.kdf.size 9) .empty "answer".toUTF8
  return all && first == "first".toUTF8 && second == "second".toUTF8 && (other.decrypt .empty two).isNone && (next.decrypt "data".toUTF8 one).isNone &&
    encrypt S mode recipient.2 random "data".toUTF8 "first".toUTF8 ours == some (ciphertext, one) && decrypt S mode ciphertext recipient.1 "data".toUTF8 one theirs == some "first".toUTF8 &&
    context.decryptAnswer "test" ciphertext (bytes S.kdf.size 9) .empty answer == some "answer".toUTF8 && (other.encryptAnswer "test" ciphertext (bytes (S.kdf.size + 1) 9) .empty .empty).isNone).getD false

/-- Every pair of a function for derivation and an algorithm, one of them for secrets alone. -/
def pairs : List (Nat × Nat) := kdfs.flatMap fun (kdf, _) => aeads.map fun (aead, _) => (kdf, aead)

/-- Whether a mechanism does so with one pair, each with another one. -/
def givesBackOf (K : Mechanism) : Bool := ((pairs[(5 * K.id) % pairs.length]?).bind fun (kdf, aead) => suite? K.id kdf aead).any fun S => Mode.all.all (givesBack S)

/-- spec 063 FR13: messages and secrets go there and back in each mode that a suite has, and it has no other mode: here each of the 11 mechanisms with one pair of a function for derivation and an algorithm. A mechanism gives its secret before the pair is
asked for anything (`setupRecipient_eq`), so the other suites are made of these and of those of `every_pair_gives_back`. -/
def every_mechanism_gives_back (_ : Unit) : Bool := mechanisms.length == 11 && (mechanisms.eraseIdx 2).all givesBackOf
@[inherit_doc every_mechanism_gives_back] def p521_gives_back (_ : Unit) : Bool := (mechanisms[2]?).any fun K => K.id == 0x12 && givesBackOf K

/-- spec 063 FR13: and each of the 28 pairs with two mechanisms, one of which knows who the sender is. -/
def every_pair_gives_back (_ : Unit) : Bool :=
  pairs.length == 28 && ([0x20, 0x40] : List Nat).all fun kem => pairs.all fun (kdf, aead) => (suite? kem kdf aead).any fun S => Mode.all.all (givesBack S)

/-- A byte of a string changed. -/
def changed (own : ByteArray) (i : Nat := 0) : ByteArray := own.set! i (own[i]! ^^^ 1)

/-- spec 063 FR13: nothing comes out where one of the two sides has another info, key, name, sender, mode or algorithm than the other, or where the ciphertext, the additional data or the text was changed (RFC 9180, 5.1). -/
def every_change_is_refused (_ : Unit) : Bool := ([(0x20, 1, 1), (0x10, 3, 3), (0x21, 2, 2)] : List (Nat × Nat × Nat)).all fun (kem, kdf, aead) => (do
  let S ← suite? kem kdf aead
  let (recipient, sender, random) ← sides S.kem
  let results ← Mode.all.mapM fun mode => do
    let (ours, theirs) := inputsOf mode sender
    let (ciphertext, sealed) ← encrypt S mode recipient.2 random "data".toUTF8 "text".toUTF8 ours
    let isRead := fun (S : Suite) mode ciphertext key aad sealed own => (decrypt S mode ciphertext key aad sealed own).isSome
    let others := ← ([(kem, if kdf = 1 then 3 else 1, aead), (kem, kdf, if aead = 3 then 2 else 3)] : List (Nat × Nat × Nat)).mapM fun (kem, kdf, aead) => suite? kem kdf aead
    return isRead S mode ciphertext recipient.1 "data".toUTF8 sealed theirs && !isRead S mode ciphertext recipient.1 "Data".toUTF8 sealed theirs && !isRead S mode ciphertext recipient.1 "data".toUTF8 (changed sealed) theirs &&
      !isRead S mode ciphertext sender.1 "data".toUTF8 sealed theirs && !isRead S mode sender.2 recipient.1 "data".toUTF8 sealed theirs && !isRead S mode ciphertext recipient.1 "data".toUTF8 sealed { theirs with info := .empty } &&
      others.all (fun S => !isRead S mode ciphertext recipient.1 "data".toUTF8 sealed theirs) && (Mode.all.erase mode).all (fun other => !isRead S other ciphertext recipient.1 "data".toUTF8 sealed (inputsOf other sender).2) &&
      (!mode.hasPsk || (!isRead S mode ciphertext recipient.1 "data".toUTF8 sealed { theirs with psk := changed theirs.psk } && !isRead S mode ciphertext recipient.1 "data".toUTF8 sealed { theirs with pskId := changed theirs.pskId })) &&
      (!mode.hasSender || !isRead S mode ciphertext recipient.1 "data".toUTF8 sealed { theirs with senderKey := recipient.2 })
  return results.all id).getD false

/-- spec 063 FR7: the four frameworks of draft-irtf-cfrg-hybrid-kems, 5, each with a group and with a mechanism as its second part: the secret comes back, by the seed and by the keys of both parts; each framework has its own one; and a seed, a key or a
ciphertext of another length gives nothing. In a framework without the first part's ciphertext in its hash, that part alone notices a change of it. -/
def hybrid_frameworks (_ : Unit) : Bool := (do
  let second : List Kem := [NominalGroup.curve25519.kem, NominalGroup.p256.kem, MlKem.kem MlKem.mlKem768, (← mechanism? 0x20).toKem]
  let all ← second.mapM fun traditional => do
    let secrets ← [true, false].mapM fun isUniversal => do
      let H : Hybrid := { Hybrid.mlKem768X25519 with traditional, isUniversal }
      let K := H.kem
      let seed := bytes 32 13
      let (own, other) ← K.deriveKeyPair seed
      let random := bytes K.randomSize 17
      let (secret, ciphertext) ← K.encaps other random
      let parts ← H.expand seed
      let sizes := own == seed && other.size == K.publicSize && ciphertext.size == K.ciphertextSize && secret.size == K.secretSize && K.publicOf seed == some other && other == parts.publicPq ++ parts.publicT
      let back := K.decaps own ciphertext == some secret && H.decapsWith parts ciphertext == some secret
      let refused := (K.decaps (own.push 0) ciphertext).isNone && (K.decaps own (ciphertext.push 0)).isNone && (K.encaps (other.push 0) random).isNone && (K.encaps other (random.push 0)).isNone && (K.publicOf .empty).isNone
      let another := K.decaps own (changed ciphertext) != some secret
      -- Whether the hash takes in the first part's ciphertext and key.
      let hash := fun (a b : ByteArray) => H.combine secret secret a ciphertext b other
      let takes := (hash .empty other != hash ciphertext other) == isUniversal && (hash ciphertext .empty != hash ciphertext other) == isUniversal
      guard (sizes && back && refused && another && takes)
      return secret
    return secrets.eraseDups.length == 2
  return all.all id).getD false

/-- spec 063 FR15: what no mechanism takes: a point off its curve, the point at infinity, a compressed one, a private key of 0 or of the order, a string with the secret of zeros in X25519 and X448, and a key of another length (RFC 9180, 7.1.4); and a number of a registry
that has no algorithm. -/
def wrong_keys_and_ciphertexts (_ : Unit) : Bool := (do
  let curves ← ([(0x10, Curves.P256.n, 32), (0x11, Curves.P384.n, 48), (0x12, Curves.P521.n, 66)] : List (Nat × Nat × Nat)).mapM fun (id, n, size) => do
    let K ← mechanism? id
    let (recipient, _, random) ← sides K
    let (_, ciphertext) ← K.encaps recipient.2 random
    let compressed := (ByteArray.empty.push (if recipient.2[2 * size]! % 2 = 0 then 2 else 3)) ++ recipient.2.extract 1 (size + 1)
    let wrong := [changed recipient.2 (2 * size), ByteArray.empty.push 0, compressed, recipient.2.extract 0 (2 * size), recipient.2.push 0, .empty, changed recipient.2]
    return wrong.all (fun own => (K.encaps own random).isNone && (K.decaps recipient.1 own).isNone) && [0, n, n + 1].all (fun own => (K.decaps (ofNatBE size own) ciphertext).isNone && (K.publicOf (ofNatBE size own)).isNone) &&
      (K.decaps (ofNatBE size (n - 1)) ciphertext).isSome && (K.decaps (recipient.1.push 0) ciphertext).isNone && K.serializePrivate (ofNatBE size (n + 5)) == ofNatBE size 5
  let montgomery ← ([(0x20, 32), (0x21, 56)] : List (Nat × Nat)).mapM fun (id, size) => do
    let K ← mechanism? id
    let (recipient, _, random) ← sides K
    -- 0 and 1 are of small order on both curves, and every other string of the length is a key.
    let wrong := [zeros size, ofNatLE size 1, recipient.2.push 0, recipient.2.extract 0 (size - 1), .empty]
    return wrong.all (fun own => (K.encaps own random).isNone && (K.decaps recipient.1 own).isNone) && (K.encaps (ofNatLE size 7) random).isSome && K.publicOf (K.serializePrivate recipient.1) == some recipient.2
  let none_ := [suite? 0 1 1, suite? 0x20 0 1, suite? 0x20 1 0, suite? 0x20 4 1, suite? 0x20 1 4, suite? 0x13 1 1].all (·.isNone)
  return curves.all id && montgomery.all id && none_).getD false

end Crypto.Test.Hpke
