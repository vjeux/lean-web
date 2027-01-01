import Crypto.Cipher.Registry
import Crypto.Hpke.Mechanisms

/-!
# HPKE: encryption to a public key

RFC 9180, 5 and 6: a shared secret from a mechanism for key encapsulation, a key schedule, and a context that encrypts messages one after the other and gives secrets to others. With a function for derivation in one step the key schedule
is the one of its successor (see draft-ietf-hpke-hpke, 5.1).
-/

namespace Crypto.Hpke

/-- The four modes (RFC 9180, 5, table 1). -/
inductive Mode where
  | base | psk | auth | authPsk
deriving DecidableEq, Repr

def Mode.value : Mode → UInt8
  | .base => 0
  | .psk => 1
  | .auth => 2
  | .authPsk => 3

def Mode.all : List Mode := [.base, .psk, .auth, .authPsk]

/-- Whether a mode takes a key that both sides have already, and whether it says who the sender is. -/
def Mode.hasPsk (own : Mode) : Bool := own == .psk || own == .authPsk
@[inherit_doc Mode.hasPsk] def Mode.hasSender (own : Mode) : Bool := own == .auth || own == .authPsk

/-- The algorithms for authenticated encryption by their numbers (RFC 9180, 7.3, table 5); 0xFFFF is for contexts that only give secrets, and has none. -/
def aeads : List (Nat × Option NamedAead) :=
  let named := fun (number : Nat) => namedAeads.find? (·.number = number)
  [(0x0001, named 1), (0x0002, named 2), (0x0003, named 29), (0xffff, none)]

/-- A suite: a mechanism, a function for derivation and an algorithm for authenticated encryption (RFC 9180, 4). -/
structure Suite where
  kem : Mechanism
  kdfId : Nat
  kdf : Kdf
  aeadId : Nat
  aead : Option NamedAead

/-- The suite of three numbers, if each has its algorithm. -/
def suite? (kem kdf aead : Nat) : Option Suite := do
  return { kem := ← mechanisms.find? (·.id = kem), kdfId := kdf, kdf := ← kdfs.lookup kdf, aeadId := aead, aead := ← aeads.lookup aead }

/-- suite_id: "HPKE" and the three numbers (RFC 9180, 5.1). -/
def Suite.label (S : Suite) : ByteArray := "HPKE".toUTF8 ++ ofNatBE 2 S.kem.id ++ ofNatBE 2 S.kdfId ++ ofNatBE 2 S.aeadId

/-- Nk and Nn: how many bytes the key and the nonce have; none where nothing is encrypted. -/
def Suite.keySize (S : Suite) : Nat := (S.aead.map (·.keySize)).getD 0
@[inherit_doc Suite.keySize] def Suite.nonceSize (S : Suite) : Nat := if S.aead.isSome then 12 else 0

/-- VerifyPSKInputs (RFC 9180, 5.1): a key that both sides have and its name are there together, and just where the mode has them. -/
def arePskInputs (mode : Mode) (psk pskId : ByteArray) : Bool := psk.isEmpty == pskId.isEmpty && !psk.isEmpty == mode.hasPsk

/-- key_schedule_context (RFC 9180, 5.1): the mode, and the digests of the key's name and of what the application says. -/
def scheduleContext (S : Suite) (hash : Hash) (mode : Mode) (info pskId : ByteArray) : ByteArray :=
  ByteArray.empty.push mode.value ++ labeledExtract hash S.label .empty "psk_id_hash" pskId ++ labeledExtract hash S.label .empty "info_hash" info

/-- What a key schedule gives: the key, the base nonce and the secret for exporting (RFC 9180, 5.1). -/
structure Keys where
  (key baseNonce exporterSecret : ByteArray)
deriving DecidableEq

/-- CombineSecrets, in two steps (RFC 9180, 5.1: KeySchedule) or in one, which makes one string of all three (see draft-ietf-hpke-hpke, 5.1). `none` for an input that is too long. -/
def combineSecrets (S : Suite) (mode : Mode) (sharedSecret info psk pskId : ByteArray) : Option Keys :=
  let (nk, nn, nh) := (S.keySize, S.nonceSize, S.kdf.size)
  match S.kdf with
  | .twoStages hash => do
    guard ([("secret", psk), ("psk_id_hash", pskId), ("info_hash", info)].all fun (label, own) => S.kdf.takes S.label.size label own)
    let context := scheduleContext S hash mode info pskId
    let secret := labeledExtract hash S.label sharedSecret "secret" psk
    return { key := ← labeledExpand hash S.label secret "key" context nk, baseNonce := ← labeledExpand hash S.label secret "base_nonce" context nn
             exporterSecret := ← labeledExpand hash S.label secret "exp" context nh }
  | .oneStage derive _ => do
    let secrets := (← lengthPrefixed psk) ++ (← lengthPrefixed sharedSecret)
    let context := ByteArray.empty.push mode.value ++ (← lengthPrefixed pskId) ++ (← lengthPrefixed info)
    let all ← labeledDerive derive S.label secrets "secret" context (nk + nn + nh)
    return { key := all.extract 0 nk, baseNonce := all.extract nk (nk + nn), exporterSecret := all.extract (nk + nn) (nk + nn + nh) }

/-- Who a context belongs to. -/
inductive Role where
  | sender | recipient

/-- A context (RFC 9180, 5.2). The sender's only encrypts and the recipient's only decrypts, which its type says. -/
structure Context (role : Role) where
  suite : Suite
  keys : Keys
  /-- The number of the next message. -/
  sequence : Nat := 0

/-- KeySchedule: a context that has seen no message yet (RFC 9180, 5.1). No text has a mode with the sender's key for a function of one step, so there is none. -/
def keySchedule (role : Role) (S : Suite) (mode : Mode) (sharedSecret info psk pskId : ByteArray) : Option (Context role) := do
  guard (arePskInputs mode psk pskId && (S.kdf.isTwoStages || !mode.hasSender))
  return { suite := S, keys := ← combineSecrets S mode sharedSecret info psk pskId }

namespace Context

/-- ComputeNonce: the base nonce with the number of the message added modulo 2 (RFC 9180, 5.2). -/
def nonce {role : Role} (own : Context role) : ByteArray := xor own.keys.baseNonce (ofNatBE own.keys.baseNonce.size own.sequence)

/-- spec 063 FR13: two messages of a context never have the same nonce, for `next` gives no number that the nonce has no room for (RFC 9180, 5.2). -/
theorem nonce_ne {role : Role} {own other : Context role} (keys : own.keys = other.keys) (room : own.sequence < 256 ^ own.keys.baseNonce.size) (otherRoom : other.sequence < 256 ^ own.keys.baseNonce.size)
    (ne : own.sequence ≠ other.sequence) : own.nonce ≠ other.nonce := by
  intro same
  unfold nonce at same
  rw [← keys] at same
  have bytes := xor_left_cancel (size_ofNatBE _ _) (size_ofNatBE _ _) same
  exact ne (by rw [← toNatBE_ofNatBE room, bytes, toNatBE_ofNatBE otherRoom])

/-- IncrementSeq: the context for the next message. There is none after the last number that fits, so that no nonce comes twice, and that last one isn't used (RFC 9180, 5.2). -/
def next {role : Role} (own : Context role) : Option (Context role) :=
  if own.sequence ≥ 2 ^ (8 * own.keys.baseNonce.size) - 1 then none else some { own with sequence := own.sequence + 1 }

/-- The algorithm of a context under its key. -/
def aead? {role : Role} (own : Context role) : Option Aead := do (← own.suite.aead).withKey own.keys.key

/-- ContextS.Seal: the ciphertext of a message, and the context for the next one (RFC 9180, 5.2). -/
def encrypt (own : Context .sender) (aad plaintext : ByteArray) : Option (ByteArray × Context .sender) := do
  let ciphertext ← (← own.aead?).encrypt own.nonce plaintext aad
  return (ciphertext, ← own.next)

/-- ContextR.Open: the plaintext, and the context for the next message. A ciphertext that isn't right leaves the context as it was (RFC 9180, 5.2). -/
def decrypt (own : Context .recipient) (aad ciphertext : ByteArray) : Option (ByteArray × Context .recipient) := do
  let plaintext ← (← own.aead?).decrypt own.nonce ciphertext aad
  return (plaintext, ← own.next)

/-- Context.Export: a secret of so many bytes for somebody else, named by a string (RFC 9180, 5.3): at most 255 digests, and as many as two bytes can say where it's derived in one step. -/
def secretFor {role : Role} (own : Context role) (context : ByteArray) (length : Nat) : Option ByteArray :=
  match own.suite.kdf with
  | .twoStages hash =>
    if context.size ≤ longestExpanded hash own.suite.label.size "sec" then labeledExpand hash own.suite.label own.keys.exporterSecret "sec" context length else none
  | .oneStage derive _ => labeledDerive derive own.suite.label own.keys.exporterSecret "sec" context length

/-- A key and a nonce for an answer, which the text gives as an example (RFC 9180, 9.8). Each context has one pair, so they are for one message. -/
def response {role : Role} (own : Context role) : Option (ByteArray × ByteArray) := do
  return (← own.secretFor "response key".toUTF8 own.suite.keySize, ← own.secretFor "response nonce".toUTF8 own.suite.nonceSize)

/-- The key and the nonce for an answer as the successor of the text makes them: of a secret of the context, the ciphertext of the shared secret and random bytes that go with the answer, so that no pair comes twice when a message does
(see draft-ietf-hpke-hpke, 9.8: EncryptResponse). `name` is what an application calls itself, which the text leaves open. -/
def answerKeys {role : Role} (own : Context role) (name : String) (ciphertext random : ByteArray) : Option (ByteArray × ByteArray) := do
  let (nh, nk, nn) := (own.suite.kdf.size, own.suite.keySize, own.suite.nonceSize)
  guard (random.size = nh)
  let secret ← own.secretFor (name ++ " response").toUTF8 nh
  match own.suite.kdf with
  | .twoStages hash =>
    let key := Hkdf.extract hash (ciphertext ++ random) secret
    return (← Hkdf.expand hash key "key".toUTF8 nk, ← Hkdf.expand hash key "nonce".toUTF8 nn)
  | .oneStage derive _ =>
    let all := derive (secret ++ ciphertext ++ random) (nk + nn)
    return (all.extract 0 nk, all.extract nk (nk + nn))

/-- EncryptResponse: what the recipient answers, which goes to the sender with the random bytes (see draft-ietf-hpke-hpke, 9.8). -/
def encryptAnswer (own : Context .recipient) (name : String) (ciphertext random aad plaintext : ByteArray) : Option ByteArray := do
  let (key, nonce) ← own.answerKeys name ciphertext random
  (← (← own.suite.aead).withKey key).encrypt nonce plaintext aad

/-- The answer as the sender reads it, who has the same context, ciphertext and random bytes (see draft-ietf-hpke-hpke, 9.8). -/
def decryptAnswer (own : Context .sender) (name : String) (ciphertext random aad sealed : ByteArray) : Option ByteArray := do
  let (key, nonce) ← own.answerKeys name ciphertext random
  (← (← own.suite.aead).withKey key).decrypt nonce sealed aad

/-- The context of one side as the other side has it. -/
def mirror {role other : Role} (own : Context role) : Context other := { suite := own.suite, keys := own.keys, sequence := own.sequence }

/-- spec 063 FR13, FR5: what the sender's context encrypts, the recipient's decrypts when it has the same keys and has seen as many messages, and then both are at the same message again. -/
theorem decrypt_encrypt {own next : Context .sender} {aad plaintext ciphertext : ByteArray} (h : own.encrypt aad plaintext = some (ciphertext, next)) :
    (own.mirror : Context .recipient).decrypt aad ciphertext = some (plaintext, next.mirror) := by
  have same : (own.mirror : Context .recipient).aead? = own.aead? := rfl
  have nonce : (own.mirror : Context .recipient).nonce = own.nonce := rfl
  have step : (own.mirror : Context .recipient).next = own.next.map mirror := by
    simp only [Context.next, mirror]
    by_cases last : own.sequence ≥ 2 ^ (8 * own.keys.baseNonce.size) - 1 <;> simp only [last, ite_true, ite_false] <;> rfl
  simp only [Context.encrypt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨cipher, found, sealed, encrypted, after, stepped, rfl, rfl⟩ := h
  simp only [Context.decrypt, same, found, nonce, step, stepped, cipher.decrypt_encrypt encrypted, Option.bind_eq_bind, Option.bind_some, Option.map_some, Option.pure_def]

/-- spec 063 FR13, FR5: the sender reads what the recipient answers. -/
theorem decryptAnswer_encryptAnswer {own : Context .recipient} {name : String} {ciphertext random aad plaintext sealed : ByteArray} (h : own.encryptAnswer name ciphertext random aad plaintext = some sealed) :
    (own.mirror : Context .sender).decryptAnswer name ciphertext random aad sealed = some plaintext := by
  have same : (own.mirror : Context .sender).answerKeys name ciphertext random = own.answerKeys name ciphertext random := rfl
  have suite : (own.mirror : Context .sender).suite = own.suite := rfl
  simp only [Context.encryptAnswer, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨keys, made, named, found, cipher, keyed, encrypted⟩ := h
  simp only [Context.decryptAnswer, same, suite, made, found, keyed, cipher.decrypt_encrypt encrypted, Option.bind_eq_bind, Option.bind_some]

end Context

/-! ## Setting up, and encryption of one message -/

/-- What a mode takes beside the recipient's key: what the application says, a key that both sides have with its name, and the sender's key, a private one for the sender and a public one for the recipient (RFC 9180, 5.1). -/
structure Inputs where
  info : ByteArray := .empty
  psk : ByteArray := .empty
  pskId : ByteArray := .empty
  senderKey : ByteArray := .empty

/-- SetupBaseS, SetupPSKS, SetupAuthS and SetupAuthPSKS: the ciphertext of the shared secret and the sender's context, with the random bytes of the encapsulation (RFC 9180, 5.1.1 to 5.1.4). -/
def setupSender (S : Suite) (mode : Mode) (publicKey random : ByteArray) (own : Inputs := {}) : Option (ByteArray × Context .sender) := do
  let (sharedSecret, ciphertext) ← if mode.hasSender then do (← S.kem.authEncaps) publicKey random own.senderKey else S.kem.encaps publicKey random
  return (ciphertext, ← keySchedule .sender S mode sharedSecret own.info own.psk own.pskId)

/-- SetupBaseR, SetupPSKR, SetupAuthR and SetupAuthPSKR: the recipient's context from that ciphertext (RFC 9180, 5.1.1 to 5.1.4). -/
def setupRecipient (S : Suite) (mode : Mode) (ciphertext privateKey : ByteArray) (own : Inputs := {}) : Option (Context .recipient) := do
  let sharedSecret ← if mode.hasSender then do (← S.kem.authDecaps) privateKey ciphertext own.senderKey else S.kem.decaps privateKey ciphertext
  keySchedule .recipient S mode sharedSecret own.info own.psk own.pskId

/-- spec 063 FR13, FR5: both sides have the same context, where the mechanism gives back the secret that it has encapsulated. -/
theorem setupRecipient_eq {S : Suite} {mode : Mode} {publicKey random privateKey ciphertext sharedSecret : ByteArray} {own : Inputs} (base : mode.hasSender = false)
    (encapsulated : S.kem.encaps publicKey random = some (sharedSecret, ciphertext)) (decapsulated : S.kem.decaps privateKey ciphertext = some sharedSecret) :
    setupRecipient S mode ciphertext privateKey own = (setupSender S mode publicKey random own).map fun (_, sender) => sender.mirror := by
  simp only [setupRecipient, setupSender, base, encapsulated, decapsulated, Bool.false_eq_true, ite_false, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  unfold keySchedule
  simp only [Option.bind_eq_bind, Option.pure_def]
  cases (guard (arePskInputs mode own.psk own.pskId && (S.kdf.isTwoStages || !mode.hasSender)) : Option Unit) with
  | none => rfl
  | some _ => cases combineSecrets S mode sharedSecret own.info own.psk own.pskId <;> rfl

/-- Seal of one message: the ciphertext of the shared secret and that of the message (RFC 9180, 6.1). -/
def encrypt (S : Suite) (mode : Mode) (publicKey random aad plaintext : ByteArray) (own : Inputs := {}) : Option (ByteArray × ByteArray) := do
  let (ciphertext, context) ← setupSender S mode publicKey random own
  return (ciphertext, (← context.encrypt aad plaintext).1)

/-- Open of one message (RFC 9180, 6.1). -/
def decrypt (S : Suite) (mode : Mode) (ciphertext privateKey aad sealed : ByteArray) (own : Inputs := {}) : Option ByteArray := do
  return (← (← setupRecipient S mode ciphertext privateKey own).decrypt aad sealed).1

/-- SendExport: the ciphertext of the shared secret, and a secret that only the recipient has too (RFC 9180, 6.2). -/
def sendExport (S : Suite) (mode : Mode) (publicKey random context : ByteArray) (length : Nat) (own : Inputs := {}) : Option (ByteArray × ByteArray) := do
  let (ciphertext, sender) ← setupSender S mode publicKey random own
  return (ciphertext, ← sender.secretFor context length)

/-- ReceiveExport: that secret from the ciphertext (RFC 9180, 6.2). -/
def receiveExport (S : Suite) (mode : Mode) (ciphertext privateKey context : ByteArray) (length : Nat) (own : Inputs := {}) : Option ByteArray := do
  (← setupRecipient S mode ciphertext privateKey own).secretFor context length

end Crypto.Hpke
