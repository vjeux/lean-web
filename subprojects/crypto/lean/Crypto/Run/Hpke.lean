import Crypto.Hpke.Context
import Crypto.Run.Request

/-!
# Key encapsulation and HPKE

Mechanisms by their names or by HPKE's numbers, and HPKE with every value that its texts print between the input and the output.
-/

namespace Crypto.Run

open Protocol (Json)
open Request
open Crypto.Hpke (Mechanism Mode Suite Inputs Context Role)

/-! ## Key encapsulation -/

/-- A mechanism by a name: a hybrid one, one of them in another framework, with `universal`, or HPKE's by its number. -/
def mechanismOf (r : Json) : Except String Kem := do
  if (r.field? "kem").isSome then
    let id ← nat r "kem"
    let some own := Hpke.mechanisms.find? (·.id = id) | throw s!"no mechanism with the number {id}"
    return own.toKem
  let name ← string r "name"
  match Hybrid.named.lookup name with
  | some own => return { own with isUniversal := flag r "universal" }.kem
  | none => throw s!"no mechanism `{name}`"

/-- What is asked of a mechanism: a key pair from a seed, the public key of a private one, an encapsulation with random bytes that are given, and the secret of a ciphertext (draft-irtf-cfrg-hybrid-kems, 4.1). -/
def encapsulation (r : Json) : Answer := do
  let K ← mechanismOf r
  match ← string r "ask" with
  | "key pair" => match K.deriveKeyPair (← bytes r "seed") with
    | some (own, other) => return .obj [("private", .ofHex own), ("public", .ofHex other)]
    | none => return failed "no key pair"
  | "public key" => return value? "public" (K.publicOf (← bytes r "private")) "no private key"
  | "encapsulate" => match K.encaps (← bytes r "public") (← bytes r "random") with
    | some (secret, ciphertext) => return .obj [("secret", .ofHex secret), ("ciphertext", .ofHex ciphertext)]
    | none => return failed "no public key"
  | "decapsulate" => return value? "secret" (K.decaps (← bytes r "private") (← bytes r "ciphertext")) "no secret"
  | "sizes" => return .obj [("seed", .num K.seedSize), ("public", .num K.publicSize), ("private", .num K.privateSize), ("ciphertext", .num K.ciphertextSize), ("secret", .num K.secretSize), ("random", .num K.randomSize)]
  | other => throw s!"nothing called `{other}` to ask of a mechanism"

/-- The keys of the two parts of a hybrid mechanism, and the secret by them when they are given in place of a seed (draft-irtf-cfrg-hybrid-kems, 5.1.1 and 5.2). -/
def hybridParts (r : Json) : Answer := do
  let name ← string r "name"
  let some H := Hybrid.named.lookup name | throw s!"no hybrid mechanism `{name}`"
  if (r.field? "ciphertext").isSome then
    let own : Hybrid.Keys := { publicPq := ← bytes r "first public", publicT := ← bytes r "second public", privatePq := ← bytes r "first private", privateT := ← bytes r "second private" }
    return value? "secret" (H.decapsWith own (← bytes r "ciphertext")) "no secret"
  match H.expand (← bytes r "seed") with
  | some own => return .obj [("first private", .ofHex own.privatePq), ("second private", .ofHex own.privateT), ("first public", .ofHex own.publicPq), ("second public", .ofHex own.publicT)]
  | none => return failed "no keys"

/-! ## HPKE -/

def suiteOf (r : Json) : Except String Suite := do
  let (kem, kdf, aead) := (← nat r "kem", ← nat r "kdf", ← nat r "aead")
  let some own := Hpke.suite? kem kdf aead | throw s!"no suite {kem}, {kdf}, {aead}"
  match nat? r "curve seed" with
  | some size => return { own with kem := Hpke.ofKem kem (Hybrid.mlKem768P256 size).kem }
  | none => return own

def modeOf (r : Json) : Except String Mode := do
  let n := (nat? r "mode").getD 0
  let some own := Mode.all[n]? | throw s!"no mode {n}"
  return own

/-- Bytes that need not be there. -/
def bytesOr (r : Json) (name : String) : Except String ByteArray := if (r.field? name).isSome then bytes r name else return .empty

def inputsOf (r : Json) (senderKey : String) : Except String Inputs := do
  return { info := ← bytesOr r "info", psk := ← bytesOr r "psk", pskId := ← bytesOr r "psk id", senderKey := ← bytesOr r senderKey }

/-- The key pair of an input, with the private key as it was derived and as it is written (RFC 9180, 7.1.2 and 7.1.3). -/
def hpkeKeyPair (r : Json) : Answer := do
  let id ← nat r "kem"
  let some K := Hpke.mechanisms.find? (·.id = id) | throw s!"no mechanism with the number {id}"
  -- What the counter gives on the way to it, which the sizes of P-256 are for (see draft-ietf-hpke-hpke, D.1).
  if let some counter := nat? r "counter" then
    let found := Hpke.candidate (.twoStages .sha256) (Hpke.suiteOfKem id) (← bytes r "input") Curves.P256.n 32 counter
    return .obj [("candidate", .ofHex (found.getD .empty)), ("refused", .bool (found.any fun own => toNatBE own = 0 || toNatBE own ≥ Curves.P256.n))]
  match K.deriveKeyPair (← bytes r "input") with
  | some (own, other) =>
    -- A vector has one of the two forms, and says which one it has.
    let given := (r.field? "private").bind Json.hex?
    let has := given.all [own, K.serializePrivate own].contains
    return .obj [("private", .ofHex own), ("written", .ofHex (K.serializePrivate own)), ("public", .ofHex other), ("has", .bool has)]
  | none => return failed "DeriveKeyPairError"

/-- The values of a context (RFC 9180, 5.1). -/
def shownKeys {role : Role} (own : Context role) : List (String × Json) :=
  [("key", .ofHex own.keys.key), ("base nonce", .ofHex own.keys.baseNonce), ("exporter secret", .ofHex own.keys.exporterSecret)]

/-- The secrets that a request wants of a context, each by its own context and length (RFC 9180, 5.3). -/
def exported {role : Role} (r : Json) (own : Context role) : Except String (List (String × Json)) := do
  let some wanted := (r.field? "exports").bind Json.arr? | return []
  let all ← wanted.mapM fun one => do
    match own.secretFor (← bytes one "context") (← nat one "size") with
    | some secret => return Json.ofHex secret
    | none => return .null
  return [("exports", .arr all)]

/-- The recipient's side of a request: each message in its order, with the plaintext or null where it isn't right, which leaves the context as it was (RFC 9180, 5.2). -/
def received (r : Json) : Except String (List Json) := do
  let some all := (r.field? "messages").bind Json.arr? | return []
  let some context := Hpke.setupRecipient (← suiteOf r) (← modeOf r) (← bytes r "ciphertext") (← bytes r "private") (← inputsOf r "sender public") | return []
  go (if let some n := nat? r "from" then { context with sequence := n } else context) all
where
  go (context : Context .recipient) : List Json → Except String (List Json)
    | [] => return []
    | one :: more => do
      match context.decrypt (← bytes one "aad") (← bytes one "text") with
      | some (plaintext, next) => return .ofHex plaintext :: (← go next more)
      | none => return .null :: (← go context more)

/-- The sender's side: each message in its order (RFC 9180, 5.2). -/
def sent (context : Context .sender) : List Json → Except String (List Json)
  | [] => return []
  | one :: more => do
    match context.encrypt (← bytes one "aad") (← bytes one "text") with
    | some (ciphertext, next) => return .ofHex ciphertext :: (← sent next more)
    | none => return .null :: (← sent context more)

/-- The sender's context from the recipient's public key: the ciphertext, every value on the way, the messages from a number on, and exported secrets (RFC 9180, 5). -/
def hpkeSender (r : Json) : Answer := do
  let (S, mode, own) := (← suiteOf r, ← modeOf r, ← inputsOf r "sender private")
  let (publicKey, random) := (← bytes r "public", ← bytes r "random")
  let some (ciphertext, context) := Hpke.setupSender S mode publicKey random own | return failed "no context"
  let shared := if mode.hasSender then S.kem.authEncaps.bind fun encaps => encaps publicKey random own.senderKey else S.kem.encaps publicKey random
  let schedule := match S.kdf, shared with
    | .twoStages h, some (secret, _) => [("schedule context", Json.ofHex (Hpke.scheduleContext S h mode own.info own.pskId)), ("secret", .ofHex (Hpke.labeledExtract h S.label secret "secret" own.psk))]
    | _, _ => []
  let started := if let some n := nat? r "from" then { context with sequence := n } else context
  let messages := ((r.field? "messages").bind Json.arr?).getD []
  return .obj ([("ciphertext", .ofHex ciphertext), ("shared secret", .ofHex ((shared.map (·.1)).getD .empty)), ("nonce", .ofHex started.nonce)] ++ schedule ++ shownKeys context ++
    [("sent", .arr (← sent started messages))] ++ (← exported r context))

/-- The recipient's context from that ciphertext: the same values, and what the messages say. -/
def hpkeRecipient (r : Json) : Answer := do
  let some context := Hpke.setupRecipient (← suiteOf r) (← modeOf r) (← bytes r "ciphertext") (← bytes r "private") (← inputsOf r "sender public") | return failed "no context"
  return .obj (shownKeys context ++ [("received", .arr (← received r))] ++ (← exported r context))

/-- One message, or one exported secret, with a context of its own (RFC 9180, 6), and the key and nonce for an answer (9.8). -/
def hpkeOnce (r : Json) : Answer := do
  let (S, mode) := (← suiteOf r, ← modeOf r)
  match ← string r "ask" with
  | "encrypt" => match Hpke.encrypt S mode (← bytes r "public") (← bytes r "random") (← bytesOr r "aad") (← bytes r "text") (← inputsOf r "sender private") with
    | some (ciphertext, sealed) => return .obj [("ciphertext", .ofHex ciphertext), ("text", .ofHex sealed)]
    | none => return failed "nothing encrypted"
  | "decrypt" => return value? "text" (Hpke.decrypt S mode (← bytes r "ciphertext") (← bytes r "private") (← bytesOr r "aad") (← bytes r "text") (← inputsOf r "sender public")) "nothing decrypted"
  | "send a secret" => match Hpke.sendExport S mode (← bytes r "public") (← bytes r "random") (← bytesOr r "context") (← nat r "size") (← inputsOf r "sender private") with
    | some (ciphertext, secret) => return .obj [("ciphertext", .ofHex ciphertext), ("secret", .ofHex secret)]
    | none => return failed "no secret"
  | "receive a secret" => return value? "secret" (Hpke.receiveExport S mode (← bytes r "ciphertext") (← bytes r "private") (← bytesOr r "context") (← nat r "size") (← inputsOf r "sender public")) "no secret"
  | "answer" => match (Hpke.setupRecipient S mode (← bytes r "ciphertext") (← bytes r "private") (← inputsOf r "sender public")).bind (·.response) with
    | some (key, nonce) => return .obj [("key", .ofHex key), ("nonce", .ofHex nonce)]
    | none => return failed "no key"
  | "encrypt an answer" => return value? "text" ((Hpke.setupRecipient S mode (← bytes r "ciphertext") (← bytes r "private") (← inputsOf r "sender public")).bind
      (·.encryptAnswer (← string r "application") (← bytes r "ciphertext") (← bytes r "answer random") (← bytesOr r "aad") (← bytes r "text"))) "nothing encrypted"
  | "decrypt an answer" =>
    let some (ciphertext, sender) := Hpke.setupSender S mode (← bytes r "public") (← bytes r "random") (← inputsOf r "sender private") | return failed "no context"
    return value? "text" (sender.decryptAnswer (← string r "application") ciphertext (← bytes r "answer random") (← bytesOr r "aad") (← bytes r "text")) "nothing decrypted"
  | other => throw s!"nothing called `{other}` to ask of HPKE"

def ofEncapsulation : List (String × (Json → Answer)) :=
  [("encapsulation", encapsulation), ("hybrid parts", hybridParts), ("hpke key pair", hpkeKeyPair), ("hpke sender", hpkeSender), ("hpke recipient", hpkeRecipient), ("hpke once", hpkeOnce)]

end Crypto.Run
