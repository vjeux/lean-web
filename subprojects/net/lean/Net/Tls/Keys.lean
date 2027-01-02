import Crypto.Cipher.Aes
import Crypto.Cipher.Ccm
import Crypto.Cipher.ChaCha20Poly1305
import Crypto.Cipher.Gcm
import Crypto.Kdf.Hkdf
import Net.Gen.Tls.Tls13

/-!
# The keys of TLS 1.3

What RFC 9846 computes from the secrets of a handshake: the transcript hash (4.1), the key schedule (7.1), the keys of each kind
of record (7.3), their next generation (7.2), `Finished` (4.5.3), the binders of pre-shared keys (4.3.11.2), the key of a ticket
(4.7.1) and exporters (7.5). All of it is one function of values each; who keeps a secret and when it is thrown away is for the
connection.
-/

namespace Net.Tls13

open Crypto

/-! ## What carries a handshake -/

/-- What carries the messages of a handshake. They are the same in all three, but for what is said here. -/
inductive Carrier where
  /-- The records of TLS over a stream (RFC 9846, 5). -/
  | records
  /-- The CRYPTO frames of QUIC, which "only carry TLS handshake messages": without records, without `EndOfEarlyData` and
  without the compatibility mode (RFC 9001, 4.1.3, 8.3 and 8.4). -/
  | quic
  /-- The records of DTLS 1.3 in datagrams, with a ClientHello of its own, numbers of versions of its own, and also without
  those two (RFC 9147, 5, 5.3 and 5.6). -/
  | datagrams
deriving DecidableEq, Repr

/-- A hash with the beginning of all labels of the key schedule: "tls13 ", and for DTLS "that label SHALL be "dtls13"" (RFC
9147, 5.9). -/
structure Kdf extends Hash where
  beginning : String

/-- The hash of a cipher suite for one of them. -/
def Carrier.kdf (own : Carrier) (hash : Hash) : Kdf :=
  { hash with beginning := if own == .datagrams then "dtls13" else "tls13 " }

/-! ## Cipher suites -/

/-- What a cipher suite of TLS 1.3 stands for: "A cipher suite defines the pair of the AEAD algorithm and hash algorithm to be
used with HKDF" (RFC 9846, B.4). -/
structure Suite where
  /-- The hash of the transcript and of HKDF. -/
  hash : Kdf
  /-- How many bytes a key has. -/
  keySize : Nat
  /-- How many bytes a nonce has: "The length of the TLS per-record nonce (iv_length) is set to the larger of 8 bytes and N_MIN
  for the AEAD algorithm" (RFC 9846, 5.3), which is 12 for all of these. -/
  ivSize : Nat := 12
  /-- The algorithm under a key; `none` for a key of another length. -/
  aead : (key : Bytes) → Option Aead
  /-- How many records one key may protect: "For AES-GCM, up to 2^24.5 full-size records (about 24 million) may be encrypted
  under a given set of keys", and with ChaCha20 and Poly1305 "the record sequence number would wrap before the safety limit is
  reached" (RFC 9846, 5.5). Of CCM that text says nothing. The one for datagrams does: "[TLS13] does not specify a limit for
  AEAD_AES_128_CCM, but the analysis in Appendix B shows that a limit of 2^23 packets can be used to obtain the same confidentiality
  protection as the limits specified in TLS" (RFC 9147, 4.5.3), which are of no more bytes than a record of TLS has. -/
  mostRecords : Nat

/-- AES in Galois/Counter Mode under a key. -/
def aesGcm (key : Bytes) : Option Aead :=
  (Aes.withKey key).map Gcm.aead

/-- AES in Counter with CBC-MAC mode under a key, with a tag of so many bytes: 16 are AEAD_AES_128_CCM, and 8 are
AEAD_AES_128_CCM_8 (see RFC 9846, B.4). -/
def aesCcm (tag : Nat) (key : Bytes) : Option Aead :=
  (Aes.withKey key).map fun cipher => Ccm.aead cipher 12 tag

/-- ChaCha20 with Poly1305 under a key of 32 bytes. -/
def chaCha20Poly1305 (key : Bytes) : Option Aead :=
  if key.size = 32 then some (ChaCha20Poly1305.aead key) else none

/-- The suites that a client of TLS 1.3 has here, with the labels of what carries it: "A TLS-compliant application MUST
implement the TLS_AES_128_GCM_SHA256 [GCM] cipher suite and SHOULD implement the TLS_AES_256_GCM_SHA384 [GCM] and
TLS_CHACHA20_POLY1305_SHA256 [RFC8439] cipher suites" (RFC 9846, 9.1). The two with CCM are the others that the table has (RFC 9846, B.4).
No list here names them unless somebody asks. No suite of TLS 1.2 is one of TLS 1.3: "cipher suites for TLS 1.2 and lower cannot be used
with TLS 1.3" (RFC 9846, B.4).

The one with a tag of 8 bytes is for records over a stream alone: "TLS_AES_128_CCM_8_SHA256 MUST NOT be used in DTLS without additional
safeguards against forgery" (RFC 9147, 4.5.3), of which there are none here, and "QUIC can use any of the cipher suites defined in [TLS13]
with the exception of TLS_AES_128_CCM_8_SHA256" (RFC 9001, 5.3). -/
def Suite.of (suite : Tls.CipherSuite) (carrier : Carrier := .records) : Option Suite :=
  let (sha256, sha384) := (carrier.kdf .sha256, carrier.kdf .sha384)
  match suite with
  | .TLS_AES_128_GCM_SHA256 => some { hash := sha256, keySize := 16, aead := aesGcm, mostRecords := 23726566 }
  | .TLS_AES_256_GCM_SHA384 => some { hash := sha384, keySize := 32, aead := aesGcm, mostRecords := 23726566 }
  | .TLS_CHACHA20_POLY1305_SHA256 => some { hash := sha256, keySize := 32, aead := chaCha20Poly1305, mostRecords := 2 ^ 64 }
  | .TLS_AES_128_CCM_SHA256 => some { hash := sha256, keySize := 16, aead := aesCcm 16, mostRecords := 2 ^ 23 }
  | .TLS_AES_128_CCM_8_SHA256 =>
    if carrier == .records then some { hash := sha256, keySize := 16, aead := aesCcm 8, mostRecords := 2 ^ 23 } else none
  | _ => none

/-! ## The transcript -/

/-- `Transcript-Hash(M1, M2, ... Mn) = Hash(M1 || M2 || ... || Mn)`: "hashing the concatenation of each included handshake
message, including the handshake message header carrying the handshake message type and length fields, but not including record
layer headers" (RFC 9846, 4.1). Alerts and other records "are not handshake messages and are not included" (RFC 9846, 4.5.3). -/
def transcriptHash (hash : Kdf) (messages : List Bytes) : Bytes :=
  hash.digest (messages.foldl (· ++ ·) .empty)

/-- What stands for the first ClientHello behind a HelloRetryRequest: "the value of ClientHello1 is replaced with a special
synthetic handshake message of handshake type "message_hash" (254) containing Hash(ClientHello1)" (RFC 9846, 4.1). -/
def messageHash (hash : Kdf) (clientHello1 : Bytes) : Bytes :=
  ⟨#[Tls.HandshakeType.message_hash.value.toUInt8, 0, 0, hash.outputSize.toUInt8]⟩ ++ hash.digest clientHello1

/-! ## The key schedule -/

/-- `HKDF-Expand-Label(Secret, Label, Context, Length) = HKDF-Expand(Secret, HkdfLabel, Length)`, where the label is "tls13 "
and `label` (RFC 9846, 7.1), or begins as DTLS has it ("when used with DTLS [RFC9147] that means using the version defined in
[RFC9147], Section 5.9"): "The labels specified in this document are all ASCII strings and do not include a trailing NUL byte."
`none` when it is more than the function gives, or when a label or a context has no room in `HkdfLabel`. [RFC 9001: 5.1/8] -/
def expandLabel (hash : Kdf) (secret : Bytes) (label : String) (context : Bytes) (length : Nat) : Option Bytes := do
  let info ← (HkdfLabel.codec.write { length, label := (hash.beginning ++ label).toUTF8, context }).toOption
  Hkdf.expand hash.toHash secret info length

/-- `Derive-Secret(Secret, Label, Messages) = HKDF-Expand-Label(Secret, Label, Transcript-Hash(Messages), Hash.length)`, with
the hash of the messages (RFC 9846, 7.1). -/
def deriveSecret (hash : Kdf) (secret : Bytes) (label : String) (transcript : Bytes) : Option Bytes :=
  expandLabel hash secret label transcript hash.outputSize

/-- `""` as messages. -/
def noMessages (hash : Kdf) : Bytes :=
  hash.digest .empty

/-- What `0` stands for in the key schedule: "a string of Hash.length bytes set to zero" (RFC 9846, 7.1). -/
def zeros (hash : Kdf) : Bytes :=
  ⟨Array.replicate hash.outputSize 0⟩

/-- The Early Secret: `HKDF-Extract(0, PSK)`. "If a given secret is not available, then the 0-value consisting of a string of
Hash.length bytes set to zeros is used. Note that this does not mean skipping rounds, so if PSK is not in use, Early Secret will
still be HKDF-Extract(0, 0)" (RFC 9846, 7.1). -/
def earlySecret (hash : Kdf) (psk : Option Bytes) : Bytes :=
  Hkdf.extract hash.toHash (zeros hash) (psk.getD (zeros hash))

/-- The next secret of the schedule: `HKDF-Extract` "with the Salt being the current secret state and the Input Keying Material
(IKM) being the new secret to be added", the salt being `Derive-Secret(., "derived", "")` (RFC 9846, 7.1). The Handshake Secret
adds the asymmetric shared secret to the Early Secret, and the Main Secret adds 0 to that one. -/
def nextSecret (hash : Kdf) (secret : Bytes) (added : Option Bytes) : Option Bytes := do
  return Hkdf.extract hash.toHash (← deriveSecret hash secret "derived" (noMessages hash)) (added.getD (zeros hash))

/-- Where a pre-shared key comes from: the label is ""ext binder" for external PSKs (those provisioned outside of TLS) and "res
binder" for resumption PSKs (those provisioned as the resumption secret of a previous handshake)" (RFC 9846, 7.1). -/
inductive PskKind where
  | external
  | resumption
deriving DecidableEq, Repr

/-- `binder_key` (RFC 9846, 7.1). -/
def binderKey (hash : Kdf) (early : Bytes) (kind : PskKind) : Option Bytes :=
  deriveSecret hash early (match kind with | .external => "ext binder" | .resumption => "res binder") (noMessages hash)

/-- The secrets of the Early Secret behind the ClientHello (RFC 9846, 7.1). -/
structure EarlySecrets where
  /-- `client_early_traffic_secret` -/
  client : Bytes
  /-- `early_exporter_secret` -/
  exporter : Bytes
deriving DecidableEq

/-- With the hash of the ClientHello. -/
def EarlySecrets.of (hash : Kdf) (early transcript : Bytes) : Option EarlySecrets := do
  return { client := ← deriveSecret hash early "c e traffic" transcript, exporter :=
           ← deriveSecret hash early "e exp master" transcript }

/-- The secrets of the Handshake Secret (RFC 9846, 7.1). -/
structure HandshakeSecrets where
  /-- `client_handshake_traffic_secret` -/
  client : Bytes
  /-- `server_handshake_traffic_secret` -/
  server : Bytes
deriving DecidableEq

/-- With the hash of `ClientHello...ServerHello`. -/
def HandshakeSecrets.of (hash : Kdf) (handshake transcript : Bytes) : Option HandshakeSecrets := do
  return { client := ← deriveSecret hash handshake "c hs traffic" transcript, server :=
           ← deriveSecret hash handshake "s hs traffic" transcript }

/-- The secrets of the Main Secret behind the server's `Finished` (RFC 9846, 7.1). -/
structure MainSecrets where
  /-- `client_application_traffic_secret_0` -/
  client : Bytes
  /-- `server_application_traffic_secret_0` -/
  server : Bytes
  /-- `exporter_secret` -/
  exporter : Bytes
deriving DecidableEq

/-- With the hash of `ClientHello...server Finished`. -/
def MainSecrets.of (hash : Kdf) (main transcript : Bytes) : Option MainSecrets := do
  return { client := ← deriveSecret hash main "c ap traffic" transcript, server :=
           ← deriveSecret hash main "s ap traffic" transcript,
           exporter := ← deriveSecret hash main "exp master" transcript }

/-- `resumption_secret`, with the hash of `ClientHello...client Finished` (RFC 9846, 7.1). -/
def resumptionSecret (hash : Kdf) (main transcript : Bytes) : Option Bytes :=
  deriveSecret hash main "res master" transcript

/-- The pre-shared key of a ticket: `HKDF-Expand-Label(resumption_secret, "resumption", ticket_nonce, Hash.length)`, so that
"each ticket" has another one (RFC 9846, 4.7.1). -/
def ticketKey (hash : Kdf) (resumption nonce : Bytes) : Option Bytes :=
  expandLabel hash resumption "resumption" nonce hash.outputSize

/-- `application_traffic_secret_N+1 = HKDF-Expand-Label(application_traffic_secret_N, "traffic upd", "", Hash.length)` (RFC
9846, 7.2). -/
def nextTrafficSecret (hash : Kdf) (secret : Bytes) : Option Bytes :=
  expandLabel hash secret "traffic upd" .empty hash.outputSize

/-! ## What the secrets are for -/

/-- The keys of one direction, from the secret for its kind of data (RFC 9846, 7.3): `[sender]_write_key` and
`[sender]_write_iv`. -/
structure TrafficKeys where
  key : Bytes
  iv : Bytes
deriving DecidableEq

/-- `HKDF-Expand-Label(Secret, "key", "", key_length)` and `HKDF-Expand-Label(Secret, "iv", "", iv_length)` (RFC 9846, 7.3). -/
def TrafficKeys.of (suite : Suite) (secret : Bytes) : Option TrafficKeys := do
  return { key := ← expandLabel suite.hash secret "key" .empty suite.keySize, iv :=
           ← expandLabel suite.hash secret "iv" .empty suite.ivSize }

/-- `verify_data = HMAC(finished_key, Transcript-Hash(Handshake Context, Certificate*, CertificateVerify*))` with `finished_key
= HKDF-Expand-Label(BaseKey, "finished", "", Hash.length)` (RFC 9846, 4.5.3): "HMAC [RFC2104] uses the Hash algorithm for the
handshake." The base key is the handshake traffic secret of who sends it, the application traffic secret behind the handshake,
or the binder key (RFC 9846, 4.5; RFC 9846, 4.3.11.2). -/
def verifyData (hash : Kdf) (baseKey transcript : Bytes) : Option Bytes := do
  return hmac hash.toHash (← expandLabel hash baseKey "finished" .empty hash.outputSize) transcript

/-- The inner stage of an exporter, which is one for each label: `Derive-Secret(Secret, label, "")` (RFC 9846, 7.5). -/
def exporterStage (hash : Kdf) (secret : Bytes) (label : String) : Option Bytes :=
  deriveSecret hash secret label (noMessages hash)

/-- `TLS-Exporter(label, context_value, key_length) = HKDF-Expand-Label(Derive-Secret(Secret, label, ""), "exporter",
Hash(context_value), key_length)`. "If no context is provided, the context_value is zero length. Consequently, providing no
context computes the same value as providing an empty context" (RFC 9846, 7.5). -/
def exporter (hash : Kdf) (secret : Bytes) (label : String) (context : Bytes := .empty) (length : Nat) : Option Bytes := do
  expandLabel hash (← exporterStage hash secret label) "exporter" (hash.digest context) length

end Net.Tls13
