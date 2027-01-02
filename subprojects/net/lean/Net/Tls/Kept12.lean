import Net.Tls.Greeting
import Net.Tls.Hello12

/-!
# What a server of TLS 1.2 keeps of a session

A session goes on by its ID, for which the server keeps its state, or by a ticket, which has that state in it, sealed (RFC 5077). The ticket
is as RFC 5077, 4 recommends it: what stands in it is under AES in CBC mode and a MAC, whose keys have a name, and go after a time. What
else belongs to a session here stands behind the structure of that text: the extensions that it was made with, for "[o]ther TLS extensions
may require the inclusion of additional data in the StatePlaintext structure" (RFC 5077, 4).
-/

namespace Net.Tls12

open Crypto
open Net.Tls13 (Failure extension?)

/-- The state of a session, as a server keeps it (RFC 5246, 7): "The structure StatePlaintext stores the TLS session state including the
master_secret" (RFC 5077, 4). -/
structure Kept where
  /-- Empty for one that is in a ticket. -/
  id : Bytes := .empty
  state : StatePlaintext
  /-- Those of its ClientHello that belong to it: the name of the server (RFC 6066, 3), a length of fragments that was agreed on (RFC 6066,
  4), and the extended master secret: peers "need to differentiate between sessions that use legacy and extended master secrets by
  adding a flag to the session state" (RFC 7627, 5.4). -/
  extensions : List Tls.Extension := []
deriving DecidableEq

def Kept.suite (own : Kept) : Tls.CipherSuite := own.state.cipher_suite

def Kept.master (own : Kept) : Bytes := own.state.master_secret

def Kept.isExtended (own : Kept) : Bool := (extension? .extended_master_secret own.extensions).isSome

/-- The `server_name` of the ClientHello that the session was made with. -/
def Kept.serverName (own : Kept) : Option Bytes := extension? .server_name own.extensions

/-- How long its records are at most, where that was agreed on: "The negotiated length applies for the duration of the session including
session resumptions" (RFC 6066, 4). -/
def Kept.fragment (own : Kept) : Option Nat :=
  (extension? .max_fragment_length own.extensions).bind fun data => (Tls13.fragmentLengthOf data).toOption

/-- The certificates that the client has shown: "a certificate list is included in case of public-key-based authentication" (RFC 5077,
4). -/
def Kept.chain (own : Kept) : List Bytes :=
  match own.state.client_identity.variant with
  | .certificate_based chain => chain
  | _ => []

/-- The same as `ClientIdentity` has it, which "contains the authentication type of the client used in the initial exchange" (RFC 5077,
4). -/
def identityOf (chain : List Bytes) : ClientIdentity :=
  if chain.isEmpty then { client_authentication_type := .anonymous, variant := .anonymous }
  else { client_authentication_type := .certificate_based, variant := .certificate_based chain }

/-- Whether it can still go on, `now` in milliseconds: "The timestamp within this structure allows the TLS server to expire tickets" (RFC
5077, 4). "Servers determine the acceptable lifetime based on the operational and security requirements of the environments in which they
are deployed" (RFC 5077, 5.6), which is `most`, in seconds; 24 hours is what RFC 5246, F.1.4 suggests as the limit. -/
def Kept.isAlive (own : Kept) (now : Nat) (most : Nat := 86400) : Bool :=
  own.state.timestamp ≤ now / 1000 && now / 1000 - own.state.timestamp ≤ most &&
    own.state.protocol_version == version && own.state.compression_method == .null

/-! ## Sessions by their IDs -/

/-- The cache of a server. -/
abbrev Sessions := List Kept

/-- The session with an ID that a client says, if the server has it. What the ID itself is says nothing of the session: "servers MUST NOT
place confidential information in session identifiers or let the contents of fake session identifiers cause any breach of security"
(RFC 5246, 7.4.1.2), and here it is random and only compared. -/
def Sessions.session? (own : Sessions) (id : Bytes) (now : Nat) : Option Kept :=
  if id.size = 0 then none else own.find? fun one => one.id == id && one.isAlive now

/-- With one more, and without those whose time is over. -/
def Sessions.keep (own : Sessions) (one : Kept) (now : Nat) : Sessions :=
  one :: own.filter fun old => old.isAlive now && old.id != one.id

/-- Without one whose connection has failed: "Servers and clients MUST forget any session-identifiers, keys, and secrets associated with a
failed connection" (RFC 5246, 7.2.2). -/
def Sessions.forget (own : Sessions) (id : Bytes) : Sessions :=
  own.filter (·.id != id)

/-! ## Tickets -/

/-- The keys that protect tickets, "one 128-bit key for Advanced Encryption Standard (AES) [AES] in Cipher Block Chaining (CBC) mode [CBC]
encryption and one 256-bit key for HMAC-SHA-256" (RFC 5077, 4), where the first has 256 bits here: "A strong cipher MUST be used when encrypting the
ticket (at least as strong as the main TLS cipher suite)" (RFC 9325, 3.4), and there are suites with such keys. They come with their name, which "serves to identify a particular set of keys used to
protect the ticket". All three are random, and "[t]he keys should not be used for any purpose other than generating and verifying tickets"
(RFC 5077, 5.5). -/
structure TicketKeys where
  name : Bytes
  cipher : Bytes
  mac : Bytes
  /-- When they were made, in milliseconds. -/
  made : Nat := 0
deriving DecidableEq

/-- The keys in 80 random bytes: "One possibility is to generate new random keys and key_name every time the server is started" (RFC 5077,
4). -/
def TicketKeys.of (random : Bytes) (made : Nat) : Option TicketKeys :=
  if random.size = 80 then some { name := random.extract 0 16, cipher := random.extract 16 48, mac := random.extract 48 80, made }
  else none

/-- What a ticket has inside. -/
def Kept.codec : Codec (StatePlaintext × List Tls.Extension) :=
  StatePlaintext.codec.and fun _ => (Whole.many Tls.Extension.codec).counted 2 0 (2 ^ 16 - 1)

/-- "The Message Authentication Code (MAC) is calculated using HMAC-SHA-256 over key_name (16 octets) and IV (16 octets), followed by the
length of the encrypted_state field (2 octets) and its contents (variable length)" (RFC 5077, 4). -/
def TicketKeys.macOf (own : TicketKeys) (iv encrypted : Bytes) : Bytes :=
  hmac .sha256 own.mac (own.name ++ iv ++ ofNatBE 2 encrypted.size ++ encrypted)

/-- A session as a ticket: "The actual state information in encrypted_state is encrypted using 128-bit AES in CBC mode with the given IV"
(RFC 5077, 4), which is 16 random bytes, and here with 256 bits (`TicketKeys`). "Tickets must be authenticated and encrypted to prevent modification or eavesdropping by an
attacker" (RFC 5077, 5). `none` for a vector of another length, and for a state that has no room in a ticket. -/
def TicketKeys.seal (own : TicketKeys) (iv : Bytes) (session : Kept) : Option Bytes := do
  guard (iv.size = 16)
  let inside ← (Kept.codec.write (session.state, session.extensions)).toOption
  let cipher ← Aes.withKey own.cipher
  let encrypted := Cbc.encryptPadded cipher (Block.read iv 0) inside
  (ticket.codec.write { key_name := own.name, iv, encrypted_state := encrypted, mac := own.macOf iv encrypted }).toOption

/-- The session in a ticket of these keys. Its name "helps the server efficiently reject tickets that it did not issue" (RFC 5077, 5.4), and
then its MAC is looked at before anything inside is: "the implementation should verify the integrity of the ticket before using the
contents" (RFC 5077, 5.1), so nobody gets in with "a large number of tickets" (RFC 5077, 5.4) further than one MAC each. -/
def TicketKeys.open? (own : TicketKeys) (bytes : Bytes) : Option Kept := do
  let sealed ← (ticket.codec.parse bytes).toOption
  guard (sealed.key_name == own.name)
  guard (own.macOf sealed.iv sealed.encrypted_state == sealed.mac)
  let cipher ← Aes.withKey own.cipher
  let inside ← Cbc.decryptPadded cipher (Block.read sealed.iv 0) sealed.encrypted_state
  let (state, extensions) ← (Kept.codec.parse inside).toOption
  return { state, extensions }

theorem toOption_eq_some {α ε : Type} {r : Except ε α} {a : α} : r.toOption = some a ↔ r = .ok a := by
  cases r <;> simp [Except.toOption]

/-- spec 069 FR10, spec 069 FR23: a ticket gives back the session that was sealed in it, under the keys that have sealed it. -/
theorem opens_what_it_sealed {own : TicketKeys} {iv bytes : Bytes} {session : Kept} (h : own.seal iv session = some bytes) :
    own.open? bytes = some { session with id := .empty } := by
  simp only [TicketKeys.seal, Option.bind_eq_bind, Option.bind_eq_some_iff, toOption_eq_some] at h
  obtain ⟨_, _, inside, written, cipher, hasCipher, h⟩ := h
  have parsed := (codecs_round_trip _ _ _).mp h
  have back := (codecs_round_trip _ _ _).mp written
  simp [TicketKeys.open?, parsed, back, hasCipher, Except.toOption, Cbc.decryptPadded_encryptPadded, guard]

/-- The keys of a server: the newest ones seal, and all of them open, for "[t]he keys should be changed regularly" (RFC 5077, 5.5). -/
structure TicketVault where
  keys : List TicketKeys := []
  /-- After how many milliseconds new keys come, and after how many old ones go. -/
  changes : Nat := 43200000
  ends : Nat := 172800000
deriving DecidableEq

/-- Whether new keys are due, for which whoever runs the server gives random bytes. -/
def TicketVault.needsKeys (own : TicketVault) (now : Nat) : Bool :=
  own.keys.head?.all fun one => one.made + own.changes ≤ now

/-- With new keys, and without those whose time is over. -/
def TicketVault.change (own : TicketVault) (new : TicketKeys) (now : Nat) : TicketVault :=
  { own with keys := new :: own.keys.filter fun one => now < one.made + own.ends }

/-- A session as a ticket, under the newest keys. -/
def TicketVault.seal (own : TicketVault) (iv : Bytes) (session : Kept) : Option Bytes := do
  (← own.keys.head?).seal iv session

/-- The session in a ticket, if the keys are still there and its time is not over: "A server MAY treat a ticket as valid for a shorter or
longer period of time than what is stated in the ticket_lifetime_hint" (RFC 5077, 3.3). -/
def TicketVault.open? (own : TicketVault) (bytes : Bytes) (now : Nat) : Option Kept :=
  (own.keys.findSome? fun one => if now < one.made + own.ends then one.open? bytes else none).filter (·.isAlive now)

end Net.Tls12
