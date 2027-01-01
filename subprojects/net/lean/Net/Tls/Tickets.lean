import Net.Tls.Greeting

/-!
# The tickets of a server of TLS 1.3, its cookies, and early data that come twice

What a server keeps of a ticket (RFC 9846, 4.7.1), and what it asks before it takes early data: whether the ClientHello is as old as
it says (RFC 9846, 8.3), and whether it has come before (RFC 9846, 8.2). A ticket here is a key of a database: "It MAY be either a
database lookup key or a self-encrypted and self-authenticated value" (RFC 9846, 4.7.1). All times are in milliseconds.
-/

namespace Net.Tls13

open Crypto

/-- What a server knows of a key. -/
structure Known where
  key : PreShared
  /-- When it was made, with the time that a message needs there and back: "adjusted_creation_time = creation_time + estimated_RTT"
  (RFC 9846, 8.3). Nobody asks for that of a key from outside. -/
  created : Nat := 0
  /-- The certificates of the client in the connection that it comes from, its own first. -/
  chain : List CertificateEntry := []
deriving DecidableEq

/-- The age that a ClientHello says for a ticket: "subtracting ticket_age_add from PskIdentity.obfuscated_ticket_age modulo 2^32" (RFC
9846, 4.3.10). -/
def Known.ageIn (own : Known) (identity : PskIdentity) : Nat :=
  (identity.obfuscated_ticket_age + 2 ^ 32 - own.key.ageAdd % 2 ^ 32) % 2 ^ 32

/-- "expected_arrival_time = adjusted_creation_time + clients_ticket_age" (RFC 9846, 8.3). `none` for a key from outside: "For identities
established externally, an obfuscated_ticket_age of 0 SHOULD be used, and servers MUST ignore the value" (RFC 9846, 4.3.11), so nothing
says when such a ClientHello was sent, and nobody can tell whether its early data have come before. -/
def Known.expected (own : Known) (identity : PskIdentity) : Option Nat :=
  if own.key.kind == .external then none else some (own.created + own.ageIn identity)

/-- Whether a ticket can still be used: no longer than its server has said, "regardless of the ticket_lifetime" never for more than 7
days, and "[a] server MAY treat a ticket as valid for a shorter period of time than what is stated in the ticket_lifetime" (RFC 9846,
4.7.1), which is `most`. Keys from outside do not age. And no key that goes from one connection to the next lives longer than `total`
behind the last signature: "It is RECOMMENDED that implementations place limits on the total lifetime of such keying material" (RFC
9846, 4.7.1). -/
def Known.isAlive (own : Known) (now : Nat) (most total : Nat := 604800000) : Bool :=
  own.key.kind == .external || own.key.isAlive (now - own.created) && now - own.created ≤ most && now - own.key.signedAt ≤ total

/-! ## The database -/

/-- The tickets that a server has given and that nobody has used. -/
abbrev Tickets := List Known

/-- The keys of a ClientHello that the server knows, each with its place there. "Any unknown PSKs (e.g., ones not in the PSK database
or encrypted with an unknown key) SHOULD simply be ignored" (RFC 9846, 4.3.11). -/
def Tickets.known (own : Tickets) (greeting : Greeting) (now : Nat) : List (Nat × Known) :=
  greeting.keys.identities.zipIdx.filterMap fun (identity, place) =>
    (own.find? fun one => one.key.identity == identity.identity && one.isAlive now).map (place, ·)

/-- Without one that was used: "The simplest form of anti-replay defense is for the server to only allow each session ticket to be
used once. For instance, the server can maintain a database of all outstanding valid tickets, deleting each ticket from the database
as it is used" (RFC 9846, 8.1), also those whose time is over. A key from outside stays. -/
def Tickets.use (own : Tickets) (used : PreShared) (now : Nat) : Tickets :=
  own.filter fun one => one.isAlive now && (one.key.kind == .external || one.key.identity != used.identity)

/-- Without the tickets of a connection that failed: "Servers and clients MUST forget the secret values and keys established in failed
connections, with the exception of the PSKs associated with session tickets, which SHOULD be discarded if possible" (RFC 9846, 6). -/
def Tickets.forget (own : Tickets) (failed : List PreShared) : Tickets :=
  own.filter fun one => !failed.contains one.key

/-! ## Cookies -/

/-- The cookie of a server that keeps nothing of a ClientHello (RFC 9846, 4.3.2): the hash of that, `first`, with the suite and the group of
the HelloRetryRequest, "protected with some suitable integrity protection algorithm", which is HMAC with SHA-256 here, under a key that
only the server has. `about` is what else the cookie is for, as the address of the client. -/
def sealCookie (key about first : Bytes) (suite : Tls.CipherSuite) (group : Option Tls.NamedGroup) : Bytes :=
  let said := ofNatBE 2 suite.value ++ ofNatBE 2 (group.elim 0 (·.value)) ++ first
  said ++ hmac Hash.sha256 key (ofNatBE 2 about.size ++ about ++ said)

/-- What such a cookie says, if it is one of this server's: the hash, the suite and the group (`Stock.before`). -/
def openCookie? (key about cookie : Bytes) : Option (Bytes × Tls.CipherSuite × Option Tls.NamedGroup) := do
  guard (36 ≤ cookie.size)
  let first := cookie.extract 4 (cookie.size - 32)
  let suite : Tls.CipherSuite := ⟨toNatBE (cookie.extract 0 2)⟩
  let group := toNatBE (cookie.extract 2 4)
  let group : Option Tls.NamedGroup := if group = 0 then none else some ⟨group⟩
  guard (sealCookie key about first suite group == cookie)
  return (first, suite, group)

/-! ## Early data that come twice -/

/-- What a server remembers of the ClientHellos whose early data it has taken: "a server can instead record ClientHellos within a
given time window" (RFC 9846, 8.2). -/
structure Replays where
  /-- How far the time of a ClientHello may be from the one that was expected: "windows on the order of ten seconds" (RFC 9846, 8.3).
  -/
  window : Nat := 10000
  /-- When the server has started: "When implementations are freshly started, they SHOULD reject 0-RTT as long as any portion of their
  recording window overlaps the startup time" (RFC 9846, 8.2). -/
  started : Nat := 0
  /-- The binders, each with the time that was expected. -/
  seen : List (Bytes × Nat) := []
deriving DecidableEq, Repr

/-- Whether early data can be taken that come `now` and were expected at another time, by the binder that was found right: "The server
MUST derive the storage key only from validated sections of the ClientHello" (RFC 9846, 8.2); and what it remembers then, "for as long
as the expected_arrival_time is inside the window". `none` where "they differ by more than a certain amount" (RFC 9846, 8.3), at the
beginning of the server, and when the same one has come before: then the server "accepts the PSK but rejects 0-RTT" (RFC 9846, 8.2).
So each of them is taken once: "The server MUST ensure that any instance of it […] would accept 0-RTT for the same 0-RTT handshake at
most once" (RFC 9846, 8). -/
def Replays.take (own : Replays) (now expected : Nat) (binder : Bytes) : Option Replays := do
  let isNear (one : Nat) : Bool := one ≤ now + own.window && now ≤ one + own.window
  guard (isNear expected && own.started + 2 * own.window ≤ now)
  let seen := own.seen.filter fun (_, one) => now ≤ one + own.window
  guard !(seen.any (·.1 == binder))
  return { own with seen := (binder, expected) :: seen }

end Net.Tls13
