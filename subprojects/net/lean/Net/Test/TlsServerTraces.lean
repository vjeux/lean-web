import Net.Test.TlsClient
import Net.Tls.ServerConnection

/-!
# A server in the connections of RFC 8448

The server of `Net.Tls` answers the five ClientHellos that RFC 8448 prints with the random numbers and the key that it prints, gets the
records of the client, and has to send, byte for byte, those of the server.
-/

namespace Net.Test.TlsServerTraces

open Compression (hex)
open Net.Tls13 hiding Step
open Net.Examples.Rfc8448 Net.Test.TlsTraces Net.Test.TlsClient

/-- The key of the server in four of the connections (RFC 8448, 2), from its primes. -/
def key : Crypto.Rsa.PrivateKey :=
  let number (name : String) : Nat := Crypto.toNatBE ((Net.Examples.Rfc8448.serverKey.lookup name).getD .empty)
  .crt (number "prime1") (number "prime2") (number "exponent1") (number "exponent2") (number "coefficient") []

/-- spec 069 FR2, FR10: the eight numbers of the key are one key: its modulus is the product of its primes, its exponents and its
coefficient are those of its primes, it is the key that the test of the client has, and it opens what the public one closes. -/
def key_of_rfc8448 : Bool :=
  let number (name : String) : Nat := Crypto.toNatBE ((Net.Examples.Rfc8448.serverKey.lookup name).getD .empty)
  let (n, e, d, p, q) := (number "modulus (public)", number "public exponent", number "private exponent", number "prime1", number "prime2")
  n == p * q && key.modulus == n && Net.Test.TlsClient.serverKey == .rsa { n, e } && number "exponent1" == d % (p - 1) &&
    number "exponent2" == d % (q - 1) && number "coefficient" * q % p == 1 && e * d % (p - 1) == 1 && e * d % (q - 1) == 1 &&
    Net.Examples.Rfc8448.serverKey.length == 8

#guard key_of_rfc8448

/-- A message of the server that is not under the name of its step, by its type. -/
def messageOf (steps : List Step) (what : String) (skip : Nat := 0) : Option Handshake.Variant := do
  let step ← ((steps.filter (·.side == "server")).filter (·.what == s!"construct {what} handshake message"))[skip]?
  match (Handshake.received 32 .X509).parse ((step.values.head?.map (·.2)).getD .empty) with
  | .ok own => some own.variant
  | .error _ => none

/-- What this server speaks: that of RFC 8448 has the groups that stand in its `EncryptedExtensions`, a limit for records of 2^14 + 1
bytes, and its extensions in this order. -/
def serviceOf (steps : List Step) : Option Service := do
  let .encrypted_extensions own ← messageOf steps "an EncryptedExtensions" | none
  let groups ← (extension? .supported_groups own.extensions).bind fun data => (NamedGroupList.codec.parse data).toOption
  return {
    suites := [.TLS_AES_128_GCM_SHA256], groups := groups.named_group_list, tellsGroups := true, nonceSize := 2, savesRoundTrip := false
    keySizes := (1024, 16384)
    order := [.pre_shared_key, .key_share, .cookie, .supported_versions, .supported_groups, .record_size_limit, .server_name] }

/-- The salt of a signature under this key, which the text does not print: what its padding hides (RFC 8017, 9.1.2, steps 5 to 10). -/
def saltOf (signature : Bytes) : Option Bytes := do
  let n := key.modulus
  let em ← Crypto.Rsa.i2osp (← Crypto.Rsa.ep { n, e := 65537 } (Crypto.toNatBE signature)) 128
  let size := 128 - 32 - 1
  let mask ← Crypto.Rsa.mgf1 .sha256 (em.extract size (size + 32)) size
  return ((Crypto.xor (em.extract 0 size) mask).extract (size - 32) size)

/-- What the server has: its certificate, whose key signs with the printed salt, or as printed where the text has no key. -/
def stockOf (steps : List Step) (known : List (Nat × PreShared)) : Option Stock := do
  let .encrypted_extensions _ ← messageOf steps "an EncryptedExtensions" | none
  let certificates : List Candidate := match messageOf steps "a Certificate", messageOf steps "a CertificateVerify" with
    | some (.certificate own), some (.certificate_verify verify) => (own.certificate_list.head?.map fun first =>
      { first := { entry := first, signed := .scheme .rsa_pkcs1_sha256 }
        others := []
        subject := { key := if verify.algorithm == .ecdsa_secp256r1_sha256 then (ellipticKey.getD Net.Test.TlsClient.serverKey)
          else Net.Test.TlsClient.serverKey }
        sign := fun scheme content => if scheme == .ecdsa_secp256r1_sha256 then some verify.signature
          else (saltOf verify.signature).bind fun salt => Tls.sign scheme (.rsa key) content salt }).toList
    | _, _ => []
  let wish := match messageOf steps "a CertificateRequest" with
    | some (.certificate_request own) => some ({ schemes := ((extension? .signature_algorithms own.extensions).bind fun data =>
        (SignatureSchemeList.codec.parse data).toOption).elim [] (·.supported_signature_algorithms) } : Wish)
    | _ => none
  let cookie : Option Bytes := match messageOf steps "a ServerHello" with
    | some (.server_hello own) => (extension? .cookie own.extensions).bind fun data => ((Cookie.codec.parse data).toOption).map (·.cookie)
    | _ => none
  return { certificates, usesName := true, known, isFresh := true, wish, cookie := cookie.map fun own _ _ _ => own }

/-- The random numbers of the server, and the private key that it makes for its share. -/
def chanceOf (steps : List Step) : Option Chance.OfServer := do
  let hellos := (List.range 2).filterMap fun i => match messageOf steps "a ServerHello" i with
    | some (.server_hello own) => some own.random
    | _ => none
  let share ← (steps.filter (·.side == "server")).find? (·.what.startsWith "create an ephemeral")
  return { random := ← hellos.getLast?, share := fun _ => value share "private key" }

/-- What the test looks at: the records of the client go in, whatever is asked is answered, and those of the server have to come out. -/
structure Run where
  own : ServerConnection
  out : Bytes := .empty
  events : List Event.OfServer := []
  isRight : Bool := true
  count : Nat := 0

def Run.with (now : Run) (outcome : Outcome.OfServer) : Run :=
  { now with own := outcome.1, out := now.out ++ outcome.2.1, events := now.events ++ outcome.2.2 }

/-- One step: a record of the client, a record of the server, or a ticket that it makes. -/
def Run.step (stock : Stock) (chance : Chance.OfServer) (now : Run) (step : Step) : Run :=
  let record := value step "complete record"
  if step.side == "server" && step.what == "construct a NewSessionTicket handshake message" then
    match (Handshake.received 32 .X509).parse (value step "NewSessionTicket") with
    | .ok { variant := .new_session_ticket ticket, .. } =>
      (now.own.ticket ticket.ticket ticket.ticket_age_add ticket.ticket_lifetime 1024).elim { now with isRight := false } now.with
    | _ => { now with isRight := false }
  else if record.isEmpty then now
  else if step.side == "client" then
    let old := now.events.length
    let now := now.with (now.own.received record)
    (now.events.drop old).foldl (fun now event => match event with
      -- As it was asked in 2018: with SHA-1 and DSA among the schemes of the fourth connection, which nobody may ask for any more (RFC 9846, 4.3.3; `Server.answerAt`).
      | .handshake (.greeted _) => now.with (ServerConnection.andThen (now.own.follow (now.own.server.answer stock chance)) (·.received .empty))
      | .handshake (.certificate chain) =>
        -- The client of the fourth connection has a key of 1,024 bits in its certificate.
        now.with (now.own.certified ((chain.head?.bind fun one => rsaIn one.variant).elim (.error .corrupt) fun key => .ok { key }) 0)
      | _ => now) now
  else
    let payload := value step "payload"
    let now := if step.what == "send application_data record" then
        now.with (((now.own.send payload).map fun (own, bytes) => (own, bytes, [])).getD (now.own.fail .internal_error))
      else if step.what == "send alert record" then
        let (own, bytes) := now.own.close
        now.with (own, bytes, [])
      else now
    { now with
      isRight := now.isRight && now.out.extract 0 record.size == record
      out := now.out.extract record.size now.out.size, count := now.count + 1 }
where
  /-- The RSA key in a certificate: a modulus of 129 bytes and an exponent of 3, in DER. -/
  rsaIn : CertificateEntry.Variant → Option Tls.PeerKey
    | .X509 all => do
      let before := hex "0281 81"
      let at_ ← (List.range all.size).find? fun i => all.extract i (i + 3) == before
      return .rsa { n := Crypto.toNatBE (all.extract (at_ + 3) (at_ + 132)), e := 65537 }
    | _ => none

/-- A connection of RFC 8448 from its first byte to its last, as its server. -/
def run (steps : List Step) (known : List (Nat × PreShared) := []) : Option Run := do
  let own ← ServerConnection.start { padding := fun _ _ => 0, coalesces := true } (← serviceOf steps)
  let stock ← stockOf steps known
  let chance ← chanceOf steps
  return steps.foldl (Run.step stock chance) { own }

/-- What a run is in short: whether all records of the server were the printed ones, how many these are, how many bytes are left, and what
the server says. -/
def shown (own : Option Run) : String :=
  let short : Event.OfServer → String
    | .data bytes isEarly => s!"{if isEarly then "early " else ""}data {bytes.size}"
    | .handshake (.greeted _) => "greeted"
    | .handshake (.accepted ..) => "accepted"
    | .handshake (.certificate all) => s!"certificate {all.length}"
    | .handshake .complete => "complete"
    | .handshake (.ticket own) => s!"ticket {own.identity.size}"
    | .handshake (.early isTaken) => s!"early {isTaken}"
    | .handshake _ => "other"
    | .ended => "ended"
    | .canceled => "canceled"
    | .failed isOurs why => s!"failed {isOurs} {why.value}"
    | .older _ => "older"
  own.elim "none" fun own => s!"{own.isRight} {own.count} {own.out.size}: {", ".intercalate (own.events.map short)}"

/-- The ticket that the server gives in the first connection. -/
def given? : Option PreShared := do
  (← run simple).events.findSome? fun
    | .handshake (.ticket own) => some own
    | _ => none

/-- spec 069 FR3, FR10: a server in the five connections of RFC 8448, with the key and the random numbers that these print: each of its
records is the printed one, byte for byte: its ServerHello or HelloRetryRequest, its flight, its ticket, its data and its alert. The key of
the ticket is the one that the client has for it. -/
def server_in_rfc8448 : Bool :=
  shown (run simple) == "true 5 0: greeted, accepted, complete, ticket 178, data 50, ended" &&
  shown (do run resumed [(0, ← given?)]) == "true 4 0: greeted, accepted, early true, early data 6, complete, data 50, ended" &&
  shown (run retried) == "true 4 0: greeted, greeted, accepted, complete, ended" &&
  shown (run authenticated) == "true 3 0: greeted, accepted, certificate 1, complete, ended" &&
  shown (run compatible) == "true 4 0: greeted, accepted, complete, ended" &&
  given?.map (·.key) == Net.Test.TlsClient.ticket?.map (·.key)

#guard server_in_rfc8448

/-- spec 069 FR10: the same server ends the fourth connection when it is held to the rules of today (RFC 9846, 4.3.3). -/
def old_request_of_rfc8448 : Bool :=
  (stockOf authenticated []).any (fun stock => stock.wish.any fun wish => !wish.isValid && (wish.request? .empty).isSome) &&
    ((serviceOf authenticated).bind fun service => (ServerConnection.start {} service).bind fun own => do
      let hello ← authenticated.find? fun step => step.side == "client" && !(value step "complete record").isEmpty
      let (own, _, events) := own.received (value hello "complete record")
      let (_, _, more) := own.answer (← stockOf authenticated []) (← chanceOf authenticated) 0
      return events.length == 1 && more.any fun | .failed isOurs why => isOurs && why == .internal_error | _ => false) == some true

#guard old_request_of_rfc8448

end Net.Test.TlsServerTraces
