import Net.Profile.Browsers
import Net.Test.Tls12ServerConnections

/-!
# The MAC behind the encryption, in TLS 1.2 (RFC 7366)

What a record has then, which way the MAC goes by what the two hellos say, and what another handshake may change of it. That every record opens again is a
theorem, `Net.Tls12.Direction.unsealFirst_protectFirst`. Records that OpenSSL has made are in `Net.Test.Datagrams12`, and `cargo xtask differential
net/openssl` has whole connections with its client and its server.
-/

namespace Net.Test.EncryptThenMac

open Compression (hex)
open Crypto
open Net.Tls12
open Net.Tls13 (Offer RawRecord extension?)
open Net.Test.Tls12Rules (body ext first recordOf usual)
open Net.Test.Tls12Server (Both Ways agree chance ivs meet service shown stock)

/-! ## Records -/

/-- How a client writes under a suite once the MAC goes behind the encryption. -/
def writing (name : String) (sequence : Nat := 0) : Direction :=
  let own := Tls12Rules.writing name sequence
  { own with keys := { own.keys with encryptsFirst := true } }

/-- One suite for each MAC and each size of a key. -/
def suites : List (String × Hash) :=
  [("TLS_RSA_WITH_AES_128_CBC_SHA", .sha1), ("TLS_RSA_WITH_AES_256_CBC_SHA256", .sha256), ("TLS_ECDHE_RSA_WITH_AES_256_CBC_SHA384", .sha384)]

/-- spec 069 FR10: what stands in a record: the vector, the content with its padding in whole blocks, and behind them the MAC over the number of the record, its type, its version, the length of
what is encrypted, which is not the one in the header, and these bytes with the vector (RFC 7366, 3, as erratum 4212 has it). -/
def records_with_the_mac_behind : Bool :=
  suites.all fun (name, hash) => [0, 1, 11, 15, 16, 50].all fun size => (do
    let own := writing name 258
    let (after, bytes) ← own.seal .application_data (body size) (body 16)
    let (length, padding) := (16 + (size / 16 + 1) * 16, 15 - size % 16)
    let encrypted := bytes.extract 5 (5 + length)
    let inside ← Cbc.decrypt (← Aes.withKey own.keys.key) (Block.read (body 16) 0) (encrypted.extract 16 length)
    return after.sequence == 259 && bytes.extract 0 5 == hex "17 0303" ++ ofNatBE 2 (length + hash.outputSize) &&
      encrypted.extract 0 16 == body 16 && inside == body size ++ ⟨Array.replicate (padding + 1) padding.toUInt8⟩ &&
      bytes.extract (5 + length) bytes.size == hmac hash own.keys.mac (hex "0000000000000102 17 0303" ++ ofNatBE 2 length ++ encrypted)) == some true

#guard records_with_the_mac_behind

/-- A record whose MAC is right, with anything that is encrypted. -/
def signed (own : Direction) (inside : Bytes) : Option RawRecord := do
  let encrypted := body 16 ++ (← Cbc.encrypt (← Aes.withKey own.keys.key) (Block.read (body 16) 0) inside)
  return { type := .application_data, version := number, body := encrypted ++ own.macOfEncrypted .sha1 .application_data number encrypted }

/-- spec 069 FR10: what is refused, always with `bad_record_mac`: a bit changed at any place, another number, type or version, a piece of a record, and one whose MAC is in what is encrypted.
The MAC is looked at before all else (RFC 7366, 3): a content that is too long is an overflow only under a right one. And padding that says more than there is, or has another byte in it, is no
padding behind a right MAC either (RFC 5246, 6.2.3.2). -/
def records_that_are_refused : Bool :=
  let alertOf (own : Direction) (record : RawRecord) (limit : Nat := 16384) : Nat :=
    match own.openAny record limit with | .ok _ => 0 | .error why => why.value
  suites.all (fun (name, _) => (do
    let own := writing name 3
    let record ← recordOf (← own.seal .application_data (body 50) (body 16)).2
    let other ← recordOf (← (Tls12Rules.writing name 3).seal .application_data (body 50) (body 16)).2
    return alertOf own record == 0 && alertOf { own with sequence := 4 } record == 20 && alertOf own { record with type := .alert } == 20 &&
      alertOf own { record with version := 0x0302 } == 20 && alertOf own other == 20 && alertOf (Tls12Rules.writing name 3) record == 20 &&
      (List.range record.body.size).all (fun i => alertOf own { record with body := record.body.extract 0 i } == 20 &&
        alertOf own { record with body := record.body.set! i ((record.body[i]?.getD 0) ^^^ 0x10) } == 20) &&
      alertOf own record 50 == 0 && alertOf own record 49 == 22 &&
      alertOf own { record with body := record.body.set! 60 ((record.body[60]?.getD 0) ^^^ 0x10) } 49 == 20 &&
      -- The number behind the last one would be that of the first record again.
      (do let first ← recordOf (← { own with sequence := 0 }.seal .application_data (body 50) (body 16)).2
          return (alertOf { own with sequence := 0 } first, alertOf { own with sequence := 2 ^ 64 } first)) == some (0, 20)) == some true) &&
  (let own := writing "TLS_RSA_WITH_AES_128_CBC_SHA"
   let opens (inside : Bytes) : Option Nat := (signed own inside).map (alertOf own)
   let filled (n : Nat) (b : UInt8) : Bytes := ⟨Array.replicate n b⟩
   opens (filled 16 15) == some 0 && opens (body 15 ++ hex "00") == some 0 && opens (filled 256 255) == some 0 && opens (filled 16 16) == some 20 &&
     opens (filled 16 255) == some 20 && opens (filled 8 7 ++ hex "06" ++ filled 7 7) == some 20 && opens .empty == some 20)

#guard records_that_are_refused

/-- spec 069 FR10: how long a record is at most where a shorter length was agreed on, whose MAC is no part of the blocks (RFC 6066, 4): 512 bytes with 256 of padding, a vector and the MAC; one
more is not even looked at. And how much padding goes into one: TLS_RSA_WITH_AES_128_CBC_SHA is the example of RFC 8449, 4.1, which names 11 and 15, 17 and 21 octets for a limit of 256. -/
def lengths_with_the_mac_behind : Bool :=
  let direction := writing "TLS_RSA_WITH_AES_128_CBC_SHA"
  let taken (limit size : Nat) : Option String := do
    let own ← Tls12Rules.connected
    let client := { own.client with reads := some direction, ourLimit := limit }
    let (_, _, events) := client.takeRecord { type := .application_data, version := number, body := body size }
    return (Tls12Rules.shown events).getLast?.getD ""
  let padding (direction : Direction) (size : Nat) (limit : Nat := 256) : Option Nat := do
    let own ← Tls12Rules.connected
    let client := { own.client with writes := some direction, theirLimit := limit, ivs := fun _ => body 16, moreBlocks := 100 }
    let (_, bytes) ← client.write .application_data (body size)
    return bytes.size - 5 - 16 - size - 20 - 1
  direction.mostFirst 512 == 16 + 768 + 20 && (writing "TLS_RSA_WITH_AES_256_CBC_SHA256").mostFirst 512 == 821 - 5 &&
    taken 512 804 == some "failed ours 20" && taken 512 805 == some "failed ours 22" && taken 16384 805 == some "failed ours 20" &&
  (let before := Tls12Rules.writing "TLS_RSA_WITH_AES_128_CBC_SHA"
   padding before 256 == some 11 && padding direction 256 == some 15 && padding before 250 == some 17 && padding direction 250 == some 21 &&
     -- With a limit of 300 no block more fits behind 290 bytes, which have as many as 300. One would fit where the MAC is inside, but the fewer blocks count for both ways.
     padding direction 290 300 == some 13 && padding direction 300 300 == some 3 && padding before 290 300 == some 9 && padding before 300 300 == some 15)

#guard lengths_with_the_mac_behind

/-! ## What the hellos say -/

/-- spec 069 FR10: which way the MAC goes, by the ServerHello and by what was before on the same connection (RFC 7366, 2, 3 and 3.1): only in CBC mode, only where the server says it, and never
back again, also behind an AEAD; a server that says nothing is refused where the stack wants no other way (RFC 9325, 4.2); and the extension is empty. -/
def ways_of_the_mac : Bool :=
  let way (had isSaid : Bool) (name : String) (takesMacFirst : Bool := true) (data : Bytes := .empty) : Except Nat Bool :=
    (encryptsFirst had takesMacFirst (Tls12Rules.suite! name) (usual ++ if isSaid then [ext .encrypt_then_mac data] else [])).mapError (·.value)
  let is (own : Except Nat Bool) (expected : Except Nat Bool) : Bool :=
    match own, expected with | .ok a, .ok b => a == b | .error a, .error b => a == b | _, _ => false
  let (cbc, gcm) := ("TLS_RSA_WITH_AES_128_CBC_SHA", "TLS_RSA_WITH_AES_128_GCM_SHA256")
  -- The four lines of the table.
  is (way false false cbc) (.ok false) && is (way false true cbc) (.ok true) && is (way true false cbc) (.error 40) && is (way true true cbc) (.ok true) &&
    [true, false].all (fun had => is (way had false gcm) (.ok false) && is (way had true gcm) (.ok false) && is (way had true gcm true (hex "00")) (.error 50)) &&
    is (way false false cbc false) (.error 40) && is (way false true cbc false) (.ok true) && is (way false true cbc true (hex "00")) (.error 50)

#guard ways_of_the_mac

/-- The offer with these suites only. -/
def offering (suites : List Tls.CipherSuite) : Offer := { Tls12Server.offer with suites }
def cbc : Tls.CipherSuite := .TLS_RSA_WITH_AES_128_CBC_SHA
def gcm : Tls.CipherSuite := .TLS_RSA_WITH_AES_128_GCM_SHA256

/-- Whether both ends write and read with the MAC behind the encryption; `none` where they do not agree on that or on the connection. -/
def isFirst (own : Option Both) : Option Bool := do
  let (client, server) ← (← own).older
  let all := [client.writes, client.reads, server.writes, server.reads].map (·.map (·.keys.encryptsFirst))
  guard (agree own && all.eraseDups.length = 1)
  all.head?.join

/-- spec 069 FR10: both hellos have to say it, each for its stack (RFC 7366, 2): a client with a suite in CBC mode asks for it, and the server answers only with such a suite (RFC 7366, 3), also
where a session goes on. Where one of them does not, the MAC goes first, as with all browsers and Node. With a stack that follows RFC 9325, 4.2 there the client says `handshake_failure` and
the server `insufficient_security`, unless there is another suite. -/
def hellos_about_the_mac : Bool :=
  let first : Choices := { encryptsFirst := false }
  let strict : Choices := { takesMacFirst := false }
  let strictly : Choices.OfServer := { takesMacFirst := false }
  let run (suites : List Tls.CipherSuite) (theirs : Choices.OfServer := {}) (ours : Choices := {}) := meet (offering suites) service {} theirs (ours := ours)
  let older : Choices.OfServer := { encryptsFirst := false }
  let last (own : Option Both) : Option String × Option String := ((shown own).1.getLast?, (shown own).2.getLast?)
  let said (suites : List Tls.CipherSuite) : Option (Option Bytes) := do
    let own ← run suites
    let extensions ← own.theirs.findSome? fun | .tls12 (.handshake (.accepted _ _ all)) => some all | _ => none
    return extension? .encrypt_then_mac extensions
  isFirst (run [cbc]) == some true && isFirst (run [.TLS_ECDHE_ECDSA_WITH_AES_256_CBC_SHA384]) == some true && isFirst (run [gcm, cbc]) == some false &&
    said [cbc] == some (some .empty) && said [gcm, cbc] == some none &&
    isFirst (run [cbc] {} first) == some false && isFirst (run [cbc] older) == some false && isFirst (run [cbc] strictly strict) == some true &&
  last (run [cbc] older strict) == (some "failed ours 40", some "failed theirs 40") && last (run [cbc] strictly first) == (some "failed theirs 71", some "failed ours 71") &&
    last (run [cbc] { strictly with encryptsFirst := false }) == (some "failed theirs 71", some "failed ours 71") && isFirst (run [cbc, gcm] strictly first) == some false &&
    Tls12Server.suiteOf (run [cbc, gcm] strictly first) == some gcm &&
  -- A ClientHello in which it is not empty, with any suite.
  [cbc, gcm].all (fun suite => (shown (meet { offering [suite] with others := [ext .encrypt_then_mac (hex "00")] })).2.getLast? == some "failed ours 50") &&
  (do let (ours, theirs) ← Tls12Server.sessionsOf (run [cbc])
      let cache := Tls12Server.withCache [← theirs]
      let again (wants : Choices) := meet (offering [cbc]) service cache {} (some ours) false (ours := wants)
      return [(again {}), (again first)].map fun own => (isFirst own, (shown own).2)) ==
    some [(some true, ["greeted", "accepted h2 again", "complete"]), (some false, ["greeted", "accepted h2 again", "complete"])]

#guard hellos_about_the_mac

/-- spec 069 FR10, FR19: a client meets a server that has only suites in CBC mode and has never heard of `encrypt_then_mac`, and a server with such suites alone meets clients that don't ask for it, as no browser does: both connections are whole, with the MAC in
what is encrypted (RFC 5246, 6.2.3.2), and data go both ways. RFC 9325, 4.2 has such connections as ones that should not be. -/
def connections_with_an_older_end : Bool :=
  let run (theirs : Choices.OfServer) (ours : Choices) : Option Both := meet (offering [cbc]) { service with suites := [cbc] } {} theirs (ours := ours)
  let isWhole (own : Option Both) : Bool := isFirst own == some false && agree own && shown own == (["accepted h2", "certificate 1", "complete", "session"], ["greeted", "accepted h2", "complete", "session"])
  isWhole (run { encryptsFirst := false } {}) && [Net.Profile.chromium, Net.Profile.firefox, Net.Profile.webkit].all fun browser => isWhole (run {} browser.older)

#guard connections_with_an_older_end

/-- spec 069 FR10: the ClientHello asks for it where it offers TLS 1.2 with a suite in CBC mode, and nowhere else (RFC 7366, 3); what an offer says of it itself stays in its place. -/
def offers_about_the_mac : Bool :=
  let types (offer : Offer) : List Tls.ExtensionType := (askingFirst offer).others.map (·.extension_type)
  let asked (choices : Choices) : Option (Option Bytes) := do
    let (.tls13 own _, _, _) ← Tls.Connection.start {} (offering [gcm, cbc]) first { choices, chance, ivs } | none
    let .ok { body := .client_hello said, .. } := (Handshake.received .rsa .explicit .rsa 12).parse (← own.client.messages.head?) | none
    return extension? .encrypt_then_mac (said.extensions.getD [])
  types (offering [gcm, cbc]) == [.encrypt_then_mac] && types (offering [gcm]) == [] &&
    types { offering [.TLS_AES_128_GCM_SHA256, cbc] with versions := [0x0304] } == [] &&
    types { offering [cbc] with others := [ext .encrypt_then_mac, ext .heartbeat (hex "01")] } == [.encrypt_then_mac, .heartbeat] &&
    asked {} == some (some .empty) && asked { encryptsFirst := false } == some none

#guard offers_about_the_mac

/-! ## Other handshakes -/

/-- Another handshake of the client on the same connection, with these suites and what its stack wants then, and how both ends are behind it. -/
def again (own : Option Both) (suites : List Tls.CipherSuite) (change : Connection → Connection := id) (others : List Tls.Extension := []) : Option Both := do
  let own ← own
  let (client, _) ← own.older
  let offer := offering suites
  return (own.withClient (Tls.Connection.old (← (change client).renegotiate { offer with others := offer.others ++ others } first chance))).turns

/-- spec 069 FR10: other handshakes of a connection (RFC 7366, 3.1). Each keeps the way of the one before: the older one, whatever both hellos could have, unless both stacks want to change, and then it
is the newer one from the message behind the ChangeCipherSpec on; and the newer one always, also behind an AEAD: a client that had it asks for it again, whatever its stack wants; a server takes no
suite in CBC mode from one that does not any more, and a client ends the connection with a server that forgets it. -/
def other_handshakes_and_the_mac : Bool :=
  let lets : Choices.OfServer := { renegotiates := true }
  let both : Choices := {}
  let start (suites : List Tls.CipherSuite) (ours : Choices := both) (theirs : Choices.OfServer := lets) := meet (offering suites) service {} theirs (ours := ours)
  -- What the stack of the client wants from now on, and a client that has forgotten what was before.
  let wanting (encryptsFirst : Bool) (upgradesMac : Bool := false) (own : Connection) : Connection :=
    { own with client := { own.client with choices := { both with encryptsFirst, upgradesMac } } }
  let forgetting (own : Connection) : Connection := { wanting false false own with way := none }
  let last (own : Option Both) : Option String × Option String := ((shown own).1.getLast?, (shown own).2.getLast?)
  let older (theirs : Choices.OfServer := lets) := start [cbc] { both with encryptsFirst := false } theirs
  let changing : Choices.OfServer := { lets with upgradesMac := true }
  let changed := again (older changing) [cbc] (wanting true true)
  isFirst older == some false && isFirst (again older [cbc] (wanting true)) == some false && isFirst (again older [cbc] (wanting true true)) == some false &&
    isFirst (again (older changing) [cbc] (wanting true)) == some false && isFirst changed == some true &&
    isFirst (again (older changing) [cbc] (wanting false true)) == some false &&
    -- Nor does an offer change it that has the extension by itself.
    isFirst (again (older changing) [cbc] (wanting false) [ext .encrypt_then_mac]) == some false && isFirst (again (start [cbc]) [cbc] id [ext .encrypt_then_mac]) == some true &&
    -- What holds then is the way of the last one, and no more that of the first.
    isFirst (again changed [cbc] (wanting false)) == some true && last (again changed [cbc] forgetting) == (some "failed theirs 71", some "failed ours 71") &&
    -- Behind an AEAD in between, and where the first one was with an AEAD, so that there was no way yet.
    isFirst (again (again older [gcm] (wanting true)) [cbc]) == some false && isFirst (again (start [gcm]) [cbc]) == some true &&
    -- A server that says nothing of it leaves the connection as it is, also when it does the next time.
    (let quiet (encryptsFirst : Bool) (own : Option Both) : Option Both := do
       let own ← own
       let (_, server) ← own.older
       return { own with server := .tls12 { server with server := { server.server with choices := { lets with encryptsFirst } } } }
     isFirst (start [cbc] both { lets with encryptsFirst := false }) == some false &&
       isFirst (again (quiet true (start [cbc] both { lets with encryptsFirst := false })) [cbc]) == some false &&
       isFirst (again (quiet false (start [cbc])) [cbc]) == some true) &&
    isFirst (again (start [cbc]) [cbc] (wanting false)) == some true && isFirst (again (again (start [cbc]) [gcm]) [cbc] (wanting false)) == some true &&
  -- A client that does not ask any more: it gets another suite, or none.
  last (again (start [cbc]) [cbc] forgetting) == (some "failed theirs 71", some "failed ours 71") &&
    isFirst (again (start [cbc]) [cbc, gcm] forgetting) == some false &&
    last (again (again (start [cbc]) [gcm]) [cbc] forgetting) == (some "failed theirs 71", some "failed ours 71") &&
  -- What a stack wants stays what it was, whichever way one connection has.
  (do let (_, server) ← (← again older [cbc] (wanting true)).older
      let (_, other) ← (← start [cbc] both { lets with encryptsFirst := false }).older
      return (server.server.choices.encryptsFirst, server.way, other.server.choices.encryptsFirst, other.way)) == some (true, some false, false, some false) &&
  -- No suite that goes back is chosen, and if one were, the server would end the connection before it says so.
  (do let (_, server) ← (← start [cbc]).older
      let (_, bytes, events) := server.perform [.accepted false none [], .accepted false none [ext .encrypt_then_mac]]
      return (events.filterMap fun | .failed isOurs why => some (isOurs, why.value) | _ => none, bytes.size != 0)) == some ([(true, 40)], true) &&
  -- And a server that has forgotten.
  (let forgets (own : Option Both) : Option Both := do
     let own ← own
     let (_, server) ← own.older
     let choices := { server.server.choices with encryptsFirst := false }
     return { own with server := .tls12 { server with way := none, server := { server.server with choices } } }
   last (again (forgets (start [cbc])) [cbc]) == (some "failed ours 40", some "failed theirs 40") &&
     last (again (forgets (again (start [cbc]) [gcm])) [cbc]) == (some "failed ours 40", some "failed theirs 40"))

#guard other_handshakes_and_the_mac

end Net.Test.EncryptThenMac
