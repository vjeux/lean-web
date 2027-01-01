import Net.Test.Tls12ServerRules

/-!
# Certificates of a client of TLS 1.2, other handshakes, and the end of a connection

What comes behind the first ClientHello of a connection: who the client says it is (RFC 5246, 7.4.4 and 7.4.6 and 7.4.8), what either side wants to
agree on again (RFC 5246, 7.4.1.1; RFC 5746), and alerts (RFC 5246, 7.2).
-/

namespace Net.Test.Tls12Server

open Compression (hex)
open Crypto
open Net.Tls12
open Net.Tls13 (Offer Subject Problem Candidate)
open Net.Test.Tls12Rules (ext first body)

/-! ## The client's certificate -/

/-- A server that asks for a certificate, with schemes that go with each key here. -/
def wish : Wish := { schemes := offer.schemes }
def asking (wish : Wish := wish) (own : Option Candidate := some onPoint) (judges : Except Problem Subject := .ok { key := onCurve.1 }) : Ways :=
  { stock := fun _ => { stock with wish := some wish }, own, judges }

/-- spec 069 FR10: a certificate of the client: asked for and shown, whose signature the server verifies over all messages before it (RFC 5246, 7.4.8; RFC 8422,
5.8), once somebody has said whose it is; a client without one, where the server needs it and where not (RFC 5246, 7.4.6); one of a problem; one
whose key is another, has too few bits, or may not sign; and with a session that goes on it is the one of before. -/
def certificates_of_an_older_client : Bool :=
  let run (ways : Ways) := meet offer service ways
  let signed := (["accepted h2", "certificate 1", "wanted", "complete", "session"], ["greeted", "accepted h2", "certificate 1", "complete", "session"])
  let chainOf (own : Option Both) : Option (List Bytes) := (own.bind (·.older)).map (·.2.server.chain)
  shown (run asking) == signed && agree (run asking) && chainOf (run asking) == some ["point".toUTF8] &&
    shown (run (asking wish (some (candidate "edwards" onEdwards)) (.ok { key := onEdwards.1 }))) == signed &&
    agree (run (asking wish (some withRsa) (.ok { key := ofRsa.1 }))) &&
  (shown (run (asking wish none))).2 == ["greeted", "accepted h2", "complete", "session"] && agree (run (asking wish none)) &&
    (shown (run (asking { wish with isNeeded := true } none))).2 == ["greeted", "accepted h2", "failed ours 40"] &&
    -- Of a type that the server does not want the client has none.
    (shown (run (asking { wish with types := [.rsa_sign], isNeeded := true }))).2 == ["greeted", "accepted h2", "failed ours 40"] &&
  (let ends (ways : Ways) : Option String := (shown (run ways)).2.getLast?
   ends (asking wish (some onPoint) (.error .expired)) == some "failed ours 45" &&
     ends (asking wish (some onPoint) (.ok { key := (Tls12Rules.serverPoint), maySign := some false })) == some "failed ours 43" &&
     ends (asking wish (some onPoint) (.ok { key := onEdwards.1 })) == some "failed ours 47" &&
     ends (asking wish (some onPoint) (.ok { key := ofRsa.1 })) == some "failed ours 47" &&
     ends (asking wish (some { withRsa with sign := onPoint.sign }) (.ok { key := ofRsa.1 })) == some "failed theirs 80" &&
     -- A signature of another key, and a key with too few bits.
     ends (asking wish (some { onPoint with sign := fun scheme message => Tls.sign scheme (.ecdsa .secp256r1 8) message .empty })) ==
       some "failed ours 51" &&
     (shown (meet offer { service with keySizes := (2048, 16384) } (asking wish (some withRsa) (.ok { key := ofRsa.1 })))).2.getLast? == some "failed ours 43") &&
  -- A curve that the server does not have (7.4.6).
  (shown (meet offer { service with groups := [.x25519], suites := [.TLS_ECDHE_RSA_WITH_CHACHA20_POLY1305_SHA256] } asking)).2.getLast? ==
    some "failed ours 47" &&
  (do let (ours, theirs) ← sessionsOf (run asking)
      let cache := withCache [← theirs]
      let again := meet offer service { cache with
        stock := fun greeting => { cache.stock greeting with wish := some { isNeeded := true } } } {} (some ours) false
      let (_, unsigned) ← sessionsOf meet
      let unsigned := { ← unsigned with id := ours.id }
      -- The ID of the new session is another one than that of the ClientHello.
      let without := meet offer service {
        stock := fun greeting => { (withCache []).stock greeting with session := some unsigned, wish := some { isNeeded := true } }
        own := some onPoint } {} (some ours) false
      return (chainOf again == some ["point".toUTF8] && (shown again).2 == ["greeted", "accepted h2 again", "complete"], (shown without).2)) ==
    some (true, ["greeted", "accepted h2", "certificate 1", "complete", "session"])

#guard certificates_of_an_older_client

/-- spec 069 FR10: what of a request stands in the message (RFC 5246, 7.4.4), and which answers are of a type that it does not have, or mean nothing (RFC
8701, 4.1). -/
def requests_of_an_older_server : Bool :=
  let some_ : Wish := { schemes := [⟨0x1a1a⟩, .ecdsa_secp256r1_sha256], authorities := ["an authority".toUTF8] }
  let server (wish : Wish) : Server := { service, wish := some wish }
  let signed (scheme : Tls.SignatureScheme) : DigitallySigned :=
    { algorithm := pairOf scheme, signature := (Tls.sign .ecdsa_secp256r1_sha256 onCurve.2 (body 9) .empty).getD .empty }
  let fails (wish : Wish) (scheme : Tls.SignatureScheme) (key : Tls.PeerKey := onCurve.1) : Nat :=
    match (server wish).checkClient key (body 9) (signed scheme) with | .ok _ => 0 | .error why => why.value
  let compressed : Tls.PeerKey := .ecdsa .secp256r1 (((Curves.P256.publicKey 7).map (·.encode true)).getD .empty)
  ((writeMessage .certificate_request (.certificate_request some_.request)).toOption ==
      some (hex "0d00 0019 02 0140 0004 1a1a 0403 000e 000c" ++ "an authority".toUTF8)) &&
    fails some_ .ecdsa_secp256r1_sha256 == 0 && fails some_ ⟨0x1a1a⟩ == 47 && fails { some_ with types := [.rsa_sign] } .ecdsa_secp256r1_sha256 == 47 &&
    fails some_ .ecdsa_secp384r1_sha384 == 47 && fails some_ .ecdsa_secp256r1_sha256 compressed == 47

#guard requests_of_an_older_server

/-! ## Other handshakes -/

/-- A step of the client on a connection, and how both go on. -/
def Both.byClient (own : Both) (ways : Ways) (step : Connection → Option Outcome) : Option (List String × List String) := do
  let (client, _) ← own.older
  let next := (own.withClient (Tls.Connection.old (← step client))).turns ways
  return shown (some next) (own.ours.length, own.theirs.length)

/-- And one of the server. -/
def Both.byServer (own : Both) (ways : Ways) (step : ServerConnection → Option Outcome.OfServer) : Option (List String × List String) := do
  let (_, server) ← own.older
  let next := (own.withServer (Tls.ServerConnection.old (← step server))).turns ways
  return shown (some next) (own.ours.length, own.theirs.length)

/-- A HelloRequest as a step of its own. -/
def askAgain (own : ServerConnection) : Option Outcome.OfServer := do
  let (own, out) ← own.askAgain
  return (own, out, [])

/-- spec 069 FR10: another handshake on the same connection: the client begins it where the server lets it, and gets `no_renegotiation` where not (RFC 5246,
7.2.2); the server asks for it (RFC 5246, 7.4.1.1), and the client follows or refuses; once it has asked it does not ask again until that is done, and
never before the first handshake is; and it may end the connection of a client that does not follow. Data go on meanwhile. -/
def other_handshakes_at_a_server : Bool :=
  let renew (own : Connection) : Option Outcome := own.renegotiate offer first chance
  let full := ["accepted h2", "certificate 1", "complete", "session"]
  let lets : Choices.OfServer := { renegotiates := true }
  (do let own ← meet offer service {} lets
      own.byClient {} renew) == some (full, ["greeted", "accepted h2", "complete", "session"]) &&
  (meet.bind (·.byClient {} renew)) == some (["forget", "failed ours 40"], ["forget", "failed theirs 40"]) &&
  (do let own ← meet offer service {} {} none true true
      own.byServer {} askAgain) == some ("asked" :: full, ["greeted", "accepted h2", "complete", "session"]) &&
  -- One that does no other handshake, and one that does not answer at all.
  (meet.bind (·.byServer {} askAgain)) == some ([], ["refused"]) &&
  (do let own ← meet offer service {} {} none true true
      let (_, server) ← own.older
      let (asked, _) ← server.askAgain
      let (_, _, events) := asked.giveUp
      let (_, _, others) := server.giveUp
      return (asked.askAgain.isNone, events.map fun | .failed true why => why.value | .forget _ => 1 | _ => 0, others.length,
        ({ server with binding := none }.askAgain).isNone, ({ server with isWriteClosed := true }.askAgain).isNone)) ==
    some (true, [1, 40], 0, true, true) &&
  -- Data of both sides between the messages of another handshake.
  (do let own ← meet offer service {} lets
      let (client, server) ← own.older
      let (client, hello, _) ← renew client
      let (client, more) ← client.send "ping".toUTF8
      let (server, back) ← server.send "pong".toUTF8
      let now : Both := { own with client := .tls12 client, server := .tls12 server, toServer := hello ++ more, toClient := back }
      return shown (some (now.turns {})) (own.ours.length, own.theirs.length)) ==
    some ("data pong" :: full, ["greeted", "accepted h2", "data ping", "complete", "session"])

#guard other_handshakes_at_a_server

/-- spec 069 FR10: what binds two handshakes at a server (RFC 5746, 3.6, 3.7 and 4.4): the first one by either signal, whose extension is empty; the next one has
the client's own Finished and no signal; and where nothing has bound the first there is none, if the stack does not do without. -/
def bindings_at_a_server : Bool :=
  let before : Binding := { isSecure := true, client := body 12, server := body 11 }
  let of (before : Option Binding) (bound : Option Bytes) (hasSignal : Bool := false) (takesOldClient : Bool := true) : Option Bool :=
    (({ bound, hasSignal } : Greeting).isSecure before takesOldClient).toOption
  of none (some .empty) == some true && of none (some .empty) true == some true && of none none true == some true && of none none == some false &&
    of none none false false == none && of none (some (body 1)) == none &&
  of (some before) (some (body 12)) == some true && of (some before) (some .empty) == none && of (some before) none == none &&
    of (some before) (some (body 12)) true == none && of (some before) (some (body 13)) == none &&
  of (some { before with isSecure := false }) none == some false && of (some { before with isSecure := false }) (some (body 12)) == none &&
    of (some { before with isSecure := false }) none true == none &&
  (boundBy (some before)).map (·.extension_data) == some (hex "17" ++ body 12 ++ body 11) && (boundBy none).map (·.extension_data) == some (hex "00") &&
  -- A connection that nothing has bound, and a session that goes on with the older master secret (RFC 7627, 5.3).
  (do let own ← meet
      let (_, server) ← own.older
      let can (own : ServerConnection) : Bool := own.canRenegotiate
      let unbound := { server with binding := some { before with isSecure := false } }
      let (_, theirs) ← sessionsOf meet
      let older := { server with server := { server.server with isExtended := false } }
      return [can server, can unbound, can { unbound with server := { unbound.server with choices := { renegotiatesUnbound := true } } }, can older,
        can { older with server := { older.server with resumed := theirs } }]) == some [true, false, true, true, false] &&
  -- Another name, and another certificate of the client, where the stack takes none (RFC 5746, 5).
  (let run (choices : Choices.OfServer) (offer' : Offer) (own : Option Candidate) (judges : Except Problem Subject) : Option (Option String) := do
     let both ← meet offer service asking { choices with renegotiates := true }
     let (_, theirs) ← both.byClient (asking wish own judges) fun client => client.renegotiate offer' first chance
     return theirs.getLast?
   let other : Offer := { offer with serverName := some "b.test".toUTF8 }
   let mine := candidate "edwards" onEdwards
   run {} other (some onPoint) (.ok { key := onCurve.1 }) == some (some "session") &&
     run { takesOtherCertificate := false } other (some onPoint) (.ok { key := onCurve.1 }) == some (some "failed ours 47") &&
     run {} offer (some mine) (.ok { key := onEdwards.1 }) == some (some "session") &&
     run { takesOtherCertificate := false } offer (some mine) (.ok { key := onEdwards.1 }) == some (some "failed ours 47") &&
     run { takesOtherCertificate := false } offer (some onPoint) (.ok { key := onCurve.1 }) == some (some "session"))

#guard bindings_at_a_server

/-! ## Records and the end -/

/-- spec 069 FR10: alerts of a client and the end of a connection (RFC 5246, 7.2): a warning, one that is fatal at any level and its session, which goes; the end that
the client says and that of the server; what comes at a time when it may not; records that are not right; and what a server sends when (RFC 5246, 7.3 and
7.1). -/
def ends_of_a_server : Bool :=
  let said (own : Option Both) (type : Tls.ContentType) (content : Bytes) : Option (List String × List String) := do
    let own ← own
    let (client, _) ← own.older
    let (_, bytes) ← client.toChannel.write type content
    let next := own.withServer (own.server.received bytes)
    return ((shown (some next) (own.ours.length, own.theirs.length)).2, (next.server.close.2.size :: [next.toClient.size]).map toString)
  let events (own : Option Both) (type : Tls.ContentType) (content : Bytes) := (said own type content).map (·.1)
  events meet .alert (hex "0100") == some ["ended"] && (said meet .alert (hex "0100")).map (·.2.head?) == some (some "0") &&
    events meet .alert (hex "015a") == some ["warned 90"] && events meet .alert (hex "0164") == some ["warned 100"] &&
    events meet .alert (hex "0228") == some ["forget", "failed theirs 40"] && events meet .alert (hex "010a") == some ["forget", "failed theirs 10"] &&
    events meet .alert (hex "0528") == some ["forget", "failed ours 47"] && events meet .alert (hex "01") == some ["forget", "failed ours 50"] &&
  events meet ⟨24⟩ (hex "01") == some ["forget", "failed ours 10"] && events meet .change_cipher_spec (hex "01") == some ["forget", "failed ours 10"] &&
    events meet .handshake (hex "1400 000c" ++ body 12) == some ["forget", "failed ours 10"] &&
    events meet .handshake (hex "0100 0000") == some [] && events meet .application_data .empty == some [] &&
  -- In the middle of the first handshake: data, and the end that the server says then.
  (do let own ← meet (turns := 0)
      let server := (own.server.received own.toServer).1
      let (_, _, others) := server.received (hex "1703 03 0001 01")
      guard (own.server.close.2 == hex "1503 03 0002 015a 1503 03 0002 0100")
      return others.length) == some 0 &&
  (do let own ← meet (turns := 1)
      let (_, server) ← own.older
      let (after, out) := server.close
      let (_, _, events) := server.received (hex "1703 03 0001 01")
      let (_, _, long) := server.received (hex "1603 03 4001")
      return (out == hex "1503 03 0002 015a 1503 03 0002 0100" && (after.send (body 1)).isNone && (server.send (body 1)).isNone,
        events.length, long.length)) == some (true, 1, 1) &&
  -- A transport that ends with the client's word for it, and without.
  (do let own ← meet
      let (client, _) ← own.older
      let (_, last) := client.close
      return ((own.server.received last).1.transportEnded.2, own.server.transportEnded.2)) == some (true, false) &&
  -- An exporter needs the extended master secret (RFC 7627, 5.4), and a label and a context say which value it is.
  (do let own ← meet
      let (_, server) ← own.older
      let old := { server.server with isExtended := false }
      let value (label : String) (context : Option Bytes) := server.server.export label context 16
      return (old.export "a" none 16).isNone && value "a" none != value "b" none && value "a" none != value "a" (some .empty) && (value "a" none).isSome) ==
    some true

#guard ends_of_a_server

/-- spec 069 FR10: the limits of records at a server (RFC 8449, 4; RFC 6066, 4) count behind each ChangeCipherSpec, for both sides, and that of a session goes with
it; and every record has an initialization vector of its own (RFC 5246, 6.2.3.2), behind another handshake too. -/
def records_of_an_older_server : Bool :=
  let cbc : Offer := { offer with suites := [.TLS_RSA_WITH_AES_128_CBC_SHA] }
  let limits (own : Option Both) : Option (Nat × Nat) := (own.bind (·.older)).map fun (_, server) => (server.theirLimit, server.ourLimit)
  let half : Offer := { offer with others := [ext .max_fragment_length (hex "01")] }
  limits (meet { offer with others := [ext .record_size_limit (hex "0040")] }) == some (64, 16384) &&
    limits (meet { offer with others := [ext .record_size_limit (hex "4001")] } { service with recordLimit := some 100 }) == some (16384, 100) &&
    limits (meet half) == some (512, 512) && limits meet == some (16384, 16384) &&
    agree (meet { offer with others := [ext .record_size_limit (hex "0040")] }) && agree (meet half) &&
  (do let (ours, theirs) ← sessionsOf (meet half)
      -- The session says it, and the ClientHello does not.
      return limits (meet offer service (withCache [← theirs]) {} (some ours) false)) == some (some (512, 512)) &&
  (do let own ← meet cbc service {} { renegotiates := true }
      let (client, server) ← own.older
      let vectorOf (bytes : Bytes) : Bytes := bytes.extract 5 21
      let (server, one) ← server.send (body 1)
      let (_, two) ← server.send (body 1)
      let next := (own.withClient (Tls.Connection.old (← client.renegotiate cbc first chance))).turns
      let (_, after) ← next.older
      let (_, three) ← after.send (body 1)
      let all := [vectorOf one, vectorOf two, vectorOf three]
      return (all.eraseDups.length, shown (some next) (own.ours.length, own.theirs.length))) ==
    some (3, (["accepted h2", "certificate 1", "complete", "session"], ["greeted", "accepted h2", "complete", "session"]))

#guard records_of_an_older_server

end Net.Test.Tls12Server
