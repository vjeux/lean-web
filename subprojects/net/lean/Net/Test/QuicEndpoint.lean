import Net.Quic.Endpoint
import Net.Test.QuicConnections

/-!
# Tests of QUIC's endpoint

Whose datagram one is, the answer to those of nobody, what a client remembers of its servers, and what a connection is asked for seldom.
-/

namespace Net.Test.QuicEndpoint

open Net.Quic Net.Test.QuicConnection

open Compression (hex)

/-! ## Whose datagram -/

/-- spec 069 FR9: a datagram is for the connection whose ID its first packet has, with both kinds of headers and in every version; one with an empty ID is for the only connection of its address that has none; all others are for nobody (RFC 9000, 5.1 and 5.2; RFC 8999, 5.3). No ID is there for two connections, and a connection that is over has none. -/
def datagrams_of_connections : Bool :=
  let (here, there) := ("here".toUTF8, "there".toUTF8)
  let short (id : String) : Bytes := hex "40" ++ id.toUTF8 ++ hex "000102030405060708090a0b0c0d0e0f1011121314"
  let long (version : Bytes) (id : String) : Bytes := hex "c0" ++ version ++ ⟨#[id.utf8ByteSize.toUInt8]⟩ ++ id.toUTF8 ++ hex "00 00 15 000102030405060708090a0b0c0d0e0f1011121314"
  let named := (({} : Places).add "12345678".toUTF8 here 3).bind (·.add "abcdefgh".toUTF8 here 4)
  let nameless := ({ idSize := 0 } : Places).add .empty here 5
  named.any (fun own => own.find (short "abcdefgh") there == some 4 && own.find (long (hex "00000001") "12345678") there == some 3 && own.find (long (hex "0a0a0a0a") "12345678") there == some 3 && own.find (short "abcdefgi") here == none && own.find .empty here == none &&
      (own.add "12345678".toUTF8 there 6).isNone && (own.add "1234567".toUTF8 there 6).isNone && (own.drop "12345678".toUTF8).find (short "12345678") here == none &&
      -- What a connection has had is for no other one (RFC 9000, 10.3.2).
      ((own.drop "12345678".toUTF8).add "12345678".toUTF8 there 6).isNone && ((own.without 4).add "abcdefgh".toUTF8 there 6).isNone &&
      ((own.without 4).add "abcdefgi".toUTF8 there 6).isSome  && (own.without 4).find (short "abcdefgh") here == none && (own.without 4).find (short "12345678") here == some 3) &&
    nameless.any fun own => own.find (short "") here == some 5 && own.find (short "") there == none && (own.add .empty here 6).isNone && (own.add .empty there 6).isSome && (own.without 5).find (short "") here == none

#guard datagrams_of_connections

/-! ## Answers to datagrams of nobody -/

/-- spec 069 FR9: a stateless reset looks like a packet with a short header, has the token of the ID at its end, which only a key gives, and is always shorter than what it answers; nothing answers a long header, or a packet that is too short to have been one (RFC 9000, 10.3, 10.3.2 and 10.3.3). -/
def resets_of_an_endpoint : Bool :=
  let (key, random) := (data 32 5, data 30 200)
  let answer (size : Nat) (first : UInt8 := 0x40) : Option Bytes := statelessReset key (⟨#[first]⟩ ++ "12345678".toUTF8 ++ data (size - 9)) random 8
  let token := resetToken key "12345678".toUTF8
  token.any (·.size == 16) && token != resetToken key "12345679".toUTF8 && token != resetToken (data 32 6) "12345678".toUTF8 && resetToken key .empty == none && resetToken (data 31) "12345678".toUTF8 == none &&
    [(1200, 42), (44, 42), (43, 42), (42, 41), (22, 21)].all (fun (size, expected) => (answer size).any fun bytes => bytes.size == expected && bytes[0]! &&& 0xc0 == 0x40 && some (bytes.extract (expected - 16) expected) == token) &&
    answer 21 == none && answer 1200 0xc0 == none

#guard resets_of_an_endpoint

/-- spec 069 FR9: a server says which versions it speaks when a client comes with another one, with both IDs in each other's places, whatever their length is; never to such an answer itself, to a short datagram, or to a version that it speaks (RFC 9000, 5.2.2, 6.1 and 17.2.1; RFC 8999, 6). -/
def answers_about_versions : Bool :=
  let first (version : Bytes) (size : Nat := 1200) : Bytes := let front := hex "c0" ++ version ++ hex "02 aabb 1e" ++ data 30; front ++ Crypto.zeros (size - front.size)
  let answer := negotiationFor [.one, .two] [0x1a2a3a4a] 0x85
  let said := (answer (first (hex "ff00001d"))).bind fun bytes => (VersionNegotiationPacket.codec.parse bytes).toOption.map (bytes[0]!, ·)
  said == some (0xc5, { unused := 0x45, destination_connection_id := data 30, source_connection_id := hex "aabb", supported_version := [1, 0x6b3343cf, 0x1a2a3a4a] }) && answer (first (hex "00000000")) == none && answer (first (hex "00000001")) == none &&
    answer (first (hex "ff00001d") 1199) == none && answer (hex "40" ++ data 1300) == none

#guard answers_about_versions

/-! ## What a client remembers -/

/-- spec 069 FR9: a client takes the newest token of a server once, for the version that the connection had, and after that an older one; the same token comes twice only once; and the QUIC Bit may be 0 from the first packet on for seven days (RFC 9000, 8.1.3 and 19.7; RFC 9369, 5; RFC 9287, 3.1). -/
def tokens_of_servers : Bool :=
  let (a, b, here, there) := ("a.test".toUTF8, "b.test".toUTF8, "here".toUTF8, "there".toUTF8)
  let token (name : String) (came : Nat) (version : Version := .one) : KnownToken := { token := name.toUTF8, servers := [a], address := here, version := version.number, came, greases := true }
  let own := ((({} : Memory).keep (token "first" 10)).keep (token "second" 20)).keep (token "second" 30)
  let (first, after) := own.take a there .one 40
  let (second, last) := after.take a here .one (10 + 604800 * 1000000)
  let strict : Memory := { own with choices := { sameAddress := true } }
  own.tokens.length == 2 && first == some ("second".toUTF8, true) && second == some ("first".toUTF8, false) && (last.take a here .one 50).1 == none && (own.take b here .one 40).1 == none && (own.take a here .two 40).1 == none &&
    (strict.take a there .one 40).1 == none && (strict.take a here .one 40).1 == first && (({ choices := { most := 1 } } : Memory).keep (token "first" 10) |>.keep (token "second" 20)).tokens.length == 1

#guard tokens_of_servers

/-- spec 069 FR9: a client takes the newest ticket of a server once, for the version that the connection had and no other one, and none that is older than the server has said; its age counts in milliseconds (RFC 9369, 5; RFC 9846, 4.3.11.1). -/
def tickets_of_servers : Bool :=
  let (a, b) := ("a.test".toUTF8, "b.test".toUTF8)
  let ticket (name : String) (came : Nat) (version : Version := .one) : KnownTicket :=
    { ticket := { kind := .resumption, identity := name.toUTF8, key := .empty, lifetime := 10, serverName := some a, ageAdd := 7 }, version := version.number, came }
  let own := ((({} : Memory).keepTicket (ticket "first" 1000000)).keepTicket (ticket "second" 2000000)).keepTicket (ticket "other" 3000000 .two)
  let named (found : Option KnownTicket) : Option String := found.bind fun one => String.fromUTF8? one.ticket.identity
  let (second, after) := own.takeTicket (some a) .one 4000000
  let (first, last) := after.takeTicket (some a) .one 4000000
  let late := own.takeTicket (some a) .one 11500000
  named second == some "second" && second.any (fun one => one.age 4000000 == 2000 && one.ticket.obfuscatedAge (one.age 4000000) == 2007) && named first == some "first" && (last.takeTicket (some a) .one 4000000).1.isNone &&
    named (last.takeTicket (some a) .two 4000000).1 == some "other" && (own.takeTicket (some b) .one 4000000).1.isNone && named late.1 == some "second" && late.2.tickets.length == 1 && (own.takeTicket (some a) .one 12500000).1.isNone

#guard tickets_of_servers

/-- spec 069 FR9: a server takes its ticket back for the version of the connection that had it, and only while its keys began no more than 7 days ago, also where the ticket itself is younger (RFC 9369, 5; RFC 9846, 4.7.1). -/
def tickets_that_come_back : Bool :=
  let day := 86400 * 1000
  let own : KnownTicket := { ticket := { kind := .resumption, identity := "a".toUTF8, key := .empty, lifetime := 604800, signedAt := 1000 }, version := Version.one.number, came := 1000 * (1000 + 5 * day) }
  let isFor (now : Nat) (version : Version := .one) : Bool := own.isFor version (1000 * now)
  isFor (1000 + 7 * day) && !isFor (1001 + 7 * day) && isFor (1000 + 6 * day) && !isFor (1000 + 6 * day) .two

#guard tickets_that_come_back

/-- spec 069 FR9: who was sent to this machine from elsewhere doesn't go there (RFC 9000, 21.5.6), and the label of an IPv6 flow has 20 bits, is never 0, and is another one with another connection ID (RFC 9000, 9.7). -/
def addresses_and_flows : Bool :=
  let (home, home6) := (hex "7f000001", hex "00000000000000000000000000000001")
  let label (id : String) := flowLabel (data 32) home6 (data 16) id.toUTF8
  !mayConnect home true && !mayConnect home6 true && !mayConnect (hex "7f123456") true && mayConnect home false && mayConnect (hex "c0000201") true && mayConnect (data 16) true &&
    0 < label "one" && label "one" < 2 ^ 20 && label "one" != label "two" && label "one" == label "one"

#guard addresses_and_flows

/-- spec 069 FR9: who doesn't know the server begins with the oldest version, and the newer ones can follow (RFC 9368, 2.5). -/
def versions_to_begin_with : Bool :=
  Version.firstOf [.two, .one] == .one && Version.firstOf [.two] == .two && Version.firstOf [] == .one && (Version.information .one [.two, .one]).available_versions == [0x6b3343cf, 1]

#guard versions_to_begin_with

/-! ## What a connection is asked for seldom -/

/-- The address that a server prefers, with an ID for it. -/
def preferred : PreferredAddress :=
  { ipv4_address := hex "c0000201", ipv4_port := 4433, ipv6_address := Crypto.zeros 16, ipv6_port := 0, connection_id := "prefers-".toUTF8, stateless_reset_token := data 16 }

/-- spec 069 FR9: a server names an address that it prefers, with an ID whose number is 1: the client gets it once the handshake is confirmed, goes there when the server has answered from there, and both IDs are known to both ends; an address of zeros is none, and one of this machine only for a server on it (RFC 9000, 5.1.1, 9.6 and 21.5.6). -/
def addresses_that_servers_prefer : Bool :=
  (begin.map fun own =>
    let ways (address : PreferredAddress) : Ways := { parameters := { usual with preferred_address := some address } }
    let begun := own.run (ways preferred) 20000
    let done := own.run (ways preferred) 300000
    let home := own.run (ways { preferred with ipv4_address := hex "7f000001" }) 300000
    let moved := (done.client.tryPath 1 true true 3 done.now).map fun client => (({ done with client }.ask (data 5000)).run (ways preferred) 5000000)
    begun.client.preferredAddress false false == none && done.client.preferredAddress false false == some (hex "c0000201", 4433) && done.client.preferredAddress true false == none && home.client.preferredAddress false false == none && home.client.preferredAddress false true == some (hex "7f000001", 4433) &&
      moved.any fun own => own.client.paths.active == 1 && own.client.theirs.on 1 == some "prefers-".toUTF8 && own.got false 0 == some (data 5000) && own.shown.1 == ["complete", "confirmed", "path 1 true", "moved 1"]).getD false

#guard addresses_that_servers_prefer

/-- spec 069 FR9: a path that doesn't carry 1,200 bytes is given up: another one that is only asked for, or the one that is used, and then the connection ends with NO_VIABLE_PATH (RFC 9000, 14.2 and 8.2.4). -/
def paths_that_are_too_narrow : Bool :=
  (begin.map fun own =>
    let own := own.run {} 300000
    let (only, events) := ((own.client.tryPath 1 false false 3 own.now).map (·.tooNarrow 1 own.now)).getD (own.client, [])
    let (over, last) := own.client.tooNarrow 0 own.now
    events.filterMap short == ["path 1 false"] && only.phase == .running && last.filterMap short == ["path 0 false", "ended ours 16 false"] && over.phase != .running).getD false

#guard paths_that_are_too_narrow

/-- spec 069 FR9: a client takes another connection ID of its server on the same path: the server hears that the one before is retired, and gives another one (RFC 9000, 5.1.2 and 9.5). -/
def ids_that_change : Bool :=
  (begin.map fun own =>
    let own := own.run {} 300000
    let after := ({ own with client := own.client.changeId }.ask (data 100)).run {} 900000
    own.client.theirs.on 0 == some "server--".toUTF8 && after.client.theirs.on 0 != some "server--".toUTF8 && (after.client.theirs.on 0).isSome && after.server.any (fun own => !own.ours.has "server--".toUTF8 && own.ours.all.length == 4) && after.client.theirs.all.length == 4 &&
      after.got false 0 == some (data 100) && after.shown == (["complete", "confirmed"], ["complete", "confirmed"])).getD false

#guard ids_that_change

/-- spec 069 FR9: when a path takes less than before, the connection finds that out, goes back to 1,200 bytes, looks for the size anew, and loses nothing (RFC 9000, 14.2). -/
def paths_that_become_narrow : Bool :=
  (begin.map fun own =>
    let own := own.run {} 300000
    let narrow : Ways := { network := fun _ _ bytes => if 1300 < bytes.size then [] else [(0, bytes)] }
    let done := (own.ask (data 20000)).run narrow 25000000
    own.client.paths.now.sizes.size == 1452 && done.got false 0 == some (data 20000) && 1292 < done.client.paths.now.sizes.size && done.client.paths.now.sizes.size ≤ 1300 && done.server.any (·.paths.now.sizes.size ≤ 1300)).getD false

#guard paths_that_become_narrow

/-- spec 069 FR9: datagrams of an application go out by their urgency, beside streams too, and one whose time is over never does, which the application hears (RFC 9221, 5.1 and 5.4). -/
def datagrams_that_wait : Bool :=
  (begin.map fun own =>
    let own := own.run {} 300000
    let sent := do
      let (_, client) ← own.client.sendDatagram "last".toUTF8 5
      let (_, client) ← client.sendDatagram "second".toUTF8 3
      let (_, client) ← client.sendDatagram "first".toUTF8 1
      return { own with client }
    let order := sent.map fun own => (own.run {} 900000).shown.2
    let behind := sent.bind fun own => (own.ask (data 100)).client.nextDatagram?.bind fun (_, _, client) => client.nextDatagram?.bind fun (_, _, client) => some client.nextDatagram?.isNone
    let late := (own.client.sendDatagram "late".toUTF8 3 (some 500000)).map fun (_, client) => (client.deadline.any (· ≤ 500000), (client.expire 499999).2.filterMap short, (client.expire 500000).2.filterMap short)
    order == some ["complete", "confirmed", "datagram first", "datagram second", "datagram last"] && behind == some true && late == some (true, [], ["datagram 0 false"])).getD false

#guard datagrams_that_wait

/-- spec 069 FR9: a client that gets a Handshake packet before the server's Initial packet sends its own again at once, and a server that gets the client's first message again sends its answer again, so that the handshake is complete after two round trips and not after a second (RFC 9002, 6.2.3). -/
def clients_that_hurry : Bool :=
  let ways (hurries : Bool) : Ways := {
    choices := { hurries }
    network := fun number toServer bytes => if toServer || number ≠ 0 then [(0, bytes)] else match Outer.split bytes 6 with
      | .sealed packet :: _ => [(0, bytes.extract packet.bytes.size bytes.size)]
      | _ => [] }
  let after (hurries : Bool) := (begin (ways hurries)).map fun own => ((own.run (ways hurries) 40000).client.handshake.isComplete, (own.run (ways hurries) 900000).client.handshake.isComplete, QuicConnections.isWell 100 (QuicConnections.asks (ways hurries) 100 3000000 9000000 own))
  after true == some (true, true, true) && after false == some (false, false, true)

#guard clients_that_hurry

/-- spec 069 FR9: behind the end of a connection nobody opens or writes a stream, and what has come can still be read; the reason is said in whole characters, in 256 bytes at most, and only when it is UTF-8 (RFC 9000, 10.2 and 19.19). -/
def streams_behind_the_end : Bool :=
  (begin.map fun own =>
    let own := own.run {} 300000
    let server := own.server.map fun server => (server.openStream false).2.write 1 "unread".toUTF8 true
    let own := ({ own with server }).run {} 400000
    let asked := own.ask (data 3000)
    let (closed, _) := asked.client.close 0 true .empty own.now
    let accent (count : Nat) : Bytes := ("".intercalate (List.replicate count "é")).toUTF8
    (closed.openStream false).1.isNone && closed.streams.all.all (fun stream => stream.sending.isNone) && (closed.write 0 (data 10)).streams == closed.streams &&
      Connection.reasonFor (accent 200) == accent 128 && Connection.reasonFor ("a".toUTF8 ++ accent 200) == "a".toUTF8 ++ accent 127 && Connection.reasonFor (hex "61ff") == .empty && Connection.reasonFor "why".toUTF8 == "why".toUTF8).getD false

#guard streams_behind_the_end

end Net.Test.QuicEndpoint
