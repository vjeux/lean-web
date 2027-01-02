import Net.Http.Alternatives
import Net.Http.Origins
import Net.Http.Http2Connection
import Net.Http.Http3
import Net.Quic.Connection

/-!
# HTTP/3 over QUIC

`Net.Http3.Connection` says what has to be done to streams, and `Net.Quic.Connection` has them. Here the two are one machine for whoever owns a socket: datagrams of UDP go in and come out, and requests, responses and their parts go in and come out on the other side (RFC 9114, 3.2). Nothing here knows the time, a random number or an address but those that it is given.
-/

namespace Net.Http3

open Net.Http
open Net.Http2 (Head)

/-! ## Before the connection -/

/-- The transport parameters with which a client of HTTP/3 begins: the server may open three one-way streams at least, one each for control and for QPACK's two directions, and write 1,024 bytes at least on each, so that none of them waits for another one: "the transport parameters sent by both clients and servers MUST allow the peer to create at least
three unidirectional streams" (RFC 9114, 6.2), and for the control stream "endpoints SHOULD provide enough flow-control credit to keep the peer's control stream from becoming blocked" (RFC 9114, 6.2.1). What is larger stays as it is. A client that takes datagrams of HTTP takes those of QUIC. [RFC 9114: 6.2/14 to 16; 6.2.1/9; RFC 9297: 2/3] -/
def parametersFor (own : Quic.Parameters) (choices : Choices) : Quic.Parameters :=
  { own with
    initial_max_streams_uni := max own.initial_max_streams_uni (if choices.mostPushes = 0 then 3 else 3 + choices.mostPushes)
    initial_max_stream_data_uni := max own.initial_max_stream_data_uni 1024
    initial_max_data := max own.initial_max_data 16384
    max_datagram_frame_size := if choices.settings.takesDatagrams then max own.max_datagram_frame_size 65535 else own.max_datagram_frame_size }

/-- What a client offers in the handshake for an origin: the protocol `h3`, beside which it can offer others, and the name of the server when that is no address: "clients MUST send the Server Name Indication (SNI; [RFC6066]) TLS extension unless an alternative mechanism to indicate the target host is used" (RFC 9114, 3.2).
[RFC 9114: 3.1/7; 3.2/4, 5, 7, 8] -/
def offerFor (own : Tls13.Offer) (origin : Origin) : Tls13.Offer :=
  { own with serverName := (Reference.of origin.host).hostName?, protocols := if own.protocols.contains protocolId then own.protocols else protocolId :: own.protocols }

/-- Whether a client can try HTTP/3 for an origin by itself, without a word of the server: an address of `https`, whose host and port are those of UDP then, for "[a] client MAY attempt access to a resource with an "https" URI by resolving the host identifier to an IP address, establishing a QUIC connection to that address on the indicated port"
(RFC 9114, 3.1). One of `http` never is: its server is the one that TCP leads to (RFC 9114, 3.1.2), and a service that is announced for it has to say that it serves it. [RFC 9114: 3.1/6; 3.1.2/2, 4] -/
def mayTry (origin : Origin) : Bool := origin.scheme == "https".toUTF8

/-- What a client does next for an origin with `https`, when it has tried the protocols `failed`: HTTP/3 first where it knows of it, and where that gives no connection the versions over TCP: "clients SHOULD attempt to use TCP-based versions of HTTP in this case" (RFC 9114, 3.1). [RFC 9114: 3.1/8; 3.1.1/4] -/
inductive Try where
  | http3 (way : AltSvc.Way)
  | tcp
  | none
deriving DecidableEq

def Try.next (ways : List AltSvc.Way) (origin : Origin) (isKnown : Bool) (failed : List AltSvc.Way) (hasTcpFailed : Bool) : Try :=
  let isOfHttp3 (way : AltSvc.Way) : Bool := way.service.elim (isKnown && mayTry origin) (·.protocol == protocolId)
  match ways.find? fun way => isOfHttp3 way && !failed.contains way with
  | some way => .http3 way
  | Option.none => if hasTcpFailed then .none else .tcp

/-- Whether a connection of HTTP/3 can have a request for another origin: its certificate has to be for that one too, "using the process described in Section 4.3.4 of [HTTP]" (RFC 9114, 3.3), so what it says stays with the connection (`Net.Http.Peer`); the host leads to the same place, and the port is the same one. What is asked for is always what an
`https` address names, for nobody has said that the server answers for another scheme (RFC 9114, 3.1.2), and a server that answers 421 is not asked for that origin again, `misdirected`. It is asked anew for each request, so that a certificate that is no longer good is so for all of them. Once the server has sent an `ORIGIN` frame (RFC 9412), `set` says for which origins it is. When nothing fits, a new connection is made, and only then, for "[c]lients SHOULD NOT open more than one HTTP/3 connection to a given IP address and UDP
port" (RFC 9114, 3.3). [RFC 9114: 3.1/4, 5; 3.1.2/4; 3.3/1, 3 to 7, 9, 10, 13; RFC 9412: 2/2] -/
def mayShare (isNamed : (pattern host : Bytes) → Bool) (peer : Peer) (origin : Origin) (misdirected : List Origin := []) (set : OriginSet := none) (rules : OriginRules := {}) : Bool :=
  origin.scheme == "https".toUTF8 && !misdirected.contains origin && match set with
    | none => peer.isAuthoritative isNamed { major := 3 } origin
    | some _ => set.isFor rules isNamed false peer origin

/-- Whether a request can go in 0-RTT, where somebody may send it twice: "The anti-replay mitigations in [HTTP-REPLAY] MUST be applied when using HTTP/3 with 0-RTT" (RFC 9114, 10.9). So only safe ones without content go there (RFC 8470, 4), and one that gets 425 goes again when the handshake is complete. [RFC 9114: 10.9/2] -/
def mayBeEarly (head : Head) (hasContent : Bool) : Bool := Http2.mayBeEarly head hasContent

/-! ## The connection -/

/-- A connection of HTTP/3 with the QUIC below it. -/
structure Client where
  quic : Quic.Connection
  http : Connection
  /-- What waits until QUIC lets another stream be opened: our own ones first, each with its first bytes. -/
  waiting : List (Use × Bytes) := []
  /-- Requests that went out in early data, in case the server does not take these. -/
  early : List Nat := []

/-- What whoever owns the socket gets to know: of HTTP, and what QUIC says that is not for HTTP. -/
inductive Said where
  | http (own : Event)
  | quic (own : Quic.ConnectionEvent)
deriving DecidableEq

/-- How much is read of a stream at once. -/
def mostRead : Nat := 65536

/-- Open the streams that wait, as far as QUIC lets. -/
def Client.openWaiting : (fuel : Nat) → Client → Client
  | 0, own => own
  | fuel + 1, own => match own.waiting with
    | [] => own
    | (use, bytes) :: rest => match own.quic.openStream true (if use = .control then 0 else 1) with
      | (none, quic) => { own with quic }
      | (some id, quic) =>
        let (http, acts) := own.http.opened use id
        -- A stream that says nothing ends with its first bytes (RFC 9114, 6.2.3).
        let quic := acts.foldl (fun quic act => match act with | .send id bytes isEnd => quic.write id bytes isEnd | _ => quic) (quic.write id bytes (use = .other))
        Client.openWaiting fuel { own with quic, http, waiting := rest }

/-- Do to QUIC what HTTP/3 wants. The end of the connection is its last act: "This results in sending a QUIC CONNECTION_CLOSE frame to the peer indicating that the application layer has terminated the connection" (RFC 9114, 5.3). [RFC 9114: 5.3/2; 8/12] -/
def Client.act (own : Client) (acts : List Act) (now : Nat) : Client × List Said :=
  let (own, said) := acts.foldl (fun (own, said) act => match act with
    | .open' use bytes => ({ own with waiting := own.waiting ++ [(use, bytes)] }, said)
    | .send id bytes isEnd => ({ own with quic := own.quic.write id bytes isEnd }, said)
    | .reset id code => ({ own with quic := own.quic.resetStream id code }, said)
    | .stop id code => ({ own with quic := own.quic.stopStream id code }, said)
    | .datagram bytes => ({ own with quic := ((own.quic.sendDatagram bytes).map (·.2)).getD own.quic }, said)
    | .close code =>
      let (quic, events) := own.quic.close code true .empty now
      ({ own with quic }, said ++ events.map .quic)) (own, [])
  (own.openWaiting (own.waiting.length + 1), said)

/-- A step of HTTP/3, done to QUIC. -/
def Client.step (own : Client) (next : Connection → Outcome) (now : Nat) : Client × List Said :=
  let (http, acts, events) := next own.http
  let (own, said) := { own with http }.act acts now
  (own, events.map .http ++ said)

def Client.then' (first : Client × List Said) (next : Client → Client × List Said) : Client × List Said :=
  let second := next first.1
  (second.1, first.2 ++ second.2)

/-- All that has come on a stream. -/
def Client.readAll (isAuthoritative : Head → Bool) (id now : Nat) : (fuel : Nat) → Client → Client × List Said
  | 0, own => (own, [])
  | fuel + 1, own =>
    let ((bytes, isLast), quic) := own.quic.read id mostRead
    let own := { own with quic }
    if bytes.size = 0 && !isLast then (own, [])
    else Client.then' (own.step (·.received isAuthoritative id bytes isLast) now) fun own => if isLast || bytes.size < mostRead then (own, []) else Client.readAll isAuthoritative id now fuel own

/-- What QUIC says. What a server makes of early data counts here: when it takes none of them, all streams begin again, for its settings of the last time say nothing any more, and the requests that went there can be asked again, for the server has seen none of them. [RFC 9114: 4.1.1/9; 7.2.4.2/8, 11; 10.9/2] -/
def Client.hear (isAuthoritative : Head → Bool) (takesDatagrams : Nat → Bool) (own : Client) (event : Quic.ConnectionEvent) (now : Nat) : Client × List Said :=
  match event with
  | .stream (.readable id) => own.readAll isAuthoritative id now (own.quic.streams.received / mostRead + 2)
  | .stream (.reset id code) => own.step (·.resetBy id code) now
  | .stream (.stopped id code) => own.step (·.stoppedBy id code) now
  | .stream (.openable true) => own.act [] now
  | .datagram bytes => own.step (·.onDatagram bytes takesDatagrams) now
  | .ended _ =>
    let (http, events) := own.http.over
    ({ own with http }, .quic event :: events.map .http)
  | .handshake (.early false) =>
    let again := own.http.streams.map fun one => Said.http (.reset one.id ErrorCode.H3_REQUEST_REJECTED true)
    let (http, acts) := Connection.start own.http.choices
    Client.then' ({ own with http, waiting := [], early := [] }, .quic event :: again) (·.act acts now)
  | _ => (own, [.quic event])

def Client.hearAll (isAuthoritative : Head → Bool) (takesDatagrams : Nat → Bool) (own : Client) (events : List Quic.ConnectionEvent) (now : Nat) : Client × List Said :=
  events.foldl (fun before event => Client.then' before (·.hear isAuthoritative takesDatagrams event now)) (own, [])

/-- A client begins on a connection of QUIC that was made with `offerFor` and `parametersFor`, and whose first `events` these are: our streams are written as soon as they can be opened, with 0-RTT before the server has said a word. "HTTP/3 relies on QUIC version 1 as the underlying transport" (RFC 9114, 3.2), and version 2 is as good (RFC 9369, 5).
`settings` are the server's from the connection that gave the ticket, for early data. [RFC 9114: 3.2/1, 7, 10; 7.2.4.2/6, 10 to 12] -/
def Client.begin (choices : Choices) (quic : Quic.Connection) (events : List Quic.ConnectionEvent) (settings : Option Settings := none) (now : Nat := 0) : Client × List Said :=
  let (http, acts) := Connection.start choices settings
  Client.then' ({ quic, http }, events.map .quic) (·.act acts now)

/-- A datagram of UDP has come. -/
def Client.receive (isAuthoritative : Head → Bool) (own : Client) (datagram : Bytes) (path : Nat) (codepoint : Quic.Codepoint) (now : Nat) (takesDatagrams : Nat → Bool := fun _ => false) : Client × List Said :=
  let (quic, events) := own.quic.receive datagram path codepoint now
  { own with quic }.hearAll isAuthoritative takesDatagrams events now

/-- The time has come that `Quic.Connection.deadline` said. -/
def Client.expire (isAuthoritative : Head → Bool) (own : Client) (now : Nat) : Client × List Said :=
  let (quic, events) := own.quic.expire now
  { own with quic }.hearAll isAuthoritative (fun _ => false) events now

/-- The next datagram of UDP that goes out. -/
def Client.next (own : Client) (random : Bytes) (now : Nat) : Option (Quic.Datagram × Client) :=
  (own.quic.next random now).map fun (datagram, quic) => (datagram, { own with quic })

/-- A request on a stream that QUIC opens for it, by its number; `none` when the server takes no other stream now, or HTTP/3 no other request: then it waits, or goes to another connection. Before the handshake is complete only one goes that may be sent twice. [RFC 9114: 4.1/1, 2; 5.1/3; 5.2/10; 6.1/1, 4; 10.9/2] -/
def Client.request (own : Client) (head : Head) (hasContent : Bool) (now : Nat) (order : List String := Http2.requestNames) (known : Http1.Knowledge := {}) : Option (Nat × Client × List Said) := do
  let isEarly := own.quic.theirParameters.isNone
  guard (own.quic.phase = .running && own.http.canOpen head && (!isEarly || mayBeEarly head hasContent))
  let (some id, quic) := own.quic.openStream false | none
  let (http, acts) ← own.http.request id head hasContent order known
  let (own, said) := { own with quic, http, early := if isEarly then own.early ++ [id] else own.early }.act acts now
  return (id, own, said)

/-- Content, trailers and datagrams for a request, and its end. -/
def Client.send (own : Client) (id : Nat) (data : Bytes) (isEnd : Bool) (now : Nat) : Option (Client × List Said) :=
  (own.http.sendData id data isEnd).map fun (http, acts) => { own with http }.act acts now

def Client.sendTrailers (own : Client) (id : Nat) (known : Http1.Knowledge) (fields : Fields) (now : Nat) : Option (Client × List Said) :=
  (own.http.sendTrailers id known fields).map fun (http, acts) => { own with http }.act acts now

def Client.sendDatagram (own : Client) (id : Nat) (bytes : Bytes) (now : Nat) : Option (Client × List Said) :=
  (own.http.datagram id bytes).map fun act => own.act [act] now

def Client.cancel (own : Client) (id now : Nat) : Client × List Said := own.step (·.cancel id) now

/-- Whether new requests go to another connection: this one goes away, its streams are used up, or it was idle for so long that the server may have forgotten it: clients "SHOULD do so if approaching the idle timeout" (RFC 9114, 5.1). `margin` is how long before that. [RFC 9114: 5.1/2, 3; 5.2/11] -/
def Client.isSpent (own : Client) (now margin : Nat) : Bool :=
  own.http.isClosed || own.http.goaway.isSome || own.quic.phase ≠ .running || own.http.streams.isEmpty && own.quic.deadline.any (· ≤ now + margin) && own.quic.activeAt + margin ≤ now

/-- The end of a connection in order, and at once. [RFC 9114: 5.2/1, 2, 33, 34; 5.3/2] -/
def Client.leave (own : Client) (now : Nat) : Client × List Said :=
  own.step (·.leave) now

def Client.close (own : Client) (now : Nat) (grease : Option Nat := none) : Client × List Said := own.step (·.close grease) now

end Net.Http3
