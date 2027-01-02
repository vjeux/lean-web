import Net.Http.Http2Connection

/-!
# The origins of a connection

"The set of origins (as per [RFC6454]) that a given connection might be used for is known in this specification as the Origin Set"
(RFC 8336, 2.3). A server of HTTP/2 or HTTP/3 says it in ORIGIN frames, and a client asks it before it takes a connection for another
origin.
-/

namespace Net.Http

/-- The Origin Set of a connection, `none` as long as it is uninitialized: then "clients apply the coalescing rules from Section 9.1.1 of
[RFC7540]" (RFC 8336, 2.3). [RFC 8336: 2.3/2] -/
abbrev OriginSet := Option (List Origin)

/-- Which ORIGIN frames a client looks at. -/
structure OriginRules where
  /-- "The ORIGIN frame is a non-critical extension to HTTP/2. Endpoints that do not support this frame can safely ignore it" (RFC 8336,
  2.2). -/
  usesIt : Bool := true
  /-- How many origins a set can have: "clients can monitor their state commitment and close the connection if it is too high" (RFC 8336,
  4). -/
  most : Nat := 1000
  /-- "Additionally, clients MAY avoid consulting DNS to establish the connection's authority for new requests to origins in the Origin Set;
  however, those that do so face new risks" (RFC 8336, 2.4). -/
  trustsIt : Bool := false
deriving DecidableEq, Repr

/-- The origin that the set begins with: ""https"", "the value sent in Server Name Indication (SNI) […] converted to lower case; if SNI is not
present, the remote address of the connection (i.e., the server's IP address)", as a host is written, and "the remote port of the
connection" (RFC 8336, 2.3). Behind an alternative service these are the name of the origin and the port of the service. -/
def OriginSet.initial (serverName : Option Bytes) (address : Bytes) (port : Nat) : Origin :=
  { scheme := "https".toUTF8, host := lower (serverName.getD address), port }

/-- With an ORIGIN frame. The first one makes the set, with the first origin in it, and "subsequent ones […] allow the server to
incrementally add new origins" (RFC 8336, 2.3). It says nothing when the connection goes to a proxy, for "[c]lients configured to use a
proxy MUST ignore any ORIGIN frames received from it", nor when it speaks "h2c", for "the ORIGIN frame is only valid on connections with
the "h2" protocol identifier or when specifically nominated by the protocol's definition" (RFC 8336, 2.2), as HTTP/3's does (RFC 9412, 2):
`isNominated`. `none` when there are too many of them, and the connection ends then. [RFC 8336: 2.2/11; 2.3/4; A/3, 5, 11, 18] -/
def OriginSet.add (rules : OriginRules) (isProxy isNominated : Bool) (initial : Origin) (own : OriginSet) (all : List Origin) :
    Option OriginSet :=
  if !rules.usesIt || isProxy || !isNominated then some own
  else
    let set := (own.getD [initial] ++ all).eraseDups
    if rules.most < set.length then none else some (some set)

/-- A 421 on the connection: "Upon receipt of a response with this status code, implementing clients MUST create the ASCII serialization of the
corresponding request's origin […] and remove it from the connection's Origin Set, if present" (RFC 8336, 2.3). -/
def OriginSet.misdirected (own : OriginSet) (origin : Origin) : OriginSet :=
  own.map (·.filter (· != origin))

/-- Whether a connection can be used for an origin. Without a set that is as RFC 9113, 9.1.1 has it (`Http2.canReuse`). With one, clients
"MUST NOT consider a connection to be authoritative for an origin not present in the Origin Set", and "the server is still required to
authenticate with a certificate that passes suitable checks", while the set says for which ports it is (RFC 8336, 2.4). That the host leads
to the same server is asked unless the client trusts the set for it. An origin of `http` has no certificate that could say so. [RFC 8336: 2.3/3; 2.4/5] -/
def OriginSet.isFor (rules : OriginRules) (isNamed : (pattern host : Bytes) → Bool) (own : OriginSet) (isProxy : Bool) (peer : Peer)
    (origin : Origin) : Bool :=
  match own with
  | none => Http2.canReuse isNamed isProxy peer origin
  | some set => set.contains origin && origin.scheme == "https".toUTF8 &&
      peer.identities.any ((Reference.of origin.host).matches isNamed) &&
      (rules.trustsIt || origin.host == peer.origin.host || peer.isReachable origin.host)

/-- A connection as a client asks for it: its set, what is known of its server, and whether it goes to a proxy. [RFC 8336: 2.3/2] -/
structure HeldConnection where
  set : OriginSet := none
  peer : Peer
  isProxy : Bool := false

/-- Whether a connection gives way to another one: "clients SHOULD NOT emit new requests on any connection whose Origin Set is a proper subset
of another connection's Origin Set, and they SHOULD close it once all outstanding requests are satisfied" (RFC 8336, 2.4), which
`Http2.Connection.leave` does: behind it the requests that are there go on. -/
def OriginSet.givesWay (own : OriginSet) (others : List OriginSet) : Bool :=
  match own with
  | none => false
  | some set => others.any fun
    | some other => set.all other.contains && !other.all set.contains
    | none => false

/-- The connection that a request for an origin takes, by its place among those that are there: clients "SHOULD use the connection for all
requests to origins in the Origin Set for which the connection is authoritative, unless there are operational reasons for opening a new
connection", and of several they take none that gives way to another one of them (RFC 8336, 2.4). `none` says that a new one is opened. -/
def HeldConnection.choose (rules : OriginRules) (isNamed : (pattern host : Bytes) → Bool) (all : List HeldConnection) (origin : Origin) :
    Option Nat :=
  let good := all.zipIdx.filter fun (own, _) => own.set.isFor rules isNamed own.isProxy own.peer origin
  (good.find? fun (own, _) => !own.set.givesWay (good.map (·.1.set))).map (·.2)

end Net.Http
