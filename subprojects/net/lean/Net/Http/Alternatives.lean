import Net.Gen.Grammar.AltSvc
import Net.Http.Cache
import Net.Http.Client
import Net.Http.Http2Extensions

/-!
# Alternative services

"An alternative service can be used to interact with the resources on an origin server at a separate location on the network, possibly
using a different protocol configuration" (RFC 7838, 2). What the field `Alt-Svc` says, what a client keeps of it and for how long, and
which one a request takes. The frame ALTSVC of HTTP/2 has the same value in it (`Net.Http.Http2Extensions`).
-/

namespace Net.AltSvc

open Net.Http Net.Grammar

/-! ## The field -/

/-- An alternative service: "Formally, an alternative service is identified by the combination of" these three (RFC 7838, 2). [RFC 7838: 2/21, 22] -/
structure Service where
  /-- "An Application Layer Protocol Negotiation (ALPN) protocol name". It "implicitly includes TLS in the suite of protocols it
  identifies, unless specified otherwise in its definition", as `h2c` does. -/
  protocol : Bytes
  /-- "A host, as per [RFC3986], Section 3.2.2", in small letters. -/
  host : Bytes
  port : Nat
deriving DecidableEq, Repr

/-- One that a field offers, and for how long. -/
structure Alternative where
  protocol : Bytes
  /-- `none` when it is the host of the origin: "The "alt-authority" component consists of an OPTIONAL uri-host […], a colon (":"), and a
  port number" (RFC 7838, 3). -/
  host : Option Bytes := none
  port : Nat
  /-- How many seconds after the response was generated it is fresh: "it is considered fresh for 24 hours from generation of the message.
  This can be modified with the "ma" (max-age) parameter" (RFC 7838, 3.1). -/
  maxAge : Nat := 86400
  /-- It "is potentially useful beyond a network configuration change" (RFC 7838, 3.1). -/
  persists : Bool := false
deriving DecidableEq, Repr

/-- What a value of `Alt-Svc` says. [RFC 7838: 3/3] -/
inductive Offered where
  /-- "[T]he origin requests all alternatives for that origin to be invalidated" (RFC 7838, 3). -/
  | clear
  /-- They are "the server's preference (with the first value being the most preferred alternative)" (RFC 7838, 3). -/
  | services (all : List Alternative)
deriving DecidableEq, Repr

/-- A text without its escapes: `%3D` is `=` (see RFC 3986, 2.1). A `%` without two digits behind it stays. [RFC 7838: 3/22] -/
def unescaped : List UInt8 → List UInt8
  | 0x25 :: a :: b :: more =>
    match hexValue? a, hexValue? b with
    | some x, some y => UInt8.ofNat (16 * x + y) :: unescaped more
    | _, _ => 0x25 :: unescaped (a :: b :: more)
  | b :: more => b :: unescaped more
  | [] => []

/-- One member of the list. "Unknown parameters MUST be ignored. That is, the values (alt-value) they appear in MUST be processed as if the
unknown parameter was not present" (RFC 7838, 3), and "Clients MUST ignore "persist" parameters with values other than "1"" (RFC 7838,
3.1); so is `ma` when it is no number. "Note that all field elements that allow "quoted-string" syntax MUST be processed as per Section
3.2.6 of [RFC7230]" (RFC 7838, 3), for whom it is the same to stand between quotation marks. `none` for one that has not the form of an
`alt-value`, or whose authority is none. [RFC 7838: 3/16, 18, 19, 33; 3.1/1] -/
def Alternative.parse? (own : Bytes) : Option Alternative := do
  guard ((Grammar.AltSvc.alt_value.find own).isSome)
  let service :: more := parts own | none
  let (protocol, authority) := service.toList.span (· != 0x3d)
  let authority := Authority.parse (unquoted ⟨(authority.drop 1).toArray⟩)
  let port ← authority.port.bind decimal?
  guard (authority.userinfo.isNone && 0 < port && port < 2 ^ 16)
  guard (authority.host.size = 0 || (Grammar.AltSvc.uri_host.find authority.host).isSome)
  let all := (more.filter (·.size != 0)).map parameter
  return {
    protocol := ⟨(unescaped protocol).toArray⟩, host := if authority.host.size = 0 then none else some (lower authority.host), port
    maxAge := ((all.lookup "ma".toUTF8).bind seconds?).getD 86400, persists := all.lookup "persist".toUTF8 == some "1".toUTF8 }

/-- What a field says, from all of its lines, or the value of a frame. "A field value containing the special value "clear" indicates that
the origin requests all alternatives for that origin to be invalidated (including those specified in the same response, in case of an
invalid reply containing both "clear" and alternative services)" (RFC 7838, 3). A member that is none is left out, and `none` is for a
field without one that is: it says nothing. [RFC 7838: 3/3, 26, 27] -/
def Offered.read? (lines : List Bytes) : Option Offered :=
  let all := lines.flatMap members
  if all.contains "clear".toUTF8 then some .clear
  else match all.filterMap Alternative.parse? with
    | [] => none
    | some_ => some (.services some_)

/-- The name of a protocol in the field: "Octets not allowed in tokens […] MUST be percent-encoded […]. Consequently, the octet representing
the percent character "%" (hex 25) MUST be percent-encoded as well", others "MUST NOT be percent-encoded", and "uppercase hex digits MUST be
used", so that there is "precisely one way to represent any ALPN protocol name" (RFC 7838, 3). [RFC 7838: 3/22] -/
def escapedProtocol (own : Bytes) : Bytes :=
  let digit (n : Nat) : UInt8 := UInt8.ofNat (if n < 10 then 0x30 + n else 0x37 + n)
  ⟨(own.toList.flatMap fun b =>
    if isTchar b && b != 0x25 then [b] else [0x25, digit (b.toNat / 16), digit (b.toNat % 16)]).toArray⟩

/-- How one is written (RFC 7838, 3). Its two parameters are there where they say something else than what holds without them. -/
def Alternative.write (own : Alternative) : Bytes :=
  escapedProtocol own.protocol ++ "=".toUTF8 ++ quoted (own.host.getD .empty ++ (":" ++ toString own.port).toUTF8) ++
    (if own.maxAge = 86400 then .empty else ("; ma=" ++ toString own.maxAge).toUTF8) ++
    if own.persists then "; persist=1".toUTF8 else .empty

/-- The value of a field or of a frame. -/
def Offered.write : Offered → Bytes
  | .clear => "clear".toUTF8
  | .services all => join commaSpace (all.map Alternative.write)

/-! ## What a client keeps -/

/-- An alternative service that a client has for an origin. "Additionally, each alternative service MUST have a freshness lifetime, expressed
in seconds" (RFC 7838, 2). -/
structure Known where
  origin : Origin
  service : Service
  /-- The time from which on no new connection is made to it. -/
  until_ : Time
  persists : Bool
deriving DecidableEq, Repr

/-- What a client does with alternative services where it can choose. -/
structure Rules where
  /-- "By their nature, alternative services are OPTIONAL: clients do not need to use them" (RFC 7838, 2.4). -/
  usesThem : Bool := true
  /-- The names of the protocols that this client speaks, the ones that it likes best first: "it chooses the most suitable according to its
  own criteria" (RFC 7838, 2.4). Without any it takes those that the server names, in the server's order. -/
  speaks : List Bytes := []
  /-- "Clients MAY impose additional criteria for establishing reasonable assurances" (RFC 7838, 2.1): only services on the host of the
  origin. -/
  staysOnHost : Bool := false
  /-- By the same words, none for an origin of `http`, whose requests would go over TLS then. -/
  needsHttps : Bool := false
  /-- Whether the client can say the name of a server: "A client MUST NOT use a TLS-based alternative service unless the client supports
  TLS Server Name Indication (SNI)" (RFC 7838, 2.3). -/
  sendsNames : Bool := true
  /-- "[I]f the connection to the alternative service fails or is unresponsive, the client MAY fall back to using the origin or another
  alternative service" (RFC 7838, 2.4). -/
  fallsBack : Bool := true
  /-- "When using an alternative service, clients SHOULD include an Alt-Used header field in all requests" (RFC 7838, 5). -/
  saysUsed : Bool := true
  /-- Whether a request waits for the new connection to a service though another one is there: "The client does not need to block requests on
  any existing connection; it can be used until the alternative connection is established. However, if the security properties of the
  existing connection are weak (for example, cleartext HTTP/1.1), then it might make sense to block" (RFC 7838, 2.4). -/
  waits : Bool := false
deriving DecidableEq, Repr

/-- How many seconds ago a response was generated when it came, by its `Age` and by how long it took: "See Section 4.2.3 of [RFC7234] for
details on determining the response age" (RFC 7838, 3.1). That section is 4.2.3 of RFC 9111 now. [RFC 7838: 3.1/5, 11] -/
def ageAt (headers : Fields) (asked came : Time) : Nat :=
  max (came - dateValue headers came).toNat (ageValue headers + (came - asked).toNat)

/-- What a client has behind an offer for an origin, by whichever way it came: "its value invalidates and replaces all cached alternative
services for that origin" (RFC 7838, 3.1). `age` is how old the offer is, for "[t]he delta-seconds value indicates the number of seconds
since the response was generated for which the alternative service is considered fresh". One that is over already is not kept. [RFC 7838: 2.2/4; 3.1/5, 10] -/
def Known.replace (all : List Known) (origin : Origin) (offered : Offered) (now : Time) (age : Nat := 0) : List Known :=
  let others := all.filter (·.origin != origin)
  match offered with
  | .clear => others
  | .services services => others ++ (services.filter (age < ·.maxAge)).map fun one =>
      { origin, service := { protocol := one.protocol, host := one.host.getD origin.host, port := one.port }
        until_ := now + (one.maxAge - age : Nat), persists := one.persists }

/-- With a response: "An Alt-Svc header field in a 421 (Misdirected Request) response MUST be ignored" (RFC 7838, 6), and one without the
field, or with nothing in it that is an offer, changes nothing. One that a cache answers has said it before. [RFC 7838: 2.4/4; 3.1/1, 11] -/
def Known.hear (all : List Known) (origin : Origin) (status : Nat) (headers : Fields) (asked came : Time) : List Known :=
  match if status = 421 then none else Offered.read? (headers.values "Alt-Svc") with
  | none => all
  | some offered => Known.replace all origin offered came (ageAt headers asked came)

/-- With an ALTSVC frame: that is "semantically equivalent to receiving an Alt-Svc header field. As a result, the ALTSVC frame causes
alternative services for the corresponding origin to be replaced", and "An association with an origin that the client does not consider
authoritative for the current connection MUST be ignored" (RFC 7838, 4). `originOf` says for which origin the request on a stream is. [RFC 7838: 4/5, 13, 21] -/
def Known.told (all : List Known) (isAuthoritative : Origin → Bool) (originOf : Nat → Option Origin) (about : Http2.About) (value : Bytes)
    (now : Time) : List Known :=
  let origin := match about with
    | .stream id => originOf id
    | .origin own => some own
  match origin.filter isAuthoritative, Offered.read? [value] with
  | some origin, some offered => Known.replace all origin offered now
  | _, _ => all

/-- Another network: "clients SHOULD remove from cache all alternative services that lack the "persist" flag with the value "1" when they
detect such a change" (RFC 7838, 2.2; RFC 7838, 3.1). [RFC 7838: 3.1/14] -/
def Known.changeNetwork (all : List Known) : List Known :=
  all.filter (·.persists)

/-- When what an origin has stored is cleared, such as its cookies, "any alternative service information MUST be removed" (RFC 7838,
9.4). -/
def Known.forget (all : List Known) (which : Origin → Bool) : List Known :=
  all.filter (!which ·.origin)

/-- A 421 from an alternative service: "Clients receiving 421 (Misdirected Request) from an alternative service MUST remove the
corresponding entry from its alternative service cache (see Section 2.2) for that origin" (RFC 7838, 6). -/
def Known.misdirected (all : List Known) (origin : Origin) (service : Service) : List Known :=
  all.filter fun own => !(own.origin == origin && own.service == service)

/-! ## Which one a request takes -/

/-- Whether a protocol has no TLS below it: "the "h2c" protocol, the client cannot use it, because there is no mechanism (at the time of the publication of this
specification) in that protocol to establish the relationship between the origin and the alternative" (RFC 7838, 2.1). All other names
have TLS in them: "an ALPN protocol name implicitly includes TLS in the suite of protocols it identifies, unless specified otherwise in its
definition" (RFC 7838, 2), `http/1.1` too: it "identifies HTTP/1.1 over TLS". -/
def isWithoutTls (protocol : Bytes) : Bool :=
  protocol == "h2c".toUTF8

/-- Whether a client can use a service for an origin at all. It has to have "reasonable assurances that the alternative service is under
control of and valid for the whole origin", which "can be established through use of a TLS-based protocol with the certificate checks"
(RFC 7838, 2.1): that the certificate is for the origin is asked behind the handshake (`isAssured`). -/
def Service.isUsable (rules : Rules) (origin : Origin) (own : Service) : Bool :=
  rules.usesThem && rules.sendsNames && !isWithoutTls own.protocol && (rules.speaks.isEmpty || rules.speaks.contains own.protocol) &&
    (!rules.staysOnHost || own.host == origin.host) && (!rules.needsHttps || origin.scheme == "https".toUTF8)

/-- The services that a request to an origin can take now, the best first. "[T]he client SHOULD use that alternative service for all requests
to the associated origin as soon as it is available, provided the alternative service information is fresh" (RFC 7838, 2.4), and what the
server likes best comes first among those of one protocol (RFC 7838, 3). None to a proxy: "A client configured to use a proxy for a given
request SHOULD NOT directly connect to an alternative service for this request, but instead route it through that proxy" (RFC 7838,
2.4). [RFC 7838: 2.4/3, 5; 3/27] -/
def Known.choices (rules : Rules) (all : List Known) (origin : Origin) (now : Time) (isProxied : Bool := false) : List Service :=
  let fresh := (all.filter fun own => own.origin == origin && now < own.until_ && own.service.isUsable rules origin).map (·.service)
  if isProxied then []
  else if rules.speaks.isEmpty then fresh
  else rules.speaks.eraseDups.flatMap fun name => fresh.filter (·.protocol == name)

/-! ## The way to a service -/

/-- A way to the resources of an origin. Who asks for them never sees which one was taken: "the URI being accessed and all information derived
from it (scheme, host, and port) are the same as before" (RFC 7838, 2), so the origin stays beside it, and `Host` is made of that. [RFC 7838: 2/10, 16] -/
structure Way where
  origin : Origin
  /-- `none` for the origin itself: "the default route is derived from the origin itself and the other routes are introduced based on
  alternative-service information" (RFC 7838, 2). -/
  service : Option Service := none
deriving DecidableEq, Repr

/-- To which host and port the connection goes. [RFC 7838: 3/16] -/
def Way.place (own : Way) : Bytes × Nat :=
  own.service.elim (own.origin.host, own.origin.port) fun service => (service.host, service.port)

/-- The name that TLS says there: "the SNI information provided in TLS by the client will be that of the origin, not the alternative" (RFC
7838, 2.3). -/
def Way.serverName (own : Way) : Option Bytes :=
  (Reference.of own.origin.host).hostName?

/-- All ways to an origin, in the order in which a client tries them. A client that does not fall back has only the first one. -/
def Known.ways (rules : Rules) (all : List Known) (origin : Origin) (now : Time) (isProxied : Bool := false) : List Way :=
  let ways := (Known.choices rules all origin now isProxied).map (fun service => { origin, service := some service }) ++ [{ origin }]
  if rules.fallsBack then ways else ways.take 1

/-- What a client does for a request. -/
structure Plan where
  /-- The connection that the request takes now, and `none` while it waits for the one that is opened. -/
  takes : Option Way
  /-- The connection that is opened, before the request goes out or beside it. Without one of the two the request cannot go out. -/
  opens : Option Way := none
deriving DecidableEq, Repr

/-- How a request goes out. `there` are the connections that the client has, and `failed` are the ways that it has tried for this request without
success: those that could not be opened, for which "the client MAY fall back to using the origin or another alternative service" (RFC 7838,
2.4), and one that answered 421, behind which a client may "retry the request, either at another alternative server, or at the origin",
whatever its method is (RFC 7838, 6).

The best way is taken if its connection is there. If another one is there, "[s]ubsequent requests can start using this new connection
immediately or can continue using the existing connection while the new connection is created" (RFC 7838, 3), and a connection to a service
whose time is over is as good as any: "Clients with existing connections to an alternative service do not need to stop using it when its
freshness lifetime ends" (RFC 7838, 2.2). [RFC 7838: 2.4/3; 3/29] -/
def Known.plan (rules : Rules) (all : List Known) (origin : Origin) (now : Time) (there : List Way) (failed : List Way := [])
    (isProxied : Bool := false) : Plan :=
  let ways := (Known.ways rules all origin now isProxied).filter (!failed.contains ·)
  let mine := there.filter fun own => own.origin == origin && !failed.contains own && (!isProxied || own.service.isNone)
  match ways with
  | [] => { takes := none }
  | best :: _ =>
    if mine.contains best then { takes := some best }
    else match (ways.find? mine.contains).or mine.head? with
      | none => { takes := none, opens := some best }
      | some other =>
        if best.service.isNone then { takes := some other }
        else { takes := if rules.waits then none else some other, opens := some best }

/-- Whether a connection to a service can take requests for the origin: its certificate is for "the origin's host name, not that of the
alternative" (RFC 7838, 2), "any certificate-pinning validation" is done "just as they would on direct connections to the origin" (RFC 7838,
9.2), and the handshake has chosen the protocol that was offered: else "the connection to the alternative service MUST be considered to have
failed" (RFC 7838, 2.4). `meetsPins` says of the certificates whether they have what is pinned for a host. [RFC 7838: 2/22] -/
def Way.isAssured (isNamed : (pattern host : Bytes) → Bool) (meetsPins : (host : Bytes) → Bool) (own : Way) (identities : Option Identities)
    (chosen : Option Bytes) : Bool :=
  own.service.all fun service => chosen == some service.protocol && meetsPins own.origin.host &&
    identities.any ((Reference.of own.origin.host).matches isNamed)

/-- The field with which a request says which service it took, "just as the Host header field […] identifies the host and port of the origin"
(RFC 7838, 5): so the port is there when it is not the one of the scheme. [RFC 7838: 2/10, 16; 2.4/8; 5/6] -/
def Way.used (rules : Rules) (own : Way) : Fields :=
  match own.service with
  | some service => if !rules.saysUsed then [] else
      let port : Bytes := if defaultPort own.origin.scheme == some service.port then .empty else (":" ++ toString service.port).toUTF8
      [{ name := "Alt-Used".toUTF8, value := service.host ++ port }]
  | none => []

end Net.AltSvc
