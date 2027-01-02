import Compression.Deflate.Negotiation
import Crypto.Encoding.Base
import Crypto.Hash.Function
import Net.Gen.Grammar.WebSocket
import Net.Http.Client
import Net.Http.Http1
import Net.Http.Http2

/-!
# How a connection of WebSocket begins

What an address of WebSocket says, the request that asks a server of HTTP for a connection, and what of the answer makes one
(RFC 6455, 3, 4.1, 4.3 and 9.1), with "permessage-deflate" as the one extension (RFC 7692, 5 and 7.1). Here is the client's side.
-/

namespace Net.WebSocket

open Net.Http Net.Grammar
open Net.Http1 (Asked)

/-! ## Addresses -/

/-- The components of an address of WebSocket, which "[a] client will need to supply" (RFC 6455, 4.1). [RFC 6455: 4.1/3, 7; 12/9] -/
structure Address where
  host : Bytes
  port : Nat
  /-- What the request asks for: "/" where the path is empty, the path, and the query behind a "?". The text leaves the "?" out where the
  query is empty; no browser does. [RFC 6455: 3/7 to 10] -/
  resource : Bytes
  /-- "The URI is called "secure" (and it is said that "the secure flag is set") if the scheme component matches "wss"
  case-insensitively" (RFC 6455, 3). [RFC 6455: 3/5] -/
  isSecure : Bool
deriving DecidableEq, Repr

/-- The components of an address, and none where it is no address of WebSocket: "If any of the components are invalid, the client MUST
_Fail the WebSocket Connection_ and abort these steps" (RFC 6455, 4.1). "The port component is OPTIONAL; the default for "ws" is port 80, while
the default for "wss" is port 443" (RFC 6455, 3). A fragment "MUST NOT be used on these URIs", and a "#" in the other parts is one of a
fragment when it is not written `%23` (RFC 6455, 3). Schemes and hosts are the same in any case: "_Converting a string to ASCII lowercase_
means replacing all characters in the range U+0041 to U+005A" (RFC 6455, 2.1), and nothing else. [RFC 6455: 2.1/8, 9; 3/4, 5, 7 to 12; 4.1/11, 12;
12/9] -/
def Address.of? (uri : Uri) : Option Address := do
  let scheme := lower (← uri.scheme)
  let isSecure := scheme == "wss".toUTF8
  guard (isSecure || scheme == "ws".toUTF8)
  guard uri.fragment.isNone
  let authority := Authority.parse (← uri.authority)
  guard (authority.host.size != 0 && (WebSocket.host.find authority.host).isSome)
  let port ← match authority.port with
    | some port => decimal? port
    | none => some (if isSecure then 443 else 80)
  guard (port < 2 ^ 16)
  let path := if uri.path.size = 0 then "/".toUTF8 else uri.path
  guard (isValue path && (uri.query.all isValue))
  return { host := lower authority.host, port, isSecure, resource := path ++ uri.query.elim .empty ("?".toUTF8 ++ ·) }

/-- The port in an address, where it is not the one of its scheme. -/
def Address.portPart (own : Address) : Bytes :=
  if own.port = (if own.isSecure then 443 else 80) then .empty else (":" ++ toString own.port).toUTF8

/-- The address with these components. A script that says which proxy to take gets this one: "the URI to pass the function MUST be
constructed from /host/, /port/, /resource name/, and the /secure/ flag using the definition of a WebSocket URI as given in Section 3"
(RFC 6455, 4.1). [RFC 6455: 4.1/31] -/
def Address.write (own : Address) : Bytes :=
  (if own.isSecure then "wss://" else "ws://").toUTF8 ++ own.host ++ own.portPart ++ own.resource

/-- The same as one of HTTP, for what HTTP does with a request: cookies, proxies, TLS. -/
def Address.http (own : Address) : Uri :=
  Uri.parse ((if own.isSecure then "https://" else "http://").toUTF8 ++ own.host ++ own.portPart ++ own.resource)

/-! ## The way to the server -/

/-- The proxies that somebody has set. -/
structure Proxies where
  socks : Option Origin := none
  https : Option Origin := none
  http : Option Origin := none
deriving DecidableEq, Repr

/-- The proxy of a connection of WebSocket: "a SOCKS5 [RFC1928] proxy for WebSocket connections, if available, or failing that, to prefer the
proxy configured for HTTPS connections over the proxy configured for HTTP connections" (RFC 6455, 4.1). [RFC 6455: 4.1/30] -/
def Proxies.choose (own : Proxies) : Option Origin :=
  own.socks.or (own.https.or own.http)

/-- The way to the server: "the client SHOULD connect to that proxy and ask it to open a TCP connection to the host given by /host/ and the
port given by /port/", and without one "a direct TCP connection SHOULD be opened" (RFC 6455, 4.1). A tunnel is asked for with `CONNECT`, with
what the proxy wants to know of who asks. Through it goes the same as without it, TLS too: "all further communication on this channel MUST
run through the encrypted tunnel", and the client says in its handshake which host it means, as `Route.serverNames` has it (RFC 6455, 4.1).
[RFC 6455: 4.1/24, 28, 29, 36 to 40; 10.6/2] -/
def Address.route (own : Address) (proxy : Option Origin) : Option Route :=
  Route.of (fun _ => proxy) own.http true

/-- What a connection that is being made goes to: a machine and a port, or only a name where nobody knows the machine, "for example, because
all communication is being done through a proxy server that performs DNS queries itself" (RFC 6455, 4.1). -/
inductive Peer where
  | address (ip : Bytes) (port : Nat)
  | name (host : Bytes) (port : Nat)
deriving DecidableEq, Repr

/-- Whether one more connection may be made now beside those that are being made. "There MUST be no more than one connection in a CONNECTING
state. If multiple connections to the same IP address are attempted simultaneously, the client MUST serialize them", and where the address
is not known "the client MUST assume for the purposes of this step that each host name refers to a distinct remote host, and instead the
client SHOULD limit the total number of simultaneous pending connections to a reasonably low number" (RFC 6455, 4.1): `most`. Two ports of one
address are two peers, by the erratum 3473. [RFC 6455: 4.1/14 to 17] -/
def mayConnect (most : Nat) (pending : List Peer) (peer : Peer) : Bool :=
  !pending.contains peer && match peer with
    | .address .. => true
    | .name .. => (pending.filter (· matches .name ..)).length < most

/-! ## What the client asks for -/

/-- An extension as a header has it: a name, and parameters with a value or none. The quotation marks are gone from a value. -/
structure Extension where
  name : Bytes
  parameters : List (Bytes × Option Bytes) := []
deriving DecidableEq, Repr

/-- How one is written. A value is a token here, so it needs no quotation marks. -/
def Extension.write (own : Extension) : Bytes :=
  join "; ".toUTF8 (own.name :: own.parameters.map fun (name, value) => name ++ value.elim .empty ("=".toUTF8 ++ ·))

/-- The extensions that `Sec-WebSocket-Extensions` lists, from all its lines: "like other HTTP header fields, this header field MAY be split or
combined across multiple lines" (RFC 6455, 9.1). None where there is no such field, and an error for a value "that does not conform to the
ABNF" (RFC 6455, 9.1), for which a value in quotation marks has to be a token too. The order is that of the header, for "the order of extensions
is significant" (RFC 6455, 9.1). The rules of RFC 2616 leave room for white space between two words and for members of a list that are empty,
and so does the grammar here.
A response too may have several (erratum 3433). [RFC 6455: 4.1/80; 4.3/1, 8, 9, 11; 9.1/1 to 5, 13, 16; 11.3.2/10, 11; RFC 7692: 5.2/2 to 11] -/
def extensionsOf (headers : Fields) : Option (Except Unit (List Extension)) :=
  let lines := headers.values "Sec-WebSocket-Extensions"
  if lines.isEmpty then none
  else
    let value := join commaSpace lines
    if !(WebSocket.Sec_WebSocket_Extensions .recipient).accepts value then some (.error ())
    else
      let one (own : Bytes) : Extension :=
        match parts own with
        | [] => { name := .empty }
        | name :: more => { name, parameters := more.map fun own =>
            let (name, rest) := own.toList.span (· != 0x3d)
            (trim ⟨name.toArray⟩, if rest.isEmpty then none else some (unquoted (trim ⟨(rest.drop 1).toArray⟩))) }
      let all := (members value).map one
      some (if all.all fun own => own.parameters.all (·.2.all isToken) then .ok all else .error ())

/-- "permessage-deflate" with these parameters (RFC 7692, 7). -/
def deflate (said : Compression.Deflate.Said) : Extension :=
  { name := Compression.Gen.Deflate.Messages.extension.toUTF8
    parameters := said.parameters.map fun (name, value) => (name.toUTF8, value.map String.toUTF8) }

/-- What a client wants of a server. -/
structure Offer where
  address : Address
  /-- The nonce: "a randomly selected 16-byte value", and it "MUST be selected randomly for each connection" (RFC 6455, 4.1).
  [RFC 6455: 4.1/58, 59] -/
  nonce : Bytes
  /-- "The request MUST include a header field with the name |Origin| [RFC6454] if the request is coming from a browser client. If the
  connection is from a non-browser client, the request MAY include this header field", and "[t]he value of this header field is the ASCII
  serialization of origin of the context in which the code establishing the connection is running" (RFC 6455, 4.1).
  [RFC 6455: 4.1/4, 62 to 64] -/
  origin : Option Bytes := none
  /-- "one or more comma-separated subprotocol the client wishes to speak, ordered by preference" (RFC 6455, 4.1). [RFC 6455: 4.1/73, 74] -/
  protocols : List Bytes := []
  /-- What the client offers of "permessage-deflate", the one that it wants most first: "A client may also offer multiple PMCE choices to the
  server by including multiple elements in the "Sec-WebSocket-Extensions" header, one for each PMCE offered" (RFC 7692, 5). "WebSocket clients
  MAY request extensions" (RFC 6455, 9), and a name that is registered: this is the one that they have. Each says how large a window the server may have, 32,768 bytes
  where it says none, and with what window the client may write. [RFC 6455: 4.1/78, 79; 9/1; 9.1/15; 9.2/2; RFC 7692: 5/1, 4, 5, 7, 16, 23; 5.1/12] -/
  deflates : List Compression.Deflate.Said := [{ clientWindowBits := some none }]
  /-- Without the extension the client does not go on: it closes the connection that it has got, with 1010 (RFC 6455, 7.4.1; RFC 7692, 5.1). -/
  needsDeflate : Bool := false
  /-- "The request MAY include any other header fields, for example, cookies [RFC6265] and/or authentication-related header fields"
  (RFC 6455, 4.1). [RFC 6455: 4.1/82] -/
  others : Fields := []
deriving Repr

/-- Base64 as RFC 4648 has it, with `=` at its end. -/
def base64 (own : Bytes) : Bytes := (Crypto.Encoding.base64.encode own).toUTF8

/-- The value of `Sec-WebSocket-Key`. Of the sixteen bytes from 1 to 16 it is `AQIDBAUGBwgJCgsMDQ4PEA==`; the text has another last digit, which
no encoder writes (erratum 3150). [RFC 6455: 4.1/57, 58, 60; 11.3.1/11] -/
def Offer.key (own : Offer) : Bytes := base64 own.nonce

/-- What no request may say otherwise than here. -/
def ownFields : List String :=
  ["Host", "Upgrade", "Connection", "Sec-WebSocket-Key", "Sec-WebSocket-Version", "Sec-WebSocket-Protocol", "Sec-WebSocket-Extensions",
    "Sec-WebSocket-Accept", "Origin"]

/-- Whether the client may ask so: sixteen bytes, and subprotocols that are "non-empty strings with characters in the range U+0021 to U+007E not
including separator characters as defined in [RFC2616] and MUST all be unique strings" (RFC 6455, 4.1). "If extension parameters are included in
negotiations between the client and the server, those parameters MUST be chosen in accordance with the specification of the extension"
(RFC 6455, 9): what is offered is read as an offer. [RFC 6455: 4.1/75, 76; 9/3] -/
def Offer.isValid (own : Offer) : Bool :=
  own.nonce.size = 16 && own.protocols.all isToken && decide own.protocols.Nodup &&
    own.deflates.all (fun said => (Compression.Deflate.Said.of .offer said.parameters).toOption == some said) &&
    own.origin.all isValue && own.others.all fun own => !ownFields.any (sameName own.name ·.toUTF8)

/-- The request (RFC 6455, 4.1): "a valid HTTP request", whose method is `GET`, whose version is 1.1, and which asks for the resource of the address,
with `Host`, with `Upgrade: websocket` and `Connection: Upgrade`, the key, the origin, the version 13, and the subprotocols and extensions where
the client has some. Each of them stands there once. None when the client may not ask so. [RFC 6455: 4.1/44, 46, 47, 49, 51, 53, 55, 57, 58, 62, 68, 69,
73, 74, 78, 79, 82; 4.3/8; 5.8/2; 11.3.1/11; 11.3.4/11; 11.3.5/15; RFC 7692: 5/1] -/
def Offer.request (own : Offer) : Option Asked :=
  let list (name : String) (all : List Bytes) : Fields :=
    if all.isEmpty then [] else [{ name := name.toUTF8, value := join commaSpace all }]
  let uri := own.address.http
  if !own.isValid then none
  else (targetFor "GET".toUTF8 uri false false).map fun target =>
    { method := "GET".toUTF8, target, host := hostOf uri
      fields := [field "Upgrade" "websocket", field "Connection" "Upgrade", { name := "Sec-WebSocket-Key".toUTF8, value := own.key }] ++
        list "Origin" own.origin.toList ++ [field "Sec-WebSocket-Version" "13"] ++ list "Sec-WebSocket-Protocol" own.protocols ++
        list "Sec-WebSocket-Extensions" (own.deflates.map fun said => (deflate said).write) ++ own.others }

/-- The request on a stream of HTTP/2 or HTTP/3: the same fields without the key, in an extended `CONNECT` (RFC 8441, 5; RFC 9220, 3). -/
def Offer.head (own : Offer) : Option Http2.Head :=
  own.request.bind fun asked => Http2.webSocket (Uri.parse own.address.write) asked.fields

/-! ## What the server answers -/

/-- What `Sec-WebSocket-Accept` has to be for a key: "the base64-encoded SHA-1 of the concatenation of the |Sec-WebSocket-Key| (as a string, not
base64-decoded) with the string "258EAFA5-E914-47DA-95CA-C5AB0DC85B11"" (RFC 6455, 4.1). -/
def acceptFor (key : Bytes) : Bytes :=
  base64 (Crypto.Hash.sha1.digest (key ++ "258EAFA5-E914-47DA-95CA-C5AB0DC85B11".toUTF8))

/-- Why there is no connection of WebSocket. -/
inductive Refusal where
  /-- "If the status code received from the server is not 101, the client handles the response per HTTP [RFC2616] procedures" (RFC 6455, 4.1): it may
  come again with who asks, or go to where a redirection leads. [RFC 6455: 4.1/86, 87] -/
  | http
  | upgrade | connection | accept
  /-- The server has a subprotocol or an extension that nobody asked for, or no value that could be one. -/
  | protocol | extensions
deriving DecidableEq, Repr

/-- A connection that is established, by the server's answer. -/
structure Opened where
  /-- "The _Extensions In Use_ is defined to be a (possibly empty) string, the value of which is equal to the value of the
  |Sec-WebSocket-Extensions| header field supplied by the server's handshake or the null value" (RFC 6455, 4.1). [RFC 6455: 4.1/102; 9.1/16] -/
  extensions : Option Bytes := none
  /-- "The _Subprotocol In Use_ is defined to be the value of the |Sec-WebSocket-Protocol| header field in the server's handshake or the null value"
  (RFC 6455, 4.1). [RFC 6455: 4.1/103] -/
  protocol : Option Bytes := none
  /-- "if any header fields in the server's handshake indicate that cookies should be set (as defined by [RFC6265]), these cookies are referred to as
  _Cookies Set During the Server's Opening Handshake_" (RFC 6455, 4.1). [RFC 6455: 4.1/104] -/
  cookies : List Bytes := []
  /-- How the server's messages are read and how the client may write its own, where both have "permessage-deflate". -/
  deflate : Option (Compression.Deflate.Agreement × Compression.Deflate.Agreement) := none
deriving Repr

/-- What of "permessage-deflate" both have agreed on, by the extensions of the answer. The server can only name what was offered, "and MUST NOT"
be taken to use it "unless the server indicates that it wishes to" (RFC 6455, 9.1). Two elements with this name would both want the bit RSV1, and then
the client "MUST _Fail the WebSocket Connection_" (RFC 7692, 5), and so it does for an answer that no offer allows. Without the extension "both endpoints
proceed without per-message compression" (RFC 7692, 5). Of one extension there is no order in which it works on the data. [RFC 6455: 4.1/95; 5.8/2; 9.1/12, 17;
RFC 7692: 5/42, 44 to 46, 48 to 50] -/
def Offer.agree (own : Offer) (all : List Extension) :
    Except Refusal (Option (Compression.Deflate.Agreement × Compression.Deflate.Agreement)) := do
  match all with
  | [] => return none
  | [one] =>
    let text (own : Bytes) : String := String.fromUTF8! own
    if one.name != Compression.Gen.Deflate.Messages.extension.toUTF8 then throw .extensions
    let .ok said := Compression.Deflate.Said.of .response (one.parameters.map fun (name, value) => (text name, value.map text)) | throw .extensions
    match own.deflates.findSome? fun offer => (Compression.Deflate.agreed offer said).toOption with
    | some agreed => return some agreed
    | none => throw .extensions
  | _ => throw .extensions

/-- What the client makes of the answer: "The client MUST validate the server's response as follows" (RFC 6455, 4.1). `Upgrade` has the value "websocket"
in any case and nothing else, `Connection` has a token "Upgrade" in any case, and `Sec-WebSocket-Accept` is there once with what belongs to the key,
"ignoring any leading and trailing whitespace". What the server names of extensions and subprotocols was offered, and a subprotocol stands there once:
"If the server's response does not conform to the requirements for the server's handshake as defined in this section and in Section 4.2.2, the client
MUST _Fail the WebSocket Connection_" (RFC 6455, 4.1). Names of fields are the same in any case. What the client sends waits until all of this is right.

On a stream of HTTP/2 or HTTP/3 (`isStream`) there is no `Upgrade` and no key: a status from 200 to 299 is what 101 is else, and the rest is the same (see RFC 8441, 4 and 5).
[RFC 6455: 4.1/84, 86, 89, 91, 93, 95, 98 to 101; 8.1/2; 11.3.3/10; 11.3.4/12] -/
def Offer.answered (own : Offer) (status : Nat) (headers : Fields) (isStream : Bool := false) : Except Refusal Opened := do
  if isStream then
    if status < 200 || 299 < status then throw .http
  else
    if status != 101 then throw .http
    let [upgrade] := headers.values "Upgrade" | throw .upgrade
    if lower (trim upgrade) != "websocket".toUTF8 then throw .upgrade
    if !(connectionOptions headers).contains "upgrade".toUTF8 then throw .connection
    let [accept] := headers.values "Sec-WebSocket-Accept" | throw .accept
    if trim accept != acceptFor own.key then throw .accept
  let extensions ← match extensionsOf headers with
    | none => pure []
    | some (.ok all) => pure all
    | some (.error ()) => throw .extensions
  let deflate ← own.agree extensions
  let protocol ← match headers.values "Sec-WebSocket-Protocol" with
    | [] => pure none
    | [value] => if own.protocols.contains (trim value) then pure (some (trim value)) else throw .protocol
    | _ => throw .protocol
  let lines := headers.values "Sec-WebSocket-Extensions"
  return { extensions := if lines.isEmpty then none else some (join commaSpace lines), protocol, deflate, cookies := headers.values "Set-Cookie" }

/-- The versions that a server says it has: with one of them that the client has too "it can repeat the WebSocket handshake" (RFC 6455, 4.4). Here
there is only 13, which was asked for already. Several lines are one list, and a version is "[l]imited to 0-255 range" (RFC 6455, 4.3). [RFC 6455: 4.3/11; 4.4/5; 11.3.5/14] -/
def versionsOf (headers : Fields) : List Nat :=
  let value := join commaSpace (headers.values "Sec-WebSocket-Version")
  if (WebSocket.Sec_WebSocket_Version_Server .recipient).accepts value then ((members value).filterMap decimal?).filter (· < 256) else []

/-! ## Coming again -/

/-- How long a client waits before it comes again behind a connection that ended badly, in milliseconds: "a value chosen randomly between 0 and 5
seconds is a reasonable initial delay", and then "increasingly longer amounts of time, using a method such as truncated binary exponential backoff"
(RFC 6455, 7.2.3). `failures` counts the connections that ended so one after the other, and `random` is any number. [RFC 6455: 7.2.3/5 to 8] -/
def delayBefore (failures random : Nat) (first : Nat := 5000) (most : Nat := 60000) : Nat :=
  if failures = 0 then 0
  else
    let range := min most (first * 2 ^ (failures - 1))
    (if failures = 1 then 0 else range / 2) + random % (if failures = 1 then range + 1 else range / 2 + 1)

end Net.WebSocket
