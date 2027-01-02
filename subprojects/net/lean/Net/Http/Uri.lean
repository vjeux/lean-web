import Net.Gen.Grammar.Http1
import Net.Http.Fields

/-!
# Addresses, as HTTP uses them

The parts of an address (RFC 3986, B), how a reference is resolved (RFC 3986, 5.2), and what HTTP says of `http` and `https`:
which ones are the same (RFC 9110, 4.2.3), and what their origin is (RFC 9110, 4.3.1). A browser has the addresses of the URL
Standard above this, and gives its own as bytes.
-/

namespace Net.Http

open Net.Grammar

/-- The five parts of an address. One that is not there is something else than one that is empty (RFC 3986, 5.3): "A component is undefined if its associated delimiter does not appear in the URI
reference; the path component is never undefined, though it may be empty" (RFC 3986, 5.2.1). -/
structure Uri where
  scheme : Option Bytes := none
  authority : Option Bytes := none
  path : Bytes := .empty
  query : Option Bytes := none
  fragment : Option Bytes := none
deriving DecidableEq, Repr, Inhabited

/-- The bytes up to the first of some, and those from it on. -/
private def cut (stops : List UInt8) (own : List UInt8) : List UInt8 × List UInt8 :=
  own.span fun b => !stops.contains b

private def pack (own : List UInt8) : Bytes := ⟨own.toArray⟩

/-- The parts of an address or a reference, by the first sign that ends each of them: `:` a scheme, `/`, `?` or `#` an
authority, `?` or `#` a path, `#` a query (RFC 3986, B), as `^(([^:/?#]+):)?(//([^/?#]*))?([^?#]*)(\?([^#]*))?(#(.*))?` finds them. So is a base "parsed into the five main components described in Section 3"
(RFC 3986, 5.2.1), and a reference too (RFC 3986, 5.2.2). [RFC 3986: 3/9; 5.2.2/2; B/3, 7, 9, 12] -/
def Uri.parse (own : Bytes) : Uri :=
  let all := own.toList
  let (first, rest) := cut [0x3a, 0x2f, 0x3f, 0x23] all
  let (scheme, rest) := match first, rest with
    | _ :: _, 0x3a :: rest => (some (pack first), rest)
    | _, _ => (none, all)
  let (authority, rest) := match rest with
    | 0x2f :: 0x2f :: rest => let (own, rest) := cut [0x2f, 0x3f, 0x23] rest; (some (pack own), rest)
    | _ => (none, rest)
  let (path, rest) := cut [0x3f, 0x23] rest
  let (query, rest) := match rest with
    | 0x3f :: rest => let (own, rest) := cut [0x23] rest; (some (pack own), rest)
    | _ => (none, rest)
  let fragment := match rest with
    | 0x23 :: rest => some (pack rest)
    | _ => none
  { scheme, authority, path := pack path, query, fragment }

/-- The address with these parts (RFC 3986, 5.3): "if defined(scheme) then append scheme to result; append ":" to result; endif;" "if defined(authority) then append "//" to result; append authority to result; endif;"
"append path to result;" "if defined(query) then append "?" to result; append query to result; endif;" "if defined(fragment) then append "#" to result; append fragment to result; endif;". [RFC 3986: 5.3/3 to 9] -/
def Uri.write (own : Uri) : Bytes :=
  let after (before : String) (part : Option Bytes) (behind : String := "") : Bytes :=
    part.elim .empty fun part => before.toUTF8 ++ part ++ behind.toUTF8
  after "" own.scheme ":" ++ after "//" own.authority ++ own.path ++ after "?" own.query ++ after "#" own.fragment

/-- A path without the segments `.` and `..`, `remove_dot_segments` (RFC 3986, 5.2.4): "The input buffer is initialized with the now-appended
path components and the output buffer is initialized to the empty string", and "While the input buffer is not empty, loop as follows:"

* A: "If the input buffer begins with a prefix of "../" or "./", then remove that prefix from the input buffer";
* B: "if the input buffer begins with a prefix of "/./" or "/.", where "." is a complete path segment, then replace that prefix with "/" in
  the input buffer";
* C: "if the input buffer begins with a prefix of "/../" or "/..", where ".." is a complete path segment, then replace that prefix with "/"
  in the input buffer and remove the last segment and its preceding "/" (if any) from the output buffer";
* D: "if the input buffer consists only of "." or "..", then remove that from the input buffer";
* E: "move the first path segment in the input buffer to the end of the output buffer, including the initial "/" character (if any) and any
  subsequent characters up to, but not including, the next "/" character or the end of the input buffer."

"Finally, the output buffer is returned as the result of remove_dot_segments."

"This is done after the path is extracted from a reference, whether or not the path was relative, in order to remove any invalid or extraneous dot-segments prior to forming the target URI" (RFC 3986, 5.2.4). So where `..` comes more often than there are
segments before it, none is left: "Parsers must be careful in handling cases where there are more ".." segments in a relative-path reference than there are hierarchical levels in the base URI's path" (RFC 3986, 5.4.2), and "parsers must remove the dot-segments
"." and ".." when they are complete components of a path, but not when they are only part of a segment" (RFC 3986, 5.4.2). [RFC 3986: 5.2.4/5 to 14, 19, 21] -/
def withoutDots (path : Bytes) : Bytes :=
  pack (go path.size path.toList [])
where
  /-- One step after the other. Each makes the input shorter, so there are no more than it has bytes. The output has its last byte first. -/
  go : (steps : Nat) → (input output : List UInt8) → List UInt8
    | 0, _, output | _, [], output => output.reverse
    | steps + 1, input, output => match input with
      -- A
      | 0x2e :: 0x2e :: 0x2f :: rest | 0x2e :: 0x2f :: rest => go steps rest output
      -- B
      | 0x2f :: 0x2e :: 0x2f :: rest => go steps (0x2f :: rest) output
      | [0x2f, 0x2e] => go steps [0x2f] output
      -- C
      | 0x2f :: 0x2e :: 0x2e :: 0x2f :: rest => go steps (0x2f :: rest) (withoutLast output)
      | [0x2f, 0x2e, 0x2e] => go steps [0x2f] (withoutLast output)
      -- D
      | [0x2e] | [0x2e, 0x2e] => go steps [] output
      -- E
      | first :: rest => let (segment, rest) := cut [0x2f] rest; go steps rest (segment.reverse ++ first :: output)
      | [] => output.reverse
  withoutLast (output : List UInt8) : List UInt8 :=
    (cut [0x2f] output).2.drop 1

/-- A reference from the place of an address: "A URI reference is resolved to its absolute form" (RFC 9110, 7.1), by the steps
of RFC 3986, 5.2.2. "Unless otherwise indicated, URI references are parsed relative to the target URI" (RFC 9110, 4.1).

"A non-strict parser may ignore a scheme in the reference" when it is that of the base (see RFC 3986, 5.2.2), and this one does: `http:g` is `g` for `http`, as it is for all browsers. "Its use should be avoided but is
allowed for backward compatibility" (RFC 3986, 5.4.2). "Although the following abnormal examples are unlikely to occur in normal practice, all URI parsers should be capable of resolving them consistently" (RFC 3986, 5.4.2).

The base needs no authority and no path: "only the scheme component is required to be present in a base URI; the other components may be empty or undefined" (RFC 3986, 5.2.1). [RFC 3986: 5.2.2/3 to 5] -/
def Uri.resolve (base reference : Uri) : Uri :=
  let isOfBase := reference.scheme.isSome && reference.scheme.map lower == base.scheme.map lower
  let reference := if isOfBase then { reference with scheme := none } else reference
  if reference.scheme.isSome then { reference with path := withoutDots reference.path }
  else if reference.authority.isSome then { reference with scheme := base.scheme, path := withoutDots reference.path }
  else if reference.path.size = 0 then
    { base with query := reference.query.or base.query, fragment := reference.fragment }
  else if reference.path.toList.head? == some 0x2f then
    { base with path := withoutDots reference.path, query := reference.query, fragment := reference.fragment }
  else { base with path := withoutDots (merged reference.path), query := reference.query, fragment := reference.fragment }
where
  /-- "If the base URI has a defined authority component and an empty path, then return a string consisting of "/" concatenated with the
  reference's path; otherwise," over the page's end "return a string consisting of the reference's path component appended to all but the
  last segment of the base URI's path" (see RFC 3986, 5.2.3). -/
  merged (path : Bytes) : Bytes :=
    if base.authority.isSome && base.path.size = 0 then "/".toUTF8 ++ path
    else pack ((base.path.toList.reverse.dropWhile (· != 0x2f)).reverse) ++ path

/-! ## The authority -/

/-- An authority in its parts: who asks, the host, and the port. A port that is empty is none (RFC 9110, 4.2.1). -/
structure Authority where
  userinfo : Option Bytes := none
  host : Bytes
  port : Option Bytes := none
deriving DecidableEq, Repr, Inhabited

/-- The parts of an authority (RFC 3986, 3.2). A colon in the brackets of an address of version 6 belongs to it. -/
def Authority.parse (own : Bytes) : Authority :=
  let all := own.toList
  let (before, behind) := cut [0x40] all
  let (userinfo, rest) := match behind with
    | 0x40 :: rest => (some (pack before), rest)
    | _ => (none, all)
  let (inside, rest) := if rest.head? == some 0x5b then let (own, rest) := cut [0x5d] rest; (own ++ rest.take 1, rest.drop 1)
    else ([], rest)
  let (host, rest) := cut [0x3a] rest
  let port := match rest with
    | 0x3a :: port => if port.isEmpty then none else some (pack port)
    | _ => none
  { userinfo, host := pack (inside ++ host), port }

/-- An authority without who asks: "a client MUST send a field value for Host that is identical to that authority component,
excluding any userinfo subcomponent and its "@" delimiter" (RFC 9112, 3.2). -/
def withoutUserinfo (authority : Bytes) : Bytes :=
  match (cut [0x40] authority.toList).2 with
  | 0x40 :: rest => pack rest
  | _ => authority

/-! ## `http` and `https` -/

/-- The port of a scheme when an address says none: 80 for `http` (RFC 9110, 4.2.1), 443 for `https` (RFC 9110, 4.2.2). HTTP/2
has the same ones (RFC 9113, 3). -/
def defaultPort (scheme : Bytes) : Option Nat :=
  if lower scheme == "http".toUTF8 then some 80 else if lower scheme == "https".toUTF8 then some 443 else none

/-- "The "origin" for a given URI is the triple of scheme, host, and port after normalizing the scheme and host to lowercase and
normalizing the port to remove any leading zeros" (RFC 9110, 4.3.1). Two are distinct when one of the three is another one. -/
structure Origin where
  scheme : Bytes
  host : Bytes
  port : Nat
deriving DecidableEq, Repr, Inhabited

/-- The origin of an address, when it has a host and a port: "If port is elided from the URI, the default port for that scheme
is used" (RFC 9110, 4.3.1). The authority identifies the server (RFC 9110, 4.2.1 and 4.2.2), and an address without a host is
invalid there: "A recipient that processes such a URI reference MUST reject it as invalid." -/
def Uri.origin? (own : Uri) : Option Origin := do
  let scheme ← own.scheme
  let authority := Authority.parse (← own.authority)
  guard (authority.host.size != 0)
  let port ← match authority.port with
    | some port => decimal? port
    | none => defaultPort scheme
  return { scheme := lower scheme, host := lower authority.host, port }

/-- An origin as text: "https://example.com:443", with the port in all cases (RFC 9110, 4.3.1). -/
def Origin.write (own : Origin) : Bytes :=
  own.scheme ++ "://".toUTF8 ++ own.host ++ (":" ++ toString own.port).toUTF8

/-- An origin as other texts write it, its ASCII serialization: without the port when that is the scheme's own (see RFC 6454, 6.2). -/
def Origin.ascii (own : Origin) : Bytes :=
  own.scheme ++ "://".toUTF8 ++ own.host ++
    if defaultPort own.scheme == some own.port then .empty else (":" ++ toString own.port).toUTF8

/-- The origin whose ASCII serialization some bytes are, and nothing else that names one: no letter in upper case, no port that could be
left out, and no path. `null` is none, for no address has such an origin. [RFC 8336: A/15] -/
def Origin.parse? (own : Bytes) : Option Origin := do
  let uri := Uri.parse own
  let origin ← uri.origin?
  guard (uri.scheme.any fun own => (Grammar.Uri.scheme.find own).isSome)
  guard (uri.authority.any fun own => (Grammar.Http.Host.find own).isSome)
  guard (origin.ascii == own && 0 < origin.port && origin.port < 2 ^ 16)
  return origin

/-- Whether an address is one that HTTP takes: `http` or `https`, with a host, and from somebody nobody trusts without a name of
who asks: "a recipient SHOULD parse for userinfo and treat its presence as an error; it is likely being used to obscure the
authority for the sake of phishing attacks" (RFC 9110, 4.2.4). -/
def Uri.isAccepted (own : Uri) (isTrusted : Bool) : Bool :=
  own.origin?.isSome && (own.scheme.bind defaultPort).isSome &&
    (isTrusted || (own.authority.bind fun own => (Authority.parse own).userinfo).isNone)

/-- Whether a byte stands for itself: `unreserved` (RFC 3986, 2.3). -/
def isUnreserved (b : UInt8) : Bool :=
  let c := Char.ofNat b.toNat
  b < 128 && (c.isAlphanum || "-._~".toList.contains c)

/-- The value of a digit of sixteen. -/
def hexValue? (b : UInt8) : Option Nat :=
  if 0x30 ≤ b && b ≤ 0x39 then some (b.toNat - 0x30)
  else if 0x61 ≤ lowerByte b && lowerByte b ≤ 0x66 then some ((lowerByte b).toNat - 0x61 + 10) else none

/-- With every escape in its normal form: "Characters other than those in the "reserved" set are equivalent to their
percent-encoded octets: the normal form is to not encode them" (RFC 9110, 4.2.3). Those that stay have their letters in upper
case (RFC 3986, 6.2.2.1). -/
def normalEscapes : List UInt8 → List UInt8
  | 0x25 :: a :: b :: more =>
    match hexValue? a, hexValue? b with
    | some x, some y =>
      let own := UInt8.ofNat (16 * x + y)
      let digit (n : Nat) : UInt8 := UInt8.ofNat (if n < 10 then 0x30 + n else 0x41 + n - 10)
      if isUnreserved own then own :: normalEscapes more else 0x25 :: digit x :: digit y :: normalEscapes more
    | _, _ => 0x25 :: normalEscapes (a :: b :: more)
  | b :: more => b :: normalEscapes more
  | [] => []

/-- The normal form of an address of `http` or `https` (RFC 9110, 4.2.3): its scheme and its host in lower case, without the
port when that is the default one, with `/` for an empty path but for the target of `OPTIONS`, and with no escape that is not
needed. -/
def Uri.normal (own : Uri) (isOptions : Bool := false) : Uri :=
  let authority := own.authority.map fun text =>
    let parts := Authority.parse text
    let port := match parts.port.bind decimal? with
      | some port => if own.scheme.bind defaultPort == some port then .empty else (":" ++ toString port).toUTF8
      | none => .empty
    parts.userinfo.elim .empty (· ++ "@".toUTF8) ++ lower (pack (normalEscapes parts.host.toList)) ++ port
  let path := withoutDots (pack (normalEscapes own.path.toList))
  { own with
    scheme := own.scheme.map lower
    authority
    path := if path.size = 0 && !isOptions then "/".toUTF8 else path
    query := own.query.map fun query => pack (normalEscapes query.toList) }

/-- Whether two addresses are the same for HTTP: "Two HTTP URIs that are equivalent after normalization (using any method) can
be assumed to identify the same resource" (RFC 9110, 4.2.3). Whoever has a reference resolves it before: "A URI reference must be transformed to its target URI before it can be normalized" (RFC 3986, 5.2.1). -/
def Uri.isSame (a b : Uri) : Bool :=
  a.normal == b.normal

/-- The target of a request for a reference: "The target URI excludes the reference's fragment component, if any" (RFC 9110,
7.1). -/
def targetOf (base reference : Uri) : Uri :=
  { base.resolve reference with fragment := none }

/-! ## The addresses of the URL Standard

What stands in a request has the form of a grammar, and that is RFC 3986's (RFC 9112, 3.2). But a browser and a program in Node have
the addresses of the URL Standard, which means to "[a]lign RFC 3986 and RFC 3987 with contemporary implementations and obsolete the
RFCs in the process" (URL, Goals), and it keeps a few characters that RFC 3986 does not have. Those that Chromium, Firefox and WebKit
all send as they are are sent, and so they are read (spec 069 DEC-17; `DIFFERENCES.md`). -/

/-- Some bytes of a path or a query, with `_` for a `%` that has something else than two digits behind it, and for each of these. -/
def likeRfc3986 (kept : List UInt8) : List UInt8 → List UInt8
  | 0x25 :: a :: b :: more =>
    if (hexValue? a).isSome && (hexValue? b).isSome then 0x25 :: a :: b :: likeRfc3986 kept more
    else 0x5f :: likeRfc3986 kept (a :: b :: more)
  | b :: more => (if b == 0x25 || kept.contains b then 0x5f else b) :: likeRfc3986 kept more
  | [] => []

/-- What stands in a request, with `_` for what is there beside the grammar. In a path that is `[` and `]`, and in a query also `|`, `\`,
`^`, `` ` ``, `{` and `}`: all others are in the percent-encode set of their part (URL, 1.3), but for `|` in a path, which Chromium
sends as `%7C`. A host has none, for Chromium and Firefox send no request to one with `"`, `` ` ``, `{` or `}` in it. -/
def targetLikeRfc3986 (own : Bytes) : Bytes :=
  let (before, query) := cut [0x3f] own.toList
  let inPath := "[]".toUTF8.toList
  let before := if before.head? == some 0x2f then likeRfc3986 inPath before else
    let own := Uri.parse (pack before)
    (Uri.write { own with path := pack (likeRfc3986 inPath own.path.toList) }).toList
  pack (before ++ likeRfc3986 (inPath ++ "|\\^`{}".toUTF8.toList) query)

/-- Whether some bytes are a path with its query: `origin-form` (RFC 9112, 3.2.1). -/
def isOriginForm (own : Bytes) : Bool :=
  (Grammar.Http1.origin_form.find (targetLikeRfc3986 own)).isSome

/-- Whether they are a whole address without a fragment: `absolute-form` (RFC 9112, 3.2.2). -/
def isAbsoluteForm (own : Bytes) : Bool :=
  (Grammar.Http1.absolute_form.find (targetLikeRfc3986 own)).isSome

/-- Whether a target has a form that its method can have. "The "authority-form" of request-target is only used for CONNECT
requests" (RFC 9112, 3.2.3), and "[a] server MUST reject a CONNECT request that targets an empty or invalid port number" (RFC
9110, 9.3.6). "The "asterisk-form" of request-target is only used for a server-wide OPTIONS request" (RFC 9112, 3.2.4). All others have
a path or a whole address: "A server MUST accept the absolute-form in requests even though most HTTP/1.1 clients will only send the
absolute-form to a proxy" (RFC 9112, 3.2.2). A tunnel leads to a host, and an address of `http` or `https` has one: "A recipient that
processes such a URI reference MUST reject it as invalid" (RFC 9110, 4.2.1 and 4.2.2), of one without. -/
def isTarget (method target : Bytes) : Bool :=
  if method == "CONNECT".toUTF8 then
    let parts := Authority.parse target
    (Grammar.Http1.authority_form.find target).isSome && parts.host.size != 0 &&
      ((decimal? (parts.port.getD .empty)).any fun port => 0 < port && port < 65536)
  else
    let own := Uri.parse target
    let isWhole := (own.scheme.bind defaultPort).isNone || (Authority.parse (own.authority.getD .empty)).host.size != 0
    isOriginForm target || isAbsoluteForm target && isWhole || target == "*".toUTF8 && method == "OPTIONS".toUTF8

/-! ## What can be asked for -/

/-- What stands in a request behind its method (RFC 9112, 3.2). -/
inductive Target where
  /-- The path and the query: `origin-form` (RFC 9112, 3.2.1). -/
  | origin (path : Bytes) (query : Option Bytes)
  /-- The whole address, for a proxy: `absolute-form` (RFC 9112, 3.2.2). -/
  | absolute (uri : Bytes)
  /-- A host and a port, for `CONNECT` only: `authority-form` (RFC 9112, 3.2.3). -/
  | authority (host : Bytes) (port : Nat)
  /-- `*`, for `OPTIONS` of the whole server: `asterisk-form` (RFC 9112, 3.2.4). -/
  | asterisk
deriving DecidableEq, Repr

/-- What stands in a request: the target in the form that its method and its way ask for (RFC 9112, 3.2). `isProxied` says that
the request goes to a proxy, without a tunnel. An `OPTIONS` for the server as a whole is `isServer`: "When a client wishes to
request OPTIONS for the server as a whole, as opposed to a specific named resource of that server, the client MUST send only
"*"" (RFC 9112, 3.2.4), and to a proxy an address without a path and a query. No address has who asks in it: "A sender MUST NOT
generate the userinfo subcomponent (and its "@" delimiter) when an "http" or "https" URI reference is generated within a message
as a target URI or field value" (RFC 9110, 4.2.4). `CONNECT` has "only the host and port of the tunnel destination", with "the
scheme's default port if the target URI elides the port" (RFC 9112, 3.2.3), for "[t]here is no default port" (RFC 9110,
9.3.6). -/
def targetFor (method : Bytes) (uri : Uri) (isProxied isServer : Bool) : Option Target :=
  if method == "CONNECT".toUTF8 then
    uri.origin?.map fun origin => .authority (Authority.parse (uri.authority.getD .empty)).host origin.port
  else if method == "OPTIONS".toUTF8 && isServer then
    let whole := { uri with authority := uri.authority.map withoutUserinfo, path := .empty, query := none, fragment := none }
    if isProxied then some (.absolute whole.write) else some .asterisk
  else if isProxied then
    some (.absolute (Uri.write { uri with authority := uri.authority.map withoutUserinfo, fragment := none }))
  else
    -- "If the target URI's path component is empty, the client MUST send "/" as the path within the origin-form of
    -- request-target" (RFC 9112, 3.2.1).
    some (.origin (if uri.path.size = 0 then "/".toUTF8 else uri.path) uri.query)

/-- How it is written. -/
def Target.write : Target → Bytes
  | .origin path query => path ++ query.elim .empty ("?".toUTF8 ++ ·)
  | .absolute uri => uri
  | .authority host port => host ++ (":" ++ toString port).toUTF8
  | .asterisk => "*".toUTF8

/-- The value of `Host`: the authority without who asks, or nothing where the address has none (RFC 9112, 3.2; RFC 9110,
7.2). -/
def hostOf (uri : Uri) : Bytes :=
  uri.authority.elim .empty withoutUserinfo

end Net.Http
