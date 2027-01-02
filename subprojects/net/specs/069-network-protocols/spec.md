**ID**: `069-network-protocols` · **Created**: 2026-12-28 · **Status**: Draft · **Decider**: vjeux · **Owner**: net · **Builds on**: spec 014, spec 020, spec 029, spec 060, spec 062, spec 063

# Network protocols

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

The network below Fetch, from the client's side: what a browser or Node sends and how it reads what comes back. HTTP's semantics and caching; HTTP/1.1, HTTP/2 with HPACK, HTTP/3 with QPACK over QUIC; TLS 1.3 and 1.2 and how a client uses certificates; DNS with service bindings and Happy Eyeballs; cookies; WebSocket and WebTransport on the wire; WebRTC's transports (ICE, STUN, TURN, DTLS, SRTP, SCTP); proxies; compression dictionaries, early hints and alternative services. Each protocol is modeled as its RFC's state machines and wire formats, total and with named limits, so the bytes a page's requests put on each connection are exact, and a browser's traffic can be checked against what its profile allows. What servers, resolvers and the network do stays a choice (spec 020 FR9, spec 014), given as messages or as bytes (DEC-2); randomness (keys, nonces, masks, connection IDs) is a choice too. A standalone sub-project (spec 060); Fetch (spec 020) and the environments bind it.

## Scope

Each text at the version a version set pins (spec 003 FR7, FR12): RFCs are fixed (`latest = { fixed = … }`), drafts at the revision the pinned browsers cite.

- **HTTP semantics, RFC 9110:** §3 to §8 (resources, representations, messages, intermediaries, caches, identifiers, fields with their limits and common rules, message abstraction with framing, control data, header and trailer fields, routing and `Upgrade`, representation metadata and validators), §9 methods, §10 context fields, §11 authentication (with Basic, RFC 7617; Digest, RFC 7616; Bearer, RFC 6750; and NTLM, by Microsoft's MS-NLMP, and Negotiate, by RFC 4559, as the profiles that offer them have them), §12 content negotiation, §13 conditional requests and the order of their evaluation, §14 range requests and `multipart/byteranges`, §15 status codes (with `103 Early Hints`, RFC 8297), early data in HTTP (RFC 8470: `Early-Data` and status 425, where a profile sends early data), §16's registries; Structured Field Values, RFC 9651. The notation of its fields is ABNF (RFC 5234, with RFC 7405's strings), and their rules take others from the texts of addresses (RFC 3986), language tags and ranges (RFC 5646, RFC 4647) and mail (RFC 5322).
- **Caching, RFC 9111** (§3 storing, §4 constructing responses: keys with `Vary`, freshness with heuristics, validation, invalidation; §5 `Age`, `Cache-Control`, `Expires`, `Pragma`), RFC 5861 (`stale-while-revalidate`, `stale-if-error`), RFC 8246 (`immutable`), RFC 9213 (targeted cache control, which browsers ignore), and Fetch's use of the HTTP cache.
- **HTTP/1.1, RFC 9112** (message format and parsing, request and status lines, field parsing with obsolete folding, message body length, transfer codings with chunked, incomplete messages, connection management with persistence, concurrency, failures, tear-down, TLS initiation and closure), with Fetch's own HTTP/1 parsing rules.
- **HTTP/2, RFC 9113** (starting with ALPN, the preface, frames, streams and their states, flow control, error handling, every frame of §6, error codes, HTTP's mapping with pseudo-header fields, `CONNECT` and push, connection management and TLS features), **HPACK, RFC 7541**, **Extensible Prioritization, RFC 9218**, **Extended CONNECT, RFC 8441**.
- **QUIC:** RFC 8999 (invariants), RFC 9000 (streams, flow control, connections and connection IDs, version negotiation, handshake and transport parameters, address validation and tokens, migration and paths, termination with idle timeout, immediate close and stateless reset, error handling, packets and frames, packetization and acknowledgments, ECN, datagram size and path MTU discovery, variable-length integers, packet formats, transport parameter encoding, every frame type), RFC 9001 (TLS's use: carrying the handshake, packet and header protection, key updates, retry integrity), RFC 9002 (loss detection and congestion control), RFC 9221 (datagrams), RFC 9287 (greasing the QUIC bit), RFC 9368 and RFC 9369 (compatible version negotiation, QUIC version 2).
- **HTTP/3, RFC 9114** (discovery, connection setup and reuse, HTTP's mapping, closure, stream mapping, framing, errors), **QPACK, RFC 9204**, **HTTP datagrams and the capsule protocol, RFC 9297**, **WebSocket over HTTP/3, RFC 9220**.
- **TLS:** TLS 1.3, RFC 9846 (which replaces RFC 8446): presentation language, handshake (key exchange, every extension, server parameters, authentication with client certificates, early data, post-handshake messages), record protocol with padding and key-usage limits, alerts, key schedule, traffic keys and exporters, tickets and 0-RTT, backward compatibility and middlebox compatibility mode. TLS 1.2 as the texts that RFC 9846 obsoletes still define it: RFC 5246, RFC 8422 (ECDHE), RFC 7627 (extended master secret), RFC 5077 (session tickets), RFC 5746 (renegotiation indication), the suites of RFC 5288, RFC 5289 and RFC 7905 that each profile offers, and False Start (RFC 7918) where a profile uses it. What only Node offers or takes when a program asks for it: suites with CCM (RFC 6655, RFC 7251), ARIA (RFC 6209) and Camellia (RFC 5932, RFC 6367), keys that both sides know (RFC 4279, RFC 5487, RFC 5489), Brainpool's curves (RFC 7027), and encryption before the MAC (RFC 7366). The general advice on what a client offers, BCP 195 (RFC 9325 and RFC 8996), to which HTTP/2 points (RFC 9113 §9.2). Hybrid post-quantum key exchange, X25519MLKEM768 (RFC 10024), and ML-DSA signatures (draft-ietf-tls-mldsa at its pinned revision), with each profile's order from spec 063 FR7 and FR16. The extensions browsers send or accept: server name and status request (RFC 6066), ALPN (RFC 7301), signed certificate timestamps (RFC 6962), certificate compression (RFC 8879, through spec 062, with each profile's algorithms), GREASE (RFC 8701), padding (RFC 7685), record size limit (RFC 8449), delegated credentials (RFC 9345), application settings, trust anchor identifiers (draft-ietf-tls-trust-anchor-ids at its pinned revision), and Encrypted Client Hello (RFC 9849, with RFC 9848's `ech` parameter of HTTPS records). The cryptography, the key derivations of TLS, QUIC and SRTP included, is spec 063's (FR13 there).
- **How a client uses certificates:** service identity (RFC 9525), path validation and its policies (spec 063 FR4), fetching missing issuers from a certificate's `caIssuers` address where a profile does (a request on the wire that decides whether a path is found), each profile's static key pins, each profile's Certificate Transparency policy (RFC 6962 and RFC 9162), revocation as each profile does it, client certificates, and what a certificate error does (a blocked effect, and a user's choice to proceed where the browser allows one).
- **Names:** DNS as a stub resolver uses it (RFC 1034, RFC 1035, with what clarifies them, RFC 2181 and RFC 4343, RFC 3596, RFC 6891, negative caching per RFC 2308), the records that Node's resolver asks for besides (SRV, RFC 2782; NAPTR, RFC 3403; TLSA, RFC 6698; CAA, RFC 8659), names below `.onion`, which it asks nobody for (RFC 7686), `localhost` and the special-use names (RFC 6761, and the URL Standard's), service bindings, RFC 9460 (client behavior, the HTTPS record with `alpn`, `no-default-alpn`, `port`, `ipv4hint`, `ipv6hint`, `ech`, `mandatory`), DNS over HTTPS (RFC 8484) where a profile uses it, default address selection (RFC 6724), and Happy Eyeballs (RFC 8305, and its successor draft where a profile has it).
- **Cookies:** RFC 6265bis at its pinned draft revision (syntax, the storage model, `Expires`, `Max-Age`, `Domain`, `Path`, `Secure`, `HttpOnly`, `SameSite`, the `__Secure-` and `__Host-` prefixes and those the draft adds, the retrieval algorithm with site for cookies, limits), and `Partitioned` (with spec 029 FR15).
- **WebSocket:** RFC 6455 (URIs, the client's opening handshake, framing with masking, fragmentation, control frames, close codes, the closing handshake, error handling), RFC 7692 (permessage-deflate, through spec 062 FR12), RFC 8441 and RFC 9220 (over HTTP/2 and HTTP/3).
- **WebTransport:** the IETF drafts of WebTransport over HTTP/3 (`webtrans-http3`, revision 17) and over HTTP/2 (`webtrans-http2`, revision 16), with capsules (RFC 9297).
- **WebRTC's transports:** ICE (RFC 8445, with trickle ICE, RFC 8838; ICE-TCP, RFC 6544; and mDNS host candidates, draft-ietf-mmusic-mdns-ice-candidates at its pinned revision), STUN (RFC 8489), TURN (RFC 8656, over UDP, TCP and TLS), DTLS 1.2 (RFC 6347) and 1.3 (RFC 9147), DTLS-SRTP (RFC 5764) with SRTP (RFC 3711, RFC 7714), SCTP (RFC 9260) over DTLS (RFC 8261) with data channels and their establishment protocol (RFC 8831, RFC 8832) and the extensions of SCTP that these need, which all three browsers send: messages that are given up (RFC 3758, with the policies of RFC 7496), streams that begin anew when a channel is closed (RFC 6525), the parameter that says which chunks one knows (RFC 5061), the authentication of chunks that RFC 5061 asks for with every change of an address (RFC 4895), padding, with which RFC 8261 §6.2 finds out how large a packet may be (RFC 4820), and messages in turns (RFC 8260, in Firefox), JSEP (RFC 9429), SDP (RFC 8866) with the SDP of ICE, SCTP and DTLS (RFC 8839, RFC 8841, RFC 8842) and fingerprints (RFC 8122), and the other attributes that JSEP writes: `rtcp` (RFC 3605), `setup` (RFC 4145), `group` and `mid` (RFC 5888), `imageattr` (RFC 6236), encrypted extensions of a header (RFC 6904), `msid` (RFC 8830), `ssrc` and `ssrc-group` (RFC 5576), `rtcp-xr` (RFC 3611) and `rtcp-rsize` (RFC 5506), with the grammars of those whose media are spec 027's (RFC 4585, RFC 5104, RFC 8285, RFC 8851, RFC 8853) and the names of encodings (RFC 2978); BUNDLE (RFC 9143), RTP/RTCP multiplexing (RFC 5761), telling STUN, DTLS and SRTP apart on one port (RFC 7983), and consent freshness (RFC 7675). RTP's media and payload formats are spec 027's. What these go to: how an offer is answered (RFC 3264), the security of a call with its identities (RFC 8827), which addresses a page may see (RFC 8828), which transports there are (RFC 8835), the order of candidates of IPv4 and IPv6 (RFC 8421), how long ICE waits before it gives up (RFC 8863), what trickle ICE writes into a description (RFC 8840), the addresses of STUN and TURN servers (RFC 7064, RFC 7065), DTLS-SRTP in a description (RFC 5763), which attributes are shared in a bundle (RFC 8859) and `rtcp-mux-only` (RFC 8858), the bandwidths `RS`, `RR` and `TIAS` (RFC 3556, RFC 3890), and packets of RTP over TCP (RFC 4571).
- **Compression dictionaries** (RFC 9842: `Use-As-Dictionary`, `Available-Dictionary`, `Dictionary-ID`, `dcb` and `dcz` through spec 062), **alternative services** (RFC 7838) and connection coalescing (RFC 9113 §9.1.1, RFC 9114 §3.3), with the origins that a server names itself (RFC 8336 in HTTP/2, which Firefox reads; RFC 9412 in HTTP/3, for which Chromium has a flag).
- **Proxies:** direct connection by default; HTTP proxies with `CONNECT`, SOCKS5 (RFC 1928, RFC 1929) and proxy auto-configuration scripts, whose `FindProxyForURL` runs on the JavaScript semantics with the PAC helper functions as each profile has them, all as profile parameters.
- **From the inventory of what browsers ship (spec 020 DEC-10):** the header fields that a browser reads beside those above: `Content-Disposition` (RFC 6266) and `Link` (RFC 8288), both with their values in other character sets (RFC 8187), `multipart/form-data` as a body (RFC 7578, on RFC 2183 and on RFC 2046, whose second-last section has the number that erratum 509 gives it), `Unencoded-Digest` (`httpbis-unencoded-digest`) with the Digest Fields that it is one of (RFC 9530) and HTTP Message Signatures (RFC 9421) where a profile checks integrity by them; and MHTML (RFC 2557, `multipart/related` by RFC 2387, `cid:` and `mid:` by RFC 2392), the form in which Chromium keeps a page as one file and opens it again.

## Terms

- **Server model**: what servers, resolvers and the network do, as choices (spec 020 FR9): responses as messages, or scripted bytes and datagrams; connection success, failure and timing; loss, reordering and duplication of datagrams within bounds the harness gives.
- **Connection observation**: the bytes a connection sends and receives, in order, with the step of each write: for TLS, the plaintext of each record with the record's framing, and the keys that the choices made (as a key log), so that a browser's encrypted traffic can be compared; for QUIC, each datagram with its decrypted packets (spec 001 FR3).
- **Stack**: the network implementation a profile's browser or runtime has: Chromium's own (with BoringSSL and its QUIC), Firefox's (with NSS and its QUIC), WebKit's on Linux (the system's HTTP library and TLS through the system's libraries), Node's (its HTTP parser, OpenSSL, its HTTP/2 and resolver libraries, and the `fetch` of its bundled client).

## Requirements

### Modeling

- **FR1 — Total state machines and wire formats.** Every protocol of the scope MUST be modeled as the state machines and wire formats its text defines, from the client's side, and from a server's where Node has one (DEC-16): every message, frame and packet parsed and printed exactly with its error by name (the text's error code where it has one), every state transition the text allows and no other, total and structural, with every limit named and a parameter (spec 011 FR8): field sizes, header list sizes, frame and record sizes, stream and connection counts, table sizes, window sizes, redirects, retries, timeouts as steps.
- **FR2 — Codecs round-trip.** For every wire format, printing then parsing MUST give back the value, and parsing MUST accept exactly the encodings the text allows (with the leniencies a profile's stack has as rules, FR22); varints, Huffman coding, HPACK and QPACK representations, frames, packets, records and DNS messages included.
- **FR3 — Choices, not guesses.** What the server model, the resolver, the network or randomness decide MUST be choices (spec 014), and nothing about them MAY be assumed beyond what the harness's model allows; time MUST be steps with timers as events (spec 020 FR5).
- **FR4 — Bytes as observations.** The connection observation of every connection MUST be an observation (spec 001 FR3), and a harness MAY script a server at the level of bytes, which the semantics then reads exactly.

### HTTP

- **FR5 — Semantics.** Methods, status codes (redirects with the method rewriting of §15.4 and Fetch's), fields and their combination, content negotiation (each profile's `Accept`, `Accept-Encoding` and `Accept-Language`), conditional requests with §13.2's evaluation, ranges and `multipart/byteranges`, `Expect: 100-continue` as each profile does it, `103 Early Hints` with the `Link` preloads HTML takes from it, authentication (Basic, Digest with its algorithms, Bearer, NTLM and Negotiate where a profile offers them, the credentials as user choices) and content codings (spec 062 FR16) MUST be exact.
- **FR6 — Caching.** Storing (with incomplete responses and partial content combined), cache keys with `Vary` and each profile's partition key (spec 029 FR15), freshness with each profile's heuristic, validation with `ETag` and `Last-Modified`, invalidation by unsafe methods, every `Cache-Control` directive of RFC 9111, RFC 5861 and RFC 8246, `Age`, `Expires`, `Pragma`, and Fetch's cache modes MUST be exact; what a cache evicts and when MUST be a choice.
- **FR7 — HTTP/1.1.** Request serialization (each profile's header order and casing), response parsing with every rule of §2 to §8 and Fetch's HTTP/1 parsing (status lines, field lines, `Content-Length` and `Transfer-Encoding` with their conflicts, chunked with extensions and trailers, early closes), persistence and reuse, and each profile's limit of connections per host and in total MUST be exact. What a server and a client read MUST also be there as messages one after the other, for whoever keeps the books of its requests itself, as Node does: with every rule for a server, where a fault is and with which status code it is answered (DEC-16).
- **FR8 — HTTP/2.** The preface and `SETTINGS` (each profile's values), every frame and its flags, stream states, flow control on streams and connection (each profile's window updates), priorities (RFC 9218's signals and each profile's use of RFC 9113's), pseudo-header fields in each profile's order, `CONNECT` and Extended `CONNECT`, push as each profile refuses or accepts it, `GOAWAY` and retries, and HPACK (the static and dynamic tables, Huffman, each profile's indexing choices) MUST be exact.
- **FR9 — QUIC and HTTP/3.** Version negotiation (version 1, version 2, compatible negotiation), the handshake through TLS 1.3 with transport parameters (each profile's), packet and header protection, connection IDs, tokens and address validation, path validation and migration, idle timeout, close and stateless reset, streams and flow control, acknowledgment generation, loss detection and congestion control (each profile's controller as its parameter, RFC 9002's as the reference), datagrams, path MTU discovery, the spin bit and greasing; HTTP/3's discovery by `Alt-Svc` and HTTPS records, control and QPACK streams, every frame, settings, priorities, closure and errors; QPACK's encoder and decoder streams with each profile's table choices; and HTTP datagrams with capsules, MUST be exact.

### Security of connections and names

- **FR10 — TLS.** The ClientHello each profile sends (versions, cipher suites, groups with key shares, X25519MLKEM768 among them where the profile offers it, signature algorithms with ML-DSA where accepted, every extension in that profile's order, or in a random order where the browser shuffles them, GREASE values, trust anchor identifiers, certificate compression algorithms, ECH or its GREASE), the handshake state machines of TLS 1.3 and TLS 1.2 with every alert, client certificates (the server's request, the certificate as the user's choice, none included, and the signature with its key, spec 063), the key schedule and record protection, padding, key updates, tickets and resumption (TLS 1.2's session tickets too), 0-RTT and early data where a profile uses them, False Start where a profile uses it, certificate compression and the exporters QUIC and WebRTC use, MUST be exact, with randomness and the server's choices as choices.
- **FR11 — Certificates in use.** Service identity matching (RFC 9525) with each profile's rules, path validation (spec 063 FR4) against the profile's anchors at the run's chosen time, fetching missing issuers from `caIssuers` addresses where a profile does (as request effects whose answers are choices), the profile's static key pins with its enforcement, the profile's Certificate Transparency policy with SCTs from the handshake, stapled OCSP or the certificate, its revocation mechanism (sets of revoked certificates sent to the browser, CRLite, OCSP) as data or choices, and what a failure does (a blocked effect of spec 029 FR3; where the browser offers to proceed, the user's choice) MUST be exact.
- **FR12 — Names and addresses.** The stub resolver's queries and their answers as choices, caching with TTLs and negative caching, `localhost` and special-use names, HTTPS and SVCB records with their parameters (which decide ALPN, ports, address hints and ECH), DNS over HTTPS where a profile has it, address sorting (RFC 6724) and Happy Eyeballs with each profile's delays MUST decide which addresses a connection tries and in what order.

### Cookies, sockets and transports

- **FR13 — Cookies.** Parsing `Set-Cookie` with every attribute and its limits, the storage model with eviction as the draft and each profile say, `SameSite` with each profile's default when it is absent, the prefixes, `Partitioned`, the retrieval algorithm (which cookies a request carries, in which order), the site for cookies of each request (spec 020), and `document.cookie`'s and the Cookie Store API's views (spec 024) MUST be exact.
- **FR14 — WebSocket.** The opening handshake (the key a choice, the accept value checked, extensions and subprotocols negotiated), framing with a masking key chosen for each frame, fragmentation, control frames, close codes and the closing handshake, permessage-deflate with its parameters, and WebSocket over HTTP/2 and HTTP/3 MUST be exact, below spec 024 FR4's API.
- **FR15 — WebTransport.** Session establishment by Extended `CONNECT`, bidirectional and unidirectional streams, datagrams, capsules, flow control, draining and closing, over HTTP/3 and over HTTP/2, MUST follow the pinned drafts, below spec 024 FR4's API.
- **FR16 — WebRTC's transports.** ICE gathering (host candidates, with mDNS names where the profile hides addresses; server-reflexive and relayed candidates through STUN and TURN), pairing and connectivity checks, nomination, trickle and restart; DTLS's handshake with fingerprints from SDP; SRTP keys from DTLS-SRTP; SCTP over DTLS with the data channel establishment protocol, ordered and unordered, reliable and partially reliable channels; JSEP's offer and answer with SDP and BUNDLE, demultiplexing by RFC 7983, and consent freshness, MUST be exact below spec 024 FR4's API, with network paths and timing as choices.

### The rest

- **FR17 — Proxies.** A profile's proxy configuration (direct by default; an HTTP proxy with `CONNECT`; SOCKS5; a PAC script run on the JavaScript semantics with the PAC functions of that profile) MUST decide each connection's route, with proxy authentication as user choices.
- **FR18 — Dictionaries, alternatives, coalescing.** Compression dictionary transport (storing a response as a dictionary by `Use-As-Dictionary`, matching, `Available-Dictionary`, decoding by spec 062), `Alt-Svc` with its cache, and connection coalescing by each profile's rules (certificate and address conditions) MUST be exact.
- **FR19 — Profiles.** Each browser and Node profile MUST pin its stack and set every parameter this spec names to what that stack does, checked by running it with its traffic captured (FR21): default headers and their order, HTTP/2 settings and windows, pseudo-header order, QUIC transport parameters and congestion controller, the ClientHello, connection limits, the resolver and Happy Eyeballs delays, DoH, cookie defaults and limits, cache heuristics, proxy defaults. Where a stack is taken from the system it runs on (WebKit on Linux takes its HTTP library, its TLS and its resolver from there), the profile MUST pin that system's packages too, or its results are not a profile.
- **FR20 — Order of work.** *(review)* Phase 1 (spec 006 M21): FR1 to FR7, FR10 to FR14. Phase 2: FR8, FR9, FR17, FR18. Phase 3: FR15, FR16. Until a protocol is on `main`, Fetch and the environments MUST answer at the level above it, as spec 020 FR9 does (a response as a choice), never with invented bytes. Its phases are checkpoints of completeness, not a schedule: once this subsystem has its agent, every phase is worked on in bulk, by construct, until the subsystem is complete, and spec 004 FR25 counts each (spec 002 FR18, spec 006 DEC-8, DEC-9).
- **FR21 — Conformance and comparison.** These MUST run under spec 004 with expectations: WPT's `fetch/http-cache`, `fetch/connection-pool`, `fetch/h1-parsing`, `fetch/content-length`, `fetch/content-encoding`, `fetch/compression-dictionary`, `fetch/range`, `fetch/stale-while-revalidate`, `cookies`, `websockets` and `webtransport`, and the transport tests of `webrtc` (spec 027 runs its media tests), through the browser environment; the HTTP cache tests of `http-tests/cache-tests`; the Autobahn test suite's client cases for WebSocket; the client role of the QUIC interop runner's test cases; `http2jp/hpack-test-case`; the QPACK interop files of `qpackers/qifs`; the example traces of RFC 8448, RFC 9001's appendix A, RFC 7541's appendix C and RFC 9204's examples; the `limbo` and `pkits` slices of spec 063 FR6's suite `crypto/x509` (path validation and names); and BoringSSL's TLS test suite through a shim, for the client cases. `cargo xtask differential <browser> --net` MUST capture a browser's traffic (with its TLS key log) against scripted servers on generated pages and compare it with the semantics under the browser's profile, protocol by protocol.
- **FR22 — Where stacks leave the text.** Each browser's leniencies and departures (fields it accepts that RFC 9112 forbids, frames it tolerates, limits it imposes) MUST be rules of its profile, each with a line in `docs/disagreements.md` and a case in `tests/profiles/<text>/` (spec 004 FR20, FR26: the section, what it says, what each stack does), and each departure from a text's MUST in DIFFERENCES.md under vjeux's rule (spec 002 FR1); the reference profile follows the texts. **Node goes by the texts** (DEC-15): where the pinned one does something else than a MUST or a SHOULD says, that MUST have a case and an entry in Node's section of `DIFFERENCES.md`, and nothing but the comparison with it MAY do the same; what the texts leave open MUST have a case and a row in `docs/open-points.md`, and MUST be a choice that any program can make by itself.
- **FR23 — Theorems.** These MUST be proved:
  - `codecs_round_trip`: FR2's round trip, for varints, Huffman coding, HPACK, QPACK, HTTP/2 frames, QUIC frames and packets, TLS records and handshake messages, DNS messages and WebSocket frames;
  - `h2_states_respected` and `quic_states_respected`: no frame is sent or accepted in a stream state where its text forbids it;
  - `flow_control_respected`: no endpoint sends past the window the peer gave, on a stream or a connection;
  - `secure_cookies_never_cleartext`: a cookie with `Secure` is never sent on an unencrypted connection;
  - `strict_cookies_same_site`: a cookie with `SameSite=Strict` is never sent on a cross-site request;
  - `no_store_never_reused`: a response with `no-store` is never served from the cache;
  - `client_frames_masked`: every WebSocket frame a client sends is masked;
  - `tls13_traces`: the key schedule and messages compute RFC 8448's traces exactly.

## The shape in Lean

```lean
namespace Net

abbrev Bytes := ByteArray

/-- How the values of a type are written, with the proofs that what is written is read back and that nothing else is read (DEC-4). -/
structure Codec (α : Type) where
  write : α → Except Fault Bytes
  read : Bytes → (pos : Nat) → Except Fault (α × Nat)
  read_write : …
  write_read : …

/-- A protocol's endpoint as a state machine: what it does on an event, with the bytes and effects it emits. -/
structure Machine (σ ε : Type) where
  step : σ → Event → Except ε (σ × List Output)

namespace Http
  structure Field where (name : String) (value : Bytes)
  structure Request where (method : String) (target : Url) (fields : List Field) (body : Body)
  structure Response where (status : Nat) (fields : List Field) (body : Body) (trailers : List Field)
end Http

namespace Http2
  inductive Frame where
    | data (stream : Nat) (endStream : Bool) (payload : Bytes) (padding : Nat)
    | headers (stream : Nat) (block : Bytes) (endStream endHeaders : Bool) (priority : Option Priority) (padding : Nat)
    | priority (stream : Nat) (p : Priority) | rstStream (stream : Nat) (code : ErrorCode)
    | settings (ack : Bool) (params : List (Nat × Nat)) | pushPromise (stream promised : Nat) (block : Bytes) (endHeaders : Bool) (padding : Nat)
    | ping (ack : Bool) (opaque : UInt64) | goaway (last : Nat) (code : ErrorCode) (debug : Bytes)
    | windowUpdate (stream : Nat) (increment : Nat) | continuation (stream : Nat) (block : Bytes) (endHeaders : Bool)
    | unknown (type flags : UInt8) (stream : Nat) (payload : Bytes)
  def Frame.parse : Bytes → Limits → Except Error (Frame × Nat)
  def Frame.print : Frame → Bytes
  theorem round_trip (f : Frame) (l : Limits) : f.WithinLimits l → Frame.parse f.print l = .ok (f, f.print.size)
end Http2

namespace Hpack  def encode : Table → Choices → List Http.Field → Table × Bytes  def decode : Table → Bytes → Except Error (Table × List Http.Field)  end Hpack
namespace Quic   inductive Frame | …  structure Connection | …  end Quic
namespace Tls13  structure ClientHello where …  def ClientHello.codec : Codec ClientHello  end Tls13
namespace Tls    structure ExtensionType where …  def client : Profile → Machine ClientState Alert  end Tls
namespace Dns    structure Message where …  end Dns
namespace Cookies
  structure Cookie where (name value domain path : String) (expiry : Option Time) (secure httpOnly hostOnly persistent partitioned : Bool) (sameSite : SameSite) (partitionKey : Option Site)
  def store : Profile → Store → Url → SetCookie → Store
  def retrieve : Profile → Store → Request → List Cookie
end Cookies
```

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | the reader of TLS's language: `everything_of_the_language_is_read_and_printed`, `what_is_not_the_language_is_refused`, `definitions_are_found_where_they_stand`, `some_lines_have_no_order`, `definitions_that_are_dropped_are_told`, and what is made of it: `what_several_texts_define_is_put_together`, `texts_that_contradict_each_other_are_refused`, `copies_can_have_another_name`, `versions_share_what_is_the_same`, `a_structure_is_a_type_and_its_codec`, `what_has_no_form_is_refused`, `lines_can_be_rows`, `sentences_add_to_structures`; the reader of QUIC's notation: `fields_of_packets_are_read_and_printed`, `structures_go_over_empty_lines`, `other_lines_are_no_fields_of_packets`, `sentences_say_what_a_field_is`, and what is made of it: `a_packet_is_what_it_says`, `lengths_say_where_a_field_ends`, `frames_are_one_type`, `every_frame_says_its_type`, `a_field_can_be_that_of_another_structure`, `what_several_texts_draw_stands_once`, `names_have_their_numbers_from_sentences`, `items_say_what_a_field_is`, `capsules_are_one_type`, `what_nobody_can_read_is_refused`, `names_of_packets_are_types`; the reader of fields below a ruler of bits: `fields_have_the_bits_between_their_bars`, `boxes_have_several_forms`, `fields_can_share_a_line`, `numbered_fields_are_groups`, `what_stands_at_no_bit_is_refused`, `changes_of_drawings_are_noticed`; and what is made of them: `drawings_are_structures`, `lengths_can_count_everything`, `structures_can_have_padding`, `sentences_correct_a_drawing`; `examples_can_stand_behind_what_nobody_reads`; for all of them `xtask gen --check`; the corrections: `sections_can_have_the_same_words`, `what_a_correction_needs_is_there`, `quotations_of_documents_are_found`, `corrections_of_network_protocols_have_a_page_and_an_entry`; `Net.Test.faults_say_where_they_are`, `Net.Test.messages_that_nobody_knows`, `Net.Test.long_lists_are_read_and_written`, `Net.Test.values_without_bytes_are_refused`, `Net.Test.Quic.faults_in_frames`, `Net.Test.Http.faults_in_frames_of_http2`, `Net.Test.Http.faults_in_capsules_of_webtransport`, `Net.Test.Http.longest_message_of_webtransport`, `Net.Test.Sctp.faults_in_chunks`; `TODO every_error_has_a_name` (each protocol); `TODO limits_are_parameters` | unit, integration |
| FR2 | `codes_are_read_from_lists_and_registries` | proof, unit |
| FR2 | `examples_can_be_lines_of_a_paragraph` | proof, unit |
| FR2 | tables, codes and examples of HTTP: `examples_can_be_read_by_their_place` | proof, unit |
| FR2 | `header_blocks_say_the_same_in_each_part` | proof, unit |
| FR2 | `lists_are_for_who_writes_or_reads` | proof, unit |
| FR2 | what is made of it: `names_stand_for_rules_of_other_texts` | proof, unit |
| FR2 | `Net.Test.Browsers.candidates_of_browsers` | proof, unit |
| FR2 | `Net.Test.Browsers.descriptions_of_browsers` | proof, unit |
| FR2 | what three browsers send: `Net.Test.Browsers.handshakes_of_dtls12` | proof, unit |
| FR2 | `Net.Test.Browsers.hellos_have_extensions` | proof, unit |
| FR2 | `Net.Test.Browsers.hellos_of_dtls13` | proof, unit |
| FR2 | `Net.Test.Browsers.hellos_of_tls` | proof, unit |
| FR2 | `Net.Test.Browsers.wrong_descriptions` | proof, unit |
| FR2 | `Net.Test.client_hello_of_rfc9001` | proof, unit |
| FR2 | `Net.Test.Dns.bytes_of_labels` | proof, unit |
| FR2 | `Net.Test.Dns.bytes_of_names` | proof, unit |
| FR2 | `Net.Test.extensions_of_tls12_can_be_absent` | proof, unit |
| FR2 | `Net.Test.extensions_that_texts_print` | proof, unit |
| FR2 | `Net.Test.Grammar.attributes_of_descriptions` | proof, unit |
| FR2 | `Net.Test.Grammar.attributes_of_webrtc` | proof, unit |
| FR2 | `Net.Test.Grammar.comments_in_comments` | proof, unit |
| FR2 | `Net.Test.Grammar.cookies_and_their_dates` | proof, unit |
| FR2 | `Net.Test.Grammar.description_of_rfc8866` | proof, unit |
| FR2 | `Net.Test.Grammar.directives_of_caches` | proof, unit |
| FR2 | `Net.Test.Grammar.dispositions_of_rfc6266` | proof, unit |
| FR2 | `Net.Test.Grammar.elements_of_abnf` | proof, unit |
| FR2 | `Net.Test.Grammar.fields_of_other_texts` | proof, unit |
| FR2 | `Net.Test.Grammar.fields_of_rfc9110` | proof, unit |
| FR2 | `Net.Test.Grammar.links_of_rfc8288` | proof, unit |
| FR2 | `Net.Test.Grammar.lists_of_rfc9110` | proof, unit |
| FR2 | `Net.Test.Grammar.names_of_rfc1035` | proof, unit |
| FR2 | `Net.Test.Grammar.no_rules_of_abnf` | proof, unit |
| FR2 | `Net.Test.Grammar.parts_of_a_message` | proof, unit |
| FR2 | `Net.Test.Grammar.requests_of_rfc9112` | proof, unit |
| FR2 | `Net.Test.Grammar.rules_in_themselves` | proof, unit |
| FR2 | `Net.Test.Grammar.rules_of_abnf` | proof, unit |
| FR2 | `Net.Test.Grammar.servers_of_ice` | proof, unit |
| FR2 | `Net.Test.Grammar.uris_of_rfc3986` | proof, unit |
| FR2 | `Net.Test.Hpack.blocks_of_rfc7541` | proof, unit |
| FR2 | `Net.Test.Hpack.numbers_of_rfc7541` | proof, unit |
| FR2 | `Net.Test.Http.capsules_and_datagrams` | proof, unit |
| FR2 | `Net.Test.Http.capsules_of_webtransport` | proof, unit |
| FR2 | `Net.Test.Http.context_of_an_exporter` | proof, unit |
| FR2 | `Net.Test.Http.frames_of_http3` | proof, unit |
| FR2 | `Net.Test.Http.frames_that_nobody_knows` | proof, unit |
| FR2 | `Net.Test.Http.headers_with_padding_and_priority` | proof, unit |
| FR2 | `Net.Test.Http.origins_of_http3` | proof, unit |
| FR2 | `Net.Test.Http.settings_of_http2` | proof, unit |
| FR2 | what stands in sentences: `Net.Test.key_exchanges_that_a_note_adds` | proof, unit |
| FR2 | `Net.Test.labels_of_rfc9001` | proof, unit |
| FR2 | `Net.Test.messages_of_dtls_are_those_of_tls` | proof, unit |
| FR2 | `Net.Test.messages_of_rfc9001_are_written_again` | proof, unit |
| FR2 | what a real stack sends: `Net.Test.OpenSsl.messages_of_openssl` | proof, unit |
| FR2 | `Net.Test.other_versions_of_an_ech_config` | proof, unit |
| FR2 | `Net.Test.parts_of_a_message_of_dtls` | proof, unit |
| FR2 | `Net.Test.Quic.addresses_have_connection_ids` | proof, unit |
| FR2 | `Net.Test.Quic.client_packet_of_rfc9001` | proof, unit |
| FR2 | `Net.Test.Quic.largest_numbers` | proof, unit |
| FR2 | byte by byte: `Net.Test.Quic.last_frames_can_be_open` | proof, unit |
| FR2 | `Net.Test.Quic.numbers_of_rfc9000` | proof, unit |
| FR2 | `Net.Test.Quic.retry_packet_of_rfc9001` | proof, unit |
| FR2 | `Net.Test.Quic.samples_of_rfc9001` | proof, unit |
| FR2 | `Net.Test.Quic.server_payload_of_rfc9001` | proof, unit |
| FR2 | `Net.Test.Quic.short_packet_of_rfc9001` | proof, unit |
| FR2 | `Net.Test.Quic.transport_parameters_of_rfc9001` | proof, unit |
| FR2 | `Net.Test.Sctp.acknowledgement_of_rfc9260` | proof, unit |
| FR2 | `Net.Test.Sctp.channels_of_browsers` | proof, unit |
| FR2 | `Net.Test.Sctp.ends_of_browsers` | proof, unit |
| FR2 | `Net.Test.Sctp.extensions_of_browsers` | proof, unit |
| FR2 | `Net.Test.Sctp.heartbeats_have_several_parameters` | proof, unit |
| FR2 | `Net.Test.Sctp.packets_of_browsers` | proof, unit |
| FR2 | `Net.Test.Sctp.padding_of_the_last_parameter` | proof, unit |
| FR2 | `Net.Test.Sctp.parameters_in_parameters` | proof, unit |
| FR2 | `Net.Test.server_hello_of_rfc9001` | proof, unit |
| FR2 | byte by byte: `Net.Test.server_key_exchange_of_an_elliptic_curve` | proof, unit |
| FR2 | `Net.Test.StructuredFields.examples_of_rfc9651` | proof, unit |
| FR2 | the messages that the texts of TLS print: `Net.Test.TlsRules.examples_of_rfc9846` | proof, unit |
| FR2 | the numbers, packets and frames that the texts of QUIC print: `printed_values_are_read` | proof, unit |
| FR2 | `rules_are_found_where_they_stand` | proof, unit |
| FR2 | the reader of ABNF: `rules_are_read_and_printed` | proof, unit |
| FR2 | `rules_can_be_cited_without_their_words` | proof, unit |
| FR2 | `rules_can_stand_in_themselves` | proof, unit |
| FR2 | `rules_give_something` | proof, unit |
| FR2 | `rules_say_which_errata_they_have` | proof, unit |
| FR2 | `rules_stand_among_others` | proof, unit |
| FR2 | `rules_that_are_dropped_are_told` | proof, unit |
| FR2 | `rules_that_differ_are_refused` | proof, unit |
| FR2 | what the texts show, by their own grammars: `shown_texts_are_read` | proof, unit |
| FR2 | `tables_of_registries_are_read_with_their_heads` | proof, unit |
| FR2 | `theorem Net.Abnf.accepts_iff` | proof, unit |
| FR2 | `theorem Net.Abnf.find_gives` | proof, unit |
| FR2 | `theorem Net.Abnf.find_isSome` | proof, unit |
| FR2 | `theorem Net.Codec.write_injective` | proof, unit |
| FR2 | `theorem Net.codecs_round_trip` | proof, unit |
| FR2 | what is written as text: names of domains: `theorem Net.Dns.Name.read_write` | proof, unit |
| FR2 | `theorem Net.wholes_round_trip` | proof, unit |
| FR2 | `what_is_no_rule_of_abnf_is_refused` | proof, unit |
| FR2 | `white_space_is_where_the_words_are` | proof, unit |
| FR2 | with `xtask gen --check` | proof, unit |
| FR3 | `TODO no_hidden_randomness` (every random value is a choice) | unit |
| FR4 | `TODO scripted_server_bytes_cases` | unit |
| FR5 | `cases_of_structured_fields` | conformance, unit |
| FR5 | `Net.Test.Caching.conditions_of_rfc9111` (the order of RFC 9110 §13.2) | conformance, unit |
| FR5 | `Net.Test.Http1.addresses_of_rfc3986` | conformance, unit |
| FR5 | `Net.Test.Http1.dates_of_rfc9110` | conformance, unit |
| FR5 | `Net.Test.Http1.messages_that_rfc9110_refuses` | conformance, unit |
| FR5 | `Net.Test.Http1.parts_of_rfc3986` | conformance, unit |
| FR5 | `Net.Test.Http1.paths_without_dots` | conformance, unit |
| FR5 | `Net.Test.Http1.responses_of_rfc9110` | conformance, unit |
| FR5 | `Net.Test.HttpFields.boundaries_of_rfc2046` | conformance, unit |
| FR5 | `Net.Test.HttpFields.challenges_of_rfc9110` | conformance, unit |
| FR5 | `Net.Test.HttpFields.choices_of_rfc9110` | conformance, unit |
| FR5 | `Net.Test.HttpFields.codings_of_rfc9110` | conformance, unit |
| FR5 | `Net.Test.HttpFields.hosts_of_rfc9110` | conformance, unit |
| FR5 | `Net.Test.HttpFields.parts_of_rfc2046` | conformance, unit |
| FR5 | `Net.Test.HttpFields.parts_of_rfc9110` | conformance, unit |
| FR5 | `Net.Test.HttpFields.preferences_of_rfc9110` | conformance, unit |
| FR5 | `Net.Test.HttpFields.ranges_of_rfc9110` | conformance, unit |
| FR5 | `Net.Test.HttpFields.redirects_of_rfc9110` | conformance, unit |
| FR5 | `Net.Test.HttpFields.validators_of_rfc9110` | conformance, unit |
| FR5 | `Net.Test.StructuredFields.examples_of_rfc9651` | conformance, unit |
| FR5 | `Net.Test.StructuredFields.faults_of_rfc9651` | conformance, unit |
| FR5 | `Net.Test.StructuredFields.leniencies_of_rfc9651` | conformance, unit |
| FR5 | `Net.Test.StructuredFields.limits_of_rfc9651` | conformance, unit |
| FR5 | `Net.Test.StructuredFields.rounding_of_rfc9651` | conformance, unit |
| FR5 | `suite net/structured-fields` (the HTTP working group's cases) | conformance, unit |
| FR5 | `TODO suite wpt/fetch/content-encoding` | conformance, unit |
| FR5 | `TODO suite wpt/fetch/range` | conformance, unit |
| FR6 | `Net.Test.Caching.lifetimes_of_rfc9111`, `Net.Test.Caching.storage_of_rfc9111`, `Net.Test.Caching.limits_of_rfc9111`, `Net.Test.Caching.updates_of_rfc9111`, `Net.Test.Caching.conditions_of_rfc9111`, `Net.Test.Caching.stale_if_error_of_rfc5861`, `Net.Test.Caching.reload_of_rfc8246`, `Net.Test.Caching.targeted_fields_of_rfc9213`, `Net.Test.Http2.pushed_responses_in_a_cache`; `TODO suite http-tests/cache-tests`, `TODO suite wpt/fetch/http-cache`, `TODO suite wpt/fetch/stale-while-revalidate` | conformance |
| FR7 | `Net.Test.Http1.requests_of_rfc9112`, `Net.Test.Http1.request_in_chunks`, `Net.Test.Http1.requests_that_nobody_sends`, `Net.Test.Http1.messages_that_rfc9110_refuses`, `Net.Test.Http1.habits_of_a_client`, `Net.Test.Http1.responses_of_http1`, `Net.Test.Http1.requests_behind_the_last_response`, `Net.Test.Http1.requests_that_wait`, `Net.Test.Http1.ends_of_a_client`, `Net.Test.Http1.kinds_of_messages`, `Net.Test.Http1.faults_of_http1`, `Net.Test.Http1.responses_as_they_come`, `Net.Test.Http1.faults_that_llhttp_has_shown`, `Net.Test.Http1.addresses_of_the_url_standard`, `Net.Test.Http1.targets_of_another_method`, `Net.Test.Http1.fields_that_are_not_told`; messages one after the other: `Net.Test.Http1Messages.fields_that_are_not_told`, `Net.Test.Http1Messages.heads_that_are_too_long`, `Net.Test.Http1Messages.requests_as_they_come`, `Net.Test.Http1Messages.faulty_requests`, `Net.Test.Http1Messages.hosts_of_requests`, `Net.Test.Http1Messages.last_requests`, `Net.Test.Http1Messages.what_follows_a_head`, `Net.Test.Http1Messages.places_of_errors`; `xtask differential net/http1`, `xtask differential net/messages`; `TODO suite wpt/fetch/h1-parsing`, `TODO suite wpt/fetch/content-length`, `TODO suite wpt/fetch/connection-pool` | conformance |
| FR8 | `codes_are_read_from_lists_and_registries` | conformance, unit |
| FR8 | `ends_of_h2spec` | conformance, unit |
| FR8 | `header_blocks_say_the_same_in_each_part` | conformance, unit |
| FR8 | `Net.Test.Hpack.blocks_of_rfc7541` | conformance, unit |
| FR8 | `Net.Test.Hpack.faults_in_header_blocks` | conformance, unit |
| FR8 | `Net.Test.Hpack.numbers_of_rfc7541` | conformance, unit |
| FR8 | `Net.Test.Hpack.sizes_in_header_blocks` | conformance, unit |
| FR8 | `Net.Test.Http2.beginnings_of_wrong_frames` | conformance, unit |
| FR8 | `Net.Test.Http2.connection_from_start_to_end` | conformance, unit |
| FR8 | `Net.Test.Http2.cookies_of_rfc9113` | conformance, unit |
| FR8 | `Net.Test.Http2.data_that_nobody_gets` | conformance, unit |
| FR8 | `Net.Test.Http2.ends_that_a_program_says` | conformance, unit |
| FR8 | `Net.Test.Http2.errors_of_streams_can_end_the_connection` | conformance, unit |
| FR8 | `Net.Test.Http2.faults_of_a_peer` | conformance, unit |
| FR8 | `Net.Test.Http2.faults_that_nghttp2_has_shown` | conformance, unit |
| FR8 | `Net.Test.Http2.fields_that_are_never_indexed` | conformance, unit |
| FR8 | `Net.Test.Http2.heads_with_padding` | conformance, unit |
| FR8 | `Net.Test.Http2.limits_of_a_connection` | conformance, unit |
| FR8 | `Net.Test.Http2.messages_that_go_out` | conformance, unit |
| FR8 | `Net.Test.Http2.priorities_of_rfc9218` | conformance, unit |
| FR8 | `Net.Test.Http2.promises_in_other_places` | conformance, unit |
| FR8 | `Net.Test.Http2.pushed_responses_in_a_cache` | conformance, unit |
| FR8 | `Net.Test.Http2.requests_of_rfc9113` | conformance, unit |
| FR8 | `Net.Test.Http2.responses_of_rfc9113` | conformance, unit |
| FR8 | `Net.Test.Http2.rest_of_a_refused_frame` | conformance, unit |
| FR8 | `Net.Test.Http2.rules_that_one_frame_breaks` | conformance, unit |
| FR8 | `Net.Test.Http2.settings_that_are_told` | conformance, unit |
| FR8 | `Net.Test.Http2.streams_that_are_over` | conformance, unit |
| FR8 | `Net.Test.Http2.tables_of_both_sides` | conformance, unit |
| FR8 | `Net.Test.Http2.tunnels_of_rfc9113` | conformance, unit |
| FR8 | `Net.Test.Http2.websocket_of_rfc8441` | conformance, unit |
| FR8 | `Net.Test.Http2Server.beginning_of_a_server` | conformance, unit |
| FR8 | `Net.Test.Http2Server.choices_of_a_server` | conformance, unit |
| FR8 | its server: `Net.Test.Http2Server.client_and_server` | conformance, unit |
| FR8 | `Net.Test.Http2Server.clients_that_break_rules` | conformance, unit |
| FR8 | `Net.Test.Http2Server.ends_of_a_server` | conformance, unit |
| FR8 | `Net.Test.Http2Server.ends_that_a_server_says` | conformance, unit |
| FR8 | `Net.Test.Http2Server.errors_of_streams_can_end_a_server` | conformance, unit |
| FR8 | `Net.Test.Http2Server.handshakes_below_a_server` | conformance, unit |
| FR8 | `Net.Test.Http2Server.limits_of_a_server` | conformance, unit |
| FR8 | `Net.Test.Http2Server.priorities_at_a_server` | conformance, unit |
| FR8 | `Net.Test.Http2Server.pushes_of_a_server` | conformance, unit |
| FR8 | `Net.Test.Http2Server.responses_of_a_server` | conformance, unit |
| FR8 | `Net.Test.Http2Server.tunnels_of_a_server` | conformance, unit |
| FR8 | `Net.Test.Http2Server.windows_of_a_server` | conformance, unit |
| FR8 | `Net.Test.Http2Server.wrong_requests` | conformance, unit |
| FR8 | `Net.Test.TlsAdvice.advice_on_keys` | conformance, unit |
| FR8 | `Net.Test.TlsAdvice.advice_on_suites` | conformance, unit |
| FR8 | what it asks of TLS: `Net.Test.TlsAdvice.advice_on_versions` | conformance, unit |
| FR8 | `stories_of_hpack` | conformance, unit |
| FR8 | `suite net/h2spec` (a client and a server that break rules) | conformance, unit |
| FR8 | `suite net/hpack` (the blocks of six other programs) | conformance, unit |
| FR8 | `tables_of_registries_are_read_with_their_heads` | conformance, unit |
| FR8 | `theorem Net.Hpack.Encoder.pick_sensitive` | conformance, unit |
| FR8 | an encoder of HPACK: `theorem Net.Hpack.Encoder.run_pickAll` | conformance, unit |
| FR8 | `theorem Net.Hpack.Encoder.run_updates` | conformance, unit |
| FR8 | `theorem Net.Http2.Connection.encode_pick` | conformance, unit |
| FR8 | `words_of_h2spec` | conformance, unit |
| FR9 | the codes and tables of the texts: `codes_can_be_ranges` | conformance, unit |
| FR9 | `examples_of_http3_are_scripts` | conformance, unit |
| FR9 | `exchanges_have_the_size_of_their_tables` | conformance, unit |
| FR9 | `Net.Run.Http3Test.answers_about_http3` | conformance, unit |
| FR9 | `Net.Run.Http3Test.answers_about_steps` | conformance, unit |
| FR9 | `Net.Run.Http3Test.answers_about_tries` | conformance, unit |
| FR9 | `Net.Run.QuicConnectionTest.answers_about_choices` | conformance, unit |
| FR9 | by the program, `Net.Run.QuicConnectionTest.answers_about_connections` | conformance, unit |
| FR9 | `Net.Run.QuicConnectionTest.answers_about_early_data` | conformance, unit |
| FR9 | `Net.Run.QuicConnectionTest.answers_about_ids_that_are_gone` | conformance, unit |
| FR9 | `Net.Run.QuicConnectionTest.answers_about_paths` | conformance, unit |
| FR9 | `Net.Run.QuicConnectionTest.answers_about_tickets_by_the_clock` | conformance, unit |
| FR9 | `Net.Run.QuicConnectionTest.answers_about_versions_of_tickets` | conformance, unit |
| FR9 | `Net.Run.QuicConnectionTest.answers_that_show_datagrams` | conformance, unit |
| FR9 | `Net.Run.QuicConnectionTest.answers_to_first_datagrams` | conformance, unit |
| FR9 | `Net.Run.QuicConnectionTest.handshake_of_rfc9000` | conformance, unit |
| FR9 | `Net.Run.QuicConnectionTest.ids_of_rfc9000` | conformance, unit |
| FR9 | `Net.Run.QuicPacketsTest.answers_about_acknowledgments` | conformance, unit |
| FR9 | `Net.Run.QuicPacketsTest.answers_about_connection_ids` | conformance, unit |
| FR9 | `Net.Run.QuicPacketsTest.answers_about_keys` | conformance, unit |
| FR9 | by the program, `Net.Run.QuicPacketsTest.answers_about_packets` | conformance, unit |
| FR9 | `Net.Run.QuicRecoveryTest.answers_about_early_packets` | conformance, unit |
| FR9 | `Net.Run.QuicRecoveryTest.answers_about_recovery` | conformance, unit |
| FR9 | `Net.Run.QuicTest.answers_about_packets` | conformance, unit |
| FR9 | `Net.Run.QuicTest.answers_about_parameters` | conformance, unit |
| FR9 | by the program, `Net.Run.QuicTest.answers_about_streams` | conformance, unit |
| FR9 | datagrams of HTTP (RFC 9297): `Net.Test.Http3.datagrams_of_http3` | conformance, unit |
| FR9 | `Net.Test.Http3.ends_of_http3` | conformance, unit |
| FR9 | HTTP/3 (RFC 9114): `Net.Test.Http3.first_bytes_of_http3` | conformance, unit |
| FR9 | `Net.Test.Http3.lengths_of_http3` | conformance, unit |
| FR9 | `Net.Test.Http3.limits_of_http3` | conformance, unit |
| FR9 | `Net.Test.Http3.pushes_of_http3` | conformance, unit |
| FR9 | `Net.Test.Http3.requests_of_http3` | conformance, unit |
| FR9 | `Net.Test.Http3.resets_of_http3` | conformance, unit |
| FR9 | `Net.Test.Http3.settings_of_http3` | conformance, unit |
| FR9 | `Net.Test.Http3.tunnels_of_http3` | conformance, unit |
| FR9 | `Net.Test.Http3.values_of_http3` | conformance, unit |
| FR9 | `Net.Test.Http3.web_sockets_of_http3` | conformance, unit |
| FR9 | `Net.Test.Http3Connections.errors_over_quic` | conformance, unit |
| FR9 | `Net.Test.Http3Connections.requests_in_early_data` | conformance, unit |
| FR9 | HTTP/3 over QUIC: `Net.Test.Http3Connections.requests_over_quic` | conformance, unit |
| FR9 | `Net.Test.Http3Connections.room_for_the_server` | conformance, unit |
| FR9 | `Net.Test.Http3Connections.server_that_goes_away` | conformance, unit |
| FR9 | `Net.Test.Http3Connections.ways_to_http3` | conformance, unit |
| FR9 | `Net.Test.Qpack.both_ends` | conformance, unit |
| FR9 | `Net.Test.Qpack.counts_of_rfc9204` | conformance, unit |
| FR9 | QPACK (RFC 9204), with its example: `Net.Test.Qpack.exchange_of_rfc9204` | conformance, unit |
| FR9 | `Net.Test.Qpack.limits_of_encoders` | conformance, unit |
| FR9 | `Net.Test.Qpack.lines_again` | conformance, unit |
| FR9 | `Net.Test.Qpack.mistakes_of_decoders` | conformance, unit |
| FR9 | `Net.Test.Qpack.mistakes_of_encoders` | conformance, unit |
| FR9 | `Net.Test.Quic.types_of_frames_and_packets` | conformance, unit |
| FR9 | whole connections over a network: `Net.Test.QuicConnection.whole_connection` | conformance, unit |
| FR9 | `Net.Test.QuicConnections.acknowledgments_alone` | conformance, unit |
| FR9 | `Net.Test.QuicConnections.bytes_of_handshakes_that_wait` | conformance, unit |
| FR9 | `Net.Test.QuicConnections.client_that_may_not_move` | conformance, unit |
| FR9 | `Net.Test.QuicConnections.client_that_moves` | conformance, unit |
| FR9 | `Net.Test.QuicConnections.client_that_was_moved` | conformance, unit |
| FR9 | `Net.Test.QuicConnections.client_that_was_moved_far_away` | conformance, unit |
| FR9 | `Net.Test.QuicConnections.client_that_was_not_moved` | conformance, unit |
| FR9 | `Net.Test.QuicConnections.connection_with_retry` | conformance, unit |
| FR9 | `Net.Test.QuicConnections.connections_end_for_a_version` | conformance, unit |
| FR9 | `Net.Test.QuicConnections.connections_that_close` | conformance, unit |
| FR9 | `Net.Test.QuicConnections.datagrams_of_the_application` | conformance, unit |
| FR9 | `Net.Test.QuicConnections.early_data` | conformance, unit |
| FR9 | `Net.Test.QuicConnections.early_data_that_may_not_be` | conformance, unit |
| FR9 | `Net.Test.QuicConnections.first_packets_that_were_changed` | conformance, unit |
| FR9 | `Net.Test.QuicConnections.keys_that_change` | conformance, unit |
| FR9 | `Net.Test.QuicConnections.nameless_client_that_was_moved` | conformance, unit |
| FR9 | `Net.Test.QuicConnections.one_datagram_lost` | conformance, unit |
| FR9 | `Net.Test.QuicConnections.packets_that_waited_for_keys` | conformance, unit |
| FR9 | `Net.Test.QuicConnections.protocols_of_connections` | conformance, unit |
| FR9 | `Net.Test.QuicConnections.questions_to_a_new_place` | conformance, unit |
| FR9 | `Net.Test.QuicConnections.retries_that_are_passed_over` | conformance, unit |
| FR9 | `Net.Test.QuicConnections.rough_networks` | conformance, unit |
| FR9 | `Net.Test.QuicConnections.stateless_resets` | conformance, unit |
| FR9 | `Net.Test.QuicConnections.suites_of_connections` | conformance, unit |
| FR9 | `Net.Test.QuicConnections.times_of_keys` | conformance, unit |
| FR9 | `Net.Test.QuicConnections.versions_of_connections` | conformance, unit |
| FR9 | `Net.Test.QuicDatagrams.headers_of_other_versions` | conformance, unit |
| FR9 | `Net.Test.QuicDatagrams.packets_have_their_overhead` | conformance, unit |
| FR9 | `Net.Test.QuicDatagrams.packets_in_one_datagram` | conformance, unit |
| FR9 | `Net.Test.QuicDatagrams.packets_of_both_versions` | conformance, unit |
| FR9 | `Net.Test.QuicEndpoint.addresses_and_flows` | conformance, unit |
| FR9 | `Net.Test.QuicEndpoint.addresses_that_servers_prefer` | conformance, unit |
| FR9 | `Net.Test.QuicEndpoint.answers_about_versions` | conformance, unit |
| FR9 | `Net.Test.QuicEndpoint.clients_that_hurry` | conformance, unit |
| FR9 | beside them: `Net.Test.QuicEndpoint.datagrams_of_connections` | conformance, unit |
| FR9 | `Net.Test.QuicEndpoint.datagrams_that_wait` | conformance, unit |
| FR9 | `Net.Test.QuicEndpoint.ids_that_change` | conformance, unit |
| FR9 | `Net.Test.QuicEndpoint.paths_that_are_too_narrow` | conformance, unit |
| FR9 | `Net.Test.QuicEndpoint.paths_that_become_narrow` | conformance, unit |
| FR9 | `Net.Test.QuicEndpoint.resets_of_an_endpoint` | conformance, unit |
| FR9 | `Net.Test.QuicEndpoint.streams_behind_the_end` | conformance, unit |
| FR9 | `Net.Test.QuicEndpoint.tickets_of_servers` | conformance, unit |
| FR9 | `Net.Test.QuicEndpoint.tickets_that_come_back` | conformance, unit |
| FR9 | `Net.Test.QuicEndpoint.tokens_of_servers` | conformance, unit |
| FR9 | `Net.Test.QuicEndpoint.versions_to_begin_with` | conformance, unit |
| FR9 | `Net.Test.QuicIds.frames_that_acknowledge` | conformance, unit |
| FR9 | `Net.Test.QuicIds.frames_with_our_ids` | conformance, unit |
| FR9 | `Net.Test.QuicIds.ids_of_paths` | conformance, unit |
| FR9 | `Net.Test.QuicIds.ids_of_the_peer` | conformance, unit |
| FR9 | `Net.Test.QuicIds.ids_that_we_give` | conformance, unit |
| FR9 | `Net.Test.QuicIds.ids_without_a_byte` | conformance, unit |
| FR9 | `Net.Test.QuicIds.numbers_with_many_gaps` | conformance, unit |
| FR9 | `Net.Test.QuicIds.ranges_of_a_frame` | conformance, unit |
| FR9 | `Net.Test.QuicIds.times_of_acknowledgments` | conformance, unit |
| FR9 | two endpoints over a network that loses packets, `Net.Test.QuicNetwork.streams_over_a_network` | conformance, unit |
| FR9 | `Net.Test.QuicPaths.answers_to_challenges` | conformance, unit |
| FR9 | `Net.Test.QuicPaths.challenges_that_go_out_again` | conformance, unit |
| FR9 | `Net.Test.QuicPaths.paths_that_change_again` | conformance, unit |
| FR9 | `Net.Test.QuicPaths.proof_of_a_path` | conformance, unit |
| FR9 | `Net.Test.QuicPaths.proof_that_fails` | conformance, unit |
| FR9 | `Net.Test.QuicPaths.two_goals_at_once` | conformance, unit |
| FR9 | `Net.Test.QuicProtection.key_of_retry_packets` | conformance, unit |
| FR9 | `Net.Test.QuicProtection.keys_after_an_update` | conformance, unit |
| FR9 | `Net.Test.QuicProtection.keys_of_initial_packets` | conformance, unit |
| FR9 | `Net.Test.QuicProtection.keys_that_change` | conformance, unit |
| FR9 | `Net.Test.QuicProtection.limits_of_algorithms` | conformance, unit |
| FR9 | `Net.Test.QuicProtection.misuse_of_keys` | conformance, unit |
| FR9 | `Net.Test.QuicProtection.packets_around_a_change` | conformance, unit |
| FR9 | `Net.Test.QuicProtection.packets_of_rfc9001` | conformance, unit |
| FR9 | `Net.Test.QuicProtection.packets_that_were_changed` | conformance, unit |
| FR9 | `Net.Test.QuicProtection.peer_that_follows` | conformance, unit |
| FR9 | `Net.Test.QuicProtection.retry_packet_has_its_tag` | conformance, unit |
| FR9 | `Net.Test.QuicRecovery.acknowledgments_with_a_sample` | conformance, unit |
| FR9 | `Net.Test.QuicRecovery.beginnings_of_recovery` | conformance, unit |
| FR9 | `Net.Test.QuicRecovery.losses_before_there_were_keys` | conformance, unit |
| FR9 | `Net.Test.QuicRecovery.marks_and_congestion` | conformance, unit |
| FR9 | `Net.Test.QuicRecovery.marks_of_a_path` | conformance, unit |
| FR9 | `Net.Test.QuicRecovery.numbers_of_packets` | conformance, unit |
| FR9 | `Net.Test.QuicRecovery.packets_that_are_lost` | conformance, unit |
| FR9 | `Net.Test.QuicRecovery.packets_that_may_go_out` | conformance, unit |
| FR9 | `Net.Test.QuicRecovery.paths_that_are_known` | conformance, unit |
| FR9 | `Net.Test.QuicRecovery.persistent_congestion_of_rfc9002` | conformance, unit |
| FR9 | `Net.Test.QuicRecovery.samples_of_round_trips` | conformance, unit |
| FR9 | `Net.Test.QuicRecovery.states_of_congestion` | conformance, unit |
| FR9 | `Net.Test.QuicRecovery.times_of_probes` | conformance, unit |
| FR9 | `Net.Test.QuicRecovery.windows_of_new_connections` | conformance, unit |
| FR9 | `Net.Test.QuicStreams.bytes_that_a_peer_may_send` | conformance, unit |
| FR9 | `Net.Test.QuicStreams.bytes_that_change` | conformance, unit |
| FR9 | `Net.Test.QuicStreams.counts_of_streams` | conformance, unit |
| FR9 | what goes out, `Net.Test.QuicStreams.data_goes_out` | conformance, unit |
| FR9 | `Net.Test.QuicStreams.ids_of_a_handshake` | conformance, unit |
| FR9 | `Net.Test.QuicStreams.limits_that_grow` | conformance, unit |
| FR9 | `Net.Test.QuicStreams.lost_data_goes_out_again` | conformance, unit |
| FR9 | `Net.Test.QuicStreams.moves_of_streams` | conformance, unit |
| FR9 | `Net.Test.QuicStreams.numbers_of_streams` | conformance, unit |
| FR9 | `Net.Test.QuicStreams.parameters_and_streams` | conformance, unit |
| FR9 | transport parameters, `Net.Test.QuicStreams.parameters_come_back` | conformance, unit |
| FR9 | `Net.Test.QuicStreams.parameters_that_are_refused` | conformance, unit |
| FR9 | `Net.Test.QuicStreams.sizes_of_streams` | conformance, unit |
| FR9 | `Net.Test.QuicStreams.states_as_of_http2` | conformance, unit |
| FR9 | `Net.Test.QuicStreams.streams_of_a_peer` | conformance, unit |
| FR9 | what a peer may not do, `Net.Test.QuicStreams.streams_that_a_peer_may_use` | conformance, unit |
| FR9 | `Net.Test.QuicStreams.streams_that_are_given_up` | conformance, unit |
| FR9 | `Net.Test.QuicStreams.streams_that_nobody_reads` | conformance, unit |
| FR9 | `steps_of_http3_are_bytes` | conformance, unit |
| FR9 | `tables_are_those_of_the_texts` | conformance, unit |
| FR9 | `theorem Net.Quic.Allowance.use_le` | conformance, unit |
| FR9 | `theorem Net.Quic.Arrived.taken_is_duplicate` | conformance, unit |
| FR9 | `theorem Net.Quic.behind_gaps` | conformance, unit |
| FR9 | limits, `theorem Net.Quic.Credit.le_raise` | conformance, unit |
| FR9 | `theorem Net.Quic.decode_sent` | conformance, unit |
| FR9 | `theorem Net.Quic.decode_truncated` | conformance, unit |
| FR9 | frames and the numbers of packets, `theorem Net.Quic.Frame.rules_are_the_table` | conformance, unit |
| FR9 | `theorem Net.Quic.Header.unmasked_masked` | conformance, unit |
| FR9 | `theorem Net.Quic.Outgoing.has_lose` | conformance, unit |
| FR9 | `theorem Net.Quic.Outgoing.next_good` | conformance, unit |
| FR9 | `theorem Net.Quic.Outgoing.next_le` | conformance, unit |
| FR9 | `theorem Net.Quic.Pieces.read_whole` | conformance, unit |
| FR9 | streams of QUIC (RFC 9000, 2 to 4): what is read is what was written, `theorem Net.Quic.Pieces.run_eq` | conformance, unit |
| FR9 | `theorem Net.Quic.Pieces.size_read` | conformance, unit |
| FR9 | `theorem Net.Quic.Ranges.has_add` | conformance, unit |
| FR9 | `theorem Net.Quic.Ranges.has_fill` | conformance, unit |
| FR9 | `theorem Net.Quic.Ranges.has_minus` | conformance, unit |
| FR9 | `theorem Net.Quic.Ranges.has_without` | conformance, unit |
| FR9 | acknowledgments and connection IDs (RFC 9000, 13.2, 5.1 and 19): `theorem Net.Quic.ranges_of` | conformance, unit |
| FR9 | `theorem Net.Quic.ranges_widen` | conformance, unit |
| FR9 | `theorem Net.Quic.Recovery.good_acknowledge` | conformance, unit |
| FR9 | recovery (RFC 9002): the bytes in flight are those of the packets on their way, `theorem Net.Quic.Recovery.good_changePath` | conformance, unit |
| FR9 | `theorem Net.Quic.Recovery.good_drop` | conformance, unit |
| FR9 | `theorem Net.Quic.Recovery.good_expire` | conformance, unit |
| FR9 | `theorem Net.Quic.Recovery.good_sent` | conformance, unit |
| FR9 | a probe loses nothing, `theorem Net.Quic.Recovery.probe_loses_nothing` | conformance, unit |
| FR9 | `theorem Net.Quic.RoundTrips.granularity_le_probe` | conformance, unit |
| FR9 | `theorem Net.Quic.RoundTrips.min_rtt_le` | conformance, unit |
| FR9 | `theorem Net.Quic.SendState.silent_behind_reset` | conformance, unit |
| FR9 | states and IDs, `theorem Net.Quic.SendState.terminal_stays` | conformance, unit |
| FR9 | paths (RFC 9000, 8, 9, 14 and 17.4): `theorem Net.Quic.SizeSearch.wanted_le` | conformance, unit |
| FR9 | `theorem Net.Quic.StreamKind.nth_le` | conformance, unit |
| FR9 | `theorem Net.Quic.StreamKind.nth_of` | conformance, unit |
| FR9 | `theorem Net.Quic.StreamKind.of_nth` | conformance, unit |
| FR9 | the protection of packets (RFC 9001, 5 and 6): what is sealed opens, `theorem Net.Quic.unseal_seal` | conformance, unit |
| FR9 | versions and whole datagrams (RFC 9000, 12 and 17; RFC 9369; RFC 9368): `theorem Net.Quic.Version.plain_coded` | conformance, unit |
| FR9 | `theorem Net.Test.QuicDatagrams.answers_to_negotiation` | conformance, unit |
| FR9 | `theorem Net.Test.QuicDatagrams.reserved_versions` | conformance, unit |
| FR9 | `theorem Net.Test.QuicDatagrams.versions_of_the_handshake` | conformance, unit |
| FR9 | `theorem Net.Test.QuicPaths.limit_of_a_new_path` | conformance, unit |
| FR9 | `theorem Net.Test.QuicPaths.sizes_from_icmp` | conformance, unit |
| FR9 | `theorem Net.Test.QuicPaths.sizes_that_are_found` | conformance, unit |
| FR9 | `theorem Net.Test.QuicPaths.spin_bits` | conformance, unit |
| FR9 | `TODO quic_interop_client_cases` | conformance, unit |
| FR9 | `TODO suite net/qifs` | conformance, unit |
| FR9 | what two browsers do: with `xtask conformance net/examples` | conformance, unit |
| FR10 | `Net.Test.Alerts.alerts_before_a_version` | unit, conformance |
| FR10 | `Net.Test.Alerts.alerts_in_their_records` | unit, conformance |
| FR10 | `Net.Test.Alerts.alerts_of_a_newer_peer` | unit, conformance |
| FR10 | what an alert asks for, by its sentences: `Net.Test.Alerts.alerts_of_an_older_peer` | unit, conformance |
| FR10 | `Net.Test.Datagrams12.failures_end_a_connection` | unit, conformance |
| FR10 | `Net.Test.Datagrams12.records_are_thrown_away` | unit, conformance |
| FR10 | `Net.Test.Datagrams12.records_are_written_again` | unit, conformance |
| FR10 | records of DTLS 1.2: `Net.Test.Datagrams12.records_of_openssl` | unit, conformance |
| FR10 | `Net.Test.Datagrams12.windows` | unit, conformance |
| FR10 | `Net.Test.Datagrams12.writing_of_records` | unit, conformance |
| FR10 | `Net.Test.EncryptThenMac.connections_with_an_older_end` | unit, conformance |
| FR10 | `Net.Test.EncryptThenMac.hellos_about_the_mac` | unit, conformance |
| FR10 | `Net.Test.EncryptThenMac.lengths_with_the_mac_behind` | unit, conformance |
| FR10 | `Net.Test.EncryptThenMac.offers_about_the_mac` | unit, conformance |
| FR10 | `Net.Test.EncryptThenMac.other_handshakes_and_the_mac` | unit, conformance |
| FR10 | `Net.Test.EncryptThenMac.records_that_are_refused` | unit, conformance |
| FR10 | the MAC behind what is encrypted: `Net.Test.EncryptThenMac.records_with_the_mac_behind` | unit, conformance |
| FR10 | `Net.Test.EncryptThenMac.ways_of_the_mac` | unit, conformance |
| FR10 | `Net.Test.Grease.greased_again` | unit, conformance |
| FR10 | values that mean nothing: `Net.Test.Grease.greased_as_chromium` | unit, conformance |
| FR10 | `Net.Test.Grease.greased_offers` | unit, conformance |
| FR10 | `Net.Test.HttpFields.names_on_the_way` | unit, conformance |
| FR10 | `Net.Test.Tls12Rules.alerts_of_a_server` | unit, conformance |
| FR10 | `Net.Test.Tls12Rules.answers_that_nobody_follows` | unit, conformance |
| FR10 | `Net.Test.Tls12Rules.before_the_server_is_known` | unit, conformance |
| FR10 | `Net.Test.Tls12Rules.beginnings_that_nobody_makes` | unit, conformance |
| FR10 | `Net.Test.Tls12Rules.certificates_of_a_client` | unit, conformance |
| FR10 | `Net.Test.Tls12Rules.choices_about_a_server` | unit, conformance |
| FR10 | `Net.Test.Tls12Rules.client_hellos` | unit, conformance |
| FR10 | `Net.Test.Tls12Rules.ends_before_a_server_hello` | unit, conformance |
| FR10 | `Net.Test.Tls12Rules.ends_of_a_handshake` | unit, conformance |
| FR10 | `Net.Test.Tls12Rules.examples_of_the_language` | unit, conformance |
| FR10 | `Net.Test.Tls12Rules.exchanges_over_fields` | unit, conformance |
| FR10 | `Net.Test.Tls12Rules.false_starts` | unit, conformance |
| FR10 | `Net.Test.Tls12Rules.keys_for_suites` | unit, conformance |
| FR10 | `Net.Test.Tls12Rules.keys_from_the_block` | unit, conformance |
| FR10 | `Net.Test.Tls12Rules.limits_of_records` | unit, conformance |
| FR10 | `Net.Test.Tls12Rules.lists_for_early_data` | unit, conformance |
| FR10 | `Net.Test.Tls12Rules.longest_records` | unit, conformance |
| FR10 | `Net.Test.Tls12Rules.names_of_servers` | unit, conformance |
| FR10 | `Net.Test.Tls12Rules.order_of_messages` | unit, conformance |
| FR10 | `Net.Test.Tls12Rules.other_handshakes` | unit, conformance |
| FR10 | `Net.Test.Tls12Rules.paddings` | unit, conformance |
| FR10 | `Net.Test.Tls12Rules.parameters_of_a_digest` | unit, conformance |
| FR10 | `Net.Test.Tls12Rules.points_and_groups` | unit, conformance |
| FR10 | TLS 1.2, rule by rule: `Net.Test.Tls12Rules.pseudorandom_functions` | unit, conformance |
| FR10 | `Net.Test.Tls12Rules.records_come_back` | unit, conformance |
| FR10 | `Net.Test.Tls12Rules.secrets_under_a_key` | unit, conformance |
| FR10 | `Net.Test.Tls12Rules.server_hellos` | unit, conformance |
| FR10 | `Net.Test.Tls12Rules.sessions_that_go_on` | unit, conformance |
| FR10 | `Net.Test.Tls12Rules.shares_of_a_server` | unit, conformance |
| FR10 | `Net.Test.Tls12Rules.suites_by_their_names` | unit, conformance |
| FR10 | `Net.Test.Tls12Rules.suites_of_other_texts` | unit, conformance |
| FR10 | `Net.Test.Tls12Rules.warnings_are_counted` | unit, conformance |
| FR10 | `Net.Test.Tls12Rules.what_stands_in_a_record` | unit, conformance |
| FR10 | `Net.Test.Tls12Rules.whole_connections` | unit, conformance |
| FR10 | `Net.Test.Tls12Server.answers_to_a_client` | unit, conformance |
| FR10 | `Net.Test.Tls12Server.bindings_at_a_server` | unit, conformance |
| FR10 | `Net.Test.Tls12Server.certificates_of_an_older_client` | unit, conformance |
| FR10 | `Net.Test.Tls12Server.ends_of_a_server` | unit, conformance |
| FR10 | `Net.Test.Tls12Server.fragments_at_once` | unit, conformance |
| FR10 | `Net.Test.Tls12Server.older_secrets_at_a_server` | unit, conformance |
| FR10 | `Net.Test.Tls12Server.orders_that_contradict` | unit, conformance |
| FR10 | `Net.Test.Tls12Server.other_handshakes_at_a_server` | unit, conformance |
| FR10 | what it refuses, rule by rule: `Net.Test.Tls12Server.parameters_of_an_older_client` | unit, conformance |
| FR10 | `Net.Test.Tls12Server.primes_for_a_key` | unit, conformance |
| FR10 | `Net.Test.Tls12Server.records_of_an_older_server` | unit, conformance |
| FR10 | `Net.Test.Tls12Server.requests_of_an_older_server` | unit, conformance |
| FR10 | `Net.Test.Tls12Server.secrets_that_are_wrong` | unit, conformance |
| FR10 | `Net.Test.Tls12Server.servers_that_nobody_may_run` | unit, conformance |
| FR10 | `Net.Test.Tls12Server.sessions_of_a_server` | unit, conformance |
| FR10 | `Net.Test.Tls12Server.shares_of_an_older_client` | unit, conformance |
| FR10 | `Net.Test.Tls12Server.suites_that_are_preferred` | unit, conformance |
| FR10 | `Net.Test.Tls12Server.suites_with_all_that_belongs_to_them` | unit, conformance |
| FR10 | `Net.Test.Tls12Server.tickets_of_a_server` | unit, conformance |
| FR10 | `Net.Test.Tls12Server.versions_of_a_server` | unit, conformance |
| FR10 | its server, with the client: `Net.Test.Tls12Server.whole_connections` | unit, conformance |
| FR10 | what BCP 195 says of an offer, and which of it browsers do not do: `Net.Test.TlsAdvice.advice_and_browsers` | unit, conformance |
| FR10 | `Net.Test.TlsClient.connections_of_rfc8448` | unit, conformance |
| FR10 | `Net.Test.TlsClient.contexts_of_requests` | unit, conformance |
| FR10 | `Net.Test.TlsClient.ends_of_early_data` | unit, conformance |
| FR10 | what a server may not do: `Net.Test.TlsClient.faults_of_a_server` | unit, conformance |
| FR10 | `Net.Test.TlsClient.second_client_hellos` | unit, conformance |
| FR10 | `Net.Test.TlsClient.types_of_certificates` | unit, conformance |
| FR10 | `Net.Test.TlsClient.values_of_extensions` | unit, conformance |
| FR10 | `Net.Test.TlsRules.alerts_before_a_server_hello` | unit, conformance |
| FR10 | `Net.Test.TlsRules.certificates_for_a_request` | unit, conformance |
| FR10 | `Net.Test.TlsRules.compressed_certificates` | unit, conformance |
| FR10 | `Net.Test.TlsRules.exporters` | unit, conformance |
| FR10 | `Net.Test.TlsRules.first_flights` | unit, conformance |
| FR10 | `Net.Test.TlsRules.key_updates` | unit, conformance |
| FR10 | `Net.Test.TlsRules.limits_by_extensions` | unit, conformance |
| FR10 | `Net.Test.TlsRules.limits_of_keys` | unit, conformance |
| FR10 | `Net.Test.TlsRules.limits_of_records` | unit, conformance |
| FR10 | `Net.Test.TlsRules.messages_behind_a_handshake` | unit, conformance |
| FR10 | rule by rule: `Net.Test.TlsRules.offers` | unit, conformance |
| FR10 | `Net.Test.TlsRules.padding_of_records` | unit, conformance |
| FR10 | `Net.Test.TlsRules.parameters_of_pss_in_der` | unit, conformance |
| FR10 | `Net.Test.TlsRules.records_behind_a_handshake` | unit, conformance |
| FR10 | `Net.Test.TlsRules.secrets_of_groups` | unit, conformance |
| FR10 | `Net.Test.TlsRules.signatures_in_der` | unit, conformance |
| FR10 | `Net.Test.TlsRules.signatures_of_paths` | unit, conformance |
| FR10 | `Net.Test.TlsRules.sizes_and_limits_of_suites` | unit, conformance |
| FR10 | `Net.Test.TlsRules.tickets` | unit, conformance |
| FR10 | `Net.Test.TlsServer.certificates_of_a_client` | unit, conformance |
| FR10 | `Net.Test.TlsServer.certificates_of_a_server` | unit, conformance |
| FR10 | `Net.Test.TlsServer.early_data_at_a_server` | unit, conformance |
| FR10 | `Net.Test.TlsServer.ends_of_keys_at_a_server` | unit, conformance |
| FR10 | `Net.Test.TlsServer.extensions_from_outside` | unit, conformance |
| FR10 | `Net.Test.TlsServer.extensions_of_a_client` | unit, conformance |
| FR10 | `Net.Test.TlsServer.keys_of_a_client` | unit, conformance |
| FR10 | what it refuses, rule by rule: `Net.Test.TlsServer.parameters_of_a_client` | unit, conformance |
| FR10 | `Net.Test.TlsServer.parameters_of_quic_over_tcp` | unit, conformance |
| FR10 | `Net.Test.TlsServer.requests_behind_the_handshake` | unit, conformance |
| FR10 | `Net.Test.TlsServer.second_hellos_of_a_client` | unit, conformance |
| FR10 | `Net.Test.TlsServer.server_hello_in_pieces` | unit, conformance |
| FR10 | `Net.Test.TlsServer.server_without_state` | unit, conformance |
| FR10 | `Net.Test.TlsServer.shares_of_a_client` | unit, conformance |
| FR10 | `Net.Test.TlsServer.tickets_by_the_clock` | unit, conformance |
| FR10 | `Net.Test.TlsServer.tickets_of_a_server` | unit, conformance |
| FR10 | with the client: `Net.Test.TlsServer.whole_connections` | unit, conformance |
| FR10 | its server, in the same five connections: `Net.Test.TlsServerTraces.key_of_rfc8448` | unit, conformance |
| FR10 | `Net.Test.TlsServerTraces.old_request_of_rfc8448` | unit, conformance |
| FR10 | `Net.Test.TlsServerTraces.server_in_rfc8448` | unit, conformance |
| FR10 | `Net.Test.TlsTraces.records_of_rfc8448` | unit, conformance |
| FR10 | the five connections of RFC 8448, byte for byte: `Net.Test.TlsTraces.steps_of_rfc8448` | unit, conformance |
| FR10 | `pairs_of_bytes_are_numbers` (the codes of cipher suites) | unit, conformance |
| FR10 | `theorem Net.Dtls.Window.never_twice` | unit, conformance |
| FR10 | `theorem Net.Tls.decryptBlinded_eq` | unit, conformance |
| FR10 | `theorem Net.Tls.isGrease_grease` | unit, conformance |
| FR10 | `theorem Net.Tls12.Direction.unsealFirst_protectFirst` | unit, conformance |
| FR10 | `theorem Net.Tls12.opens_what_it_sealed` | unit, conformance |
| FR10 | `TODO suite net/bogo` | unit, conformance |
| FR10 | `TODO suite net/tls-anvil` | unit, conformance |
| FR10 | `values_of_a_trace_have_their_size` | unit, conformance |
| FR10 | against OpenSSL: `xtask differential net/openssl` | unit, conformance |
| FR11 | `TODO suite crypto/x509` (its `limbo` and `pkits` slices); `TODO certificate_errors_are_blocked_effects` | conformance, unit |
| FR12 | where a service is (RFC 2782): `Net.Test.Dns.names_of_domains`, `Net.Test.Dns.servers_of_rfc2782`, `Net.Test.Dns.weights_of_rfc2782`, `Net.Test.Dns.records_of_a_name`, `Net.Run.DnsTest.answers_about_names`, `theorem Net.Dns.Srv.ordered_perm`, `theorem Net.Dns.Srv.ordered_sorted`; `TODO happy_eyeballs_cases`; `TODO svcb_rfc9460_appendix_d` | unit, proof |
| FR13 | `Net.Test.Cookies.attributes_of_cookies` | unit |
| FR13 | `Net.Test.Cookies.canonical_hosts` | unit |
| FR13 | `Net.Test.Cookies.cookies_that_expired` | unit |
| FR13 | `Net.Test.Cookies.cookies_that_replace_others` | unit |
| FR13 | `Net.Test.Cookies.dates_of_cookies` | unit |
| FR13 | `Net.Test.Cookies.hosts_of_cookies` | unit |
| FR13 | `Net.Test.Cookies.names_and_values` | unit |
| FR13 | `Net.Test.Cookies.order_of_cookies` | unit |
| FR13 | `Net.Test.Cookies.paths_of_cookies` | unit |
| FR13 | what somebody has set: `Net.Test.Cookies.policies_of_cookies` | unit |
| FR13 | `Net.Test.Cookies.prefixes_of_cookies` | unit |
| FR13 | its limits: `Net.Test.Cookies.room_for_cookies` | unit |
| FR13 | documents in others, and workers: `Net.Test.Cookies.sites_for_cookies` | unit |
| FR13 | requests of other sites: `Net.Test.Cookies.sites_of_requests` | unit |
| FR13 | `theorem Net.Cookies.secure_cookies_never_cleartext` | proof |
| FR13 | `theorem Net.Cookies.strict_cookies_same_site` | proof |
| FR13 | `TODO suite wpt/cookies` | conformance |
| FR13 | what three browsers do: with `xtask conformance net/examples` | conformance |
| FR14 | over HTTP/3: `Net.Test.Http3.web_sockets_of_http3` | unit |
| FR14 | its addresses: `Net.Test.WebSocket.addresses_of_rfc6455` | unit |
| FR14 | `Net.Test.WebSocket.answers_of_rfc6455` | unit |
| FR14 | permessage-deflate: `Net.Test.WebSocket.compressed_messages_of_rfc7692` | unit |
| FR14 | `Net.Test.WebSocket.connection_of_rfc6455` | unit |
| FR14 | close codes and the closing handshake: `Net.Test.WebSocket.ends_of_rfc6455` | unit |
| FR14 | `Net.Test.WebSocket.extensions_of_rfc6455` | unit |
| FR14 | the frames that the text shows: `Net.Test.WebSocket.frames_of_rfc6455` | unit |
| FR14 | `Net.Test.WebSocket.handshake_of_rfc6455` | unit |
| FR14 | `Net.Test.WebSocket.lengths_of_frames` | unit |
| FR14 | `Net.Test.WebSocket.masks_of_rfc6455` | unit |
| FR14 | `Net.Test.WebSocket.messages_that_go_out` | unit |
| FR14 | `Net.Test.WebSocket.messages_that_go_out_compressed` | unit |
| FR14 | what a server may not say: `Net.Test.WebSocket.mistakes_of_rfc6455` | unit |
| FR14 | `Net.Test.WebSocket.offers_of_rfc6455` | unit |
| FR14 | over HTTP/2: `Net.Test.WebSocket.streams_of_rfc8441` | unit |
| FR14 | `Net.Test.WebSocket.waits_of_rfc6455` | unit |
| FR14 | proxies, and one connection at a time: `Net.Test.WebSocket.ways_of_rfc6455` | unit |
| FR14 | every frame of a client is masked: `theorem Net.WebSocket.client_frames_masked` | proof |
| FR14 | a frame is read as it was written: `theorem Net.WebSocket.read_write` | proof |
| FR14 | `TODO autobahn_client_cases` | conformance |
| FR14 | `TODO suite wpt/websockets` | conformance |
| FR14 | what three browsers do: with `xtask conformance net/examples` | conformance |
| FR15 | `TODO suite wpt/webtransport` | conformance |
| FR16 | `TODO suite wpt/webrtc` (transport tests); `TODO ice_dtls_sctp_cases` | conformance, unit |
| FR17 | `TODO pac_script_cases` | unit |
| FR18 | alternative services (RFC 7838) and the origins of a connection (RFC 8336): `Net.Test.Places.examples_of_rfc7838`, `Net.Test.Places.values_of_alternatives`, `Net.Test.Places.alternatives_that_are_kept`, `Net.Test.Places.ways_to_an_origin`, `Net.Test.Places.connections_to_a_service`, `Net.Test.Places.connections_for_a_request`, `Net.Test.Places.alternatives_of_a_frame`, `Net.Test.Places.origins_as_text`, `Net.Test.Places.origins_of_a_connection`, `Net.Test.Places.connections_for_an_origin`, `Net.Test.Places.frames_of_extensions`, `Net.Test.Places.extensions_in_node`, `Net.Test.Places.servers_of_extensions`, `Net.Run.PlacesTest.answers_about_services`, `Net.Run.PlacesTest.answers_about_origins`; `TODO suite wpt/fetch/compression-dictionary`; `TODO coalescing_cases` | conformance, unit |
| FR19 | what the clients of three browsers make of alerts and of a server that knows nothing of RFC 7366: `xtask differential net/chromium`, `xtask differential net/firefox`, `xtask differential net/webkit`, whose own test is `what_a_browser_does_otherwise_is_refused`; `TODO xtask differential chromium --net`, `TODO xtask differential firefox --net`, `TODO xtask differential webkit --net` (the rest of their profiles) | differential |
| FR20 | `review: phase 1 on main before phase 2; no invented bytes above a missing protocol` | review |
| FR21 | `a_line_that_is_not_whole_gets_its_end` | conformance, differential |
| FR21 | `heads_that_node_has_refused_already` | conformance, differential |
| FR21 | `known_differences_of_messages_are_only_these` | conformance, differential |
| FR21 | `numbers_of_variable_length` | conformance, differential |
| FR21 | `TODO xtask conformance wpt` (FR21's directories) | conformance, differential |
| FR21 | `TODO xtask differential chromium --net` | conformance, differential |
| FR21 | whose own tests are `unknown_events_of_messages_are_refused` | conformance, differential |
| FR21 | `wrong_connections_of_quic_are_refused` | conformance, differential |
| FR21 | `xtask differential net/http1` | conformance, differential |
| FR21 | `xtask differential net/http2` (HTTP in Node) | conformance, differential |
| FR21 | `xtask differential net/messages` | conformance, differential |
| FR21 | `xtask differential net/openssl` (a client and a server of TLS 1.2 and 1.3) | conformance, differential |
| FR21 | `xtask differential net/quic` (a client and a server of QUIC, each with OpenSSL's other end) | conformance, differential |
| FR22 | `xtask conformance net/profiles` (Node's client and server, each case here and in Node), `lines_of_http1`, `lines_of_requests`, `lines_of_messages`, `lines_of_http2`, `lines_of_tls`, `hellos_by_their_words`, `answers_of_servers`, `connections_that_go_back`, `servers_that_are_strange`, `what_node_does_is_for_the_comparison_alone`, `nobody_switches_on_what_goes_against_a_text`, `Net.Test.Http1.departures_of_node`, `Net.Test.Http1.leeway_stands_alone`, `Net.Test.Http2.departures_of_node`, `Net.Test.TlsRules.offers_that_nobody_may_make`; `TODO stack_rules_match_their_stacks` (the browsers) | conformance, unit |
| FR23 | `theorem Net.codecs_round_trip`, `theorem Net.wholes_round_trip`, `theorem Net.Hpack.readNumber_writeNumber`, `theorem Net.Hpack.Representation.read_write`, `theorem Net.Hpack.Encoder.run_pickAll`, `theorem Net.h2_states_respected`, `TODO theorem Net.quic_states_respected`, `theorem Net.flow_control_respected`, `theorem Net.Cookies.secure_cookies_never_cleartext`, `theorem Net.Cookies.strict_cookies_same_site`, `theorem Net.no_store_never_reused`; no byte of a request's content is a part of another one: `theorem Net.Http1.nothing_behind_unread`, `theorem Net.Http1.begins_behind_ends`, `theorem Net.Http1.content_is_content`, `theorem Net.Http1.chunk_is_content`; `theorem Net.WebSocket.client_frames_masked`, `TODO theorem Net.tls13_traces` | proof |

## Decision log

### DEC-1 — The protocols formalized

vjeux, Dec 28 2026, 11:47 Paris: "Please add all of them to the plan, even a ttf font rasterizer. I want to have the entire stack formalized in lean so we can check browsers against it". The protocols under Fetch are specified as state machines and wire formats, so the browser's side of them is exact. Coordinator's decision on the split, Dec 28 2026.

### DEC-2 — Servers stay choices

What a server sends is outside the browser, so it stays a choice, now possibly given as bytes. Proofs about a page still hold for every server the harness allows. Coordinator's decision, Dec 28 2026. Node has servers of its own, and what these ask of a library is no choice (DEC-16).

### DEC-3 — Exhaustive, every protocol a browser speaks

vjeux, Dec 28 2026, 13:08 Paris: "Please make sure that all the specs you are writing are complete and comprehensive. I don't want any shortcuts. Be exhaustive and take all the time you need." This spec now names every RFC and draft that a browser's network stack speaks, from each text's own table of contents: HTTP's semantics, caching and three versions with their header compression, QUIC with its extensions, TLS 1.3 (RFC 9846, which the crypto lane found replaced RFC 8446 in July 2026) and TLS 1.2 with the extensions browsers send, certificates in use, DNS with service bindings and Happy Eyeballs, cookies, WebSocket, WebTransport, WebRTC's transports, proxies with PAC scripts, compression dictionaries, early hints and alternative services; the conformance suites a client can run (h2spec, which tests servers, is replaced by suites with client cases); and what each stack pins, with WebKit's system libraries on Linux. Coordinator's decision, Dec 28 2026.

### DEC-4 — One way to write bytes, which brings its proofs

TLS's presentation language, QUIC's notation and the fields below a ruler of bits all say which values stand one after the other, how long each is, and which one decides what follows. So each of them becomes the same small library, `lean/Net/Wire/`: a `Codec` writes the values of a type and reads them, a `Whole` does it where something else says where the bytes end, and each piece they are put together from has the proofs that what is written is read back and that only what would be written is read. A message has its proofs as soon as its text is read, and nobody proves anything for one message (FR2, FR23's `codecs_round_trip`).

It follows that a value has one string of bytes. Where a text leaves a choice, as QUIC does with how many bytes a number has and HPACK with Huffman's code, the value says which one was made. Bytes that a stack reads though its text forbids them (FR22) are for a codec beside that of the text. The first of these is generated: where TLS gives a field one value for ever, `codec` has that value and no other, and `received` reads what others may have put there, since TLS lets a server be asked by clients that did. Proposed by the network lane, Dec 30 2026.

### DEC-5 — What several RFCs define together stands once

An RFC that adds to TLS states an enumeration or a variant of another one again, with its own elements in it: `HandshakeType`, `ExtensionType`, `Handshake`. The generator puts all of them together, names every RFC and section where one stands, and refuses two that contradict each other. The codes of all versions are in `Net.Tls`, because they are the same registries, and so is a structure that TLS 1.2 and TLS 1.3 define in the same words; what differs is in `Net.Tls12`, `Net.Tls13`, `Net.Dtls12` and `Net.Dtls13`. The names are those of the RFCs. What an RFC says of a structure in a sentence is put in with that sentence: that DTLS has the messages of TLS but for three changes, or that a signature can be one that TLS defines. What a text gets wrong is corrected as spec 010 FR7 asks, with a page and an entry in DIFFERENCES.md, but only where Lean would do something else otherwise. Where an appendix has a structure once more with another name in it, the section that defines it has the name, everything else of the copy has to be the same, and a line in Lean says which name differs. Where a type is misspelled and a sentence says what the field is, the sentence gives it. Such a place has a page all the same. Proposed by the network lane, Dec 30 2026; that these are no corrections is the coordinator's decision of that day.

### DEC-6 — RFC 8446, which RFC 9846 replaced, is left out

RFC 9846 is TLS 1.3 since July 2026, says of itself that it obsoletes RFC 8446, and has in its §1.2 what changed. So TLS 1.3 is read there, and nothing is taken from the older text. The RFCs that extend TLS 1.3 cite that one by its number and sections; what is meant is what RFC 9846 has in its place. Proposed by the network lane, Dec 30 2026.

### DEC-7 — What a packet of QUIC says of its own

QUIC's notation draws packets and frames, and says of itself that it is there "to summarize, not define" them (RFC 9000 1.3): which field has the length of another one, when an optional field is there, and what a bit means stands in sentences. So `net-gen` has a list of these sentences, `packets/sentences.txt`, each with what it says of a field in a few words that a program can read. Each is found in its text word for word, and quoted where Lean has the field. A field of which nobody says what is needed is refused. Most texts also have a list below a drawing that says what each field is, `Stream ID:  A variable-length integer …`; the first sentence of such an item stands beside its field (`packets/items.rs`), and what the item asks of somebody behind that waits for the Lean that does it.

In Lean a packet has what it says of its own. Two kinds of fields are not there: one that always has the same value, and one that follows from the others, as a flag that says whether a field is there, or a length with a fixed number of bits. A number of variable length is there even when the others give its value, because how many bytes it takes is the sender's choice; it has the shortest form when nobody says otherwise. Up to 32 bits a field is a number, one bit is a `Bool`, and more are bytes. All frames of a protocol are one type, `Frame`, and one of a type that nobody knows is read as its bytes in HTTP/2 and HTTP/3, and refused in QUIC, where nobody can say where it ends.

Some frames of QUIC go to the end of their packet, so only the last one can be such a frame: `lean/Net/Wire/Part.lean` has the values that are open at their end, with the same two proofs as every other codec. Proposed by the network lane, Dec 30 2026.

### DEC-8 — A grammar is a value, and one function reads by it

Fields of HTTP, addresses and the description of a session are defined by rules in ABNF. Each rule is a value of one small type in Lean, `Abnf`, with the name that its text gives it, and what it means is one relation, `Abnf.Gives`: which bytes are a text of the rule, and which other rules are found in them. One function, `Abnf.find`, finds them. It is proved that it finds something for exactly those bytes that the grammar gives (`find_isSome`), and nothing that it does not give (`find_gives`). So nobody writes a parser for a field, and nobody proves anything for one. Its sets of positions are the bits of a number, so that bytes of one kind take a few steps, however many they are.

What the notation leaves open is decided once:

- Where a grammar can read the same bytes in several ways, the first of several elements that has all the bytes is meant, and of elements one after the other each has as many as it can. RFC 3986 says so for itself (§3.2.2, §B).
- How deep a rule may stand in itself, as a comment in a comment, is a limit that whoever reads gives. One that does is found there with its name, like any other.
- A rule that is one byte of several, as `tchar` is, is a set of bytes and has no name: nothing is found by it, and whoever asks for its texts gets no answer instead of an empty list.
- A rule has to give something. The generator refuses one that needs itself in every alternative, and takes what is meant by words from another text than the one that says them.
- A list is another one for who writes it and for who reads it (RFC 9110 5.6.1), so a rule that has one takes a `Side`.
- A name that a text takes from another one is that rule itself. Where the text says so in words, `<host, see [URI], Section 3.2.2>`, its list of references says which text is meant, and that section has to have the rule. Where the other text was replaced, the rule of the new one is taken: RFC 9110, 9111 and 9112 for RFC 2616, 7230 and 7234, RFC 8187 for RFC 5987, RFC 8866 for RFC 4566.
- RFC 6455, RFC 4559 and RFC 6266 are written by the rules of RFC 2616, in which white space can stand between any two words and no rule says it. The generator writes it down, with RFC 9110's `OWS` beside a separator and `RWS` between two words, and refuses a rule in which it can't say where a word ends.
- A rule that a text has twice, in its section and in an appendix with all rules, has to give the same in both.
- A rule that a verified erratum corrects is read with it, and its comment names the erratum instead of showing the lines: they are the RFC Editor's then.

A frame of WebSocket is drawn by such rules too, whose values are bits (RFC 6455 5.2): it comes with the fields below a ruler of bits. Proposed by the network lane, Dec 30 2026.

### DEC-9 — What the texts of mail, tags and encodings have beside these rules is left out

Three texts are here for the rules that others take from them, and most of what they say is about something else:

- How a message of mail looks, with its dates and its fields (RFC 5322, 2, 3.3, 3.5, 3.6, 4.3, 4.5, A and B).
- The registry of language subtags, how it is kept, and how one gets into it (RFC 5646, 3, 5 and B).
- How an encoding is registered (RFC 2978, 2.1, 2.2, 2.4, 2.5, 2.6, 2.7, 3, 4 and 5).

Proposed by the network lane, Dec 30 2026.

### DEC-10 — What is drawn below a ruler of bits is read as a packet

SCTP, STUN, DNS and others draw their fields as boxes below the numbers of the bits. A bar stands at a bit, or the drawing is refused, so how many bits a field has is counted. Fields with numbers, `Gap Ack Block #1 Start` to `#N End`, are a group that is there several times, and a number that the drawing names itself, `= N` or `= 16 + 2 * N`, is held to it. What comes out is what QUIC's notation gives, and everything behind it is the same (DEC-7): the sentences, the types, the proofs.

The texts give their drawings no names, so `packets/drawings.txt` gives each one: a chunk of SCTP is called as its section is. A sentence is stronger than a drawing: where RFC 9260 §3.3.10.13 draws 17 bits and 15, and its §3.3.10 says 16 for both, it is 16. Where a drawing shows 32 bits for a field that its text calls a parameter, it is a parameter.

A length of SCTP counts itself and what is before it, so its field has the whole chunk in it and is not in Lean. Bytes that only fill up to a multiple of four are there, `Padded`, for who reads has to ignore what they are, and those behind the last parameter of a chunk can be missing (RFC 9260 §3.2). A chunk, a parameter or a cause of a type that nobody knows is its bytes. Proposed by the network lane, Dec 30 2026.

### DEC-11 — A client of HTTP is values and steps, and what its text leaves open is a field of a profile

What an RFC says of HTTP is a function of values: which bytes a request is, what the bytes of a response say, which stored response answers a request. A connection is a value too, and a step takes the bytes that came and gives the connection behind it, the frames to send and what whoever asked gets to know. Nothing waits, reads a clock or asks for a random number: the time is an argument, and so is every choice of a stack. Where a text says that one may do something, a field of `Reader`, `Choices`, `CacheRules` or `Behavior` says whether, and its value there is what the reference does; a browser's is for its profile (FR19, FR22).

So a sentence with "MAY" or "SHOULD" that is said to the client itself asks for such a field, and has no mark that it says what others may consider. The same holds for what is said to a server where a browser is one: a page that answers a call can be the server of DTLS, and an agent of ICE answers the STUN requests of its peer. What is said to a server in front of many clients stays a choice of that server.

An encoder of HPACK can write a field in several ways. The client gives the ways that it picked, and the connection holds them to the fields: what they decode to has to be what was asked for, so a profile can write what its browser writes and nothing else gets out.

The names of a text's tables, codes and fields come from the text itself (`net-gen`, `registries`), and so does what it shows: header blocks step by step, messages and fields. Proposed by the network lane, Dec 30 2026.

### DEC-12 — A client of TLS 1.3 is one machine for records, QUIC and datagrams

RFC 9846 is written for a client: `Client` takes whole handshake messages and gives messages, secrets and what whoever asked gets to know, and `Connection` puts records around it. QUIC (RFC 9001) and DTLS 1.3 (RFC 9147) carry the same messages in other ways, so what they change is a field of the offer, `Carrier`: the label of the key schedule, the numbers of the versions, `EndOfEarlyData` and the compatibility mode. Random bytes, the time and the ages of tickets are arguments, as for HTTP (DEC-11).

- **Certificates are somebody else's.** The machine gives away the server's certificates and waits for what is said of them: a key, or what is wrong, which has its alert. A request for a client's certificate is answered with one that was picked, and `Candidate.isFor` says which fit. Meanwhile what comes is kept, so asking a user holds nothing up but this connection.
- **What a server does** was a choice (DEC-2) until Node's servers counted (DEC-16): which parameters it picks, what it does with early data, how it keeps out replays, and the alerts that only a server sends.
- **Which algorithms:** the suites with AES-GCM and ChaCha20-Poly1305, not those with CCM, which no browser has; the curves of NIST, X25519, X448, the groups of RFC 7919, whose numbers are read from its text, and the hybrids with ML-KEM of RFC 10024; RSA, ECDSA, Ed25519 and ML-DSA. An offer that names another one is not valid, for a client has to support what it advertises.
- **RFC 8448 is the measure.** The generator reads its five connections with all their values, and the client has to send the records that it prints.

Proposed by the network lane, Dec 30 2026.

### DEC-13 — TLS 1.2 begins where a server answers with it

One ClientHello offers both versions, so the machine of DEC-12 sends it, and `Net.Tls.Connection` goes on as the one of TLS 1.2 when the ServerHello says so. What came behind that ServerHello goes along. Older versions end the connection with `protocol_version`: BCP 195 says so (RFC 8996), and no browser goes below 1.2.

- **The suites** are those that a browser or Node offers without being asked: RSA, DHE and ECDHE with RSA keys, and ECDHE with ECDSA keys, each with AES-CBC, AES-GCM or ChaCha20-Poly1305. Browsers have none with DHE, so those are for Node's list. What Node has beside them (CCM, Camellia, ARIA, keys that are shared before, and no key at all) has its RFCs, and is to be written from them (spec 021 DEC-12). DSA is not: RFC 9846, 4.3.3 forbids it in TLS 1.2 too.
- **Weak keys end the handshake.** A prime below 2,048 bits is refused with `insufficient_security`, and a share outside of its group with `handshake_failure`.
- **The extended master secret** (RFC 7627) decides more than the secret: a session without it is not offered again, and a connection without it has no exporter and no other handshake. An echoed session ID that was not offered is refused with `illegal_parameter`.
- **In CBC mode the MAC goes behind what is encrypted** (RFC 7366) where both ends know that, and a client here asks for it. RFC 9325, 4.2 wants no such suite without it. Chromium 159 and Firefox 162 offer such suites and don't ask, nor does WebKit's build for Linux, whose TLS is that of the system: GnuTLS 3.8.3 of Ubuntu 24.04 in every run, pinned as `ubuntu-tls`. OpenSSL asks and goes on without it. Since all of them take such a suite, this one does too, at both ends (`DIFFERENCES.md`), and `takesMacFirst` holds an end to the text. Once the newer way was agreed on, the connection keeps it through all its handshakes.
- **Another handshake** is a field of the offer, and off as in browsers: a HelloRequest gets the warning `no_renegotiation`. Where it is on, the server has to bind it to the first one (RFC 5746).
- **What the client itself may do** is a field too: which key exchanges it trusts for data before the server's Finished (`EarlyRules`, which are RFC 7918's own lists if nobody says more), whether another certificate may come in another handshake, whether a ticket goes out with an ID beside it, and whether a limit for records may be longer than any record. OpenSSL's server answers in both ways, and `differential net/openssl` asks it in both.
- **Keys are spent** at 2^24.5 records with AES-GCM, as RFC 9846 has it for version 1.3, since RFC 9325 asks for the same limit; and the reserved alerts are never sent.
- **Values that mean nothing** (RFC 8701) are a list of places in the offer, each with a random byte. A value goes only into an extension that is sent without it too, for a server refuses a list with nothing else in it. With Chromium's places the offer gives Chromium's ClientHello, extension by extension.
- **DTLS 1.2 has its records here**, since four of these texts say something of them: `Net.Dtls12` takes a datagram apart, throws away what is wrong without a word, and ends the connection when a key has met as many forged records as it bears. Its handshake comes with DTLS 1.3.
- **OpenSSL is the measure**, for no text shows a whole connection: `differential net/openssl` makes connections of both versions that nobody chose, with its server and next to its own client, and changes bits on their way.

Proposed by the network lane, Dec 30 2026.

### DEC-14 — What the texts have that nothing here reaches

A section is left out when no browser does what it says, Node does not either, and no text that counts asks for it. `subprojects/net/spec-data/scope.txt` has each such section with its reason. By technology these are:

- **TLS:** `client_certificate_url`, `trusted_ca_keys` and `truncated_hmac` (RFC 6066, 5 to 7), and version 2 of certificate transparency but for what the table of TLS 1.3 names (RFC 9162). SSL 3.0, RC4 and certificates with Diffie-Hellman keys are refused by the pinned Node. What only Node does counts (DEC-13).
- **Names of servers:** identifiers by SRV records and by URIs (RFC 9525, 6.2 and 6.5).
- **Names and addresses:** which address one sends from, for the operating system picks it (RFC 6724, 4, 5 and 7).
- **HTTP:** message signatures by anything but Ed25519, which is all that Chromium takes (RFC 9421, 3.3); links in HTML and Atom by RFC 8288, A, since HTML has its own; and bearer tokens (RFC 6750), a field that a page or a program writes itself.
- **Mail:** all of RFC 2046 and 2183 but what form data and MHTML take from them, and what DEC-9 has.
- **Ways through the network:** ICE lite (RFC 8445, 5.2, 6.2, 8.2 and A; RFC 8839, 4.4.1.3), candidates by UPnP and by tunnels (RFC 6544), and the STUN of 2003 (RFC 8489, 11).
- **SCTP:** its interfaces for programs in C, addresses that change (RFC 5061), and authenticated chunks (RFC 4895), which none of three browsers sends.
- **SRTP and RTP:** AES in f8 mode (RFC 3711, 4.1.2, 9.5.2 and B.1), MIKEY (RFC 7714, 15) and multicast (RFC 5761, 5.2, 5.3 and 6).
- **Descriptions of a session:** programmes of broadcasts and conferences (RFC 8866), calls by SIP (RFC 9143, 7.6; RFC 8839, 7 and 8; RFC 8842, 8), and TLS, SCTP and other connections over TCP (RFC 8122, 4; RFC 8841, 8 and 9.5; RFC 8842, 7; RFC 4145, 3 and 5 to 8).

What only a server, an intermediary or a person does is left out too, and named there, but for the servers that Node has (DEC-16). Proposed by the network lane; the coordinator has read the lines, Dec 30 2026.
### DEC-15 — Node goes by the texts, and what the pinned one does otherwise is written down

In the night to Dec 31 2026 HTTP got a profile for Node: every place where a comparison with the pinned one had found something else, 41 of them, was a field that could be switched on, so that our Node would do what Node does. vjeux, Dec 31 2026, 10:02 Paris: "I specifically asked you to implement things by the spec. We should be using the spec and write down the differences with node's implementation". So our Node has none of it switched on (spec 021 DEC-12), and each of these places was asked two questions, for which some became two. With what the comparison has found since, they are 47:

- **Does a text say what to do?** A SHOULD counts too, since the pinned one gives no reason for leaving it. Then `Net` does that, and what Node does instead has an entry in Node's section of `DIFFERENCES.md`: 20 of them.
- **Does it leave that open, or say nothing?** Then it is a choice, with a row in `docs/open-points.md` that says what Node does and what the reference does. It is a field of `Reader`, `Choices` or `Offer` (DEC-11), or of `Net.Http1.Leeway` or `Net.Http2.Leeway`, and any program can have it by itself, one of Node's or not. That a connection can end at any time (RFC 9112, 9.5), that an error of a stream can be one of the connection, and that a general error code can stand for a special one (RFC 9113, 5.4) leaves more open than a first look says.

Each has a case in `tests/profiles/`, a line of text that a person can read: what a server sends, and what the reference and Node give for it. `cargo xtask conformance net/profiles` asks Node itself each time, so that no line outlives a version in which it was true.

- **What goes against a text stays apart**, in `Net.Http1.Departures` and `Net.Http2.Departures`. A profile of a browser has such fields, for it does what its browser does (spec 002 FR1). For Node they are there for the comparison alone: with all of them switched on, `Net.Node` has to do what the pinned Node does in every case that a search makes, and so a difference that nobody knows yet shows. Nothing but the comparison and the tests imports it, which `cargo xtask deps` holds.
- **What Node's own JavaScript does** runs as it is (spec 021 DEC-6), so a program in Node still sees it: that a response is told to have at most 1,000 fields, or that a connection is kept for another request.
- **Some of it has no field at all.** That the beginning of another response is thrown away was only a field for the comparison, and is a case that it knows. TLS 1.0, TLS 1.1 and suites that encrypt nothing would be Lean for what RFC 8996 and RFC 9325 forbid: nobody can offer them, and who asks is told why.
- **The machine of HTTP/2 does not know them.** `Net.Http2.Stack` stands in front of it, looks at each frame first, and lets it have what the stack has nothing to say about. In HTTP/1.1 they are arguments of what reads a head, a body and a connection, for a parser has no frames to look at.
- **How the network cuts the bytes is no difference.** nghttp2 reads all that is there before it sends anything, so what it does behind a mistake depends on that. The comparison gives it each frame alone.

Decided by vjeux, Dec 31 2026; what is a choice and what is not was sorted by the network lane.

### DEC-16 — What Node's servers ask of a library counts

A browser has no server, so what the texts say to one was left out. Node has servers of HTTP/1.1, HTTP/2 and TLS, and with spec 021 DEC-12 they come from here and not from llhttp, nghttp2 and OpenSSL. So the sentences that say what a server has to do count, where Node asks it of a library:

- **TLS:** all of them in RFC 5246, 5077, 5288, 5746, 6066, 7301, 7627, 8422, 8701, 8996 and 9846, and with them what only Node's TLS does: servers without a key. DSA isn't written, in any version: RFC 9846, 4.3.3 has nobody offer or negotiate it, and `DIFFERENCES.md` says what Node does (Jan 2 2027). Not the advice of RFC 9325 for whoever runs a server.
- **HTTP:** how a request is read, what makes it faulty, and how a session of HTTP/2 is kept (RFC 9112, 9113, 8441, 7838). What Node's JavaScript does by itself runs as it is, so it asks nothing of this library: which answer goes out for a request without `Host`, for one that is too long or too late, and the fields `Date`, `Connection` and `Content-Length`. What the program behind a server decides (conditions, ranges, what is negotiated: most of what RFC 9110 says to servers) is that program's.

The Lean is more than these sentences, for what binds both ends is written for a client only, and a server has to do it too. Servers of DTLS, QUIC and HTTP/3 stay out: the pinned Node has none (`process.features.quic` and `dtls` are false). A browser is the server of DTLS for WebRTC, and what the texts say to it there has counted before. By the network lane, from spec 021 DEC-12, Dec 31 2026.

### DEC-17 — A target has the characters of the URL Standard that browsers send

What stands in a request has the grammar of RFC 3986 (RFC 9112 §3.2, RFC 9113 §8.3.1). But the addresses of a browser and of a program in Node are those of the URL Standard, which means to align RFC 3986 with what is there and to obsolete it, and which keeps a few characters that RFC 3986 does not have. The two contradict each other, so what is live counts (`DIFFERENCES.md`, "Network protocols"). The characters that Chromium, Firefox and WebKit all send as they are are sent and taken, in HTTP/1.1 and in HTTP/2: `[` and `]` in a path and a query, `|`, `\`, `^`, `` ` ``, `{` and `}` in a query, and in both a `%` that begins no escape. Before that `Net` refused to send a request for such an address, `http://a/?b[]=c` among them. All others are refused, as the RFCs have it: also `|` in a path, which Chromium writes as `%7C`, and `"`, `` ` ``, `{` and `}` in a host, to which Chromium and Firefox send nothing. The network lane found it by comparing a server of `Net` with Node's. Coordinator's decision from vjeux's word of Dec 28 2026, Dec 31 2026.

### DEC-18 — A server of TLS 1.3 is handed what it has for each ClientHello

Node's server comes from here (DEC-16), so `Server` does for a server what `Client` does for a client (DEC-12), and both write and read their records by one `Channel`.

- **It reads first and asks then.** `Service` has what never changes: suites, groups, and what the text leaves to it. A ClientHello that keeps the rules is given away as a `Greeting`, and the handshake goes on with a `Stock`, which somebody made for it: the certificates for that name, the protocols, the keys that it knows, and whether it asks for a certificate. So a program may look for these as long as it likes, as Node's `SNICallback` does.
- **Where several parameters fail**, the first of suite, key, protocol, certificate and group says the alert. No text has an order, and OpenSSL has this one.
- **Tickets are names of keys in a database**, which the text allows beside a ticket that carries its own state (RFC 9846, 4.7.1). Each can be used once (8.1), and early data are taken once more only if neither the key's binder nor the time of the ClientHello says that they came before (8.2, 8.3). The database, the clock and the keys of cookies are handed in, for a server can be several machines.
- **What goes out** is that of RFC 8448 byte for byte in its five connections; the salt of each signature is taken out of the signature that the text prints.
- **Node is the measure for the rest:** `differential net/openssl` has Node's client speak with this server and with Node's own one, and both have to end in the same way.

Proposed by the network lane, Jan 1 2027.

### DEC-19 — One server has both versions, and goes by the newer texts

`Net.Tls.ServerConnection` begins as the server of TLS 1.3 and goes on as that of TLS 1.2 when the ClientHello asks for that, as the client does (DEC-13). The records and what ends a connection are one `Channel` for both ends of TLS 1.2, as for TLS 1.3.

- **A suite, its certificate, its scheme and its group are chosen together.** In TLS 1.2 a suite says what kind of key signs, so "the server MUST check any candidate cipher suites against the "signature_algorithms" extension before selecting them" (RFC 5246, 7.4.3), and the curves and fields of the client count as much (RFC 8422, 5.1; RFC 7919, 4). OpenSSL chooses a suite and looks then, which is the largest part of what Node does otherwise (`DIFFERENCES.md`).
- **Tickets are as RFC 5077 recommends them.** TLS 1.3 has names of keys in a database, and TLS 1.2 a ticket that carries its own state: AES in CBC mode and a MAC, whose keys change. What belongs to the session beside the structure of that text stands behind it. Sessions by their IDs are there too, for whoever gives no tickets.
- **What a later text has made better is the default:** no signature with SHA-1 (RFC 9325, 4.5), so that a client without `signature_algorithms` gets a suite only where no signature is needed; no session of the older master secret goes on (RFC 7627, 5.3); another handshake only where the stack lets a client begin one, and where something binds it to the first (RFC 5746, 4.4). Each has a field.
- **An RSA key decrypts under a random number**, "RSA blinding" (RFC 5246, 7.4.7.1), which is proved to change nothing; and whatever is wrong with the secret, the handshake ends at the client's Finished and not before.
- **No greeting of SSL 2.0.** A server MAY take one, and Node's reads it and has no suite for it then.

Proposed by the network lane, Jan 1 2027.

### DEC-20 — QUIC is put together from machines that do not know each other

A connection of QUIC is many things at once, which share little. So each is a machine of its own, and the connection only hands on what one of them gives:

- **Streams know no packets.** `Net.Quic.Streams` takes and gives frames. Of each frame that goes out it says what has to be known of it (`Carried`), and whoever sends packets gives that back when the packet is acknowledged or lost. What is sent again is decided by the state at that time and not by the old frame (RFC 9000, 13.3).
- **Both roles are one machine**, for they differ in who opens which streams. Only a client counts, for the pinned Node has no QUIC (DEC-16), but a server of our own is the other end in tests, and it costs a field.
- **Nothing is kept of a closed stream** but that it was there. A frame that comes late for one is passed over, which the text allows (RFC 9000, 4.5); so a connection with many requests does not grow.
- **The reassembly of bytes is proved**, and that of the handshake is the same one: whoever reads gets what was written, in its order and each byte once, whatever the network does.
- **A connection has no clock, no socket and no random bytes.** It is asked for the next datagram until there is none, and says when it wants to be asked again. Times are microseconds, and a path is a number that whoever has the sockets knows, so what a connection does can be seen byte for byte again (FR3).
- **The handshake is the client and the server of TLS 1.3 that records have** (DEC-12), with their messages in CRYPTO frames. What differs is a field of the offer, and what somebody has to say of certificates is asked as an event.
- **A version is data**: its number, how the types of its packets are written, and what its keys are made of. So version 2 is no second machine, and a third one of this kind would be a few lines.
- **Nobody can end a connection with a datagram that he made up**: what does not open is passed over, and so is an Initial packet with a mistake, which everybody on the way could have written. What opened with the keys of the handshake ends the connection, as the text says.
- **OpenSSL is the measure here too**: `differential net/quic` makes connections that nobody chose, with our client and its server and the other way round, and what stands between them loses datagrams, doubles them, holds them back and changes bits. Both ends have to come to the same, and nothing that the network does may end a connection. Where OpenSSL departs from the texts, [disagreements.md](../../../../docs/disagreements.md) says so, and the comparison goes around it.

Proposed by the network lane, Jan 1 2027.
