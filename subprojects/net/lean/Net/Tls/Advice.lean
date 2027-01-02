import Net.Gen.Registries.Tls
import Net.Gen.Tls.Tls12
import Net.Gen.Tls.Tls13
import Net.Tls.Grease

/-!
# What BCP 195 asks of a client, and RFC 7919 of one that offers finite fields

BCP 195 is the general advice on TLS that other texts point to, as RFC 9113, 9.2 does for HTTP/2. It is two RFCs: RFC 8996 takes
versions 1.0 and 1.1 out of use, and RFC 9325 says which versions, cipher suites, groups, signatures and extensions to use. All of
that shows in a ClientHello, so here is what one does against it. A browser departs from some of what one only "SHOULD" do, and
its profile says so.

The rest of the advice is about what does not show there: the names of the server and of its protocols, which RFC 9113 asks for
itself (`Net.Http2.serverName?`), what a server picks (`Net.Http2.Secured` has the sizes of its keys), certificates, tickets, and
what the client does with the answer.
-/

namespace Net.Tls

/-- A piece of advice to which a ClientHello can keep or not. -/
inductive Advice where
  /-- "Implementations MUST NOT negotiate TLS version 1.0" (RFC 9325, 3.1.1), nor any other below 1.2, nor "DTLS version 1.0" (RFC
  9325, 3.1.2): "clients MUST NOT send a ClientHello with ClientHello.client_version set to {03,01}" (RFC 8996, 4), nor to {03,02}
  (RFC 8996, 5). -/
  | oldVersion
  /-- "Implementations SHOULD support TLS 1.3" (RFC 9325, 3.1.1), and the same of DTLS (RFC 9325, 3.1.2). -/
  | withoutNew
  /-- "Implementations MUST support TLS 1.2" (RFC 9325, 3.1.1), and the same of DTLS (RFC 9325, 3.1.2). -/
  | withoutOld
  /-- Who has version 1.3 "MUST prefer to negotiate TLS 1.3 over earlier versions of TLS" (RFC 9325, 3.1.1). -/
  | newestFirst
  /-- "[I]mplementations and deployments SHOULD NOT support TLS-level compression" (RFC 9325, 3.3). -/
  | compression
  /-- "TLS 1.2 clients MUST send renegotiation_info in the Client Hello" (RFC 9325, 3.5). The value among the cipher suites says the
  same (see RFC 5746, 3.3). -/
  | secureRenegotiation
  /-- "TLS 1.2 implementations MUST support the extended_master_secret extension" (RFC 9325, 3.5). -/
  | extendedSecret
  /-- "Implementations MUST NOT negotiate the cipher suites with NULL encryption", nor "RC4 cipher suites", nor "cipher suites
  offering less than 112 bits of security" (RFC 9325, 4.1). A connection of WebSocket has the same suites: "clients should use only Strong TLS algorithms"
  (RFC 6455, 10.6). [RFC 6455: 10.6/5] -/
  | weakSuite
  /-- "Implementations SHOULD NOT negotiate cipher suites that use algorithms offering less than 128 bits of security" (RFC 9325,
  4.1), which is Triple DES. -/
  | shortKey
  /-- "Implementations SHOULD NOT negotiate cipher suites based on RSA key transport", nor on "non-ephemeral (static) finite-field
  Diffie-Hellman (DH) key agreement", nor on that with elliptic curves (RFC 9325, 4.1). Those with `anon` have new keys each time
  (RFC 5246, F.1.1.1). -/
  | fixedKeys
  /-- "[A]n endpoint of the TLS communication is authenticated as the intended entity to communicate with" (RFC 9325, 5.1): that is
  what the advice is for, and suites with `anon` in their names do not do it. They "MUST NOT be used by TLS 1.2 implementations
  unless the application layer has specifically requested to allow anonymous key exchange" (RFC 5246, A.5), as no page does. -/
  | withoutAuthentication
  /-- "Implementations MUST support and prefer to negotiate cipher suites offering forward secrecy" (RFC 9325, 4.1). -/
  | forwardSecrecyFirst
  /-- "TLS 1.2 implementations SHOULD NOT negotiate cipher suites based on ephemeral finite-field Diffie-Hellman key agreement"
  (RFC 9325, 4.1). -/
  | finiteField
  /-- The four suites whose "implementation and deployment […] is RECOMMENDED" (RFC 9325, 4.2). -/
  | recommended
  /-- "A cipher suite that operates in CBC (cipher block chaining) mode […] SHOULD NOT be used unless the encrypt_then_mac extension
  [RFC7366] is also successfully negotiated" (RFC 9325, 4.2). -/
  | blockChaining
  /-- "Clients SHOULD include TLS_ECDHE_RSA_WITH_AES_128_GCM_SHA256 as the first proposal to any server" (RFC 9325, 4.2.1). -/
  | firstSuite
  /-- "Clients and servers SHOULD support the NIST P-256 (secp256r1) [RFC8422] and X25519 (x25519) [RFC7748] curves", and name them
  in the extension for that (RFC 9325, 4.2.1). -/
  | groups
  /-- "When using ECDSA signatures for authentication of TLS peers, it is RECOMMENDED that implementations use the NIST curve
  P-256" (RFC 9325, 4.2): so a client that takes signatures of ECDSA takes those with that curve and its hash. -/
  | signatureCurve
  /-- "Curves of less than 224 bits MUST NOT be used" (RFC 9325, 4.5). -/
  | shortCurve
  /-- "A client that offers a Supported Groups extension containing an FFDHE group SHOULD also include at least one FFDHE cipher
  suite in the ClientHello" (RFC 7919, 3). The suites of TLS 1.3 go with every group. -/
  | fieldWithoutSuite
  /-- "Clients SHOULD NOT present such a contradiction" (RFC 7919, 6.1), which is there when of finite fields and curves the one
  comes first among the suites and the other among the groups. Behind the first one "clients MAY interleave preferences between ECDHE and
  FFDHE groups" (RFC 7919, 6.1). -/
  | contradiction
  /-- "To minimize this sort of fingerprinting, clients SHOULD support all named groups at or above their minimum security
  threshold" (RFC 7919, 9.1): whoever offers a finite field offers the larger ones too. -/
  | largerFields
  /-- "[I]f the client sends an ec_point_formats extension, the ECPointFormatList MUST contain a single element, "uncompressed""
  (RFC 9325, 4.2.1). -/
  | pointFormats
  /-- "Clients MUST indicate to servers that they request SHA-256 by using the "Signature Algorithms" extension" (RFC 9325, 4.5),
  so what stands in the one for certificates does not count. -/
  | sha256
  /-- "SHA-1 or MD5 MUST NOT be used" (RFC 9325, 4.5). -/
  | oldHash
  /-- "Implementations MUST NOT use the Truncated HMAC Extension" (RFC 9325, 4.6). -/
  | truncatedMac
  /-- A suite that no text here has a name for, so that nobody can say whether it is one of those above. -/
  | unknownSuite (own : CipherSuite)
deriving DecidableEq, Repr

/-- Whether the text says "MUST" of it; of the others it says "SHOULD". -/
def Advice.isRequired : Advice → Bool
  | .withoutNew | .compression | .shortKey | .fixedKeys | .finiteField | .recommended | .blockChaining | .firstSuite | .groups
  | .signatureCurve | .fieldWithoutSuite | .contradiction | .largerFields | .unknownSuite _ => false
  | _ => true

/-- The versions 1.3 and 1.2 of a protocol by their numbers. "New transport protocols that integrate the TLS/DTLS handshake
protocol and/or record layer MUST use only TLS/DTLS 1.3 (for instance, QUIC [RFC9001] took this approach)" (RFC 9325, 3.1.1): for
these, `hasOld` is false. -/
structure Versions where
  new : Nat := 0x0304
  old : Nat := 0x0303
  hasOld : Bool := true

/-- Those of DTLS: "The supported_versions entries for DTLS 1.0 and DTLS 1.2 are 0xfeff and 0xfefd (to match the wire versions). The
value 0xfefc is used to indicate DTLS 1.3" (RFC 9147, 5.3). -/
def Versions.ofDatagrams : Versions := { new := 0xfefc, old := 0xfefd }

/-- What a ClientHello has that the advice is about, in TLS and DTLS alike. -/
structure Offered where
  version : Nat
  suites : List CipherSuite
  /-- The methods of compression, one byte each. -/
  compression : Bytes
  extensions : List Extension

/-- What an extension says, when it is there and can be read. -/
def Offered.read? {α : Type} (own : Offered) (type : ExtensionType) (codec : Codec α) : Option α := do
  let one ← own.extensions.find? (·.extension_type == type)
  (codec.parse one.extension_data).toOption

/-- The extension that RFC 9325, 4.2 wants beside suites in CBC mode (see RFC 7366, 2). OpenSSL has it in each
ClientHello that offers version 1.2 (`Net.Test.OpenSslMessages`). -/
def encryptThenMac : ExtensionType := .encrypt_then_mac

/-- The curves of less than 224 bits, by their numbers: those of 163 and 193 bits, and those of 160 and 192. They are the first and
the 15th to 19th of the 25 that RFC 4492 had, in whose order OpenSSL lists them, in
<https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/ssl/t1_lib.c>. RFC 8422, 5.1.1 deprecates them with all others up to 22. -/
def shortCurves : List NamedGroup := ([1, 2, 3, 4, 5, 15, 16, 17, 18, 19] : List Nat).map NamedGroup.mk

/-- What a ClientHello does against the advice, in the order of the text. What only version 1.2 has counts where that is
offered. -/
def Offered.departures (own : Offered) (all : Versions := {}) : List Advice :=
  let has (type : ExtensionType) : Bool := own.extensions.any (·.extension_type == type)
  -- Without the extension, the field says the newest version.
  let versions := match own.read? .supported_versions (Tls13.SupportedVersions.codec .client_hello) with
    | some (.client_hello versions) => versions.filter (!isGrease ·)
    | _ => if has .supported_versions then [] else [own.version]
  let hasOld := versions.contains all.old
  let suites := own.suites.filter (!isGrease ·.value)
  let words := suites.map fun suite => ((CipherSuite.names.lookup suite.value).getD "").splitOn "_"
  -- Only the names of version 1.2 say how keys are exchanged, right behind the first word: `TLS_ECDHE_RSA_WITH_…`.
  let olds := if hasOld then words.filter (·.contains "WITH") else []
  let isOneOf (exchanges words : List String) : Bool := words[1]?.any exchanges.contains
  let isSecret := isOneOf ["ECDHE", "DHE"]
  let hasAny (parts : List String) : Bool := olds.any fun words => parts.any words.contains
  let first := ["TLS", "ECDHE", "RSA", "WITH", "AES", "128", "GCM", "SHA256"]
  let recommended := [first, ["TLS", "ECDHE", "RSA", "WITH", "AES", "256", "GCM", "SHA384"],
    ["TLS", "ECDHE", "ECDSA", "WITH", "AES", "128", "GCM", "SHA256"],
    ["TLS", "ECDHE", "ECDSA", "WITH", "AES", "256", "GCM", "SHA384"]]
  let groups := ((own.read? .supported_groups Tls13.NamedGroupList.codec).map (·.named_group_list)).getD []
  -- The groups of finite fields have the numbers 256 to 511 (RFC 7919, 2), and those of curves the ones below.
  let isField (group : NamedGroup) : Bool := 256 ≤ group.value && group.value < 512
  let fields := Tls13.finiteFields.map (·.2.1)
  let least := (groups.filter isField).foldl (fun least group => min least group.value) 512
  let isCurveFirst (all : List Bool) : Option Bool := if all.contains true && all.contains false then all.head? else none
  let order := (isCurveFirst ((olds.filter isSecret).map (isOneOf ["ECDHE"])), isCurveFirst ((groups.filter (·.value < 512)).map (!isField ·)))
  let schemesIn (type : ExtensionType) := ((own.read? type Tls13.SignatureSchemeList.codec).map
    (·.supported_signature_algorithms)).getD []
  let schemes := schemesIn .signature_algorithms
  let asked : List (Advice × Bool) := [
    (.oldVersion, own.version = all.old && versions.all fun version => version = all.new || all.hasOld && version = all.old),
    (.withoutNew, versions.contains all.new),
    (.withoutOld, hasOld || !all.hasOld),
    (.newestFirst, !versions.contains all.new || versions.head? == some all.new),
    (.compression, own.compression.data.all (· == 0)),
    (.secureRenegotiation, !hasOld || has .renegotiation_info || suites.contains .TLS_EMPTY_RENEGOTIATION_INFO_SCSV),
    (.extendedSecret, !hasOld || has .extended_master_secret),
    (.weakSuite, !hasAny ["NULL", "RC4", "RC2", "DES40", "DES", "EXPORT"]),
    (.shortKey, !hasAny ["3DES"]),
    (.fixedKeys, !olds.any fun words => isOneOf ["RSA", "DH", "ECDH"] words && !words.contains "anon"),
    (.withoutAuthentication, !hasAny ["anon"]),
    (.forwardSecrecyFirst, !hasOld || olds.any isSecret && !(olds.dropWhile isSecret).any isSecret),
    (.finiteField, !olds.any (isOneOf ["DHE"])),
    (.recommended, !hasOld || recommended.all olds.contains),
    (.blockChaining, !hasAny ["CBC"] || has encryptThenMac),
    (.firstSuite, !hasOld || olds.head? == some first),
    (.groups, groups.contains .secp256r1 && groups.contains .x25519),
    -- The second byte is the algorithm (RFC 5246, 7.4.1.4.1), and in TLS 1.3 the first one says the curve.
    (.signatureCurve, schemes.contains .ecdsa_secp256r1_sha256 || !schemes.any fun scheme =>
      scheme.value < 0x0700 && scheme.value % 256 == SignatureAlgorithm.ecdsa.value),
    (.shortCurve, !groups.any shortCurves.contains),
    (.fieldWithoutSuite, !groups.any isField || olds.any (isOneOf ["DHE"]) || versions.contains all.new),
    (.contradiction, match order with | (some one, some other) => one == other | _ => true),
    (.largerFields, fields.all fun number => number < least || groups.contains ⟨number⟩),
    (.pointFormats, !has .ec_point_formats ||
      (own.read? .ec_point_formats Tls12.ECPointFormatList.codec).any (·.ec_point_format_list == [.uncompressed])),
    (.sha256, schemes.any [.ecdsa_secp256r1_sha256, .rsa_pss_rsae_sha256, .rsa_pss_pss_sha256, .rsa_pkcs1_sha256].contains),
    -- The first byte is the hash (RFC 5246, 7.4.1.4.1).
    (.oldHash, !(schemes ++ schemesIn .signature_algorithms_cert).any fun scheme =>
      [HashAlgorithm.md5, .sha1].any (·.value == scheme.value / 256)),
    (.truncatedMac, !has .truncated_hmac)]
  let unknown := suites.filter fun suite => (CipherSuite.names.lookup suite.value).isNone
  (asked.filter (!·.2)).map (·.1) ++ unknown.map .unknownSuite

end Net.Tls
