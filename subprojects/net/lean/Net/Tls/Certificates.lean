import Compression.Brotli.Stream
import Compression.Zlib
import Compression.Zstd.Frame
import Net.Gen.Tls.Ct
import Net.Gen.Tls.Tls13
import Net.Tls.Records
import Net.Tls.Signature

/-!
# Certificates in a handshake

What TLS asks of certificates beyond their own rules (RFC 9846, 4.5.1.2 and 4.5.1.3): which signatures a chain may have, the
alert for what is wrong with one, and which certificate of a client goes with a request (RFC 9846, 4.3.4 and 4.3.5). Reading and
verifying a certificate is not here: who does that says what it has found.
-/

namespace Net.Tls13

open Crypto

/-! ## The alert for a certificate -/

/-- What can be wrong with the certificates of a peer. -/
inductive Problem where
  /-- "A certificate was corrupt, contained signatures that did not verify correctly, etc." -/
  | corrupt
  /-- "A certificate was of an unsupported type." -/
  | unsupported
  /-- "A certificate was revoked by its signer." -/
  | revoked
  /-- "A certificate has expired or is not currently valid." -/
  | expired
  /-- "Some other (unspecified) issue arose in processing the certificate, rendering it unacceptable." -/
  | other
  /-- "A valid certificate chain or partial chain was received, but the certificate was not accepted because the CA certificate
  could not be located or could not be matched with a known trust anchor." -/
  | unknownIssuer
  /-- "A valid certificate or PSK was received, but when access control was applied, the sender decided not to proceed with
  negotiation." -/
  | denied
  /-- "an invalid or unacceptable OCSP response". -/
  | status
  /-- A signature that has to be validated uses MD5 or SHA-1 (RFC 9846, 4.5.1.3). -/
  | weakHash
  /-- No acceptable chain can be made of what came, without a better reason. -/
  | noChain
deriving DecidableEq, Repr

/-- The alert that says so (RFC 9846, 6.2). "If the receiver cannot construct an acceptable chain using the provided
certificates and decides to abort the handshake, then it MUST abort the handshake with an appropriate certificate-related alert
(by default, "unsupported_certificate"; […])" (RFC 9846, 4.5.1.2). With MD5 it "MUST abort the handshake with a
"bad_certificate" alert", and with SHA-1 "it is RECOMMENDED that any endpoint" does the same (RFC 9846, 4.5.1.3). -/
def Problem.alert : Problem → Failure
  | .corrupt | .weakHash => .bad_certificate
  | .unsupported | .noChain => .unsupported_certificate
  | .revoked => .certificate_revoked
  | .expired => .certificate_expired
  | .other => .certificate_unknown
  | .unknownIssuer => .unknown_ca
  | .denied => .access_denied
  | .status => .bad_certificate_status_response

/-- How a certificate is signed. -/
inductive SignedWith where
  | scheme (own : Tls.SignatureScheme)
  /-- With MD5, for which there is no scheme. -/
  | md5
  /-- With what nobody here knows. -/
  | unknown
deriving DecidableEq, Repr

/-- What is wrong with the signatures of a path, from the end-entity certificate up to the one below the trust anchor. "All
certificates provided by the sender MUST be signed by a signature algorithm advertised by the peer", which is `asked`:
`signature_algorithms_cert`, or `signature_algorithms` without that. "Certificates that are self-signed or certificates that are
expected to be trust anchors are not validated as part of the chain and therefore MAY be signed with any algorithm" (RFC 9846,
4.5.1.2): they are not in `path`. SHA-1 counts as a weak hash where nobody has asked for it. -/
def pathProblem? (asked : List Tls.SignatureScheme) (path : List SignedWith) : Option Problem :=
  let isAsked (own : SignedWith) : Bool := match own with | .scheme scheme => asked.contains scheme | _ => false
  if path.any (fun own => !isAsked own && [.md5, .scheme .rsa_pkcs1_sha1, .scheme .ecdsa_sha1].contains own) then some .weakHash
  else if path.all isAsked then none else some .noChain

/-- What whoever has verified the certificates says of the first one. -/
structure Subject where
  /-- Its key. -/
  key : Tls.PeerKey
  /-- The bit `digitalSignature` of its Key Usage, when it has that extension: "the digitalSignature bit MUST be set if the Key
  Usage extension is present" (RFC 9846, 4.5.1.2). -/
  maySign : Option Bool := none
  /-- The bit `keyEncipherment` of it, for an RSA key of TLS 1.2 (RFC 5246, 7.4.2). -/
  mayEncrypt : Option Bool := none
deriving DecidableEq

/-- Whether a key has a size that one takes: "Applications SHOULD also enforce minimum and maximum key sizes. For example,
certification paths containing keys or signatures weaker than 2048-bit RSA or 224-bit ECDSA are not appropriate for secure
applications" (RFC 9846, C.2). All curves here have more than 224 bits. -/
def isSized (least most : Nat) : Tls.PeerKey → Bool
  | .rsa key | .rsaPss key _ => least ≤ key.n.log2 + 1 && key.n.log2 + 1 ≤ most
  | _ => true

/-! ## What a certificate has with it -/

/-- The answer of an OCSP responder that a certificate has with it: "the body of the "status_request" extension from the server
MUST be a CertificateStatus structure as defined in [RFC6066]" (RFC 9846, 4.5.1.1). -/
def statusOf (own : CertificateEntry) : Except Failure (Option Bytes) :=
  match (own.extensions.find? (·.extension_type == .status_request)).map (·.extension_data) with
  | none => .ok none
  | some data => match Tls.CertificateStatus.codec.parse data with
    | .ok { response := .ocsp answer, .. } => .ok (some answer)
    | .error _ => .error .decode_error

/-- The signed timestamps of Certificate Transparency that it has with it: "In TLS 1.3, the server's SCT information is carried
in an extension in the CertificateEntry" (RFC 9846, 4.5.1.1). -/
def timestampsOf (own : CertificateEntry) : Except Failure (List Bytes) :=
  match (own.extensions.find? (·.extension_type == .signed_certificate_timestamp)).map (·.extension_data) with
  | none => .ok []
  | some data => match Ct.SignedCertificateTimestampList.codec.parse data with
    | .ok own => .ok own.sct_list
    | .error _ => .error .decode_error

/-- A certificate with an OCSP response of its own, which "MUST be a CertificateStatus structure" where the client sends one
(RFC 9846, 4.5.1.1). -/
def withStatus (own : CertificateEntry) (answer : Bytes) : Option CertificateEntry := do
  let data ← (Tls.CertificateStatus.codec.write { status_type := .ocsp, response := .ocsp answer }).toOption
  return { own with extensions := own.extensions ++ [{ extension_type := .status_request, extension_data := data }] }

/-! ## A client's certificate -/

/-- The elements of DER that some bytes are, each with its identifier and its contents: lengths are definite and as short as
they can be (X.690, 10.1). Tags of more than one octet are in nothing that is read here. -/
def elements (own : Bytes) : Option (List (UInt8 × Bytes)) :=
  go (own.size + 1) [] own
where
  go : Nat → List (UInt8 × Bytes) → Bytes → Option (List (UInt8 × Bytes))
    | 0, _, _ => none
    | fuel + 1, done, own =>
      if own.size = 0 then some done.reverse
      else do
        let at_ (i : Nat) : Nat := (own[i]?.getD 0).toNat
        guard (2 ≤ own.size && at_ 0 % 32 != 31)
        let count := at_ 1 - 128
        let size := if at_ 1 < 128 then at_ 1 else (List.range count).foldl (fun all i => 256 * all + at_ (2 + i)) 0
        let start := if at_ 1 < 128 then 2 else 2 + count
        guard (at_ 1 != 128 && start + size ≤ own.size && (at_ 1 < 128 || 128 ≤ size && at_ 2 != 0))
        go fuel ((own[0]?.getD 0, own.extract start (start + size)) :: done) (own.extract (start + size) own.size)

/-- The hash that an AlgorithmIdentifier names, by the bytes of its identifier. NULL as its parameters says the same as none at
all, and nothing else can stand there (RFC 4055, 2.1). -/
def hashName? (own : Bytes) : Option Bytes := do
  match ← elements own with
  | [(0x06, name)] => some name
  | [(0x06, name), (0x05, parameters)] => if parameters.size = 0 then some name else none
  | _ => none

/-- The parameters of RSASSA-PSS in a certificate as a scheme and the length of a salt (see RFC 4055, 3.1): the hash, MGF1 with the
same hash, and a salt that is not longer than that hash. "When used in certificate signatures, the algorithm parameters MUST be DER
encoded" (RFC 9846, 4.3.3). A key can say a shorter salt than its signatures have, and whoever reads either compares the length, for
"[t]he length of the Salt MUST be equal to the length of the digest algorithm" (RFC 9846, 4.3.3; `isCompatible`). `none` is for
parameters that no scheme of TLS has, which is something else than a key without any. -/
def pssParameters? (own : Bytes) : Option (Tls.SignatureScheme × Nat) := do
  let [(0x30, own)] ← elements own | none
  -- They stand in the order of their type (see X.690, 8.9.2), and DER leaves out what has its default (see X.690, 11.5): 20 for the
  -- salt, and the only value that there is for the trailer.
  let written (salt : Bytes) : Option Nat := do
    let [(0x02, salt)] ← elements salt | none
    guard (Der.tlv 0x02 salt == Tls.derInteger (toNatBE salt) && toNatBE salt != 20)
    return toNatBE salt
  let (hash, mask, salt) ← match ← elements own with
    | [(0xa0, hash), (0xa1, mask)] => some (hash, mask, 20)
    | [(0xa0, hash), (0xa1, mask), (0xa2, salt)] => (written salt).map fun salt => (hash, mask, salt)
    | _ => none
  let [(0x30, hash)] ← elements hash | none
  let [(0x30, mask)] ← elements mask | none
  let name ← hashName? hash
  let [(0x06, generator), (0x30, inside)] ← elements mask | none
  guard (Der.tlv 0x06 generator == Der.objectIdentifier [1, 2, 840, 113549, 1, 1, 8] && hashName? inside == some name)
  let (_, scheme, size) ← [
    (Der.objectIdentifier [2, 16, 840, 1, 101, 3, 4, 2, 1], Tls.SignatureScheme.rsa_pss_pss_sha256, 32),
    (Der.objectIdentifier [2, 16, 840, 1, 101, 3, 4, 2, 2], .rsa_pss_pss_sha384, 48),
    (Der.objectIdentifier [2, 16, 840, 1, 101, 3, 4, 2, 3], .rsa_pss_pss_sha512, 64)].find? (·.1 == Der.tlv 0x06 name)
  guard (salt ≤ size)
  return (scheme, salt)

/-- The two extensions of certificates that have rules of their own for a match: Key Usage, 2.5.29.15, and Extended Key Usage,
2.5.29.37 (RFC 9846, 4.3.5). -/
def keyUsage : Bytes := Der.objectIdentifier [2, 5, 29, 15]
def extendedKeyUsage : Bytes := Der.objectIdentifier [2, 5, 29, 37]

/-- Whether an extension of a certificate has what a filter wants: "all key usage bits asserted in the request are also asserted
in the Key Usage certificate extension", "all key purpose OIDs present in the request are also found in the Extended Key Usage
certificate extension", and any other one the same bytes: "all of the specified values MUST be present in the client
certificate" (RFC 9846, 4.3.5). Both are in DER. A filter without values asks only for the extension. -/
def hasValues (oid wanted own : Bytes) : Bool :=
  if wanted.size = 0 then true
  else if oid == keyUsage then
    match elements wanted, elements own with
    | some [(0x03, wanted)], some [(0x03, own)] =>
      -- The first byte of a BIT STRING says how many bits of its last one are not used.
      (List.range (wanted.size - 1)).all fun i => (wanted[i + 1]?.getD 0) &&& (own[i + 1]?.getD 0) == wanted[i + 1]?.getD 0
    | _, _ => false
  else if oid == extendedKeyUsage then
    match elements wanted, elements own with
    | some [(0x30, wanted)], some [(0x30, own)] => match elements wanted, elements own with
      | some wanted, some own => wanted.all own.contains
      | _, _ => false
    | _, _ => false
  else wanted == own

/-- A certificate of a chain, as whoever keeps it has read it. -/
structure Link where
  entry : CertificateEntry
  /-- Its subject and its issuer, names in DER. -/
  subject : Bytes := .empty
  issuer : Bytes := .empty
  /-- How it is signed. -/
  signed : SignedWith := .unknown
  /-- Whether that is with its own key. Its names say less: one that a CA issues to itself has the same two for another key (RFC
  5280, 6.1). -/
  isSelfSigned : Bool := false
deriving DecidableEq

/-- A certificate that a client could answer with. -/
structure Candidate where
  /-- "The sender's certificate MUST come in the first CertificateEntry in the list. Each following certificate SHOULD directly
  certify the one immediately preceding it"; "[i]f an extension applies to the entire chain, it SHOULD be included in the first
  CertificateEntry" (RFC 9846, 4.5.1). -/
  first : Link
  /-- The certificates that lead from it to trust anchors, in any order. -/
  others : List Link := []
  subject : Subject
  /-- The extensions of the first one: the OID in DER, and the value. -/
  extensions : List (Bytes × Bytes) := []
  /-- What signs with its key, under each scheme. -/
  sign : Tls.SignatureScheme → Bytes → Option Bytes := fun _ _ => none
  /-- What decrypts with it, for a server of TLS 1.2 (`Tls12.openedSecret`), and `none` for whatever is wrong with what is encrypted. -/
  decrypt : Bytes → Option Bytes := fun _ => none

/-- The links from the first certificate up, each certified by the one behind it. Those that lead nowhere are left out, and so
is behind the first one what is signed with its own key: "a certificate that specifies a trust anchor MAY be omitted from the
chain" (RFC 9846, 4.5.1). -/
def linksFrom (first : Link) (others : List Link) : List Link :=
  go others.length first others
where
  go : Nat → Link → List Link → List Link
    | 0, own, _ => [own]
    | fuel + 1, own, others =>
      if own.isSelfSigned then [own] else match others.find? fun next => next.subject == own.issuer && !next.isSelfSigned with
      | some next => own :: go fuel next (others.filter (·.entry != next.entry))
      | none => [own]

/-- The chain that goes out. -/
def Candidate.links (own : Candidate) : List Link :=
  linksFrom own.first own.others

/-- What an extension of a request has. -/
def CertificateRequest.of {α : Type} (own : CertificateRequest) (type : Tls.ExtensionType) (codec : Codec α) : Option α :=
  (own.extensions.find? (·.extension_type == type)).bind fun one => (codec.parse one.extension_data).toOption

/-- The scheme that a certificate signs with for a request: the first one of the request, which has them "in descending order of
preference" (RFC 9846, 4.3.3), that a handshake can have and that goes with the key: "the signature algorithm used in the
signature MUST be one of those present in the supported_signature_algorithms field of the "signature_algorithms" extension in
the CertificateRequest message" (RFC 9846, 4.5.2). -/
def Candidate.scheme? (own : Candidate) (request : CertificateRequest) : Option Tls.SignatureScheme := do
  let asked ← request.of .signature_algorithms SignatureSchemeList.codec
  guard (own.subject.maySign.getD true)
  asked.supported_signature_algorithms.find? fun scheme => isForHandshake scheme && Tls.isCompatible true scheme own.subject.key

/-- Whether a certificate is what a request wants (RFC 9846, 4.5.1.2): "at least one of the certificates in the certificate
chain SHOULD be issued by one of the listed CAs"; "the end-entity certificate MUST match the extension OIDs that are recognized
by the client", where "the client MUST ignore and skip any unrecognized certificate extension OIDs" (RFC 9846, 4.3.5), which are
those that `recognized` does not have; its key can sign as was asked; and so are its certificates signed, but for one that is
signed with its own key, which "MAY be signed with any algorithm". -/
def Candidate.isFor (own : Candidate) (request : CertificateRequest) (recognized : List Bytes := [keyUsage, extendedKeyUsage]) :
  Bool :=
  let authorities := (request.of .certificate_authorities CertificateAuthoritiesExtension.codec).elim [] (·.authorities)
  let filters := (request.of .oid_filters OIDFilterExtension.codec).elim [] (·.filters)
  let asked := ((request.of .signature_algorithms_cert SignatureSchemeList.codec).orElse fun _ =>
    request.of .signature_algorithms SignatureSchemeList.codec).elim [] (·.supported_signature_algorithms)
  (authorities.isEmpty || own.links.any (authorities.contains ·.issuer)) &&
    (filters.filter fun one => recognized.contains one.certificate_extension_oid).all (fun one =>
      (own.extensions.lookup one.certificate_extension_oid).any
        (hasValues one.certificate_extension_oid one.certificate_extension_values)) &&
    (own.scheme? request).isSome &&
    (pathProblem? asked ((own.links.filter (!·.isSelfSigned)).map (·.signed))).isNone

/-- Those that a client can answer a request with, in their order: "If the sender has multiple certificates, it chooses one of
them based on the above-mentioned criteria (in addition to other criteria, such as transport-layer endpoint, local
configuration, and preferences)" (RFC 9846, 4.5.1.2), as a browser asks its user. -/
def candidatesFor (request : CertificateRequest) (all : List Candidate) : List Candidate :=
  all.filter (·.isFor request)

/-! ## Compressed certificates -/

/-- The `Certificate` in a `CompressedCertificate` (RFC 8879, 4): "The algorithm MUST be one of the algorithms listed in the
peer's compress_certificate extension", which are `asked`. "If the received CompressedCertificate message cannot be
decompressed, the connection MUST be terminated with the "bad_certificate" alert", and so if "the specified length does not
match the actual length". No more bytes come out than that length: "Implementations MUST limit the size of the resulting
decompressed chain to the specified uncompressed length" (RFC 8879, 5), and none than `most`. -/
def expand (asked : List Tls.CertificateCompressionAlgorithm) (most : Nat) (own : CompressedCertificate) :
  Except Failure Bytes := do
  if !asked.contains own.algorithm then throw .illegal_parameter
  if most < own.uncompressed_length then throw .bad_certificate
  let limits : Compression.Limits := { output := some own.uncompressed_length }
  let bytes := own.compressed_certificate_message
  let whole : Option Bytes := match own.algorithm with
    | .zlib => (Compression.Zlib.decode bytes limits).whole? bytes
    | .brotli => (Compression.Brotli.decode bytes limits).whole? bytes
    | .zstd => (Compression.Zstd.decodeFrames bytes limits).whole? bytes
    | _ => none
  match whole with
  | some whole => if whole.size = own.uncompressed_length then return whole else throw .bad_certificate
  | none => throw .bad_certificate

end Net.Tls13
