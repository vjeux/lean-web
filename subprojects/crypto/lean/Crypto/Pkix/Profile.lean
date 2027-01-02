import Crypto.Pkix.Constraints
import Crypto.Pkix.Signatures

/-!
# Where a certificate departs from the profile

What RFC 5280, 4 asks of whoever makes certificates, as far as a certificate shows it, with RFC 6818, RFC 9549 and RFC 9608, and which uses of a key the texts of its algorithm allow. Path validation asks for
none of this but what stands in `Crypto.Pkix.Path`: "Conforming CAs MUST" is no rule for who reads. Which departures count for whom is for a profile to say (spec 063 FR16), so that each comes with its
section and with whether the text demands it.
-/

namespace Crypto.Pkix

open Crypto.Asn1

/-- Where a certificate departs from its profile. -/
structure Departure where
  section_ : String
  what : String
  /-- Whether the text says MUST or SHALL, and not SHOULD. -/
  isDemanded : Bool := true
deriving DecidableEq, Repr

/-- A departure if something is so. -/
def when (is : Bool) (section_ what : String) (isDemanded : Bool := true) : List Departure := if is then [{ section_, what, isDemanded }] else []

def recommended (is : Bool) (section_ what : String) : List Departure := when is section_ what false

/-! ## Names in extensions -/

/-- "The name MUST be in the "preferred name syntax", as specified by Section 3.5 of [RFC1034] and as modified by Section 2.1 of [RFC1123]" (RFC 5280, 4.2.1.6): labels of letters, digits and hyphens that
begin and end with a letter or a digit, of at most 63 characters, and 255 in all; "a dNSName of " " MUST NOT be used". -/
def isPreferredName (own : String) : Bool :=
  let isAlnum (c : Char) : Bool := c.isAlpha || c.isDigit
  let labels := (own.splitOn ".").map (·.toList)
  own.length ≤ 253 && labels.all fun label => !label.isEmpty && label.length ≤ 63 && label.all (fun c => isAlnum c || c = '-') && label.head?.any isAlnum && label.getLast?.any isAlnum

/-- Whether a string is a host by RFC 5280, 4.2.1.6: "a fully qualified domain name or IP address". -/
def isHost (own : String) : Bool :=
  let parts := own.splitOn "."
  let isV4 := parts.length = 4 && parts.all fun part => (decimal? part).any (· < 256)
  isV4 || own.startsWith "[" && own.endsWith "]" || parts.length > 1 && isPreferredName own

/-- The scheme of a URI: "Scheme names consist of a sequence of characters beginning with a letter and followed by any combination of letters, digits, plus ("+"), period ("."), or hyphen ("-")" (see RFC 3986, 3.1). -/
def uriScheme? (own : String) : Option String :=
  let scheme := own.toList.takeWhile (· != ':')
  if scheme.length < own.length && scheme.head?.any (·.isAlpha) && scheme.all (fun c => c.isAlpha || c.isDigit || ['+', '-', '.'].contains c) then some (String.ofList scheme) else none

/-- Whether a text has only the characters that a URI can have (see RFC 3986, 2.2 and 2.3), and `%` only with two hexadecimal digits behind it (see RFC 3986, 2.1). -/
def hasUriCharacters (own : String) : Bool := go own.toList
where
  go : List Char → Bool
    | '%' :: a :: b :: more => [a, b].all (fun c => (c.isDigit || "abcdefABCDEF".toList.contains c)) && go more
    | '%' :: _ => false
    | c :: more => (c.isAlpha || c.isDigit || "-._~:/?#[]@!$&'()*+,;=".toList.contains c) && go more
    | [] => true

/-- What is wrong with a URI: "The name MUST NOT be a relative URI, and it MUST follow the URI syntax and encoding rules specified in [RFC3986]. The name MUST include both a scheme (e.g., "http" or "ftp") and a
scheme-specific-part. URIs that include an authority ([RFC3986], Section 3.2) MUST include a fully qualified domain name or IP address as the host" (RFC 5280, 4.2.1.6). -/
def wrongUri (own : String) : List Departure :=
  let chars := own.toList
  let rest := chars.drop ((chars.takeWhile (· != ':')).length + 1)
  let hasScheme := (uriScheme? own).isSome
  let authority := match rest with
    | '/' :: '/' :: more => some (more.takeWhile fun c => !['/', '?', '#'].contains c)
    | _ => none
  -- "CAs SHOULD NOT include URIs that specify https, ldaps, or similar schemes in extensions" (RFC 5280, 8) is about where something is to be had (`wrongLocation`).
  let host := authority.map fun own =>
    let own := (own.reverse.takeWhile (· != '@')).reverse
    String.ofList (if own.head? = some '[' then own.takeWhile (· != ']') ++ [']'] else own.takeWhile (· != ':'))
  when (!hasScheme) "4.2.1.6" "a URI has no scheme" ++ when (hasScheme && rest.isEmpty) "4.2.1.6" "a URI is a scheme alone"
    ++ when (!hasUriCharacters own) "4.2.1.6" "a URI has characters that it can't have" ++ when (host.any (!isHost ·)) "4.2.1.6" "the host of a URI is no full name and no address"

/-- What is wrong with where something is to be had: "CAs SHOULD NOT include URIs that specify https, ldaps, or similar schemes in extensions", for who checks the certificate of that server would need another list, and so on (RFC 5280, 8). -/
def wrongLocation (own : String) : List Departure :=
  wrongUri own ++ recommended (["https:", "ldaps:"].any fun scheme => (lower own).startsWith scheme) "8" "where something is to be had needs a certificate itself"

/-- What is wrong with a name in an extension with alternative names: the forms' own rules (RFC 5280, 4.2.1.6), and that CAs "MUST NOT issue certificates with subjectAltNames containing empty GeneralName
fields". The format of an address for mail "is a "Mailbox" as defined in Section 4.1.2 of [RFC2821]. A Mailbox has the form "Local-part@Domain"". -/
def wrongName : GeneralName → List Departure
  | .rfc822 own => when ((mailbox? own).isNone) "4.2.1.6" "an address for mail has no two parts"
  | .dns own => when (!isPreferredName (if own.startsWith "*." then (own.drop 2).toString else own)) "4.2.1.6" "a name of DNS is not in the preferred syntax"
  | .uri own => wrongUri own
  -- "For IP version 4, as specified in [RFC791], the octet string MUST contain exactly four octets. For IP version 6, as specified in [RFC2460], the octet string MUST contain exactly sixteen octets."
  | .ip own => when (own.size != 4 && own.size != 16) "4.2.1.6" "an address has neither 4 nor 16 octets"
  | .directory own => when own.isEmpty "4.2.1.6" "a name of a directory is empty"
  | .other type value => if type != smtpUtf8Mailbox then [] else match smtpUtf8Of value with
    | none => [{ section_ := "RFC 9598, 3", what := "an address for mail is no UTF8String, or it has a byte order mark" }]
    -- "SmtpUTF8Mailbox subjectAltName MUST NOT be used unless the Local-part of the email address contains non-ASCII characters. When the Local-part is ASCII, rfc822Name subjectAltName MUST be used" (RFC 9598, 3).
    | some own => match mailbox? own (!·.isEmpty) with
      | none => [{ section_ := "RFC 9598, 3", what := "an address for mail has no two parts" }]
      | some (first, _) => when (first.toList.all (·.toNat < 0x80)) "RFC 9598, 3" "an address for mail of ASCII is in the form for others"
  | _ => []

/-! ## What a key can be for -/

/-- The uses that the text of an algorithm allows, in a certificate of a CA or of another subject, and those of which one has to be there; `none` where no text says anything. Of another subject nobody can tell whether it issues lists, which have a name of their own in RFC 3279, 2.3.1 and 2.3.2, "a CA or CRL issuer certificate", and in erratum 6672 for curves: so a key
for signatures on lists is one that a certificate can have. -/
def usesOf (isCa : Bool) : PublicKey → Option (String × List KeyUse × List KeyUse)
  -- "If the keyUsage extension is present in an end entity certificate which conveys an RSA public key, any combination of the following values MAY be present" (RFC 3279, 2.3.1).
  -- [RFC 3279: 2.3.1/13 to 16]
  | .rsa .any _ => some ("RFC 3279, 2.3.1", [.digitalSignature, .nonRepudiation, .keyEncipherment, .dataEncipherment, .cRLSign] ++ ofCa, [])
  -- "[T]hen the keyUsage extension MUST contain one or both of the following values: nonRepudiation; and digitalSignature", and for a CA "one or more" of these, keyCertSign and cRLSign (RFC 4055, 1.2).
  -- [RFC 4055: 1.2/19, 21]
  | .rsa (.pss _) _ => let own := [.digitalSignature, .nonRepudiation] ++ if isCa then [.keyCertSign, .cRLSign] else []; some ("RFC 4055, 1.2", [.digitalSignature, .nonRepudiation, .cRLSign] ++ ofCa, own)
  -- "[T]he keyUsage extension MUST contain only the following values: keyEncipherment; and dataEncipherment" (RFC 4055, 1.2).
  -- [RFC 4055: 1.2/24]
  | .rsa (.oaep _) _ => some ("RFC 4055, 1.2", [.keyEncipherment, .dataEncipherment], [.keyEncipherment, .dataEncipherment])
  -- [RFC 3279: 2.3.2/15 to 17]
  | .dsa .. => some ("RFC 3279, 2.3.2", [.digitalSignature, .nonRepudiation, .cRLSign] ++ ofCa, [])
  -- "If present, the keyUsage extension MUST assert keyAgreement and MAY assert either encipherOnly and decipherOnly" (RFC 3279, 2.3.3).
  -- [RFC 3279: 2.3.3/18]
  | .dh .. | .dhKeyAgreement .. => some ("RFC 3279, 2.3.3", [.keyAgreement, .encipherOnly, .decipherOnly], [.keyAgreement])
  -- "If the keyUsage extension is present in a certificate that indicates id-ecPublicKey in SubjectPublicKeyInfo, then the following values MUST NOT be present: keyEncipherment; and dataEncipherment"
  -- (RFC 8813, 3), in RFC 5480, 3, which says for a CA and for an end entity what may be there.
  -- [RFC 3279: 2.3.5/78, 79, 81, 83, 84; erratum 6672]
  | .ec .any .. => some ("RFC 5480, 3", [.digitalSignature, .nonRepudiation, .keyAgreement, .cRLSign, .encipherOnly, .decipherOnly] ++ ofCa, [])
  -- "If the keyUsage extension is present in a certificate that indicates id-ecDH or id-ecMQV in SubjectPublicKeyInfo, then the following MUST be present: keyAgreement; one of the following MAY be present:
  -- encipherOnly; or decipherOnly" (RFC 5480, 3).
  | .ec .. => some ("RFC 5480, 3", [.keyAgreement, .encipherOnly, .decipherOnly], [.keyAgreement])
  | .x25519 _ | .x448 _ => some ("RFC 8410, 5", [.keyAgreement, .encipherOnly, .decipherOnly], [.keyAgreement])
  -- "[T]hen the keyUsage extension MUST contain at least one of the following", which are nonRepudiation, digitalSignature and cRLSign, and for a CA it "MUST contain" keyCertSign (RFC 9295, 3, in place of RFC 8410, 5).
  | .ed25519 _ | .ed448 _ => some ("RFC 9295, 3", [.digitalSignature, .nonRepudiation, .cRLSign] ++ if isCa then [.keyCertSign] else [],
      if isCa then [.keyCertSign] else [.digitalSignature, .nonRepudiation, .cRLSign])
  -- "[T]he keyUsage extension MUST have at least one of the following bits set", which are digitalSignature, nonRepudiation, keyCertSign and cRLSign, and none of the others (RFC 9881, 5), and so for
  -- SLH-DSA (RFC 9909, 6).
  | .mlDsa .. => let own := [.digitalSignature, .nonRepudiation, .keyCertSign, .cRLSign]; some ("RFC 9881, 5", own, own)
  | .slhDsa .. => let own := [.digitalSignature, .nonRepudiation, .keyCertSign, .cRLSign]; some ("RFC 9909, 6", own, own)
  -- For ML-KEM the use for encrypting keys "MUST be the only key usage set" (RFC 9935, 5).
  | .mlKem .. => some ("RFC 9935, 5", [.keyEncipherment], [.keyEncipherment])
  -- No certificate can have one.
  | .hybridKem .. => none
where
  -- [RFC 3279: 2.3.1/16; 2.3.5/83, 84; erratum 6672]
  ofCa : List KeyUse := if isCa then [.keyCertSign] else []

/-- What is wrong with the key usage for the key. "[T]his specification RECOMMENDS that if keyCertSign or cRLSign is present, both keyEncipherment and dataEncipherment SHOULD NOT be present" (RFC 3279, 2.3.1),
nor `keyAgreement`, `encipherOnly` and `decipherOnly` for a curve's (RFC 5480, 3), and an RSA key for OAEP should not have both uses (RFC 4055, 1.2). "If the CA certificate keyUsage extension asserts keyAgreement, then it MAY assert either encipherOnly or decipherOnly" (RFC 5480, 3), and without keyAgreement neither of the two says anything (RFC 5280, 4.2.1.3). -/
def wrongUses (key : PublicKey) (isCa : Bool) (uses : List KeyUse) : List Departure :=
  let signs := uses.contains .keyCertSign || uses.contains .cRLSign
  let ofText := match usesOf isCa key with
    | some (text, allowed, needed) => when (uses.any (!allowed.contains ·)) text "the key can't be for what the certificate says" ++
        when (!needed.isEmpty && !needed.any uses.contains) text "the certificate doesn't say what the key is for"
    | none => []
  let isOfACurve := match key with | .ec .. => true | _ => false
  -- [RFC 3279: 2.3.1/17]
  ofText ++ recommended (signs && [KeyUse.keyEncipherment, .dataEncipherment].any uses.contains) "RFC 3279, 2.3.1" "a key for signing certificates or lists is for encryption, too"
    -- [RFC 3279: 2.3.5/86]
    ++ recommended (isOfACurve && signs && [KeyUse.keyAgreement, .encipherOnly, .decipherOnly].any uses.contains) "RFC 5480, 3" "a key for signing certificates or lists is for key agreement, too"
    -- [RFC 3279: 2.3.3/20; 2.3.5/82]
    ++ when (uses.contains .encipherOnly && uses.contains .decipherOnly) "RFC 3279, 2.3.3" "a key is only for encryption and only for decryption"
    ++ (match key with
      -- [RFC 3279: 2.3.5/80, 85]
      | .ec .any .. => when ([KeyUse.encipherOnly, .decipherOnly].any uses.contains && !uses.contains .keyAgreement) "RFC 5480, 3" "a key is for one side of an agreement, and for no agreement"
      -- [RFC 4055: 1.2/26]
      | .rsa (.oaep _) _ => recommended ([KeyUse.keyEncipherment, .dataEncipherment].all uses.contains) "RFC 4055, 1.2" "a key for OAEP has both uses"
      | _ => [])

/-! ## Extensions -/

/-- The extensions that have to be critical, and those that must not be (RFC 5280, 4.2.1 and 4.2.2; RFC 9608, 2): "Conforming CAs MUST mark this extension as critical" or "as non-critical", and those for which it
is "SHOULD". A name constraint and basic constraints of a CA are demanded, "MUST mark the extension as critical in such certificates" (RFC 5280, 4.2.1.9). -/
def wrongCritical (isCa hasSubject : Bool) (one : Extension) (content : Content) : List Departure :=
  let must (is : Bool) (section_ what : String) := when (one.isCritical != is) section_ (if is then s!"{what} is not critical" else s!"{what} is critical")
  let should (is : Bool) (section_ what : String) := recommended (one.isCritical != is) section_ (if is then s!"{what} is not critical" else s!"{what} is critical")
  match content with
  | .authorityKeyIdentifier _ => must false "4.2.1.1" "the authority key identifier"
  | .subjectKeyIdentifier _ => must false "4.2.1.2" "the subject key identifier"
  | .keyUsage _ => should true "4.2.1.3" "the key usage"
  | .policyMappings _ => should true "4.2.1.5" "the policy mappings extension"
  -- "If the subject field contains an empty sequence, then the issuing CA MUST include a subjectAltName extension that is marked as critical", and otherwise "conforming CAs SHOULD mark the subjectAltName
  -- extension as non-critical" (4.2.1.6).
  | .subjectAltName _ => if hasSubject then should false "4.2.1.6" "the subject alternative name" else must true "4.2.1.6" "the subject alternative name of a certificate without a subject"
  | .issuerAltName _ => should false "4.2.1.7" "the issuer alternative name"
  | .subjectDirectoryAttributes _ => must false "4.2.1.8" "the subject directory attributes extension"
  | .basicConstraints _ => if isCa then must true "4.2.1.9" "the basic constraints extension of a CA" else []
  | .nameConstraints _ => must true "4.2.1.10" "the name constraints extension"
  | .policyConstraints _ => must true "4.2.1.11" "the policy constraints extension"
  -- "Conforming CAs SHOULD NOT mark this extension as critical if the anyExtendedKeyUsage KeyPurposeId is present" (4.2.1.12).
  | .extKeyUsage uses => if uses.contains [2, 5, 29, 37, 0] then should false "4.2.1.12" "the extended key usage with anyExtendedKeyUsage" else []
  | .crlDistributionPoints _ => should false "4.2.1.13" "the CRL distribution points extension"
  | .inhibitAnyPolicy _ => must true "4.2.1.14" "the inhibit anyPolicy extension"
  | .freshestCrl _ => must false "4.2.1.15" "the freshest CRL extension"
  | .authorityInfoAccess _ => must false "4.2.2.1" "the authority information access extension"
  | .subjectInfoAccess _ => must false "4.2.2.2" "the subject information access extension"
  | .noRevAvail => must false "RFC 9608, 2" "the noRevAvail extension"
  | _ => []

/-- What is wrong with a policy's qualifiers. "Conforming CAs SHOULD NOT use the noticeRef option" (RFC 5280, 4.2.1.4). "The explicitText field is a string with a maximum size of 200 characters. Conforming CAs SHOULD use the UTF8String encoding for explicitText.
VisibleString or BMPString are acceptable but less preferred alternatives. Conforming CAs MUST NOT encode explicitText as IA5String. The explicitText string SHOULD NOT include any control characters (e.g.,
U+0000 to U+001F and U+007F to U+009F)" (RFC 6818, 3, in place of RFC 5280's sentences). -/
def wrongQualifier (policy : List Nat) : Qualifier → List Departure
  | .cps _ => []
  | .notice reference text => recommended reference.isSome "4.2.1.4" "a notice names an organization" ++ match text with
    | some (kind, characters) => when (200 < characters.length) "RFC 6818, 3" "a notice has more than 200 characters" ++ when (kind == .ia5) "RFC 6818, 3" "a notice is an IA5String" ++ recommended (kind != .utf8 && kind != .ia5) "RFC 6818, 3" "a notice is no UTF8String"
        ++ recommended (characters.any fun c => c ≤ 0x1F || 0x7F ≤ c && c ≤ 0x9F) "RFC 6818, 3" "a notice has control characters"
    | none => []
  -- "When qualifiers are used with the special policy anyPolicy, they MUST be limited to the qualifiers identified in this section", and it is "strongly" recommended for all (RFC 5280, 4.2.1.4).
  | .other .. => [{ section_ := "4.2.1.4", what := "a policy has a qualifier that the text does not identify", isDemanded := policy == anyPolicy }]

/-- What is wrong with a subtree: "the minimum MUST be zero, and maximum MUST be absent"; conforming CAs "SHOULD NOT impose name constraints on the x400Address, ediPartyName, or registeredID name forms"; and an
address has 8 or 32 octets, a network and its mask (RFC 5280, 4.2.1.10). "rfc822Name constraints with a Local-part SHOULD NOT be used" (RFC 9598, 6). -/
def wrongSubtree (own : Subtree) : List Departure :=
  when (own.minimum != 0 || own.maximum.isSome) "4.2.1.10" "a subtree has a minimum or a maximum" ++ match own.base with
  | .x400 _ | .ediParty _ | .registered _ => recommended true "4.2.1.10" "a constraint is on a form of names that has none"
  | .ip range => when (range.size != 8 && range.size != 32) "4.2.1.10" "a range of addresses has neither 8 nor 32 octets"
  | .rfc822 base => recommended (mailbox? base).isSome "RFC 9598, 6" "a constraint is on one address for mail"
  -- "DNS name restrictions are expressed as host.example.com" (RFC 5280, 4.2.1.10), and no name at all is every one.
  | .dns base => when (!base.isEmpty && !isPreferredName base) "4.2.1.10" "a constraint on names of DNS is none of them"
  | .uri base => when (!isPreferredName (if base.startsWith "." then (base.drop 1).toString else base)) "4.2.1.10" "a constraint on URIs is no full name"
  | _ => []

/-- What is wrong with a distribution point: "a DistributionPoint MUST NOT consist of only the reasons field; either distributionPoint or cRLIssuer MUST be present"; "Conforming CAs SHOULD NOT use
nameRelativeToCRLIssuer to specify distribution point names", and it "MUST NOT use the nameRelativeToCRLIssuer alternative when cRLIssuer contains more than one distinguished name"; and "When present,
DistributionPointName SHOULD include at least one LDAP or HTTP URI" (RFC 5280, 4.2.1.13). -/
def wrongPoint (own : DistributionPoint) : List Departure :=
  when (own.name.isNone && own.crlIssuer.isNone) "4.2.1.13" "a distribution point has no name and no issuer" ++ match own.name with
  | some (.relative _) => recommended true "4.2.1.13" "a distribution point has a name relative to the issuer" ++
      when (own.crlIssuer.any fun names => 1 < (names.filter fun | .directory _ => true | _ => false).length) "4.2.1.13" "a name is relative to more than one issuer"
  | some (.full names) => names.flatMap (fun | .uri own => wrongLocation own | _ => []) ++
      recommended (!names.any fun | .uri own => ["ldap:", "http:"].any fun scheme => (lower own).startsWith scheme | _ => false) "4.2.1.13" "a distribution point has no URI of LDAP or HTTP"
  | none => []

/-- What is wrong with the `cRLIssuer` of a distribution point in a certificate: "If the certificate issuer is also the CRL issuer, then conforming CAs MUST omit the cRLIssuer field and MUST include the distributionPoint field", and
"If present, the cRLIssuer MUST only contain the distinguished name (DN) from the issuer field of the CRL" (RFC 5280, 4.2.1.13). -/
def wrongCrlIssuer (issuer : Name) (own : DistributionPoint) : List Departure :=
  let names := own.crlIssuer.getD []
  when (names.any fun | .directory name => name == issuer | _ => false) "4.2.1.13" "a distribution point names the certificate's own issuer as that of the list"
    ++ when (names.any fun | .directory _ => false | _ => true) "4.2.1.13" "the issuer of a list has a name that is none of a directory"

/-- What is wrong with an extension by itself and with the rest of its certificate. -/
def wrongContent (own : Certificate) (content : Content) : List Departure :=
  match content with
  -- "authorityCertIssuer and authorityCertSerialNumber MUST both be present or both be absent" (RFC 5280, A.2). "The keyIdentifier field of the authorityKeyIdentifier extension MUST be included in all
  -- certificates generated by conforming CAs […]. There is one exception; where a CA distributes its public key in the form of a "self-signed" certificate, the authority key identifier MAY be omitted" (4.2.1.1).
  | .authorityKeyIdentifier one => when (one.issuer.isSome != one.serial.isSome) "4.2.1.1" "an issuer is there without its serial number, or the other way round"
      ++ when (one.key.isNone && !own.isSelfSigned) "4.2.1.1" "the authority key identifier has no key identifier"
  | .keyUsage uses =>
    -- "When the keyUsage extension appears in a certificate, at least one of the bits MUST be set to 1"; "If the keyCertSign bit is asserted, then the cA bit in the basic constraints extension […] MUST also be
    -- asserted" (4.2.1.3; the same from the other side in 4.2.1.9).
    when uses.isEmpty "4.2.1.3" "the key usage is empty" ++ when (uses.contains .keyCertSign && !own.isCa) "4.2.1.3" "a key signs certificates, and its subject is no CA"
      ++ match publicKeyOf own.key with
        | some (.ok key) => wrongUses key own.isCa uses
        | _ => []
  -- "A certificate policy OID MUST NOT appear more than once in a certificate policies extension" (4.2.1.4).
  | .certificatePolicies all => when ((all.map (·.policy)).eraseDups.length != all.length) "4.2.1.4" "a policy is there twice" ++ all.flatMap fun one => one.qualifiers.flatMap (wrongQualifier one.policy)
  -- "Each issuerDomainPolicy named in the policy mappings extension SHOULD also be asserted in a certificate policies extension in the same certificate. Policies MUST NOT be mapped either to or from the special
  -- value anyPolicy" (4.2.1.5), and the extension "is used in CA certificates".
  | .policyMappings all => when (all.any fun (issuer, subject) => issuer == anyPolicy || subject == anyPolicy) "4.2.1.5" "anyPolicy is mapped"
      ++ recommended (all.any fun (issuer, _) => !(own.policies.getD []).any (·.policy == issuer)) "4.2.1.5" "a policy is mapped that the certificate has not"
      ++ when (!own.isCa) "4.2.1.5" "a certificate that is none of a CA maps policies"
  -- "If the subjectAltName extension is present, the sequence MUST contain at least one entry" (4.2.1.6): its type has at least one. "Issuer alternative name MUST be encoded as in 4.2.1.6" (4.2.1.7).
  | .subjectAltName names | .issuerAltName names => names.flatMap wrongName
  -- "CAs MUST NOT include the pathLenConstraint field unless the cA boolean is asserted and the key usage extension asserts the keyCertSign bit" (4.2.1.9).
  | .basicConstraints one => when (one.pathLength.isSome && !(one.isCa && own.keyUsage.any (·.contains .keyCertSign))) "4.2.1.9" "a path has a limit, and the key signs no certificates"
  -- "[T]he name constraints extension, which MUST be used only in a CA certificate"; "Conforming CAs MUST NOT issue certificates where name constraints is an empty sequence" (4.2.1.10).
  | .nameConstraints one => when (!own.isCa) "4.2.1.10" "a certificate that is none of a CA constrains names"
      ++ when (one.permitted.isNone && one.excluded.isNone) "4.2.1.10" "the name constraints are empty" ++ (one.permitted.getD [] ++ one.excluded.getD []).flatMap wrongSubtree
  -- "Conforming CAs MUST NOT issue certificates where policy constraints is an empty sequence" (4.2.1.11).
  | .policyConstraints one => when (one.requireExplicitPolicy.isNone && one.inhibitPolicyMapping.isNone) "4.2.1.11" "the policy constraints are empty"
  -- "When a conforming CA includes a cRLDistributionPoints extension in a certificate, it MUST include at least one DistributionPoint that points to a CRL that covers the certificate for all reasons" (4.2.1.13).
  | .crlDistributionPoints all => all.flatMap (fun one => wrongPoint one ++ wrongCrlIssuer own.issuer one) ++ when (all.all (·.reasons.isSome)) "4.2.1.13" "no distribution point is for all reasons"
  | .freshestCrl all => all.flatMap fun one => wrongPoint one ++ wrongCrlIssuer own.issuer one
  -- "When the id-ad-caIssuers accessMethod is used, at least one instance SHOULD specify an accessLocation that is an HTTP [RFC2616] or LDAP [RFC4516] URI" (4.2.2.1), and so for `id-ad-caRepository` (4.2.2.2).
  | .authorityInfoAccess all => all.flatMap (fun one => match one.location with | .uri own => wrongLocation own | _ => []) ++ recommended (noneByUri all (accessMethod 2)) "4.2.2.1" "nothing says where the issuer's certificate is by HTTP or LDAP"
  | .subjectInfoAccess all => recommended (noneByUri all (accessMethod 5)) "4.2.2.2" "nothing says where the repository is by HTTP or LDAP"
      -- "Where the timestamping services are available via electronic mail, accessLocation MUST be an rfc822Name" and by HTTP or FTP a URI (4.2.2.2).
      ++ when (all.any fun one => one.method = accessMethod 3 && match one.location with | .uri _ | .rfc822 _ | .dns _ | .ip _ => false | _ => true) "4.2.2.2" "a timestamping service is nowhere"
  | .noRevAvail => when own.contradictsNoRevAvail "RFC 9608, 3" "a certificate without revocation says where to ask for it, or is one of a CA"
  | _ => []
where
  noneByUri (all : List AccessDescription) (method : List Nat) : Bool :=
    let own := all.filter (·.method = method)
    !own.isEmpty && !own.any fun one => match one.location with
      | .uri location => ["ldap:", "http:"].any fun scheme => (lower location).startsWith scheme
      | _ => false

/-! ## Certificates -/

/-- What is wrong with an attribute of a name: a value that is no string of a kind that its type has, or one with too few or too many characters (RFC 5280, A.1). -/
def wrongAttribute (own : Attribute) : List Departure :=
  match attributeTypes.find? (·.id == own.type) with
  | none => []
  | some type => match own.string? with
    | none => [{ section_ := "A.1", what := s!"the {type.name} of a name is no string" }]
    | some (kind, text) => when (kind == .printable && text.any fun c => c = 0x40 || c = 0x5F) "B" s!"the {type.name} of a name is a PrintableString with an at sign or an underscore" ++ when (!type.kinds.contains kind) "A.1" s!"the {type.name} of a name is a string of another kind"
        ++ when (text.length < type.least || type.most.any (· < text.length)) "A.1" s!"the {type.name} of a name has {text.length} characters"

/-- What is wrong with how a key is written. Who reads a certificate can take all of it. -/
def wrongKey (own : SubjectPublicKeyInfo) (isCa : Bool) : List Departure :=
  -- "The parameters field MUST have ASN.1 type NULL for this algorithm identifier" (RFC 3279, 2.3.1).
  -- [RFC 4055: 1.2/6; 6/8]
  when (own.algorithm.algorithm = rsaEncryption && own.algorithm.parameters.isNone) "RFC 3279, 2.3.1" "an RSA key is without the parameters NULL" ++ match publicKeyOf own with
  -- "implicitCurve and specifiedCurve MUST NOT be used in PKIX" (RFC 5480, 2.1.1).
  | some (.ok (.ec use curve _)) => when (!curve.isNamed) "RFC 5480, 2.1.1" "the curve of a key has no name"
      -- "However, the cofactor MUST be included in ECDH public key parameters" (RFC 3279, 2.3.5).
      ++ when (use != .any && match curve with | .written _ hasCofactor => !hasCofactor | _ => false) "RFC 3279, 2.3.5" "the parameters of a key for agreement are without the cofactor"
  -- "When the id-RSASSA-PSS object identifier appears in the TBSCertificate subjectPublicKeyInfo algorithm field of CA certificates, then the parameters field SHOULD include the RSASSA-PSS-params structure" (RFC 5756, 2).
  | some (.ok (.rsa (.pss none) _)) => recommended isCa "RFC 5756, 2" "the key of a CA for RSASSA-PSS has no parameters"
  -- "CAs that issue certificates with the id-RSAES-OAEP algorithm identifier MUST NOT include parameters in the subjectPublicKeyInfo algorithm field" (RFC 5756, 3).
  | some (.ok (.rsa (.oaep (some _)) _)) => [{ section_ := "RFC 5756, 3", what := "a key for RSAES-OAEP has parameters" }]
  | some (.ok (.dsa (some domain) _)) => recommended (!domain.canBeValid) "FIPS 186-4, 4.2" "the parameters of a DSA key are none that its text has"
  | _ => []

/-- What is wrong with how the algorithm of a signature is written: "The parameters for id-alg-unsigned MUST be omitted. The Certificate's signatureValue field MUST be a BIT STRING of length zero" (RFC 9925, 3.1), and for
RSASSA-PKCS1-v1_5 "the parameters MUST be NULL", which those who read don't need to ask for (RFC 4055, 5): with each of its hash functions, MD2 among them (RFC 8017, C). -/
def wrongAlgorithm (own : AlgorithmIdentifier) (signature : List Bool) : List Departure :=
  if own.algorithm = idAlgUnsigned then when (own.parameters.isSome || !signature.isEmpty) "RFC 9925, 3.1" "what is not signed has parameters or a signature"
  -- [RFC 4055: 6/18]
  else when (((pkcs1Algorithms.lookup own.algorithm).isSome && own.parameters.isNone) || own.algorithm = idMd2WithRsa && own.parameters != some nullParameters) "RFC 4055, 5" "the algorithm of an RSA signature is without the parameters NULL"

/-- How many octets the contents of a whole number have. -/
def integerSize (own : Int) : Nat := let n := if own < 0 then (-own - 1).toNat else own.toNat; (if n = 0 then 0 else n.log2 + 1) / 8 + 1

/-- "CAs SHOULD NOT issue certificates that contain OIDs that exceed these requirements": arcs below 2^28, a string of digits and points of at most 100 octets, and at most 20 elements (RFC 5280, B). -/
def isLongIdentifier (own : List Nat) : Bool := own.any (2 ^ 28 ≤ ·) || 20 < own.length || 100 < (".".intercalate (own.map toString)).utf8ByteSize

/-- Whether a name has a string that is no PrintableString and no UTF8String, where its type has the choice: CAs "MUST use either the PrintableString or UTF8String encoding of DirectoryString, with two exceptions" for what they had
before (RFC 5280, 4.1.2.4). -/
def hasOtherStrings (name : Name) : Bool := name.flatten.any fun one => one.type != domainComponent && one.type != emailAddress && match one.string? with
  | some (kind, _) => kind != .printable && kind != .utf8
  | none => false

/-- Where a certificate departs from the profile. -/
def Certificate.departures (own : Certificate) : List Departure :=
  let known := own.all.filterMap fun one => match one.content? with
    | some (.ok content) => some (one, content)
    | _ => none
  -- "The issuer field MUST contain a non-empty distinguished name" (4.1.2.4). No certificate shows whether one of the exceptions for strings holds, so that another string is no departure for sure.
  let wrongTime (isUtc : Bool) (moment : Moment) : Bool := isUtc != decide (moment < momentAt 2050 1 1 0 0 0)
  -- 4.1.2.1: "When extensions are used, as expected in this profile, version MUST be 3"; without them, "the version SHOULD be 2" with a unique identifier and otherwise "SHOULD be 1".
  when (own.extensions.isSome && own.version != 3) "4.1.2.1" "a certificate with extensions is not of version 3"
    ++ recommended (own.extensions.isNone && own.version != (if own.issuerUniqueId.isSome || own.subjectUniqueId.isSome then 2 else 1)) "4.1.2.1" "the version is not the least that the fields need"
  -- 4.1.2.2: "The serial number MUST be a positive integer assigned by the CA to each certificate. […] Conforming CAs MUST NOT use serialNumber values longer than 20 octets."
    ++ when (own.serial ≤ 0) "4.1.2.2" "the serial number is not positive" ++ when (20 < integerSize own.serial) "4.1.2.2" "the serial number has more than 20 octets"
    ++ when (own.innerAlgorithm != own.outerAlgorithm) "4.1.1.2" "the two algorithms of the signature are not the same"
    ++ when own.issuer.isEmpty "4.1.2.4" "the issuer has no name" ++ recommended (hasOtherStrings own.issuer) "4.1.2.4" "a string of the issuer's name is no PrintableString and no UTF8String"
    ++ recommended (hasOtherStrings own.subject) "4.1.2.6" "a string of the subject's name is no PrintableString and no UTF8String"
  -- 4.1.2.5: "CAs conforming to this profile MUST always encode certificate validity dates through the year 2049 as UTCTime; certificate validity dates in 2050 or later MUST be encoded as GeneralizedTime."
    ++ when (wrongTime own.notBefore.1 own.notBefore.2 || wrongTime own.notAfter.1 own.notAfter.2) "4.1.2.5" "a date is in the wrong one of the two types"
  -- 4.1.2.6: "If the subject is a CA […], then the subject field MUST be populated with a non-empty distinguished name", and so for the issuer of a CRL; "If subject naming information is present only in the
  -- subjectAltName extension […], then the subject name MUST be an empty sequence and the subjectAltName extension MUST be critical."
    ++ when (own.subject.isEmpty && (own.isCa || own.keyUsage.any (·.contains .cRLSign))) "4.1.2.6" "a CA or the issuer of a list has no name"
    ++ when (own.subject.isEmpty && own.subjectAltName.isNone) "4.2.1.6" "the certificate names no subject"
  -- "Conforming implementations generating new certificates with electronic mail addresses MUST use the rfc822Name in the subject alternative name extension" (4.1.2.6).
    ++ when (own.subject.flatten.any (·.type = emailAddress) && !(own.subjectAltName.getD []).any fun | .rfc822 _ => true | _ => false) "4.1.2.6" "an address for mail is in the subject's name alone"
  -- 4.1.2.8: "These fields MUST NOT appear if the version is 1", and extensions only if it is 3 (4.1.2.9). "CAs conforming to this profile MUST NOT generate certificates with unique identifiers."
    ++ when ((own.issuerUniqueId.isSome || own.subjectUniqueId.isSome) && own.version = 1) "4.1.2.8" "a certificate of version 1 has a unique identifier"
    ++ when (own.issuerUniqueId.isSome || own.subjectUniqueId.isSome) "4.1.2.8" "the certificate has a unique identifier"
    ++ when ((own.all.map (·.id)).eraseDups.length != own.all.length) "4.2" "an extension is there twice"
  -- "The keyIdentifier field of the authorityKeyIdentifier extension MUST be included in all certificates generated by conforming CAs", but in self-signed ones (4.2.1.1); the subject key identifier "MUST appear in
  -- all conforming CA certificates", and "SHOULD be included in all end entity certificates" (4.2.1.2).
    ++ when (own.version = 3 && own.authorityKeyIdentifier.isNone && !own.isSelfSigned) "4.2.1.1" "there is no authority key identifier"
    ++ when (own.version = 3 && own.subjectKeyIdentifier.isNone) "4.2.1.2" "there is no subject key identifier" own.isCa
  -- "Conforming CAs MUST include this extension in certificates that contain public keys that are used to validate digital signatures on other public key certificates or CRLs" (4.2.1.3).
    ++ when (own.isCa && own.keyUsage.isNone) "4.2.1.3" "a CA's certificate has no key usage"
    ++ recommended (own.all.any fun one => isLongIdentifier one.id) "B" "an object identifier is longer than others have to read"
    ++ wrongKey own.key own.isCa ++ wrongAlgorithm own.outerAlgorithm own.signature ++ (own.issuer ++ own.subject).flatten.flatMap wrongAttribute
    ++ known.flatMap (fun (one, content) => wrongCritical own.isCa (!own.subject.isEmpty) one content ++ wrongContent own content)

/-- What a certificate and the one that it signs have to have in common, of which a self-signed one is both: "In conforming CA certificates, the value of the subject key identifier MUST be the value placed in the key identifier field of the authority key identifier
extension […] of certificates issued by the subject of this certificate" (RFC 5280, 4.2.1.2). -/
def departuresBetween (issuer subject : Certificate) : List Departure :=
  when (match issuer.subjectKeyIdentifier, subject.authorityKeyIdentifier.bind (·.key) with
    | some own, some of => own != of
    | _, _ => false) "4.2.1.2" "the key identifier is not the one that the issuer has"
    -- "When the subject of the certificate is a CA, the subject field MUST be encoded in the same way as it is encoded in the issuer field (Section 4.1.2.4) in all certificates issued by the subject CA" (RFC 5280, 4.1.2.6).
    ++ when (issuer.subject != subject.issuer) "4.1.2.6" "the issuer's name is not written as in its own certificate"

end Crypto.Pkix
