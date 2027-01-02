import Crypto.Cms.Advanced
import Crypto.Cms.Enveloped
import Crypto.Test.Tsp

/-!
# What is signed beside a content, at its limits

Algorithms that are signed (RFC 6211), what a message brings about revocation (RFC 5940), each attribute of an advanced signature (EN 319 122-1, 5; RFC 2985, 5) with one thing in it changed, and what is known of a certificate by several lists and answers.
-/

namespace Crypto.Test.Advanced

open Crypto.Asn1 hiding Token
open Crypto.Ber
open Crypto.Pkix hiding Attribute Content attributeOf
open Crypto.Cms
open Crypto.Test.Certificates (certificate identifier sequence setOf element extension utf8 whole name ofCa ofEntity basic ce)
open Crypto.Test.Tsp (root writer keyOf sha512 ed25519 one listOf failsBy)

/-- Whether all of these hold. -/
private def every (all : List Bool) : Bool := all.all id

private def data : ByteArray := "what is signed".toUTF8
private def octetString' (own : String) : ByteArray := element 4 own.toUTF8
private def ia5 (own : String) : ByteArray := element 22 own.toUTF8
private def sha256 : AlgorithmIdentifier := { algorithm := Rsa.DigestAlgorithm.sha256.oid }
private def now : Moment := momentAt 2027 1 15 0 0 0

private def typed (type : List Nat) (values : List ByteArray) : ByteArray := sequence [identifier type, setOf values]
/-- A certificate of attributes, whose signature says nothing here: of version 2 (RFC 3281, B), or of version 1 (RFC 5652, 12.2), which has no number of its own. -/
private def ofAttributes (isV2 : Bool := true) : ByteArray :=
  let holder := element 0xA4 (name "Holder")
  let authority := sequence [element 0xA4 (name "Authority")]
  let times := sequence [element 24 "20260101000000Z".toUTF8, element 24 "20280101000000Z".toUTF8]
  sequence [sequence ((if isV2 then [whole 1, sequence [element 0xA1 holder], element 0xA0 authority] else [element 0xA1 (sequence [holder]), authority]) ++ [Certificates.algorithm, whole 7, times, sequence [typed [1, 2, 3] [utf8 "x"]]]), Certificates.algorithm, element 3 ⟨#[0, 1]⟩]

/-! ## Algorithms (RFC 6211) -/

/-- spec 063 FR20: the copy of both algorithms (RFC 6211, 2 and 3): right, other ones, one too many, twice, where nobody has signed it, and the same algorithms in another encoding. -/
def protection_cases (_ : Unit) : Bool :=
  let signer : Signer := { identifier := .subjectKey (ofNatBE 4 7), key := keyOf 3, digestAlgorithm := sha512, signatureAlgorithm := ed25519 }
  let ofPair (own : AlgorithmProtection) : List Attribute := (own.attribute.toOption).toList
  let right : AlgorithmProtection := { digest := sha512, signature := some ed25519 }
  let signed (attributes : List Attribute) (unsigned : Option (List Attribute) := none) : Result Unit := do
    let info ← { signer with attributes := some attributes, unsignedAttributes := unsigned }.sign (some idData) data
    info.verify (some idData) data ((keyOf 3).publicKey?.getD (.ed25519 .empty))
  let raw (own : ByteArray) : List Attribute := [{ type := idAlgorithmProtection, values := [own] }]
  let named (own : AlgorithmIdentifier) (tag : UInt8 := 0x30) : ByteArray := element tag (identifier own.algorithm)
  -- A code over attributes, which has its own pair.
  let mac : AlgorithmIdentifier := { algorithm := idHmacSha1 }
  let coded (attributes : List Attribute) : Result ByteArray := do
    let key := ofNatBE 16 (2 ^ 99 + 5)
    (← AuthenticatedData.make data key mac [.symmetric (ofNatBE 2 5) (ofNatBE 16 9) (.of .aes 16 false) .empty] (some (sha256, attributes))).verify key
  let pss (own : List UInt8) : AlgorithmIdentifier := { algorithm := idRsassaPss, parameters := some ⟨own.toArray⟩ }
  let other (own : List UInt8) : AlgorithmIdentifier := { algorithm := [1, 2, 3], parameters := some ⟨own.toArray⟩ }
  every [
    (signed (ofPair right)).toBool, (signed (ofPair { right with digest := { sha512 with parameters := some nullParameters } })).toBool,
    failsBy (signed (ofPair { right with digest := sha256 })) "RFC 6211, 3.1", failsBy (signed (ofPair { right with signature := some { algorithm := idEd448 } })) "RFC 6211, 3.1", failsBy (signed (ofPair { digest := sha512, mac := some mac })) "RFC 6211, 3.1",
    failsBy ({ digest := sha512 } : AlgorithmProtection).write "RFC 6211, 2", failsBy { right with mac := some mac }.write "RFC 6211, 2", failsBy (signed (raw (sequence [named sha512]))) "RFC 6211, 2",
    (signed (raw (sequence [named sha512, named ed25519 0xA1]))).toBool, failsBy (signed (raw (sequence [named sha512, named ed25519 0xA1, named mac 0xA2]))) "RFC 6211, 2",
    failsBy (signed (ofPair right ++ ofPair right)) "RFC 6211, 2", failsBy (signed ((ofPair right).map fun one => { one with values := one.values ++ one.values })) "RFC 6211, 2", failsBy (signed ((ofPair right).map fun one => { one with values := [] })) "RFC 6211, 2",
    failsBy (signed [] (some (ofPair right))) "RFC 6211, 2",
    (coded (ofPair { digest := sha256, mac := some mac })).toBool, failsBy (coded (ofPair { digest := sha512, mac := some mac })) "RFC 6211, 3.2", failsBy (coded (ofPair { digest := sha256, mac := some { algorithm := [1, 2, 3] } })) "RFC 6211, 3.2",
    failsBy (coded (ofPair { digest := sha256, signature := some ed25519 })) "RFC 6211, 3.2",
    -- A salt of 20 octets is the default (RFC 4055, 3.1), and lengths can be longer than they need to be.
    sameAlgorithm (pss [0x30, 0]) (pss [0x30, 5, 0xA2, 3, 2, 1, 20]), !sameAlgorithm (pss [0x30, 0]) (pss [0x30, 5, 0xA2, 3, 2, 1, 32]), sameAlgorithm (other [0x30, 3, 2, 1, 5]) (other [0x30, 0x81, 3, 2, 1, 5]), !sameAlgorithm (other [0x30, 3, 2, 1, 5]) (other [0x30, 3, 2, 1, 6]),
    !sameAlgorithm (other [0x30, 0]) { algorithm := [1, 2, 3] }, sameAlgorithm (other [5, 0]) { algorithm := [1, 2, 3] }, !sameAlgorithm sha256 sha512, !sameAlgorithm (other [0x30]) (other [0x31]),
    -- The places (RFC 5652, 11.1 to 11.4; RFC 6211, 2).
    [idContentType, idMessageDigest, idSigningTime, idAlgorithmProtection].all fun type =>
      let it : List Attribute := [{ type, values := [] }]
      [AttributePlace.signed, .authenticated].all (fun place => (misplacedIn place it).isNone) && [AttributePlace.unsigned, .unauthenticated, .unprotected].all fun place => (misplacedIn place it).isSome,
    [AttributePlace.signed, .unsigned, .authenticated, .unauthenticated, .unprotected].all fun place => (misplacedIn place [{ type := idCountersignature, values := [] }]).isNone == (place == .unsigned),
    failsBy (EncryptedData.make data (ofNatBE 16 1) (.of (.of128 .aes 16) (ofNatBE 16 3)) idData (some [{ type := idCountersignature, values := [] }])) "RFC 5652, 11.4"]

/-! ## Revocation (RFC 5940) -/

/-- A responder of the root, and its answer for the writer's certificate, known since a time and made at another. -/
private def answerOf (status : Ocsp.CertStatus := .good) (known made : Moment := now) (next : Option Moment := some (now + 100)) : Option Ocsp.BasicResponse := do
  let responder : Ocsp.Responder := { issuer := root, signer := root, key := keyOf 1, algorithms := [ed25519], thisUpdate := known, includesSigner := false }
  let id ← (Ocsp.CertId.of .sha256 writer root).toOption
  let own ← (responder.sign [{ id, status, thisUpdate := known, nextUpdate := next }] [] ed25519 made).toOption
  match ((Ocsp.Response.basic own).write >>= Ocsp.Response.read).toOption with
  | some (.basic own) => some own
  | _ => none

/-- spec 063 FR12: what a message brings beside lists: answers of OCSP, also by themselves, and exchanges of SCVP, each broken once (RFC 5940, 3 and 4), and other formats. -/
def revocation_information_cases (_ : Unit) : Bool :=
  let of (format : List Nat) (own : ByteArray) : Bool × ByteArray := (false, sequence [identifier format, own])
  let answer : Result Ocsp.Response := match answerOf with | some own => .ok (.basic own) | none => .error ⟨"", ""⟩
  let bare : ByteArray := ((answer >>= (·.write)).toOption.bind fun own => match (readTree own.toList).toOption with
    | some (.constructed _ _ [_, .constructed _ _ [.constructed _ _ [_, .primitive _ _ basic]]]) => some ⟨basic.toArray⟩
    | _ => none).getD .empty
  let read (own : Bool × ByteArray) : Result OtherInformation := OtherInformation.read own.2
  let isResponse (own : Result OtherInformation) : Bool := match own with | .ok (.response own) => own.responses.length = 1 | _ => false
  let message (lists : List (Bool × ByteArray)) : Option SignedData := match ((Message.signed (SignedData.ofMaterial { lists := some lists })).write >>= Message.read).toOption with
    | some (.signed own) => some own
    | _ => none
  -- An exchange of SCVP (RFC 5912, 11): the status, a reference to the request, and who has signed the response.
  let scvp (status : ByteArray := sequence []) (reference : List ByteArray := []) : ByteArray := sequence ([whole 1, whole 0, element 24 "20270115000000Z".toUTF8, status] ++ reference)
  let signer : Signer := { identifier := .issuerAndSerial root.issuer root.serial, key := keyOf 1, digestAlgorithm := sha512, signatureAlgorithm := ed25519 }
  let signed (content : ByteArray) (signers : List Signer := [signer]) (type : List Nat := idScvpResponse) : ByteArray := ((SignedData.make content signers type >>= fun own => (Message.signed own).write).toOption).getD .empty
  let policy := sequence [sequence [identifier [1, 2, 3]]]
  let query := sequence [element 0xA0 (element 0xA1 (octetString' "hash" ++ sequence [sequence [element 0xA4 (name "Root")], whole 5])), sequence [identifier [1, 3, 6, 1, 5, 5, 7, 17, 1]], policy]
  -- A request by itself and a signed one, and messages that have none.
  let bare' (type : List Nat) (content : ByteArray) : ByteArray := (((Message.other type content).write).toOption).getD .empty
  let request := bare' idScvpRequest (sequence [query])
  let exchangeOf (request : Option ByteArray) (response : ByteArray) : Result OtherInformation := read (of idRiScvp (sequence ((request.map (element 0xA0)).toList ++ [response])))
  let exchange (response : ByteArray) (hasRequest : Bool := true) : Result OtherInformation := exchangeOf (if hasRequest then some request else none) response
  let isExchange (own : Result OtherInformation) (hasRequest : Bool) : Bool := match own with | .ok (.exchange own) => own.request.isSome == hasRequest && own.response.signers.length = 1 | _ => false
  every [
    isResponse ((answer >>= ocspForMessage) >>= read), isResponse (read (of Ocsp.idBasic bare)), failsBy (ocspForMessage (.error .tryLater)) "RFC 5940, 3",
    failsBy (read (of idRiOcspResponse (((Ocsp.Response.error .tryLater).write).toOption.getD .empty))) "RFC 5940, 3", failsBy (read (of idRiOcspResponse (((Ocsp.Response.other [1, 2, 3] bare).write).toOption.getD .empty))) "spec 063 FR18",
    (read (of idRiOcspResponse (sequence []))).toOption.isNone, (match read (of [1, 2, 3] (whole 5)) with | .ok (.other format) => format == [1, 2, 3] | _ => false),
    -- A whole message, which has version 5 by them, and what somebody judges by with it; what can't be read says nothing.
    ((answer >>= ocspForMessage).toOption.bind fun own => message (own :: of idRiOcspResponse (sequence []) :: (listOf 3 none).map fun one => (true, one.encoded))).any fun own =>
      own.version = 5 && (let evidence := ({} : Evidence).withMaterial own.material; evidence.responses.length = 1 && evidence.lists.length = 1 && own.material.otherInformation.toOption.isNone),
    isExchange (exchange (signed scvp)) true, failsBy (exchange (signed scvp) false) "RFC 5940, 4", isExchange (exchange (signed (scvp (reference := [element 0xA1 (element 0xA1 query)]))) false) false,
    failsBy (exchange (signed (scvp (reference := [element 0xA1 (element 0xA0 (octetString' "hash"))]))) false) "RFC 5940, 4", failsBy (exchange (signed (scvp (sequence [element 10 ⟨#[10]⟩])))) "RFC 5940, 4",
    failsBy (exchange request) "RFC 5940, 4", failsBy (exchange (signed scvp [])) "RFC 5940, 4", failsBy (exchange (signed scvp [signer] [1, 2, 3])) "RFC 5940, 4",
    isExchange (exchangeOf (some (signed (sequence [query]) [signer] idScvpRequest)) (signed scvp)) true, (exchangeOf (some (bare' idScvpRequest (sequence []))) (signed scvp)).toOption.isNone,
    [((Message.data data).write.toOption).getD .empty, bare' idScvpResponse (sequence [query]), signed (sequence [query]) [signer] idData].all fun request => failsBy (exchangeOf (some request) (signed scvp)) "RFC 5940, 4",
    -- Certificates of attributes of both versions, by which the message has its own (RFC 5652, 5.1 and 10.2.2).
    [(CertificateKind.attributeV1, ofAttributes false, 3), (.attributeV2, ofAttributes, 4)].all fun (kind, own, version) => match ((Message.signed (SignedData.ofMaterial { certificates := some [(kind, own)] })).write >>= Message.read).toOption with
      | some (.signed message) => message.version = version && message.material.certificates == some [(kind, own)] && (message.material.x509.toOption.any (·.isEmpty))
      | _ => false]

/-! ## Attributes (EN 319 122-1, 5) -/

/-- spec 063 FR20: every attribute of EN 319 122-1, 5 and of RFC 2985, 5.3 and 5.6 as it has to be, and with one thing in it that it must not have. -/
def attribute_cases (_ : Unit) : Bool :=
  let info (signed : List Attribute) (unsigned : Option (List Attribute) := none) (signature : ByteArray := .empty) : SignerInfo :=
    { version := 1, signer := .subjectKey .empty, digestAlgorithm := sha256, signedAttributes := some signed, signatureAlgorithm := ed25519, signature, unsignedAttributes := unsigned }
  let of (kind : Advanced) (value : ByteArray) : List Attribute := [{ type := kind.oid, values := [value] }]
  let facts (signed : List Attribute) (unsigned : Option (List Attribute) := none) (isCounter : Bool := false) : Result AdvancedFacts := (info signed unsigned).advancedFacts data isCounter
  let has (kind : Advanced) (value : ByteArray) (is : AdvancedFacts → Bool) : Bool := (facts (of kind value)).toOption.any is
  let wrong (kind : Advanced) (value : ByteArray) (rule : String) : Bool := failsBy (facts (of kind value)) s!"EN 319 122-1, {rule}"
  let text (own : String) : List Nat := own.toList.map (·.toNat)
  -- Where somebody signed, and as whom.
  let country := element 0xA0 (utf8 "France")
  let claimed (all : List ByteArray) : ByteArray := element 0xA0 (sequence all)
  let assertions (all : List ByteArray) : ByteArray := element 0xA2 (sequence all)
  -- A policy, whose document is `data`.
  let hashed (digest : ByteArray) : ByteArray := sequence [sequence [identifier sha256.algorithm], element 4 digest]
  let policy (digest : ByteArray := Hash.sha256.digest data) (qualifiers : List ByteArray := []) : ByteArray := sequence ([identifier [1, 2, 3], hashed digest] ++ if qualifiers.isEmpty then [] else [sequence qualifiers])
  let notice (own : List ByteArray) : ByteArray := sequence [identifier idPolicyNotice, sequence own]
  let isQualified (own : ByteArray) (is : PolicyQualifier) : Bool := has .policy (policy (qualifiers := [own])) fun facts => facts.policy.any (·.qualifiers == [is])
  let store (document : ByteArray) : Option (List Attribute) := some [{ type := idPolicyStore, values := [sequence [identifier [1, 2, 4], document]] }]
  let unsure (own : ByteArray) : Bool := (facts (of .policy (policy (qualifiers := [own])))).toOption.isNone
  let medium (own : String) : Bool := has .mimeType (utf8 own) fun facts => facts.mimeType == some own
  every [
    -- 5.2.3
    has .commitment (sequence [identifier [1, 2, 3]]) (·.commitment.any fun own => own.id = [1, 2, 3] && own.qualifiers.isEmpty), has .commitment (sequence [identifier [1, 2, 3], sequence [sequence [identifier [1, 2, 4], utf8 "x"]]]) (·.commitment.any (·.qualifiers == [([1, 2, 4], some (utf8 "x"))])),
    wrong .commitment (sequence [identifier [1, 2, 3], sequence []]) "D",
    -- 5.2.4.1 and 5.2.4.2
    has .hints (sequence [utf8 "a", identifier idData]) (·.hints.any (·.description == some (text "a"))), has .hints (sequence [identifier [1, 2, 3]]) (·.hints.any (·.type == [1, 2, 3])), wrong .hints (sequence [identifier idData]) "5.2.4.1", failsBy (facts (of .hints (sequence [element 12 ⟨#[0xC0]⟩, identifier idData]))) "RFC 5035, A",
    failsBy (facts (of .hints (sequence [identifier [1, 2, 3]])) none true) "EN 319 122-1, 5.2.4.1", failsBy (facts (of .mimeType (utf8 "a/b")) none true) "EN 319 122-1, 5.2.4.2",
    ["application/pdf", "text/plain; charset=\"us-ascii\"", "a/b", "Content-Type: application/pdf\nContent-Transfer-Encoding: base64", "Mime-Version: 1.0\r\ncontent-type: text/plain\r\n"].all medium,
    ["", "pdf", "a/", "/b", "a /b", "a/b c", "Content-Description: a/b", "Content-Type: pdf"].all fun own => wrong .mimeType (utf8 own) "5.2.4.2",
    -- 5.2.5
    has .location (sequence [country]) (·.location.any fun own => own.country == some (text "France") && own.locality.isNone), has .location (sequence [element 0xA1 (utf8 "Paris"), element 0xA2 (sequence [utf8 "a", utf8 "b"])]) (·.location.any fun own => own.locality == some (text "Paris") && own.address == some [text "a", text "b"]),
    wrong .location (sequence []) "5.2.5", wrong .location (sequence [element 0xA2 (sequence [])]) "D", wrong .location (sequence [element 0xA2 (sequence (List.replicate 7 (utf8 "a")))]) "D",
    -- 5.2.6
    wrong .signer (sequence []) "5.2.6.1", wrong .signer (sequence [element 0xA1 (sequence [])]) "5.2.6.1", wrong .signer (sequence [assertions []]) "5.2.6.1",
    has .signer (sequence [claimed [typed [1, 2, 3] [utf8 "x"], typed idClaimedSaml [octetString' "<a/>"]]]) (·.signer.any (·.claimed.length = 2)), wrong .signer (sequence [claimed [typed idClaimedSaml [octetString' "a", octetString' "b"]]]) "5.2.6.2",
    (facts (of .signer (sequence [claimed [typed idClaimedSaml [utf8 "a"]]]))).toOption.isNone, failsBy (facts [{ type := idClaimedSaml, values := [octetString' "<a/>"] }]) "EN 319 122-1, 5.2.6.2",
    has .signer (sequence [assertions [sequence [identifier idSignedSaml, octetString' "<a/>"], sequence [identifier [1, 2, 3]]]]) (·.signer.any fun own => own.assertions.length = 2 && own.claimed.isEmpty), wrong .signer (sequence [assertions [sequence [identifier idSignedSaml]]]) "5.2.6.3",
    has .signer (sequence [element 0xA1 (sequence [element 0xA0 ofAttributes, element 0xA1 (sequence [identifier [1, 2, 3], utf8 "x"])])]) (·.signer.any fun own => own.certificates == [ofAttributes] && own.otherCertificates == [([1, 2, 3], some (utf8 "x"))]),
    -- 5.2.9
    has .policy policy (·.policy.any fun own => own.id = [1, 2, 3] && own.digest = some (Hash.sha256.digest data) && (own.isOf data).toBool && failsBy (own.isOf .empty) "EN 319 122-1, 5.2.9.1"), wrong .policy nullParameters "5.2.9.1",
    [zeros 0, zeros 1, zeros 32, zeros 99].all fun own => has .policy (policy own) (·.policy.any fun own => own.digest.isNone && (own.isOf .empty).toBool),
    isQualified (sequence [identifier idPolicyUri, ia5 "http://a/"]) (.uri "http://a/"), isQualified (sequence [identifier idPolicySpecification, identifier [1, 2, 5]]) (.specification (.id [1, 2, 5])), isQualified (sequence [identifier idPolicySpecification, ia5 "http://b/"]) (.specification (.uri "http://b/")),
    isQualified (notice [sequence [utf8 "Org", sequence [whole 1, whole 2]], element 30 ⟨#[0, 0x41]⟩]) (.notice (some (text "Org", [1, 2])) (some (text "A"))), isQualified (notice []) (.notice none none),
    unsure (notice [utf8 (String.ofList (List.replicate 201 'a'))]), !unsure (notice [utf8 (String.ofList (List.replicate 200 'a'))]), unsure (sequence [identifier [1, 2, 3], ia5 "a"]), unsure (sequence [identifier idPolicyUri]),
    -- 5.2.10
    (facts (of .policy policy) (store (element 4 data))).toOption.any (·.policyStore.any fun own => own.specification == .id [1, 2, 4] && own.document.toOption == some data), failsBy (facts (of .policy policy) (store (element 4 .empty))) "EN 319 122-1, 5.2.9.1",
    (facts (of .policy policy) (store (ia5 "file:///a"))).toOption.any (·.policyStore.any fun own => match own.document with | .error uri => uri == "file:///a" | .ok _ => false), failsBy (facts ((store (element 4 data)).getD [])) "EN 319 122-1, 5.2.10",
    -- 5.2.8, 5.2.11 and 5.2.12
    (let token := (Tsp.answer { imprint := .of data, wantsCertificate := true }).token.getD .empty
     has .contentStamp token (·.contentStamp.any (·.info.time.second = Tsp.then_)) && failsBy ((info (of .contentStamp token)).advancedFacts .empty) "RFC 3161, 2.2"),
    (let link := (facts (of .reference (sequence [identifier idData, octetString' "here", octetString' "signature"]))).toOption.bind (·.reference)
     let isOf (type : List Nat) (name signature : String) : Option Bool := link.bind fun own => (own.isOf type (info (of .identifier (octetString' name)) none signature.toUTF8)).toOption
     isOf idData "here" "signature" == some true && isOf idDigestedData "here" "signature" == some false && isOf idData "there" "signature" == some false && isOf idData "here" "another" == some false),
    -- Each of them has to be signed, and has one value.
    Advanced.all.all fun kind => failsBy (facts [] (some (of kind .empty))) s!"EN 319 122-1, {kind.section_}" && failsBy (facts ((of kind .empty).map fun one => { one with values := [.empty, .empty] })) s!"EN 319 122-1, {kind.section_}",
    -- 5.2.2 and 5.3
    (let named (policies : Option (List (List Nat))) : List Attribute := (SigningCertificate.write { certificates := [.of writer], policies }).toOption.toList.map fun own => { type := idSigningCertificateV2, values := [own] }
     (facts (named none)).toBool && failsBy (facts (named (some [[1, 2, 3]]))) "EN 319 122-1, 5.2.2"),
    -- The issuer is a hint, and the hash is what binds.
    (let other : CertificateId := { CertificateId.of writer with issuerSerial := some ([.directory root.issuer], 6) }
     other.isOf writer (byHash := true) && !other.isOf writer && !({ other with digest := Hash.sha256.digest data } : CertificateId).isOf writer (byHash := true) &&
      (allowedBy [{ certificates := [.of root, other] }] [writer, root] (byHash := true)).map (·.serial) == [writer.serial, root.serial] && (allowedBy [{ certificates := [.of root, other] }] [writer, root]).map (·.serial) == [root.serial]),
    (let stamps (counts : List Nat) : SignerInfo := info [] (some (counts.map fun n => { type := Tsp.idTimeStampToken, values := List.replicate n .empty }))
     ((stamps [1, 2, 0, 1]).withSingleStamps.unsignedAttributes.getD []).length = 2 && (Tsp.stampsOn (stamps [1, 2, 0, 1])).length = 4),
    -- RFC 2985, 5.3 and 5.6
    [(idRandomNonce, element 4 (zeros 4)), (idSequenceNumber, whole 1), (idSigningDescription, utf8 "a"), (idCapabilities, sequence [sequence [identifier [1, 2, 3]], sequence [identifier [1, 2, 4], whole 128]])].all fun (type, value) => (facts [{ type, values := [value] }]).toBool && !(facts [{ type, values := [value, value] }]).toBool,
    failsBy (facts [{ type := idRandomNonce, values := [element 4 (zeros 3)] }]) "RFC 2985, 5.3.4", failsBy (facts [{ type := idSequenceNumber, values := [whole 0] }]) "RFC 2985, 5.3.5", (facts [{ type := idSigningDescription, values := [whole 0] }]).toOption.isNone,
    [sequence [], setOf [sequence [identifier [1, 2, 3]]], sequence [whole 1], sequence [sequence [whole 1]], sequence [sequence [identifier [1, 2, 3], whole 1, whole 2]]].all fun own => failsBy (facts [{ type := idCapabilities, values := [own] }]) "RFC 5911, 2"]

/-! ## Good, bad or unknown -/

/-- spec 063 FR12: what somebody knows of a certificate by several lists and answers, of which the newest says most, and a check that comes out good, bad or unknown (RFC 5280, 6.1 and 6.3; RFC 6960, 3.2). -/
def judgment_cases (_ : Unit) : Bool :=
  let signer := writer
  let good := answerOf
  let trusted : List Anchored := (TrustAnchor.ofCertificate root).toList.map fun anchor => { anchor, certificate := some root }
  let evidence (lists : List RevocationList) (responses : List (Option Ocsp.BasicResponse) := []) : Evidence := { anchors := trusted, lists, responses := responses.filterMap id }
  let bare := evidence []
  let unasked := { bare with takesUnknown := true }
  let at_ : Moment := momentAt 2026 6 15 0 0 0
  let judged (own : Evidence) (when_ : When := .now at_) (certificate : Pkix.Certificate := signer) : String := match own.judge fun own => own.path when_ certificate with
    | .good _ => "good"
    | .bad why => s!"bad: {why.rule}"
    | .unknown why => s!"unknown: {why.rule}"
  let revoked := "bad: RFC 5280, 6.1.3 a 3"
  let nobodyKnows := "unknown: RFC 5280, 6.1.3 a 3"
  -- Lists of the writer's certificate and of another one, and answers, all about June 15, 2026.
  let list (serial : Nat) (from_ : String := "260614000000Z") (to : String := "260620000000Z") := listOf serial (some 1) from_ to "260601000000Z"
  let answer (status : Ocsp.CertStatus) (known : Moment := at_ - 3600) (made : Moment := at_ - 3600) (next : Option Moment := some (at_ + 3600)) := answerOf status known made next
  let gone : Ocsp.CertStatus := .revoked (at_ - 7200) (some .keyCompromise)
  let strange := sequence [identifier [1, 2, 3]]
  let middle (key : ByteArray := Certificates.keyInfo 2) (serial : Nat := 2) : Pkix.Certificate := one (certificate serial "Root" "Middle" 1 2 [basic true, ofCa] (key := key))
  let below (inner outer : ByteArray := Certificates.algorithm) : Pkix.Certificate := one (certificate 7 "Middle" "Low" 2 3 [ofEntity] (inner := inner) (outer := outer))
  every [
    good.isSome, judged (evidence (list 3)) == "good", judged (evidence (list 5)) == revoked, judged bare == nobodyKnows, judged unasked == "good",
    judged (evidence (list 3)) (.now (momentAt 2026 7 2 0 0 0)) == "bad: RFC 5280, 6.1.3 a 2", judged { evidence (list 3) with anchors := [] } == "unknown: spec 063 FR11",
    -- What is wrong says more than what nobody knows, and an algorithm that isn't here is none that is wrong.
    judged bare (.now (momentAt 2026 7 2 0 0 0)) == "bad: RFC 5280, 6.1.3 a 2", judged { unasked with certificates := [middle] } (certificate := below strange strange) == "unknown: spec 063 FR18",
    judged { unasked with certificates := [middle (sequence [strange, element 3 ⟨#[0, 1]⟩])] } (certificate := below) == "unknown: spec 063 FR18", judged { unasked with certificates := [middle] } (certificate := below strange) == "bad: RFC 5280, 4.1.1.2",
    -- Of two paths, one of which needs an algorithm that isn't here and the other is wrong, nobody can say.
    judged { unasked with certificates := [middle (Certificates.keyInfo 9) 4, middle (sequence [strange, element 3 ⟨#[0, 1]⟩])] } (certificate := below) == "unknown: spec 063 FR18",
    -- Answers: the newest, in whatever order they come, and one that says nothing of the certificate.
    judged (evidence [] [answer .good]) == "good", judged (evidence [] [answer gone]) == revoked, judged (evidence [] [answer .unknown]) == nobodyKnows, judged (evidence [] [answer .unknown, answer .good (at_ - 7200)]) == "good",
    [id, List.reverse].all fun order => judged (evidence [] (order [answer .good (at_ - 7200), answer gone])) == revoked && judged (evidence [] (order [answer .good, answer gone (at_ - 7200)])) == "good" && judged (evidence [] (order [answer .good, answer gone])) == revoked,
    -- Lists: the newest as well; and a list that is newer than the answer comes before it.
    [id, List.reverse].all fun order => judged (evidence (order (list 3 "260613000000Z" ++ list 5))) == revoked && judged (evidence (order (list 5 "260613000000Z" ++ list 3))) == "good",
    judged (evidence (list 5) [answer .good]) == "good", judged (evidence (list 5 "260614233000Z") [answer .good]) == revoked, judged (evidence (list 3 "260614233000Z") [answer gone]) == "good", judged (evidence (listOf 5 (some 1) "260614233000Z" "260620000000Z" "260601000000Z" |>.map fun own => { own with issuer := [] }) [answer .good]) == "good",
    -- An answer without an end, a list without one.
    judged (evidence [] [answer .good (at_ - 86400) (at_ - 86400) none]) == "good", judged { evidence [] [answer .good (at_ - 86400) (at_ - 86400) none] with mostAgeWithoutNext := some 86400 } == "good", judged { evidence [] [answer .good (at_ - 86401) (at_ - 86401) none] with mostAgeWithoutNext := some 86400 } == nobodyKnows,
    judged { evidence [] [answer .good (at_ - 86401) (at_ - 86401)] with mostAgeWithoutNext := some 86400 } == "good",
    -- For a time in the past an answer of before counts only for who takes it, and if it held then; one of after the certificate's end never does.
    (let before := evidence [] [answer .good (at_ - 7200) (at_ - 7200) (some (at_ + 1))]
     judged before (.stamped at_) == nobodyKnows && judged before { When.stamped at_ with takesEarlier := true } == "good" && judged (evidence [] [answer .good (at_ - 7200) (at_ - 7200) (some (at_ - 1))]) { When.stamped at_ with takesEarlier := true } == nobodyKnows),
    (let after := evidence [] [answer .good (at_ + 7200) (at_ + 7200) none]
     judged after (.stamped at_) == "good" && judged after (.now at_) == nobodyKnows && judged after { When.stamped at_ with madeBy := some (at_ + 7199) } == nobodyKnows && judged after { When.stamped at_ with madeBy := some (at_ + 7200) } == "good"),
    judged (evidence [] [answer .good (momentAt 2026 7 1 0 0 1) (momentAt 2026 7 1 0 0 1) none]) (.stamped at_) == nobodyKnows]

end Crypto.Test.Advanced
