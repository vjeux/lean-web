import Crypto.Test.Rsa
import Crypto.Test.Tsp
import Pdf.Interactive.Verifier
import Pdf.Run.Signatures
import Pdf.SignedTest

/-!
# Signatures that are made and verified (ISO 32000-2, 12.8.3 to 12.8.5)

Each format with what it asks for, and then one thing in it otherwise; certificates at a time, by lists and answers; and whole documents that somebody has signed, stamped and changed. The keys, certificates and stamps are those of `Crypto.Test.Tsp`: a signer whose certificate ended on July 1, 2026, and an authority for stamps whose certificate ended
with 2027. Lean's interpreter takes too long for these signatures, so `lean-web-pdf` has them by name, and the suite `pdf/signatures` asks for each.
-/

namespace Pdf.Run.VerifierTest

open Signature
open Crypto (zeros)
open Crypto.Cms (SignedData SignerInfo Message)
open Crypto.Test.Certificates (certificate identifier sequence setOf element extension utf8 whole name ofCa ofEntity basic usage)
open Crypto.Test.Tsp (root writer stamper keyOf sha512 ed25519 one listOf then_ purposes authority)
open Protocol (Json)

private def every (all : List Bool) : Bool := all.all id

/-- What a verdict says: `valid`, or `invalid` or `unknown` by a rule. -/
private def says (own : Verdict) (wanted : String) : Bool := match own with
  | .valid => wanted == "valid"
  | .invalid why => wanted.startsWith "invalid " && why.startsWith ((wanted.drop 8).toString ++ ":")
  | .unknown why => wanted.startsWith "unknown " && why.startsWith ((wanted.drop 8).toString ++ ":")

private def data : ByteArray := "the bytes of a document".toUTF8

/-! ## Messages -/

private def signer (attributes : List Crypto.Cms.Attribute := []) (certificate : Crypto.Pkix.Certificate := writer) (key : Nat := 3) : Crypto.Cms.Signer :=
  { identifier := .issuerAndSerial certificate.issuer certificate.serial, key := keyOf key, digestAlgorithm := sha512, signatureAlgorithm := ed25519, attributes := some attributes }
private def materialOf (all : List Crypto.Pkix.Certificate) : Crypto.Cms.Material := { certificates := some (all.map fun one => (.certificate, one.encoded)) }
private def written (own : Crypto.Asn1.Result SignedData) : ByteArray := ((own >>= fun own => (Message.signed own).write).toOption).getD .empty
private def message (signers : List Crypto.Cms.Signer) (content : ByteArray := data) (isExternal : Bool := true) (material : Crypto.Cms.Material := materialOf [writer]) (type : List Nat := Crypto.Cms.idData) : ByteArray :=
  written (SignedData.make content signers type isExternal material)
/-- The same with something done to its signatures. -/
private def changedMessage (signers : List Crypto.Cms.Signer) (change : SignerInfo → SignerInfo) (material : Crypto.Cms.Material := materialOf [writer]) : ByteArray :=
  written (do let own ← SignedData.make data signers Crypto.Cms.idData true material; return { own with signers := own.signers.map change })

private def naming (certificate : Crypto.Pkix.Certificate := writer) (hash : Crypto.Rsa.DigestAlgorithm := .sha256) : List Crypto.Cms.Attribute := ((Crypto.Cms.signingCertificateAttribute certificate hash).toOption).toList
private def attribute' (type : List Nat) (value : ByteArray) : Crypto.Cms.Attribute := { type, values := [value] }

/-- A stamp of some bytes, by the authority or by another one. -/
private def tokenOf (stamped : ByteArray) (by_ : Crypto.Tsp.Authority := authority) (time : Int := then_) (wantsCertificate : Bool := true) : ByteArray :=
  ((Crypto.Test.Tsp.answer { imprint := .of stamped, wantsCertificate } by_ (some { second := time })).token).getD .empty

/-- spec 070 FR16: each format of a signature as it has to be, and with one thing otherwise (12.8.3.2, 12.8.3.3.1, 12.8.3.4.3, 12.8.5.2 and table 260). -/
def formats_of_signatures (_ : Unit) : Bool :=
  let of (format : SignatureFormat) (contents : ByteArray) (wanted : String) (signed : ByteArray := data) (certificates : List ByteArray := []) (trust : Trust := {}) : Bool := says (trust.verifier.signature format contents certificates signed) wanted
  let plain := message [signer]
  let digest := Crypto.Hash.sha1.digest data
  let advanced (attributes : List Crypto.Cms.Attribute := []) := message [signer (naming ++ attributes)]
  let other := one (certificate 5 "Root" "Writer" 1 3 [ofEntity])
  -- The right hash beside another issuer, which is a hint in EN 319 122-1, 5.2.2 and no more.
  let hinted : List Crypto.Cms.Attribute := ((Crypto.Cms.SigningCertificate.write { certificates := [{ Crypto.Cms.CertificateId.of writer with issuerSerial := some ([.directory stamper.subject], 99) }] }).toOption).toList.map (attribute' Crypto.Cms.idSigningCertificateV2)
  -- PKCS #1 with a key of 508 bits, in which SHA-384 has no room.
  let rsa := (((Crypto.Pkix.PublicKey.rsa .any Crypto.Test.Rsa.pub).info >>= Crypto.Pkix.SubjectPublicKeyInfo.write).toOption).getD .empty
  let ofRsa := certificate 7 "Root" "Writer" 1 0 [ofEntity] (key := rsa)
  let bare (digest : Crypto.Rsa.DigestAlgorithm) : ByteArray := element 4 ((Crypto.Rsa.pkcs1Sign Crypto.Test.Rsa.key digest data).getD .empty)
  let policy := sequence [identifier [1, 2, 3], sequence [sequence [identifier Crypto.Rsa.DigestAlgorithm.sha256.oid], element 4 (Crypto.Hash.sha256.digest data)]]
  let known (own : KnownPolicy) : Trust := { policies := [own] }
  let ofPolicy := advanced [attribute' Crypto.Cms.Advanced.policy.oid policy]
  let stamp := tokenOf data
  every [
    -- `adbe.pkcs7.detached`: the bytes are not in the message, and zeros fill its place.
    of .cmsDetached plain "valid", of .cmsDetached (plain ++ zeros 99) "valid", of .cmsDetached (plain ++ zeros 9 ++ ⟨#[1]⟩) "invalid ISO 32000-2, 12.8.3.3.1", of .cmsDetached (message [signer] (isExternal := false)) "invalid ISO 32000-2, 12.8.3.3.1",
    of .cmsDetached plain "invalid RFC 5652, 5.6" (data ++ zeros 1), of .cmsDetached (message [signer] (material := {})) "unknown ISO 32000-2, 12.8.3.3.1", of .cmsDetached (message [signer] (material := {})) "valid" (trust := { certificates := [writer] }),
    of .cmsDetached (message [signer (key := 2)]) "invalid RFC 5652, 5.6", of .cmsDetached (message []) "invalid ISO 32000-2, 12.8.3.3.1", of .cmsDetached (((Message.data data).write.toOption).getD .empty) "invalid ISO 32000-2, 12.8.3.3.1", of .cmsDetached .empty "invalid X.690, 8.1.1.1",
    of .cmsDetached (message [signer (naming other)]) "invalid ISO 32000-2, 12.8.3.4.5", of .cmsDetached (message [{ signer with digestAlgorithm := { algorithm := [1, 3, 36, 3, 2, 1] } }]) "valid",
    of .cmsDetached (changedMessage [signer] fun own => { own with digestAlgorithm := { algorithm := [1, 2, 3] } }) "unknown spec 063 FR18", of .cmsDetached (changedMessage [signer] fun own => { own with signatureAlgorithm := { algorithm := [1, 2, 3] } }) "unknown spec 063 FR18",
    -- Two signers, each of whom needs one that is right (RFC 5652, 5).
    of .cmsDetached (message [signer, signer [] root 1] (material := materialOf [writer, root])) "valid", of .cmsDetached (message [signer, signer [] root 9] (material := materialOf [writer, root])) "invalid RFC 5652, 5.6", of .cmsDetached (message [signer, signer (key := 9)]) "valid",
    of .cmsDetached (message [signer, signer [] root 1]) "unknown ISO 32000-2, 12.8.3.3.1",
    -- `adbe.pkcs7.sha1`: the digest of the bytes is in the message, and is what is signed.
    of .cmsSha1 (message [signer] digest false) "valid", of .cmsSha1 (message [signer] digest) "invalid ISO 32000-2, 12.8.3.3.1", of .cmsSha1 plain "invalid ISO 32000-2, 12.8.3.3.1", of .cmsSha1 (message [signer] digest false) "invalid ISO 32000-2, 12.8.3.3.1" (data ++ zeros 1),
    of .cmsSha1 (message [signer] digest false (type := [1, 2, 3])) "invalid ISO 32000-2, 12.8.3.3.1", of .cmsSha1 (message [signer (key := 2)] digest false) "invalid RFC 5652, 5.6",
    -- `ETSI.CAdES.detached`: one signer, whose certificate is among what is signed, and nothing of what the text excludes.
    of .cades advanced "valid", of .cades (message [signer (naming writer .sha1)]) "valid", of .cades plain "invalid ISO 32000-2, 12.8.3.4.3 f", of .cades (message [signer naming, signer naming]) "invalid ISO 32000-2, 12.8.3.4.3 d", of .cades (message []) "invalid ISO 32000-2, 12.8.3.4.3 d",
    of .cades (message [signer naming] (isExternal := false)) "invalid ISO 32000-2, 12.8.3.4.1", of .cades (message [signer naming] (type := [1, 2, 3])) "invalid ISO 32000-2, 12.8.3.4.3 a", of .cades (message [signer (naming other)]) "invalid ISO 32000-2, 12.8.3.4.5",
    of .cades (message [signer hinted]) "valid", of .cmsDetached (message [signer hinted]) "invalid ISO 32000-2, 12.8.3.4.5",
    of .cades (written (do let own ← SignedData.make data [signer naming] Crypto.Cms.idData true (materialOf [writer]); return { own with signers := ← own.signers.mapM (·.countersigned (signer [] root 1)) })) "invalid ISO 32000-2, 12.8.3.4.3 i",
    [(Crypto.Cms.Advanced.hints, sequence [identifier [1, 2, 3]]), (.identifier, element 4 data), (.reference, sequence [identifier [1, 2, 3], element 4 data, element 4 data])].all fun (kind, value) => of .cades (advanced [attribute' kind.oid value]) "invalid ISO 32000-2, 12.8.3.4.3 i",
    of .cades (advanced [attribute' Crypto.Cms.Advanced.location.oid (sequence [element 0xA0 (utf8 "France")])]) "valid", of .cades (advanced [attribute' Crypto.Cms.Advanced.location.oid (sequence [])]) "invalid EN 319 122-1, 5.2.5",
    of .cades (advanced [attribute' [1, 2, 3] (utf8 "x")]) "unknown ISO 32000-2, 12.8.3.4.4", of .cmsDetached (advanced [attribute' [1, 2, 3] (utf8 "x")]) "valid",
    of .cades (advanced [attribute' Crypto.Cms.Advanced.contentStamp.oid (tokenOf data)]) "valid", of .cades (advanced [attribute' Crypto.Cms.Advanced.contentStamp.oid (tokenOf .empty)]) "invalid RFC 3161, 2.2",
    of .cades (advanced [attribute' Crypto.Cms.Advanced.contentStamp.oid (tokenOf data { authority with key := keyOf 3 })]) "invalid RFC 5652, 5.6",
    of .cades ofPolicy "unknown ISO 32000-2, 12.8.3.4.4", of .cades ofPolicy "valid" (trust := known { id := [1, 2, 3] }), of .cades ofPolicy "valid" (trust := known { id := [1, 2, 3], document := some data }), of .cades ofPolicy "invalid EN 319 122-1, 5.2.9.1" (trust := known { id := [1, 2, 3], document := some .empty }),
    of .cades ofPolicy "invalid ISO 32000-2, 12.8.3.4.4" (trust := known { id := [1, 2, 3], allows := fun _ => false }), of .cades ofPolicy "unknown ISO 32000-2, 12.8.3.4.4" (trust := known { id := [1, 2, 4] }),
    -- `adbe.x509.rsa_sha1`: a signature in a string of octets, by whichever hash function it says, with the first certificate of `Cert`.
    [Crypto.Rsa.DigestAlgorithm.sha1, .sha256, .ripemd160].all fun digest => of .rsaSha1 (bare digest ++ zeros 3) "valid" (certificates := [ofRsa]) && of .rsaSha1 (bare digest) "invalid ISO 32000-2, 12.8.3.2" (data ++ zeros 1) [ofRsa],
    of .rsaSha1 (bare .sha1) "unknown ISO 32000-2, 12.8.3.2", of .rsaSha1 (bare .sha1) "invalid ISO 32000-2, 12.8.3.2" (certificates := [writer.encoded, ofRsa]), of .rsaSha1 (element 3 (bare .sha1)) "invalid ISO 32000-2, 12.8.3.2" (certificates := [ofRsa]),
    -- `ETSI.RFC3161`: a token over the bytes.
    of .timestamp (stamp ++ zeros 9) "valid", of .timestamp stamp "invalid RFC 3161, 2.2" (data ++ zeros 1), of .timestamp plain "invalid RFC 3161, 2.4.2", of .timestamp (tokenOf data (wantsCertificate := false)) "unknown ISO 32000-2, 12.8.3.3.1",
    of .timestamp (tokenOf data (wantsCertificate := false)) "valid" (trust := { certificates := [stamper] }), of .timestamp (tokenOf data { authority with key := keyOf 3 }) "invalid RFC 5652, 5.6"]

/-! ## Certificates -/

private def trusted : List Crypto.Pkix.Anchored := (Crypto.Pkix.TrustAnchor.ofCertificate root).toList.map fun anchor => { anchor, certificate := some root }
/-- Jan 15, 2027, when the signer's certificate has ended and that of the authority hasn't. -/
private def now : Int := Crypto.Pkix.momentAt 2027 1 15 0 0 0
private def june : Int := Crypto.Pkix.momentAt 2026 6 15 0 0 0
private def encoded (own : List Crypto.Pkix.RevocationList) : List ByteArray := own.map (·.encoded)
/-- A list of June 2026, in which the signer's certificate is or isn't, and one of January 2027 about that of the authority. -/
private def ofJune (serial : Nat := 3) (from_ : String := "260614000000Z") (to : String := "260620000000Z") : List Crypto.Pkix.RevocationList := listOf serial (some 1) from_ to "260601000001Z"
private def ofJanuary (serial : Nat := 3) (reason : Option UInt8 := some 4) : List Crypto.Pkix.RevocationList := listOf serial reason

/-- An answer of the root for a certificate, with who asks when. -/
private def answerFor (certificate : Crypto.Pkix.Certificate) (made : Int) (next : Option Int) (status : Crypto.Ocsp.CertStatus := .good) : ByteArray :=
  let responder : Crypto.Ocsp.Responder := { issuer := root, signer := root, key := keyOf 1, algorithms := [ed25519], thisUpdate := made, includesSigner := false }
  ((do (Crypto.Ocsp.Response.basic (← responder.sign [{ id := ← Crypto.Ocsp.CertId.of .sha256 certificate root, status, thisUpdate := made, nextUpdate := next }] [] ed25519 made)).write : Crypto.Asn1.Result ByteArray).toOption).getD .empty

/-- spec 070 FR16: whether certificates were good at a time, by lists and answers from the document, from the signature and from whoever asks (12.8.3.3.2, 12.8.3.4.5 to 12.8.3.4.8), and what time the stamps on a signature prove. -/
def certificates_at_their_time (_ : Unit) : Bool :=
  let trust : Trust := { anchors := trusted }
  let of (format : SignatureFormat) (contents : ByteArray) (time : ValidationTime) (wanted : String) (lists : List Crypto.Pkix.RevocationList := []) (answers : List ByteArray := []) (trust : Trust := trust) (chain : List ByteArray := []) : Bool :=
    says (trust.verifier.certificates format contents chain (encoded lists) answers time) wanted
  let plain := message [signer]
  let ended := "invalid RFC 5280, 6.1.3 a 2"
  let revoked := "invalid RFC 5280, 6.1.3 a 3"
  let nobodyKnows := "unknown RFC 5280, 6.1.3 a 3"
  let day := 86400
  -- A signature with a stamp on it.
  let stampedBy (by_ : Crypto.Tsp.Authority := authority) (count : Nat := 1) (attributes : List Crypto.Cms.Attribute := naming) : ByteArray := changedMessage [signer attributes] fun own =>
    let token := tokenOf own.signature by_
    { own with unsignedAttributes := some [{ type := Crypto.Tsp.idTimeStampToken, values := List.replicate count token }] }
  let proves (format : SignatureFormat) (contents : ByteArray) (time : ValidationTime) (wanted : Option Int) (lists : List Crypto.Pkix.RevocationList := ofJanuary) (trust : Trust := trust) : Bool := trust.verifier.stampedTime? format contents [] (encoded lists) [] time = wanted
  let archive (parts : List ByteArray) : List Crypto.Cms.Attribute := [attribute' idRevocationArchive (sequence parts)]
  let listed (n : UInt8) (own : List ByteArray) : ByteArray := element (0xA0 + n) (sequence own)
  let archived (parts : List ByteArray) : ByteArray := message [signer (archive parts)]
  let signature (contents : ByteArray) : Verdict := trust.verifier.signature .cmsDetached contents [] data
  let limited (extensions : List ByteArray) : ByteArray := let own := one (certificate 5 "Root" "Writer" 1 3 extensions); message [signer [] own] (material := materialOf [own])
  every [
    -- Now: before the certificate ends, by a list that is of now, and says so (12.8.3.4.7).
    of .cmsDetached plain (.now june) "valid" ofJune, of .cmsDetached plain (.now june) revoked (ofJune 5), of .cmsDetached plain (.now june) nobodyKnows, of .cmsDetached plain (.now june) "valid" (trust := { trust with takesUnknown := true }), of .cmsDetached plain (.now now) ended ofJanuary,
    of .cmsDetached plain (.now june) nobodyKnows (ofJune 3 "260616000000Z"), of .cmsDetached plain (.now june) nobodyKnows (ofJune 3 "260610000000Z" "260614000000Z"), of .cmsDetached plain (.now june) "valid" (trust := { trust with lists := ofJune }),
    of .cmsDetached plain (.now june) "unknown spec 063 FR11" ofJune (trust := {}), of .cmsDetached (message [signer] (material := {})) (.now june) "unknown ISO 32000-2, 12.8.3.3.1" ofJune, of .cmsDetached (message [signer] (material := {})) (.now june) "valid" ofJune (chain := [writer.encoded]),
    -- Answers, which may be a day old if they don't say until when they hold.
    of .cmsDetached plain (.now june) "valid" [] [answerFor writer (june - 9 * day) (some june)], of .cmsDetached plain (.now june) nobodyKnows [] [answerFor writer (june - 9 * day) (some (june - 1))], of .cmsDetached plain (.now june) "valid" [] [answerFor writer (june - day) none],
    of .cmsDetached plain (.now june) nobodyKnows [] [answerFor writer (june - day - 1) none], of .cmsDetached plain (.now june) "valid" [] [answerFor writer (june - day - 1) none] { trust with mostAge := none }, of .cmsDetached plain (.now june) revoked [] [answerFor writer (june - 1) none (.revoked (june - 2) none)],
    -- In the past: made before the certificate ended, and with an end behind the time. An answer of before the time counts only where somebody has put the data together before.
    of .cmsDetached plain (.stamped then_) "valid" (ofJune 3 "260601000000Z" "260601000001Z"), of .cmsDetached plain (.stamped then_) nobodyKnows (ofJune 3 "260531000000Z" "260601000000Z"), of .cmsDetached plain (.stamped then_) "valid" (ofJune 3 "260701000000Z" "260801000000Z"),
    of .cmsDetached plain (.stamped then_) nobodyKnows (ofJune 3 "260701000001Z" "260801000000Z"), of .cmsDetached plain (.stamped then_) "valid" (ofJune 5), of .cmsDetached plain (.stamped (then_ + 1)) revoked (ofJune 5),
    of .cades (message [signer naming]) (.stamped then_) "valid" [] [answerFor writer (then_ - day) (some (then_ + day))], of .cades stampedBy (.stamped then_) nobodyKnows [] [answerFor writer (then_ - day) (some (then_ + day))], of .cades stampedBy (.stamped then_) "valid" [] [answerFor writer (then_ + day) none],
    of .cmsDetached stampedBy (.stamped then_) "valid" [] [answerFor writer (then_ - day) (some (then_ + day))], of .cmsDetached plain (.stamped then_) nobodyKnows [] [answerFor writer (Crypto.Pkix.momentAt 2026 7 1 0 0 1) none],
    -- What the signer has signed of that (12.8.3.3.2).
    of .cmsDetached (archived [listed 0 (encoded ofJune)]) (.now june) "valid", of .cmsDetached (archived [listed 1 [answerFor writer (june - 1) none]]) (.now june) "valid", of .cmsDetached (archived [listed 0 (encoded ofJune), listed 1 [answerFor writer june none], listed 2 [sequence [identifier [1, 2, 3], element 4 data]]]) (.now june) "valid",
    of .cmsDetached (archived []) (.now june) nobodyKnows, [archived [listed 1 [], listed 0 []], archived [listed 0 [], listed 0 []], archived [listed 3 []], archived [element 0xA0 (encoded ofJune |>.headD .empty)], archived [listed 0 [whole 1]], archived [listed 2 [whole 1]], archived [listed 2 [sequence [element 4 data, identifier [1, 2, 3]]]]].all
      fun own => says (signature own) "invalid ISO 32000-2, 12.8.3.3.2" || says (signature own) "invalid X.690, 8.1.4" || (match signature own with | .invalid _ => true | _ => false),
    says (signature (message [signer (archive [] ++ archive [])])) "invalid ISO 32000-2, 12.8.3.3.2", says (signature (archived [listed 0 (encoded ofJune)])) "valid",
    -- For what the signer's key is (RFC 5280, 4.2.1.3 and 4.2.1.12).
    of .cmsDetached (limited [usage [6, 0x40]]) (.now june) "valid" ofJune, of .cmsDetached (limited [ofCa]) (.now june) "invalid RFC 5280, 4.2.1.3" ofJune, of .cmsDetached (limited []) (.now june) "valid" ofJune,
    (let ofMail := limited [ofEntity, purposes [[1, 3, 6, 1, 5, 5, 7, 3, 4]] false]
     of .cmsDetached ofMail (.now june) "valid" ofJune && of .cmsDetached ofMail (.now june) "valid" ofJune (trust := { trust with purposes := some [[1, 3, 6, 1, 5, 5, 7, 3, 36], [1, 3, 6, 1, 5, 5, 7, 3, 4]] }) && of .cmsDetached ofMail (.now june) "invalid RFC 5280, 4.2.1.12" ofJune (trust := { trust with purposes := some [[1, 3, 6, 1, 5, 5, 7, 3, 36]] })),
    -- PKCS #1, whose certificates come with the document.
    of .rsaSha1 .empty (.now june) "valid" ofJune (chain := [writer.encoded]), of .rsaSha1 .empty (.now june) "unknown ISO 32000-2, 12.8.3.2" ofJune, of .rsaSha1 .empty (.now june) revoked (ofJune 5) (chain := [writer.encoded, root.encoded]),
    -- The time of a stamp: what its certificate says now (12.8.3.4.8).
    proves .cades stampedBy (.now now) (some then_), proves .cmsDetached (stampedBy (attributes := [])) (.now now) (some then_), proves .cmsSha1 stampedBy (.now now) (some then_), proves .rsaSha1 stampedBy (.now now) none, proves .cades (message [signer naming]) (.now now) none,
    proves .cades (stampedBy (count := 2)) (.now now) none, proves .cmsDetached (stampedBy (count := 2)) (.now now) (some then_), proves .cades stampedBy (.now now) none [], proves .cades stampedBy (.now now) none (ofJanuary 9 (some 1)), proves .cades stampedBy (.now now) none (ofJanuary 9 none), proves .cades stampedBy (.now now) (some then_) (ofJanuary 9 (some 4)),
    proves .cades stampedBy (.now now) none (trust := { trust with stampAnchors := some [] }), proves .cades stampedBy (.now now) (some then_) (trust := { trust with anchors := [], stampAnchors := some trusted }), proves .cades stampedBy (.now now) none (trust := { trust with stamps := { policies := some [[1, 2]] } }),
    proves .cades (stampedBy { authority with key := keyOf 3 }) (.now now) none, proves .timestamp (tokenOf data) (.now now) (some then_), proves .timestamp (tokenOf data) (.now now) none [],
    of .timestamp (tokenOf data) (.now now) "valid" ofJanuary, of .timestamp (tokenOf data) (.now now) nobodyKnows, of .timestamp (tokenOf data) (.now now) revoked (ofJanuary 9 (some 1)), of .timestamp (tokenOf data) (.now (Crypto.Pkix.momentAt 2028 1 2 0 0 0)) ended ofJanuary,
    of .timestamp (tokenOf data) (.now now) "unknown RFC 3161, 2.2" ofJanuary (trust := { trust with stamps := { policies := some [[1, 2]] } })]

/-! ## Documents -/

open SignedTest (catalog dict those signatureWith changed put seven form content widget author)

private def rectangle : Object := SignedTest.numbers [0, 0, 0, 0]
private def words (own : String) : Object := SignedTest.text own

/-- The place for a signature, as hexadecimal digits. -/
private def room : String := String.ofList (List.replicate 6000 '0')

private def hex (own : ByteArray) : String := String.ofList (own.toList.flatMap fun c => (Write.twoHexadecimal c).map fun d => Char.ofNat d.toNat)

/-- A file whose signature behind a place gets its ranges, and then a value that `sign` makes of the bytes in them. -/
private def sealedBy (bytes : ByteArray) (since : Nat) (sign : ByteArray → ByteArray) : Option ByteArray := do
  let place ← find? bytes s!"({room})" bytes.size since
  let bytes := put (put bytes place "<") (place + room.length + 1) ">"
  let bytes := put bytes (← find? bytes "1111111" bytes.size since) (seven place)
  let bytes := put bytes (← find? bytes "2222222" bytes.size since) (seven (place + room.length + 2))
  let bytes := put bytes (← find? bytes "3333333" bytes.size since) (seven (bytes.size - place - room.length - 2))
  let own := sign (bytes.extract 0 place ++ bytes.extract (place + room.length + 2) bytes.size)
  guard (0 < own.size && 2 * own.size ≤ room.length)
  return put bytes (place + 1) (hex own)

/-- A document that the signer has signed, in some format, by what `sign` makes of its bytes. -/
private def signedBy (format : String) (sign : ByteArray → ByteArray) (more : Dictionary := []) : Option ByteArray := do
  let objects := (SignedTest.objects []).filter (·.1 ≠ 9) ++ [(9, signatureWith (author 2 ++ more) room format)]
  sealedBy (← Write.file? ⟨2, 0⟩ objects [("Root", .reference 1 0)]) 0 sign

/-- The same document with data for validation and a stamp of all behind it. `n` tells one stamp from the next. -/
private def stampedBy (before : Option ByteArray) (by_ : Crypto.Tsp.Authority) (time : Int) (lists : List Crypto.Pkix.RevocationList) (answers : List ByteArray := []) (n : Nat := 0) : Option ByteArray := do
  let before ← before
  let fields := [4, 5] ++ (List.range (n + 1)).map (40 + 10 * ·)
  let streams := (encoded lists ++ answers).zipIdx.map fun (own, i) => (60 + 20 * n + i, Object.stream [] own)
  let places (from_ count : Nat) : Object := those ((List.range count).map (60 + 20 * n + from_ + ·))
  let store := dict [("CRLs", places 0 lists.length), ("OCSPs", places lists.length answers.length)]
  let field := dict [("Type", .name "Annot"), ("Subtype", .name "Widget"), ("Rect", rectangle), ("FT", .name "Sig"), ("T", words s!"stamp{n}"), ("V", .reference (41 + 10 * n) 0)]
  let stamp := dict ((signatureWith [] room "ETSI.RFC3161").entries.map fun (key, value) => if key == "Type" then (key, .name "DocTimeStamp") else (key, value))
  let after ← changed before ([(1, catalog [("Fields", those fields), ("SigFlags", .integer 3)] [("DSS", store)]), (40 + 10 * n, field), (41 + 10 * n, stamp)] ++ streams)
  sealedBy after before.size fun bytes => tokenOf bytes by_ time

/-- What is known of a signature in a document: when it is asked about, and the verdict. -/
private def knownOf (bytes : Option ByteArray) (at_ : Int) (trust : Trust) (field : String := "s") : Option (ValidationTime × Verdict) := do
  let all ← (← (File.read (← bytes)).toOption).judge trust.verifier at_ |>.toOption
  (all.find? fun one => one.field.any (·.name == field)).map fun one => (one.time, one.verdict)

/-- spec 070 FR16: documents that are signed and stamped, with everything that their verdict needs in them, years later (12.8.3.4.5, 12.8.4.2, 12.8.5.3). -/
def signed_documents (_ : Unit) : Bool :=
  let trust : Trust := { anchors := trusted }
  let is (own : Option (ValidationTime × Verdict)) (time : ValidationTime) (wanted : String) : Bool := own.any fun (at_, verdict) => at_ = time && says verdict wanted
  let detached := signedBy "adbe.pkcs7.detached" fun bytes => message [signer] bytes
  let cades := signedBy "ETSI.CAdES.detached" fun bytes => message [signer naming] bytes
  let withOwnStamp := signedBy "ETSI.CAdES.detached" fun bytes => written (do
    let own ← SignedData.make bytes [signer naming] Crypto.Cms.idData true (materialOf [writer])
    return { own with signers := own.signers.map fun one => Crypto.Tsp.stamped one (tokenOf one.signature) })
  let ofJuly : List Crypto.Pkix.RevocationList := listOf 3 none "260615000000Z" "260715000000Z"
  -- Stamped on June 1, 2026 with a list about the signer, and again a year later by somebody else, with a list about the first authority.
  let first := stampedBy cades authority then_ (ofJune 3 "260531000000Z" "260630000000Z")
  let second : Crypto.Pkix.Certificate := one (certificate 10 "Root" "Later" 1 4 [purposes [Crypto.Tsp.idKpTimeStamping]] (to := "300101000000Z"))
  let later : Int := Crypto.Pkix.momentAt 2027 6 1 0 0 0
  -- The store has all data, also those of before.
  let twice (serial : Nat) (reason : Option UInt8) (revoked : String := "270515000000Z") := stampedBy first { authority with certificate := second, key := keyOf 4 } later (ofJune 3 "260531000000Z" "260630000000Z" ++ listOf serial reason "270531000000Z" "270630000000Z" revoked) [] 1
  let in2029 : Int := Crypto.Pkix.momentAt 2029 1 15 0 0 0
  let of2029 := listOf 3 none "290101000000Z" "290201000000Z"
  let ended := "invalid RFC 5280, 6.1.3 a 2"
  -- The value of a field is another one afterwards, which the author allows, and a page's contents are, which nobody allows.
  let filled (own : Option ByteArray) := changed own [(4, widget [("T", words "a"), ("V", words "two")])]
  let painted (own : Option ByteArray) := changed own [(8, content "1 0 0 rg 0 0 90 90 re f")]
  -- One digit of the page's contents, where it was signed.
  let broken (own : Option ByteArray) : Option ByteArray := do let own ← own; return put own (← find? own "10 10 re" own.size 0) "10 11 re"
  let asked (own : Option ByteArray) (trust : List (String × Json)) (at_ : Int) : Json := (own.bind fun own => (File.read own).toOption).elim .null fun file => Run.Signed.signatures (.obj [("now", .num at_), ("trust", .obj trust)]) file
  let verdictIn (own : Json) : Option Json := do match ← own.field? "all" with | .arr (one :: _) => one.field? "verdict" | _ => none
  let hexes (all : List ByteArray) : Json := .arr (all.map Json.ofHex)
  every [
    is (knownOf detached june { trust with lists := ofJune }) (.now june) "valid", is (knownOf detached june trust) (.now june) "unknown RFC 5280, 6.1.3 a 3", is (knownOf detached june { trust with lists := ofJune 5 }) (.now june) "invalid RFC 5280, 6.1.3 a 3", is (knownOf detached now { trust with lists := ofJune }) (.now now) ended,
    is (knownOf (broken detached) june { trust with lists := ofJune }) (.now june) "invalid RFC 5652, 5.6", is (knownOf (filled detached) june { trust with lists := ofJune }) (.now june) "valid", (knownOf (painted detached) june { trust with lists := ofJune }).any fun (_, verdict) => verdict = .invalid "a change that the signature does not allow",
    -- A stamp on the signature itself, whose authority is asked about now, and the signer about then.
    is (knownOf withOwnStamp now { trust with lists := ofJuly ++ ofJanuary }) (.stamped then_) "valid", is (knownOf withOwnStamp now { trust with lists := ofJanuary }) (.stamped then_) "unknown RFC 5280, 6.1.3 a 3", is (knownOf withOwnStamp now { trust with lists := ofJuly ++ ofJanuary 9 (some 1) }) (.now now) ended,
    -- One of the whole document, with the data in its store.
    is (knownOf first now { trust with lists := ofJanuary }) (.stamped then_) "valid", is (knownOf first now { trust with lists := ofJanuary } "stamp0") (.now now) "valid", is (knownOf first now trust) (.now now) ended, is (knownOf first now { trust with lists := ofJanuary 9 (some 1) }) (.now now) ended,
    is (knownOf (stampedBy cades authority then_ [] [answerFor writer (then_ - 60) (some (then_ + 60))]) now { trust with lists := ofJanuary }) (.stamped then_) "valid", is (knownOf (stampedBy cades authority then_ []) now { trust with lists := ofJanuary }) (.stamped then_) "unknown RFC 5280, 6.1.3 a 3",
    -- Two of them: the first authority's certificate has ended long ago, and counts by the second stamp.
    is (knownOf (twice 3 none) in2029 { trust with lists := of2029 }) (.stamped then_) "valid", is (knownOf (twice 3 none) in2029 { trust with lists := of2029 } "stamp0") (.stamped later) "valid", is (knownOf (twice 3 none) in2029 { trust with lists := of2029 } "stamp1") (.now in2029) "valid",
    is (knownOf first in2029 { trust with lists := of2029 }) (.now in2029) ended, is (knownOf (twice 3 none) in2029 trust) (.now in2029) ended,
    -- The first authority's key was known to others before the second stamp, or it only gave up by then.
    is (knownOf (twice 9 (some 1)) in2029 { trust with lists := of2029 }) (.stamped later) ended, is (knownOf (twice 9 (some 5)) in2029 { trust with lists := of2029 }) (.stamped then_) "valid", is (knownOf (twice 9 (some 5) "260515000000Z") in2029 { trust with lists := of2029 }) (.stamped later) ended,
    -- From a request, which has all by its octets.
    verdictIn (asked detached [("anchors", hexes [root.encoded]), ("lists", hexes (encoded ofJune))] june) == some (.str "valid"), verdictIn (asked detached [("anchors", hexes [root.encoded])] june) != some (.str "valid"), verdictIn (asked detached [("anchors", hexes [root.encoded]), ("unknown", .bool true)] june) == some (.str "valid"),
    verdictIn (asked first [("anchors", hexes []), ("stamp anchors", hexes [root.encoded]), ("lists", hexes (encoded ofJanuary))] now) != some (.str "valid"), verdictIn (asked first [("anchors", hexes [root.encoded]), ("lists", hexes (encoded ofJanuary)), ("stamps of", .arr [.str "1.2.3.4"])] now) == some (.str "valid")]

/-- The tests by name. -/
def all : List (String × (Unit → Bool)) := [("formats_of_signatures", formats_of_signatures), ("certificates_at_their_time", certificates_at_their_time), ("signed_documents", signed_documents)]

end Pdf.Run.VerifierTest
