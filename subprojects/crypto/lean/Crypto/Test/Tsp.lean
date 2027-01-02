import Crypto.Test.Certificates
import Crypto.Tsp.Accept
import Crypto.Tsp.Http

/-!
# Time stamps at their limits

An authority's answers to every kind of request, each check of a client broken once, whether the authority's certificate was good at the right time with lists and responses of after it, and times with their fractions (RFC 3161; RFC 5816; RFC 5035).
-/

namespace Crypto.Test.Tsp

open Crypto.Asn1 hiding Token
open Crypto.Ber
open Crypto.Pkix hiding Attribute Content attributeOf
open Crypto.Tsp
open Crypto.Cms (SigningCertificate CertificateId signingCertificateAttribute signerAmong signingCertificates)
open Crypto.Test.Certificates (certificate identifier sequence element extension ofCa ofEntity basic ce)

/-- Whether all of these hold. -/
private def every (all : List Bool) : Bool := all.all id

def noCertificate : Pkix.Certificate := { encoded := .empty, signed := .empty, version := 0, serial := 0, innerAlgorithm := ⟨[], none⟩, outerAlgorithm := ⟨[], none⟩, issuer := [], notBefore := (true, 0), notAfter := (true, 0), subject := [], key := ⟨⟨[], none⟩, []⟩, signature := [] }
def one (own : ByteArray) : Pkix.Certificate := ((Pkix.Certificate.read own).toOption).getD noCertificate

def purposes (ids : List (List Nat)) (isCritical : Bool := true) : ByteArray := extension (ce 37) isCritical (sequence (ids.map identifier))
def root : Pkix.Certificate := one (certificate 1 "Root" "Root" 1 1 [basic true, ofCa])
/-- The authority's certificate, which holds for the years 2026 and 2027, and one of a signer, which ends in the middle of 2026. -/
def stamper (extensions : List ByteArray := [purposes [idKpTimeStamping]]) (serial : Nat := 9) (to : String := "280101000000Z") : Pkix.Certificate := one (certificate serial "Root" "Stamps" 1 2 extensions (to := to))
def writer : Pkix.Certificate := one (certificate 5 "Root" "Writer" 1 3 [ofEntity] (to := "260701000000Z"))
def keyOf (n : Nat) : PrivateKey := .ed25519 (Certificates.secret n)
def ed25519 : AlgorithmIdentifier := { algorithm := idEd25519 }
def sha512 : AlgorithmIdentifier := { algorithm := Rsa.DigestAlgorithm.sha512.oid }
def policy : List Nat := [1, 2, 3, 4]
def authority : Authority := { certificate := stamper, key := keyOf 2, digestAlgorithm := sha512, signatureAlgorithm := ed25519, policies := [policy, [1, 2, 3, 5]], accuracy := some 1500000 }

private def data : ByteArray := "what is stamped".toUTF8
private def asked : Tsp.Request := { imprint := .of data, nonce := some (2 ^ 63 + 1), wantsCertificate := true }
/-- June 1, 2026. -/
def then_ : Moment := momentAt 2026 6 1 0 0 0
def answer (request : Tsp.Request := asked) (by_ : Authority := authority) (time : Option StampTime := some { second := then_ }) : Response :=
  by_.answer (request.write.toOption.getD .empty) time 77
private def tokenOf (own : Response) : Option Token := own.token.bind fun own => (Token.read own).toOption
def failsBy {α : Type} (own : Result α) (rule : String) : Bool := match own with | .error why => why.rule == rule | .ok _ => false
private def refused (own : Response) (why : Failure) : Bool := own.status = .rejection && own.failures = [why] && own.token.isNone && (own.write >>= Response.read).toOption == some own

/-- spec 063 FR20: what an authority answers (RFC 3161, 2.1 and 2.4): a token with all that the request asks for, and each reason for none. -/
def authority_cases (_ : Unit) : Bool :=
  let full := { authority with namesItself := true, isOrdered := true, others := [root], extension? := fun own => if own.id = [1, 2, 9] then some { own with value := ⟨#[5, 0]⟩ } else none }
  let whole := tokenOf (answer { asked with policy := some [1, 2, 3, 5], extensions := some [{ id := [1, 2, 9], isCritical := true, value := .empty }] } full (some { second := then_, fraction := [2, 5, 0] }))
  let hashed (hash : Rsa.DigestAlgorithm) : Tsp.Request := { asked with imprint := .of data hash }
  let plain : StampTime := { second := then_ }
  let known : Extension := { id := [1, 2, 9], isCritical := true, value := ⟨#[5, 0]⟩ }
  every [
    (tokenOf answer).any (fun own => own.info.policy = policy && own.info.serial = 77 && own.info.nonce = asked.nonce && own.info.imprint = asked.imprint && own.info.time = plain && own.info.accuracy = some 1500000 && !own.info.isOrdered && own.info.authority.isNone && own.info.extensions.isNone),
    whole.any (fun own => own.info.policy = [1, 2, 3, 5] && own.info.time = { plain with fraction := [2, 5] } && own.info.isOrdered && own.info.authority.any (·.matches asciiOnly (.directory stamper.subject)) && own.info.extensions = some [known] && (own.signed.material.x509.toOption.map (·.length)) == some 2),
    (tokenOf (answer { asked with wantsCertificate := false })).any (·.signed.material.certificates.isNone), (tokenOf (answer { asked with nonce := none })).any (·.info.nonce.isNone),
    [Rsa.DigestAlgorithm.sha256, .sha384, .sha512, .sha3_256].all (fun hash => (tokenOf (answer (hashed hash))).isSome), refused (answer (hashed .sha1)) .badAlg, refused (answer (hashed .md5)) .badAlg,
    refused (answer { asked with imprint := { asked.imprint with digest := zeros 31 } }) .badDataFormat, refused (authority.answer .empty (some { second := then_ }) 1) .badDataFormat, refused (answer { asked with version := 2 }) .badRequest,
    refused (answer { asked with policy := some [1, 2] }) .unacceptedPolicy, refused (answer { asked with extensions := some [{ id := [1, 2, 9], value := .empty }] }) .unacceptedExtension, refused (answer (time := none)) .timeNotAvailable,
    refused (answer (by_ := { authority with key := .x25519 (zeros 32) })) .systemFailure, refused (answer (by_ := { authority with policies := [] })) .unacceptedPolicy,
    -- A certificate that isn't for stamps alone, or doesn't say so critically, signs none (2.3).
    refused (answer (by_ := { authority with certificate := stamper [purposes [idKpTimeStamping] false] })) .systemFailure, refused (answer (by_ := { authority with certificate := stamper [purposes [idKpTimeStamping, [1, 3, 6, 1, 5, 5, 7, 3, 1]]] })) .systemFailure,
    refused (answer (by_ := { authority with certificate := stamper [] })) .systemFailure]

/-- A token whose signature is right and whose attributes or content are otherwise. -/
private def signedOtherwise (info : TstInfo → TstInfo := id) (certificate : Pkix.Certificate := stamper) (attributes : Option (List Cms.Attribute) := none) (type : List Nat := idTstInfo) (signers : Nat := 1) (material : Option Pkix.Certificate := some stamper) (key : Nat := 2) : Option Token := do
  let base ← tokenOf answer
  let content ← ((info base.info).write).toOption
  let attributes ← attributes.or ((signingCertificateAttribute certificate .sha512).toOption.map ([·]))
  let signer : Cms.Signer := { identifier := .issuerAndSerial certificate.issuer certificate.serial, key := keyOf key, digestAlgorithm := sha512, signatureAlgorithm := ed25519, attributes := some attributes }
  let signed ← (Cms.SignedData.make content (List.replicate signers signer) type (material := material.elim {} fun one => { certificates := some [(.certificate, one.encoded)] })).toOption
  return { signed, info := info base.info, content }
private def octetsOf (own : Option Token) : ByteArray := (own.bind fun own => (Cms.Message.signed own.signed).write.toOption).getD .empty

/-- spec 063 FR20: what a client checks (RFC 3161, 2.2 and 2.4; RFC 5816, 2.2): the answer to its own request, and each thing in it changed once. -/
def client_cases (_ : Unit) : Bool :=
  let takes (own : Response) (request : Tsp.Request := asked) (others : List Pkix.Certificate := []) (rule : ClientRule := {}) := own.accept request others rule
  let changed (info : TstInfo → TstInfo) : Response := { answer with token := some (octetsOf (signedOtherwise info)) }
  let token (own : Option Token) : Response := { answer with token := some (octetsOf own) }
  let alone (own : Result Cms.Attribute) : Option (List Cms.Attribute) := own.toOption.map ([·])
  every [
    (takes answer).toOption.any (fun (own, by_) => own.info.nonce = asked.nonce && by_.encoded = stamper.encoded), (takes (token signedOtherwise)).toOption.isSome,
    -- The request's own fields.
    failsBy (takes answer { asked with imprint := .of (data ++ zeros 1) }) "RFC 3161, 2.2", failsBy (takes answer { asked with imprint := .of data .sha512 }) "RFC 3161, 2.2", (takes answer { asked with imprint := { asked.imprint with algorithm := { asked.imprint.algorithm with parameters := none } } }).toOption.isSome,
    failsBy (takes answer { asked with nonce := some 5 }) "RFC 3161, 2.4.1", failsBy (takes (changed ({ · with nonce := none }))) "RFC 3161, 2.4.1", (takes answer { asked with nonce := none }).toOption.isSome, failsBy (takes answer { asked with policy := some [1, 2, 3, 5] }) "RFC 3161, 2.4.2",
    failsBy (takes answer { asked with wantsCertificate := false }) "RFC 3161, 2.4.1", failsBy (takes (answer { asked with wantsCertificate := false })) "RFC 3161, 2.4.1", (takes (answer { asked with wantsCertificate := false }) { asked with wantsCertificate := false } [stamper]).toOption.isSome,
    failsBy (takes (answer { asked with wantsCertificate := false }) { asked with wantsCertificate := false }) "RFC 5652, 5.6",
    -- Certificates are there, and not the one that the attribute names, which the client has (2.4.1).
    failsBy (takes (token (signedOtherwise (material := some root))) asked [stamper]) "RFC 3161, 2.4.1",
    -- What the client itself wants.
    (takes answer (rule := { policies := some [policy] })).toOption.isSome, failsBy (takes answer (rule := { policies := some [[1, 2]] })) "RFC 3161, 2.2", (takes answer (rule := { clock := some (then_ + 60, 60) })).toOption.isSome, failsBy (takes answer (rule := { clock := some (then_ + 61, 60) })) "RFC 3161, 2.2",
    failsBy (takes (refuse .badAlg "no")) "RFC 3161, 2.4.2", failsBy (takes (changed ({ · with version := 2 }))) "RFC 3161, 2.4.2", failsBy (takes (changed ({ · with extensions := some [{ id := [1, 2, 9], isCritical := true, value := .empty }] }))) "RFC 5280, 4.2",
    (takes (changed ({ · with extensions := some [{ id := [1, 2, 9], value := .empty }] }))).toOption.isSome, (takes (changed ({ · with extensions := some [{ id := [1, 2, 9], isCritical := true, value := .empty }] })) (rule := { recognizes := (· = [1, 2, 9]) })).toOption.isSome,
    -- The signature, whom it is from, and how that is said.
    failsBy (takes (token (signedOtherwise (key := 3)))) "RFC 5652, 5.6", failsBy (takes (token (signedOtherwise (signers := 2)))) "RFC 5816, 2.2.1", failsBy (takes (token (signedOtherwise (signers := 0)))) "RFC 5816, 2.2.1", failsBy (Token.read (octetsOf (signedOtherwise (type := [1, 2, 3])))) "RFC 3161, 2.4.2",
    failsBy (takes (token (signedOtherwise (attributes := some [])))) "RFC 5816, 2.2.1", failsBy (takes (token (signedOtherwise (attributes := alone (signingCertificateAttribute root .sha512))))) "RFC 5035, 3",
    (takes (token (signedOtherwise (attributes := alone (signingCertificateAttribute stamper .sha1))))).toOption.isSome, (takes (token (signedOtherwise (attributes := alone (signingCertificateAttribute stamper .sha256))))).toOption.isSome,
    failsBy (takes (token (signedOtherwise (certificate := stamper [purposes [idKpTimeStamping] false]) (material := some (stamper [purposes [idKpTimeStamping] false]))))) "RFC 3161, 2.3",
    failsBy (takes (changed ({ · with authority := some (.directory root.subject) }))) "RFC 5816, 2.2.2", (takes (changed ({ · with authority := some (.directory stamper.subject) }))).toOption.isSome,
    -- Data that the stamp is of.
    (tokenOf answer).any fun own => (own.covers data).toOption.isSome && failsBy (own.covers .empty) "RFC 3161, 2.2"]

/-- A list of the root that takes back the authority's certificate at a time, for a reason if there is one. -/
def listOf (serial : Nat) (reason : Option UInt8) (from_ : String := "270101000000Z") (to : String := "270201000000Z") (revoked : String := "260801000000Z") (invalid : Option String := none) : List RevocationList :=
  let entry := sequence ([Certificates.whole serial, Certificates.time revoked] ++ if reason.isNone && invalid.isNone then [] else [sequence ((reason.toList.map fun own => extension (ce 21) false ⟨#[10, 1, own]⟩) ++ invalid.toList.map fun own => extension (ce 24) false (element 24 own.toUTF8))])
  let inner := sequence [⟨#[2, 1, 1]⟩, Certificates.algorithm, Certificates.name "Root", Certificates.time from_, Certificates.time to, sequence [entry], element 0xA0 (sequence [extension (ce 20) false (Certificates.whole 1)])]
  ((RevocationList.read (Certificates.signedBy 1 inner)).toOption).toList

/-- spec 063 FR20: what time a stamp proves (RFC 3161, 4, A and B), with lists of after it: for which reasons a stamp of before the revocation stays valid, when the authority's certificate has to hold, and a stamp on a signature whose signer's certificate has ended since. -/
def proof_cases (_ : Unit) : Bool :=
  let evidence (lists : List RevocationList) (certificates : List Pkix.Certificate := []) : Evidence := { anchors := (TrustAnchor.ofCertificate root).toList.map fun anchor => { anchor, certificate := some root }, lists, certificates }
  let now := momentAt 2027 1 15 0 0 0
  let proves (lists : List RevocationList) (at_ : When := .now now) (token : Option Token := tokenOf answer) : Option (Result Moment) := token.map (·.time data (evidence lists) at_)
  let isProven (own : Option (Result Moment)) : Bool := own.any fun own => own.toOption == some then_
  let fails (own : Option (Result Moment)) (rule : String) : Bool := own.any (failsBy · rule)
  let clean := listOf 3 none
  let signer : Cms.Signer := { identifier := .issuerAndSerial writer.issuer writer.serial, key := keyOf 3, digestAlgorithm := sha512, signatureAlgorithm := ed25519 }
  let signature := (signer.sign (some Cms.idData) data).toOption
  let onSignature := signature.bind fun own => (answer { imprint := .of own.signature, wantsCertificate := true }).token
  let both := signature.bind fun own => onSignature.map (stamped own ·)
  every [
    isProven (proves clean), fails (proves []) "RFC 5280, 6.1.3 a 3", fails (proves clean (.now (momentAt 2028 1 2 0 0 0))) "RFC 5280, 6.1.3 a 2", fails (proves clean (.now (then_ - 1))) "RFC 3161, 2.2",
    -- The stamp is of June 1, and the certificate was taken back on August 1 (items 1 and 2 of 4): 0, 3, 4 and 5 leave it; no reason, 1 and 2 don't; and nothing of before the stamp does.
    [0, 3, 4, 5].all (fun reason => isProven (proves (listOf 9 (some reason)))), [none, some 1, some 2].all (fun reason => fails (proves (listOf 9 reason)) "RFC 5280, 6.1.3 a 3"),
    [0, 3, 4, 5].all (fun reason => fails (proves (listOf 9 (some reason) (revoked := "260501000000Z"))) "RFC 5280, 6.1.3 a 3"), -- "[T]okens generated before the revocation time will remain valid", and one of the same second isn't.
    fails (proves (listOf 9 (some 4) (revoked := "260601000000Z"))) "RFC 5280, 6.1.3 a 3", isProven (proves (listOf 9 (some 4) (revoked := "260601000001Z"))),
    -- Looked at from a later stamp of September 1, or of July 1, when nobody had taken it back.
    isProven (proves clean (.stamped (momentAt 2026 9 1 0 0 0))), fails (proves (listOf 9 (some 1)) (.stamped (momentAt 2026 9 1 0 0 0))) "RFC 5280, 6.1.3 a 3", isProven (proves (listOf 9 (some 1)) (.stamped (momentAt 2026 7 1 0 0 0))),
    -- A list of before the time in question, or of after the certificate's own, says nothing of it.
    fails (proves (listOf 3 none (from_ := "260501000000Z") (to := "260515000000Z")) (.stamped (momentAt 2026 9 1 0 0 0))) "RFC 5280, 6.1.3 a 3", fails (proves (listOf 3 none (from_ := "280201000000Z") (to := "280301000000Z")) (.stamped (momentAt 2026 9 1 0 0 0))) "RFC 5280, 6.1.3 a 3",
    -- The date on which a certificate became invalid counts for whoever wants it to.
    (let list := listOf 9 (some 4) (invalid := some "20260501000000Z")
     isProven (proves list) && fails (proves list { time := now, regardsInvalidity := true }) "RFC 5280, 6.1.3 a 3"),
    -- On a signature (A and B): its own octets are stamped, and the signer's certificate held then and not now.
    both.any (fun own => (stampsOn own).length = 1 && provenTime? own (evidence clean) (.now now) = some then_ && provenTime? own (evidence []) (.now now) = none), signature.any (fun own => provenTime? own (evidence clean) (.now now) = none),
    both.any (fun own => provenTime? { own with signature := own.signature ++ zeros 1 } (evidence clean) (.now now) = none),
    -- The whole technique: the signature counts by its stamp, and not without it now that the certificate has ended; nor with other data.
    (both.any fun own => let counts (own : Cms.SignerInfo) (data : ByteArray := data) := validate own (some Cms.idData) data (evidence (listOf 3 none (from_ := "260615000000Z") (to := "260715000000Z") ++ clean) [root, writer]) (.now now)
      (counts own).toOption.any (fun valid => valid.time = then_ && valid.isStamped && valid.certificate.encoded = writer.encoded && valid.path.length = 1) && failsBy (counts { own with unsignedAttributes := none }) "RFC 5280, 6.1.3 a 2" && failsBy (counts own (data ++ zeros 1)) "RFC 5652, 5.6"),
    -- The signer's certificate ended on July 1. A list of June says something of it on June 1, and one of January after that doesn't have it any more.
    ((evidence (listOf 3 none (from_ := "260615000000Z") (to := "260715000000Z"))).path (.stamped then_) writer).toOption.isSome, failsBy ((evidence clean).path (.stamped then_) writer) "RFC 5280, 6.1.3 a 3", failsBy ((evidence clean).path (.now now) writer) "RFC 5280, 6.1.3 a 2",
    -- The signer's certificate, taken back after the stamp and before it, and with no list of after the stamp that it is still on.
    ((evidence (listOf 5 (some 1) (from_ := "260615000000Z") (to := "260715000000Z") (revoked := "260610000000Z"))).path (.stamped then_) writer).toOption.isSome, failsBy ((evidence (listOf 5 (some 1) (from_ := "260615000000Z") (to := "260715000000Z") (revoked := "260520000000Z"))).path (.stamped then_) writer) "RFC 5280, 6.1.3 a 3"]

/-- spec 063 FR20: messages and their values (RFC 3161, 2.4): times with fractions, accuracies, the order of two stamps, statuses without a token, and what nobody knows. -/
def message_cases (_ : Unit) : Bool :=
  let time (text : String) : Result StampTime := stampTimeOf (.string (text.toList.map Char.toNat))
  let info := (tokenOf answer).map (·.info)
  let again (own : TstInfo) : Option TstInfo := (own.write >>= TstInfo.read).toOption
  let at_ (own : StampTime) (accuracy : Option Nat) (isOrdered : Bool := false) : Option TstInfo := info.map ({ · with time := own, accuracy, isOrdered })
  let before (a b : Option TstInfo) (isSame : Bool := true) : Option (Option Bool) := do return (← a).isBefore? (← b) isSame
  let status (number : UInt8) : Result Response := Response.read (sequence [sequence [element 2 ⟨#[number]⟩]])
  every [
    -- A comma before the fraction is none of DER's (X.690, 11.7.4).
    info.any (fun own => ((own.write).toOption.bind fun own => own.toList.findIdx? (· = 90)).isSome && ({ own with time := { second := 7, fraction := [5] } } : TstInfo).write.toOption.any fun own => (TstInfo.read own).toOption.isSome && (TstInfo.read (tabulate own.size fun i => if own[i]! = 0x2E then 0x2C else own[i]!)).toOption.isNone),
    (time "19920722132100.3Z").toOption == some { second := momentAt 1992 7 22 13 21 0, fraction := [3] }, (time "19920622123421Z").toOption == some { second := momentAt 1992 6 22 12 34 21 }, (time "19990609001326.34352Z").toOption == some { second := momentAt 1999 6 9 0 13 26, fraction := [3, 4, 3, 5, 2] },
    ["19920520240000Z", "199207221321Z", "19920722132100.30Z", "19920722132100.Z", "19920722132100", "19920722132100+0100", "19920722132160Z"].all (fun own => (time own).toOption.isNone || own == "19920722132160Z"),
    (match ({ second := momentAt 1992 7 22 13 21 0, fraction := [3, 0] } : StampTime).value with | .string own => own == "19920722132100.3Z".toList.map Char.toNat | _ => false), (match ({ second := 0, fraction := [0] } : StampTime).value with | .string own => own == "19700101000000Z".toList.map Char.toNat | _ => false),
    ({ second := 5, fraction := [1, 2, 3, 4, 5, 6, 7] } : StampTime).micros = 5123456, ({ second := -1, fraction := [5] } : StampTime).micros = -500000,
    [1, 999, 1000, 1000000, 61999999].all (fun n => (at_ { second := 7 } (some n)).any fun own => (again own).any (·.accuracy == some n)), (at_ { second := 7 } (some 0)).any fun own => (again own).any (·.accuracy == some 0),
    -- Milliseconds and microseconds are between 1 and 999, and seconds are any number.
    (let accuracy (all : List (String × Int)) : Option Nat := (accuracyOf (.components (all.map fun (name, n) => (name, .integer n)))).toOption
     accuracy [] == some 0 && accuracy [("seconds", 0)] == some 0 && accuracy [("seconds", 5000), ("millis", 999), ("micros", 1)] == some 5000999001 && accuracy [("seconds", -1)] == none && ["millis", "micros"].all fun name => [0, 1000, -1].all fun n => accuracy [(name, n)] == none),
    -- The order of two stamps: by their accuracies, or of one authority that orders them.
    before (at_ { second := 10 } (some 1000000)) (at_ { second := 13 } (some 1000000)) == some (some true), before (at_ { second := 13 } (some 1000000)) (at_ { second := 10 } (some 1000000)) == some (some false), before (at_ { second := 10 } (some 1000000)) (at_ { second := 12 } (some 1000000)) == some none,
    before (at_ { second := 10 } none) (at_ { second := 99 } none) == some none, before (at_ { second := 10 } none true) (at_ { second := 10, fraction := [1] } none true) == some (some true), before (at_ { second := 10 } none true) (at_ { second := 11 } none true) false == some none, before (at_ { second := 10 } none true) (at_ { second := 10 } none true) == some none,
    -- Each status and each reason, and the next number behind them (2.4.2).
    [Status.rejection, .waiting, .revocationWarning, .revocationNotification].all (fun own => (Response.write { status := own } >>= Response.read).toOption == some { status := own }), failsBy (status 6) "RFC 3161, 2.4.2", failsBy (status 0) "RFC 3161, 2.4.2", (status 2).toOption.isSome,
    Failure.bits.all (fun (_, why) => (Response.write { status := .rejection, failures := [why], texts := ["a", "é"] } >>= Response.read).toOption == some { status := .rejection, failures := [why], texts := ["a", "é"] }),
    failsBy (Response.read (sequence [sequence [element 2 ⟨#[2]⟩, element 3 ⟨#[6, 0x40]⟩]])) "RFC 3161, 2.4.2", (Response.write { status := .rejection, failures := [.systemFailure, .badAlg] } >>= Response.read).toOption.any (·.failures = [.badAlg, .systemFailure]),
    failsBy (answer.write >>= fun _ => Response.write { answer with status := .rejection } >>= Response.read) "RFC 3161, 2.4.2",
    (asked.write >>= Tsp.Request.read).toOption.any (fun own => own.nonce = asked.nonce && own.wantsCertificate && own.policy.isNone), ({ asked with nonce := some (-5), wantsCertificate := false }.write >>= Tsp.Request.read).toOption.any (fun own => own.nonce = some (-5) && !own.wantsCertificate),
    authoritiesOf (stamper [purposes [idKpTimeStamping], extension [1, 3, 6, 1, 5, 5, 7, 1, 11] false (sequence [sequence [identifier (accessMethod 3), element 0x86 "http://a/".toUTF8]])]) |>.any fun | .uri own => own == "http://a/" | _ => false]

/-- spec 063 FR20: between which times a stamp was made (RFC 3161, 2.4.2), what somebody remembers who has a clock and no nonce (4, item 6), and both messages over HTTP (3.4). -/
def window_cases (_ : Unit) : Bool :=
  let info := (tokenOf answer).map (·.info)
  let window : Window := { length := 60 }
  let other : Imprint := .of (data ++ zeros 1)
  let first := window.add (then_ - 10) asked.imprint
  let typed (type : Option String) (status : Nat := 200) : Result Response := (answer.write).bind (reply status type)
  every [
    info.any (fun own => own.bounds? == some (1000000 * then_ - 1500000, 1000000 * then_ + 1500000) && ({ own with accuracy := none } : TstInfo).bounds?.isNone && ({ own with accuracy := none } : TstInfo).bounds? (fun one => if one.policy = policy then some 1 else none) == some (1000000 * then_ - 1, 1000000 * then_ + 1)),
    -- The same hash waits until the window has moved, and another one doesn't.
    first.any (fun own => (own.add (then_ + 50) asked.imprint).isNone && (own.add (then_ + 51) asked.imprint).isSome && (own.add then_ other).any (·.sent.length = 2)),
    (tokenOf answer).any (fun own => first.any fun window => window.takes then_ own && window.takes (then_ + 50) own && !window.takes (then_ + 51) own && !window.takes (then_ - 1) own), (tokenOf answer).any (fun own => !window.takes then_ own && (window.add then_ other).any fun window => !window.takes then_ own),
    (tokenOf answer).any (fun own => !({ length := 60, sent := [(then_, asked.imprint), (then_ - 5, asked.imprint)] } : Window).takes then_ own),
    (post "http://a/" asked).toOption.any (fun own => own.isPost && own.address = "http://a/" && own.fields = [("Content-Type", "application/timestamp-query")] && some own.body == asked.write.toOption),
    ["application/timestamp-reply", "Application/Timestamp-Reply; charset=x", " application/timestamp-reply "].all (fun type => (typed (some type)).toOption == some answer), [none, some "application/timestamp-response", some "text/html"].all (fun type => failsBy (typed type) "RFC 3161, 3.4"), failsBy (typed (some replyType) 500) "RFC 3161, 3.4", (typed (some replyType) 204).toOption.isSome]

/-- spec 063 FR20: which certificate a signer means (RFC 5035, 2 to 6): both versions, SHA-256 left out as the default, an issuer that is another one, certificates that limit the others, two of them, and one where nobody has signed it. -/
def signer_cases (_ : Unit) : Bool :=
  let sign (attributes : List Cms.Attribute) : Option Cms.SignerInfo := (({ identifier := .issuerAndSerial writer.issuer writer.serial, key := keyOf 3, digestAlgorithm := sha512, signatureAlgorithm := ed25519, attributes := some attributes } : Cms.Signer).sign (some Cms.idData) data).toOption
  let of (hash : Rsa.DigestAlgorithm) (certificate : Pkix.Certificate := writer) (others : List Pkix.Certificate := []) : List Cms.Attribute := ((signingCertificateAttribute certificate hash others).toOption).toList
  let named (attributes : List Cms.Attribute) (among : List Pkix.Certificate := [root, writer]) : Option (Result (Option Pkix.Certificate)) := (sign attributes).map (signerAmong · among)
  let isWriter (own : Option (Result (Option Pkix.Certificate))) : Bool := own.any fun own => (own.toOption.join).any (·.encoded = writer.encoded)
  let isNobody (own : Option (Result (Option Pkix.Certificate))) : Bool := own.any fun own => match own with | .ok none => true | _ => false
  let written (own : SigningCertificate) (isV2 : Bool) : Option SigningCertificate := (own.write isV2 >>= SigningCertificate.read isV2).toOption
  every [
    [Rsa.DigestAlgorithm.sha1, .sha256, .sha512, .sha3_256].all (fun hash => isWriter (named (of hash))), isWriter (named []), isWriter (named (of .sha1 ++ of .sha256)),
    -- Another certificate with the same key and name: its hash is another one.
    isNobody (named (of .sha256 (one (certificate 5 "Root" "Writer" 1 3 [ofEntity])))), isNobody (named (of .sha256 root)), isNobody (named (of .sha1 ++ of .sha256 root)), isNobody (named (of .sha256) [root]),
    (named (of .sha256 ++ of .sha512)).any (failsBy · "RFC 5035, 3"), (sign []).any fun own => failsBy (signingCertificates { own with unsignedAttributes := some (of .sha256) }) "RFC 5035, 3", (named [{ type := Cms.idSigningCertificateV2, values := [] }]).any (failsBy · "RFC 5035, 3"),
    of .sha1 |>.all (·.type = Cms.idSigningCertificate), of .sha256 |>.all (·.type = Cms.idSigningCertificateV2), (SigningCertificate.write { certificates := [.of writer .sha256] } false).toOption.isNone, failsBy (SigningCertificate.write { certificates := [] } >>= SigningCertificate.read true) "RFC 5035, 3",
    -- MD5 stands there with its NULL, and another hash function without parameters (RFC 3370, 2.1 and 2.2).
    [(Rsa.DigestAlgorithm.md5, ofNatBE 14 0x300c06082a864886f70d02050500), (.sha384, ofNatBE 13 0x300b0609608648016503040202)].all (fun (hash, identifier) => (SigningCertificate.write { certificates := [.of writer hash] }).toOption.any fun own => (List.range own.size).any fun i => own.extract i (i + identifier.size) == identifier),
    [(Rsa.DigestAlgorithm.sha1, false), (.sha256, true), (.sha384, true)].all (fun (hash, isV2) => (written { certificates := [.of writer hash, .of root hash false], policies := some [policy] } isV2).any fun own => own.certificates.length = 2 && own.policies == some [policy] && own.certificates.map (·.issuerSerial.isSome) == [true, false] && own.certificates.all (·.hash.oid = hash.oid)),
    (CertificateId.of writer).isOf writer, !(CertificateId.of writer).isOf root, !({ CertificateId.of writer with issuerSerial := some ([.directory root.issuer], 6) }).isOf writer, !({ CertificateId.of writer with issuerSerial := some ([.dns "a"], 5) }).isOf writer,
    -- The policies of two attributes are those that both have.
    Cms.policiesOf [{ certificates := [], policies := some [[1, 2], [1, 3]] }, { certificates := [] }, { certificates := [], policies := some [[1, 3], [1, 4]] }] == some [[1, 3]], (Cms.policiesOf [{ certificates := [] }]).isNone]

/-- spec 063 FR20: a whole message with a certificate that the signed attribute names, with another one of the same name, number and key alone, and with both (RFC 5035, 3); and which certificates of a list have to be in the path, of which others may be there: one that is none of the path, one that nobody has, and one of attributes by its octets (erratum 6566). -/
def named_certificate_cases (_ : Unit) : Bool :=
  let signed : Option Cms.SignedData := do
    let names ← (signingCertificateAttribute writer).toOption
    (Cms.SignedData.make data [{ identifier := .issuerAndSerial writer.issuer writer.serial, key := keyOf 3, digestAlgorithm := sha512, signatureAlgorithm := ed25519, attributes := some [names] }]).toOption
  let another := one (certificate 5 "Root" "Writer" 1 3 [ofEntity])
  let verified (others : List Pkix.Certificate) : List (Option String × Bool) := ((signed.bind fun own => (own.verify (others := others)).toOption).getD []).map fun one => ((match one.result with | .ok _ => none | .error why => some why.rule), one.certificate.isSome)
  let missing (ids : List CertificateId) (path : List Pkix.Certificate) (others : List Pkix.Certificate := [root, stamper, writer]) (attributes : List ByteArray := []) : Option String := (Cms.missingIn [{ certificates := ids }] others attributes (path := path)).map (·.rule)
  let octets : CertificateId := { hash := .sha256, digest := Hash.sha256.digest data }
  every [
    another.encoded != writer.encoded, verified [writer] == [(none, true)], verified [another] == [(some "RFC 5035, 3", false)], verified [another, writer] == [(none, true)], verified [root] == [(some "RFC 5652, 5.6", false)],
    signed.any fun own => (Cms.SignedData.verify { own with signers := [] }).toOption.any (·.isEmpty),
    missing [.of writer] [root, writer] == none, missing [.of writer, .of root] [root, writer] == none, missing [.of writer, .of root] [root, stamper, writer] == none, missing [.of writer, .of stamper] [root, writer] == some "RFC 5035, 3",
    missing [.of writer, .of stamper] [root, writer] [root, writer] == some "spec 063 FR11", missing [.of writer, octets] [writer] == some "spec 063 FR11", missing [.of writer, octets] [writer] (attributes := [data]) == none, (Cms.missingIn [] [] (path := [])).isNone]

end Crypto.Test.Tsp
