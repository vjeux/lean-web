import Crypto.Ocsp.Http
import Crypto.Test.Certificates

/-!
# OCSP at its limits

Each condition by which a client takes a response broken once, what a responder answers to every kind of request, and how the messages go over HTTP (RFC 6960; RFC 9654; RFC 9919).
-/

namespace Crypto.Test.Ocsp

open Crypto.Asn1 Crypto.Ber
open Crypto.Pkix hiding Content
open Crypto.Ocsp
open Crypto.Test.Certificates (certificate keyInfo identifier element sequence extension ofCa ofEntity basic ce dns)

/-- Whether all of these hold. -/
private def every (all : List Bool) : Bool := all.all id

private def one (own : ByteArray) : Pkix.Certificate := ((Pkix.Certificate.read own).toOption).getD { encoded := .empty, signed := .empty, version := 0, serial := 0, innerAlgorithm := ⟨[], none⟩, outerAlgorithm := ⟨[], none⟩, issuer := [], notBefore := (true, 0), notAfter := (true, 0), subject := [], key := ⟨⟨[], none⟩, []⟩, signature := [] }

private def signing : ByteArray := extension (ce 37) false (sequence [identifier [1, 3, 6, 1, 5, 5, 7, 3, 9]])
private def unchecked : ByteArray := extension ocspNoCheck false ⟨#[5, 0]⟩

/-- The issuer, a certificate of it, and one of it for a responder. -/
private def issuer : Pkix.Certificate := one (certificate 1 "Root" "Root" 1 1 [basic true, ofCa])
private def leaf : Pkix.Certificate := one (certificate 5 "Root" "Leaf" 1 3 [ofEntity])
private def delegate (extensions : List ByteArray := [signing, unchecked]) (serial : Nat := 9) (by_ : Nat := 1) (name : String := "Root") (from_ : String := "260101000000Z") (to : String := "280101000000Z") : Pkix.Certificate :=
  one (certificate serial name "Responder" by_ 2 extensions from_ to)
private def keyOf (n : Nat) : PrivateKey := .ed25519 (Certificates.secret n)
private def half (n : Nat) : PublicKey := (keyOf n).publicKey?.getD (.ed25519 .empty)
private def now : Moment := momentAt 2027 1 15 0 0 0
private def ed25519 : AlgorithmIdentifier := { algorithm := idEd25519 }

/-- A responder that the issuer has made a certificate for. -/
private def responder : Responder := { issuer, signer := delegate, key := keyOf 2, algorithms := [ed25519], revoked := [(6, now - 1000, some .keyCompromise), (7, now - 1000, none)], thisUpdate := now - 100, nextUpdate := some (now + 100) }
private def own : Responder := { responder with signer := issuer, key := keyOf 1, includesSigner := false }

private def asked (serials : List Nat := [5]) (nonce : Option ByteArray := none) (change : Ocsp.Request → Ocsp.Request := id) : ByteArray :=
  ((Ocsp.Request.make (serials.map fun (n : Nat) => ({ leaf with serial := (n : Int) }, issuer)) (nonce := nonce) >>= fun own => (change own).write).toOption).getD .empty

private def basicOf (own : Response) : Option BasicResponse := match (own.write >>= Response.read).toOption with
  | some (.basic own) => some own
  | _ => none

private def says (own : Response) : Option ResponseStatus := match (own.write >>= Response.read).toOption with
  | some (.error status) => some status
  | some (.basic _) => some .successful
  | _ => none

/-- The rule that a response breaks for a certificate, and none for one that counts. -/
private def rule? (answer : Option BasicResponse) (nonce : Option ByteArray := none) (rule : ClientRule := {}) (at_ : Moment := now) (of : Pkix.Certificate := leaf) (others : List Pkix.Certificate := []) : Option String := match answer with
  | none => some "no response"
  | some answer => match answer.status of issuer (half 1) at_ nonce others rule with
    | .ok _ => none
    | .error why => some why.rule

/-- spec 063 FR12: what a client takes (RFC 6960, 3.2 and 4.2.2; RFC 9919, 5): signed by the issuer, by somebody whom it has let sign, or by somebody whom the client knows, and every condition broken once. -/
def client_cases (_ : Unit) : Bool :=
  let answer (by_ : Responder := responder) (serials : List Nat := [5]) (nonce : Option ByteArray := none) := basicOf (by_.answer (asked serials nonce) now)
  let with_ (signer : Pkix.Certificate) := answer { responder with signer }
  let nonce := ofNatBE 32 (2 ^ 200)
  let endless := answer { own with nextUpdate := none }
  -- An answer with an extension in one of the two places.
  let having (extension : Extension) (inside : Bool) : Option BasicResponse := do
    let base ← answer own
    let single := base.responses.map fun (one : SingleResponse) => if inside then { one with extensions := some [extension] } else one
    (own.sign single (if inside then [] else [extension]) ed25519 now).toOption
  let strange (isCritical : Bool) : Extension := { id := [1, 2, 3], isCritical, value := .empty }
  -- What counts of several answers for one certificate.
  let newest (times : List (Moment × CertStatus)) : Option CertStatus := do
    let base ← (← answer own).responses.head?
    let all ← (own.sign (times.map fun (at_, status) => { base with thisUpdate := at_, status }) [] ed25519 now).toOption
    (all.status leaf issuer (half 1) now).toOption.map (·.status)
  let revoked : CertStatus := .revoked (now - 500) none
  every [
    rule? (answer) == none,
    rule? (answer own) == none,
    rule? (basicOf (own.answer (asked) now)) (rule := .lightweight) == none,
    -- The certificate of a responder: for something else, of another key with the issuer's name, of another issuer, before and after its time, with a critical extension that nobody knows, or not there.
    rule? (with_ (delegate [unchecked])) == some "RFC 6960, 4.2.2.2",
    rule? (with_ (delegate (by_ := 4))) == some "RFC 6960, 4.2.2.2",
    rule? (with_ (delegate (name := "Other"))) == some "RFC 6960, 4.2.2.2",
    rule? (with_ (delegate (from_ := "270115000001Z"))) == some "RFC 5280, 6.1.3 a 2",
    rule? (with_ (delegate (to := "270114235959Z"))) == some "RFC 5280, 6.1.3 a 2",
    rule? (with_ (delegate (from_ := "270115000000Z") (to := "270115000000Z"))) == none,
    rule? (with_ (delegate [signing, extension [1, 2, 3] true .empty])) == some "RFC 5280, 4.2",
    rule? (with_ (delegate [signing, extension [1, 2, 3] false .empty])) == none,
    rule? (with_ (delegate [signing, extension ocspNoCheck false .empty])) == some "RFC 6960, 4.2.2.2.1",
    rule? (answer { responder with includesSigner := false }) == some "RFC 6960, 4.2.2.3",
    rule? (answer { responder with includesSigner := false }) (others := [delegate]) == none,
    -- A responder whose own certificate was revoked, but for one that says that nobody asks for that; and one that somebody has set up.
    rule? (answer) (rule := { isRevoked := fun _ => true }) == none,
    rule? (with_ (delegate [signing])) (rule := { isRevoked := fun _ => true }) == some "RFC 6960, 4.2.2.2.1",
    rule? (with_ (delegate [signing])) == none,
    rule? (with_ (delegate [] (by_ := 4) (name := "Other"))) (rule := { isTrusted := fun own _ => own.serial = 9 }) == none,
    -- Another signature, and one by an algorithm that the client doesn't take.
    rule? ((answer).map fun own => { own with signature := own.signature.map (!·) }) == some "RFC 6960, 3.2",
    rule? ((answer).map fun own => { own with signed := own.signed ++ zeros 1 }) == some "RFC 6960, 3.2",
    rule? (answer) (rule := { takesAlgorithm := fun _ => false }) == some "RFC 6960, 5.1.2",
    rule? ((answer).map fun own => { own with algorithm := { algorithm := [1, 2, 3] } }) == some "spec 063 FR18",
    -- The times at each of their ends, and the client's tolerance.
    rule? (answer) (at_ := now - 100) == none,
    rule? (answer) (at_ := now - 101) == some "RFC 6960, 4.2.2.1",
    rule? (answer) (at_ := now + 100) == none,
    rule? (answer) (at_ := now + 101) == some "RFC 6960, 3.2",
    rule? (answer) (at_ := now + 110) (rule := { tolerance := 10 }) == none,
    rule? (answer) (at_ := now + 111) (rule := { tolerance := 10 }) == some "RFC 6960, 3.2",
    rule? (answer) (at_ := now - 110) (rule := { tolerance := 10 }) == none,
    rule? (answer) (at_ := now - 111) (rule := { tolerance := 10 }) == some "RFC 6960, 4.2.2.1",
    rule? endless == none, rule? endless (rule := .lightweight) == some "RFC 9919, 5", rule? endless (rule := { mostAge := some 100 }) == none, rule? endless (rule := { mostAge := some 99 }) == some "RFC 6960, 3.2",
    rule? (answer { own with nextUpdate := some (now - 101) }) == some "RFC 6960, 2.4",
    -- The nonce: the same, another one, none, and one that nobody has asked for.
    rule? (answer (nonce := some nonce)) (nonce := some nonce) == none,
    rule? (answer (nonce := some nonce)) (nonce := some (zeros 32)) == some "RFC 9654, 2.1",
    rule? (answer) (nonce := some nonce) == none,
    rule? (answer) (nonce := some nonce) (rule := { takesWithoutNonce := false }) == some "RFC 9654, 2.1",
    rule? (answer (nonce := some nonce)) == none,
    -- An answer for another certificate, and by another issuer of the same name.
    rule? (answer (serials := [6])) == some "RFC 6960, 3.2",
    rule? (answer) (of := { leaf with issuer := leaf.subject }) == some "RFC 6960, 3.2",
    -- Critical extensions in both places, known and not.
    [true, false].all (fun inside => rule? (having (strange false) inside) == none && rule? (having (strange true) inside) == some "RFC 6960, 4.1.2" && rule? (having (strange true) inside) (rule := { recognizes := fun _ => true }) == none),
    rule? (having { id := idExtendedRevoke, isCritical := true, value := .empty } false) == some "RFC 6960, 4.4.8",
    -- Of two answers for one certificate the newer one, and of two of the same time the worse one, in either order.
    newest [(now - 50, .good), (now - 60, revoked)] == some .good, newest [(now - 60, revoked), (now - 50, .good)] == some .good, newest [(now - 50, .good), (now - 50, revoked)] == some revoked, newest [(now - 50, revoked), (now - 50, .good)] == some revoked,
    newest [(now - 50, .unknown), (now - 50, .good)] == some .unknown, newest [(now + 50, revoked), (now - 50, .good)] == some .good, newest [] == none
  ]

/-- spec 063 FR12: what a responder answers (RFC 6960, 2.1 to 2.3 and 4.4; RFC 9654, 2.1; RFC 9919, 3.2.3): each error, each status, and the extensions of both messages. -/
def responder_cases (_ : Unit) : Bool :=
  let statuses (by_ : Responder) (serials : List Nat) := (basicOf (by_.answer (asked serials) now)).map fun own => own.responses.map (·.status)
  let knows := { responder with issued := some [5, 6] }
  -- A nonce of this many octets, which a client would not make.
  let sized (n : Nat) : ByteArray := asked (change := fun own => { own with extensions := some [{ id := idNonce, value := element 4 (zeros n) }] })
  let nonceOfAnswer (n : Nat) := (basicOf (responder.answer (sized n) now)).map fun own => (nonceIn own.extensions).map (·.size)
  let preferring (all : List AlgorithmIdentifier) : Ocsp.Request → Ocsp.Request := fun own => { own with extensions := (writeType "PreferredSignatureAlgorithms" (.list (all.map fun one => .components [("sigIdentifier", algorithmValue one)]))).toOption.map fun value => [{ id := idPreferred, value }] }
  let second : AlgorithmIdentifier := { algorithm := [1, 2, 840, 10045, 4, 3, 2] }
  let chosen (by_ : Responder) (request : ByteArray) := (Ocsp.Request.read request).toOption.bind by_.algorithmFor
  let two := { responder with algorithms := [ed25519, second] }
  let foreign := ((Ocsp.Request.make [(leaf, leaf)]) >>= (·.write)).toOption.getD .empty
  let taking (types : List (List Nat)) := asked (change := fun own => { own with extensions := (writeType "AcceptableResponses" (.list (types.map .arcs))).toOption.map fun value => [{ id := idAcceptable, value }] })
  let signed (n : Nat) := (((Ocsp.Request.make [(leaf, issuer)]) >>= (·.sign (.dns "a.example.com") (keyOf n) ed25519)) >>= (·.write)).toOption.getD .empty
  let closed := { responder with clients := some [half 4] }
  let wrong (request : ByteArray) := ((Ocsp.Request.read request).toOption.map fun own => own.wrongForLightweight.map (·.rule)).getD ["?"]
  every [
    statuses responder [5, 6, 7] == some [.good, .revoked (now - 1000) (some .keyCompromise), .revoked (now - 1000) none],
    statuses { responder with compromised := some (now - 5) } [5, 6] == some [.revoked (now - 5) (some .cACompromise), .revoked (now - 1000) (some .keyCompromise)],
    -- One that was never issued, with the extension that says so, which no other answer has.
    statuses knows [5, 8] == some [.good, .revoked 0 (some .certificateHold)],
    (basicOf (knows.answer (asked [5, 8]) now)).any (fun own => own.extensions == some [extendedRevoke]),
    (basicOf (knows.answer (asked [5, 6]) now)).any (·.extensions.isNone),
    -- Of another issuer, which a responder by RFC 9919 doesn't sign.
    (basicOf (responder.answer foreign now)).map (fun own => own.responses.map (·.status)) == some [.unknown], says ({ responder with isLightweight := true }.answer foreign now) == some .unauthorized,
    says ({ responder with isLightweight := true }.answer asked now) == some .successful,
    says ({ responder with isLightweight := true, nextUpdate := none }.answer asked now) == some .internalError,
    -- Nonces: none of 0 or of 129 octets, and the others come back.
    says (responder.answer (sized 0) now) == some .malformedRequest,
    says (responder.answer (sized 129) now) == some .malformedRequest,
    [1, 15, 16, 32, 33, 128].all (fun n => nonceOfAnswer n == some (some n)),
    says (responder.answer .empty now) == some .malformedRequest,
    says (responder.answer (asked (change := fun own => { own with extensions := some [{ id := [1, 2, 3], isCritical := true, value := .empty }] })) now) == some .malformedRequest,
    says (responder.answer (asked (change := fun own => { own with extensions := some [{ id := [1, 2, 3], value := .empty }] })) now) == some .successful,
    -- Types of responses that a client takes, with this one and without it.
    says (responder.answer (taking [idBasic, [1, 2, 3]]) now) == some .successful, says (responder.answer (taking [[1, 2, 3]]) now) == some .unauthorized,
    says ({ responder with algorithms := [] }.answer asked now) == some .internalError,
    says ({ responder with key := .x25519 (zeros 32) }.answer asked now) == some .internalError,
    -- Signed requests: asked for, right, by somebody else, and without a name.
    says (closed.answer asked now) == some .sigRequired, says (closed.answer (signed 4) now) == some .successful, says (closed.answer (signed 3) now) == some .unauthorized, says (responder.answer (signed 3) now) == some .successful,
    (Ocsp.Request.read (signed 4)).toOption.any fun own => (own.isSignedBy (half 4)).toOption == some true && (own.isSignedBy (half 3)).toOption == some false && ({ own with requestor := none }.isSignedBy (half 4)).toOption.isNone,
    -- The algorithm of an answer: the client's first that the responder has, then that of the lists, then that of the request, then its own first (4.4.7.2.1).
    chosen two asked == some ed25519,
    chosen two (asked (change := preferring [second, ed25519])) == some second,
    chosen two (asked (change := preferring [{ algorithm := [1, 2, 3] }])) == some ed25519,
    chosen { two with listAlgorithm := some second } asked == some second,
    chosen { two with listAlgorithm := some second } (asked (change := preferring [ed25519])) == some ed25519,
    chosen { two with algorithms := [second, ed25519] } ((((Ocsp.Request.make [(leaf, issuer)]) >>= (·.sign (.dns "a") (keyOf 4) ed25519)) >>= (·.write)).toOption.getD .empty) == some ed25519,
    -- How long the responder keeps what it knows (4.4.4).
    (basicOf ({ responder with retention := some 1000 }.answer asked now)).any (fun own => own.responses.all fun one => match (one.extensions.getD []).map content? with | [some (.ok (.archiveCutoff own))] => own = now - 1000 | _ => false),
    -- Whoever signs leaves RSA's NULL in, though a reader takes the identifier without it (RFC 4055, 5). With it the key is asked, which is none of RSA's.
    [(none, "RFC 4055, 5", "RFC 4055, 5"), (some nullParameters, "RFC 6960, 4.1.2", "RFC 6960, 4.2.1")].all (fun (parameters, ofRequest, ofResponse) =>
      let rsa : AlgorithmIdentifier := { algorithm := [1, 2, 840, 113549, 1, 1, 11], parameters }
      let failsBy {α : Type} (own : Result α) (rule : String) : Bool := match own with | .error why => why.rule == rule | .ok _ => false
      failsBy ((Ocsp.Request.make [(leaf, issuer)]) >>= (·.sign (.dns "a") (keyOf 4) rsa)) ofRequest && failsBy (responder.sign [] [] rsa now) ofResponse),
    -- What a request may have by RFC 9919, 3.1, and how many octets a nonce has.
    wrong asked == [], wrong (asked (nonce := some (zeros 32))) == [], wrong (asked [5, 6]) == ["RFC 9919, 3.1.1"], wrong (asked (change := preferring [second])) == ["RFC 9919, 3.1.1"], wrong (asked (change := fun own => { own with requestor := some (.dns "a") })) == ["RFC 9919, 3.1.2"],
    wrong (asked (change := fun own => { own with asked := own.asked.map ({ · with extensions := some [{ id := [1, 2, 3], value := .empty }] }) })) == ["RFC 9919, 3.1.1"], wrong (((Ocsp.Request.make [(leaf, issuer)] .sha1) >>= (·.write)).toOption.getD .empty) == ["RFC 9919, 3.1.1"],
    (Ocsp.Request.make [(leaf, issuer)] (nonce := some (zeros 31))).toOption.isNone,
    (Ocsp.Request.make []).toOption.isNone
  ]

/-- spec 063 FR12: messages that are wrong (RFC 6960, 4.1.1 and 4.2.1), and each extension by its syntax (4.4). -/
def message_cases (_ : Unit) : Bool :=
  let extension (id : List Nat) (own : ByteArray) : Option Ocsp.Content := (content? { id, value := own }).bind (·.toOption)
  let answer := (basicOf (own.answer asked now)).map fun own => (Response.basic own)
  let written := (answer.bind fun own => own.write.toOption).getD .empty
  every [
    (Response.read written).toOption.isSome,
    (Response.read (written.extract 0 (written.size - 1))).toOption.isNone,
    (Response.read (written ++ zeros 1)).toOption.isNone,
    -- Each error is a message of five octets; 4 is the number of none; a success without an answer, and an error with one.
    ResponseStatus.names.all (fun (_, status) => status = .successful || ((Response.error status).write.toOption.any fun own => own.size = 5 && says (.error status) == some status)),
    (Response.read ⟨#[0x30, 3, 10, 1, 4]⟩).toOption.isNone,
    (Response.read ⟨#[0x30, 3, 10, 1, 0]⟩).toOption.isNone,
    (writeResponse .tryLater (some (idBasic, .empty))).toOption.all (fun own => (Response.read own).toOption.isNone),
    (match (writeResponse .successful (some ([1, 2, 3], zeros 2))) >>= Response.read with | .ok (.other type own) => type == [1, 2, 3] && own == zeros 2 | _ => false),
    -- A request for nothing, and one of version 2.
    (Ocsp.Request.read ((({ asked := [] } : Ocsp.Request).write).toOption.getD .empty)).toOption.isNone,
    (Ocsp.Request.read (sequence [sequence [element 0xA0 ⟨#[2, 1, 1]⟩, sequence [sequence [sequence [sequence [identifier [1, 3, 14, 3, 2, 26]], element 4 (zeros 20), element 4 (zeros 20), ⟨#[2, 1, 5]⟩]]]]])).toOption.isNone,
    (Ocsp.Request.read (sequence [sequence [sequence [sequence [sequence [sequence [identifier [1, 3, 14, 3, 2, 26]], element 4 (zeros 20), element 4 (zeros 20), ⟨#[2, 1, 5]⟩]]]]])).toOption.isSome,
    -- Extensions.
    (match extension idCrl (sequence [element 0xA0 (element 22 "http://a/".toUTF8), element 0xA1 ⟨#[2, 1, 7]⟩, element 0xA2 (element 24 "20270115000000Z".toUTF8)]) with | some (.crl url number time) => url == some "http://a/" && number == some 7 && time == some now | _ => false),
    (match extension idCrl (sequence []) with | some (.crl none none none) => true | _ => false),
    (match extension idServiceLocator (sequence [Certificates.name "Root"]) with | some (.serviceLocator name none) => name == issuer.subject | _ => false),
    (match extension idServiceLocator (sequence [Certificates.name "Root", sequence [sequence [identifier (accessMethod 1), element 0x86 "http://a/".toUTF8]]]) with | some (.serviceLocator _ (some [one])) => one.method == accessMethod 1 | _ => false),
    (extension idServiceLocator (sequence [])).isNone,
    (extension idServiceLocator ⟨#[2, 1, 7]⟩).isNone,
    (extension idServiceLocator (sequence [Certificates.name "Root", sequence [], sequence []])).isNone,
    (match extension idExtendedRevoke ⟨#[5, 0]⟩ with | some .extendedRevoke => true | _ => false),
    (extension idExtendedRevoke .empty).isNone,
    (match extension (ce 21) ⟨#[10, 1, 1]⟩ with | some (.entry (.crlReason .keyCompromise)) => true | _ => false),
    (content? { id := ce 15, value := .empty }).isNone,
    (extension idNonce (element 4 (zeros 128))).isSome,
    (extension idNonce (element 4 (zeros 129))).isNone,
    (extension idNonce (zeros 32)).isNone,
    -- SHA-1 of a key in the place of a name, and the octets of a key whose number of unused bits isn't among them.
    (ResponderId.key (Hash.sha1.digest (Certificates.publicOf 1))).isOf issuer,
    !(ResponderId.key (Hash.sha1.digest (Certificates.publicOf 2))).isOf issuer,
    (ResponderId.name issuer.subject).isOf issuer,
    !(ResponderId.name leaf.subject).isOf issuer
  ]

/-- spec 063 FR12: over HTTP (RFC 6960, A; RFC 9919, 6 and 7): the address and its 255 octets, the fields with their dates, what a client keeps, when it asks, and what a path is told. -/
def http_cases (_ : Unit) : Bool :=
  -- Three octets are four letters of base64, with a slash before them: 9 and 5 of the address aren't `a`s.
  let of (length : Nat) := httpRequest (String.ofList ("http://a/".toList ++ List.replicate (length - 14) 'a')) ⟨#[1, 2, 3]⟩
  let request := asked (nonce := some (ofNatBE 32 (2 ^ 255 - 19)))
  let answer := ((own.answer asked now).write).toOption.getD .empty
  let fields := httpFields answer now
  let field (name : String) := fields.lookup name
  let single := (basicOf (own.answer asked now)).bind fun own => own.responses.head?
  let told (serials : List Nat) (of : Nat) := statusFrom ([basicOf (own.answer (asked serials) now)].filterMap id) now [leaf, issuer] {} ⟨issuer.subject, half 1, true⟩ { leaf with serial := (of : Int) }
  let isTold (own : RevocationStatus) (wants : Option (Option Reason)) : Bool := match own, wants with
    | .notRevoked, some none => true
    | .revoked reason, some (some other) => reason == other
    | .undetermined, none => true
    | _, _ => false
  every [
    !(of 254).isPost,
    (of 254).address.utf8ByteSize = 254,
    !(of 255).isPost,
    (of 256).isPost,
    (of 256).address.utf8ByteSize = 251,
    (of 256).body.size = 3,
    (httpRequest "http://a" ⟨#[1]⟩ (gotStale := true)).fields == [("Cache-Control", "no-cache")],
    (httpRequest "http://a" ⟨#[1]⟩).fields == [],
    (of 256).fields == [("Content-Type", "application/ocsp-request")],
    ["http://a", "http://a/", "http://a/b"].all (fun url => requestIn url (addressOf url request) == some request && addressOf url ⟨#[251, 255]⟩ == (if url = "http://a" then url ++ "/" else if url = "http://a/" then url else url ++ "/") ++ "%2B%2F8%3D"),
    requestIn "http://a" "http://a/%2b%2f8%3d" == some ⟨#[251, 255]⟩,
    requestIn "http://a" "http://a/%4D" == none,
    requestIn "http://a" "http://b/AA" == none,
    httpDate (momentAt 1994 11 6 8 49 37) == "Sun, 06 Nov 1994 08:49:37 GMT",
    httpDate (momentAt 2000 2 29 23 59 59) == "Tue, 29 Feb 2000 23:59:59 GMT",
    httpDate 0 == "Thu, 01 Jan 1970 00:00:00 GMT",
    httpDate (momentAt 2023 3 20 1 0 0) == "Mon, 20 Mar 2023 01:00:00 GMT",
    field "Content-Type" == some "application/ocsp-response",
    field "Content-Length" == some (toString answer.size),
    field "Last-Modified" == some "Thu, 14 Jan 2027 23:58:20 GMT",
    field "Expires" == some "Fri, 15 Jan 2027 00:01:40 GMT",
    field "Cache-Control" == some "max-age=100,public,no-transform,must-revalidate",
    (field "ETag").any (·.utf8ByteSize = 66),
    (httpFields ⟨#[0x30, 3, 10, 1, 3]⟩ now).lookup "Cache-Control" == some "no-store",
    ((httpFields ⟨#[0x30, 3, 10, 1, 3]⟩ now).lookup "Expires").isNone,
    -- Every day of 400 years is written as the day that it is read as.
    (List.range 1461).all (fun i => let at_ : Moment := momentAt 1950 1 1 12 34 56 + 86400 * 100 * i; match timeOf false (timeValue at_) with | .ok own => own = at_ | .error _ => false),
    -- What is kept: until `nextUpdate`, and asked for again from `max-age` on.
    single.any fun answer =>
      let all := keep [] leaf answer now (some 10)
      every [(kept all leaf (now + 9)).1.isSome, !(kept all leaf (now + 9)).2, (kept all leaf (now + 10)).1.isSome, (kept all leaf (now + 10)).2, (kept all leaf (now + 100)).1.isSome, (kept all leaf (now + 101)).1.isNone, (kept all leaf (now + 101)).2,
        (kept all issuer now).1.isNone, !(kept (keep [] leaf answer now) leaf (now + 99)).2, (keep [] leaf { answer with nextUpdate := none } now).isEmpty, (keep all leaf answer (now + 5)).length = 1],
    -- When to ask, where, and what a path is told.
    mayAsk leaf (half 1) now,
    !mayAsk leaf (half 2) now,
    mayAsk leaf (half 1) leaf.notAfter.2,
    !mayAsk leaf (half 1) (leaf.notAfter.2 + 1),
    respondersOf (one (certificate 5 "Root" "Leaf" 1 3 [extension [1, 3, 6, 1, 5, 5, 7, 1, 1] false (sequence [sequence [identifier (accessMethod 2), element 0x86 "http://b/".toUTF8], sequence [identifier (accessMethod 1), element 0x86 "http://a/".toUTF8]])])) == ["http://a/"],
    isTold (told [5] 5) (some none), isTold (told [6] 6) (some (some .keyCompromise)), isTold (told [7] 7) (some (some .unspecified)), isTold (told [6] 5) none,
    isTold (orElse .undetermined fun _ => .notRevoked) (some none), isTold (orElse (.revoked .superseded) fun _ => .notRevoked) (some (some .superseded))
  ]

end Crypto.Test.Ocsp
