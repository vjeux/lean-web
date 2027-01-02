import Crypto.Cms.Advanced
import Crypto.Cms.Enveloped
import Pdf.Interactive.Signature

/-!
# Who has signed, and whether they still count (ISO 32000-2, 12.8.3 to 12.8.5)

What `Verifier` asks of the standards for signatures: RFC 5652 for messages, RFC 8017 for a signature by itself, RFC 3161 and RFC 5816 for stamps, RFC 5280 and RFC 6960 for certificates, and EN 319 122-1 for what a signature says beside. Nobody is trusted unless whoever asks says so (`Trust`), and the time and all lists and answers come from them or from the document.

An answer is `valid`, `invalid` or `unknown`. It is unknown where something is missing that somebody else could have: a certificate, a path to somebody who is trusted, whether one was revoked, an algorithm, or a policy for signatures. All else that fails is invalid.
-/

namespace Pdf.Signature

open Crypto.Asn1 (Fault Result)
open Crypto.Ber (Tlv Octets)
open Crypto.Pkix (Anchored Evidence Judgment When RevocationList)
open Crypto.Cms (Message SignedData SignerInfo)

/-- A policy for signatures that somebody knows, by its identifier: its document, where they have it, and whether a signature keeps to it. -/
structure KnownPolicy where
  id : List Nat
  document : Option ByteArray := none
  allows : SignerInfo → Bool := fun _ => true

/-- What somebody goes by who verifies. The text leaves it to them whom they trust and what else they want of a signature (12.8.3.1, 0xbb3d18f0; 12.8.3.3.1, 0x232067b9; 12.8.3.4.5: 0xe92fc196, 0x899018fa). -/
structure Trust where
  /-- Whom they trust for signers. -/
  anchors : List Anchored := []
  /-- Whom they trust for stamps, where these are others (12.8.3.4.5, 0x899018fa). -/
  stampAnchors : Option (List Anchored) := none
  /-- Certificates, lists and answers that they have beside those of the document (12.8.3.4.6: 0xb87d4d23, 0x077174be). -/
  certificates : List Crypto.Pkix.Certificate := []
  lists : List RevocationList := []
  answers : List Crypto.Ocsp.BasicResponse := []
  /-- Whether a certificate counts of which nobody can tell whether it was revoked. The text has every one checked (12.8.3.4.7, 0xc088f925). -/
  takesUnknown : Bool := false
  /-- How old an answer about a certificate may be that doesn't say when there is a newer one, in seconds: a day, where RFC 6960, 3.2 says "sufficiently recent" (`docs/open-points.md`). -/
  mostAge : Option Nat := some 86400
  /-- For which purposes a certificate that names some can sign documents. The text names none, and then any do. -/
  purposes : Option (List (List Nat)) := none
  /-- How they compare names beyond ASCII, which signatures of Ed25519 they take, and which extensions of certificates they know. -/
  prepare : Crypto.Pkix.Preparation := Crypto.Pkix.asciiOnly
  signatures : Crypto.Pkix.SignatureRule := {}
  recognizes : List Nat → Bool := fun _ => false
  /-- The policies for signatures that they know (12.8.3.4.4, 0x4c181703). -/
  policies : List KnownPolicy := []
  /-- What a stamp has to be, such as of some policies. -/
  stamps : Crypto.Tsp.ClientRule := {}

/-! ## What stands in `Contents` -/

/-- The encoding in `Contents`, without the zeros that fill its place (12.8.3.3.1: 0x49183204, 0x4f3bad91). Something else behind it was signed by nobody. -/
def encodingIn (contents : ByteArray) : Result Tlv := do
  let (tree, rest) ← Crypto.Ber.readTlv (contents.size + 1) contents.toList
  if rest.any (· ≠ 0) then throw ⟨"ISO 32000-2, 12.8.3.3.1", "something stands behind the signature"⟩
  return tree

def octetsOf (own : Tlv) : ByteArray := ⟨own.write.toArray⟩

/-- The signed message in it. Certificates of attributes can come with it as well (12.8.3.3.1, 0x9131ba72), which say nothing of whose signature it is, so that nobody here looks at them. -/
def messageIn (contents : ByteArray) : Result SignedData := do
  match ← Message.read (octetsOf (← encodingIn contents)) with
  | .signed own => return own
  | _ => throw ⟨"ISO 32000-2, 12.8.3.3.1", "the message isn't signed"⟩

/-! ## Data about revocation that the signer has signed (12.8.3.3.2) -/

/-- The attribute for them, 1.2.840.113583.1.1.8 (12.8.3.3.2, 0x6b699533). -/
def idRevocationArchive : List Nat := [1, 2, 840, 113583, 1, 1, 8]

/-- The lists and the answers in it, which are in two of three parts that can each be missing, in their order and each with a tag around a SEQUENCE (12.8.3.3.2: 0x0e954bf7, 0xd3d669c7, 0x0f75c8c2, 0x39fbdf89, 0xcb1ebe25, 0xad9f71f2). What is in the third one nobody here knows, beyond its type and its octets (12.8.3.3.2, 0xa33d59ba). -/
def archivedIn (value : ByteArray) : Result (List RevocationList × List Crypto.Ocsp.BasicResponse) := do
  let wrong {α : Type} : Result α := throw ⟨"ISO 32000-2, 12.8.3.3.2", "the data about revocation are no value of their type"⟩
  let sequence : Crypto.Asn1.Tag := ⟨.universal, 16⟩
  let .constructed own _ parts ← Crypto.Ber.readTree value.toList | wrong
  if own ≠ sequence then wrong
  let numbers := parts.map (·.tag.number)
  if !(parts.all fun one => one.tag.class = .context && one.tag.number < 3) || !numbers.Pairwise (· < ·) then wrong
  let items (n : Nat) : Result (List ByteArray) := match parts.find? (·.tag.number = n) with
    | none => return []
    | some (.constructed _ _ [.constructed tag _ items]) => if tag = sequence then return items.map octetsOf else wrong
    | some _ => wrong
  let lists ← (← items 0).mapM fun one => RevocationList.read one .basic
  let answers ← (← items 1).mapM fun one => do match ← Crypto.Ocsp.Response.read one .basic with
    | .basic own => return own
    | _ => wrong
  (← items 2).forM fun one => do match ← Crypto.Ber.readTree one.toList with
    | .constructed _ _ [type, octets] => if type.tag ≠ ⟨.universal, 6⟩ || octets.tag ≠ ⟨.universal, 4⟩ then wrong
    | _ => wrong
  return (lists, answers)

/-- Those of a signer, if the attribute is there, which has to be a signed one (12.8.3.3.1, 0x150adbb1). -/
def archiveOf (signer : SignerInfo) : Result (List RevocationList × List Crypto.Ocsp.BasicResponse) := do
  match ← Crypto.Cms.single (signer.signedAttributes.getD []) idRevocationArchive "ISO 32000-2, 12.8.3.3.2" with
  | some value => archivedIn value
  | none => return ([], [])

/-! ## Whether the signature is the signer's -/

def ofJudgment {α : Type} : Judgment α → Verdict
  | .good _ => .valid
  | .bad why => .invalid s!"{why.rule}: {why.what}"
  | .unknown why => .unknown s!"{why.rule}: {why.what}"

/-- The signer's certificate among some. One that the signature means by its name and number, and that doesn't have the signed hash, makes it invalid (12.8.3.4.5: 0xd873cf93, 0x4f2aedcf); without any nobody can say. In `ETSI.CAdES.detached` the hash alone counts, and the issuer beside it is a hint (EN 319 122-1, 5.2.2). -/
def certificateOf (trust : Trust) (format : SignatureFormat) (signer : SignerInfo) (all : List Crypto.Pkix.Certificate) : Judgment Crypto.Pkix.Certificate :=
  match Crypto.Cms.signerAmong signer all trust.prepare (format = .cades) with
  | .error why => .ofResult (.error why)
  | .ok (some own) => .good own
  | .ok none =>
    if (signer.certificateIn all trust.prepare).isSome then .bad ⟨"ISO 32000-2, 12.8.3.4.5", "the certificate isn't the one that is signed"⟩
    else .unknown ⟨"ISO 32000-2, 12.8.3.3.1", "nobody has the signer's certificate"⟩

/-- The attributes of a signature whose values are checked here: those of RFC 5652, 11, RFC 5035, RFC 6211 and RFC 2985, of EN 319 122-1, and of PDF. -/
def knownAttributes : List (List Nat) :=
  [Crypto.Cms.idContentType, Crypto.Cms.idMessageDigest, Crypto.Cms.idSigningTime, Crypto.Cms.idAlgorithmProtection, Crypto.Cms.idSigningCertificate, Crypto.Cms.idSigningCertificateV2, Crypto.Cms.idRandomNonce, Crypto.Cms.idSequenceNumber,
    Crypto.Cms.idSigningDescription, Crypto.Cms.idCapabilities, idRevocationArchive] ++ Crypto.Cms.Advanced.all.map (·.oid)

/-- Several judgments, all of which have to be good: one that is bad says more than one that nobody knows. -/
def allGood (all : List (Judgment Unit)) : Judgment Unit :=
  let isBad : Judgment Unit → Bool | .bad _ => true | _ => false
  let isGood : Judgment Unit → Bool | .good _ => true | _ => false
  (all.find? isBad).getD ((all.find? (!isGood ·)).getD (.good ()))

/-- What comes of the signatures of a message: every signer has to have one that is good, for "the successful validation of one signature associated with a given signer is usually treated as a successful signature by that signer" (RFC 5652, 5). Signers are told apart by what names them. -/
def bySigner (signers : List SignerInfo) (judge : SignerInfo → Judgment Unit) : Judgment Unit :=
  let all := signers.map fun one => (one.signer, judge one)
  let best (who : Crypto.Cms.Identifier) : Judgment Unit :=
    let own := (all.filter (·.1 = who)).map (·.2)
    let of (isIt : Judgment Unit → Bool) := own.find? isIt
    -- [RFC 5652: 5.1/32]
    ((of fun | .good _ => true | _ => false).or (of fun | .unknown _ => true | _ => false)).getD (allGood own)
  allGood ((all.map (·.1)).eraseDups.map best)

/-- Whether all signatures of a message are those of their signers, over this content (12.8.3.3.1: 0xdfbb5a53, 0x6c4d5add; 12.8.3.4.5: 0xe7ce7229, 0x24385ec2). A certificate in the message that can't be read is none. -/
def judgeMessage (trust : Trust) (format : SignatureFormat) (own : SignedData) (content : ByteArray) (check : SignerInfo → Judgment Unit) : Judgment Unit :=
  let all := (({} : Evidence).withMaterial own.material).certificates ++ trust.certificates
  if own.signers.isEmpty then .bad ⟨"ISO 32000-2, 12.8.3.3.1", "nobody has signed the message"⟩
  else bySigner own.signers fun signer => match certificateOf trust format signer all with
    | .bad why => .bad why
    | .unknown why => .unknown why
    | .good certificate =>
      match signer.verify (some own.content.type) content =<< Crypto.Cms.keyOf certificate all trust.prepare with
      | .error why => .ofResult (.error why)
      | .ok () => check signer

/-- What `ETSI.CAdES.detached` asks besides (12.8.3.4.3 and 12.8.3.4.4):
- plain data as the type of the content (0xbd484251), and the signer's certificate by its hash in a signed attribute (0x827934bd);
- no signature on a signature, and no references to other contents, identifiers of this one or hints at its type (0xed94467b);
- proper values of all signed attributes (0xf531edbc; 0xc2841456, 0x950974da, 0x4644ef5d, 0xa227b376), which `advancedFacts` reads, so that one that nobody knows leaves it open;
- what the policy asks that the signature names (0x4c181703), by its document. -/
def checkCades (trust : Trust) (own : SignedData) (signer : SignerInfo) (signed : ByteArray) : Judgment Unit :=
  let wrong (rule what : String) : Result Unit := throw ⟨s!"ISO 32000-2, {rule}", what⟩
  let attributes := signer.signedAttributes.getD []
  let all := attributes ++ signer.unsignedAttributes.getD []
  let checked : Result Crypto.Cms.AdvancedFacts := do
    if own.content.type ≠ Crypto.Cms.idData then wrong "12.8.3.4.3 a" "the content is no plain data"
    if (← Crypto.Cms.signingCertificates signer).isEmpty then wrong "12.8.3.4.3 f" "the signer's certificate isn't among what is signed"
    if all.any fun one => one.type = Crypto.Cms.idCountersignature || [Crypto.Cms.Advanced.reference, .identifier, .hints].any (·.oid = one.type) then
      wrong "12.8.3.4.3 i" "the signature has an attribute that it mustn't have"
    let _ ← archiveOf signer
    signer.advancedFacts signed
  let dotted (id : List Nat) : String := ".".intercalate (id.map toString)
  match checked with
  | .error why => .ofResult (.error why)
  | .ok facts => match attributes.find? (!knownAttributes.contains ·.type), facts.policy, facts.contentStamp.map fun token => judgeMessage trust .timestamp token.signed token.content fun _ => .good () with
    -- A stamp of the content says something only if it is its authority's. Whom one trusts for that is not asked here.
    | _, _, some (.bad why) => .bad why
    | some one, _, _ => .unknown ⟨"ISO 32000-2, 12.8.3.4.4", s!"nobody knows the signed attribute {dotted one.type}"⟩
    | none, none, _ => .good ()
    | none, some policy, _ => match trust.policies.find? (·.id = policy.id) with
      | none => .unknown ⟨"ISO 32000-2, 12.8.3.4.4", s!"nobody knows the policy {dotted policy.id}"⟩
      | some known => .ofResult do
        known.document.forM policy.isOf
        if !known.allows signer then throw ⟨"ISO 32000-2, 12.8.3.4.4", "the signature doesn't keep to its policy"⟩

/-- A signature by itself, which is an OCTET STRING with one of PKCS #1 in it (12.8.3.2: 0xff16351d, 0xd639a2a3; table 255, 0x8d6e6c64). The signature says which hash function it has, whatever the name of the format says (table 260, note a), and the first certificate is the signer's (table 255, 0xaa69c209). -/
def judgeBare (trust : Trust) (contents : ByteArray) (certificates : List ByteArray) (signed : ByteArray) : Judgment Unit :=
  let all := certificates.filterMap fun one => (Crypto.Pkix.Certificate.read one).toOption
  match (certificates.head?).map Crypto.Pkix.Certificate.read with
  | none => .unknown ⟨"ISO 32000-2, 12.8.3.2", "nobody has the signer's certificate"⟩
  | some (.error why) => .bad why
  | some (.ok certificate) => .ofResult do
    let .primitive tag _ signature ← encodingIn contents | throw ⟨"ISO 32000-2, 12.8.3.2", "the signature is no string of octets"⟩
    if tag ≠ Crypto.Cms.octetString then throw ⟨"ISO 32000-2, 12.8.3.2", "the signature is no string of octets"⟩
    let key ← Crypto.Cms.keyOf certificate (all ++ trust.certificates) trust.prepare
    let bits := Crypto.Pkix.bitsOfOctets ⟨signature.toArray⟩
    if !(Crypto.Rsa.DigestAlgorithm.ripemd160 :: Crypto.Pkix.digests).any fun digest => Crypto.Pkix.verifies trust.signatures key (.pkcs1 digest) signed bits then
      throw ⟨"ISO 32000-2, 12.8.3.2", "this key has made no such signature"⟩

/-- Whether a signature is that of its signer for some bytes, by its format. -/
def judgeSignature (trust : Trust) (format : SignatureFormat) (contents : ByteArray) (certificates : List ByteArray) (signed : ByteArray) : Judgment Unit :=
  let message (then_ : SignedData → Judgment Unit) : Judgment Unit := match messageIn contents with
    | .ok own => then_ own
    | .error why => .ofResult (.error why)
  match format with
  | .rsaSha1 => judgeBare trust contents certificates signed
  -- The bytes are not in the message (12.8.3.3.1: 0xca442bf2, 0x3a844adc).
  | .cmsDetached => message fun own => if own.content.content.isSome then .bad ⟨"ISO 32000-2, 12.8.3.3.1", "the message has a content of its own"⟩
    else judgeMessage trust format own signed fun signer => .ofResult do let _ ← archiveOf signer
  -- Their SHA-1 digest is in it, as plain data, and is what is signed (12.8.3.3.1: 0x3a33e45f, 0x6c67e36e).
  | .cmsSha1 => message fun own => if own.content.type ≠ Crypto.Cms.idData || own.content.content ≠ some (Crypto.Hash.sha1.digest signed) then .bad ⟨"ISO 32000-2, 12.8.3.3.1", "the message has another digest than the document"⟩
    else judgeMessage trust format own (Crypto.Hash.sha1.digest signed) fun signer => .ofResult do let _ ← archiveOf signer
  -- One signer, and a content that is elsewhere (12.8.3.4.3, 0x163af896).
  | .cades => message fun own => if own.signers.length ≠ 1 then .bad ⟨"ISO 32000-2, 12.8.3.4.3 d", "the message hasn't one signer"⟩
    else if own.content.content.isSome then .bad ⟨"ISO 32000-2, 12.8.3.4.1", "the message has a content of its own"⟩
    else judgeMessage trust format own signed (checkCades trust own · signed)
  -- A token over the bytes (12.8.5.2: 0x59aed78d, 0xdb95ec42; table 255, 0x01ce05d6).
  | .timestamp => match encodingIn contents >>= fun own => Crypto.Tsp.Token.read (octetsOf own) with
    | .error why => .ofResult (.error why)
    | .ok token => match token.covers signed, token.wrong? { trust.stamps with policies := none } with
      | .error why, _ => .ofResult (.error why)
      | _, some why => .bad why
      | .ok (), none => match judgeMessage trust format token.signed token.content fun _ => .good () with
        | .good () => .ofResult do let _ ← token.signer trust.certificates trust.signatures trust.prepare
        | other => other

/-! ## Whether its certificates were good -/

/-- What a check goes by: what the one who asks has, the data for the signature from the document, and what the signature brings itself. What can't be read among the document's data counts as if it weren't there. -/
def evidenceFor (trust : Trust) (chain lists answers : List ByteArray) (material : Crypto.Cms.Material := {}) (signers : List SignerInfo := []) : Result Evidence := do
  let archived ← signers.mapM archiveOf
  let own : Evidence := {
    anchors := trust.anchors, prepare := trust.prepare, signatures := trust.signatures, recognizes := trust.recognizes, takesUnknown := trust.takesUnknown, mostAgeWithoutNext := trust.mostAge
    certificates := (chain.filterMap fun one => (Crypto.Pkix.Certificate.read one).toOption) ++ trust.certificates
    lists := archived.flatMap (·.1) ++ (lists.filterMap fun one => (RevocationList.read one .basic).toOption) ++ trust.lists
    responses := archived.flatMap (·.2) ++ (answers.filterMap fun one => match Crypto.Ocsp.Response.read one .basic with | .ok (.basic own) => some own | _ => none) ++ trust.answers }
  return own.withMaterial material

def ValidationTime.moment : ValidationTime → Int
  | .now time | .stamped time => time

/-- When certificates have to be good, and which lists and answers say something of it:
- now: a list of between `thisUpdate` and `nextUpdate`, and so one that says when it ends (12.8.3.4.7, 0x70de6676). An answer has to be from before the end of the signer's certificate (0x6d3867cc), which has to hold anyway (0x017ad80a), and as new as RFC 6960, 3.2 wants it;
- at a time in the past: lists and answers of before the end of the signer's certificate, `until_`, a list that ends after that time and an answer that was given after it (12.8.3.4.8: 0x212df311, 0xec63941c, 0xac33357b, 0x73dd3939). With `takesEarlier` an answer of before counts as well that held then. -/
def whenOf (time : ValidationTime) (until_ : Option Int := none) (takesEarlier : Bool := true) : When := match time with
  | .now moment => { time := moment, listsNeedAnEnd := true }
  | .stamped moment => { When.stamped moment with listsNeedAnEnd := true, madeBy := until_, takesEarlier }

/-- The evidence for stamps, whose authorities can be trusted by others. -/
def Trust.forStamps (trust : Trust) (own : Evidence) : Evidence := { own with anchors := trust.stampAnchors.getD trust.anchors }

def Trust.stampRule (trust : Trust) : Crypto.Tsp.ClientRule := { trust.stamps with prepare := trust.prepare, signatures := trust.signatures }

def tokenIn (contents : ByteArray) : Result Crypto.Tsp.Token := do Crypto.Tsp.Token.read (octetsOf (← encodingIn contents))

/-- The earliest time that stamps prove: of a document's own token, or of the tokens that stand on each signature of the message (12.8.3.3.1, 0xb5226a7c; 12.8.3.4.3: 0x6937bff7, 0x07e4c755; 12.8.4.2, 0x8047767f). The certificates of whoever gave them are checked at the given time, which is the present one or that of a later stamp (12.8.3.4.8: 0x415a0112, 0x714c8161), and one that was
revoked leaves the time as it is only if a reason stands there, which is no compromise of a key, and if that was after the stamp (0xdff480e4, 0xaffe4f40, 0x503ba5f6). Otherwise the stamp is as good as none (0xad66f987, 0x5a5064e3). -/
def provenBy (trust : Trust) (format : SignatureFormat) (contents : ByteArray) (chain lists answers : List ByteArray) (time : ValidationTime) : Option Int := do
  match format with
  | .rsaSha1 => none
  | .timestamp => ((← (tokenIn contents).toOption).provenTime (trust.forStamps (← (evidenceFor trust chain lists answers).toOption)) (whenOf time) trust.stampRule).toOption
  | _ =>
    let own ← (messageIn contents).toOption
    let evidence := trust.forStamps (← (evidenceFor trust chain lists answers own.material own.signers).toOption)
    let times ← own.signers.mapM fun signer => Crypto.Tsp.provenTime? (if format = .cades then signer.withSingleStamps else signer) evidence (whenOf time) trust.stampRule
    -- All signatures of the message were there when the last of them was.
    times.max?

/-- Whether the certificate of a signer was good: a path leads to it from somebody who is trusted (12.8.3.4.5: 0xe92fc196, 0xa8fb6fd2), none of its certificates was revoked (12.8.3.4.6: 0x1ef82b29, 0x56bcdc8c; 12.8.3.4.7, 0xc088f925; 12.8.3.4.8, 0xba6e0952), and its key is one for signatures: "The digitalSignature bit is asserted when the subject public key is used for verifying digital signatures", or
nonRepudiation (RFC 5280, 4.2.1.3). If it names purposes, one of them is one for documents, by whoever verifies (`Trust.purposes`). -/
def judgeCertificate (trust : Trust) (format : SignatureFormat) (evidence : Evidence) (when_ : When) (certificate : Crypto.Pkix.Certificate) (named : List Crypto.Cms.SigningCertificate) : Judgment Unit :=
  if certificate.keyUsage.any fun uses => !uses.contains .digitalSignature && !uses.contains .nonRepudiation then .bad ⟨"RFC 5280, 4.2.1.3", "the signer's key isn't for signatures"⟩
  else if trust.purposes.any fun all => !all.any certificate.isForPurpose then .bad ⟨"RFC 5280, 4.2.1.12", "the signer's certificate is for something else than documents"⟩
  else evidence.judge fun evidence => do
    let _ ← evidence.path when_ certificate { lacks? := Crypto.Cms.missingIn named evidence.certificates evidence.attributeCertificates evidence.prepare (format = SignatureFormat.cades) } (Crypto.Cms.policiesOf named)

/-- Whether the certificates of a signature were good at a time. Those of a document's token are judged as `provenBy` does.

An answer of before a stamp on the signature itself doesn't count in `ETSI.CAdES.detached` (12.8.3.4.8, 0x73dd3939). In the other formats the signer has asked before signing, and signs what came back (12.8.3.3.1: 0x150adbb1, 0xa5eba2f9); and for a later stamp of the document the data were put together before it (12.8.4.2: 0x4326b53d, 0x411a1d38; 12.8.5.3, 0x1ffcc4f9). -/
def judgeCertificates (trust : Trust) (format : SignatureFormat) (contents : ByteArray) (chain lists answers : List ByteArray) (time : ValidationTime) : Judgment Unit :=
  let checked {α : Type} (own : Result α) (then_ : α → Judgment Unit) : Judgment Unit := match own with
    | .ok own => then_ own
    | .error why => .ofResult (.error why)
  match format with
  | .timestamp => checked (tokenIn contents) fun token => checked (evidenceFor trust chain lists answers) fun evidence =>
    -- Nothing is wrong with a stamp of a policy that somebody doesn't know.
    if trust.stamps.policies.any (!·.contains token.info.policy) then .unknown ⟨"RFC 3161, 2.2", "the stamp is of a policy that doesn't count here"⟩
    else (trust.forStamps evidence).judge fun evidence => do let _ ← token.provenTime evidence (whenOf time) trust.stampRule
  | .rsaSha1 => match chain.head? with
    | none => .unknown ⟨"ISO 32000-2, 12.8.3.2", "nobody has the signer's certificate"⟩
    | some first => checked (Crypto.Pkix.Certificate.read first) fun certificate => checked (evidenceFor trust chain lists answers) fun evidence =>
      judgeCertificate trust format evidence (whenOf time (some certificate.notAfter.2)) certificate []
  | _ => checked (messageIn contents) fun own => checked (evidenceFor trust chain lists answers own.material own.signers) fun evidence =>
    bySigner own.signers fun signer => match certificateOf trust format signer evidence.certificates with
      | .bad why => .bad why
      | .unknown why => .unknown why
      | .good certificate => checked (Crypto.Cms.signingCertificates signer) fun named =>
        let hasThisStamp := (Crypto.Tsp.stampsOn signer).any fun one => one.toOption.any (·.info.time.second = time.moment)
        judgeCertificate trust format evidence (whenOf time (some certificate.notAfter.2) (format ≠ .cades || !hasThisStamp)) certificate named

/-- Whoever verifies by the standards, with whom they trust. -/
def Trust.verifier (trust : Trust) : Verifier where
  signature := fun format contents certificates signed => ofJudgment (judgeSignature trust format contents certificates signed)
  stampedTime? := provenBy trust
  certificates := fun format contents chain lists answers time => ofJudgment (judgeCertificates trust format contents chain lists answers time)

end Pdf.Signature
