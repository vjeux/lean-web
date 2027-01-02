import Crypto.Pkix.ListProfile

/-!
# Finding a path, and whom a certificate is for

Whether some sequence of the certificates that are given leads from an anchor to a certificate (spec 063 FR11): RFC 5280, 6.1 says when one is valid, and finding one is left to whoever asks. And whether a certificate is
for the service that somebody wanted to reach (RFC 9525, 6; spec 063 FR12).
-/

namespace Crypto.Pkix

open Crypto.Asn1

/-! ## What else a program asks of a path -/

/-- "If the extension is present, then the certificate MUST only be used for one of the purposes indicated", and `anyExtendedKeyUsage` stands for all: "Applications that require the presence of a particular purpose
MAY reject certificates that include the anyExtendedKeyUsage OID but not the particular OID expected for the application" (RFC 5280, 4.2.1.12), which `takesAny := false` does. -/
def Certificate.isForPurpose (own : Certificate) (purpose : List Nat) (takesAny : Bool := true) : Bool :=
  own.extKeyUsage.all fun uses => uses.contains purpose || takesAny && uses.contains [2, 5, 29, 37, 0]

/-- The uses of a key "that may be consistent" with each purpose that the text defines (RFC 5280, 4.2.1.12; erratum 6414). -/
def usesForPurpose : List (List Nat × List KeyUse) :=
  let kp (n : Nat) : List Nat := [1, 3, 6, 1, 5, 5, 7, 3, n]
  [(kp 1, [.digitalSignature, .keyEncipherment, .keyAgreement]), (kp 2, [.digitalSignature, .keyAgreement]), (kp 3, [.digitalSignature]),
   (kp 4, [.digitalSignature, .nonRepudiation, .keyEncipherment, .keyAgreement]), (kp 8, [.digitalSignature, .nonRepudiation]), (kp 9, [.digitalSignature, .nonRepudiation])]

/-- Whether the key usage of a certificate, if it has one, leaves a use for a purpose: with both extensions "the certificate MUST only be used for a purpose consistent with both extensions. If there is no purpose consistent with both
extensions, then the certificate MUST NOT be used for any purpose" (RFC 5280, 4.2.1.12). Of another purpose nobody here knows what it needs. -/
def Certificate.hasUseFor (own : Certificate) (purpose : List Nat) : Bool :=
  own.extKeyUsage.isNone || own.keyUsage.all fun uses => (usesForPurpose.lookup purpose).all (·.any uses.contains)

/-- What a program can ask of a path besides, as "an application MAY augment this algorithm to further limit the set of valid paths" (RFC 5280, 6.1). -/
structure PathRule where
  /-- A purpose that every certificate of the path with an extended key usage has to have, and not only the last one, as browsers want it. The text has it for the last one: "In general, this extension will appear only
  in end entity certificates" (RFC 5280, 4.2.1.12). -/
  purpose : Option (List Nat) := none
  takesAnyPurpose : Bool := true
  /-- That the last certificate says what it is for: "Certificate using applications MAY require that the extended key usage extension be present and that a particular purpose be indicated" (RFC 5280, 4.2.1.12). -/
  needsPurpose : Bool := false
  /-- That every certificate, and the anchor's own if there is one, keeps to what RFC 5280, 4 demands of whoever makes certificates (`Certificate.departures`). -/
  isStrict : Bool := false
  /-- That the anchor's own certificate is valid at the time, has no critical extension that nobody knows, and is one of a CA that signs certificates. The text "does not specify processing rules for additional
  information included in such certificates" (RFC 5280, 6.2). -/
  checksAnchor : Bool := false
  /-- That what the anchor's own certificate says of names, policies and the length of paths holds for its paths: "certificate extensions can be used to specify recommended inputs to path validation", and
  "Implementations that use self-signed certificates to specify trust anchor information are free to process or ignore such information" (RFC 5280, 6.2). -/
  usesAnchorsLimits : Bool := false
  /-- Which algorithms can sign the certificates below the anchor, and which keys all of them can have, the anchor's own too. No text about certificates refuses SHA-1 or a short key, and browsers do
  (spec 063 FR16). -/
  takesSignature : SignatureAlgorithm → Bool := fun _ => true
  takesKey : PublicKey → Bool := fun _ => true
  /-- What else is wrong with the certificates of a path, the anchor's own in front if there is one: a signature can name some that have to be there (`Crypto.Cms.missingIn`). -/
  lacks? : List Certificate → Option Fault := fun _ => none

/-- The algorithms of signatures that Chromium 159 and Firefox 162 take in a certificate: RSASSA-PKCS1-v1_5, RSASSA-PSS and ECDSA with SHA-256, SHA-384 and SHA-512 (spec 063, annex A), and ML-DSA where `takesMlDsa` says it,
as Chromium does and Firefox only in its nightly builds. -/
def SignatureAlgorithm.isForBrowsers (takesMlDsa : Bool) : SignatureAlgorithm → Bool
  | .pkcs1 digest => isSha2 digest
  | .pss parameters => isSha2 parameters.hash
  | .ecdsa hash => [Hash.sha256, .sha384, .sha512].any (·.outputSize = hash.outputSize)
  | .mlDsa _ => takesMlDsa
  | _ => false
where
  isSha2 (own : Rsa.DigestAlgorithm) : Bool := [Rsa.DigestAlgorithm.sha256, .sha384, .sha512].any (·.oid == own.oid)

/-- The keys that they take: RSA's from `least` bits on, which is 1,024 in Chromium and 2,048 in Firefox below an anchor that comes with it, and those of P-256, P-384 and P-521 by their names (spec 063 FR16 and annex A). -/
def PublicKey.isForBrowsers (least : Nat) (takesMlDsa : Bool) : PublicKey → Bool
  | .rsa _ key => least ≤ Number.len key.n
  | .ec _ (.named id) _ => [[1, 2, 840, 10045, 3, 1, 7], [1, 3, 132, 0, 34], [1, 3, 132, 0, 35]].contains id
  | .mlDsa .. => takesMlDsa
  | _ => false

/-- What the two browsers ask of a path besides, as far as spec 063's annex A has it: a purpose in every certificate that names some, and their algorithms and keys. -/
def PathRule.chromium (purpose : List Nat) : PathRule := { purpose := some purpose, takesSignature := (·.isForBrowsers true), takesKey := (·.isForBrowsers 1024 true) }
def PathRule.firefox (purpose : List Nat) : PathRule := { purpose := some purpose, takesSignature := (·.isForBrowsers false), takesKey := (·.isForBrowsers 2048 false) }

/-- The first thing that a path is without. -/
def PathRule.wrong? (own : PathRule) (now : Moment) (recognizes : List Nat → Bool) (anchor : Option Certificate) (path : List Certificate) : Option Fault :=
  let all := anchor.toList ++ path
  let departure (one : Departure) : Fault := ⟨one.section_, one.what⟩
  let ofAnchor (one : Certificate) : Option Fault :=
    if now < one.notBefore.2 || one.notAfter.2 < now then some ⟨"RFC 5280, 6.2", "the anchor's certificate is not valid now"⟩
    else if (one.version = 3 && !one.isCa) || one.keyUsage.any (!·.contains .keyCertSign) then some ⟨"RFC 5280, 6.2", "the anchor's certificate is none of a CA that signs certificates"⟩
    else wrongExtensions? recognizes one.all
  let purposes := own.purpose.bind fun purpose => if !all.all (·.isForPurpose purpose own.takesAnyPurpose) then some ⟨"RFC 5280, 4.2.1.12", "a certificate of the path is not for this purpose"⟩
    else if path.getLast?.any (!·.hasUseFor purpose) then some ⟨"RFC 5280, 4.2.1.12", "the key of the last certificate has no use that is consistent with this purpose"⟩
    else if own.needsPurpose && path.getLast?.any (·.extKeyUsage.isNone) then some ⟨"RFC 5280, 4.2.1.12", "the last certificate doesn't say what it is for"⟩ else none
  let departures := if !own.isStrict then none else (all.findSome? fun one => one.departures.find? (·.isDemanded)).orElse fun _ =>
    (all.zip (all.drop 1) ++ (all.filter (·.isSelfSigned)).map fun one => (one, one)).findSome? fun (issuer, one) => (departuresBetween issuer one).find? (·.isDemanded)
  let algorithms := if path.any (fun one => ((signatureAlgorithmOf one.outerAlgorithm).bind Except.toOption).any (!own.takesSignature ·)) then some ⟨"spec 063 FR16", "a certificate of the path is signed with an algorithm that isn't taken"⟩
    else if all.any (fun one => ((publicKeyOf one.key).bind Except.toOption).any (!own.takesKey ·)) then some ⟨"spec 063 FR16", "a certificate of the path has a key that isn't taken"⟩ else none
  (if own.checksAnchor then anchor.bind ofAnchor else none).orElse fun _ => purposes.orElse fun _ => algorithms.orElse fun _ => (departures.map departure).orElse fun _ => own.lacks? all

/-- The inputs with what the anchor's own certificate says: its name constraints, how many certificates can be below it, and which policies hold for it. -/
def PathInputs.limitedBy (own : PathInputs) (anchor : Certificate) : PathInputs :=
  let constraints := anchor.policyConstraints.getD {}
  let policies := match anchor.policies with
    | none => own.policies
    | some all => let named := all.map (·.policy); if named.contains anyPolicy then own.policies else if own.policies.contains anyPolicy then named else own.policies.filter named.contains
  { own with
    subtrees := anchor.nameConstraints.elim own.subtrees own.subtrees.and, policies
    needsPolicy := own.needsPolicy || constraints.requireExplicitPolicy = some 0, inhibitsMapping := own.inhibitsMapping || constraints.inhibitPolicyMapping = some 0
    inhibitsAnyPolicy := own.inhibitsAnyPolicy || anchor.inhibitAnyPolicy = some 0
    mostBetween := match own.mostBetween, anchor.basicConstraints.bind (·.pathLength) with
      | some a, some b => some (min a b)
      | a, b => a.orElse fun _ => b }

/-! ## Paths -/

/-- The certificates among some whose subject is the issuer of one. "In conforming CA certificates, the value of the subject key identifier MUST be the value placed in the key identifier field of the authority key
identifier extension" (RFC 5280, 4.2.1.2), and yet "Applications are not required to verify that key identifiers match when performing certification path validation", so that those with another one come last and are not
left out. -/
def issuersOf (prepare : Preparation) (own : Certificate) (all : List Certificate) : List Certificate :=
  let named := all.filter fun one => Name.matches prepare one.subject own.issuer
  let isAnother (one : Certificate) : Bool := match one.subjectKeyIdentifier, own.authorityKeyIdentifier.bind (·.key) with
    | some its, some wanted => its != wanted
    | _, _ => false
  named.filter (!isAnother ·) ++ named.filter isAnother

/-- An anchor with the certificate that it came from, if there was one. -/
structure Anchored where
  anchor : TrustAnchor
  certificate : Option Certificate := none

/-- Whether an anchor may sign lists of revoked certificates, as its own certificate says it: one that has a key usage without `cRLSign` may not. -/
def Anchored.signsLists (own : Anchored) : Bool := own.certificate.all fun one => one.keyUsage.all (·.contains .cRLSign)

/-- Every sequence of certificates from an anchor to one of them, the shortest first, with at most `length` certificates and none twice. Each goes from the anchor on, as `validate` wants it. `steps` is how many
certificates are looked at in all, which is a limit of the profile's and no part of the answer: a search without paths is one without them only where `steps` was enough (spec 063 FR16). -/
def pathsTo (prepare : Preparation) (anchors : List Anchored) (others : List Certificate) (length : Nat) (steps : Nat) (own : Certificate) : List (Anchored × List Certificate) × Bool :=
  -- Each certificate once. A path has their places here, and the names are compared once for each, not for each path.
  let all := others.foldl (init := #[own]) fun all one => if all.any (·.encoded == one.encoded) then all else all.push one
  let placeOf (one : Certificate) : Option Nat := all.findIdx? (·.encoded == one.encoded)
  let issuers := all.map fun one => (issuersOf prepare one all.toList).filterMap placeOf
  let above := all.map fun one => anchors.filter fun of => Name.matches prepare of.anchor.name one.issuer
  let rec go : (length steps : Nat) → List (List Nat) → List (Anchored × List Nat) → List (Anchored × List Nat) × Bool
    | 0, _, open_, found => (found.reverse, open_.isEmpty)
    | length + 1, steps, open_, found =>
      if open_.isEmpty then (found.reverse, true)
      else if steps < open_.length then (found.reverse, false)
      else
        let ends := open_.flatMap fun path => match path with
          | [] => []
          | first :: _ => (above.getD first []).map (·, path)
        let longer := open_.flatMap fun path => match path with
          | [] => []
          | first :: _ => ((issuers.getD first []).filter (!path.contains ·)).map (· :: path)
        go length (steps - open_.length) longer (ends.reverse ++ found)
  let (found, isAll) := go length steps [[0]] []
  (found.map fun (of, path) => (of, path.filterMap (all[·]?)), isAll)

/-- Whether a fault says that something is missing here and not that something is wrong: an algorithm that isn't here (spec 063 FR18), a path that nobody has (FR11), and a limit (FR16). -/
def isLack (own : Fault) : Bool := ["spec 063 FR18", "spec 063 FR11", "spec 063 FR16"].contains own.rule

/-- The first valid path to a certificate from one of the anchors, or, where there is none, a fault: of one that something is missing for, since that one could be valid, and else of the shortest one. There is one when some
sequence of them passes (spec 063 FR11): every sequence is tried, up to the limits. -/
def findPath (inputs : Anchored → PathInputs) (rule : PathRule) (anchors : List Anchored) (others : List Certificate) (own : Certificate) (prepare : Preparation := asciiOnly) (length : Nat := 10)
    (steps : Nat := 100000) : Except Fault (List Certificate × PathOutput) :=
  let (paths, isAll) := pathsTo prepare anchors others length steps own
  let answers : List (Except Fault (List Certificate × PathOutput)) := paths.map fun (of, path) =>
    let inputs := inputs of
    let inputs := { inputs with signsLists := inputs.signsLists && of.signsLists }
    let inputs := if rule.usesAnchorsLimits then of.certificate.elim inputs inputs.limitedBy else inputs
    match validate inputs path with
    | .error (_, why) => .error why
    | .ok output => match rule.wrong? inputs.now inputs.recognizes of.certificate path with
      | some why => .error why
      | none => .ok (path, output)
  match answers.findSome? Except.toOption with
  | some found => .ok found
  | none =>
    let faults := answers.filterMap fun | .error why => some why | .ok _ => none
    match (faults.find? isLack).or faults.head? with
    | some why => .error why
    | none => .error ⟨"spec 063 FR11", if isAll then "no certificate leads to an anchor" else "the search has a limit, and nothing was found up to there"⟩

/-! ## Whether a certificate of a path was revoked -/

/-- How many issuers of lists can stand behind each other (spec 063 FR16): PKITS has two. -/
def mostListIssuers : Nat := 4

/-- The status of a certificate of a path by the lists that are there (RFC 5280, 6.1.3 a 3 and 6.3.3). A list is verified by the key of whoever issued the certificate too, by the anchor's, or by that of a certificate among `others`:
"Obtain and validate the certification path for the issuer of the complete CRL. The trust anchor for the certification path MUST be the same as the trust anchor used to validate the target certificate. If the version of the
CRL issuer's certificate is version 3 (v3), then verify that the key usage extension is present and verify that the cRLSign bit is set" (RFC 10007, 4, for step f). The certificates of that path have their status by the same
lists, so that issuers of lists can stand behind each other, up to `depth` of them (spec 063 FR16). A list can be the one that says something of the certificate whose key signs it: whose path is asked for already, `asked`, counts
as one that has it. With which inputs the path of a list's issuer is validated the text leaves open: here it is for any policy and purpose. -/
def statusBy (own : RevocationInputs) (lists : List RevocationList) (others : List Certificate) (anchor : Anchored) : (depth : Nat) → (asked : List Certificate) → ListIssuer → Certificate → RevocationStatus
  | 0, _, issuer, certificate => revocationStatus own (known issuer) certificate lists
  | depth + 1, asked, issuer, certificate =>
    let found (list : RevocationList) : Option PublicKey := (others.filter fun one => one.signsLists && Name.matches own.prepare one.subject list.issuer).findSome? fun one =>
      let key := if asked.any (·.encoded == one.encoded) then (publicKeyOf one.key).bind Except.toOption else
        -- Whoever issued a list has to have a valid path when it was made, for a time in the past.
        let inputs : Anchored → PathInputs := fun _ => { now := if own.takesLater then max own.now list.thisUpdate.2 else own.now, anchor := anchor.anchor, prepare := own.prepare, signatures := own.signatures, recognizes := own.recognizes
                                                         status := statusBy own lists others anchor depth (one :: asked) }
        (findPath inputs {} [anchor] others one own.prepare).toOption.bind (·.2.key)
      key.filter (list.isSignedBy own.signatures)
    revocationStatus own (fun list => (known issuer list).orElse fun _ => found list) certificate lists
where
  /-- The key of the certificate's issuer or of the anchor, if it is the list's issuer and may sign lists. -/
  known (issuer : ListIssuer) (list : RevocationList) : Option PublicKey :=
    ([issuer, ⟨anchor.anchor.name, anchor.anchor.key, anchor.signsLists⟩].filter fun one => one.signsLists && Name.matches own.prepare one.name list.issuer).findSome? fun one =>
      if list.isSignedBy own.signatures one.key then some one.key else none

/-! ## Whom a certificate is for -/

/-- What somebody wanted to reach, a reference identifier (RFC 9525, 6.1): a name of DNS, or an address; or an address for mail (RFC 9598, 5). -/
inductive Reference where
  | dns (name : String)
  | ip (address : ByteArray)
  | mail (address : String)

/-- An address for mail from elsewhere, such as what somebody typed, in the form that certificates have: "The initial preparation for the email address to compare with the SmtpUTF8Mailbox value is to remove any phrases, comments,
and "<" or ">" characters", which is for whoever has it in a message. "For the setup of the domain part, the following conversions SHALL be performed: 1. Convert all labels that constitute the domain part that include non-ASCII
characters to A-labels […]. 2. Convert all uppercase letters found within the NR-LDH and A-label labels that constitute the domain part to lowercase letters" (RFC 9598, 5). "[T]he Local-part MUST NOT be transformed in any way,
such as by doing case folding or normalization of any kind". `toAscii` makes an A-label of a label, for which one needs Unicode's data (RFC 5891, 5.5); without them there is none. -/
def preparedMail? (toAscii : String → Option String) (address : String) : Option (String × String) := do
  let (first, host) ← mailbox? address fun first => isLocalPart first || first.any (0x80 ≤ ·.toNat) && isLocalPart (first.map fun c => if 0x80 ≤ c.toNat then 'x' else c)
  let labels ← (host.splitOn ".").mapM fun label => if label.toList.all (·.toNat < 0x80) then some label else toAscii label
  return (first, lower (".".intercalate labels))

/-- Whether a name of DNS that a certificate presents is the one that was wanted, "comparing the set of domain name labels using a case-insensitive ASCII comparison", with a wildcard if there is one: "1. There is only
one wildcard character. 2. The wildcard character appears only as the complete content of the left-most label. If the requirements are not met, the presented identifier is invalid and MUST be ignored. A wildcard in a
presented identifier can only match one label in a reference identifier" (RFC 9525, 6.3). `isRegistry` says under which names anybody can have one, such as `com`: a wildcard right below one of these stands for
names of many, which the text leaves to who issues certificates, and Chromium refuses it by the Public Suffix List (spec 063 FR16). -/
def presentsDns (presented wanted : String) (isRegistry : String → Bool := fun _ => false) : Bool :=
  let (own, wanted) := ((lower presented).splitOn ".", (lower wanted).splitOn ".")
  if presented.toList.contains '*' then match own, wanted with
    | "*" :: rest, first :: others => !rest.isEmpty && !isRegistry (".".intercalate rest) && rest.all (fun label => !label.toList.contains '*') && !first.isEmpty && rest == others
    | _, _ => false
  else own == wanted

/-- Whether a certificate is for what was wanted. An address "MUST exactly match the value of an iPAddress entry in subjectAltName, with no partial (e.g., network-level) matching" (RFC 9525, 6.2). Only the names of
`subjectAltName` count: a common name in the subject isn't looked at, for RFC 9525, 1.2 has taken that out. An address for mail is held to those of `SmtpUTF8Mailbox` where its first part isn't of ASCII, when "they are again compared
octet for octet" (RFC 9598, 5), and to those of `rfc822Name` otherwise (RFC 5280, 7.5): "an SmtpUTF8Mailbox and rfc822Name will never match". -/
def Certificate.isFor (own : Certificate) (wanted : Reference) (toAscii : String → Option String := fun _ => none) (isRegistry : String → Bool := fun _ => false) : Bool :=
  (own.subjectAltName.getD []).any fun one => match one, wanted with
    | .rfc822 presented, .mail address => match mailbox? presented, preparedMail? toAscii address with
      | some (first, host), some (wanted, its) => first == wanted && lower host == its
      | _, _ => false
    | .other type value, .mail address => type == smtpUtf8Mailbox && match smtpUtf8Of value, preparedMail? toAscii address with
      | some presented, some (first, host) => first.toList.any (0x80 ≤ ·.toNat) && presented == s!"{first}@{host}"
      | _, _ => false
    | .dns presented, .dns name => presentsDns presented name isRegistry
    | .ip presented, .ip address => presented == address
    | _, _ => false

end Crypto.Pkix
