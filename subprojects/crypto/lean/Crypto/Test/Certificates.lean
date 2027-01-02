import Crypto.Pkix.Bundle
import Crypto.Pkix.Search

/-!
# Certificates made for one rule each

A small writer of certificates and lists, signed with Ed25519, and cases for each rule of names, extensions, paths and lists: what is right, and beside it the same with one thing changed. The suites have real certificates; here every case says which rule it is about.
Lean's interpreter takes minutes for these signatures, so the compiled program says whether they hold (`Crypto.Test.Held`).
-/

namespace Crypto.Test.Certificates

open Crypto.Asn1 Crypto.Ber Crypto.Pkix

/-- The octets of an element of DER: a tag, the length and the contents. -/
def element (tag : UInt8) (own : ByteArray) : ByteArray :=
  let n := own.size
  let size : List UInt8 := if n < 128 then [UInt8.ofNat n] else if n < 256 then [0x81, UInt8.ofNat n] else [0x82, UInt8.ofNat (n / 256), UInt8.ofNat n]
  ⟨(tag :: size).toArray⟩ ++ own

def sequence (all : List ByteArray) : ByteArray := element 0x30 (all.foldl (· ++ ·) .empty)
def setOf (all : List ByteArray) : ByteArray := element 0x31 (all.foldl (· ++ ·) .empty)
def whole (own : Nat) : ByteArray := element 2 (ofNatBE (Number.len own / 8 + 1) own)

/-- The octets of an object identifier. -/
def identifier (own : List Nat) : ByteArray :=
  let rec digits (fuel n : Nat) (out : List UInt8) : List UInt8 := match fuel with
    | 0 => out
    | fuel + 1 => if n < 128 then UInt8.ofNat (n + if out.isEmpty then 0 else 128) :: out else digits fuel (n / 128) (UInt8.ofNat (n % 128 + if out.isEmpty then 0 else 128) :: out)
  match own with
  | a :: b :: more => element 6 ⟨((40 * a + b) :: more |>.flatMap (digits 10 · [])).toArray⟩
  | _ => .empty

def utf8 (own : String) : ByteArray := element 12 own.toUTF8
/-- A name with one attribute, the common name. -/
def name (own : String) : ByteArray := sequence [setOf [sequence [identifier [2, 5, 4, 3], utf8 own]]]
def time (own : String) : ByteArray := element 23 own.toUTF8

/-- An extension: its identifier, whether it is critical, and its value. -/
def extension (id : List Nat) (isCritical : Bool) (own : ByteArray) : ByteArray :=
  sequence ([identifier id] ++ (if isCritical then [element 1 ⟨#[0xFF]⟩] else []) ++ [element 4 own])

def ce (n : Nat) : List Nat := [2, 5, 29, n]
def basic (isCa : Bool) (length : Option Nat := none) : ByteArray := extension (ce 19) true (sequence ((if isCa then [element 1 ⟨#[0xFF]⟩] else []) ++ (length.map whole).toList))
/-- A key usage by the octets of its bits behind the number of those that are not used. -/
def usage (own : List UInt8) : ByteArray := extension (ce 15) true (element 3 ⟨own.toArray⟩)
/-- keyCertSign and cRLSign, and digitalSignature. -/
def ofCa : ByteArray := usage [1, 0x06]
def ofEntity : ByteArray := usage [7, 0x80]
def dns (own : String) : ByteArray := element 0x82 own.toUTF8
def alternative (names : List ByteArray) : ByteArray := extension (ce 17) false (sequence names)
def policies (all : List (List Nat)) (isCritical : Bool := false) : ByteArray := extension (ce 32) isCritical (sequence (all.map fun one => sequence [identifier one]))

/-- The secret key with a number, and what its certificate says of it. -/
def secret (n : Nat) : ByteArray := ofNatBE 32 n
def publicOf (n : Nat) : ByteArray := (Ed25519.publicKey (secret n)).getD .empty
def keyInfo (n : Nat) : ByteArray := sequence [sequence [identifier idEd25519], element 3 (⟨#[0]⟩ ++ publicOf n)]
def algorithm : ByteArray := sequence [identifier idEd25519]

/-- Some octets with their signature behind them. -/
def signedBy (n : Nat) (own : ByteArray) (outer : ByteArray := algorithm) : ByteArray := sequence [own, outer, element 3 (⟨#[0]⟩ ++ (Ed25519.sign (secret n) own).getD .empty)]

/-- A certificate for the key `own`, or for the one of `key`, that the key `by_` signs. -/
def certificate (serial : Nat) (issuer subject : String) (by_ own : Nat) (extensions : List ByteArray) (from_ : String := "260101000000Z") (to : String := "280101000000Z") (version : Nat := 2) (inner : ByteArray := algorithm)
    (outer : ByteArray := algorithm) (key : ByteArray := keyInfo own) : ByteArray :=
  -- Version 1, whose number is 0, is the default, which DER leaves out.
  signedBy by_ (sequence ((if version = 0 then [] else [element 0xA0 (whole version)]) ++ [whole serial, inner, name issuer, sequence [time from_, time to], name subject, key] ++ if extensions.isEmpty then [] else [element 0xA3 (sequence extensions)])) outer

/-- A list of the key `by_`, whose entries are serial numbers with their extensions. -/
def listOf (issuer : String) (by_ : Nat) (entries : List (Nat × List ByteArray)) (extensions : List ByteArray) (from_ : String := "270101000000Z") (to : String := "270201000000Z") : ByteArray :=
  let entry (own : Nat × List ByteArray) : ByteArray := sequence ([whole own.1, time "261201000000Z"] ++ if own.2.isEmpty then [] else [sequence own.2])
  signedBy by_ (sequence ([whole 1, algorithm, name issuer, time from_, time to] ++ (if entries.isEmpty then [] else [sequence (entries.map entry)]) ++ if extensions.isEmpty then [] else [element 0xA0 (sequence extensions)]))

/-- Jan 15 2027. -/
def now : Moment := momentAt 2027 1 15 0 0 0
def root : Thunk ByteArray := .mk fun _ => certificate 1 "Root" "Root" 1 1 [basic true, ofCa]
def read (own : ByteArray) : Option Pkix.Certificate := (Pkix.Certificate.read own).toOption

/-- What the procedure says of a path below the root: `none` for a path that is valid, and otherwise the rule that it breaks and the certificate that breaks it. A certificate that can't be read is the rule `read`. -/
def validated (path : List ByteArray) (change : PathInputs → PathInputs := id) : Option (Nat × String) :=
  match (read root.get).bind TrustAnchor.ofCertificate, path.mapM read with
  | some anchor, some path => match validate (change { now, anchor }) path with
    | .ok _ => none
    | .error (i, why) => some (i, why.rule)
  | _, _ => some (0, "read")

/-- A CA below the root, and somebody below it. -/
def below (extensions : List ByteArray := [basic true, ofCa]) : ByteArray := certificate 2 "Root" "Middle" 1 2 extensions
def leaf (extensions : List ByteArray := [ofEntity, alternative [dns "a.example.com"]]) : ByteArray := certificate 3 "Middle" "Leaf" 2 3 extensions

/-- Constraints on names of DNS: those that are permitted, and those that are not. -/
def constraints (permitted excluded : List String) : ByteArray :=
  let trees (tag : UInt8) (all : List String) : List ByteArray := if all.isEmpty then [] else [element tag ((all.map fun one => sequence [dns one]).foldl (· ++ ·) .empty)]
  extension (ce 30) true (sequence (trees 0xA0 permitted ++ trees 0xA1 excluded))

def policy (n : Nat) : List Nat := [1, 3, 6, 1, 4, 1, 99999, n]

/-- The path holds, with the inputs changed so. -/
def isRight (path : List ByteArray) (change : PathInputs → PathInputs := id) : Bool := validated path change == none
/-- It stops at this certificate by this rule. -/
def stops (path : List ByteArray) (at_ : Nat) (rule : String) (change : PathInputs → PathInputs := id) : Bool := validated path change == some (at_, rule)
def needs : PathInputs → PathInputs := fun own => { own with needsPolicy := true, policies := [policy 1] }

/-- spec 063 FR4: each check of RFC 5280, 6.1 by its own certificates: the path as it should be, and the rule that stops it where one thing is otherwise. -/
def certificate_paths_cases (_ : Unit) : Bool :=
  isRight [below, leaf]
    -- 6.1.3 a: the signature, the time, and the name of the issuer.
    && stops [below, certificate 3 "Middle" "Leaf" 7 3 [ofEntity]] 2 "RFC 5280, 6.1.3 a 1" && stops [below, certificate 3 "Middle" "Leaf" 2 3 [ofEntity] (inner := sequence [identifier idEd448])] 2 "RFC 5280, 4.1.1.2"
    && stops [below, certificate 3 "Middle" "Leaf" 2 3 [ofEntity] "270116000000Z"] 2 "RFC 5280, 6.1.3 a 2" && stops [below, certificate 3 "Middle" "Leaf" 2 3 [ofEntity] "260101000000Z" "270114235959Z"] 2 "RFC 5280, 6.1.3 a 2"
    && isRight [below, certificate 3 "Middle" "Leaf" 2 3 [ofEntity] "270115000000Z" "270115000000Z"] && stops [below, certificate 3 "Other" "Leaf" 2 3 [ofEntity]] 2 "RFC 5280, 6.1.3 a 4"
    && stops [below, leaf] 2 "RFC 5280, 6.1.3 a 3" (fun own => { own with status := fun _ one => if one.serial = 3 then .revoked .keyCompromise else .notRevoked })
    -- 6.1.4 k to n: who may sign certificates, and how many can follow.
    && stops [below [ofCa], leaf] 1 "RFC 5280, 6.1.4 k" && stops [below [basic false, ofCa], leaf] 1 "RFC 5280, 6.1.4 k" && stops [below [basic true, ofEntity], leaf] 1 "RFC 5280, 6.1.4 n" && isRight [below [basic true], leaf]
    && stops [certificate 2 "Root" "Middle" 1 2 [] (version := 0), leaf] 1 "RFC 5280, 6.1.4 k" && isRight [certificate 2 "Root" "Middle" 1 2 [] (version := 0), leaf] (fun own => { own with isKnownCa := fun _ => true })
    && stops [below [basic true (some 0), ofCa], certificate 4 "Middle" "Low" 2 4 [basic true, ofCa], certificate 5 "Low" "Leaf" 4 5 [ofEntity]] 2 "RFC 5280, 6.1.4 l"
    && isRight [below [basic true (some 1), ofCa], certificate 4 "Middle" "Low" 2 4 [basic true, ofCa], certificate 5 "Low" "Leaf" 4 5 [ofEntity]]
    -- One that is issued to itself doesn't count.
    && isRight [below [basic true (some 0), ofCa], certificate 4 "Middle" "Middle" 2 4 [basic true, ofCa], certificate 5 "Middle" "Leaf" 4 5 [ofEntity]]

/-- spec 063 FR4: the rest of them: extensions, names and policies (RFC 5280, 4.2 and 6.1.3 b to f). -/
def certificate_names_and_policies_cases (_ : Unit) : Bool :=
    -- 4.2: what nobody knows, and what is there twice.
    stops [below, leaf [ofEntity, extension [1, 2, 3] true (sequence [])]] 2 "RFC 5280, 4.2" && isRight [below, leaf [ofEntity, extension [1, 2, 3] false (sequence [])]] && stops [below, leaf [ofEntity, ofEntity]] 2 "RFC 5280, 4.2"
    && isRight [below, leaf [ofEntity, extension [1, 2, 3] true (sequence [])]] (fun own => { own with recognizes := (· == [1, 2, 3]) })
    -- 6.1.3 b and c: names.
    && isRight [below [basic true, ofCa, constraints ["example.com"] []], leaf] && stops [below [basic true, ofCa, constraints ["example.org"] []], leaf] 2 "RFC 5280, 6.1.3 b"
    && stops [below [basic true, ofCa, constraints ["example.com"] ["a.example.com"]], leaf] 2 "RFC 5280, 6.1.3 c" && isRight [below [basic true, ofCa, constraints [] ["b.example.com"]], leaf]
    && stops [below, leaf] 2 "RFC 5280, 6.1.3 b" (fun own => { own with subtrees := { forbidden := [2] } })
    && stops [below [basic true, ofCa, constraints [] ["b.example.com"]], leaf [ofEntity, alternative [dns "*.example.com"]]] 2 "RFC 5280, 6.1.3 c"
    -- 6.1.3 d to f, and 6.1.5 g: policies.
    && stops [below, leaf] 1 "RFC 5280, 6.1.3 f" needs && isRight [below [basic true, ofCa, policies [policy 1]], leaf [ofEntity, policies [policy 1]]] needs
    && stops [below [basic true, ofCa, policies [policy 1]], leaf [ofEntity, policies [policy 2]]] 2 "RFC 5280, 6.1.3 f" needs && stops [below [basic true, ofCa, policies [policy 2]], leaf [ofEntity, policies [policy 2]]] 2 "RFC 5280, 6.1.5 g" needs
    && isRight [below [basic true, ofCa, policies [anyPolicy]], leaf [ofEntity, policies [policy 1]]] needs
    && stops [below [basic true, ofCa, policies [anyPolicy]], leaf [ofEntity, policies [policy 1]]] 1 "RFC 5280, 6.1.3 f" (fun own => { needs own with inhibitsAnyPolicy := true })
    && isRight [below [basic true, ofCa, policies [policy 1], extension (ce 33) true (sequence [sequence [identifier (policy 1), identifier (policy 2)]])], leaf [ofEntity, policies [policy 2]]] needs
    && stops [below [basic true, ofCa, policies [policy 1], extension (ce 33) true (sequence [sequence [identifier (policy 1), identifier (policy 2)]])], leaf [ofEntity, policies [policy 2]]] 2 "RFC 5280, 6.1.3 f" (fun own => { needs own with inhibitsMapping := true })
    && stops [below [basic true, ofCa, policies [policy 1], extension (ce 33) true (sequence [sequence [identifier (policy 1), identifier anyPolicy]])], leaf] 1 "RFC 5280, 6.1.4 a"
    -- RFC 9608: a certificate that nobody can ask for, and that is one of a CA.
    && isRight [below, leaf [ofEntity, extension (ce 56) false nullParameters]] && stops [below [basic true, ofCa, extension (ce 56) false nullParameters], leaf] 1 "RFC 9608, 3"
    && stops [below, below] 1 "RFC 5280, 6.1"

/-- The content of an extension that can be read, and whether it can. -/
def content (id : List Nat) (own : ByteArray) (isCritical : Bool := false) : Option Content := ((Extension.mk id isCritical own).content?.getD (.error default)).toOption

/-- spec 063 FR10: an extension of each kind by its own syntax, and one whose octets are another type's. What isn't known stays as it is, and where it isn't critical, what stands behind a sequence that somebody made longer is left out (RFC 5280, B). -/
def certificate_extensions_cases (_ : Unit) : Bool :=
  let key := ofNatBE 20 7
  let more := element 0x80 ⟨#[1]⟩
  let isRead (n : Nat) (own : ByteArray) (is : Content → Bool) : Bool := (content (ce n) own).any is && (content (ce n) (element 0x1F own)).isNone
  isRead 35 (sequence [element 0x80 key]) (fun | .authorityKeyIdentifier one => one.key == some key && one.issuer.isNone && one.serial.isNone | _ => false)
    && isRead 14 (element 4 key) (fun | .subjectKeyIdentifier one => one == key | _ => false)
    && isRead 15 (element 3 ⟨#[7, 0x08, 0x80]⟩) (fun | .keyUsage one => one == [.keyAgreement, .decipherOnly] | _ => false)
    && isRead 32 (sequence [sequence [identifier (policy 1), sequence [sequence [identifier [1, 3, 6, 1, 5, 5, 7, 2, 1], element 22 "http://a.example/".toUTF8]]]]) (fun
      | .certificatePolicies [one] => one.policy == policy 1 && one.qualifiers == [.cps "http://a.example/"] | _ => false)
    && isRead 33 (sequence [sequence [identifier (policy 1), identifier (policy 2)]]) (fun | .policyMappings one => one == [(policy 1, policy 2)] | _ => false)
    && isRead 17 (sequence [dns "a.example.com", element 0x87 ⟨#[192, 0, 2, 1]⟩]) (fun | .subjectAltName [.dns one, .ip two] => one == "a.example.com" && two == ⟨#[192, 0, 2, 1]⟩ | _ => false)
    && isRead 18 (sequence [element 0x86 "http://a.example/".toUTF8]) (fun | .issuerAltName [.uri one] => one == "http://a.example/" | _ => false)
    && isRead 9 (sequence [sequence [identifier [1, 2, 3], setOf [whole 5]]]) (fun | .subjectDirectoryAttributes one => one == [([1, 2, 3], [whole 5])] | _ => false)
    && isRead 19 (sequence [element 1 ⟨#[0xFF]⟩, whole 3]) (fun | .basicConstraints one => one == { isCa := true, pathLength := some 3 } | _ => false)
    && isRead 30 (sequence [element 0xA0 (sequence [dns "example.com"])]) (fun | .nameConstraints one => (one.permitted.getD []).length = 1 && one.excluded.isNone | _ => false)
    && isRead 36 (sequence [element 0x80 ⟨#[0]⟩, element 0x81 ⟨#[2]⟩]) (fun | .policyConstraints one => one == { requireExplicitPolicy := some 0, inhibitPolicyMapping := some 2 } | _ => false)
    && isRead 37 (sequence [identifier [1, 3, 6, 1, 5, 5, 7, 3, 1]]) (fun | .extKeyUsage one => one == [[1, 3, 6, 1, 5, 5, 7, 3, 1]] | _ => false)
    && isRead 31 (sequence [sequence [element 0xA0 (element 0xA0 (element 0x86 "http://a.example/".toUTF8)), element 0x81 ⟨#[6, 0x40]⟩]]) (fun
      | .crlDistributionPoints [one] => one.reasons == some [.keyCompromise] && one.crlIssuer.isNone && one.name.any (fun | .full [.uri _] => true | _ => false) | _ => false)
    && isRead 54 (whole 4) (fun | .inhibitAnyPolicy one => one = 4 | _ => false) && isRead 20 (whole 12) (fun | .crlNumber one => one = 12 | _ => false) && isRead 27 (whole 11) (fun | .deltaCrlIndicator one => one = 11 | _ => false)
    && isRead 28 (sequence [element 0x84 ⟨#[0xFF]⟩]) (fun | .issuingDistributionPoint one => one.isIndirect && !one.onlyUserCerts && one.name.isNone | _ => false)
    && isRead 21 (element 10 ⟨#[8]⟩) (fun | .crlReason one => one == .removeFromCRL | _ => false) && isRead 24 (element 24 "20270115000000Z".toUTF8) (fun | .invalidityDate one => one = now | _ => false)
    && (content [1, 3, 6, 1, 5, 5, 7, 1, 1] (sequence [sequence [identifier (accessMethod 1), element 0x86 "http://a.example/".toUTF8]])).any (fun | .authorityInfoAccess [one] => one.method == accessMethod 1 | _ => false)
    && (content [1, 3, 6, 1, 5, 5, 7, 1, 11] (sequence [sequence [identifier (accessMethod 5), element 0x86 "http://a.example/".toUTF8]])).any (fun | .subjectInfoAccess [one] => one.method == accessMethod 5 | _ => false)
    && (content (ce 56) nullParameters).any (fun | .noRevAvail => true | _ => false) && (content (ce 56) (whole 1)).isNone
    -- RFC 5280, B: unknown elements.
    && (content (ce 19) (sequence [element 1 ⟨#[0xFF]⟩, more])).any (fun | .basicConstraints one => one.isCa && one.pathLength.isNone | _ => false) && (content (ce 19) (sequence [element 1 ⟨#[0xFF]⟩, more]) true).isNone
    && ((Extension.mk [1, 2, 3] true (whole 1)).content?).isNone
    -- DER, and sequences that must have something in them.
    && (content (ce 19) (sequence [element 1 ⟨#[0]⟩])).isNone && (content (ce 17) (sequence [])).isNone && (content (ce 15) (element 3 ⟨#[0, 0x80]⟩)).isNone

/-- spec 063 FR12: whom a certificate is for (RFC 9525, 6.3 and 6.2; RFC 9598, 5), and when two names are the same (RFC 5280, 7). -/
def server_names_cases (_ : Unit) : Bool :=
  let is (presented wanted : String) : Bool := presentsDns presented wanted
  let isFor (names : List ByteArray) (wanted : Reference) : Bool := (read (certificate 3 "Middle" "www.example.com" 2 3 (if names.isEmpty then [ofEntity] else [alternative names]))).any (·.isFor wanted)
  let mail (own : String) : ByteArray := element 0x81 own.toUTF8
  let other (own : String) : ByteArray := element 0xA0 (identifier smtpUtf8Mailbox ++ element 0xA0 (utf8 own))
  let word := String.ofList [Char.ofNat 0xE9]
  is "www.Example.com" "WWW.example.COM" && !is "example.com" "www.example.com" && is "*.example.com" "foo.example.com" && !is "*.example.com" "bar.foo.example.com" && !is "*.example.com" "example.com"
    && !is "f*.example.com" "foo.example.com" && !is "*.*.example.com" "a.b.example.com" && !is "foo.*.com" "foo.example.com" && !is "*" "com" && !is "*.example.com" ".example.com"
    && !presentsDns "*.co.uk" "example.co.uk" (· == "co.uk") && presentsDns "*.example.co.uk" "a.example.co.uk" (· == "co.uk")
    && isFor [dns "www.example.com"] (.dns "www.example.com") && !isFor [] (.dns "www.example.com") && !isFor [dns "192.0.2.1"] (.ip ⟨#[192, 0, 2, 1]⟩) && isFor [element 0x87 ⟨#[192, 0, 2, 1]⟩] (.ip ⟨#[192, 0, 2, 1]⟩)
    && !isFor [element 0x87 ⟨#[192, 0, 2, 0]⟩] (.ip ⟨#[192, 0, 2, 1]⟩)
    && isFor [mail "Joe@Example.com"] (.mail "Joe@example.COM") && !isFor [mail "Joe@example.com"] (.mail "joe@example.com") && isFor [other (word ++ "@example.com")] (.mail (word ++ "@Example.com")) && !isFor [other "joe@example.com"] (.mail "joe@example.com")
    -- URIs (7.4).
    && normalizedUri "HTTP://User@EXAMPLE.com:80/%7euser/./a/../b?A=%3a#F" == "http://User@example.com/~user/b?A=%3A#F" && normalizedUri "ldap://h:389" == "ldap://h/" && normalizedUri "https://h:80" == "https://h:80/"
    && GeneralName.matches asciiOnly (.uri "http://a/%41") (.uri "http://a/A") && !GeneralName.matches asciiOnly (.uri "http://a/A") (.uri "http://a/a")
    -- Distinguished names (7.1): spaces and the case of letters, and a label of DNS only by its letters.
    && (let one (type : List Nat) (own : String) : Attribute := { type, value := element (if type == domainComponent then 22 else 19) own.toUTF8 }
        (one [2, 5, 4, 3] "  Some  Body").matches asciiOnly (one [2, 5, 4, 3] "some body ") && !(one [2, 5, 4, 3] "some body").matches asciiOnly (one [2, 5, 4, 10] "some body")
          && (one domainComponent "COM").matches asciiOnly (one domainComponent "com") && !(one domainComponent " com").matches asciiOnly (one domainComponent "com"))

/-- The status of the leaf, whose issuer is the CA below the root, by some lists. -/
def statusOf (certificate : ByteArray) (lists : List ByteArray) (useDeltas : Bool := false) (now : Moment := now) : Option String :=
  match read root.get, read below, read certificate, lists.mapM fun one => (RevocationList.read one).toOption with
  | some root, some issuer, some own, some lists => (TrustAnchor.ofCertificate root).bind fun anchor => (publicKeyOf issuer.key).bind fun key => key.toOption.map fun key =>
    match statusBy { now, useDeltas } lists [issuer] { anchor, certificate := some root } 2 [] ⟨issuer.subject, key, issuer.signsLists⟩ own with
    | .notRevoked => "not revoked" | .revoked reason => s!"{reprStr reason}" | .undetermined => "undetermined"
  | _, _, _, _ => none

/-- spec 063 FR12: what lists say of a certificate (RFC 5280, 6.3.3, and RFC 10007): of whom, when, for which reasons, and with what changed since. -/
def revocation_cases (_ : Unit) : Bool :=
  let number (n : Nat) : ByteArray := extension (ce 20) false (whole n)
  let reason (n : UInt8) : ByteArray := extension (ce 21) false (element 10 ⟨#[n]⟩)
  let some_ (n : UInt8) : ByteArray := extension (ce 28) true (sequence [element 0x83 ⟨#[6, n]⟩])
  let fresh : ByteArray := extension (ce 46) false (sequence [sequence [element 0xA0 (element 0xA0 (element 0x86 "http://a.example/".toUTF8))]])
  let base (n : Nat) : ByteArray := extension (ce 27) true (whole n)
  let complete := listOf "Middle" 2 [(3, [reason 1])] [number 5]
  let clean := listOf "Middle" 2 [(4, [])] [number 5, fresh]
  let delta (entries : List (Nat × List ByteArray)) := listOf "Middle" 2 entries [number 6, base 5]
  let compromised := some "Crypto.Pkix.Reason.keyCompromise"
  statusOf leaf [complete] == compromised && statusOf leaf [clean] == some "not revoked" && statusOf leaf [] == some "undetermined" && statusOf leaf [listOf "Middle" 7 [] [number 5]] == some "undetermined"
    && statusOf leaf [listOf "Other" 2 [] [number 5]] == some "undetermined" && statusOf leaf [complete] (now := momentAt 2027 2 2 0 0 0) == some "undetermined" && statusOf leaf [complete] (now := momentAt 2026 12 31 0 0 0) == some "undetermined"
    && statusOf leaf [listOf "Middle" 2 [] [number 5, extension [1, 2, 3] true (sequence [])]] == some "undetermined"
    -- A list for some reasons says nothing of the others.
    && statusOf leaf [listOf "Middle" 2 [] [number 5, some_ 0x40]] == some "undetermined" && statusOf leaf [listOf "Middle" 2 [(3, [reason 1])] [number 5, some_ 0x40]] == compromised
    -- Delta lists: what they add, what they take away, and that they count only where somebody asks for them.
    && statusOf leaf [clean, delta [(3, [reason 1])]] true == compromised && statusOf leaf [clean, delta [(3, [reason 1])]] == some "not revoked" && statusOf leaf [listOf "Middle" 2 [(3, [reason 6])] [number 5, fresh], delta [(3, [reason 8])]] true == some "not revoked"
    && statusOf leaf [clean, listOf "Middle" 2 [(3, [reason 1])] [number 7, base 6]] true == some "not revoked"
    -- An old complete list counts with a delta list that is of now.
    && statusOf leaf [listOf "Middle" 2 [] [number 5, fresh] "261201000000Z" "270101000000Z", delta []] true == some "not revoked" && statusOf leaf [listOf "Middle" 2 [] [number 5, fresh] "261201000000Z" "270101000000Z"] true == some "undetermined"
    && match (RevocationList.read clean).toOption, (RevocationList.read (delta [(3, [reason 1]), (4, [reason 8])])).toOption with
      | some own, some changed => (combined asciiOnly own.complete changed).any fun all => all.number = some 6 && all.entries.map (·.1.serial) == [3]
      | _, _ => false

/-- spec 063 FR10: where certificates and lists depart from the profile: each departure by its section, and nothing where there is none (RFC 5280, 4 and 5). -/
def certificate_departures_cases (_ : Unit) : Bool :=
  let identifierOf (n : Nat) : ByteArray := (Hash.sha1.digest (publicOf n))
  let authority (n : Nat) : ByteArray := extension (ce 35) false (sequence [element 0x80 (identifierOf n)])
  let subject (n : Nat) : ByteArray := extension (ce 14) false (element 4 (identifierOf n))
  let sections (own : ByteArray) : List String := ((read own).map fun own => ((own.departures.filter (·.isDemanded)).map (·.section_)).eraseDups).getD ["read"]
  let leafWith (all : List ByteArray) := sections (certificate 3 "Middle" "Leaf" 2 3 ([authority 2, subject 3] ++ all))
  leafWith [ofEntity, alternative [dns "a.example.com"]] == [] && sections (certificate 1 "Root" "Root" 1 1 [basic true, ofCa, subject 1]) == [] && sections (certificate 3 "Middle" "Leaf" 2 3 [ofEntity]) == ["4.2.1.1"]
    && sections (certificate 2 "Root" "Middle" 1 2 [authority 1, basic true, ofCa]) == ["4.2.1.2"] && sections (certificate 2 "Root" "Middle" 1 2 [authority 1, subject 2, basic true]) == ["4.2.1.3"] && leafWith [ofCa] == ["4.2.1.3", "RFC 9295, 3"]
    && sections (certificate 0 "Middle" "Leaf" 2 3 [authority 2, subject 3]) == ["4.1.2.2"] && sections (certificate (2 ^ 160) "Middle" "Leaf" 2 3 [authority 2, subject 3]) == ["4.1.2.2"]
    && leafWith [alternative [dns "a_b.example.com"]] == ["4.2.1.6"] && leafWith [alternative [element 0x86 "a.html".toUTF8]] == ["4.2.1.6"] && leafWith [alternative [element 0x87 ⟨#[1, 2, 3]⟩]] == ["4.2.1.6"]
    && leafWith [basic false (some 1)] == ["4.2.1.9"] && leafWith [constraints ["example.com"] []] == ["4.2.1.10"] && leafWith [policies [policy 1, policy 1]] == ["4.2.1.4"]
    && leafWith [extension (ce 31) false (sequence [sequence [element 0x81 ⟨#[6, 0x40]⟩]])] == ["4.2.1.13"] && leafWith [extension (ce 54) false (whole 0)] == ["4.2.1.14"]
    && (match read root.get, read below with | some own, some of => departuresBetween own of == [] && (departuresBetween of own).map (·.section_) == ["4.1.2.6"] | _, _ => false)
    && ((RevocationList.read (listOf "Middle" 2 [(3, [])] [extension (ce 20) false (whole 1), authority 2])).toOption.any fun own => own.departures.isEmpty)
    && ((RevocationList.read (listOf "Middle" 2 [(3, [extension (ce 21) false (element 10 ⟨#[8]⟩)])] [authority 2])).toOption.any fun own => own.departures.map (·.section_) == ["5.2.3", "5.3.1"])

/-- spec 063 FR10: what a key can be for in a certificate, by its algorithm (RFC 3279, 2.3 with erratum 6672; RFC 4055, 1.2; RFC 5480, 3): for lists also where the subject is no CA, for certificates only where it is one, and for one side of an agreement only together with the agreement. -/
def key_uses_cases (_ : Unit) : Bool :=
  let wrong (key : PublicKey) (uses : List KeyUse) (isCa : Bool := false) : List (String × Bool) := (wrongUses key isCa uses).map fun one => (one.section_, one.isDemanded)
  let (rsa, pss, curve) := (PublicKey.rsa .any ⟨77, 3⟩, PublicKey.rsa (.pss none) ⟨77, 3⟩, PublicKey.ec .any .inherited .empty)
  [(rsa, "RFC 3279, 2.3.1"), (pss, "RFC 4055, 1.2"), (.dsa none 5, "RFC 3279, 2.3.2"), (curve, "RFC 5480, 3")].all (fun (key, text) =>
    wrong key [.digitalSignature, .cRLSign] == [] && wrong key [.digitalSignature, .keyCertSign] == [(text, true)] && wrong key [.digitalSignature, .keyCertSign, .cRLSign] true == [])
    -- RSASSA-PSS alone has to have one of its uses, and of a CA's the two for certificates and lists are among them.
    && wrong pss [.cRLSign] == [("RFC 4055, 1.2", true)] && wrong pss [.cRLSign] true == [] && wrong rsa [.cRLSign] == [] && wrong curve [.cRLSign] == []
    && wrong curve [.keyAgreement, .encipherOnly] == [] && wrong curve [.digitalSignature, .encipherOnly] == [("RFC 5480, 3", true)] && wrong curve [.digitalSignature, .decipherOnly] == [("RFC 5480, 3", true)]
    && wrong curve [.keyAgreement, .encipherOnly, .decipherOnly] == [("RFC 3279, 2.3.3", true)] && wrong curve [.keyEncipherment] == [("RFC 5480, 3", true)]
    -- What is recommended for curves says nothing of RSA.
    && wrong curve [.keyCertSign, .keyAgreement] true == [("RFC 5480, 3", false)] && wrong rsa [.cRLSign, .keyAgreement] == [("RFC 3279, 2.3.1", true)] && wrong rsa [.cRLSign, .keyEncipherment] == [("RFC 3279, 2.3.1", false)]

/-- spec 063 FR11: a path is found among certificates that lead nowhere, by either of two ways, and not where a rule of the program is against it; and which algorithms, keys and purposes the two browsers take (spec 063 FR16). -/
def path_search_cases (_ : Unit) : Bool :=
  let others := [certificate 8 "Elsewhere" "Middle" 9 2 [basic true, ofCa], certificate 9 "Root" "Middle" 1 6 [basic true, ofCa], below, leaf].filterMap read
  let found (own : ByteArray) (rule : PathRule := {}) (others : List Pkix.Certificate := others) : Option Nat := (read root.get).bind fun root => (TrustAnchor.ofCertificate root).bind fun anchor => (read own).bind fun own =>
    (findPath (fun of => { now, anchor := of.anchor }) rule [{ anchor, certificate := some root }] others own).toOption.map (·.1.length)
  let purpose (n : Nat) : List Nat := [1, 3, 6, 1, 5, 5, 7, 3, n]
  let for_ (n : Nat) : ByteArray := extension (ce 37) false (sequence [identifier (purpose n)])
  found leaf == some 2 && found leaf {} [] == none && found below == some 1 && found leaf { purpose := some (purpose 1) } == some 2 && found leaf { purpose := some (purpose 1), needsPurpose := true } == none
    && found (leaf [ofEntity, for_ 1]) { purpose := some (purpose 1), needsPurpose := true } == some 2 && found (leaf [ofEntity, for_ 2]) { purpose := some (purpose 1) } == none
    -- A key that only signs certificates has no use for a server's purpose (4.2.1.12).
    && found (leaf [usage [5, 0x20], for_ 1]) { purpose := some (purpose 1) } == some 2 && found (leaf [usage [2, 0x04], for_ 1]) { purpose := some (purpose 1) } == none
    && found leaf (.firefox (purpose 1)) == none && found leaf { isStrict := true } == none
    && SignatureAlgorithm.isForBrowsers false (.ecdsa .sha256) && !SignatureAlgorithm.isForBrowsers false (.ecdsa .sha1) && !SignatureAlgorithm.isForBrowsers true .ed25519 && SignatureAlgorithm.isForBrowsers true (.mlDsa MlDsa.mlDsa44)
    && !SignatureAlgorithm.isForBrowsers false (.mlDsa MlDsa.mlDsa44) && PublicKey.isForBrowsers 2048 false (.rsa .any ⟨2 ^ 2047 + 1, 3⟩) && !PublicKey.isForBrowsers 2048 false (.rsa .any ⟨2 ^ 2047 - 1, 3⟩)

/-- spec 063 FR10 and FR3: what a key is for. One for RSASSA-PSS or RSAES-OAEP alone is for nothing else, and its parameters hold for whoever uses it (RFC 4055, 1.2 and 3.3; RFC 5756); a key of a curve has the curve's name and a point of it; and a DSA
key without parameters has those of its issuer (RFC 3279, 2.3.2). -/
def key_cases (_ : Unit) : Bool :=
  let modulus := 2 ^ 2047 + 1
  let rsa : ByteArray := element 3 (⟨#[0]⟩ ++ sequence [whole modulus, whole 65537])
  let hash (n : Nat) : ByteArray := sequence [identifier [2, 16, 840, 1, 101, 3, 4, 2, n], nullParameters]
  let mask (own : ByteArray) : ByteArray := sequence [identifier idMgf1, own]
  let key (id : List Nat) (parameters : List ByteArray) : Option PublicKey := (publicKeyOfInfo (sequence [sequence (identifier id :: parameters), rsa])).toOption
  let sha256 := sequence [element 0xA0 (hash 1), element 0xA1 (mask (hash 1))]
  let isPss (salt : Nat) : Option PublicKey → Bool := fun | some (.rsa (.pss (some own)) _) => own.hash.oid == [2, 16, 840, 1, 101, 3, 4, 2, 1] && own.maskHash.oid == own.hash.oid && own.saltLength = salt | _ => false
  let curve (id : List Nat) (point : ByteArray) : Option PublicKey := (publicKeyOfInfo (sequence [sequence [identifier idEcPublicKey, identifier id], element 3 (⟨#[0]⟩ ++ point)])).toOption
  let base := (Ec.Domain.encode · .compressed ·)
  let p256 : List Nat := [1, 2, 840, 10045, 3, 1, 7]
  isPss 20 (key idRsassaPss [sha256]) && isPss 32 (key idRsassaPss [sequence [element 0xA0 (hash 1), element 0xA1 (mask (hash 1)), element 0xA2 (whole 32)]])
    && (match key idRsassaPss [] with | some (.rsa (.pss none) _) => true | _ => false) && (key idRsassaPss [sequence [element 0xA1 (mask (hash 1)), element 0xA0 (hash 1)]]).isNone && (key idRsassaPss [sequence [element 0xA3 (whole 2)]]).isNone
    -- RSAES-OAEP: the key's own parameters, or the default ones.
    && ((key idRsaesOaep [sha256]).bind (·.forOaep?)).any (fun (_, own) => own.hash.oid == [2, 16, 840, 1, 101, 3, 4, 2, 1]) && ((key idRsaesOaep []).bind (·.forOaep?)).any (fun (_, own) => own.hash.oid == Rsa.DigestAlgorithm.sha1.oid)
    && ((key rsaEncryption [nullParameters]).bind (·.forOaep?)).isSome && ((key idRsassaPss [sha256]).bind (·.forOaep?)).isNone && ((key idRsaesOaep [sha256]).bind (·.forOaep? (some {}))).isNone
    && (key rsaEncryption [whole 1]).isNone && (key rsaEncryption []).isSome
    -- The parameters of hash functions: NULL or none for the SHA functions (RFC 4055, 2.1), and NULL for MD5 (RFC 8017, B.1). Of what a signature is made with, those who make it have to write NULL, for MD2 as well (RFC 8017, C).
    && (let taken (own : Rsa.DigestAlgorithm) (parameters : Option ByteArray) : Bool := (digestOf { algorithm := own.oid, parameters }).toBool
        taken .sha1 none && taken .sha1 (some nullParameters) && !taken .sha1 (some (whole 1)) && !taken .md5 none && taken .md5 (some nullParameters))
    && [idMd2WithRsa, idMd2WithRsa.dropLast ++ [4], idMd2WithRsa.dropLast ++ [11]].all (fun id => wrongAlgorithm { algorithm := id, parameters := some nullParameters } [true] == [] && wrongAlgorithm { algorithm := id } [true] != [])
    -- A key for RSAES-OAEP signs nothing, and one for RSASSA-PSS with parameters only by these.
    && (key idRsaesOaep []).any (fun own => !verifies {} own (.pkcs1 .sha256) .empty (List.replicate 2048 false))
    && ((namedCurves.lookup p256).any fun own => (curve p256 (base own own.base)).isSome && (curve p256 (⟨#[5]⟩ ++ ofNatBE 32 1)).isNone && (curve p256 (⟨#[2]⟩ ++ ofNatBE 32 own.field.order)).isNone)
    && (match (PublicKey.dsa none 5).inheritOrReject (.dsa (some ⟨23, 11, 4⟩) 2) with | .ok (.dsa (some own) 5) => own.p = 23 | _ => false) && ((PublicKey.dsa none 5).inheritOrReject (.ed25519 .empty)).toOption.isNone
    -- The identifiers of a key (RFC 5280, 4.2.1.2).
    && (let own : SubjectPublicKeyInfo := { algorithm := { algorithm := idEd25519 }, key := [false, true, true, false, false, false, false, true] }
        own.identifier == ofNatBE 20 0x86f7e437faa5a7fce15d1ddcb9eaeaea377667b8 && own.identifier true == ofNatBE 8 0x49eaeaea377667b8)

end Crypto.Test.Certificates
