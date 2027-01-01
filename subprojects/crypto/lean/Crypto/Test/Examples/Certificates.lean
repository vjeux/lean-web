import Crypto.Pkix.Search
import Crypto.Test.Examples.EdDsa

/-!
# The certificates that texts print

The three certificates and the list of RFC 5280, C, whose octets a program has put together from the annotated dumps, each element with the length that the dump says; the key and the certificate of RFC 8410, 10; and the address for mail of RFC 9598, B. Lean's interpreter
takes minutes for them, so the compiled program says whether they hold (`Crypto.Test.Held`).
-/

namespace Crypto.Test.Examples.Certificates

open Crypto.Pkix
open Crypto.Test.Examples.EdDsa (octets)

/-- A certificate of the text, which can be read. -/
def holds (own : ByteArray) (check : Pkix.Certificate → Bool) : Bool := (Pkix.Certificate.read own).toOption.any check

/-- `cn=<name>,dc=example,dc=com`, as the text writes it. -/
def named (own : Name) (name : String) : Bool :=
  own.flatten.map (fun one => (one.type, one.string?)) == [([0, 9, 2342, 19200300, 100, 1, 25], some (.ia5, codes "com")), ([0, 9, 2342, 19200300, 100, 1, 25], some (.ia5, codes "example")),
    ([2, 5, 4, 3], some (.printable, codes name))]
where codes (own : String) : List Nat := own.toList.map (·.toNat)

/-- The day of a moment. -/
def isOn (own : Bool × Moment) (year month day : Nat) : Bool := own.1 && momentAt year month day 0 0 0 ≤ own.2 && own.2 < momentAt year month day 0 0 0 + 86400

def ca : ByteArray := (octets 578 [
    0x3082023e308201a7a003020102020111300d06092a864886f70d010105050030, 0x4331133011060a0992268993f22c6401191603636f6d31173015060a09922689,
    0x93f22c64011916076578616d706c65311330110603550403130a4578616d706c, 0x65204341301e170d3034303433303134323533345a170d303530343330313432,
    0x3533345a304331133011060a0992268993f22c6401191603636f6d3117301506, 0x0a0992268993f22c64011916076578616d706c65311330110603550403130a45,
    0x78616d706c6520434130819f300d06092a864886f70d010101050003818d0030, 0x818902818100c2d7976d2870aa5bcf232e807039eedb6fd52dd56a4f7a342df9,
    0x227247701def80e9ca308c00c49a6e5b45b46ea5e66c940dfa91e940fc259dc7, 0xb76819568f11706ad7f1c9114f3a7e3f998d6e76a5745f5ea45553e5c7683653,
    0xc71d3b12a685febd6ea1cadf3550ac08d7b9b47e5cfee2a32cd12384aa98c09b, 0x66189a6847e90203010001a3423040301d0603551d0e041604140868af8533c8,
    0x394a7af882938e706a4a20842c32300e0603551d0f0101ff040403020106300f, 0x0603551d130101ff040530030101ff300d06092a864886f70d01010505000381,
    0x81006cf80274a661e26404a6540c6c7213ad3c47fbf66513a9859033ea76a326, 0xd9fcd10e155f28b7ef93bf3cf3e23e7cb952fc166e29aae1f47a6fd57fefb395,
    0xcaf36688834ea1354584cbbc9bb8c8adc55e46d90b0e8d80e1332bdcbe2b927e, 0x4a43a96aef8a6361b36e4738bee80da3675df3fa91813c92bbc55f2525eb7ce7,
    0xd8a1])

def entity : ByteArray := (octets 629 [
    0x30820271308201daa003020102020112300d06092a864886f70d010105050030, 0x4331133011060a0992268993f22c6401191603636f6d31173015060a09922689,
    0x93f22c64011916076578616d706c65311330110603550403130a4578616d706c, 0x65204341301e170d3034303931353131343832315a170d303530333135313134,
    0x3832315a304331133011060a0992268993f22c6401191603636f6d3117301506, 0x0a0992268993f22c64011916076578616d706c65311330110603550403130a45,
    0x6e6420456e7469747930819f300d06092a864886f70d010101050003818d0030, 0x818902818100e16ae4033097023cf410f3b51e4d7f147bf6f5d078e9a48af0a3,
    0x75ecedb656967f8899859af23e687787eb9ed19fc0b417dcab8923a41d7e1623, 0x4c4fa84df531b87caae31a4909f44b26db2767308212014ae91ab6c10c538b6c,
    0xfc2f7a43ec33367e32b27bd5aacf0114c612ec13f22d147a8b215814134c46a3, 0x9af21695ff230203010001a375307330210603551d11041a30188116656e642e,
    0x656e74697479406578616d706c652e636f6d301d0603551d0e04160414177b92, 0x30ff44d666e19010226c164fc08e41dd6d301f0603551d230418301680140868,
    0xaf8533c8394a7af882938e706a4a20842c32300e0603551d0f0101ff04040302, 0x06c0300d06092a864886f70d010105050003818100002028345b683201bb0a36,
    0x0ead71c5951ae104cfaeadc76214a41b3631c0e20c3dd91ec000dc10a0ba856f, 0x41cb627ab74c6381265ed280455e33e770453b393b264a9c3bf22636690879bb,
    0xfb9643774b618ba1ab9164e0f337613c1aa3a4c98ab2bf73d44de458e462eabc, 0x207492860ece846076e973bbc785d39145ea625dcd])

def dsaEntity : ByteArray := (octets 914 [
    0x3082038e3082034ea00302010202020100300906072a8648ce38040330473113, 0x3011060a0992268993f22c6401191603636f6d31173015060a0992268993f22c,
    0x64011916076578616d706c65311730150603550403130e4578616d706c652044, 0x5341204341301e170d3034303530323136343733385a170d3035303530323136,
    0x343733385a304731133011060a0992268993f22c6401191603636f6d31173015, 0x060a0992268993f22c64011916076578616d706c65311730150603550403130e,
    0x44534120456e6420456e74697479308201b73082012c06072a8648ce38040130, 0x82011f02818100b68b0f942b9acea525c6f2edfcfb9532ac011233b9e01cad90,
    0x9bbc48549ef394773c2c713555e6fe4f22cbd5d83e8993334dfcbd4f41643ea2, 0x9870ec31b450deebf198280ac93e44b3fd22979683d018a3e3bd355bffeea321,
    0x726a7b96dab93f1e5a90af24d620f00d21a7d402b91afcac21fb9e949e4b4245, 0x9e6ab24863fe43021500b20db0b101df0c6624fc1392ba55f77d577481e50281,
    0x81009abf46b1f53f443dc9a565fb91c08e47f10ac30147c2444236a99281de57, 0xc5e0688658007b1ff99b77a1c510a580917851513cf6fcfccc46c6817892843d,
    0xf4933d0c387e1a5b994eab1464f60c21224e28089c92b9669f40e895f6d5312a, 0xef39a262c7b26d9e58c43aa81181846daff8b419b4c211aed0223baa207fee1e,
    0x57180381840002818030b675f77c2031ae38bb7e0d2baba09c4bdf20d524133c, 0xcd98e55f6cb7c1ba4abaa9958053f00d72dc3337f4010bf5041f9d2e1f62d884,
    0x3a9b25095a2dc8468e2bd4f50d3bc72dc66cb998c1253a444e8eca9561357cce, 0x15315c23131ea205d17a241ccbd3720990ff9b9d28c0a10aec469f0db8d0dcd0,
    0x18a62b5ef98fb595bea381ca3081c730390603551d1104323030862e68747470, 0x3a2f2f7777772e6578616d706c652e636f6d2f75736572732f445341656e6465,
    0x6e746974792e68746d6c30210603551d12041a30188616687474703a2f2f7777, 0x772e6578616d706c652e636f6d301d0603551d0e04160414dd25669643ab7811,
    0x4344fe9516f9d9b6b702668d301f0603551d2304183016801486caa5228162ef, 0xad0a89bcad72412c2949f4865630170603551d200410300e300c060a60864801,
    0x650302013009300e0603551d0f0101ff040403020780300906072a8648ce3804, 0x03032f00302c021465570734dddccacc5ef402f456422c5ee1b33b80021460f4,
    0x3117caf4cfffeef408a7d9b261beb1c3dabf])

def list : ByteArray := (octets 356 [
    0x308201603081ca020101300d06092a864886f70d010105050030433113301106, 0x0a0992268993f22c6401191603636f6d31173015060a0992268993f22c640119,
    0x16076578616d706c65311330110603550403130a4578616d706c65204341170d, 0x3035303230353132303030305a170d3035303230363132303030305a30223020,
    0x020112170d3034313131393135353730335a300c300a0603551d1504030a0101, 0xa02f302d301f0603551d230418301680140868af8533c8394a7af882938e706a,
    0x4a20842c32300a0603551d14040302010c300d06092a864886f70d0101050500, 0x0381810022dc187df708cecc75d0d06a9bad10f47623b4816eb56dbe0efb1514,
    0x6cc8176d1fee9017a26f60e4bdaa8c55de8e846f92f89f101227af4ad42f85e2, 0x36447daaa34c253815ff00fd3e7eee3d2612ebd8e72b62e22bc34680ef7882d1,
    0x15c6d09c726acbce7aed67998b6e70817d434274c1a6afc15517a2334cd60698, 0x2ba4fc2e])

/-- spec 063 FR10: all that the text says of its first certificate, which keeps to the whole profile (RFC 5280, C.1). -/
def self_signed_ca (_ : Unit) : Bool := ca.size = 578 && holds ca fun own =>
  own.version = 3 && own.serial = 17 && own.outerAlgorithm.algorithm == [1, 2, 840, 113549, 1, 1, 5] && named own.issuer "Example CA" && named own.subject "Example CA" && isOn own.notBefore 2004 4 30
    && isOn own.notAfter 2005 4 30 && (publicKeyOf own.key).any (fun key => match key with | .ok (.rsa .any key) => Number.len key.n = 1024 | _ => false) && own.subjectKeyIdentifier == some own.key.identifier && own.isCa
    && own.isSelfSigned && own.departures.isEmpty

/-- spec 063 FR10 and FR4: all that it says of the second one, for which the first is the anchor of a path (RFC 5280, C.2). -/
def end_entity (_ : Unit) : Bool := entity.size = 629 && holds entity fun own => holds ca fun issuer =>
  own.version = 3 && own.serial = 18 && own.outerAlgorithm.algorithm == [1, 2, 840, 113549, 1, 1, 5] && named own.issuer "Example CA" && named own.subject "End Entity" && isOn own.notBefore 2004 9 15
    && isOn own.notAfter 2005 3 15 && (publicKeyOf own.key).any (fun key => match key with | .ok (.rsa .any key) => Number.len key.n = 1024 | _ => false) && own.basicConstraints.isNone
    && own.authorityKeyIdentifier.bind (·.key) == issuer.subjectKeyIdentifier && own.isFor (.mail "end.entity@example.com") && (own.subjectAltName.getD []).length = 1 && own.departures.isEmpty
    && (departuresBetween issuer own).isEmpty && (TrustAnchor.ofCertificate issuer).any fun anchor => (validate { now := momentAt 2005 1 1 0 0 0, anchor } [own]).toOption.isSome

/-- spec 063 FR10: all that it says of the third one (RFC 5280, C.3). -/
def dsa_end_entity (_ : Unit) : Bool := dsaEntity.size = 914 && holds dsaEntity fun own =>
  own.version = 3 && own.serial = 256 && own.outerAlgorithm.algorithm == [1, 2, 840, 10040, 4, 3] && named own.issuer "Example DSA CA" && named own.subject "DSA End Entity" && isOn own.notBefore 2004 5 2
    && isOn own.notAfter 2005 5 2 && (publicKeyOf own.key).any (fun key => match key with | .ok (.dsa (some domain) _) => Number.len domain.p = 1024 && domain.canBeValid | _ => false) && !own.isCa
    && (own.subjectAltName.getD []).any (GeneralName.matches asciiOnly (.uri "http://www.example.com/users/DSAendentity.html")) && (own.issuerAltName.getD []).any (GeneralName.matches asciiOnly (.uri "http://www.example.com"))
    && own.authorityKeyIdentifier.isSome && (own.policies.getD []).map (·.policy) == [[2, 16, 840, 1, 101, 3, 2, 1, 48, 9]] && own.keyUsage == some [.digitalSignature]
    && own.all.any (fun one => one.id = [2, 5, 29, 15] && one.isCritical) && own.departures.isEmpty

/-- spec 063 FR12: all that it says of its list, by which the second certificate was revoked while the list was the last one, and of which nobody knows it when there should be another (RFC 5280, C.4). -/
def revocation_list (_ : Unit) : Bool := (RevocationList.read list).toOption.any fun own => holds ca fun issuer => holds entity fun revoked =>
  let status (now : Moment) : RevocationStatus := (TrustAnchor.ofCertificate issuer).elim .undetermined fun anchor =>
    statusBy { now } [own] [] { anchor, certificate := some issuer } 1 [] ⟨anchor.name, anchor.key, issuer.signsLists⟩ revoked
  own.version = 2 && named own.issuer "Example CA" && isOn own.thisUpdate 2005 2 5 && own.nextUpdate.any (isOn · 2005 2 6) && own.all.length = 2 && own.number = some 12
    && own.authorityKeyIdentifier.bind (·.key) == issuer.subjectKeyIdentifier && own.entries.map (fun (one, _) => (one.serial, one.reason)) == [(18, .keyCompromise)] && own.entries.all (fun (one, _) => isOn one.date 2004 11 19)
    && own.departures.isEmpty && (listDeparturesFrom issuer own).isEmpty && (match status (momentAt 2005 2 5 18 0 0) with | .revoked .keyCompromise => true | _ => false)
    && match status (momentAt 2005 2 7 0 0 0) with | .undetermined => true | _ => false

/-- spec 063 FR10: a key of Ed25519. The identifier that the text gives it is the hash of no part of it: the text doesn't say where it comes from, and a certificate can have any (RFC 8410, 10.1; RFC 5280, 4.2.1.2). -/
def ed25519_key (_ : Unit) : Bool :=
  ((readAs "SubjectPublicKeyInfo" (octets 44 [
    0x302a300506032b657003210019bf44096984cdfe8541bac167dc3b96c85086aa, 0x30b6b6cb0c5c38ad703166e1])) >>= keyInfoOf).toOption.any fun own => own.identifier != ofNatBE 20 0x9b1f5eeded043385e4f7bc623c5975b90bc8bb3b
    && (publicKeyOf own).any fun key => match key with | .ok (.ed25519 key) => key == ofNatBE 32 0x19bf44096984cdfe8541bac167dc3b96c85086aa30b6b6cb0c5c38ad703166e1 | _ => false

/-- spec 063 FR10: a certificate for a key of X25519, signed with the key of Ed25519 before. It is none of DER: it writes `cA` and `critical` out where they have their defaults (RFC 8410, 10.2; errata 5707, 6936 and 7070), so that only who takes BER can read it. -/
def x25519_certificate (_ : Unit) : Bool :=
  let own : ByteArray := (octets 304 [
    0x3082012c3081dfa00302010202085601474a2a8dc330300506032b6570301931, 0x17301506035504030c0e4945544620546573742044656d6f301e170d31363038,
    0x30313132313932345a170d3430313233313233353935395a3019311730150603, 0x5504030c0e4945544620546573742044656d6f302a300506032b656e03210085,
    0x20f0098930a754748b7ddcb43ef75a0dbf3a0d26381af4eba4a98eaa9b4e6aa3, 0x453043300f0603551d130101ff04053003010100300e0603551d0f0101000404,
    0x0302030830200603551d0e010100041604149b1f5eeded043385e4f7bc623c59, 0x75b90bc8bb3b300506032b6570034100af2301feddc9e6ffc1cca73d74d648a4,
    0x398082cddb69b14e4d06ecf81a25ce50d4c2c3eb746c4edd8346856ec86f3dce, 0x1a1865c57ac27b50a0c35007f5e7d907])
  (match Pkix.Certificate.read own with | .error why => why.rule == "X.690, 11.5" | .ok _ => false) && match Pkix.Certificate.read own .basic with
    | .ok own => own.serial = 0x5601474A2A8DC330 && own.isSelfIssued asciiOnly && !own.isSelfSigned && own.keyUsage == some [.keyAgreement] && !own.isCa
        && own.subjectKeyIdentifier == some (ofNatBE 20 0x9b1f5eeded043385e4f7bc623c5975b90bc8bb3b) && (publicKeyOf own.key).any (fun key => match key with | .ok (.x25519 _) => true | _ => false)
        && verifies {} (.ed25519 (ofNatBE 32 0x19bf44096984cdfe8541bac167dc3b96c85086aa30b6b6cb0c5c38ad703166e1)) .ed25519 own.signed own.signature
    | .error _ => false

/-- spec 063 FR12: an address for mail whose first part is not of ASCII (RFC 9598, B). -/
def smtp_utf8_mailbox (_ : Unit) : Bool :=
  let address := String.ofList [Char.ofNat 0x533B, Char.ofNat 0x751F] ++ "@xn--pss25c.example.com"
  ((readAs "GeneralName" (octets 45 [
    0xa02b06082b06010505070809a01f0c1de58cbbe7949f40786e2d2d7073733235, 0x632e6578616d706c652e636f6d])) >>= generalNameOf).toOption.any fun own => (wrongName own).isEmpty && match own with
    | .other type value => type == smtpUtf8Mailbox && smtpUtf8Of value == some address && own.within asciiOnly { base := .rfc822 "xn--pss25c.example.com" } == .yes
    | _ => false

end Crypto.Test.Examples.Certificates
