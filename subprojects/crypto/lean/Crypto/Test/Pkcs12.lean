import Crypto.Pkcs12.File
import Crypto.Test.Certificates

/-!
# Files of PKCS #12 at their limits

Keys from passwords by the procedure written a second time, over whole numbers; files with every kind of bag, privacy and integrity, each opened again; and files that break one rule each (RFC 7292; RFC 9879; RFC 2985, 5.5 and 6.1).
-/

namespace Crypto.Test.Pkcs12

open Crypto.Asn1 Crypto.Ber
open Crypto.Pkix hiding Attribute Content attributeOf
open Crypto.Pkcs12
open Crypto.Cms (ContentCipher)

/-- Whether all of these hold. -/
private def every (all : List Bool) : Bool := all.all id

private def one (own : ByteArray) : List Pkix.Certificate := ((Pkix.Certificate.read own).toOption).toList
/-- A certificate for RSA, whose key opens an envelope, would take a page here: these are for signatures. -/
private def ca : List Pkix.Certificate := one (Certificates.certificate 1 "Root" "Root" 1 1 [Certificates.basic true, Certificates.ofCa])
private def leaf : List Pkix.Certificate := one (Certificates.certificate 5 "Root" "Leaf" 1 3 [Certificates.ofEntity])
private def keyOf (n : Nat) : PrivateKey := .ed25519 (Certificates.secret n)
private def sha256 : AlgorithmIdentifier := { algorithm := [2, 16, 840, 1, 101, 3, 4, 2, 1], parameters := some nullParameters }
private def salt : ByteArray := ofNatBE 8 (2 ^ 60 + 5)
private def pbe (scheme : Nat) (iterations : Nat := 3) : Encryption := .pbe { scheme, salt, iterations }
private def pbes2 : Encryption := .pbes2 { derivation := .pbkdf2 { salt, iterations := 2, prf := [1, 2, 840, 113549, 2, 9] }, cipher := .of (.of128 .aes 32) (ofNatBE 16 77) }

private def failsBy {α : Type} (own : Result α) (rule : String) : Bool := match own with | .error why => why.rule == rule | .ok _ => false

/-- The derivation once more, over whole numbers: the blocks of I are the digits of one, and each of them gets B + 1 (RFC 7292, B.2). -/
private def derived (hash : Hash) (id : Nat) (password salt : List Nat) (iterations size : Nat) : List Nat := Id.run do
  let v := hash.blockSize
  let repeated (own : List Nat) : List Nat := if own.isEmpty then [] else (List.replicate v own).flatten.take ((own.length + v - 1) / v * v)
  let bytes (own : List Nat) : ByteArray := ⟨(own.map Nat.toUInt8).toArray⟩
  let value (own : List Nat) : Nat := own.foldl (fun n b => 256 * n + b) 0
  let digits (own : Nat) : List Nat := (List.range v).map fun i => own / 256 ^ (v - 1 - i) % 256
  let mut blocks := (List.range (((repeated salt).length + (repeated password).length) / v)).map fun j => value (((repeated salt ++ repeated password).drop (j * v)).take v)
  let mut out : List Nat := []
  for _ in List.range ((size + hash.outputSize - 1) / hash.outputSize) do
    let mut a := bytes (List.replicate v id ++ blocks.flatMap digits)
    for _ in List.range iterations do a := hash.digest a
    let own := a.toList.map UInt8.toNat
    out := out ++ own
    let b := value ((List.replicate v own).flatten.take v)
    blocks := blocks.map fun block => (block + b + 1) % 256 ^ v
  return out.take size

/-- spec 063 FR19: keys from a password (RFC 7292, B): the string of the text's example, characters beyond a BMPString, and the procedure against the one above, for passwords and salts around the length of a block, with carries over a whole block, and no output where there is none. -/
def derivation_cases (_ : Unit) : Bool :=
  let all : List (List Nat × List Nat × Nat × Nat) := [([0, 65, 0, 0], [1, 2, 3, 4, 5, 6, 7, 8], 1, 24), ([], [1], 2, 41), ([1, 2], [], 2, 20), ([], [], 1, 65), (List.range 64, List.range 63, 2, 100), (List.range 65, List.range 64, 1, 90), (List.replicate 128 255, List.replicate 129 255, 3, 200), ([255], [255], 1, 129), (List.range 200, [7, 7, 7], 5, 1)]
  let bytes (own : List Nat) : ByteArray := ⟨(own.map fun n => (n % 256).toUInt8).toArray⟩
  every [
    passwordOctets "Beavis" == ⟨#[0x00, 0x42, 0x00, 0x65, 0x00, 0x61, 0x00, 0x76, 0x00, 0x69, 0x00, 0x73, 0x00, 0x00]⟩, passwordOctets "" == ⟨#[0, 0]⟩, passwordOctets "€" == ⟨#[0x20, 0xAC, 0, 0]⟩, passwordOctets "😀" == ⟨#[0xD8, 0x3D, 0xDE, 0x00, 0, 0]⟩,
    [Hash.md5, .sha1, .sha224, .sha256, .sha384, .sha512, .sha512_224, .sha512_256].all (fun hash => all.all fun (password, salt, iterations, size) => [1, 2, 3].all fun id =>
      (derive hash id.toUInt8 (bytes password) (bytes salt) iterations size).map (·.toList.map UInt8.toNat) == some (derived hash id (password.map (· % 256)) (salt.map (· % 256)) iterations size)),
    -- "I_j=(I_j+B+1) mod 2^v": the last block of a sum that is too large.
    advanced (tabulate 128 fun _ => 255) (tabulate 64 fun _ => 255) 64 == (tabulate 128 fun _ => 255), advanced (tabulate 64 fun _ => 255) (zeros 64) 64 == zeros 64,
    (derive .sha1 1 (bytes [1]) (bytes [1]) 0 20).isNone, (derive .sha1 1 (bytes [1]) (bytes [1]) 1 0) == some .empty, (macKey .sha384 (bytes [0, 0]) salt 1).map (·.size) == some 48,
    -- Each scheme decrypts what it encrypts, with no other password; the key of two keys has its first one twice, and every one of DES has its parity.
    (List.range' 1 6).all (fun scheme => ["", "x", "ß😀"].all fun password => [0, 1, 8, 31].all fun size => ((pbe scheme).encrypt (.of password) (zeros size)).any fun own => (pbe scheme).decrypt (.of password) own == some (zeros size) && (size = 0 || (pbe scheme).decrypt (.of (password ++ "y")) own != some (zeros size))),
    (match (pbe 4) with | .pbe own => (own.cipher (passwordOctets "x")).any (fun (_, key) => key.size = 24 && key.extract 0 8 == key.extract 16 24 && key.toList.all fun b => (Nat.toDigits 2 b.toNat).count '1' % 2 = 1) | _ => false),
    (List.range' 1 6).all (fun scheme => ((pbe scheme).identifier >>= encryptionOf).toOption == some (pbe scheme)), (pbes2.identifier >>= encryptionOf).toOption == some pbes2,
    failsBy (encryptionOf { algorithm := idPbe 3 }) "RFC 7292, C", failsBy (encryptionOf { algorithm := idPbe 7 }) "spec 063 FR18", ((pbe 3 0).encrypt (.of "x") (zeros 8)).isNone]

private def named (own : Held) (name : Option String) (id : Option ByteArray := none) : Bag := (own, (name.toList.filterMap fun own => (friendlyName own).toOption) ++ id.toList.filterMap fun own => (localKeyId own).toOption)
private def infoOf (key : PrivateKey) : ByteArray := key.toDer.toOption.getD .empty
private def shrouded (by_ : Encryption) (password : String := "secret") : List Held := (shroud (keyOf 3) by_ (.of password)).toOption.toList
private def certificateBags : List Bag := leaf.map (fun own => named (.certificate own.encoded) (some "a name") (some salt)) ++ ca.map fun own => named (.certificate own.encoded) none

/-- A file under a password with a code, of these parts. -/
private def file (parts : List (List Bag × Privacy)) (algorithm : AlgorithmIdentifier := sha256) (password : String := "secret") (iterations : Nat := 2) : Option ByteArray := (make parts (.mac algorithm salt iterations) (.of password) >>= (·.write)).toOption
private def opened (own : Option ByteArray) (password : String := "secret") (others : List Rsa.DigestAlgorithm := []) : Result Contents := openFile (own.getD .empty) [.of password] (others := others)

private def isWhole (own : Result Contents) : Bool := match own with
  | .ok all => match all.pair with
    | (some (key, some certificate), others) => key.toDer.toOption == some (infoOf (keyOf 3)) && leaf.any (·.encoded == certificate.encoded) && ca.map (·.encoded) == others.map (·.encoded) && ((all.keys.head?.map (·.2)).map friendlyNameIn |>.bind (·.toOption)) == some (some "a name")
    | _ => false
  | .error _ => false

/-- spec 063 FR19: whole files (RFC 7292, 4 and 5): each way to keep the parts and the key, each hash function of the code, both kinds of integrity, every kind of bag, bags in bags, and the key with its certificate. -/
def file_cases (_ : Unit) : Bool :=
  let keyBag : List Bag := (shrouded pbes2).map fun own => named own (some "a name") (some salt)
  let whole (by_ : Encryption) : List (List Bag × Privacy) := [(certificateBags, .password by_), ((shrouded by_).map fun own => named own (some "a name") (some salt), .open_)]
  let pbmac (length : Option Nat) (hash : Nat := 9) : AlgorithmIdentifier := (pbmac1Identifier { salt, iterations := 2, length, prf := [1, 2, 840, 113549, 2, hash] } [1, 2, 840, 113549, 2, hash]).toOption.getD sha256
  let signer : Cms.Signer := { identifier := .issuerAndSerial ((leaf.head?.map (·.issuer)).getD []) 5, key := keyOf 3, digestAlgorithm := { algorithm := [2, 16, 840, 1, 101, 3, 4, 2, 1] }, signatureAlgorithm := { algorithm := idEd25519 } }
  let signed := (make [(certificateBags, .open_), (keyBag, .open_)] (.signed [signer] leaf) (.of "secret")).toOption
  let everything : List Bag := [named (.key (infoOf (keyOf 4))) none, named (.sdsi "c2RzaQ==") none, named (.crl (Certificates.listOf "Root" 1 [(6, [])] [])) none, named (.secret [1, 2, 3] ⟨#[5, 0]⟩) (some "s"), named (.contents [named (.contents (certificateBags ++ keyBag)) none, named (.certificate ((ca.head?.map (·.encoded)).getD .empty)) none]) none, named (.other [1, 2, 4] ⟨#[2, 1, 7]⟩) none]
  let some_ := opened (file [(everything, .open_)])
  -- The serial numbers of the certificate that goes with the first key, and of the others.
  let pairOf (keys certificates : List Bag) : Option (Option (Option Int) × List Int) :=
    (opened (file [(keys ++ certificates, .open_)])).toOption.map fun all => (all.pair.1.map fun (_, own) => own.map (·.serial), all.pair.2.map (·.serial))
  let bare := (leaf ++ ca).map fun own => named (.certificate own.encoded) none
  -- The identifier of the key is at another key's certificate, and its own public half decides.
  let tied := (leaf ++ ca).map fun own => named (.certificate own.encoded) none (if own.serial = 1 then some salt else none)
  every [
    (pbes2 :: (List.range' 1 6).map (pbe ·)).all (fun by_ => isWhole (opened (file (whole by_)))), isWhole (opened (file [(certificateBags ++ keyBag, .open_)])),
    macHashes.all (fun hash => isWhole (opened (file (whole pbes2) { algorithm := hash.oid, parameters := some nullParameters }))), isWhole (opened (file (whole pbes2) (pbmac (some 32)))), isWhole (opened (file (whole pbes2) (pbmac (some 20) 11))),
    isWhole (opened (file (whole pbes2) (iterations := 1))),
    -- Another password, one changed octet, and a code that a file may not have unless its reader says so.
    failsBy (opened (file (whole pbes2)) "secreT") "RFC 7292, 5.1", failsBy (opened ((file (whole pbes2)).map fun own => tabulate own.size fun i => if i = 200 then own[i]! ^^^ 1 else own[i]!)) "RFC 7292, 5.1",
    failsBy (opened (file (whole pbes2) { algorithm := Rsa.DigestAlgorithm.md5.oid, parameters := some nullParameters })) "X.690, 8.1.1.1",
    -- PBMAC1 without a length, and with a key that is too short.
    (file (whole pbes2) (pbmac none)).isNone, (file (whole pbes2) (pbmac (some 19))).isNone, failsBy (pbmac1Of (pbmac none)) "RFC 9879, 5", failsBy (pbmac1Of (pbmac (some 19))) "RFC 9879, 9", failsBy (pbmac1Of { algorithm := idPbmac1 }) "RFC 9879, 4",
    (make [] (.mac sha256 .empty 1) (.of "x")).toOption.isNone, (make [] (.mac sha256 salt 0) (.of "x")).toOption.isNone,
    -- Signed: the signature is right, it has no code, and it opens; a change breaks it.
    signed.any (fun own => own.mac.isNone && (own.signatures).toOption.any (fun all => all.length = 1 && all.all (·.result.toOption.isSome)) && isWhole (own.write >>= fun own => openFile own [.of "secret"] (trusts := fun one => leaf.any (·.encoded == one.encoded))) && failsBy (own.write >>= fun own => openFile own [.of "secret"]) "RFC 7292, 3.3"),
    signed.any (fun own => match own.authSafe with | .signed message => ({ own with authSafe := .signed { message with content := { message.content with content := message.content.content.map (· ++ zeros 1) } } } : Pfx).signatures.toOption.any (·.all (·.result.toOption.isNone)) | _ => false),
    -- Every kind of bag, and those that nobody knows by their types.
    some_.toOption.any (fun all => all.keys.length = 2 && all.certificates.length = 3 && all.lists.length = 1 && all.unknown == [idCertificate 2, [1, 2, 3], [1, 2, 4]]),
    ((writeBags everything >>= readBags) >>= writeBags).toOption == (writeBags everything).toOption,
    -- The certificate of a key: by its identifier, by its public half, or none.
    pairOf [named (.key (infoOf (keyOf 3))) none (some salt)] bare == some (some (some 5), [1]), pairOf [named (.key (infoOf (keyOf 3))) none (some salt)] tied == some (some (some 5), [1]), pairOf [named (.key (infoOf (keyOf 4))) none] bare == some (some none, [5, 1]), pairOf [] bare == some (none, [5, 1]),
    ((opened (file [])).toOption.any fun all => all.keys.isEmpty && all.certificates.isEmpty),
    -- SHA-3's codes, and MD5's, for whoever takes them, and for nobody else.
    [(Rsa.DigestAlgorithm.md5.oid, Hash.md5), (Rsa.DigestAlgorithm.sha3_256.oid, .sha3_256)].all (fun (algorithm, hash) =>
      let data : Option Pfx := (make (whole pbes2) (.mac sha256 salt 2) (.of "secret")).toOption.bind fun own => match own.authSafe with
        | .data safe => (macKey hash (passwordOctets "secret") salt 2).map fun key => { own with mac := some { algorithm := { algorithm, parameters := some nullParameters }, digest := hmac hash key safe, salt, iterations := 2 } }
        | _ => none
      data.any fun own => isWhole (opened own.write.toOption (others := digests)) && failsBy (opened own.write.toOption) "RFC 7292, A"),
    (sha3Hmacs.all fun (id, hash) => (pbmac1Identifier { salt, iterations := 2, length := some 32, prf := [1, 2, 840, 113549, 2, 9] } id).toOption.any fun own => (pbmac1Of own (others := sha3Hmacs)).toOption.any (fun (found, _, length) => found.digest salt == hash.digest salt && length = 32) && failsBy (pbmac1Of own) "RFC 8018, B.1")]

/-- spec 063 FR19: files that break a rule (RFC 7292, 4 and 4.1): another version, another kind of content, signed data with a code, a part of another kind, and attributes with no value or two (RFC 2985, 5.5); names by their lengths, and strings that are the same but for their case (6.1). -/
def file_rule_cases (_ : Unit) : Bool :=
  let bags := (writeBags certificateBags).toOption.getD .empty
  let safe (parts : List Cms.Message) : ByteArray := ((parts.mapM (·.content)) >>= fun all => writeType "AuthenticatedSafe" (.list (all.map fun (type, content) => .components [("contentType", .arcs type), ("content", .encoded content)]))).toOption.getD .empty
  let whole (own : Cms.Message) : Pfx := { authSafe := own }
  let read (own : Pfx) : Result Contents := own.write >>= fun own => openFile own [.of "x"] (takesUnprotected := true)
  let nickname (values : List ByteArray) : List Attribute := [{ type := idFriendlyName, values }]
  let bmp : ByteArray := ⟨#[30, 2, 0, 65]⟩
  let string (tag : UInt8) (own : List UInt8) : Pkix.Attribute := ⟨[], ⟨#[tag, own.length.toUInt8] ++ own.toArray⟩⟩
  let unprotected : Option Pfx := do
    let data := safe [.data bags]
    let digest ← (({ algorithm := sha256, digest := .empty, salt, iterations := 1 } : MacData).compute .none data).toOption
    return { authSafe := .data data, mac := some { algorithm := sha256, digest, salt } }
  every [
    (read (whole (.data (safe [.data bags])))).toOption.isSome, failsBy (read { whole (.data (safe [.data bags])) with version := 4 }) "RFC 7292, 4", failsBy (read (whole (.other [1, 2, 3] ⟨#[5, 0]⟩))) "RFC 7292, 4.1",
    failsBy (read (whole (.data (safe [.signed (.ofMaterial {})])))) "RFC 7292, 4.1", failsBy (read (whole (.data (safe [.encrypted { version := 0, encrypted := { algorithm := sha256 } }])))) "RFC 7292, 5.1",
    failsBy (read (whole (.data (safe [.encrypted { version := 0, encrypted := { algorithm := sha256, content := some .empty } }])))) "spec 063 FR18", failsBy (read (whole (.data bags))) "X.690, 8.9.2",
    failsBy (read (whole (.signed (.ofMaterial {})))) "RFC 7292, 5.1", failsBy (whole (.signed (.ofMaterial {}))).safe "RFC 7292, 4.1", failsBy ((whole (.data (safe [.data bags]))).write >>= fun own => openFile own [.of "x"]) "RFC 7292, 3.1", failsBy (((file [(certificateBags, .open_)]).getD .empty) |> fun own => openFile own []) "RFC 7292, 5.2",
    (openFile ((file [(certificateBags, .open_)]).getD .empty) [.none, .of "a", .of "secret"]).toOption.isSome, (whole (.data .empty)).checkMac (.of "x") |> (failsBy · "RFC 7292, 4"),
    (friendlyNameIn (nickname [bmp])).toOption == some (some "A"), (friendlyNameIn []).toOption == some none, failsBy (friendlyNameIn (nickname [])) "RFC 2985, 5.5.1", failsBy (friendlyNameIn (nickname [bmp, bmp])) "RFC 2985, 5.5.1", failsBy (friendlyNameIn (nickname [bmp] ++ nickname [bmp])) "RFC 2985, 5.5.1",
    failsBy (friendlyNameIn (nickname [⟨#[12, 1, 65]⟩])) "RFC 2985, 5.5.1", (friendlyNameIn (nickname [⟨#[30, 4, 0xD8, 0x3D, 0xDE, 0x00]⟩])).toOption == some (some "😀"), (friendlyNameIn (nickname [⟨#[30, 4, 0xD8, 0x3D, 0, 65]⟩])).toOption.isSome,
    (localKeyIdIn [{ type := idLocalKeyId, values := [⟨#[4, 1, 9]⟩] }]).toOption == some (some ⟨#[9]⟩), failsBy (localKeyIdIn [{ type := idLocalKeyId, values := [] }]) "RFC 2985, 5.5.2", localKeyIdMatches ⟨#[1, 2]⟩ ⟨#[1, 2]⟩, !localKeyIdMatches ⟨#[1, 2]⟩ ⟨#[1, 2, 0]⟩,
    -- A string of each type with its first and last characters, and with one that it hasn't (X.690, 8.23.1).
    [("NumericString", 32, 58), ("PrintableString", 122, 42), ("IA5String", 127, 128), ("VisibleString", 126, 127), ("BMPString", 0xFFFD, 0x1F600), ("UTF8String", 0x10FFFF, 0xD800), ("UniversalString", 0x10FFFF, 0xDFFF), ("T61String", 255, 256), ("UTCTime", 90, 127)].all (fun (type, last, beyond) => (type == "UTCTime" || (writeString type [last]).toOption.isSome) && failsBy (writeString type [last, beyond]) "X.690, 8.23.1"),
    (friendlyName (String.ofList (List.replicate 255 'a'))).toOption.isSome, (friendlyName (String.ofList (List.replicate 256 'a'))).toOption.isNone, (friendlyName "").toOption.isNone, (friendlyName "😀").toOption.isNone,
    -- "Pkcs" and "PKCS" match; strings of another length, or with a character that the other type hasn't, don't.
    caseIgnoreMatches (string 22 [80, 107]) (string 19 [112, 75]), caseIgnoreMatches (string 22 [80]) (string 30 [0, 112]), !caseIgnoreMatches (string 22 [80, 107]) (string 22 [80]), !caseIgnoreMatches (string 22 [80, 107]) (string 22 [80, 108]),
    !caseIgnoreMatches (string 22 [64]) (string 19 [64]), caseIgnoreMatches (string 22 [64]) (string 22 [64]), !caseIgnoreMatches (string 4 [64]) (string 4 [64]), !caseIgnoreMatches (string 26 [65]) (string 26 [65]), !caseIgnoreMatches (string 12 [0xC3, 0xA9]) (string 22 [0x69]),
    -- No password at all, which is another thing than an empty one.
    unprotected.any (fun file => (file.write >>= fun own => openFile own (Password.formsOf none)).toOption.isSome && (file.write >>= fun own => openFile own (Password.formsOf (some ""))).toOption.isSome && (file.write >>= fun own => openFile own (Password.formsOf (some "x"))).toOption.isNone && (file.checkMac .none).toOption.isSome && (file.checkMac (.of "")).toOption.isNone)]

end Crypto.Test.Pkcs12
