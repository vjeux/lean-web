import Crypto.Cms.Inverse
import Crypto.Test.Rsa

/-!
# Messages at their limits

What no published message has: each rule of RFC 5652 broken once, and all versions, kinds of readers and contents that the others don't have.
-/

namespace Crypto.Test.Cms

open Crypto.Asn1 Crypto.Ber
open Crypto.Pkix hiding Attribute
open Crypto.Cms

private def refuses {α : Type} (own : Result α) : Bool := own.toOption.isNone

/-- Whether a result is an error by this rule. -/
private def breaks {α : Type} (rule : String) (own : Result α) : Bool := match own with
  | .ok _ => false
  | .error why => why.rule == rule

private def sha256 : AlgorithmIdentifier := { algorithm := [2, 16, 840, 1, 101, 3, 4, 2, 1] }
private def sha1 : AlgorithmIdentifier := { algorithm := [1, 3, 14, 3, 2, 26], parameters := some nullParameters }
private def ed25519 : AlgorithmIdentifier := { algorithm := idEd25519 }
private def text : ByteArray := "This is a message.".toUTF8
private def own : PrivateKey := .ed25519 (ofNatBE 32 (2 ^ 200 + 77))
private def other : PrivateKey := .ed25519 (ofNatBE 32 (2 ^ 201 + 78))
private def half (key : PrivateKey) : PublicKey := key.publicKey?.getD (.ed25519 .empty)
private def signer : Signer := { identifier := .subjectKey (ofNatBE 4 7), key := own, digestAlgorithm := sha256, signatureAlgorithm := ed25519 }

/-- What one of the attributes looks like with other values. -/
private def made (type : List Nat) (values : List (Result ByteArray)) : Attribute := { type, values := values.filterMap (·.toOption) }
private def time (own : Nat × Nat × Nat) (isUtc : Bool) : Result ByteArray :=
  let (year, month, day) := own
  let digits (n count : Nat) : String := String.ofList ((List.replicate count '0' ++ (toString n).toList).reverse.take count).reverse
  let own := (if isUtc then digits (year % 100) 2 else digits year 4) ++ digits month 2 ++ digits day 2 ++ "000000Z"
  .ok (ByteArray.empty.push (if isUtc then 0x17 else 0x18) |>.push own.length.toUInt8 |> (· ++ own.toUTF8))

/-- spec 063 FR20: a signature and its attributes (RFC 5652, 5.3, 5.6 and 11). Each rule is broken once: what is signed is made here as it may not be, and the signature over it is right. -/
def signature_cases (_ : Unit) : Bool :=
  let data := some idData
  let signed := signer.sign data text
  let verified (info : Result SignerInfo) (type : Option (List Nat) := data) (content : ByteArray := text) (key : PrivateKey := own) : Result Unit := info >>= (·.verify type content (half key))
  -- The signature again over other attributes: only they are wrong then.
  let again (change : List Attribute → List Attribute) (unsigned : Option (List Attribute) := none) : Result SignerInfo := do
    let info ← signed
    let info := { info with signedAttributes := info.signedAttributes.map change, unsignedAttributes := unsigned }
    let some signature := signWith .ed25519 own (← info.signedOctets text) | throw ⟨"", ""⟩
    return { info with signature }
  let digest := made idMessageDigest [writeType "MessageDigest" (.octets (Hash.sha256.digest text))]
  let type (own : List Nat) := made idContentType [writeType "ContentType" (.arcs own)]
  let without (type : List Nat) (all : List Attribute) := all.filter (·.type ≠ type)
  (verified signed).toBool && (verified (again id)).toBool && refuses (verified signed (content := "This is a massage.".toUTF8)) && refuses (verified signed (key := other)) &&
  -- The content type and the digest have to be there, once and with one value, and right.
  breaks "RFC 5652, 5.3" (verified (again (without idContentType))) && breaks "RFC 5652, 5.3" (verified (again (without idMessageDigest))) &&
  -- A set of them that is there has something in it, so that nobody has anything to sign of an empty one.
  breaks "X.680, 51" (verified (again fun _ => [])) &&
  breaks "RFC 5652, 11.1" (verified (again (· ++ [type idData]))) && breaks "RFC 5652, 11.2" (verified (again (· ++ [digest]))) &&
  breaks "RFC 5652, 11.1" (verified (again fun all => without idContentType all ++ [{ type := idContentType, values := (type idData).values ++ (type idDigestedData).values }])) &&
  breaks "RFC 5652, 5.6" (verified (again fun all => without idContentType all ++ [type idDigestedData])) && breaks "RFC 5652, 5.6" (verified signed (type := some idDigestedData)) &&
  breaks "RFC 5652, 5.6" (verified (again fun all => without idMessageDigest all ++ [made idMessageDigest [writeType "MessageDigest" (.octets (zeros 32))]])) &&
  -- None of the three stands among what isn't signed, and a signature on the signature doesn't stand among what is (11.1 to 11.4).
  breaks "RFC 5652, 11.1" (verified (again id (some [type idData]))) && breaks "RFC 5652, 11.2" (verified (again id (some [digest]))) && breaks "RFC 5652, 11.3" (verified (again id (some [made idSigningTime [time (2000, 1, 1) true]]))) &&
  breaks "RFC 5652, 11.4" (verified (again (· ++ [{ type := idCountersignature, values := [] }]))) &&
  -- A time in the years that UTCTime has can't be a GeneralizedTime, and the other way round (11.3).
  (verified (again (· ++ [made idSigningTime [time (2049, 12, 31) true]]))).toBool && breaks "RFC 5652, 11.3" (verified (again (· ++ [made idSigningTime [time (2049, 12, 31) false]]))) &&
  (verified (again (· ++ [made idSigningTime [time (2050, 1, 1) false]]))).toBool && (verified (again (· ++ [made idSigningTime [time (1949, 12, 31) false]]))).toBool && breaks "RFC 5652, 11.3" (verified (again (· ++ [made idSigningTime [time (1950, 1, 1) false]]))) &&
  -- Without attributes the signature is over the content, which has to be plain data.
  (let bare := { signer with attributes := none }
   (verified (bare.sign data text)).toBool && breaks "RFC 5652, 5.3" (bare.sign (some idDigestedData) text) && breaks "RFC 5652, 5.3" (verified (bare.sign data text) (type := some idDigestedData))) &&
  -- A hash function that isn't the signature's own, and keys that aren't for an algorithm.
  breaks "RFC 5652, 5.3" (signatureOf { algorithm := [1, 2, 840, 113549, 1, 1, 11], parameters := some nullParameters } sha1) && (signatureOf { algorithm := [1, 2, 840, 113549, 1, 1, 11], parameters := some nullParameters } sha256).toBool &&
  breaks "RFC 3370, 3.2" (signatureOf { algorithm := rsaEncryption, parameters := some .empty } sha256) && breaks "spec 063 FR18" (signatureOf { algorithm := [1, 2, 3] } sha256) &&
  breaks "RFC 5652, 5.5" ({ signer with key := .x25519 (zeros 32) }.sign data text) && breaks "spec 063 FR18" ({ signer with digestAlgorithm := { algorithm := [1, 2, 3] } }.sign data text)

/-- spec 063 FR20: signatures on signatures (RFC 5652, 11.4): without a content type, over the octets of the signature, and with a value at least. -/
def countersignature_cases (_ : Unit) : Bool :=
  let by_ : Signer := { signer with identifier := .subjectKey (ofNatBE 4 8), key := other }
  (match do (← signer.sign (some idData) text).countersigned by_ with
    | .error _ => false
    | .ok info => match info.countersignatures with
      | .ok [counter] => (counter.countersigns info (half other)).toBool && refuses (counter.countersigns info (half own)) && refuses (counter.countersigns { info with signature := zeros 64 } (half other)) &&
          (info.verify (some idData) text (half own)).toBool && counter.signedAttributes.all (·.all (·.type ≠ idContentType)) &&
          breaks "RFC 5652, 11.4" (counter.verify none info.signature (half other) |>.bind fun _ => { counter with signedAttributes := counter.signedAttributes.map (· ++ [made idContentType [writeType "ContentType" (.arcs idData)]]) }.verify none info.signature (half other))
      | _ => false) &&
  (match signer.sign (some idData) text with
    | .error _ => false
    | .ok info => breaks "RFC 5652, 11.4" { info with unsignedAttributes := some [{ type := idCountersignature, values := [] }] }.countersignatures && (info.countersignatures.toOption == some []) && refuses { info with unsignedAttributes := some [{ type := idCountersignature, values := [.empty] }] }.countersignatures)

/-- A message that is written, and read again. -/
private def kept (own : Result Message) (is : Message → Bool) : Bool := ((own >>= (·.write)) >>= Message.read).toOption.any fun own => is own && own.wrongVersions.isEmpty

/-- spec 063 FR20: whole messages with their versions (RFC 5652, 5.1, 6.1, 7, 8 and 9.1), and with a content that is no OCTET STRING, as PKCS #7 has it (5.2.1). -/
def message_cases (_ : Unit) : Bool :=
  let key := ofNatBE 16 (2 ^ 99 + 5)
  let cipher : ContentCipher := .of (.of128 .aes 16) (ofNatBE 16 3)
  let attributes := some [made [1, 2, 3] [writeType "MessageDigest" (.octets text)]]
  let other : Material := { certificates := some [(.other, .empty)] }
  let second : Material := { certificates := some [(.attributeV2, .empty)] }
  let first : Material := { certificates := some [(.attributeV1, .empty)] }
  let signed (type : List Nat) (material : Material := {}) (signers : List SignerInfo := []) : Nat := ({ version := 0, content := { type }, material, signers } : SignedData).versionFor
  let info (version : Nat) : SignerInfo := { version, signer := .subjectKey key, digestAlgorithm := sha1, signatureAlgorithm := ed25519, signature := .empty }
  -- The versions by all that they depend on.
  signed idData = 1 && signed idData { lists := some [(true, .empty)] } = 1 && signed idDigestedData = 3 && signed idData {} [info 1] = 1 && signed idData {} [info 1, info 3] = 3 && signed idData first = 3 && signed idData second = 4 && signed idData other = 5 &&
    signed idData { lists := some [(false, .empty)] } = 5 && signed idData { certificates := some [(.certificate, .empty)] } = 1 &&
  (let envelope (originator : Option Material) (recipients : List Recipient) (attributes : Option (List Attribute) := none) : Nat := ({ version := 0, originator, recipients, encrypted := { algorithm := sha1 }, unprotectedAttributes := attributes } : EnvelopedData).versionFor
   let to (version : Nat) : Recipient := .transport version (.subjectKey key) sha1 .empty
   envelope none [to 0] = 0 && envelope none [to 2] = 2 && envelope none [to 0] attributes = 2 && envelope (some {}) [to 0] = 2 && envelope none [.password 0 none sha1 .empty] = 3 && envelope none [.other [1, 2] .empty] = 3 && envelope (some second) [to 0] = 3 && envelope (some other) [to 0] = 4) &&
  (let code (originator : Option Material) : Nat := ({ version := 0, originator, recipients := [], macAlgorithm := sha1, content := {}, mac := .empty } : AuthenticatedData).versionFor
   code none = 0 && code (some {}) = 0 && code (some second) = 1 && code (some other) = 3) &&
  -- Each kind, written and read.
  kept (.ok (.data text)) (fun | .data own => own == text | _ => false) &&
  kept (.digested <$> DigestedData.make text sha256 idDigestedData) (fun | .digested own => own.version = 2 && own.verify.toOption == some text && refuses { own with digest := zeros 32 }.verify | _ => false) &&
  kept (.encrypted <$> EncryptedData.make text key cipher idData attributes) (fun | .encrypted own => own.version = 2 && (own.decrypt key).toOption == some text && own.unprotectedAttributes == attributes && refuses (own.decrypt (zeros 15)) | _ => false) &&
  kept (.ok (.signed (SignedData.ofMaterial {}))) (fun | .signed own => own.isDegenerate && own.version = 1 && own.signers.isEmpty | _ => false) &&
  kept (.ok (.other [1, 2, 3] text)) (fun _ => false) == false && kept (.ok (.other [1, 2, 3] ((writeType "MessageDigest" (.octets text)).toOption.getD .empty))) (fun | .other type _ => type == [1, 2, 3] | _ => false) &&
  -- A wrong version is told, and the message read all the same.
  (match (do (← (Message.encrypted <$> ({ · with version := 9 }) <$> EncryptedData.make text key cipher)).write) >>= Message.read with
    | .ok own => own.wrongVersions.map (·.rule) == ["RFC 5652, 8"]
    | .error _ => false) &&
  -- A SEQUENCE and a primitive element in the place of the OCTET STRING, signed by what is inside of them.
  [⟨#[0x30, 6, 2, 1, 7, 4, 1, 9]⟩, ⟨#[2, 1, 7]⟩, ⟨#[0x30, 0x80, 2, 1, 7, 0, 0]⟩].all (fun element => match elementOf element with
    | .error _ => false
    | .ok (content, tag) => kept (.signed <$> SignedData.make content [{ signer with identifier := .issuerAndSerial [] 5 }] [1, 3, 6, 1, 4, 1, 311, 2, 1, 4] (element := some tag)) (fun
      | .signed message => message.version = 1 && message.content.element == some tag && message.content.content == some content && message.signers.all fun one => (one.verify (some message.content.type) content (half own)).toBool
      | _ => false)) &&
  refuses (Message.read .empty) && refuses (Message.read ⟨#[0x30, 0]⟩)

/-- spec 063 FR20: keys under keys (RFC 3370, 4.3; RFC 3211, 2.3; RFC 3217, 4): each wrap by its identifier, the key back, and keys that none of them takes. -/
def wrap_cases (_ : Unit) : Bool :=
  let key (n : Nat) : ByteArray := tabulate n fun i => (i * 7 + 1).toUInt8
  let vector := ofNatBE 8 0x1122334455667788
  let doubled : List (KeyWrap × Nat) := [(.twice (.des vector), 8), (.twice (.of .desEde3 vector), 8), (.twice (.rc2 40 vector), 8), (.twice (.rc2 128 vector), 8), (.twice (.of (.of128 .aes 24) (key 16)), 16), (.twice (.of (.of128 .camellia 16) (key 16)), 16)]
  let all : List (KeyWrap × ByteArray × ByteArray) := (keyWraps.map fun (_, one) => (one, key 16, .empty)) ++ [(.tripleDes, key 24, vector), (.rc2, key 5, key 10), (.rc2, key 16, key 15)] ++
    doubled.flatMap fun (one, size) => [5, 8, 13, 24, 32, 255].map fun n => (one, key n, key ((size - (n + 4) % size) % size + if n + 4 ≤ size then size else 0))
  all.all (fun (one, cek, random) =>
    let kek := key one.keySize
    (one.identifier >>= (keyWrapOf ·)).toOption == some one && (match one.wrap kek cek random with
      | none => false
      | some wrapped => one.unwrap kek wrapped == some (one.kept cek) && one.unwrap (key (one.keySize + 1)) wrapped == none && one.unwrap (tabulate one.keySize fun i => (i * 11 + 2).toUInt8) wrapped != some (one.kept cek) && one.unwrap kek (wrapped.extract 0 (wrapped.size - 1)) == none)) &&
  -- Too short, too long, and with too much padding (RFC 3211, 2.3.1); a key with no text of whole blocks.
  (KeyWrap.twice (.des vector)).wrap (key 8) (key 4) (key 8) == none && (KeyWrap.twice (.des vector)).wrap (key 8) (key 256) (key 4) == none && (KeyWrap.twice (.des vector)).wrap (key 8) (key 8) (key 20) == none && (KeyWrap.twice (.des vector)).wrap (key 8) (key 8) (key 3) == none &&
  KeyWrap.rc2.wrap (key 16) (key 5) (key 11) == none && KeyWrap.rc2.wrap (key 16) (key 7) (key 16) == none && KeyWrap.rc2.wrap (key 16) (key 7) (key 7) == none && KeyWrap.tripleDes.wrap (key 24) (key 16) vector == none && KeyWrap.tripleDes.wrap (key 24) (key 24) .empty == none &&
  (KeyWrap.twice .rc4).wrap .empty (key 8) .empty == none && (KeyWrap.twice .rc4).unwrap .empty (key 16) == none &&
  -- The parameters that each has to have (RFC 3370, 4.3.1 and 4.3.2; RFC 3565, 2.3.2; RFC 3211, 2.2).
  breaks "RFC 3370, 4.3.1" (keyWrapOf { algorithm := idTripleDesWrap }) && breaks "RFC 3370, 4.3.2" (keyWrapOf { algorithm := idRc2Wrap, parameters := some ⟨#[2, 2, 0, 160]⟩ }) && breaks "RFC 3565, 2.3.2" (keyWrapOf { algorithm := [2, 16, 840, 1, 101, 3, 4, 1, 5], parameters := some nullParameters }) &&
  breaks "RFC 3211, 2.2" (keyWrapOf { algorithm := idPasswordWrap }) && breaks "spec 063 FR18" (keyWrapOf { algorithm := [1, 2, 3] }) &&
  breaks "spec 063 FR18" ((ContentCipher.rc4.identifier >>= writeAlgorithm) >>= fun own => keyWrapOf { algorithm := idPasswordWrap, parameters := some own }) &&
  breaks "RFC 3370, 4.2.1" (transportOf { algorithm := rsaEncryption }) && breaks "RFC 4055, 4.1" (transportOf { algorithm := idRsaesOaep }) && breaks "spec 063 FR18" (transportOf { algorithm := idRsassaPss })

/-- spec 063 FR20: ciphers by their parameters (RFC 3370, 5.1 and 5.2; RFC 2268, 6; RFC 8018, B.2.3): RC2's version numbers both ways, a vector of another length, and keys that a cipher hasn't. -/
def cipher_cases (_ : Unit) : Bool :=
  let vector := zeros 8
  (List.range 1025).all (fun bits => match Rc2.versionOfBits bits with
    | none => bits = 0
    | some version => Rc2.bitsOfVersion version = some bits && ((bits = 40) == (version = 160)) && ((bits = 64) == (version = 120)) && ((bits = 128) == (version = 58))) &&
  Rc2.versionOfBits 1025 = none && Rc2.bitsOfVersion 1025 = none && Rc2.bitsOfVersion 189 = none &&
  (List.range 1025).all (fun version => (Rc2.bitsOfVersion version).all fun bits => Rc2.versionOfBits bits = some version) &&
  [1, 32, 40, 64, 128, 255, 256, 1024].all (fun bits => ((ContentCipher.rc2 bits vector).identifier >>= (contentCipherOf ·)).toOption == some (.rc2 bits vector)) && refuses (ContentCipher.rc2 1025 vector).identifier &&
  (passwordCiphers.map fun (_, one) => ContentCipher.of one (zeros one.ivLength)).all (fun one => (one.identifier >>= (contentCipherOf ·)).toOption == some one && (List.range 40).all fun n => (one.encrypt (zeros n) vector).isSome == one.takes n) &&
  [ContentCipher.des vector, .rc4].all (fun one => (one.identifier >>= (contentCipherOf ·)).toOption == some one && (List.range 40).all fun n => (one.encrypt (zeros n) vector).isSome == one.takes n) &&
  (List.range 130).all (fun n => ((ContentCipher.rc2 40 vector).encrypt (zeros n) vector).isSome == (ContentCipher.rc2 40 vector).takes n) &&
  [(ContentCipher.des (zeros 7), 8), (.rc2 40 (zeros 9), 5), (.of .desEde3 (zeros 16), 24), (.of (.of128 .aes 16) (zeros 8), 16)].all (fun (one, size) => (one.encrypt (zeros size) vector).isNone && (one.decrypt (zeros size) vector).isNone) &&
  breaks "RFC 3370, 5.1" (contentCipherOf { algorithm := idDesCbc }) && breaks "spec 063 FR18" (contentCipherOf { algorithm := [1, 2, 3], parameters := some nullParameters }) && refuses (contentCipherOf { algorithm := idRc2Cbc, parameters := some nullParameters }) &&
  breaks "RFC 3370, 5.1" (contentCipherOf { algorithm := idDesCbc, parameters := some ⟨#[4, 1, 0]⟩ }) && breaks "RFC 2268, 6" (contentCipherOf { algorithm := idRc2Cbc, parameters := some (⟨#[0x30, 14, 2, 2, 4, 1, 4, 8]⟩ ++ vector) }) &&
  -- RC2 without a version number has 32 bits (RFC 8018, B.2.3).
  (contentCipherOf { algorithm := idRc2Cbc, parameters := some (⟨#[0x30, 10, 4, 8]⟩ ++ vector) }).toOption == some (.rc2 32 vector)

/-- spec 063 FR20: what a reader finds (RFC 5652, 6.2 and 9): a key that was handed out, a password, nothing for somebody else, an algorithm that isn't here with its name, and recipients that nobody knows. -/
def reader_cases (_ : Unit) : Bool :=
  let (key, kek, name) := (ofNatBE 16 (2 ^ 99 + 5), ofNatBE 16 (2 ^ 98 + 6), ofNatBE 2 515)
  let cipher : ContentCipher := .of (.of128 .aes 16) (ofNatBE 16 3)
  let derivation : Derivation := .pbkdf2 { salt := name, iterations := 2 }
  let shared : Reader := { symmetric := [(name, kek)] }
  let words : Reader := { passwords := ["wrong".toUTF8, "right".toUTF8] }
  let isContent (own : Opened) : Bool := match own with | .content _ own => own == text | _ => false
  let isNobody (own : Opened) : Bool := match own with | .notForReader => true | _ => false
  let isFault (rule : String) (own : Opened) : Bool := match own with | .fault why => why.rule == rule | _ => false
  let to : List To := [.symmetric name kek (.of .aes 16 false) .empty, .password "right".toUTF8 (some derivation) (.twice cipher) (zeros 12), .password kek none (.twice cipher) (zeros 12)]
  let opened (own : Result Message) (reader : Reader) : Opened := match own >>= (·.write) with
    | .error why => .fault why
    | .ok octets => openEnvelope octets reader
  (match EnvelopedData.make text key cipher to with
    | .error _ => false
    | .ok message =>
      let of (recipients : List Recipient) : Message := .enveloped { message with recipients, version := { message with recipients }.versionFor }
      kept (.ok (.enveloped message)) (fun | .enveloped own => own.version = 3 && own.recipients.length = 3 | _ => false) &&
      isContent (opened (.ok (.enveloped message)) shared) && isContent (opened (.ok (.enveloped message)) words) && isContent (opened (.ok (.enveloped message)) { passwords := [kek] }) && isNobody (opened (.ok (.enveloped message)) {}) &&
      isNobody (opened (.ok (.enveloped message)) { symmetric := [(name, key)] }) && isNobody (opened (.ok (.enveloped message)) { symmetric := [(key, kek)] }) && isNobody (opened (.ok (.enveloped message)) { passwords := ["wrong".toUTF8] }) &&
      -- A wrap that isn't here, and a recipient of another kind: each says so, where nothing else opens.
      isFault "spec 063 FR18" (opened (.ok (of [.symmetric 4 name {} { algorithm := [1, 2, 3] } key])) shared) && isFault "spec 063 FR18" (opened (.ok (of [.other [1, 2, 3] ((writeType "MessageDigest" (.octets text)).toOption.getD .empty)])) shared) &&
      isContent (opened (.ok (of (.symmetric 4 name {} { algorithm := [1, 2, 3] } key :: message.recipients))) shared) &&
      -- Without its content, which comes from elsewhere (6.1).
      (let bare := { message with encrypted := { message.encrypted with content := none } }
       isFault "RFC 5652, 6.1" (bare.open shared) && isContent (bare.open shared message.encrypted.content)) &&
      isFault "spec 063 FR18" ({ message with encrypted := { message.encrypted with algorithm := { algorithm := [1, 2, 3] } } }.open shared)) &&
  isFault "RFC 5652, 6.1" (opened (.ok (.data text)) shared) && breaks "RFC 5652, 6.1" (EnvelopedData.make text key cipher []) && breaks "RFC 5652, 6.3" (EnvelopedData.make text (zeros 15) cipher to) &&
  -- An alternative that the text hasn't yet: read, and nobody's.
  (let unknown : Message := .enveloped { version := 3, recipients := [.unknown], encrypted := { algorithm := sha1 } }
   refuses unknown.write) &&
  -- An agreement in a small group, both ways (RFC 2631; RFC 3370, 4.1): with a key for this message and with one of a certificate, and what stands in its way. 4 makes the squares modulo 23.
  (let group : DhParameters := { p := 23, g := 4, q := 11 }
   let wrap : KeyWrap := .of .aes 16 false
   let algorithm (id : List Nat) : AlgorithmIdentifier := { algorithm := id, parameters := (wrap.identifier >>= writeAlgorithm).toOption }
   let (ukm, short) := (some (zeros 64), some (zeros 63))
   let agreed (x y : Nat) (id : List Nat) (ukm : Option ByteArray) : Result (KeyWrap × ByteArray) := agreedKey (.dh group x) (.dh group (Nat.powMod 4 y 23)) (algorithm id) ukm
   (List.range 11).all (fun x => (List.range 11).all fun y =>
     -- 1 is the erratum's (5954), and 0 has no secret.
     (agreed x y idEphemeralStatic none).toBool == (2 ≤ y && 1 ≤ x) && ((agreed x y idEphemeralStatic none).toOption.map (·.2) == (agreed y x idEphemeralStatic none).toOption.map (·.2) || x ≤ 1 || y ≤ 1)) &&
   breaks "RFC 2631, 2.1.5" (agreed 3 1 idEphemeralStatic none) && breaks "RFC 3370, 4.1.2" (agreed 3 5 idStaticStatic none) && (agreed 3 5 idStaticStatic ukm).toBool && breaks "RFC 2631, 2.1.2" (agreed 3 5 idEphemeralStatic short) &&
   (agreed 3 5 idEphemeralStatic ukm).toOption.map (·.2) != (agreed 3 5 idEphemeralStatic none).toOption.map (·.2) && breaks "spec 063 FR18" (agreed 3 5 [1, 2, 3] none) &&
   breaks "RFC 3370, 4.1.1" (agreedKey (.dh group 3) (.dh group 9) { algorithm := idEphemeralStatic } none)) &&
  -- Authenticated data with and without attributes (9).
  [none, some (sha256, [made idSigningTime [time (2027, 1, 1) true]])].all (fun attributes => match AuthenticatedData.make text key { algorithm := idHmacSha1 } to attributes with
    | .error _ => false
    | .ok message =>
      kept (.ok (.authenticated message)) (fun | .authenticated own => isContent (own.open shared) && isContent (own.open words) && isNobody (own.open {}) | _ => false) && isFault "RFC 5652, 9.3" ({ message with mac := zeros 20 }.open shared) &&
      refuses (message.verify key (some .empty) |>.bind fun _ => { message with content := {} }.verify key) && refuses ({ message with content := { content := some .empty } }.verify key) && refuses ({ message with digestAlgorithm := if attributes.isSome then none else some sha256 }.verify key)) &&
  breaks "RFC 5652, 9.1" (AuthenticatedData.make text key { algorithm := idHmacSha1 } to none idDigestedData) && (AuthenticatedData.make text key { algorithm := idHmacSha1 } to (some (sha1, [])) idDigestedData).toBool &&
  breaks "RFC 5652, 9.1" (AuthenticatedData.make text key { algorithm := idHmacSha1 } []) && breaks "spec 063 FR18" (AuthenticatedData.make text key { algorithm := [1, 2, 3] } to) &&
  breaks "RFC 3370, 6.1" (macOf { algorithm := idHmacSha1, parameters := some .empty }) && (macOf { algorithm := idHmacSha1, parameters := some nullParameters }).toBool

/-- spec 063 FR20: what no message is made with, though a reader takes the first two: MD5 and RSA's identifiers without NULL (RFC 3370, 2.2 and 3.2), keys of another agreement beside the two identifiers of X9.42's (RFC 3370, 4.1.1 and 4.1.2), and a key of two keys over one of three (RFC 3217, 3). -/
def writer_cases (_ : Unit) : Bool :=
  let bare (algorithm : List Nat) : AlgorithmIdentifier := { algorithm }
  let whole (algorithm : List Nat) : AlgorithmIdentifier := { algorithm, parameters := some nullParameters }
  let md5 := [1, 2, 840, 113549, 2, 5]
  let wrap : KeyWrap := .of .aes 16 false
  let coded (digest : AlgorithmIdentifier) : Result AuthenticatedData := AuthenticatedData.make text (zeros 16) { algorithm := idHmacSha1 } [.symmetric .empty (zeros 16) wrap .empty] (some (digest, []))
  -- The digest of a message, of a signature and of authenticated data.
  breaks "RFC 3370, 2.2" (DigestedData.make text (bare md5)) && breaks "RFC 3370, 2.2" ({ signer with digestAlgorithm := bare md5 }.sign (some idData) text) && breaks "RFC 3370, 2.2" (coded (bare md5)) &&
  ({ signer with digestAlgorithm := whole md5 }.sign (some idData) text).toBool && (coded (whole md5)).toBool && (match DigestedData.make text (whole md5) with
    | .error _ => false
    | .ok own => own.verify.toBool && { own with digestAlgorithm := bare md5 }.verify.toBool) &&
  -- With NULL it goes on to the key, which is none of RSA's.
  [rsaEncryption, [1, 2, 840, 113549, 1, 1, 11]].all (fun id => breaks "RFC 3370, 3.2" ({ signer with signatureAlgorithm := bare id }.sign (some idData) text) && breaks "RFC 5652, 5.5" ({ signer with signatureAlgorithm := whole id }.sign (some idData) text) && (signatureOf (bare id) sha256).toBool) &&
  -- Two keys of X25519 have a secret, and none by these identifiers.
  (let (secret, theirs) := (PrivateKey.x25519 (ofNatBE 32 (2 ^ 200 + 7)), half (.x25519 (ofNatBE 32 (2 ^ 201 + 9))))
   let algorithm (id : List Nat) : AlgorithmIdentifier := { algorithm := id, parameters := (wrap.identifier >>= writeAlgorithm).toOption }
   (agree? secret theirs).isSome && breaks "RFC 3370, 4.1.1" (agreedKey secret theirs (algorithm idEphemeralStatic) none) && breaks "RFC 3370, 4.1.2" (agreedKey secret theirs (algorithm idStaticStatic) (some (zeros 64))) &&
   breaks "RFC 3370, 4.1.1" ((To.agreement secret none none wrap [(.subjectKey .empty, theirs, .empty)]).recipient (zeros 16))) &&
  (let one (n : Nat) : ByteArray := tabulate 8 fun i => (8 * n + 6 * i).toUInt8
   let (two, three) := (one 1 ++ one 2 ++ one 1, one 1 ++ one 2 ++ one 3)
   let over (kek key : ByteArray) : Bool := (KeyWrap.tripleDes.wrap kek key (zeros 8)).isSome
   !over two three && over two two && over three three && over three two)

/-- spec 063 FR20: a set or a list that the type of a message says to have something in it is refused where it has nothing, by who writes the message (RFC 5652, 5.3, 6.1 and 9.1) and by who reads it: the octets are those of the same message with the element in question taken out, for an encoding says nothing of it (X.690, 8.1.1.4). -/
def empty_set_cases (_ : Unit) : Bool :=
  let key := zeros 16
  let some' : Option (List Attribute) := some [made [1, 2, 3] [writeType "MessageDigest" (.octets text)]]
  let info (signed unsigned : Option (List Attribute)) : Message := .signed { version := 1, digestAlgorithms := [sha256], content := { content := some text }, signers := [{ version := 3, signer := .subjectKey key, digestAlgorithm := sha256, signedAttributes := signed, signatureAlgorithm := ed25519, signature := zeros 64, unsignedAttributes := unsigned }] }
  let content : Encrypted := { algorithm := sha256, content := some (zeros 16) }
  let to : List Recipient := [.symmetric 4 key {} sha256 key]
  let envelope (to : List Recipient) (attributes : Option (List Attribute)) : Message := .enveloped { version := 2, recipients := to, encrypted := content, unprotectedAttributes := attributes }
  let coded (to : List Recipient) (authenticated unauthenticated : Option (List Attribute)) : Message := .authenticated { version := 0, recipients := to, macAlgorithm := sha256, digestAlgorithm := some sha256, content := { content := some text }, authenticatedAttributes := authenticated, mac := zeros 20, unauthenticatedAttributes := unauthenticated }
  -- What the writer refuses, written without the question.
  let unasked (own : Message) : Result ByteArray := do
    let (type, name, value) ← match own with
      | .signed own => pure (idSignedData, "SignedData", ← own.value)
      | .enveloped own => pure (idEnvelopedData, "EnvelopedData", ← own.value)
      | .encrypted own => pure (idEncryptedData, "EncryptedData", Val.components ([("version", number own.version), ("encryptedContentInfo", own.encrypted.value)] ++ attributeComponents "unprotectedAttrs" own.unprotectedAttributes))
      | .authenticated own => pure (idAuthenticatedData, "AuthenticatedData", Val.components ([("version", number own.version), ("recipientInfos", .bag (← own.recipients.mapM Recipient.value)), ("macAlgorithm", algorithmValue own.macAlgorithm)] ++ (own.digestAlgorithm.map fun own => ("digestAlgorithm", algorithmValue own)).toList ++
          [("encapContentInfo", own.content.value)] ++ attributeComponents "authAttrs" own.authenticatedAttributes ++ [("mac", .octets own.mac)] ++ attributeComponents "unauthAttrs" own.unauthenticatedAttributes))
      | _ => throw ⟨"", ""⟩
    writeAs messages.get "CryptographicMessageSyntax2004" "ContentInfo" (.components [("contentType", .arcs type), ("content", .encoded (← writeAs messages.get "CryptographicMessageSyntax2004" name value))])
  [info some' some', info none none, envelope to some', envelope to none, .encrypted { version := 2, encrypted := content, unprotectedAttributes := some' }, coded to some' some', coded to none none].all (fun own =>
    own.write.toBool && (unasked own).toOption == own.write.toOption && (own.write >>= Message.read).toBool) &&
  [info (some []) none, info none (some []), envelope [] none, envelope to (some []), .encrypted { version := 2, encrypted := content, unprotectedAttributes := some [] }, coded [] none none, coded to (some []) none, coded to none (some [])].all fun own =>
    breaks "X.680, 51" own.write && (unasked own).toBool && breaks "X.680, 51" (unasked own >>= Message.read)

/-- spec 063 FR20: no signature is made under the identifier of a key of DSA or of a curve, which names no hash function and which a reader takes all the same (RFC 3370, 3.1; RFC 5480, 2.1), and the code that is there where nobody names one is HMAC with SHA-1 without parameters (RFC 3370, 6.1). -/
def identifier_cases (_ : Unit) : Bool :=
  [(idDsa, "RFC 3370, 3.1"), (idEcPublicKey, "RFC 5480, 2.1")].all (fun (id, rule) =>
    breaks rule ({ signer with signatureAlgorithm := { algorithm := id } }.sign (some idData) text) && (signatureOf { algorithm := id } sha256).toBool) &&
  usualCode.parameters.isNone && (macOf usualCode).toOption.any fun hash => hash.digest text == Hash.sha1.digest text

/-- spec 063 FR20: what an envelope under AES asks of the way to its reader (RFC 3565, 2.3 to 2.5): a key that is no shorter than the one that it wraps, AES's wrap for a key that was handed out, the ephemeral agreement, and AES's wrap also for a password, which its reader opens. An envelope under another cipher asks for none of this. -/
def aes_cases (_ : Unit) : Bool :=
  let aes (size : Nat) : ContentCipher := .of (.of128 .aes size) (zeros 16)
  let aria : ContentCipher := .of (.of128 .aria 16) (zeros 16)
  let made (cipher : ContentCipher) (size : Nat) (to : To) : Result EnvelopedData := EnvelopedData.make text (zeros size) cipher [to]
  let handed (wrap : KeyWrap) : To := .symmetric .empty (zeros wrap.keySize) wrap .empty
  let sizes := [16, 24, 32]
  sizes.all (fun own => sizes.all fun size => [false, true].all fun isPadded =>
    [handed (.of .aes size isPadded), .password (zeros size) none (.of .aes size isPadded) .empty].all fun to => if own ≤ size then (made (aes own) own to).toBool else breaks "RFC 3565, 2.3.2" (made (aes own) own to)) &&
  breaks "RFC 3565, 2.4" (made (aes 16) 16 (handed (.of .aria 16 false))) && (made aria 16 (handed (.of .aria 16 false))).toBool && (made (.rc2 128 (zeros 8)) 16 (handed (.of .aes 16 false))).toBool &&
  (let group : DhParameters := { p := 23, g := 4, q := 11 }
   let agreed (certificate : Option Identifier) : To := .agreement (.dh group 3) certificate (some (zeros 64)) (.of .aes 16 false) [(.subjectKey .empty, .dh group 9, .empty)]
   breaks "RFC 3565, 2.3" (made (aes 16) 16 (agreed (some (.subjectKey .empty)))) && (made (aes 16) 16 (agreed none)).toBool && (made aria 16 (agreed (some (.subjectKey .empty)))).toBool) &&
  (match made (aes 16) 16 (.password "right".toUTF8 (some (.pbkdf2 { salt := zeros 8, iterations := 2 })) (.of .aes 24 false) .empty) with
    | .error _ => false
    | .ok own => [("right", true), ("wrong", false)].all fun (password, opens) => match (Message.enveloped own).write.toOption.map (openEnvelope · { passwords := [password.toUTF8] }) with
      | some (.content _ content) => opens && content == text
      | _ => !opens)

/-- spec 063 FR20: RSASSA-PSS by whoever signs (RFC 4055, 3.1 and 3.3): a key with parameters only with the same ones and no shorter salt, and an identifier without what is the default and with NULL beside its hash functions. A reader takes the defaults where they stand there. -/
def pss_cases (_ : Unit) : Bool :=
  let own (use : RsaUse) : PrivateKey := .rsa use Rsa.pub.e Rsa.made.2.1 Rsa.key
  let parameters : PssParameters := { hash := .sha256, maskHash := .sha256, saltLength := 10 }
  let identifier (own : PssParameters) : AlgorithmIdentifier := { algorithm := idRsassaPss, parameters := (writePss own).toOption }
  let signed (use : RsaUse) (algorithm : AlgorithmIdentifier := identifier parameters) (salt : Nat := 10) (digest : AlgorithmIdentifier := sha256) : Result SignerInfo :=
    { signer with key := own use, digestAlgorithm := digest, signatureAlgorithm := algorithm, random := zeros salt }.sign (some idData) text
  let written (octets : Nat) (size : Nat) : AlgorithmIdentifier := { algorithm := idRsassaPss, parameters := some (ofNatBE size octets) }
  [RsaUse.any, .pss none, .pss (some parameters), .pss (some { parameters with saltLength := 9 })].all (fun use => (signed use >>= (·.verify (some idData) text (half (own use)))).toBool) &&
  [RsaUse.oaep none, .pss (some { parameters with saltLength := 11 }), .pss (some { parameters with hash := .sha512 }), .pss (some { parameters with maskHash := .sha1 })].all (fun use => breaks "RFC 5652, 5.5" (signed use) &&
    breaks "RFC 5652, 5.6" (signed .any >>= (·.verify (some idData) text (half (own use))))) &&
  -- SHA-1, which is left out, by its name; and SHA-256 twice without its NULL.
  (signed .any (written 0x3000 2) 20 sha1).toBool && breaks "RFC 4055, 3.1" (signed .any (written 0x300da00b300906052b0e03021a0500 15) 20 sha1) && (signatureOf (written 0x300da00b300906052b0e03021a0500 15) sha1).toBool &&
  (let bare := written 0x302ea00d300b0609608648016503040201a118301606092a864886f70d010108300906052b0e03021a0500a20302010a 48
   breaks "RFC 4055, 3.1" (signed .any bare) && (signatureOf bare sha256).toBool)

end Crypto.Test.Cms
