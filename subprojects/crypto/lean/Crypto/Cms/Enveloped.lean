import Crypto.Cms.Signed

/-!
# Enveloped, encrypted and authenticated messages

How a reader gets the key of a message (RFC 5652, 6.2): by the private key of a certificate, by a key that two sides agree on, by one that they have already, or by a password; what the key opens then (6.3, 8), and the code that it checks (9.2 and 9.3); and how such messages are made.
-/

namespace Crypto.Cms

open Crypto.Asn1 Crypto.Ber Crypto.Pkix

/-! ## The key of a message -/

/-- What a reader has: certificates with their private keys, keys with names that somebody has handed out before, and passwords. -/
structure Reader where
  keys : List (Pkix.Certificate × PrivateKey) := []
  symmetric : List (ByteArray × ByteArray) := []
  /-- Octets that are a password, or a key where the message derives none from it (RFC 5652, 6.2.4). -/
  passwords : List ByteArray := []
  /-- Certificates of those who write, for a key that is agreed on with the key in one (RFC 5652, 6.2.2). -/
  others : List Pkix.Certificate := []
  prepare : Preparation := asciiOnly
  /-- Whether a certificate has to be for this use, where it says what it is for: "a recipient X.509 version 3 certificate that contains a key usage extension MUST assert the keyEncipherment bit" (RFC 5652, 6.2.1), and so the keyAgreement bit (6.2.2). -/
  checksUse : Bool := true

/-- [RFC 5652: 6.2.2/33] -/
def mayBeFor (use : KeyUse) (own : Pkix.Certificate) : Bool := own.keyUsage.all (·.contains use)

/-- The key that wraps others from an agreement: the secret of both sides, and a key of the wrap's size from it, for the identifier of that wrap (RFC 2631, 2.1.2). "If provided, partyAInfo MUST contain 512 bits" (2.1.2). -/
def agreedKey (own : PrivateKey) (theirs : PublicKey) (algorithm : AlgorithmIdentifier) (ukm : Option ByteArray) (rules : Rules := .basic) : Result (KeyWrap × ByteArray) := do
  -- [RFC 5652: 6.2/5; 6.2.2/27; RFC 2631: 2.3/4; 2.4/4]
  if ![idEphemeralStatic, idStaticStatic].contains algorithm.algorithm then lacks "agreement" algorithm.algorithm
  -- [RFC 3370: 4.1.1/13; 4.1.2/12]
  let some parameters := algorithm.parameters | throw ⟨"RFC 3370, 4.1.1", "the key wrap is missing"⟩
  -- [RFC 5652: 6.2.2/28; RFC 3370: 4.1/3; 4.1.1/18; 4.1.2/17; 7/32]
  let wrapId ← AlgorithmIdentifier.read parameters rules
  -- [RFC 5652: 6.2.2/28; RFC 3370: 4.1/3]
  let wrap ← keyWrapOf wrapId rules
  -- [RFC 2631: 2.1.2/26; RFC 3370: 4.1.2/9]
  if algorithm.algorithm = idStaticStatic && ukm.isNone then throw ⟨"RFC 3370, 4.1.2", "what makes the key another one each time is missing"⟩
  -- [RFC 3370: 4.1.1/9, 10]
  if ukm.any (·.size ≠ 64) then throw ⟨"RFC 2631, 2.1.2", "what makes the key another one each time has to have 512 bits"⟩
  -- Both algorithms are X9.42's, whose keys have "the dh-public-number object identifier" (RFC 3370, 4.1.1 and 4.1.2).
  -- [RFC 5652: 6.2.2/32; RFC 3370: 4.1.2/7]
  let .dh group y := theirs | throw ⟨if algorithm.algorithm = idStaticStatic then "RFC 3370, 4.1.2" else "RFC 3370, 4.1.1", "the key is for another agreement"⟩
  -- Erratum 5954 of RFC 2631 adds this to the checks of 2.1.5: whoever has this public key has the private key 1, and the secret is then the other side's public key.
  if y = group.g then throw ⟨"RFC 2631, 2.1.5", "the public key is the generator itself"⟩
  -- [RFC 5652: 6.2.2/15]
  let some secret := agree? own theirs | throw ⟨"RFC 2631, 2.1.1", "the two keys have no common secret"⟩
  -- [RFC 5652: 6.2.2/25, 26; RFC 3370: 4.1.1/10]
  return (wrap, ← keyMaterial secret wrapId.algorithm ukm wrap.keySize)

/-- The public key of who writes, in an agreement. Its parameters are those of the reader's key where it has none: "The originatorKey algorithm field MUST contain the dh-public-number object identifier with absent parameters" (RFC 3370, 4.1.1). -/
def originatorKey (originator : Originator) (reader : PublicKey) (certificates : List Pkix.Certificate) (prepare : Preparation) : Result PublicKey := match originator with
  -- [RFC 5652: 6.2.2/23]
  | .key own => do
    if own.algorithm.algorithm = dhPublicNumber && own.algorithm.parameters.isNone then
      -- [RFC 5652: 6.2.2/32]
      let .dh parameters _ := reader | throw ⟨"RFC 3370, 4.1.1", "the reader's key is for another agreement"⟩
      -- [RFC 5652: 6.2.2/21]
      return .dh parameters (← natural (← insideOfKey own.key "DHPublicKey" "RFC 3370, 4.1.1"))
    (publicKeyOf own).getD (lacks "key" own.algorithm.algorithm)
  -- [RFC 5652: 6.2.2/17, 18, 23]
  | .identified own => match certificates.find? (own.isOf · prepare) with
    | none => throw ⟨"RFC 5652, 6.2.2", "nobody has the certificate of who wrote the message"⟩
    | some certificate => keyOf certificate certificates prepare

/-- What comes of looking for the key of a message: the keys that open one of its entries for a reader, and what stands in the way of the others. -/
structure Found where
  keys : List ByteArray := []
  faults : List Fault := []

/-- The keys that a reader gets from one entry. Nothing comes of an entry for somebody else, which is no fault; an algorithm that isn't here is one, and so is a key that should open an entry and doesn't. -/
def Reader.open (own : Reader) (one : Recipient) (certificates : List Pkix.Certificate) : List (Result ByteArray) :=
  -- [RFC 5652: 6.2.2/37]
  let mine (identifier : Identifier) (use : KeyUse) : List (Pkix.Certificate × PrivateKey) := own.keys.filter fun (certificate, _) => identifier.isOf certificate own.prepare && (!own.checksUse || mayBeFor use certificate)
  let wrong : Fault := ⟨"RFC 5652, 6.4", "the key doesn't open what is for it"⟩
  let unwrapped (wrap : KeyWrap) (kek key : ByteArray) : Result ByteArray := match wrap.unwrap kek key with
    | some key => .ok key
    | none => .error wrong
  match one with
  -- [RFC 5652: 6.2/7; 6.2.1/9]
  | .transport _ recipient algorithm key => (mine recipient .keyEncipherment).map fun (_, secret) => do
    -- [RFC 5652: 6.2.1/12, 19]
    let some key := (← transportOf algorithm).decrypt secret key | throw wrong
    return key
  -- [RFC 5652: 6.2/7; 6.2.2/30, 33]
  | .agreement _ originator ukm algorithm keys => keys.flatMap fun (recipient, _, key) => (mine recipient .keyAgreement).map fun (certificate, secret) => do
    let theirs ← originatorKey originator (← keyOf certificate certificates own.prepare) (certificates ++ own.others) own.prepare
    let (wrap, kek) ← agreedKey secret theirs algorithm ukm
    -- [RFC 5652: 6.2.2/34]
    unwrapped wrap kek key
  -- [RFC 5652: 6.2/7; 6.2.3/8, 9, 13, 15]
  | .symmetric _ identifier _ algorithm key => (own.symmetric.filter (·.1 = identifier)).map fun (_, kek) => do unwrapped (← keyWrapOf algorithm) kek key
  -- [RFC 5652: 6.2/8]
  | .password _ derivation algorithm key => own.passwords.map fun password => do
    -- [RFC 5652: 6.2.4/11; RFC 3211: 1.2.1/10]
    let wrap ← keyWrapOf algorithm
    let kek ← match derivation with
      -- [RFC 5652: 6.2.4/10; RFC 3211: 1.2.1/9]
      | none => pure password
      -- [RFC 5652: 6.2.4/9; RFC 3211: 1.2.1/8; 2.1/1]
      | some derivation => (← derivationOf derivation).derive password wrap.keySize
    unwrapped wrap kek key
  -- [RFC 5652: 6.2/9]
  | .other type _ => [lacks "kind of recipient" type]
  | .unknown => [throw ⟨"RFC 5652, 6.2", "nobody knows what this recipient is"⟩]

/-- All keys that a reader gets from the entries of a message. -/
def Reader.keysOf (own : Reader) (recipients : List Recipient) (originator : Option Material) : Result Found := do
  let certificates ← match originator with
    | none => pure []
    | some own => own.x509
  let all := recipients.flatMap (own.open · certificates)
  return { keys := all.filterMap (·.toOption), faults := all.filterMap fun | .error why => some why | .ok _ => none }

/-! ## Encrypted contents -/

/-- What an encrypted content is under a key (RFC 5652, 6.3). -/
def Encrypted.decrypt (own : Encrypted) (key : ByteArray) (content : Option ByteArray := none) : Result ByteArray := do
  let some encrypted := own.content.or content | throw ⟨"RFC 5652, 6.1", "the encrypted content isn't in the message"⟩
  -- [RFC 3565: 3/8]
  let some plain := (← contentCipherOf own.algorithm).decrypt key encrypted | throw ⟨"RFC 5652, 6.3", "the content doesn't decrypt"⟩
  return plain

/-- What comes of an envelope for somebody who reads it: the content, or why there is none. -/
inductive Opened where
  | content (type : List Nat) (own : ByteArray)
  /-- No entry of the message is for the reader, or none that is opens with the reader's key. -/
  | notForReader
  /-- An algorithm isn't here, with its name, or something else in the message is wrong. -/
  | fault (why : Fault)

/-- The content of an envelope (RFC 5652, 6): "A recipient opens the digital envelope by decrypting one of the encrypted content-encryption keys and then decrypting the encrypted content with the recovered content-encryption key." The entries are tried in their order, for a key that opens one of them can still
be wrong: decryption with PKCS #1's padding gives something for some wrong keys. -/
def EnvelopedData.open (own : EnvelopedData) (reader : Reader) (content : Option ByteArray := none) : Opened :=
  if let some fault := misplacedIn .unprotected (own.unprotectedAttributes.getD []) then .fault fault
  else match reader.keysOf own.recipients own.originator, contentCipherOf own.encrypted.algorithm with
  | .error why, _ | _, .error why => .fault why
  | .ok found, .ok cipher =>
    match (found.keys.filter fun key => cipher.takes key.size).findSome? fun key => (own.encrypted.decrypt key content).toOption with
    | some plain => .content own.encrypted.type plain
    | none =>
      -- A name that isn't here says more than that nothing opened.
      match found.faults.find? (·.rule = "spec 063 FR18") with
      | some why => .fault why
      | none => if (own.encrypted.content.or content).isNone then .fault ⟨"RFC 5652, 6.1", "the encrypted content isn't in the message"⟩ else .notForReader

/-- An envelope of CMS from its octets, and what it says to a reader who has certificates with their keys: what the public-key security handlers of PDF ask for (ISO 32000-2, 7.6.5.3). -/
def openEnvelope (own : ByteArray) (reader : Reader) : Opened := match Message.read own with
  | .ok (.enveloped own) => own.open reader
  | .ok _ => .fault ⟨"RFC 5652, 6.1", "the message is no envelope"⟩
  | .error why => .fault why

/-- Encrypted data under a key that both sides have (RFC 5652, 8). -/
def EncryptedData.decrypt (own : EncryptedData) (key : ByteArray) (content : Option ByteArray := none) : Result ByteArray := do
  checkUnprotected own.unprotectedAttributes
  own.encrypted.decrypt key content

/-! ## Making them -/

/-- For whom a message is, with what is drawn for it. -/
inductive To where
  /-- "[T]he content-encryption key is encrypted in the recipient's public key" (RFC 5652, 6). -/
  | transport (recipient : Identifier) (key : PublicKey) (by_ : Transport) (random : ByteArray)
  /-- "[T]he recipient's public key and the sender's private key are used to generate a pairwise symmetric key": with a key that is made for this message and stands in it, or one of a certificate, by which the two algorithms differ (RFC 5652, 6; RFC 3370, 4.1.1 and 4.1.2). -/
  | agreement (sender : PrivateKey) (certificate : Option Identifier) (ukm : Option ByteArray) (wrap : KeyWrap) (readers : List (Identifier × PublicKey × ByteArray))
  | symmetric (identifier kek : ByteArray) (wrap : KeyWrap) (random : ByteArray)
  /-- A password with the parameters of PBKDF2 or scrypt, or a key without them (RFC 3211, 1.2.1), and the wrap: that of RFC 3211, 2.3, or one of AES (RFC 3565, 2.5). -/
  | password (password : ByteArray) (derivation : Option Derivation) (wrap : KeyWrap) (random : ByteArray)

/-- "For each recipient, the encrypted content-encryption key and other recipient-specific information are collected into a RecipientInfo value" (RFC 5652, 6), with the version that it has to have (6.2.1 to 6.2.4). -/
def To.recipient (own : To) (key : ByteArray) : Result Recipient := do
  let fails {α : Type} : Result α := throw ⟨"RFC 5652, 6.4", "the key isn't one that this way can encrypt"⟩
  -- [RFC 5652: 9/9]
  match own with
  | .transport recipient to by_ random =>
    -- [RFC 5652: 6/9, 11; 6.2.1/10, 12, 21; 6.4/1]
    let some encrypted := by_.encrypt to key random | fails
    -- [RFC 5652: 6.2.1/7 to 9, 18, 19, 21]
    return .transport (match recipient with | .issuerAndSerial .. => 0 | .subjectKey _ => 2) recipient (← by_.identifier) encrypted
  | .agreement sender certificate ukm wrap readers =>
    -- [RFC 3370: 4.1.1/12; 4.1.2/11; RFC 3565: 2.3/8]
    let id := if certificate.isSome then idStaticStatic else idEphemeralStatic
    -- [RFC 3370: 4.1.1/13; 4.1.2/12]
    let algorithm : AlgorithmIdentifier := { algorithm := id, parameters := some (← writeAlgorithm (← wrap.identifier)) }
    let originator ← match certificate, sender.publicKey? with
      -- [RFC 3370: 4.1.2/4]
      | some own, _ => pure (.identified own)
      -- "The originatorKey algorithm field MUST contain the dh-public-number object identifier with absent parameters" (RFC 3370, 4.1.1).
      -- [RFC 3370: 4.1.1/4, 6; RFC 3565: 2.3/4, 6]
      | none, some (.dh _ y) => do pure (.key { algorithm := { algorithm := dhPublicNumber }, key := bitsOfOctets (← writeAs algorithmModules.get "PKIX1Algorithms88" "DHPublicKey" (number y)) })
      | none, _ => throw ⟨"RFC 3370, 4.1.1", "the sender's key is for another agreement"⟩
    let keys ← readers.mapM fun (reader, theirs, random) => do
      -- [RFC 5652: 6/12; 6.2.2/15]
      let (wrap, kek) ← agreedKey sender theirs algorithm ukm
      -- [RFC 5652: 6/9, 12; 6.2.2/16, 34, 36; 6.4/1; RFC 3370: 4.1.1/22; 4.1.2/21]
      let some wrapped := wrap.wrap kek key random | fails
      -- [RFC 5652: 6.2.2/36; RFC 3370: 4.1.1/19, 20; 4.1.2/18, 19]
      return (reader, ({} : KeyHint), wrapped)
    -- [RFC 3370: 4.1.1/3; 4.1.2/3; RFC 3565: 2.3/2, 3, 7]
    return .agreement 3 originator ukm algorithm keys
  | .symmetric identifier kek wrap random =>
    -- [RFC 5652: 6/9, 13; 6.2.3/11; 6.4/1; RFC 3565: 2.4/8]
    let some wrapped := wrap.wrap kek key random | fails
    -- [RFC 5652: 6.2.3/9, 11; RFC 3565: 2.4/2, 5]
    return .symmetric 4 identifier {} (← wrap.identifier) wrapped
  | .password own derivation wrap random =>
    let kek ← match derivation with
      -- [RFC 5652: 6.2.4/10; RFC 3211: 1.2.1/9]
      | none => pure own
      -- [RFC 5652: 6/14; 6.2.4/9; RFC 3211: 1.2.1/8]
      | some derivation => derivation.derive own wrap.keySize
    -- [RFC 5652: 6/9, 14; 6.2.4/12; 6.4/1; RFC 3211: 1.2.1/11; RFC 3565: 2.5/5]
    let some wrapped := wrap.wrap kek key random | fails
    -- [RFC 5652: 6.2.4/11, 12; RFC 3211: 1.2.1/10, 11; RFC 3565: 2.5/2, 3]
    return .password 0 (← derivation.mapM (·.identifier)) (← wrap.identifier) wrapped

/-- What an envelope whose content is under AES asks besides of the way to a reader, for a key of so many octets (RFC 3565): a key that both sides agree on is the ephemeral one, "The EnvelopedData keyEncrytionAlgorithm MUST be the id-alg-ESDH algorithm identifier" (2.3); one that was handed out wraps by AES, whose identifiers alone stand there (2.4); and "the KEK MUST be of equal or greater
length than the CEK" (2.3.2). Of a password's wrap 2.5 says the same as 2.4, and RFC 3211, 2.2 something else, so that whoever asks says which (`docs/open-points.md`). Who reads a message takes what is there. -/
def To.checkForAes (own : To) (keySize : Nat) : Result Unit := do
  let isLongEnough : KeyWrap → Bool
    -- [RFC 3565: 2.3.2/9 to 11]
    | .of .aes size _ => keySize ≤ size
    | _ => true
  let wrap ← match own with
    | .transport .. => return
    -- [RFC 3565: 2.3/4, 8]
    | .agreement _ certificate _ wrap _ => if certificate.isSome then throw ⟨"RFC 3565, 2.3", "a key of AES is agreed on by the ephemeral way"⟩ else pure wrap
    -- [RFC 3565: 2.4/6]
    | .symmetric _ _ wrap _ => if wrap matches .of .aes .. then pure wrap else throw ⟨"RFC 3565, 2.4", "a key that was handed out wraps one of AES by AES"⟩
    -- [RFC 3565: 2.5/3]
    | .password _ _ wrap _ => pure wrap
  -- [RFC 3565: 2.3.2/11]
  if !isLongEnough wrap then throw ⟨"RFC 3565, 2.3.2", "the key that wraps another one is shorter than that one"⟩

/-- An envelope for some readers (RFC 5652, 6), with a key that somebody has drawn: "[t]he same content-encryption algorithm and content-encryption key are used for all recipients" (6.1). [RFC 5652: 6/7; 6.3/1] -/
def EnvelopedData.make (content key : ByteArray) (cipher : ContentCipher) (to : List To) (type : List Nat := idData) (originator : Option Material := none) (unprotectedAttributes : Option (List Attribute) := none) : Result EnvelopedData := do
  if to.isEmpty then throw ⟨"RFC 5652, 6.1", "an envelope is for somebody"⟩
  checkUnprotected unprotectedAttributes
  if let .of (.of128 .aes size) _ := cipher then to.forM (·.checkForAes size)
  let key := withParity cipher key
  -- [RFC 5652: 6/18; 6.1/35; RFC 3565: 4.1/9]
  let some encrypted := cipher.encrypt key content | throw ⟨"RFC 5652, 6.3", "the cipher has no such key"⟩
  -- [RFC 5652: 6/21; 6.1/35; 6.3/4; RFC 3565: 2/3; 4.1/8]
  let own : EnvelopedData := { version := 0, originator, recipients := ← to.mapM (·.recipient key), encrypted := { type, algorithm := ← cipher.identifier, content := some encrypted }, unprotectedAttributes }
  -- [RFC 5652: 6.1/13; RFC 3565: 2/3]
  return { own with version := own.versionFor }

/-- Encrypted data under a key that both sides have (RFC 5652, 8). -/
def EncryptedData.make (content key : ByteArray) (cipher : ContentCipher) (type : List Nat := idData) (unprotectedAttributes : Option (List Attribute) := none) : Result EncryptedData := do
  checkUnprotected unprotectedAttributes
  -- [RFC 3565: 4.1/9]
  let some encrypted := cipher.encrypt key content | throw ⟨"RFC 5652, 6.3", "the cipher has no such key"⟩
  -- [RFC 3565: 3/3; 4.1/8]
  let own : EncryptedData := { version := 0, encrypted := { type, algorithm := ← cipher.identifier, content := some encrypted }, unprotectedAttributes }
  -- [RFC 3565: 3/3, 6]
  return { own with version := own.versionFor }

/-! ## Authenticated data -/

/-- What the code of authenticated data is over: the content, or its attributes, among which its type and its digest then are (RFC 5652, 9.1 and 9.2). "If the digestAlgorithm field is present, then the authAttrs field MUST also be present", and the other way round, and the attributes "MUST be present if the content type of
the EncapsulatedContentInfo value being authenticated is not id-data" (9.1). A copy of both algorithms among them has to be the same (RFC 6211, 3.2). [RFC 6211: 3.2/1, 3, 4, 6, 7] -/
def AuthenticatedData.macOctets (own : AuthenticatedData) (content : ByteArray) : Result ByteArray := do
  if let some fault := (misplacedIn .unauthenticated (own.unauthenticatedAttributes.getD [])).orElse fun _ => misplacedIn .authenticated (own.authenticatedAttributes.getD []) then throw fault
  match own.authenticatedAttributes, own.digestAlgorithm with
  -- [RFC 5652: 9.2/1 to 3]
  | none, none => if own.content.type = idData then return content else throw ⟨"RFC 5652, 9.1", "a content that is no plain data needs authenticated attributes"⟩
  | some all, some digest =>
    -- [RFC 5652: 9.1/30, 31; 9.2/5; 11.1/2]
    let some type ← contentTypeIn all | throw ⟨"RFC 5652, 9.1", "the content type isn't among the attributes"⟩
    -- [RFC 5652: 9.1/31; 9.3/8; 11.1/3]
    if type ≠ own.content.type then throw ⟨"RFC 5652, 11.1", "the content type is another one than the message's"⟩
    -- [RFC 5652: 9.1/30, 33; 9.2/5; 11.2/5]
    let some signed ← digestIn all | throw ⟨"RFC 5652, 9.1", "the digest isn't among the attributes"⟩
    -- [RFC 5652: 9.1/33; 9.2/9 to 12; 11.2/1, 3]
    if signed ≠ (← messageDigestOf digest).hash.digest content then throw ⟨"RFC 5652, 9.3", "the content has another digest"⟩
    let _ ← signingTimeIn all
    checkProtection all { digest, mac := some own.macAlgorithm }
    -- [RFC 5652: 9.2/1, 5; erratum 6250]
    attributesEncoded all
  -- [RFC 5652: 9.1/27]
  | _, _ => throw ⟨"RFC 5652, 9.1", "a hash function and attributes are there together or not at all"⟩

/-- The content, where its code is right under this key: "the content message digest value calculated by the recipient MUST be the same as the message digest value included in the authAttrs message-digest attribute", and the code the one that the message has (RFC 5652, 9.3). -/
def AuthenticatedData.verify (own : AuthenticatedData) (key : ByteArray) (content : Option ByteArray := none) : Result ByteArray := do
  let some content := own.content.content.or content | throw ⟨"RFC 5652, 5.2", "the content isn't in the message"⟩
  -- [RFC 5652: 9.2/16; 9.3/1 to 6]
  if hmac (← macOf own.macAlgorithm) key (← own.macOctets content) ≠ own.mac then throw ⟨"RFC 5652, 9.3", "the code is wrong"⟩
  return content

/-- The content for a reader, whose key comes as that of an envelope does (RFC 5652, 9). -/
def AuthenticatedData.open (own : AuthenticatedData) (reader : Reader) (content : Option ByteArray := none) : Opened := match reader.keysOf own.recipients own.originator with
  | .error why => .fault why
  | .ok found => match found.keys.map fun key => own.verify key content with
    | [] => match found.faults.find? (·.rule = "spec 063 FR18") with
      | some why => .fault why
      | none => .notForReader
    | first :: more => match (first :: more).findSome? (·.toOption), first with
      | some plain, _ => .content own.content.type plain
      | none, .error why => .fault why
      | none, .ok _ => .notForReader

/-- Authenticated data for some readers (RFC 5652, 9), with a key that somebody has drawn, and with attributes where a hash function is named. [RFC 5652: 9/6] -/
def AuthenticatedData.make (content key : ByteArray) (macAlgorithm : AlgorithmIdentifier) (to : List To) (attributes : Option (AlgorithmIdentifier × List Attribute) := none) (type : List Nat := idData) (originator : Option Material := none) : Result AuthenticatedData := do
  if to.isEmpty then throw ⟨"RFC 5652, 9.1", "the message is for somebody"⟩
  -- [RFC 5652: 9/14]
  let authenticatedAttributes ← attributes.mapM fun (digest, all) => do withRequired all (some type) ((← digestToWrite digest).hash.digest content)
  -- [RFC 5652: 9/8, 11]
  let own : AuthenticatedData := { version := 0, originator, recipients := ← to.mapM (·.recipient key), macAlgorithm, digestAlgorithm := attributes.map (·.1), content := { type, content := some content }, authenticatedAttributes, mac := .empty }
  -- [RFC 5652: 9/13, 14; 9.1/10; 9.2/19]
  return { own with version := own.versionFor, mac := hmac (← macOf macAlgorithm) key (← own.macOctets content) }

end Crypto.Cms
