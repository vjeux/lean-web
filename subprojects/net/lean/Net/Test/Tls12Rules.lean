import Crypto.Curve.Gen.Groups
import Compression.Bytes
import Net.Gen.Registries.Tls12
import Net.Gen.Tls.Examples12
import Net.Test.OpenSslMessages
import Net.Tls.Versions
import Net.Tls.Name

/-!
# Rules of TLS 1.2 one by one

The pseudorandom function, the keys of records and the records themselves, what a server may say in a handshake, sessions, and
other handshakes on the same connection: cases on both sides of each limit. The server here is as small as a test needs it: it
has the client's own functions for keys and records, which `cargo xtask differential net/openssl` holds to OpenSSL's.
-/

namespace Net.Test.Tls12Rules

open Compression (hex)
open Crypto
open Net.Tls12
open Net.Tls13 (Failure Offer Subject RawRecord extension? parseAs)

/-! ## The pseudorandom function and the suites -/

/-- An extension. -/
def ext (type : Tls.ExtensionType) (data : Bytes := .empty) : Tls.Extension :=
  { extension_type := type, extension_data := data }

/-- Bytes in groups of digits. -/
def bytesOf (digits : String) : Bytes := (Compression.hex? digits).getD .empty

/-- spec 069 FR10: the PRF with SHA-256 (RFC 5246, 5), by the values that NIST publishes for a master secret and for keys, which
OpenSSL has among its tests; and one with SHA-384, of a connection of the pinned OpenSSL. A shorter one is the beginning of a
longer one, and each label gives another one. -/
def pseudorandom_functions : Bool :=
  let preMaster := hex "f8938ecc 9edebc50 30c0c6a4 41e213cd 24e6f770 a50dda07 876f8d55 da062bca db386b41 1fd4fe43 13a604fc
    e6c17fbc"
  let client := hex "36c129d0 1a320089 4b9179fa ac589d98 35d58775 f9b5ea35 87cb8fd0 364cae8c"
  let server := hex "f6c9575e d7ddd73e 1f7d16ec a1154158 12a43c2b 747daaaa e043abfb 50053fce"
  let master := hex "202c88c0 0f84a17a 20027079 60478746 11764555 39e705be 73089060 2c289a50 01e34eeb 3a043e5d 52a65e66
    125188bf"
  let seed := hex "ae6c806f 8ad4d807 84549dff 28a4b58f d837681a 51d928c3 e30ee5ff 14f39868
    62e1fd91 f23f558a 605f2847 8c58cf72 637b8978 4d959df7 e946d3f0 7bd1b616"
  let block := hex "d0613988 9fffac1e 3a71865f 504aa5d0 d2a2e895 06c6f227 9b670c3e 1b74f531 016a2530 c51a3a0f 7e1d6590
    d0f0566b 2f387f8d 11fd4f73 1cdd572d 2eae927f 6f2f8141 0b25e696 0be68985 add6c384 45ad9f8c 64bf8068 bf9a6679 485d966f
    1ad6f68b 43495b10 a683755e a2b858d7 0ccac7ec 8b053c6b d41ca299 d4e51928"
  masterSecret .sha256 preMaster client server == master &&
    prf .sha256 master "key expansion" seed 128 == block && prf .sha256 master "key expansion" seed 33 == block.extract 0 33 &&
    prf .sha256 master "key expansion" seed 0 == .empty && prf .sha256 master "key expansio" seed 128 != block &&
    (prf .sha384 master "key expansion" seed 100).size == 100 &&
    prf .sha384 master "key expansion" seed 48 != block.extract 0 48 &&
  -- The master secret of RFC 7627 has the hash of the messages in the place of the random values (4).
  extendedMasterSecret .sha256 preMaster (client ++ server) == prf .sha256 preMaster "extended master secret" (client ++ server)
    48 && extendedMasterSecret .sha256 preMaster (client ++ server) != master &&
  -- An exporter without a context is not the one with an empty context (RFC 5705, 4).
  exporter .sha256 master client server "EXPORTER-a" none 20 ==
      some (prf .sha256 master "EXPORTER-a" (client ++ server) 20) &&
    exporter .sha256 master client server "EXPORTER-a" (some .empty) 20 ==
      some (prf .sha256 master "EXPORTER-a" (client ++ server ++ hex "0000") 20) &&
    exporter .sha256 master client server "EXPORTER-a" (some (hex "07")) 20 ==
      some (prf .sha256 master "EXPORTER-a" (client ++ server ++ hex "0001 07") 20) &&
    (exporter .sha256 master client server "EXPORTER-a" (some ⟨Array.replicate 65536 0⟩) 20).isNone

#guard pseudorandom_functions

/-- spec 069 FR10: the suites by their names: those of RFC 5246, C have the key exchange, the cipher and the MAC that its table
says, with the sizes that its other tables say, and all that are not here are of another exchange or cipher. -/
def suites_by_their_names : Bool :=
  let isHere (exchange cipher : String) : Bool :=
    ["RSA", "DHE_RSA"].contains exchange && ["AES_128_CBC", "AES_256_CBC"].contains cipher
  let sizes (cipher mac : String) : Option (Nat × Nat × Nat) := do
    let (_, key, _, block) ← Registry.ciphersOfSuites.lookup cipher
    let (_, _, size) ← Registry.macsOfSuites.lookup mac
    return (size, key, ← block)
  Registry.suites.length == 37 && Registry.suites.all fun (name, exchange, cipher, mac) =>
    match Suite.named name with
    | none => !isHere exchange cipher
    | some own => isHere exchange cipher &&
      some (own.protection.macKeySize, own.keySize, blockSize) == sizes cipher mac &&
      own.hash.digest .empty == Hash.sha256.digest .empty &&
      own.exchange == (if exchange == "RSA" then .rsa else .dhe_rsa) && own.signature == .rsa &&
      own.protection.fixedSize == 0 &&
      (match own.protection with
        | .block _ hash => hash.digest .empty == (if mac == "SHA" then Hash.sha1 else .sha256).digest .empty
        | .aead .. => false)

#guard suites_by_their_names

/-- spec 069 FR10: suites of other texts, each with its exchange, the key of the server, the hash of its PRF, and its sizes (RFC
5288, 3; RFC 5289, 3; RFC 7905, 2; RFC 8422, 6), and names that are of no suite. -/
def suites_of_other_texts : Bool :=
  let short (name : String) := (Suite.named name).map fun own =>
    (nameOf own.exchange, own.signature == .ecdsa, own.hash.outputSize, own.keySize, own.protection.fixedSize,
      own.protection.macKeySize)
  short "TLS_ECDHE_ECDSA_WITH_AES_128_GCM_SHA256" == some ("ec_diffie_hellman", true, 32, 16, 4, 0) &&
    short "TLS_ECDHE_RSA_WITH_AES_256_GCM_SHA384" == some ("ec_diffie_hellman", false, 48, 32, 4, 0) &&
    short "TLS_DHE_RSA_WITH_CHACHA20_POLY1305_SHA256" == some ("dhe_rsa", false, 32, 32, 12, 0) &&
    short "TLS_ECDHE_RSA_WITH_AES_256_CBC_SHA384" == some ("ec_diffie_hellman", false, 48, 32, 0, 48) &&
    short "TLS_ECDHE_ECDSA_WITH_AES_128_CBC_SHA" == some ("ec_diffie_hellman", true, 32, 16, 0, 20) &&
    short "TLS_RSA_WITH_AES_256_GCM_SHA384" == some ("rsa", false, 48, 32, 4, 0) &&
  ["TLS_AES_128_GCM_SHA256", "TLS_RSA_WITH_RC4_128_SHA", "TLS_ECDHE_RSA_WITH_3DES_EDE_CBC_SHA",
    "TLS_DH_anon_WITH_AES_128_CBC_SHA",
    "TLS_PSK_WITH_AES_128_GCM_SHA256", "TLS_ECDHE_ECDSA_WITH_AES_128_CCM", "TLS_EMPTY_RENEGOTIATION_INFO_SCSV", "",
    "TLS_RSA_WITH_AES_128_CBC", "RSA_WITH_AES_128_CBC_SHA"].all fun name => (Suite.named name).isNone
where
  nameOf : Tls.KeyExchangeAlgorithm → String
    | .rsa => "rsa"
    | .dhe_rsa => "dhe_rsa"
    | .ec_diffie_hellman => "ec_diffie_hellman"
    | _ => "other"

#guard suites_of_other_texts

/-- The suite with this name, which is here. -/
def suite! (name : String) : Suite := (Suite.named name).getD
  { exchange := .rsa, signature := .rsa, hash := .md5, keySize := 0, protection := .aead (fun _ => none) 0 0 }

/-- A master secret, and the random values of both sides. -/
def master : Bytes := ⟨Array.replicate 48 11⟩
def clientRandom : Bytes := ⟨Array.replicate 32 5⟩
def serverRandom : Bytes := ⟨Array.replicate 32 6⟩

/-- spec 069 FR10: how the key block is cut: the keys of the MACs, those of the ciphers, and the parts of nonces, each time
first the client's (RFC 5246, 6.3). -/
def keys_from_the_block : Bool :=
  let block (hash : Hash) (size : Nat) := prf hash master "key expansion" (serverRandom ++ clientRandom) size
  let of (name : String) : List Nat × Bytes × Bytes :=
    let own := suite! name
    let (ours, theirs) := own.keys master clientRandom serverRandom
    ([ours.mac.size, ours.key.size, ours.iv.size, theirs.mac.size, theirs.key.size, theirs.iv.size],
      ours.mac ++ theirs.mac ++ ours.key ++ theirs.key ++ ours.iv ++ theirs.iv, own.hash.digest .empty)
  of "TLS_RSA_WITH_AES_256_CBC_SHA256" == ([32, 32, 0, 32, 32, 0], block .sha256 128, Hash.sha256.digest .empty) &&
    of "TLS_RSA_WITH_AES_128_CBC_SHA" == ([20, 16, 0, 20, 16, 0], block .sha256 72, Hash.sha256.digest .empty) &&
    of "TLS_RSA_WITH_AES_256_GCM_SHA384" == ([0, 32, 4, 0, 32, 4], block .sha384 72, Hash.sha384.digest .empty) &&
    of "TLS_ECDHE_RSA_WITH_CHACHA20_POLY1305_SHA256" == ([0, 32, 12, 0, 32, 12], block .sha256 88, Hash.sha256.digest .empty)

#guard keys_from_the_block

/-! ## Records -/

/-- How a client writes under a suite. -/
def writing (name : String) (sequence : Nat := 0) : Direction :=
  { suite := suite! name, keys := ((suite! name).keys master clientRandom serverRandom).1, sequence }

/-- So many bytes that are not all the same. -/
def body (n : Nat) : Bytes := ⟨(Array.range n).map fun i => (i * 7 + 3).toUInt8⟩

/-- The record that some bytes are. -/
def recordOf (bytes : Bytes) : Option RawRecord := do
  let (record, size) ← readRecord true (fun _ => true) bytes
  guard (size = bytes.size)
  record.toOption

/-- One suite for each way of protection and each hash. -/
def ways : List String :=
  ["TLS_ECDHE_RSA_WITH_AES_128_GCM_SHA256", "TLS_ECDHE_RSA_WITH_AES_256_GCM_SHA384",
    "TLS_ECDHE_RSA_WITH_CHACHA20_POLY1305_SHA256", "TLS_RSA_WITH_AES_128_CBC_SHA", "TLS_RSA_WITH_AES_256_CBC_SHA256",
    "TLS_ECDHE_RSA_WITH_AES_256_CBC_SHA384"]

/-- spec 069 FR10: a record of every way of protection opens to what was put in, with the next number behind it; and not with
another number, type or version, nor with a bit of it changed at any place (RFC 5246, 6.2.3). -/
def records_come_back : Bool :=
  ways.all fun name => (do
    let own := writing name 3
    let iv := body 16
    let (after, bytes) ← own.seal .application_data (body 50) iv
    let record ← recordOf bytes
    let opens (own : Direction) (record : RawRecord) : Option (Nat × Bytes) :=
      (own.unseal record).toOption.map fun (own, content) => (own.sequence, content)
    let isRefused (own : Direction) (record : RawRecord) : Bool :=
      match own.unseal record with | .error why => why == .bad_record_mac | .ok _ => false
    return after.sequence == 4 && opens own record == some (4, body 50) && isRefused { own with sequence := 4 } record &&
      isRefused own { record with type := .alert } && isRefused own { record with version := 0x0302 } &&
      isRefused own { record with body := record.body.extract 0 (record.body.size - 1) } &&
      isRefused own { record with body := .empty } && isRefused own { record with body := body 16 } &&
      (List.range record.body.size).all fun i =>
        isRefused own { record with body := record.body.set! i ((record.body[i]?.getD 0) ^^^ 0x10) }) == some true

#guard records_come_back

/-- spec 069 FR10: what stands in a record: the explicit part of the nonce is its number, in GCM (RFC 5288, 3), and with
ChaCha20 there is none (RFC 7905, 2); in CBC mode the initialization vector is in front, and the padding is the fewest bytes, or
more (RFC 5246, 6.2.3.2). -/
def what_stands_in_a_record : Bool :=
  let sealed (name : String) (size : Nat) (sequence more : Nat := 0) : Option Bytes :=
    ((writing name sequence).seal .application_data (body size) (body 16) more).map (·.2)
  (sealed "TLS_RSA_WITH_AES_128_GCM_SHA256" 10 258).map (fun own => (own.extract 0 13, own.size)) ==
      some (hex "17 0303 0022 0000 0000 0000 0102", 5 + 8 + 10 + 16) &&
    (sealed "TLS_ECDHE_RSA_WITH_CHACHA20_POLY1305_SHA256" 10 258).map (·.size) == some (5 + 10 + 16) &&
  -- 11 bytes and a MAC of 20 leave one byte for the length of the padding; 12 leave none, so that 16 more bytes come.
  (sealed "TLS_RSA_WITH_AES_128_CBC_SHA" 11).map (fun own => (own.extract 5 21, own.size)) == some (body 16, 5 + 16 + 32) &&
    (sealed "TLS_RSA_WITH_AES_128_CBC_SHA" 12).map (·.size) == some (5 + 16 + 48) &&
    (sealed "TLS_RSA_WITH_AES_128_CBC_SHA" 11 0 1).map (·.size) == some (5 + 16 + 48) &&
    (sealed "TLS_RSA_WITH_AES_128_CBC_SHA" 11 0 100).map (·.size) == some (5 + 16 + 32 + 240) &&
  paddingFor 31 0 == 0 && paddingFor 32 0 == 15 && paddingFor 31 1 == 16 && paddingFor 31 100 == 240 &&
    paddingFor 32 100 == 255 &&
  ((writing "TLS_RSA_WITH_AES_128_CBC_SHA").seal .application_data (body 11) (body 15)).isNone

#guard what_stands_in_a_record

/-- spec 069 FR10: padding (RFC 5246, 6.2.3.2): every length up to 255 opens, and one with a wrong byte, or one that says more
than there is, is a wrong MAC. -/
def paddings : Bool :=
  let own := writing "TLS_RSA_WITH_AES_128_CBC_SHA"
  -- A record with this padding behind the content and its MAC.
  let record (padding : Bytes) (size : Nat := 11) : Option RawRecord := do
    let mac := own.mac .sha1 .application_data number (body size)
    let encrypted ← Cbc.encrypt (← Aes.withKey own.keys.key) (Block.read (body 16) 0) (body size ++ mac ++ padding)
    return { type := .application_data, version := number, body := body 16 ++ encrypted }
  let opens (padding : Bytes) (size : Nat := 11) : Bool :=
    (record padding size).any fun one => match own.unseal one with
      | .ok (_, content) => content == body size
      | .error _ => false
  (List.range 16).all (fun i => opens ⟨Array.replicate (16 * i + 1) (16 * i).toUInt8⟩) &&
    opens ⟨Array.replicate 256 255⟩ 12 &&
    !opens (⟨Array.replicate 16 16⟩ ++ hex "0f") && !opens (hex "0f" ++ ⟨Array.replicate 16 16⟩) && !opens (hex "01") &&
    !opens (hex "ff") && !opens (⟨Array.replicate 8 16⟩ ++ hex "11" ++ ⟨Array.replicate 8 16⟩)

#guard paddings

/-- spec 069 FR10: how long a record may be: 2^14 bytes without protection, and 2,048 more with it (RFC 5246, 6.2.1 and 6.2.3);
2^14 bytes of content, or as many as the extensions say (RFC 8449, 4); its version, where a stack looks at it; the last number
of a direction (RFC 5246, 6.1); and an empty one only with application data (RFC 5246, 6.2.1). -/
def limits_of_records : Bool :=
  let read (isProtected : Bool) (bytes : Bytes) (takes : Nat → Bool := fun _ => true) : Option Nat :=
    (readRecord isProtected takes bytes).map fun
      | (.ok own, _) => own.body.size
      | (.error why, _) => 100000 + why.value
  let zeros (n : Nat) : Bytes := ⟨Array.replicate n 0⟩
  read false (hex "1603 03 4000" ++ zeros 16384) == some 16384 && read false (hex "1603 03 4001") == some 100022 &&
    read true (hex "1703 03 4800" ++ zeros 18432) == some 18432 && read true (hex "1703 03 4801") == some 100022 &&
    read false (hex "1603 03 0002 01") == none && read false (hex "1603 03 00") == none &&
    read false (hex "1603 01 0001 01") (· = number) == some 100070 &&
    read false (hex "1603 03 0001 01") (· = number) == some 1 &&
  (let own := writing "TLS_RSA_WITH_AES_128_GCM_SHA256"
   let isWritten (own : Direction) (type : Tls.ContentType) (size : Nat) : Bool := (own.seal type (zeros size) .empty).isSome
   isWritten own .application_data 16384 && !isWritten own .application_data 16385 && isWritten own .application_data 0 &&
     !isWritten own .handshake 0 && !isWritten own .alert 0 && isWritten { own with sequence := 2 ^ 64 - 1 } .alert 2 &&
     !isWritten { own with sequence := 2 ^ 64 } .alert 2 &&
     -- 2^24.5 records under a key of AES-GCM (RFC 9325, 4.4), and as many as there are numbers under others.
     !{ own with sequence := 23726565 }.isSpent && { own with sequence := 23726566 }.isSpent &&
     !(writing "TLS_RSA_WITH_AES_128_CBC_SHA" (2 ^ 64 - 2)).isSpent &&
     (writing "TLS_RSA_WITH_AES_128_CBC_SHA" (2 ^ 64 - 1)).isSpent &&
     !(writing "TLS_ECDHE_RSA_WITH_CHACHA20_POLY1305_SHA256" (2 ^ 64 - 2)).isSpent &&
   (do let (_, bytes) ← own.seal .application_data (zeros 100) .empty
       let record ← recordOf bytes
       let of (limit : Nat) := match own.unseal record limit with | .ok _ => 0 | .error why => why.value
       return (of 100, of 99)) == some (0, 22)) &&
  (let one (digits : String) : List Tls.Extension := [⟨.record_size_limit, bytesOf digits⟩]
   (recordLimits (one "4001") (one "4001")).toOption == some (16384, 16384) &&
     (recordLimits (one "0100") (one "0040")).toOption == some (64, 256) &&
     (let half : List Tls.Extension := [ext .max_fragment_length (hex "01")]
      (recordLimits half half).toOption == some (512, 512)) &&
     (recordLimits [] []).toOption == some (16384, 16384))

#guard limits_of_records

/-! ## A server for the handshake -/

/-- The key of the server: a number for P-256, with its point. -/
def serverKey : Tls.OwnKey := .ecdsa .secp256r1 7
def serverPoint : Tls.PeerKey := .ecdsa .secp256r1 (((Curve.publicKey Curves.P256 7).map (Point.encode false)).getD .empty)

/-- The offer of the client. -/
def offer : Offer := {
  versions := [0x0303], isCompatible := false, shares := []
  suites := [.TLS_ECDHE_ECDSA_WITH_AES_128_GCM_SHA256, .TLS_ECDHE_ECDSA_WITH_AES_256_CBC_SHA384,
    .TLS_ECDHE_ECDSA_WITH_AES_128_CBC_SHA]
  serverName := some "a.test".toUTF8, protocols := ["h2".toUTF8, "http/1.1".toUTF8] }

/-- Random bytes that are none. -/
def first : Tls13.Chance :=
  { random := clientRandom, session := ⟨Array.replicate 32 9⟩
    share := fun group => ⟨Array.replicate (Tls13.randomSize true group) 7⟩ }
def chance : Chance := {
  share := fun group => ⟨Array.replicate (Tls13.randomSize true group) 7⟩, exponent := fun n => ⟨Array.replicate n 3⟩
  preMaster := ⟨Array.replicate 46 4⟩, padding := fun n => ⟨Array.replicate n 5⟩ }

/-- A client behind its ClientHello: as it goes on, the one of `Net.Tls.Connection`. -/
def begun (offer : Offer := offer) (takesTickets : Bool := true) (session : Option Session := none) :
    Option (Tls13.Connection × Bytes) := do
  let (offer, id) ← helloFor offer takesTickets session first.session
  let (own, _, _) ← Tls13.Connection.start {} (askingFirst offer) { first with session := id }
  return (own, ← own.client.messages.head?)

/-- What this server says in its ServerHello if nothing else is said. -/
def usual : List Tls.Extension := [ext .renegotiation_info (hex "00"), ext .extended_master_secret]

/-- And what it says beside that with a suite in CBC mode: the MAC stands behind what is encrypted (RFC 7366, 2). -/
def usualFirst : List Tls.Extension := usual ++ [ext .encrypt_then_mac]

/-- The ServerHello of this server. -/
structure Hello where
  suite : Tls.CipherSuite := .TLS_ECDHE_ECDSA_WITH_AES_128_GCM_SHA256
  id : Bytes := .empty
  extensions : List Tls.Extension := usual
  version : ProtocolVersion := { major := 3, minor := 3 }
  compression : Tls.CompressionMethod := .null

/-- A message, as TLS 1.2 writes it; for a value that does not go with its type, the bytes of nothing. -/
def message (type : Tls.HandshakeType) (body : Handshake.Body) (exchange : Tls.KeyExchangeAlgorithm := .ec_diffie_hellman)
    (signature : Tls.SignatureAlgorithm := .ecdsa) : Bytes :=
  (((Handshake.codec exchange .explicit signature 12).write { msg_type := type, body }).toOption).getD .empty

def Hello.message (own : Hello) : Bytes :=
  Tls12Rules.message .server_hello (.server_hello {
    server_version := own.version
    random := { gmt_unix_time := toNatBE (serverRandom.extract 0 4), random_bytes := serverRandom.extract 4 32 }
    session_id := own.id, cipher_suite := own.suite, compression_method := own.compression
    extensions := if own.extensions.isEmpty then none else some own.extensions })

/-- The certificate of the server, which here is any bytes. -/
def certificate : Bytes := message .certificate (.certificate { certificate_list := ["a certificate".toUTF8] })

/-- The share of the server for a group. -/
def shareOf (group : Tls.NamedGroup) : Bytes :=
  ((Tls13.offer group ⟨Array.replicate 32 8⟩).map (·.key_exchange)).getD .empty

/-- The share of the server, and what it signs: `scheme` and `signed` can be other ones than those of its key. -/
def keyExchange (scheme : Tls.SignatureScheme := .ecdsa_secp256r1_sha256) (key : Tls.OwnKey := serverKey)
    (group : Tls.NamedGroup := .secp256r1) (share : Bytes := shareOf group) (random : Bytes := clientRandom) : Bytes :=
  let params : ServerECDHParams := { curve_params := { curve_type := .named_curve, variant := .named_curve ⟨group.value⟩ }
                                     «public» := { point := share } }
  let content := ((Signature.rsa.Signed.codec.write
    { client_random := random, server_random := serverRandom, params }).toOption).getD
    .empty
  let signature := (Tls.sign scheme key content ⟨Array.replicate 32 1⟩).getD .empty
  message .server_key_exchange (.server_key_exchange (.ec_diffie_hellman params
    (.ecdsa { algorithm := pairOf scheme, signature })))

def helloDone : Bytes := message .server_hello_done (.server_hello_done {})

/-- A request for a certificate, with the pairs of hashes and algorithms that it takes. -/
def request (schemes : List Tls.SignatureScheme := [.ecdsa_secp256r1_sha256]) : CertificateRequest :=
  { certificate_types := [.ecdsa_sign], supported_signature_algorithms := schemes.map pairOf, certificate_authorities := [] }

/-- What a client says to these messages without protection, one behind the other, with the key of the server given where it is
asked for: the alert that ends it, or none. -/
def alertFor (messages : List Bytes) (hello : Hello := {}) (offer : Offer := offer) (choices : Choices := {})
    (session : Option Session := none) (subject : Subject := { key := serverPoint }) : Option Tls.AlertDescription := do
  -- A client that does not begin is no client without an alert.
  let some (own, _) := begun offer true session | return ⟨1000⟩
  let older : Tls.Older := { choices, chance, session }
  let step (own : Tls.Connection) (message : Bytes) : Tls.Outcome :=
    let (own, bytes, events) := own.received (((Tls13.plainRecords .handshake message number).getD .empty))
    let asked := events.any fun | .tls12 (.handshake (.certificate _ _ false)) => true | _ => false
    if asked then
      let (own, more, others) := own.certified (.ok subject)
      (own, bytes ++ more, events ++ others)
    else (own, bytes, events)
  let (_, events) := (hello.message :: messages).foldl (fun (own, all) message =>
    let (own, _, events) := step own message
    (own, all ++ events)) (Tls.Connection.tls13 own older, [])
  events.findSome? fun
    | .tls12 (.failed true why) | .tls13 (.failed true why) => some why
    | _ => none

/-- The usual messages behind the ServerHello, and as many of them. -/
def flight : List Bytes := [certificate, keyExchange, helloDone]

/-- spec 069 FR10: what a ServerHello may say (RFC 5246, 7.4.1.3 and 7.4.1.4): a suite, a compression and extensions that were
offered; and what it has to say for a client that wants it (RFC 5746, 4.1; RFC 7627, 5.2). -/
def server_hellos : Bool :=
  let of (extensions : List Tls.Extension) := alertFor flight { extensions := usual ++ extensions }
  alertFor flight == none &&
  alertFor flight { suite := .TLS_ECDHE_RSA_WITH_AES_128_GCM_SHA256 } == some .illegal_parameter &&
    alertFor flight { suite := .TLS_AES_128_GCM_SHA256 } (offer := { offer with
      versions := [0x0304, 0x0303], suites := .TLS_AES_128_GCM_SHA256 :: offer.suites, shares := [.x25519]
      isCompatible := true }) ==
      some .illegal_parameter &&
    alertFor flight { compression := ⟨1⟩ } == some .illegal_parameter &&
    alertFor flight { version := { major := 3, minor := 2 } } == some .protocol_version &&
  -- Extensions: one twice, one that nobody asked for, one of TLS 1.3, one that has something in it, point formats without the
  -- uncompressed one (RFC 8422, 5.2), a protocol that was not offered, and two of them (RFC 7301, 3.1).
  alertFor flight { extensions := usual ++ usual } == some .illegal_parameter &&
    of [ext .heartbeat (hex "01")] == some .unsupported_extension && of [ext .status_request] == some .unsupported_extension &&
    of [ext .supported_versions (hex "0303")] == some .illegal_parameter &&
    of [ext .server_name (hex "00")] == some .decode_error &&
    of [ext .server_name] == none && of [ext .ec_point_formats (hex "01 00")] == none &&
    of [ext .ec_point_formats (hex "01 01")] == some .illegal_parameter &&
    of [ext .ec_point_formats (hex "02 0102")] == some .illegal_parameter && of [ext .ec_point_formats (hex "00")] ==
      some .decode_error &&
    of [ext .application_layer_protocol_negotiation (hex "0003 02 6832")] == none &&
    of [ext .application_layer_protocol_negotiation (hex "0003 02 6833")] == some .illegal_parameter &&
    of [ext .application_layer_protocol_negotiation (hex "000c 02 6832 08 6874 7470 2f31 2e31")] == some .illegal_parameter &&
  -- Extensions that a server that knows neither text does not have, and one that says that there was a handshake before.
  alertFor flight { extensions := [] } == none &&
    alertFor flight { extensions := [ext .extended_master_secret] } (choices := { takesOldServer := false }) ==
      some .handshake_failure &&
    alertFor flight { extensions := [ext .renegotiation_info (hex "00")] } (choices := { takesOldSecret := false }) ==
      some .handshake_failure &&
    alertFor flight { extensions := [ext .renegotiation_info (hex "01 07")] } == some .handshake_failure &&
    alertFor flight { extensions := [ext .renegotiation_info (hex "01")] } == some .decode_error &&
  -- An ID of its own is a new session, and that of the client is one that nobody has offered.
  alertFor flight { id := hex "0102" } == none && alertFor flight { id := first.session } (offer := { offer with
      versions := [0x0304, 0x0303], suites := .TLS_AES_128_GCM_SHA256 :: offer.suites, shares := [.x25519]
      isCompatible := true }) ==
    some .illegal_parameter

#guard server_hellos

/-- spec 069 FR10: the messages behind the ServerHello come in their order (RFC 5246, 7.3 and 7.4), a CertificateStatus only
where one was announced (RFC 6066, 8), and a chain has a certificate. -/
def order_of_messages : Bool :=
  let status := message .certificate_status (.certificate_status { status_type := .ocsp, response := .ocsp "response".toUTF8 })
  let asks : Offer := { offer with others := [ext .status_request (hex "01 0000 0000")] }
  let announced : Hello := { extensions := usual ++ [ext .status_request] }
  alertFor [keyExchange] == some .unexpected_message && alertFor [certificate, helloDone] == some .unexpected_message &&
    alertFor [certificate, certificate] == some .unexpected_message &&
    alertFor [certificate, keyExchange, keyExchange] == some .unexpected_message &&
    alertFor [certificate, keyExchange, message .certificate_request (.certificate_request request)] == none &&
    alertFor [certificate, keyExchange, message .certificate_request (.certificate_request request),
      message .certificate_request (.certificate_request request)] == some .unexpected_message &&
    alertFor [certificate, keyExchange, helloDone, helloDone] == some .unexpected_message &&
    alertFor [message .finished (.finished { verify_data := body 12 })] == some .unexpected_message &&
    alertFor [hex "0200 0000"] == some .unexpected_message && alertFor [hex "4d00 0000"] == some .unexpected_message &&
  alertFor [certificate, status] == some .unexpected_message &&
    alertFor [certificate, status, keyExchange, helloDone] announced asks == none &&
    alertFor flight announced asks == none && alertFor [certificate, helloDone] announced asks == some .unexpected_message &&
  alertFor [message .certificate (.certificate { certificate_list := [] })] == some .decode_error &&
    alertFor [certificate ++ hex "00"] == none && alertFor [certificate, hex "0e00 0001 00"] == some .unexpected_message &&
    alertFor [certificate, keyExchange, hex "0e00 0001 00"] == some .decode_error &&
  -- A HelloRequest in the middle is ignored (RFC 5246, 7.4.1.1), and one that has something in it is broken.
  alertFor [certificate, hex "0000 0000", keyExchange, helloDone] == none &&
    alertFor [certificate, hex "0000 0001 00"] == some .decode_error

#guard order_of_messages

/-- spec 069 FR10: what the server signs (RFC 5246, 7.4.3; RFC 8422, 5.4): with a pair that was offered and that goes with its
key, over the random values of this handshake; its key goes with the suite (RFC 5246, 7.4.2); and its share is a point of a
curve that was offered (RFC 8422, 5.4 and 5.11). -/
def shares_of_a_server : Bool :=
  let of (exchange : Bytes) (offer : Offer := offer) := alertFor [certificate, exchange, helloDone] {} offer
  let without : Offer := { offer with schemes := [.rsa_pss_rsae_sha256, .ecdsa_secp384r1_sha384] }
  of (keyExchange .ecdsa_secp256r1_sha256) without == some .illegal_parameter &&
    -- With another hash than that of the scheme's name: TLS 1.2's pairs know nothing of a curve (RFC 5246, 7.4.1.4.1).
    of (keyExchange .ecdsa_secp384r1_sha384) == none && of (keyExchange .rsa_pss_rsae_sha256) == some .illegal_parameter &&
    of (keyExchange (random := serverRandom)) == some .decrypt_error && of (keyExchange (key := .ecdsa .secp256r1 8)) ==
      some .decrypt_error &&
  of (keyExchange (group := .secp384r1) (share := body 97)) == some .illegal_parameter &&
    of (keyExchange (share := hex "04" ++ body 64)) == some .illegal_parameter && of (keyExchange (share := hex "00")) ==
      some .illegal_parameter &&
    of (keyExchange (group := .x25519) (share := ⟨Array.replicate 32 0⟩)) == some .illegal_parameter &&
    of (keyExchange (group := .x25519)) == none && of (keyExchange (group := .x25519)) { offer with groups := [.secp256r1] } ==
      some .illegal_parameter &&
    of (keyExchange (group := .X25519MLKEM768) (share := body 200)) { offer with groups := [.X25519MLKEM768, .secp256r1] } ==
      some .illegal_parameter &&
  -- The key of the certificate: one that may not sign, one of another kind, and one on a curve that was not offered.
  alertFor flight (subject := { key := serverPoint, maySign := some false }) == some .unsupported_certificate &&
    alertFor flight (subject := { key := .rsa { n := 2 ^ 2047 + 1, e := 3 } }) == some .unsupported_certificate &&
    alertFor flight {} { offer with groups := [.x25519] } == some .unsupported_certificate

#guard shares_of_a_server

/-- spec 069 FR10: which keys go with a suite (RFC 5246, 7.4.2; RFC 8422, 2.1, 2.2 and 5.3), by its key exchange and the bits of
Key Usage. -/
def keys_for_suites : Bool :=
  let rsa : Tls.PeerKey := .rsa { n := 2 ^ 2047 + 1, e := 3 }
  let pss : Tls.PeerKey := .rsaPss { n := 2 ^ 2047 + 1, e := 3 } none
  let of (name : String) (key : Tls.PeerKey) (maySign mayEncrypt : Option Bool := none) : Bool :=
    isForSuite (suite! name) [.secp256r1] { key, maySign, mayEncrypt }
  let fixed := "TLS_RSA_WITH_AES_128_CBC_SHA"
  let field := "TLS_DHE_RSA_WITH_AES_128_CBC_SHA"
  let curve := "TLS_ECDHE_ECDSA_WITH_AES_128_CBC_SHA"
  of fixed rsa && of fixed rsa (some false) (some true) && !of fixed rsa (some true) (some false) && !of fixed pss &&
    !of fixed serverPoint && !of fixed (.ed25519 (body 32)) &&
  of field rsa && of field pss && of field rsa (some true) (some false) && !of field rsa (some false) (some true) &&
    !of field serverPoint && of "TLS_ECDHE_RSA_WITH_AES_128_CBC_SHA" pss &&
    !of "TLS_ECDHE_RSA_WITH_AES_128_CBC_SHA" serverPoint &&
  of curve serverPoint && !of curve (.ecdsa .secp384r1 .empty) && of curve (.ed25519 (body 32)) && !of curve rsa &&
    !of curve serverPoint (some false) && !of curve (.ed25519 (body 32)) (some false) && !of curve (.mlDsa .mldsa44 .empty)

#guard keys_for_suites

/-- spec 069 FR10: an exchange over a finite field (RFC 5246, 8.1.2 and F.1.1.3; RFC 7919, 3): how large its prime has to be,
which numbers of the server are none, and a secret without its leading zeros. -/
def exchanges_over_fields : Bool :=
  let prime := (Tls13.finiteFields.lookup "ffdhe2048").elim 0 (·.2.2)
  let of (p g ys : Nat) (least : Nat := 2048) (chance : Chance := chance) (offered : List Tls.NamedGroup := []) :
      Option (Bytes × Bytes) × Nat :=
    match agreeOnField least offered chance { dh_p := ofNatBE 256 p, dh_g := numberBytes g, dh_Ys := numberBytes ys } with
    | .ok (.dhe_rsa (.explicit own), secret) => (some (own, secret), 0)
    | .ok _ => (none, 1)
    | .error why => (none, why.value)
  let x := toNatBE (chance.exponent 256)
  of prime 2 5 == (some (numberBytes (Nat.powMod 2 x prime), numberBytes (Nat.powMod 5 x prime)), 0) &&
    of prime 2 5 2049 == (none, 71) &&
    -- A group that the client has offered is taken, whatever its policy is for others, and no other one with its prime.
    (of prime 2 5 2049 chance [.x25519, .ffdhe2048]).2 == 0 && of prime 3 5 2049 chance [.ffdhe2048] == (none, 71) &&
    of prime 2 5 2049 chance [.ffdhe3072] == (none, 71) &&
    -- Nobody can ask for less than 768 bits.
    (of (2 ^ 767 + 1) 2 5 8).2 == 0 && of (2 ^ 767 - 1) 2 5 8 == (none, 71) && of (prime - 1) 2 5 == (none, 71) && of 0 2 5 == (none, 71) &&
    [0, 1, prime - 1, prime].all (fun ys => of prime 2 ys == (none, 40)) && (of prime 2 2).2 == 0 &&
    (of prime 2 (prime - 2)).2 == 0 &&
    [0, 1, prime - 1].all (fun g => of prime g 5 == (none, 40)) &&
    -- An exponent of nothing gives no key.
    of prime 2 5 2048 { chance with exponent := fun n => ⟨Array.replicate n 0⟩ } == (none, 80) &&
  numberBytes 0 == hex "00" && numberBytes 255 == hex "ff" && numberBytes 256 == hex "0100" &&
  -- A secret that begins with zeros: 16^3 is 4096.
  (match agreeOnField 2048 [] { chance with exponent := fun _ => hex "03" }
      { dh_p := ofNatBE 256 prime, dh_g := hex "03", dh_Ys := hex "10" } with
    | .ok (_, secret) => secret == hex "1000"
    | .error _ => false)

#guard exchanges_over_fields

/-- spec 069 FR10: the groups of TLS are those that `Crypto` has from the same appendix (RFC 7919, A). -/
def fields_are_the_same : Bool :=
  Tls13.finiteFields == (Crypto.Group.printed.filter (256 ≤ ·.number)).map fun own => (own.name, own.number, own.g, own.p)

#guard fields_are_the_same

/-- spec 069 FR10: the premaster secret under the server's RSA key (RFC 5246, 7.4.7.1): the version of the ClientHello, 46
random bytes, and the padding of RSAES-PKCS1-v1_5 without a zero. -/
def secrets_under_a_key : Bool :=
  -- With the exponent 1 what is encrypted is what was padded.
  match encryptSecret chance { n := 2 ^ 1024 + 1, e := 1 } with
  | .ok (.rsa own, secret) =>
    secret == hex "0303" ++ ⟨Array.replicate 46 4⟩ &&
      own.pre_master_secret == hex "0002" ++ ⟨Array.replicate (129 - 51) 5⟩ ++ hex "00" ++ secret
  | _ => false

#guard secrets_under_a_key

/-! ## A whole connection -/

/-- The server's side of a connection, with all messages for its hashes. -/
structure Peer where
  messages : List Bytes
  suite : Suite
  /-- Whether it has said that it encrypts before the MAC. -/
  isFirst : Bool := false
  master : Bytes := .empty
  reads : Option Direction := none
  writes : Option Direction := none

/-- The client and the server with all that they have said. -/
structure Pair where
  client : Tls12.Connection
  server : Peer
  events : List Event := []
  /-- What the client has sent, record by record, each opened by the server. -/
  got : List (Tls.ContentType × Bytes) := []
  isRight : Bool := true

/-- What the client sends goes to the server, record by record; behind a ChangeCipherSpec they are protected. -/
def Pair.take (own : Pair) (bytes : Bytes) : Pair :=
  go (bytes.size + 1) own bytes
where
  go : Nat → Pair → Bytes → Pair
    | 0, own, _ => own
    | fuel + 1, own, bytes => if bytes.isEmpty then own else
      match readRecord own.server.reads.isSome (fun _ => true) bytes with
      | some (.ok record, size) =>
        let rest := bytes.extract size bytes.size
        match own.server.reads with
        | none => go fuel { own with got := own.got ++ [(record.type, record.body)] } rest
        | some direction => match direction.openAny record with
          | .ok (direction, content) =>
            let server := { own.server with reads := some direction }
            go fuel { own with got := own.got ++ [(record.type, content)], server }
              rest
          | .error _ => { own with isRight := false }
      | _ => { own with isRight := false }

/-- What comes of a step of the client. -/
def Pair.with (own : Pair) (outcome : Outcome) : Pair :=
  let (client, bytes, events) := outcome
  { own with client, events := own.events ++ events }.take bytes

/-- The server sends this, under its keys if it has some. -/
def Pair.say (own : Pair) (type : Tls.ContentType) (content : Bytes) : Pair :=
  match own.server.writes with
  | none => own.with (own.client.received (Tls13.recordHeader type number content.size ++ content))
  | some direction => match direction.seal type content (body 16) with
    | some (direction, bytes) =>
      { own with server := { own.server with writes := some direction } }.with (own.client.received bytes)
    | none => { own with isRight := false }

/-- And a handshake message, which it keeps for its hashes. -/
def Pair.sayMessage (own : Pair) (message : Bytes) : Pair :=
  { own with server := { own.server with messages := own.server.messages ++ [message] } }.say .handshake message

/-- The handshake messages of the client that came last without protection, in one record or several. -/
def Pair.flight (own : Pair) : List Bytes :=
  let plain := own.got.takeWhile (·.1 != .change_cipher_spec)
  (plain.filter (·.1 == .handshake)).flatMap fun (_, content) => (Tls13.messagesOf content).1

/-- The direction with keys. -/
def Peer.direction (own : Peer) (keys : Keys) : Direction := { suite := own.suite, keys := { keys with encryptsFirst := own.isFirst } }

/-- A client that has got this ServerHello, and a server that has said it. -/
def pairOf (hello : Hello := {}) (offer : Offer := offer) (choices : Choices := {}) (session : Option Session := none)
    (renegotiates : Bool := false) : Option Pair := do
  let (own, message) ← begun offer true session
  let suite ← Suite.of hello.suite
  match (Tls.Connection.follow { choices, chance, session, renegotiates, ivs := fun n => body (16 + n % 5) |>.extract 0 16 }
    (own.received ((← Tls13.plainRecords .handshake hello.message number)))) with
  | (.tls12 client, bytes, events) =>
    let events := events.filterMap fun | .tls12 own => some own | _ => none
    let isFirst := suite.isBlock && hello.extensions.any (·.extension_type == .encrypt_then_mac)
    return Pair.take { client, server := { messages := [message, hello.message], suite, isFirst }, events } bytes
  | _ => none

/-- The server has the client's flight: its keys come from the same secret, by the client's own share, and what the client sends
behind its ChangeCipherSpec opens with them. -/
def Pair.agree (own : Pair) (isExtended : Bool := true) : Option Pair := do
  let flight := own.flight
  let keyExchange ← flight.find? (·[0]? == some 16)
  let before := own.server.messages ++ flight.takeWhile (· != keyExchange) ++ [keyExchange]
  -- The share of the client is a point of P-256 behind the header and the length of the point.
  let point := keyExchange.extract 5 keyExchange.size
  let secret ← (Tls13.agree .secp256r1 ⟨Array.replicate 32 8⟩ point).toOption
  let hash := own.server.suite.hash
  let master := if isExtended then extendedMasterSecret hash secret (handshakeHash hash before)
    else masterSecret hash secret clientRandom serverRandom
  let (reads, writes) := own.server.suite.keys master clientRandom serverRandom
  let server := { own.server with
    messages := own.server.messages ++ flight, master, reads := some (own.server.direction reads) }
  -- The record behind the ChangeCipherSpec is there already, as it came: it is the last one.
  let (_, last) ← own.got.getLast?
  let (_, finished) ← (own.server.direction reads |>.openAny { type := .handshake, version := number, body := last }).toOption
  let isRight := finished == message .finished (.finished {
    verify_data := verifyData hash true master (handshakeHash hash server.messages) })
  return { own with
    isRight := own.isRight && isRight, got := []
    server := { server with
      messages := server.messages ++ [finished], writes := some (own.server.direction writes)
      reads := some { own.server.direction reads with sequence := 1 } } }

/-- The Finished of the server over all messages so far. -/
def Peer.finished (own : Peer) : Bytes :=
  message .finished (.finished { verify_data :=
                                 verifyData own.suite.hash false own.master (handshakeHash own.suite.hash own.messages) })

/-- The end of the server's part: its ChangeCipherSpec without protection, and then its Finished under the keys. -/
def Pair.finish (own : Pair) (finished : Option Bytes := none) : Pair :=
  let keys := own.server.writes
  let own := { own with server := { own.server with writes := none } }.say .change_cipher_spec (hex "01")
  { own with server := { own.server with writes := keys } }.sayMessage (finished.getD own.server.finished)

/-- What is said of the server's certificates, once it is asked. -/
def Pair.certified (own : Pair) : Pair := own.with (own.client.certified (.ok { key := serverPoint }))

/-- A connection behind its handshake. -/
def connected (hello : Hello := {}) (choices : Choices := {}) (renegotiates : Bool := false) : Option Pair := do
  let own ← pairOf hello offer choices none renegotiates
  let own := ([certificate, keyExchange, helloDone].foldl Pair.sayMessage own).certified
  let isExtended := hello.extensions.any (·.extension_type == .extended_master_secret)
  return (← own.agree isExtended).finish

/-- Events in short. -/
def shown (events : List Event) : List String := events.map fun
  | .data bytes => s!"data {bytes.size}"
  | .handshake (.accepted protocol _) => s!"accepted {(protocol.bind String.fromUTF8?).getD "-"}"
  | .handshake (.certificate chain _ isResumed) => s!"certificate {chain.length}{if isResumed then " resumed" else ""}"
  | .handshake (.wanted _) => "wanted"
  | .handshake .falseStart => "early"
  | .handshake .complete => "complete"
  | .handshake (.session own) => s!"session {own.id.size} {own.ticket.elim 0 (·.size)} {own.isExtended}"
  | .handshake _ => "other"
  | .wantsHandshake => "asked"
  | .warned why => s!"warned {why.value}"
  | .ended => "ended"
  | .forget all => s!"forget {all.length}"
  | .failed isOurs why => s!"failed {if isOurs then "ours" else "theirs"} {why.value}"

/-- spec 069 FR10: a whole handshake with each way of protection and both ways to a master secret (RFC 5246, 7.3 and 8.1; RFC
7627, 4): the client's messages are the ones that the text has, in this order, its Finished is right, and data go both ways,
also in several records (RFC 5246, 10). In CBC mode the MAC stands behind the encryption (RFC 7366, 3), or in it for a server that doesn't
know the extension, unless the stack follows RFC 9325, 4.2 there. -/
def whole_connections : Bool :=
  let of (hello : Hello) (choices : Choices := {}) : Option (Bool × List String × Nat × List (Tls.ContentType × Bytes)) := do
    let own ← connected hello choices
    let (client, sent) ← own.client.send (body 20000)
    let own := ({ own with client }.take sent).say .application_data (body 5)
    let (client, sent) := own.client.close
    let own := { own with client }.take sent
    return (own.isRight, shown own.events, own.got.length, own.got.map fun (type, content) => (type, content.extract 0 2))
  let expected (isExtended : Bool) := some (true,
    ["accepted -", "certificate 1", "complete", s!"session 2 0 {isExtended}", "data 5"], 3,
    [(Tls.ContentType.application_data, body 2), (.application_data, (body 20000).extract 16384 16386), (.alert, hex "0100")])
  let blocks : List Tls.CipherSuite := [.TLS_ECDHE_ECDSA_WITH_AES_256_CBC_SHA384, .TLS_ECDHE_ECDSA_WITH_AES_128_CBC_SHA]
  of { id := hex "0102" } == expected true &&
    of { id := hex "0102", extensions := [ext .renegotiation_info (hex "00")] } == expected false &&
    blocks.all fun suite =>
      of { suite, id := hex "0102", extensions := usualFirst } == expected true && of { suite, id := hex "0102" } == expected true &&
        of { suite, id := hex "0102" } { takesMacFirst := false } == none

#guard whole_connections

/-- spec 069 FR10: the end of the server's part (RFC 5246, 7.1 and 7.4.9; RFC 5077, 3.3): its Finished over all messages and
behind its ChangeCipherSpec, a ticket where one was announced, and nothing else; and data only behind it (RFC 5246, 7.3). -/
def ends_of_a_handshake : Bool :=
  let agreed (hello : Hello := {}) : Option Pair := do
    let own ← pairOf hello
    ((([certificate, keyExchange, helloDone].foldl Pair.sayMessage own).certified).agree)
  let last (own : Option Pair) : Option String := own.bind fun own => (shown own.events).getLast?
  let withTicket : Hello := { extensions := usual ++ [ext .SessionTicket] }
  let ticket (bytes : Bytes) : Bytes :=
    message .session_ticket (.session_ticket { ticket_lifetime_hint := 60, ticket := bytes })
  -- What the server says before it changes to its keys goes without protection.
  let plain (own : Pair) (type : Tls.ContentType) (content : Bytes) : Pair :=
    let keys := own.server.writes
    let own := { own with server := { own.server with writes := none } }
    let own := if type == .handshake then own.sayMessage content else own.say type content
    { own with server := { own.server with writes := keys } }
  last (agreed.map (·.finish)) == some "complete" && last (agreed.map (·.finish (some (message .finished (.finished {
      verify_data := body 12 }))))) == some "failed ours 51" &&
    last (agreed.map fun own => plain own .handshake own.server.finished) == some "failed ours 10" &&
    last (agreed.map fun own => plain own .change_cipher_spec (hex "02")) == some "failed ours 47" &&
    last (agreed.map fun own => plain own .change_cipher_spec (hex "0101")) == some "failed ours 50" &&
    last (agreed.map fun own => plain (plain own .change_cipher_spec (hex "01")) .change_cipher_spec (hex "01")) ==
      some "failed ours 20" &&
    last (agreed.map fun own => (plain own .change_cipher_spec (hex "01")).say .change_cipher_spec (hex "01")) ==
      some "failed ours 10" &&
    last (agreed.map fun own => plain own .application_data (hex "01")) == some "failed ours 10" &&
    last (agreed.map fun own => plain own .handshake (ticket (body 9))) == some "failed ours 10" &&
  -- A ticket that was announced has to come, and takes the place of the ID; one without a byte is none (RFC 5077, 3.3 and 3.4).
  last ((agreed withTicket).map (·.finish)) == some "failed ours 10" &&
    last ((agreed withTicket).map fun own => (plain own .handshake (ticket (body 9))).finish) == some "session 0 9 true" &&
    last ((agreed { withTicket with id := hex "0102" }).map fun own => (plain own .handshake (ticket (body 9))).finish) ==
      some "session 0 9 true" &&
    last ((agreed { withTicket with id := hex "0102" }).map fun own => (plain own .handshake (ticket .empty)).finish) ==
      some "session 2 0 true" &&
  -- Nothing goes out before the end, and a ChangeCipherSpec in the middle of a message would put it under two keys.
  ((agreed.bind fun own => own.client.send (body 3)).isNone) &&
    last (agreed.map fun own => plain (plain own .handshake (hex "0400")) .change_cipher_spec (hex "01")) ==
      some "failed ours 10"

#guard ends_of_a_handshake

/-- spec 069 FR10: alerts and records behind the handshake (RFC 5246, 7.2): what only warns and what ends the connection, `close_notify` with our own behind it at either level (7.2.1), the
sessions that a fatal alert takes with it (7.2 and 7.2.2), several alerts in a record, behind whose end nothing counts, empty records, and a type of record that nobody knows (6). -/
def alerts_of_a_server : Bool :=
  let of (contents : List (Tls.ContentType × Bytes)) : Option (List String × List (Tls.ContentType × Bytes)) := do
    let own ← connected { id := hex "0102" }
    let after := contents.foldl (fun own (type, content) => own.say type content) own
    return ((shown after.events).drop (shown own.events).length, after.got)
  let data := (Tls.ContentType.application_data, "abc".toUTF8)
  let ours (why : UInt8) := (["forget 1", s!"failed ours {why}"], [(Tls.ContentType.alert, ⟨#[2, why]⟩)])
  of [(.alert, hex "0100"), data] == some (["ended"], [(.alert, hex "0100")]) &&
    of [(.alert, hex "015a"), data] == some (["warned 90", "data 3"], []) &&
    of [(.alert, hex "0170"), data] == some (["warned 112", "data 3"], []) &&
    of [(.alert, hex "0164"), data] == some (["warned 100", "data 3"], []) &&
    of [(.alert, hex "0228"), data] == some (["forget 1", "failed theirs 40"], []) &&
    of [(.alert, hex "0128"), data] == some (["warned 40", "data 3"], []) &&
    of [(.alert, hex "0200"), data] == some (["forget 1", "ended"], [(.alert, hex "0100")]) &&
    of [(.alert, hex "0300")] == some (ours 47) && of [(.alert, hex "01")] == some (ours 50) &&
    of [(.alert, hex "0170 015a"), data] == some (["warned 112", "warned 90", "data 3"], []) && of [(.alert, hex "0170 01")] == some ("warned 112" :: (ours 50).1, (ours 50).2) &&
    of [(.alert, hex "0100 0228"), data] == some (["ended"], [(.alert, hex "0100")]) && of [(.alert, hex "0228 0100"), data] == some (["forget 1", "failed theirs 40"], []) &&
    -- Nobody here writes an empty one, so it is given to the client without a record.
    (connected { id := hex "0102" }).any (fun own => shown (own.client.takeContent .alert .empty).2.2 == ["forget 1", "failed ours 10"]) &&
  of [(.application_data, .empty), data] == some (["data 3"], []) && of [(⟨25⟩, hex "00")] == some (ours 10) &&
    of [(.change_cipher_spec, hex "01")] == some (ours 10) && of [(.handshake, hex "0400 0000")] == some (ours 10) &&
    -- A message in two records with data between them (RFC 5246, 6.2.1): a HelloRequest, which this client answers with a
    -- warning.
    of [(.handshake, hex "0000"), data, (.handshake, hex "0000")] == some (["data 3"], [(.alert, hex "0164")]) &&
    of [(.handshake, hex "0000 0001 00")] == some (ours 50)

#guard alerts_of_a_server

/-- spec 069 FR10: a stack that "decides not to proceed with the connection" (RFC 5246, 7.2.2) behind so many warnings in a row: four, and no fifth one. Data between them begin the count again,
and an empty record doesn't. The count begins with the connection: the fifth one ends it where no version is known yet too, and those before a ServerHello of TLS 1.2 count with what comes
behind it. -/
def warnings_are_counted : Bool :=
  let records (most : Option Nat) : Tls13.RecordChoices := { mostWarnings := most }
  let of (contents : List (Tls.ContentType × Bytes)) (most : Option Nat := none) : Option (List String × List (Tls.ContentType × Bytes)) := do
    let own ← connected { id := hex "0102" }
    let after := contents.foldl (fun (own : Pair) (type, content) => own.say type content) { own with client := { own.client with records := records most } }
    return ((shown after.events).drop (shown own.events).length, after.got)
  let data := (Tls.ContentType.application_data, "abc".toUTF8)
  let warning := (Tls.ContentType.alert, hex "0170")
  let all (n : Nat) := List.replicate n warning
  of (all 9) == some (List.replicate 9 "warned 112", []) && of (all 4) (some 4) == some (List.replicate 4 "warned 112", []) &&
    of (all 5) (some 4) == some (List.replicate 4 "warned 112" ++ ["forget 1", "failed ours 10"], [(.alert, hex "020a")]) &&
    of [(.alert, hex "0170 0170 0170 0170 0170")] (some 4) == of (all 5) (some 4) &&
    of (all 4 ++ [data] ++ all 4) (some 4) == some (List.replicate 4 "warned 112" ++ ["data 3"] ++ List.replicate 4 "warned 112", []) &&
    of (all 4 ++ [(.application_data, .empty), warning]) (some 4) == of (all 5) (some 4) &&
  (let record : Bytes := hex "1503 03 0002 0170"
   let after (n : Nat) (most : Option Nat) : Option (List Nat × Nat × Nat) := do
     let (own, _, _) ← Net.Tls.Connection.start (records most) { versions := [0x0304, 0x0303], suites := [.TLS_AES_128_GCM_SHA256, .TLS_ECDHE_RSA_WITH_AES_128_GCM_SHA256] } first
     let (own, _, events) := own.received ((List.replicate n record).foldl (· ++ ·) .empty)
     let .tls13 next _ := own | none
     let (old, _, _) := Connection.of { next with isOver := false } .empty {} chance fun _ => .empty
     return (events.map fun | .tls13 (.warned own) => own.value | .tls13 (.failed true own) => 1000 + own.value | _ => 0, next.warned, old.warned)
   after 4 (some 4) == some ([112, 112, 112, 112], 4, 4) && after 5 (some 4) == some ([112, 112, 112, 112, 1010], 0, 0) &&
     after 6 none == some (List.replicate 6 112, 6, 6))

#guard warnings_are_counted

/-- spec 069 FR10: a certificate of the client (RFC 5246, 7.4.6 and 7.4.8): its messages in their order, a signature over all
messages before it, and an empty chain for a client that has none; and which scheme goes with a request (RFC 5246, 7.4.4; RFC
8422, 3). -/
def certificates_of_a_client : Bool :=
  let of (identity : Identity) : Option (Bool × List UInt8 × Bool) := do
    let own ← pairOf
    let own := (([certificate, keyExchange, message .certificate_request (.certificate_request request), helloDone].foldl
      Pair.sayMessage own).certified)
    -- Nothing goes out before both are answered.
    guard own.got.isEmpty
    let own := own.with (own.client.identified identity)
    let flight := own.flight
    let before := (own.server.messages ++ flight.takeWhile (·[0]? != some 15)).foldl (· ++ ·) .empty
    let isSigned := (flight.find? (·[0]? == some 15)).any fun verify =>
      match (Handshake.received .ec_diffie_hellman .explicit .ecdsa 12).parse verify with
      | .ok { body := .certificate_verify own, .. } =>
        own.signed.algorithm == Tls12.pairOf .ecdsa_secp256r1_sha256 &&
          Tls.verify .ecdsa_secp256r1_sha256 serverPoint before own.signed.signature
      | _ => false
    let after := (← own.agree).finish
    return (after.isRight && (shown after.events).contains "complete", flight.filterMap (·[0]?), isSigned)
  of {} == some (true, [11, 16], false) &&
    of { chain := ["mine".toUTF8], sign := some (.ecdsa_secp256r1_sha256, fun content =>
      Tls.sign .ecdsa_secp256r1_sha256 serverKey content ⟨Array.replicate 32 1⟩) } == some (true, [11, 16, 15], true) &&
  schemeFor (request [.rsa_pkcs1_sha256, .ecdsa_secp384r1_sha384, .ecdsa_secp256r1_sha256]) serverPoint ==
      some .ecdsa_secp384r1_sha384 &&
    (schemeFor (request [.rsa_pkcs1_sha256]) serverPoint).isNone &&
    (schemeFor { request with certificate_types := [.rsa_sign] } serverPoint).isNone &&
    schemeFor { request [.rsa_pkcs1_sha256] with certificate_types := [.rsa_sign] } (.rsa { n := 5, e := 3 }) ==
      some .rsa_pkcs1_sha256

#guard certificates_of_a_client

/-- A session of the connections here. -/
def session : Session :=
  { id := hex "0102", suite := .TLS_ECDHE_ECDSA_WITH_AES_128_GCM_SHA256, master, isExtended := true
    serverName := some "a.test".toUTF8, chain := ["a certificate".toUTF8] }

/-- spec 069 FR10: no connection begins with an offer that nobody may make: one with a suite of DSA, which "MUST NOT be offered or negotiated by any implementation" (RFC 9846, 4.3.3), and one
with an older version (RFC 8996, 4 and 5). -/
def beginnings_that_nobody_makes : Bool :=
  -- Each differs from the first one in this alone.
  let begins (suites : List Tls.CipherSuite := []) (versions : List Tls13.ProtocolVersion := [0x0304, 0x0303]) : Bool :=
    (Net.Tls.Connection.start {} { versions, suites := [.TLS_AES_128_GCM_SHA256, .TLS_ECDHE_RSA_WITH_AES_128_GCM_SHA256] ++ suites } first).isSome
  begins && begins [.TLS_DHE_RSA_WITH_AES_128_GCM_SHA256] && !begins [.TLS_DHE_DSS_WITH_AES_128_GCM_SHA256] && !begins [] [0x0304, 0x0303, 0x0302]

#guard beginnings_that_nobody_makes

/-- spec 069 FR10: an alert that an older server may have sent before its ServerHello: behind `close_notify` nothing more is read, and no browser answers it then. The session that the ClientHello
has offered is kept, but where the alert is fatal (RFC 5246, 7.2). -/
def ends_before_a_server_hello : Bool :=
  let after (level what : UInt8) : Option (List String × Bytes × Bool) := do
    let (offer, id) ← helloFor offer true (some session) first.session
    let (own, _, _) ← Net.Tls.Connection.start {} offer { first with session := id } { chance, session := some session }
    let (own, bytes, events) := own.received (hex "1503 03 0002" ++ ⟨#[level, what]⟩)
    let isOver := match own with | .tls13 own _ => (own.isOver || own.isReadClosed) && (own.send (hex "00")).isNone | .tls12 own => own.isOver
    let said : Net.Tls.Event → List String := fun
      | .tls12 own => shown [own]
      | .tls13 .ended => ["ended"]
      | .tls13 (.warned own) => [s!"warned {own.value}"]
      | .tls13 (.failed false own) => [s!"failed theirs {own.value}"]
      | _ => ["other"]
    return (events.flatMap said, bytes, isOver)
  after 1 0 == some (["ended"], .empty, true) && after 2 0 == some (["forget 1", "ended"], .empty, true) &&
    after 1 40 == some (["warned 40"], .empty, false) && after 2 40 == some (["forget 1", "failed theirs 40"], .empty, true)

#guard ends_before_a_server_hello

/-- spec 069 FR10: a session that goes on (RFC 5246, 7.3; RFC 5077, 3.4): the server's Finished first, and then the client's
over that one too; with an ID and with a ticket, and a new ticket for it; and what a server may not change (RFC 5246, F.1.4; RFC
7627, 5.3). -/
def sessions_that_go_on : Bool :=
  let resumed (session : Session) (hello : Hello) : Option Pair := pairOf hello offer {} (some session)
  let run (session : Session) (hello : Hello) (ticket : Option Bytes := none) : Option (Bool × List String) := do
    let own ← resumed session hello
    let (reads, writes) := own.server.suite.keys session.master clientRandom serverRandom
    let own := { own with server := { own.server with master := session.master, reads := some (own.server.direction reads) } }
    let own := (ticket.map own.sayMessage).getD own
    let own := own.say .change_cipher_spec (hex "01")
    let own := { own with server := { own.server with writes := some (own.server.direction writes) } }
    let finished := own.server.finished
    -- The client's ChangeCipherSpec goes without protection, and its Finished behind it does not.
    let (client, bytes, events) := own.client.received
      ((((own.server.direction writes).seal .handshake finished (body 16)).map (·.2)).getD .empty)
    let transcript := handshakeHash own.server.suite.hash (own.server.messages ++ [finished])
    let verify_data := verifyData own.server.suite.hash true session.master transcript
    let expected := message .finished (.finished { verify_data })
    let record ← recordOf (bytes.extract 6 bytes.size)
    let (_, last) ← ((own.server.direction reads).openAny record).toOption
    let own := { own with client, events := own.events ++ events }
    return (bytes.extract 0 6 == hex "1403 03 0001 01" && last == expected, shown own.events)
  let of (session : Session) (hello : Hello) : Option (Option String) :=
    (begun offer true (some session)).bind fun (own, _) => do
      let (_, _, events) := Tls.Connection.follow { chance, session := some session }
        (own.received ((← Tls13.plainRecords .handshake hello.message number)))
      return events.findSome? fun | .tls13 (.failed true why) | .tls12 (.failed true why) => some s!"{why.value}" | _ => none
  let ticketed := { session with id := .empty, ticket := some (body 9), lifetime := 60 }
  run session { id := hex "0102" } == some (true, ["accepted -", "certificate 1 resumed", "complete", "session 2 0 true"]) &&
    -- The ID of the client's own is what says that its ticket was taken.
    run ticketed { id := first.session } ==
      some (true, ["accepted -", "certificate 1 resumed", "complete", "session 0 9 true"]) &&
    run ticketed { id := first.session, extensions := usual ++ [ext .SessionTicket] }
      (some (message .session_ticket (.session_ticket { ticket_lifetime_hint := 5, ticket := body 12 }))) ==
        some (true, ["accepted -", "certificate 1 resumed", "complete", "session 0 12 true"]) &&
  of session { id := hex "0102", suite := .TLS_ECDHE_ECDSA_WITH_AES_128_CBC_SHA } == some (some "47") &&
    of session { id := hex "0102", extensions := [ext .renegotiation_info (hex "00")] } == some (some "40") &&
    of { session with isExtended := false } { id := hex "0102" } == some (some "40") &&
    of session { id := hex "0103" } == some none &&
  -- A ticket that went out without an ID (RFC 5077, 3.4): what comes behind the ServerHello says whether its session goes on,
  -- whatever ID the server says. OpenSSL's server answers in this way (`cargo xtask differential net/openssl`).
  (let nameless := { ticketed with id := .empty }
   let run (hello : Hello) (first : Pair → Pair) : Option (List String) := do
     let (offer, id) ← helloFor offer true (some nameless) (body 32) false
     guard (id.isEmpty)
     let (own, _, _) ← Tls13.Connection.start {} (askingFirst offer) { Tls12Rules.first with session := .empty }
     let begun ← own.client.messages.head?
     let suite ← Suite.of hello.suite
     let (.tls12 client, _, events) := Tls.Connection.follow { chance, session := some nameless }
       (own.received (← Tls13.plainRecords .handshake hello.message number)) | none
     let events := events.filterMap fun | .tls12 own => some own | _ => none
     let own : Pair := { client, server := { messages := [begun, hello.message], suite }, events }
     return shown (first own).events
   let change (own : Pair) : Pair := own.say .change_cipher_spec (hex "01")
   let renewed : Hello := { extensions := usual ++ [ext .SessionTicket] }
   let ticket := message .session_ticket (.session_ticket { ticket_lifetime_hint := 5, ticket := body 12 })
   run {} change == some ["accepted -", "certificate 1 resumed"] &&
     run { id := hex "0103" } change == some ["accepted -", "certificate 1 resumed"] &&
     run renewed (change ∘ (·.sayMessage ticket)) == some ["accepted -", "certificate 1 resumed"] &&
     run renewed change == some ["accepted -", "forget 1", "failed ours 10"] &&
     run {} (·.sayMessage certificate) == some ["accepted -", "certificate 1"] &&
     run {} (fun own => change (own.sayMessage certificate)) ==
       some ["accepted -", "certificate 1", "forget 1", "failed ours 10"] &&
     run { suite := .TLS_ECDHE_ECDSA_WITH_AES_128_CBC_SHA, extensions := usualFirst } change == some ["accepted -", "forget 1", "failed ours 47"]) &&
  -- A length of fragments stays with its session (RFC 6066, 4), also in the connections that go on with it.
  (do let half := [ext .max_fragment_length (hex "01")]
      let own ← pairOf { id := hex "0102", extensions := usual ++ half } { offer with others := half }
      let kept ← own.client.client.session?
      let next ← pairOf { id := hex "0102" } offer {} (some { session with fragment := kept.fragment })
      let other ← pairOf { id := hex "0103" } offer {} (some { session with fragment := kept.fragment })
      return (kept.fragment, own.client.limits, next.client.limits, other.client.limits)) ==
    some (some 512, (512, 512), (512, 512), (16384, 16384)) &&
  -- How long one lives (RFC 5246, F.1.4; RFC 5077, 3.3), and none with the older secret (RFC 7627, 5.3).
  session.isAlive 86400000 && !session.isAlive 86400001 && ticketed.isAlive 60000 && !ticketed.isAlive 60001 &&
    { ticketed with lifetime := 0 }.isAlive 86400000 && !{ session with isExtended := false }.isAlive 0

#guard sessions_that_go_on

/-- spec 069 FR10: a ClientHello for TLS 1.2 (RFC 5746, 3.4; RFC 7627, 5.2; RFC 8422, 4 and 5.1.2; RFC 5077, 3.2 and 3.4): its
extensions, its session, and the offers that a session does not go with (RFC 5246, 7.4.1.2; RFC 6066, 3). -/
def client_hellos : Bool :=
  let of (offer : Offer) (takesTickets : Bool := true) (session : Option Session := none) :=
    (helloFor offer takesTickets session (body 32)).map fun (own, id) =>
      (own.others.map fun one => (one.extension_type, one.extension_data), id)
  let signal : Offer := { offer with suites := offer.suites ++ [.TLS_EMPTY_RENEGOTIATION_INFO_SCSV] }
  let fixed : Offer := { offer with suites := [.TLS_RSA_WITH_AES_128_CBC_SHA] }
  of offer == some ([(.renegotiation_info, hex "00"), (.extended_master_secret, .empty), (.ec_point_formats, hex "0100"),
      (.SessionTicket, .empty)], .empty) &&
    of signal false == some ([(.extended_master_secret, .empty), (.ec_point_formats, hex "0100")], .empty) &&
    of fixed false == some ([(.renegotiation_info, hex "00"), (.extended_master_secret, .empty)], .empty) &&
    of offer false (some session) == some ([(.renegotiation_info, hex "00"), (.extended_master_secret, .empty),
      (.ec_point_formats, hex "0100")], hex "0102") &&
    (of offer true (some { session with ticket := some (body 9) })).map (fun (all, id) => (all.getLast?, id)) ==
      some (some (.SessionTicket, body 9), body 32) &&
    (of { offer with isCompatible := true }).map (·.2) == some (body 32) &&
    (let without (offer : Offer) (session : Session) := (helloFor offer true (some session) (body 32) false).map (·.2)
     let ticketed := { session with ticket := some (body 9) }
     without offer ticketed == some .empty && without { offer with isCompatible := true } ticketed == some (body 32) &&
       without offer session == some (hex "0102")) &&
  -- One that stands there already stays in its place, with what it has to have.
  (of { offer with others := [ext .SessionTicket (hex "07"), ext .status_request (hex "01 0000 0000"),
    ext .renegotiation_info] }).map
      (·.1.map (·.1)) ==
    some [.SessionTicket, .status_request, .renegotiation_info, .extended_master_secret, .ec_point_formats] &&
  (of fixed true (some session)).isNone && (of { offer with serverName := some "b.test".toUTF8 } true (some session)).isNone

#guard client_hellos

/-- spec 069 FR10: the name of a server in its extension has no dot at its end, and an address is none (RFC 6066, 3). -/
def names_of_servers : Bool :=
  let of (host : String) (isAddress : Bool := false) := (Tls.hostName? host.toUTF8 isAddress).bind String.fromUTF8?
  of "a.test" == some "a.test" && of "a.test." == some "a.test" && of "127.0.0.1" true == none && of "." == none &&
    of "" == none

#guard names_of_servers

/-- spec 069 FR10: data before the server's Finished (RFC 7918, 4 and 5): only where a stack wants it, with an AEAD and a new
key for each connection, a prime of 3,072 bits that is one of RFC 7919's, of which the client has offered one, and without a certificate of the client; and none is
given out before the handshake is complete. -/
def false_starts : Bool :=
  let agreed (choices : Choices) (suite : Tls.CipherSuite := .TLS_ECDHE_ECDSA_WITH_AES_128_GCM_SHA256) :
      Option (Bool × Bool) := do
    let own ← pairOf { suite } offer choices
    let own := ([certificate, keyExchange, helloDone].foldl Pair.sayMessage own).certified
    return ((shown own.events).contains "early", own.client.canSend)
  agreed { startsEarly := true } == some (true, true) && agreed {} == some (false, false) &&
    agreed { startsEarly := true } .TLS_ECDHE_ECDSA_WITH_AES_128_CBC_SHA == some (false, false) &&
  (do let own ← pairOf {} { offer with groups := offer.groups ++ [.ffdhe3072] } { startsEarly := true }
      let client := own.client.client
      let field (name : String) (g : Nat) : Client :=
        let p := (Tls13.finiteFields.lookup name).elim 0 (·.2.2)
        let params : ServerDHParams := { dh_p := numberBytes p, dh_g := numberBytes g, dh_Ys := hex "05" }
        let signed : DigitallySigned := { algorithm := Tls12.pairOf .rsa_pkcs1_sha256, signature := .empty }
        { client with params := some (.dhe_rsa params signed, .empty) }
      let signed := { field "ffdhe3072" 2 with identity := some { chain := ["mine".toUTF8] } }
      return [(field "ffdhe2048" 2).canStartEarly, (field "ffdhe3072" 2).canStartEarly, (field "ffdhe3072" 3).canStartEarly,
        signed.canStartEarly, { signed with identity := some {} }.canStartEarly, client.canStartEarly]) ==
    some [false, true, false, false, true, false]

#guard false_starts

/-- spec 069 FR10: a stack's own lists for data before the server's Finished (RFC 7918, 5.3): a key exchange, a prime, and a
certificate of the client that are not on those of the text; and only with a protocol of ALPN, as BoringSSL has it for browsers.
What it does without another word is what its runner asks for in `NoFalseStart-RSA` and, with that, `NoFalseStart-NoALPN` and
`FalseStart-NoALPNAllowed`. -/
def lists_for_early_data : Bool :=
  let fixed : Offer := { offer with suites := [.TLS_RSA_WITH_AES_128_GCM_SHA256], groups := offer.groups }
  let starts (early : EarlyRules) (hello : Hello := {}) (offer : Offer := offer) (params : Option ServerKeyExchange := none)
      (identity : Option Identity := none) : Option Bool := do
    let own ← pairOf hello offer { startsEarly := true, early }
    let client := own.client.client
    let share ← match params with
      | some params => some (some (params, .empty))
      | none => if client.suite.isEphemeral then
          some (some (.ec_diffie_hellman { curve_params := { curve_type := .named_curve, variant := .named_curve .secp256r1 }
                                           «public» := { point := .empty } } (.anonymous), .empty)) else some none
    return { client with params := share, identity }.canStartEarly
  let withRsa : Hello := { suite := .TLS_RSA_WITH_AES_128_GCM_SHA256 }
  let field : ServerKeyExchange :=
    let (g, p) := ((Tls13.finiteFields.lookup "ffdhe2048").map (·.2)).getD (0, 0)
    .dhe_rsa { dh_p := numberBytes p, dh_g := numberBytes g, dh_Ys := hex "05" }
      { algorithm := Tls12.pairOf .rsa_pkcs1_sha256, signature := .empty }
  let withField : Offer := { offer with suites := [.TLS_DHE_RSA_WITH_AES_128_GCM_SHA256], groups := offer.groups ++ [.ffdhe2048] }
  let ofField : Hello := { suite := .TLS_DHE_RSA_WITH_AES_128_GCM_SHA256 }
  let mine : Identity := { chain := ["mine".toUTF8] }
  let h2 : Hello := { extensions := usual ++ [ext .application_layer_protocol_negotiation (hex "0003 02 6832")] }
  starts {} withRsa fixed == some false && starts { exchanges := [.rsa] } withRsa fixed == some true &&
    starts { exchanges := [.rsa] } == some false && starts {} == some true &&
  starts {} ofField withField (some field) == some false &&
    starts { leastField := 2048 } ofField withField (some field) == some true &&
    starts { leastField := 2049 } ofField withField (some field) == some false &&
    -- Who has offered no strong group starts early with none (RFC 7919, 8.9).
    starts { leastField := 2048 } ofField { withField with groups := offer.groups } (some field) == some false &&
  starts {} (identity := some mine) == some false && starts { withCertificate := true } (identity := some mine) == some true &&
  starts { needsProtocol := true } == some false && starts { needsProtocol := true } h2 == some true

#guard lists_for_early_data

/-- spec 069 FR10: what else a stack chooses about a server of TLS 1.2: a `record_size_limit` that is longer than any record,
2^14 bytes in TLS 1.2 (RFC 8449, 4); another certificate in another handshake, which BoringSSL refuses with `illegal_parameter`
(`Renegotiation-CertificateChange` of its runner); and no other handshake once the client has said who it is (RFC 5746, 5). -/
def choices_about_a_server : Bool :=
  let withLimit : Offer := { offer with others := [ext .record_size_limit (hex "4001")] }
  let limit (digits : String) (takesLongLimit : Bool) : Option (Option String) := do
    let (own, _) ← begun withLimit
    let own := { own with choices := { takesLongLimit } }
    let hello : Hello := { extensions := usual ++ [ext .record_size_limit (bytesOf digits)] }
    let (_, _, events) := Tls.Connection.follow { chance } (own.received (← Tls13.plainRecords .handshake hello.message number))
    return events.findSome? fun | .tls12 (.failed true why) => some s!"{why.value}" | _ => none
  let bound (own : Pair) : Hello :=
    let both := (own.client.binding.map fun one => one.client ++ one.server).getD .empty
    { extensions := [ext .renegotiation_info (⟨#[both.size.toUInt8]⟩ ++ both), ext .extended_master_secret] }
  let again (choices : Choices) (certificate : Bytes) : Option String := do
    let own ← connected {} choices
    let (next, bytes, events) ← own.client.renegotiate offer first chance
    let next := { own with client := next, events := own.events ++ events, got := [] }.take bytes
    let next := (next.sayMessage (bound own).message).sayMessage certificate
    (shown next.events).getLast?
  let other : Bytes := message .certificate (.certificate { certificate_list := ["another one".toUTF8] })
  limit "4000" false == some none && limit "4001" false == some (some "47") && limit "4001" true == some none &&
    limit "ffff" true == some none &&
  again {} other == some "certificate 1" && again { takesOtherCertificate := false } other == some "failed ours 47" &&
    again { takesOtherCertificate := false } certificate == some "certificate 1" &&
  (do let own ← connected
      let can (renegotiatesIdentified : Bool) (chain : List Bytes) : Bool :=
        let client := { own.client.client with
          identity := some { chain }, choices := { own.client.client.choices with renegotiatesIdentified } }
        { own.client with client }.canRenegotiate
      let mine := ["mine".toUTF8]
      return [can true mine, can false mine, can false []]) == some [true, false, true]

#guard choices_about_a_server

/-- spec 069 FR10: another handshake on the same connection (RFC 5246, 7.4.1.1; RFC 5746, 3.4, 3.5 and 4.2; RFC 7627, 5.4):
asked for by the server and done, asked for and refused, not done with a server that does not bind it, and what its ServerHello
has to say; with data between its messages, under the keys of before (RFC 5246, 6.2.1). -/
def other_handshakes : Bool :=
  let again (own : Pair) : Option Pair := do
    let own := { own with server := { own.server with messages := [] }, got := [] }
    let outcome ← own.client.renegotiate offer first chance
    return own.with outcome
  let bound (data : Bytes) : Hello :=
    { extensions := [ext .renegotiation_info (⟨#[data.size.toUInt8]⟩ ++ data), ext .extended_master_secret]
      id := hex "0304" }
  let both (own : Pair) : Bytes := (own.client.binding.map fun one => one.client ++ one.server).getD .empty
  let last (own : Option Pair) : Option String := own.bind fun own => (shown own.events).getLast?
  let refused (extensions : List Tls.Extension) : Option String := last do
    let own ← again (← connected)
    return own.sayMessage ({ extensions := extensions } : Hello).message
  (do let own ← connected
      let next ← again own
      -- Its ClientHello has the bytes of the client's Finished (RFC 5746, 3.5), and no signaling suite.
      let hello ← next.flight.head?
      let .ok { body := .client_hello said, .. } := (Handshake.received .rsa .explicit .rsa 12).parse hello | none
      let data ← extension? .renegotiation_info (said.extensions.getD [])
      let mine ← own.client.binding.map (·.client)
      let next := { next with server := { next.server with messages := [hello] } }.sayMessage (bound (both own)).message
      let next := next.say .application_data (body 5)
      let next := [certificate, keyExchange, helloDone].foldl Pair.sayMessage next
      let next := next.certified
      return (data == ⟨#[12]⟩ ++ mine, next.got.map (·.1), shown (next.events.drop own.events.length))) ==
    -- The Finished behind the ChangeCipherSpec is under the new keys, which this server has not made.
    some (true, [.handshake, .handshake, .change_cipher_spec], ["accepted -", "data 5", "certificate 1"]) &&
  refused [ext .extended_master_secret] == some "failed ours 40" &&
    refused [ext .renegotiation_info (hex "00"), ext .extended_master_secret] == some "failed ours 40" &&
  -- A HelloRequest: asked and done, refused by a warning, and refused since nothing binds the two.
  last ((connected {} {} true).map (·.say .handshake (hex "0000 0000"))) == some "asked" &&
    ((connected).map fun own => (own.say .handshake (hex "0000 0000")).got) == some [(.alert, hex "0164")] &&
    ((connected { extensions := [ext .extended_master_secret] } {} true).map fun own =>
      (own.say .handshake (hex "0000 0000")).got) == some [(.alert, hex "0164")] &&
    ((connected { extensions := [ext .extended_master_secret] }).bind again).isNone &&
  -- One that is asked for in the middle of another one, and a server that does not want ours.
  last (((connected).bind again).map (·.say .alert (hex "0164"))) == some "failed ours 40" &&
    ((connected).bind again).any (fun own => (own.say .handshake (hex "0000 0000")).events.length == own.events.length) &&
  -- The session that another handshake offers goes with the connection when that fails, though no ServerHello has come.
  ((connected).bind fun own => do
    let (after, _, _) ← own.client.renegotiate offer first chance false (some session)
    return shown (after.fail .internal_error).2.2) == some ["forget 1", "failed ours 80"] &&
  -- Old bytes are no part of another connection, and a session that goes on with the older secret has no other handshake.
  (do let own ← connected
      let client := { own.client with client := { own.client.client with isExtended := false, resumed := some session } }
      return (client.canRenegotiate, { client with client := { client.client with resumed := none } }.canRenegotiate)) ==
    some (false, true)

#guard other_handshakes

/-- What a client says that has got these messages in one record behind its ClientHello, and what goes out. -/
def saidBehind (messages : List Bytes) (offer : Offer := offer) (session : Option Session := none) :
    Option (List String × Bytes) := do
  let (own, _) ← begun offer true session
  let record ← Tls13.plainRecords .handshake (messages.foldl (· ++ ·) .empty) number
  let (_, out, events) := (Tls.Connection.tls13 own { chance, session }).received record
  return (events.map fun
    | .tls12 own => (shown [own]).headD ""
    | .tls13 (.failed isOurs why) => s!"failed {if isOurs then "ours" else "theirs"} {why.value}"
    | .tls13 _ => "other", out)

/-- spec 069 FR10: what a second reader has found: two extensions of a ClientHello that no ServerHello has (RFC 5246,
7.4.1.4.1); a HelloRequest before the ServerHello and right behind it, which says nothing (RFC 5246, 7.4.1.1 and 7.4.1.2), but
only where TLS 1.2 is offered; and a session that is forgotten whatever ends the first handshake with it (RFC 5246, 7.2.2; RFC
5077, 3.2). -/
def before_the_server_is_known : Bool :=
  let alert (code : UInt8) : Bytes := hex "1503 03 0002 02" ++ ⟨#[code]⟩
  let ends (why : UInt8) (of : Option (List String × Bytes)) : Bool := of == some ([s!"failed ours {why}"], alert why)
  let forgets (why : UInt8) (of : Option (List String × Bytes)) : Bool :=
    of == some (["forget 1", s!"failed ours {why}"], alert why)
  let request := hex "0000 0000"
  let known (hello : Hello) := saidBehind [hello.message] offer (some session)
  ends 47 (saidBehind [({ extensions := usual ++ [ext .signature_algorithms (hex "0002 0403")] } : Hello).message]) &&
    ends 47 (saidBehind [({ extensions := usual ++ [ext .supported_groups (hex "0002 0017")] } : Hello).message]) &&
    (let own := [ext .delegated_credential (hex "0002 0403")]
     ends 47 (saidBehind [({ extensions := usual ++ own } : Hello).message] { offer with others := own })) &&
  saidBehind [request, ({} : Hello).message, certificate] == saidBehind [({} : Hello).message, certificate] &&
    saidBehind [({} : Hello).message, request, certificate] == saidBehind [({} : Hello).message, certificate] &&
    (saidBehind [({} : Hello).message, certificate]).map (·.1) == some ["accepted -", "certificate 1"] &&
    ends 10 (saidBehind [hex "0000 0001 00"]) && ends 10 (saidBehind [certificate]) &&
    ends 10 (saidBehind [request] { offer with
      versions := [0x0304], suites := [.TLS_AES_128_GCM_SHA256], shares := [.x25519], groups := [.x25519] }) &&
  forgets 47 (known { id := hex "0102", suite := .TLS_ECDHE_ECDSA_WITH_AES_128_CBC_SHA }) &&
    forgets 40 (known { id := hex "0102", extensions := [ext .renegotiation_info (hex "00")] }) &&
    forgets 47 (known { id := hex "0102", compression := ⟨1⟩ }) &&
    forgets 70 (known { id := hex "0102", version := { major := 3, minor := 2 } }) &&
    forgets 10 (saidBehind [certificate] offer (some session)) &&
    forgets 50 (saidBehind [hex "0200 0001 03"] offer (some session)) &&
    -- One that is not ended keeps it.
    (known { id := hex "0103" }).map (·.1) == some ["accepted -"]

#guard before_the_server_is_known

/-- spec 069 FR10: a certificate whose key is a compressed point is none for a suite, for a request or in a handshake, as nobody
has said that they take such points (RFC 5246, 7.4.2 and 7.4.6; RFC 8422, 5.6), and the curves stand in a ClientHello only where
a suite is over them (RFC 8422, 4). OpenSSL's client says as little, and its server refuses a P-256 certificate of a client that has
named finite fields only. -/
def points_and_groups : Bool :=
  let compressed : Tls.PeerKey := .ecdsa .secp256r1 (((Curve.publicKey Curves.P256 7).map (Point.encode true)).getD .empty)
  let suite := suite! "TLS_ECDHE_ECDSA_WITH_AES_128_GCM_SHA256"
  let groupsIn (offer : Offer) : Option (Option Bytes) := do
    let (_, hello) ← begun offer
    let .ok { body := .client_hello said, .. } := (Handshake.received .rsa .explicit .rsa 12).parse hello | none
    return extension? .supported_groups (said.extensions.getD [])
  let fixed : Offer := { offer with suites := [.TLS_RSA_WITH_AES_128_CBC_SHA], groups := [.secp256r1, .ffdhe2048] }
  isForSuite suite [.secp256r1] { key := serverPoint } && !isForSuite suite [.secp256r1] { key := compressed } &&
    (schemeFor request serverPoint).isSome && (schemeFor request compressed).isNone &&
    hasPlainPoint (.ed25519 (body 32)) &&
  ((pairOf).map fun own =>
    let own := [certificate, keyExchange, helloDone].foldl Pair.sayMessage own
    (shown (own.with (own.client.certified (.ok { key := compressed }))).events).getLast?) == some (some "failed ours 43") &&
  groupsIn fixed == some none &&
    groupsIn { fixed with suites := [.TLS_DHE_RSA_WITH_AES_128_GCM_SHA256] } == some none &&
    groupsIn { fixed with suites := [.TLS_ECDHE_RSA_WITH_AES_128_GCM_SHA256] } == some (some (hex "0004 0017 0100"))

#guard points_and_groups

/-- spec 069 FR10: nobody asks for the OCSP responses of all certificates (17), as nobody here could go on with what a server says to that; what the
records here follow can be asked for (22, RFC 7366), and so can what changes nothing for this client, such as 24. -/
def answers_that_nobody_follows : Bool :=
  let asks (type : Nat) : Bool := (begun { offer with others := [ext ⟨type⟩ .empty] }).isSome
  !asks 17 && asks 22 && asks 24

#guard answers_that_nobody_follows

/-- spec 069 FR10: a signature of RSASSA-PKCS1-v1_5 whose DigestInfo has no parameters is as good as one with NULL (RFC 5246,
4.7), but for a stack that takes only those with NULL. The two primes are those of `Crypto.Test.Rsa`. -/
def parameters_of_a_digest : Bool :=
  let made := Rsa.ofPrimes (2 ^ 255 - 19) (2 ^ 252 + 27742317777372353535851937790883648493) 65537
  let of (hasNull takesAbsent : Bool) : Option Bool := do
    let (key, _, own) ← made
    let signature ← Rsa.pkcs1Sign own .sha256 (body 100) hasNull
    let signed : DigitallySigned := { algorithm := Tls12.pairOf .rsa_pkcs1_sha256, signature }
    return (checkSigned [.rsa_pkcs1_sha256] (.rsa key) (body 100) signed takesAbsent).isOk
  of true true == some true && of false true == some true && of true false == some true && of false false == some false

#guard parameters_of_a_digest

/-- spec 069 FR10: where the two sides have agreed on shorter records, one that is longer than any with so many bytes is refused
before it is decrypted (RFC 6066, 4), here with a MAC that would be wrong; and no padding makes one longer than the longest that
needs no more (RFC 8449, 4.1). -/
def longest_records : Bool :=
  let direction := writing "TLS_RSA_WITH_AES_128_CBC_SHA"
  -- 512 bytes, a MAC of 20 and at most 256 of padding, in whole blocks behind the vector.
  let with_ (limit size : Nat) : Option String := do
    let own ← connected
    let client := { own.client with reads := some direction, ourLimit := limit }
    let (_, _, events) := client.takeRecord { type := .application_data, version := number, body := body size }
    return (shown events).getLast?.getD ""
  direction.suite.mostProtected 512 == 16 + 784 &&
    (writing "TLS_RSA_WITH_AES_256_CBC_SHA256").suite.mostProtected 512 == 16 + 800 &&
    (writing "TLS_RSA_WITH_AES_128_GCM_SHA256").suite.mostProtected 512 == 8 + 512 + 16 &&
    with_ 512 816 == some "failed ours 22" && with_ 512 800 == some "failed ours 20" &&
    with_ 16384 816 == some "failed ours 20" &&
  (let sizeOf (limit size : Nat) : Option Nat := do
     let own ← connected
     let client := { own.client with writes := some direction, theirLimit := limit, ivs := fun _ => body 16
                                     moreBlocks := 100 }
     let (_, bytes) ← client.write .application_data (body size)
     return bytes.size
   -- The longest record of 512 bytes that has no more padding than it needs has 33 blocks and the vector.
   sizeOf 512 512 == some (5 + 16 + 544) && sizeOf 512 1 == some (5 + 16 + 16 * (2 + 15)) &&
     sizeOf 512 300 == some (5 + 16 + 544) &&
     sizeOf 16384 1 == some (5 + 16 + 16 * (2 + 15)))

#guard longest_records

/-- spec 069 FR10: the examples of the language in RFC 5246, 4: values of its types, as the text writes them. -/
def examples_of_the_language : Bool :=
  let isBoth {α : Type} [DecidableEq α] (codec : Codec α) (value : α) (bytes : Bytes) : Bool :=
    (codec.write value).toOption == some bytes && (codec.parse bytes).toOption == some value
  isBoth Net.Examples12.Example1.codec Net.Examples12.ex1 (hex "01 04") &&
    (Net.Examples12.Taste.codec.write .sweet).toOption == some (hex "0001") &&
    (Net.Examples12.Taste.codec.write .bitter).toOption == some (hex "0004")

#guard examples_of_the_language

end Net.Test.Tls12Rules
