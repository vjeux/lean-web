import Compression.Bytes
import Net.Tls.Datagrams12

/-!
# Records of DTLS 1.2, of OpenSSL and one by one

Four connections between `openssl s_server` and `openssl s_client` of OpenSSL 3.5.9 (29 Sep 2026) on one machine, one for each
way of protection, by way of a relay that wrote down their datagrams: the client says a line, the server says one, and then the
client another one. The master secret is that of the client's `-keylogfile`. In the last one both ends have agreed on a MAC behind
the encryption (RFC 7366), and in the others the server has `-no_etm`. Only the end of the handshake is here, which needs no more than
the keys.
-/

namespace Net.Test.Datagrams12

open Compression (hex)
open Net.Dtls12
open Net.Tls13 (RawRecord)

/-- A connection: its secret, the random values of both sides, and the datagrams of each. -/
structure Connection where
  master : String
  client : String
  server : String
  /-- Those of the client: its ClientKeyExchange with ChangeCipherSpec and Finished, and two lines. -/
  sent : List String
  /-- Those of the server: a HelloVerifyRequest, a ticket, ChangeCipherSpec and Finished, and a line. -/
  received : List String
  /-- Whether both hellos had `encrypt_then_mac`. -/
  isFirst : Bool := false

/-- `ECDHE-ECDSA-AES128-GCM-SHA256`. -/
def gcm : Connection where
  master := "149b1860 07a88ff4 25542b69 559b3c84 ea61054c 0a49573e 7725aab6 b9674fbd 469e2ed9 3242110a f5ab71af 968d36d3"
  client := "3fefb7b2 0b4080dd 14f5eabb 1339e7f1 cec37915 26b2bcba 631b5dfa 501412cc"
  server := "80977280 1f7e4302 9b1a314b 903f9bef cd4e7560 5be7227b e8f03518 543de78f"
  sent := ["
    16fefd00 00000000 00000200 2d100000 21000200 00000000 21200a32 8f619c41 d618f021 07fa83ec 23e0072f 8db37d9f 0a4e4370
    81a1d6a6 297814fe fd000000 00000000 03000101 16fefd00 01000000 00000000 308931a5 966b6767 15fdf781 334cb659 70eccc6e
    43e68347 f1e1a0ae 07ac624f a88a03d8 7bc503c8 909d0353 900d16c7 33", "
    17fefd00 01000000 00000100 2d8931a5 966b6767 16d2cc8c 8451dfad 45593b21 6c5df13e ea22d3e3 e424dcd5 1b067c62 a30e9396
    1b6d2e5c 9704", "
    17fefd00 01000000 00000200 448931a5 966b6767 1754344f 6f4de8f0 b0d4575a ca80cc69 4b11fb1d 113c0758 82c66b11 5bf14db4
    e01bfe4a d1b04b46 b46d233c b9b835b9 f0f93945 32795e8e 0043b052 90"]
  received := ["
    16feff00 00000000 00000000 23030000 17000000 00000000 17feff14 3946dd67 3cbf4528 8275f610 022e6ba6 ef076dd7", "
    16fefd00 00000000 00000800 c2040000 b6000500 00000000 b600001c 2000b0b9 a5a07263 60df960f 655a7bd5 23cc01ed 2cad1e1d
    eb47a3d7 0630159a b9531abc ecc558bd 1e35dbde b5d90fd5 b072cc99 162cfe44 dd460bd8 30319fc8 303d83bb 2b3b37a6 a43d5141
    c8903050 d5d6f082 31939724 163fed5e 6d21ea71 95f7379a 44487306 d2697fdd d4623a01 65d08c80 d6550926 9834da23 7640a610
    dee3cce0 e7530945 76f4331d 79edd7aa 569f4658 ed5b00cc 3cf693cb cd3774d4 280fb10b 6ffecf8c c840a26f a7711260 f7059a", "
    14fefd00 00000000 00000900 010116fe fd000100 00000000 0000303f 972bac06 d5b8c196 e83ab374 631471d1 c76a3b37 ac0a75eb
    83033c28 f0c7f83b 4c6d1c40 d0f311cb e39a1457 37b983", "
    17fefd00 01000000 00000100 2d3f972b ac06d5b8 c292ef33 92be9326 750b4925 ad0c96c6 0e4b61bd 300c49e9 aa8e3ad9 521d4c35
    d480a4fa 4b7e"]

/-- `ECDHE-ECDSA-CHACHA20-POLY1305`. -/
def chaCha20 : Connection where
  master := "4bb68dec afce90fe fdedf873 63b60b91 b47c0a8b d85e5285 ff7a6249 1dc7ddb1 5e5c4a02 2af98fc4 a33d8f1b 15bb8eca"
  client := "1eb653a5 d6fc445b eaa7195e eb6da041 2ba7bdd1 c47a7894 6a9caef4 cf9bebb5"
  server := "1cfe2b90 fa7d5ff8 07f6ae51 6b757134 f0a60e78 7600b0b2 3f06a15e b6bb52dc"
  sent := ["
    16fefd00 00000000 00000200 2d100000 21000200 00000000 212007c1 3ebf87fd 2e287a61 dfc21695 539d05f8 75fffe47 0bff1a0a
    7c635467 282614fe fd000000 00000000 03000101 16fefd00 01000000 00000000 28cb62c4 dd70c1f8 7ae090b7 e701f282 43cd1c26
    7339ac91 f15f266d dbd5c6f3 bb523212 58402501 ae", "
    17fefd00 01000000 00000100 2549d6fd 6ec1edf7 7005a3d4 119d1b76 598a84c1 b602b4b9 27e00b26 25591469 3dc05089 59ad", "
    17fefd00 01000000 00000200 3c1cded7 b4a3475b abf9bf95 ed0ad157 15f85085 815d7afd 4f8c5194 f24a4a6e bc8762ea 3efa6fb4
    229813a9 ec667936 985c7ce0 523c40e9 58bb456d 03"]
  received := ["
    16feff00 00000000 00000000 23030000 17000000 00000000 17feff14 0ed2883e 98553cdb 0fb24ccc 5effad02 b961accb", "
    16fefd00 00000000 00000800 c2040000 b6000500 00000000 b600001c 2000b0a5 cdea8205 0133f842 f76b2761 9c4734ba b35f6d84
    154fdb7f 65a66d93 d803b674 93984933 fd2d4155 8697b692 a53cbc0b c8af50b6 ace6ebd4 5d490d67 cf5c6966 cea13f52 37726607
    8bca4b65 0e9654bd 7340d21e 28ad88d9 af6b0e8f bd1ca164 6dff5100 4ee2674d db89d597 3d55b6bf 5865350c 9375fddb 3b8b9c1c
    257ea91a 9034e501 74d09e34 46573e24 abe2aa3d 944bb536 acdb549c fed12208 b91c3d0f 8bb384e6 65883981 aea2a774 3c2bc0", "
    14fefd00 00000000 00000900 010116fe fd000100 00000000 0000284b 45c1762d 14e96a12 94264040 e3d1a84a 8829e5a7 19e9f3af
    b37d8c95 fb5b0448 70f0c2f2 af7f3c", "
    17fefd00 01000000 00000100 2591f49b 90828e7f 19a71cdd f6aff8a5 ec6ca2b9 cd7d2037 136b80b5 1485e618 ef78a983 7028"]

/-- `ECDHE-ECDSA-AES128-SHA`. -/
def cbc : Connection where
  master := "395f170c c35dfcdc 8c0ad38a 86fc38ad 1393bced 016175a1 00e5f830 ad05a3fd 1e03d71e 9e40f29c f31284aa 51d6d553"
  client := "85a3a777 402626df db7d617d f635b583 71367fe5 94a3548c cd6f89bf 3bb64163"
  server := "1b994ef3 1c6fb065 c406b020 0abc0d5d ba4ef1bd 1bca7444 06a33d00 1096f8a8"
  sent := ["
    16fefd00 00000000 00000200 2d100000 21000200 00000000 2120b12f ef6ad956 7fc7af95 19a06275 52eeb080 2917355a 1a8bf05b
    12d13da3 9d3014fe fd000000 00000000 03000101 16fefd00 01000000 00000000 4069eb0d fe4e317c e85c6d30 d7ce0393 35cace7b
    08509157 8b9197c0 eada5410 e1dfa49d a9e0330f 4f4be513 1cebc7b1 84438a28 26111def 513484a0 ab5f6240 04", "
    17fefd00 01000000 00000100 4023b38c 1e2fbaaa 3ee62f37 a9992992 a9f37b5f f48eb71c 072def53 f9ea7e1c 62ec49f4 0ade2df9
    5a1420b8 8062e0bc f4779430 39858804 1c3a93b4 6e7d3bee a8", "
    17fefd00 01000000 00000200 6018b96e 2e49a4ca b20f13da 14cc3dc9 fd4dde52 88f261d3 e5daa858 a3ec92c5 188b8978 9a0f341c
    0f1f52ef 7b456dc7 137287e1 36111fa4 44dada4e 6f557ac9 4395d6b3 b3d8fcbc 1c59b60c 9b2a2d38 e3a77b8d a55caee3 d82c7cf5
    bb537c63 de"]
  received := ["
    16feff00 00000000 00000000 23030000 17000000 00000000 17feff14 a25b3e4d 12e953eb 4d03bb07 361036be c5267290", "
    16fefd00 00000000 00000800 c2040000 b6000500 00000000 b600001c 2000b02b 042c633d ab09c7e9 bb1b6f00 5824b2d9 42375211
    4de6b7bc 0e0a8628 0604c518 1d674dbb e073cc9d cbd3ab18 397ae71a 1607dfad 93cdd030 013cc86b 4df554d1 67c77aa6 31e8b935
    dc1b1dff 8506f2ab 0f76fc31 3a791b29 90193532 ed4857ea b4a2a6a8 7ac4d12a d3203344 52c2361d 55d1a072 e07c27cd b8878283
    9e090bf7 b6bc7154 e6ff5d76 1dbe9634 447447f0 3d9f3682 859a2e67 cb4d10f1 06be3157 c379e1a2 58c72eef a6a88075 214ae8", "
    14fefd00 00000000 00000900 010116fe fd000100 00000000 0000401b 17366a89 5a5f7dcd 0f69d4a4 9fda79c9 c0cf0100 e71a6492
    afb990e7 d7b37cfb 1ed3f818 f434579c b40a5f97 eea94a0a 8705b8b7 8aa6b222 8d620ca2 45ea1b", "
    17fefd00 01000000 00000100 40bd2f8f 510a0c7e d25ab851 a273522e 375432ff f3cf157f 872ea93d 68fac85b c7fa26a5 e5748580
    1f06ed8f 5b48ad9d bbbb1a97 a0447e95 6ad09c91 f921b048 a4"]

/-- `ECDHE-ECDSA-AES128-SHA` with `encrypt_then_mac`. -/
def encryptedFirst : Connection where
  master := "d690f86d b89daf5e 07bc5abb 58735d77 1f918987 ccf01183 92e6eca5 4fb17de8 06012ecb 1393d78a 644f21e9 a3ec2908"
  client := "a728418d 7395a048 b20cf728 c1a67f3f 35fb9b81 64d5d152 9d3b09c0 7bcb51a5"
  server := "940a4bc5 0ea521f2 64bf3e06 2e5d8236 74bf68ca f7335008 02241488 0c7600f3"
  sent := ["
    16fefd00 00000000 00000200 2d100000 21000200 00000000 212008d5 d084e2f7 8c837bec 23c18546 35eca08f 70da43d0 4c76c1e9
    c7ef4f54 051014fe fd000000 00000000 03000101 16fefd00 01000000 00000000 442e6a88 f184203b 66450976 b7ee434b 6e008483
    b8f97d23 a44dc11c dab646ad ac199364 5f47915a a29d1d17 1cd86019 48f28060 2226326c 306df02e 1b0a8795 b017c5ca 0f", "
    17fefd00 01000000 00000100 445029a6 7dda597c f24a6525 df8f8746 80e14f0b d9a2e45b 3abb1385 76a66444 a5fa8a12 9beaf682
    5325da62 19633e0e 45af3fb3 988139c7 598ff74d 37b1d31d a825363a 8e", "
    17fefd00 01000000 00000200 54754a9f e623f2df 8020b512 3d71c999 69dc8169 2a1603a0 523c70f9 57e8c29b c9248393 f13d43c9
    6c56089e 4ca24413 2f9010dc f5082631 38b03522 e4e4202a 863d135a 5b3cfa92 4f31e40f 6074520f 6f2c27a6 4d"]
  received := ["
    16feff00 00000000 00000000 23030000 17000000 00000000 17feff14 681588e3 d5fb045e 5520fa45 2ecaf7fa 1d808175", "
    16fefd00 00000000 00000800 c2040000 b6000500 00000000 b600001c 2000b01c 084b70a2 4c640b79 412dcb60 8d8922d5 ecfd7738
    2d5bcab2 00d26c4d 4a9cef9a c136ddb2 36423602 44bcf591 ed952bfb dbafd2ab 2fe5b010 f7845082 12f0ac42 2af6735c 60dce8b4
    a33b8a58 3de9de36 300a333b 2deccc9c 3da536da d7ed12a8 9c4047d6 b77d7bab debe040b cd274664 7ffc5300 0c22cc20 62146ebb
    2a1a2d76 2c626a63 1d64b682 c60f17b9 f132ec62 42d66fa1 4b88eac8 50ee4406 617432e7 c45470f5 12c444d7 5b45d9fe 7acfc2", "
    14fefd00 00000000 00000900 010116fe fd000100 00000000 000044d2 be8a6e2d fc451c65 e2d56256 fb2fa973 acabe0ef a332fe9b
    81bc48fb fe310d11 5817d3ff 30645dcc 7845d553 5721446b 66cbd6e4 29630c51 23475e98 b60c43ea 4e5013", "
    17fefd00 01000000 00000100 44efdaa4 0297de9e 7dc4659b 340ad83a 2962846e e2bae23f 42a6a605 19f8d562 a67878fa 83c40cb2
    d9304dbd dd26ae8d 344ef0e0 750e1f2a 2a84abe5 943f5aad ab628bbd 8f"]
  isFirst := true

/-- Bytes in groups of digits. -/
def bytesOf (digits : String) : Bytes := (Compression.hex? digits).getD .empty

/-- The directions of a connection, the client's first. -/
def Connection.directions (own : Connection) (suite : String) : Option (Tls12.Direction × Tls12.Direction) := do
  let suite ← Tls12.Suite.named suite
  let (client, server) := suite.keys (bytesOf own.master) (bytesOf own.client) (bytesOf own.server)
  return ({ suite, keys := { client with encryptsFirst := own.isFirst } }, { suite, keys := { server with encryptsFirst := own.isFirst } })

/-- The connections with their suites. -/
def connections : List (String × Connection) :=
  [("TLS_ECDHE_ECDSA_WITH_AES_128_GCM_SHA256", gcm), ("TLS_ECDHE_ECDSA_WITH_CHACHA20_POLY1305_SHA256", chaCha20),
    ("TLS_ECDHE_ECDSA_WITH_AES_128_CBC_SHA", cbc), ("TLS_ECDHE_ECDSA_WITH_AES_128_CBC_SHA", encryptedFirst)]

/-- What a side has said under its keys, in the order of these datagrams: each record is read once behind all before it, with the
keys of the next epoch from its ChangeCipherSpec on. -/
def readAll (direction : Tls12.Direction) (datagrams : List String) : List (Nat × Read) :=
  ((datagrams.flatMap fun digits => recordsOf (bytesOf digits)).foldl (fun (own, out) record =>
    let own := if record.epoch = 1 && own.epoch = 0 then { epoch := 1, direction := some direction : Reads } else own
    let (own, read) := own.take record (fun version => version = number || version = 0xfeff)
    (own, out ++ [(record.raw.type.value, read)])) (({} : Reads), [])).2

/-- The lines that a side has said, which are its application data. -/
def linesOf (all : List (Nat × Read)) : List String :=
  all.filterMap fun
    | (23, .content _ bytes) => String.fromUTF8? bytes
    | _ => none

/-- spec 069 FR10: records of OpenSSL open with the keys of the connection, the number of each being its epoch and its sequence
number (RFC 6347, 4.1.2.1; RFC 7905, 2; RFC 7366, 3): Finished has twelve bytes behind its header of twelve, and the lines are those that
were said. Nothing is thrown away. -/
def records_of_openssl : Bool :=
  connections.all fun (suite, own) => (own.directions suite).any fun (client, server) =>
    let sent := readAll client own.sent
    let received := readAll server own.received
    sent.map (·.1) == [22, 20, 22, 23, 23] && received.map (·.1) == [22, 22, 20, 22, 23] &&
      (sent ++ received).all (·.2 != .discarded) &&
      linesOf sent == ["a line of the client\n", "another one, which is longer than the first\n"] &&
      linesOf received == ["a line of the server\n"] &&
      (sent[2]?).any (fun | (_, .content _ bytes) => bytes.extract 0 12 == hex "14 00000c 0003 000000 00000c" && bytes.size == 24
                          | _ => false)

#guard records_of_openssl

/-- spec 069 FR10: a record of OpenSSL is written again as it was, with the initialization vector that it had: all of a datagram
with ChaCha20, whose nonce is the number of the record (RFC 7905, 2), and all of one in CBC mode, where the version is in the MAC
(RFC 6347, 4.1.2.1). OpenSSL counts the explicit part of a nonce from a random number, and here it is the number of the record
(RFC 5288, 3), so of these records the header and the size are the same. -/
def records_are_written_again : Bool :=
  let writes (direction : Tls12.Direction) (name : String) (record : Record) : Option Bytes := do
    let direction := if record.epoch = 0 then none else some direction
    let own : Writes := { epoch := record.epoch, direction, next := record.sequence }
    let (_, read) := ({ epoch := record.epoch, direction } : Reads).take record (fun _ => true)
    let .content type bytes := read | none
    let iv := if name.contains "CBC" then record.raw.body.extract 0 16 else .empty
    let (after, out) ← own.seal type bytes iv record.raw.version
    guard (after.next = record.sequence + 1 && out.size = own.sizeOf bytes.size)
    return out
  connections.all fun (suite, own) => (own.directions suite).any fun (client, server) =>
    [(client, own.sent), (server, own.received)].all fun (direction, datagrams) => datagrams.all fun digits =>
      let all := recordsOf (bytesOf digits)
      -- Without its protection each record is what stood in the datagram.
      all.foldl (fun out record => out ++ (record.write.getD .empty)) .empty == bytesOf digits &&
        all.all fun record => (writes direction suite record).any fun out => record.write.any fun was =>
          if suite.contains "GCM" && record.epoch = 1 then out.extract 0 13 == was.extract 0 13 && out.size = was.size
          else out == was

#guard records_are_written_again

/-- The first line of the client in a connection, and how it is read. -/
def Connection.line (own : Connection) (suite : String) : Option (Reads × Record) := do
  let (client, _) ← own.directions suite
  let record ← (recordsOf (bytesOf (own.sent[1]?.getD "")))[0]?
  return ({ epoch := 1, direction := some client }, record)

/-- spec 069 FR10: what is thrown away without a word (RFC 6347, 4.1.2.6 and 4.1.2.7): a record that came before, one of another
epoch or version, and one with a bit changed at any place; the connection goes on, and each that does not open is counted. The
window stays as it is until a record is right (RFC 6347, 4.1.2.6). -/
def records_are_thrown_away : Bool :=
  connections.all fun (suite, own) => (own.line suite).any fun (reads, record) =>
    let isGone (reads : Reads) (record : Record) (failures : Nat) : Bool :=
      let (after, read) := reads.take record
      read == .discarded && after.window == reads.window && after.failures = failures
    let (after, read) := reads.take record
    read != .discarded && isGone after record 0 && isGone { reads with epoch := 0 } record 0 &&
      isGone { reads with epoch := 2 } record 0 &&
      isGone reads { record with raw := { record.raw with version := 0x0303 } } 0 &&
      isGone reads { record with sequence := 2 } 1 && isGone reads { record with raw := { record.raw with type := .alert } } 1 &&
      isGone reads { record with raw := { record.raw with body := .empty } } 1 &&
      (List.range record.raw.body.size).all (fun i =>
        isGone reads { record with raw := { record.raw with
          body := record.raw.body.set! i ((record.raw.body[i]?.getD 0) ^^^ 0x01) } } 1) &&
      -- What is wrong does not hide what is behind it in the same datagram, nor does the beginning of a record at its end.
      (let wrong := { record with raw := { record.raw with body := record.raw.body.set! 0 0 }, sequence := 3 }
       let datagram := (wrong.write.getD .empty) ++ (record.write.getD .empty) ++ hex "17fefd 0001 000000000004 0020 01"
       recordsOf datagram == [wrong, record] && recordsOf (datagram.extract 1 datagram.size) != [wrong, record] &&
         recordsOf .empty == [])

#guard records_are_thrown_away

/-- spec 069 FR10: when a key is spent by what does not open: at 2^28 records with AES-GCM (RFC 9325, 4.4) and 2^36 with ChaCha20
(RFC 9147, 4.5.3) the connection ends, and one record earlier it does not; and how long a content may be, which counts only for a
record that is right (RFC 6066, 4). -/
def failures_end_a_connection : Bool :=
  let after (own : Connection) (suite : String) (failures : Nat) : Option Read := do
    let (reads, record) ← own.line suite
    return ({ reads with failures }.take { record with sequence := 9 }).2
  after gcm "TLS_ECDHE_ECDSA_WITH_AES_128_GCM_SHA256" (2 ^ 28 - 2) == some .discarded &&
    after gcm "TLS_ECDHE_ECDSA_WITH_AES_128_GCM_SHA256" (2 ^ 28 - 1) == some (.failed .bad_record_mac) &&
    after chaCha20 "TLS_ECDHE_ECDSA_WITH_CHACHA20_POLY1305_SHA256" (2 ^ 36 - 2) == some .discarded &&
    after chaCha20 "TLS_ECDHE_ECDSA_WITH_CHACHA20_POLY1305_SHA256" (2 ^ 36 - 1) == some (.failed .bad_record_mac) &&
    after cbc "TLS_ECDHE_ECDSA_WITH_AES_128_CBC_SHA" (2 ^ 40) == some .discarded &&
  connections.all fun (suite, own) => (own.line suite).any fun (reads, record) =>
    -- The line has 21 bytes.
    let of (limit : Nat) (record : Record) : Read := (reads.take record (limit := limit)).2
    of 21 record == .content .application_data "a line of the client\n".toUTF8 && of 20 record == .failed .record_overflow &&
      of 20 { record with sequence := 9 } == .discarded

#guard failures_end_a_connection

/-- spec 069 FR10: the window (RFC 6347, 4.1.2.6): 64 numbers up to the highest one that was right, each of them once, and none
before them. -/
def windows : Bool :=
  let own := ([100, 90, 99] : List Nat).foldl Dtls.Window.add {}
  own.isNew 101 && own.isNew 5000 && !own.isNew 100 && !own.isNew 90 && own.isNew 98 && own.isNew 37 && !own.isNew 36 &&
    -- One far ahead moves the window past all others.
    !(own.add 1000).isNew 936 && (own.add 1000).isNew 937 && (own.add 1000).seen == [1000] && ({} : Dtls.Window).isNew 0 &&
    !(({} : Dtls.Window).add 0).isNew 0 && (({} : Dtls.Window).add 0).isNew 1

#guard windows

/-- spec 069 FR10: how records are written: the last number of an epoch, and the last epoch (RFC 6347, 4.1); nothing of the
application without keys; and how much fits into a datagram, whatever its size is (RFC 6347, 4.1.1): a content of `room` bytes
does, and one byte more does not, unless the peer takes no more (RFC 8449, 4). -/
def writing_of_records : Bool :=
  let zeros (n : Nat) : Bytes := ⟨Array.replicate n 0⟩
  let plain : Writes := {}
  (plain.seal .handshake (zeros 5) .empty).map (·.2) == some (hex "16 fefd 0000 000000000000 0005 0000000000") &&
    ({ next := 258 : Writes }.seal .handshake (zeros 1) .empty).map (fun (after, bytes) => (after.next, bytes)) ==
      some (259, hex "16 fefd 0000 000000000102 0001 00") &&
    (plain.seal .handshake (zeros 16384) .empty).isSome && (plain.seal .handshake (zeros 16385) .empty).isNone &&
    (plain.seal .application_data (zeros 5) .empty).isNone &&
    ({ next := 2 ^ 48 - 1 : Writes }.seal .alert (zeros 2) .empty).isSome &&
    ({ next := 2 ^ 48 : Writes }.seal .alert (zeros 2) .empty).isNone && plain.room 100 16384 == 87 && plain.room 100 50 == 50 &&
  connections.all fun (suite, own) => (own.directions suite).any fun (client, _) =>
    let own : Writes := { epoch := 1, direction := some client }
    (plain.change client).any (fun next => next.epoch = 1 && next.next = 0) &&
      ({ epoch := 65534 : Writes }.change client).any (·.epoch = 65535) && ({ epoch := 65535 : Writes }.change client).isNone &&
      (List.range 90).all (fun size => (own.seal .application_data (zeros size) (zeros 16)).any (·.2.size = own.sizeOf size)) &&
      (List.range 300).all (fun datagram =>
        let room := own.room datagram 16384
        if datagram < own.sizeOf 0 then room = 0 else own.sizeOf room ≤ datagram && datagram < own.sizeOf (room + 1)) &&
      own.room 1500 64 == 64 && !{ own with next := 23726565 }.isSpent &&
      { own with next := 23726566 }.isSpent == suite.contains "GCM" &&
      { own with next := 2 ^ 48 - 1 }.isSpent == suite.contains "GCM" && { own with next := 2 ^ 48 }.isSpent

#guard writing_of_records

end Net.Test.Datagrams12
