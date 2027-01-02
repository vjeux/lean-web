import Crypto.Encoding.Pem
import NodeHost.Openssl.Bio
import NodeHost.Openssl.Ciphers

/-!
# PEM: octets in a text, with a label

What a block is comes from RFC 7468, by `Crypto.Encoding.Pem`: its boundaries, its labels, its base 64, and that lines end with CRLF, CR or LF. What a caller sees of it is by `PEM_bytes_read_bio(3)` and `PEM_read_bio_PrivateKey(3)`.
What these leave open is as in [`crypto/pem/pem_lib.c`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/pem/pem_lib.c): the errors, how long lines are behind an empty one, the headers that RFC 7468
doesn't permit and the library reads, and which labels count as others. Where the library reads a text otherwise than RFC 7468 says, `DIFFERENCES.md` has it.
-/

namespace NodeHost.Openssl.Pem

open Node.Cpp (M Ptr load store alloc unsupported)
open Node.Cpp.Library (bytesFrom bytesAt)
open Crypto.Encoding (base64)

/-- `ERR_LIB_PEM` and its reasons. -/
def ofPem : Nat := 9
def badBase64 : Nat := 100
def badDecrypt : Nat := 101
def badEnd : Nat := 102
def badVector : Nat := 103
def badPassword : Nat := 104
def notDekInfo : Nat := 105
def notEncrypted : Nat := 106
def notProcType : Nat := 107
def noStart : Nat := 108
def shortHeader : Nat := 112
def unknownEncryption : Nat := 114
def missingVector : Nat := 129
def unexpectedVector : Nat := 130

/-! ## Lines -/

/-- What has come from a BIO and is in no line yet, and whether the line before ended with CR, for an LF behind that is a part of its end. -/
structure Reader where
  behind : List UInt8 := []
  isBehindCr : Bool := false

/-- The last boundary of a block has 14 characters at least, so with as many at once nothing behind it is taken from the BIO, as long as they come one by one behind a hyphen. -/
def atOnce : Nat := 14

/-- Behind a CR at the end of what has come: an LF there is a part of the same end, `eol = CRLF / CR / LF` (RFC 7468, 3), and anything else stays. Nobody can look into a BIO of a kind that the library doesn't have, so there an LF
stays too, and is an empty line for who reads on. Gives whether one can still come. -/
def takeLf (asked : Asked) (bio room : Ptr) : M Bool := do
  if ← Bio.isOwn bio then return true
  if ← Bio.isFile bio then
    let file ← Bio.data bio
    let place ← C.ftell file
    if (← Bio.line asked bio room 2) == 1 && (← load UInt8 room) != 10 then let _ ← C.fseek file place 0
  else
    let (from_, _) ← Bio.sides bio
    let own ← Bio.bufferAt from_
    if own.length ≠ 0 then if (← load UInt8 own.data) == 10 then let _ ← Bio.line asked bio room 2
  return false

/-- The next line without its end, or nothing where no byte is left. Of a longer one than `most` bytes it is the first part. -/
def line (asked : Asked) (bio room : Ptr) (most : Option Nat) (own : Reader) (read : List UInt8) (count : Nat) : M (Option (List UInt8) × Reader) := do
  match own.behind with
  | c :: more =>
    if c == 10 && own.isBehindCr && read.isEmpty then line asked bio room most { behind := more } read count
    else if c == 10 || c == 13 then
      let isBehindCr ← if c == 13 && more.isEmpty then takeLf asked bio room else pure (c == 13)
      return (some read.reverse, { behind := more, isBehindCr })
    else
      let own : Reader := { behind := more }
      if most.any (count + 1 ≥ ·) then return (some (c :: read).reverse, own)
      line asked bio room most own (c :: read) (count + 1)
  | [] =>
    let n := if read.contains 45 then 1 else atOnce
    let n := match most with
      | some most => min n (most - count)
      | none => n
    let n ← Bio.line asked bio room (Int32.ofNat (n + 1))
    if n ≤ 0 then return (if read.isEmpty then none else some read.reverse, own)
    line asked bio room most { own with behind := ← bytesFrom room n.toNatClampNeg } read count
  partial_fixpoint

def charactersOf (own : List UInt8) : List Char := own.map fun c => Char.ofNat c.toNat

/-- Without the spaces and control characters at its end. RFC 7468 has blanks there, and the library any of these. -/
def trimmed (own : List UInt8) : List UInt8 := (own.reverse.dropWhile (· ≤ 32)).reverse

/-- The label of a line that is a boundary: "Textual encoding begins with a line comprising "-----BEGIN ", a label, and "-----"" (RFC 7468, 2). -/
def boundary? (word : String) (own : List UInt8) : Option String :=
  Crypto.Encoding.Pem.boundaryLine? word (charactersOf (trimmed own))

/-! ## Blocks -/

/-- Where a block is: what its lines are is open up to the first empty one, or up to one with a colon, which makes all of them headers. -/
inductive Part where
  | open | headers | data
deriving DecidableEq

structure Block where
  label : String
  part : Part := .open
  /-- The lines so far that are headers or data, the last one first. -/
  lines : List (List UInt8) := []
  headers : List (List UInt8) := []
  /-- Behind an empty line that stands before all data the lines have 64 characters, and only the last one has fewer. -/
  isNarrow : Bool := false
  isLast : Bool := false

/-- The first line of the next block, with its label. A mark of the order of bytes can stand before the first line that is looked at. -/
def start (asked : Asked) (bio room : Ptr) (isFirst : Bool) (own : Reader) : M (Option String × Reader) := do
  match ← line asked bio room none own [] 0 with
  | (none, own) => do
    raise ofPem noStart
    return (none, own)
  | (some now, own) =>
    let now := if isFirst && now.take 3 == [0xEF, 0xBB, 0xBF] then now.drop 3 else now
    match boundary? "BEGIN" now with
    | some label => return (some label, own)
    | none => start asked bio room false own
  partial_fixpoint

/-- The rest of a block, up to its last line. Another first line begins another one, for what is between the boundaries is base 64. -/
def inside (asked : Asked) (bio room : Ptr) (block : Block) (own : Reader) : M (Option Block × Reader) := do
  let refuse (own : Reader) : M (Option Block × Reader) := do
    raise ofPem badEnd
    return (none, own)
  match ← line asked bio room (if block.isNarrow then some 254 else none) own [] 0 with
  | (none, own) => refuse own
  | (some now, own) =>
    if let some label := boundary? "BEGIN" now then inside asked bio room { label } own
    else if let some label := boundary? "END" now then if label == block.label then return (some block, own) else refuse own
    else
      let now := trimmed now
      if now.isEmpty then
        let next : Block := match block.part with
          | .open => { block with part := .data, isNarrow := block.lines.isEmpty }
          | .headers => { block with part := .data, isNarrow := true, headers := block.lines, lines := [] }
          | .data => block
        inside asked bio room next own
      else if block.isNarrow && now.length > 64 then return (none, own)
      else if block.isNarrow && block.isLast then refuse own
      else
        let part := if block.part = .open && now.contains 58 then .headers else block.part
        inside asked bio room { block with part, lines := now :: block.lines, isLast := block.isNarrow && now.length < 64 } own
  partial_fixpoint

/-- "[P]arsers SHOULD ignore whitespace and other non-base64 characters" (RFC 7468, 2), and the library takes bits behind the last octet that are not 0. -/
def octetsOf (own : List (List UInt8)) : Option ByteArray :=
  let isData (c : Char) : Bool := c = '=' || base64.alphabet.contains c
  let written := (own.reverse.flatMap charactersOf).filter isData
  base64.decode (String.ofList written) { takesBits := true }

/-! ## Labels that count as others -/

/-- Whether a block with a label is one that somebody has asked for (`check_pem`), "such as a file containing X509 CERTIFICATE" (PEM_bytes_read_bio(3)). A kind of key stands before `PRIVATE KEY` or `PARAMETERS`
when it has an older form for these ([`crypto/asn1/standard_methods.h`](https://github.com/openssl/openssl/blob/938b2b47eb2a7c2d12fd0f23aa14b560249883ca/crypto/asn1/standard_methods.h)). -/
def counts (label wanted : String) : Bool :=
  label == wanted || ((others.lookup wanted).getD []).contains label
where
  others : List (String × List String) := [
    ("ANY PRIVATE KEY", ["ENCRYPTED PRIVATE KEY", "PRIVATE KEY", "RSA PRIVATE KEY", "DSA PRIVATE KEY", "EC PRIVATE KEY"]),
    ("PARAMETERS", ["DH PARAMETERS", "X9.42 DH PARAMETERS", "DSA PARAMETERS", "EC PARAMETERS"]),
    ("DH PARAMETERS", ["X9.42 DH PARAMETERS"]), ("CERTIFICATE", ["X509 CERTIFICATE"]), ("CERTIFICATE REQUEST", ["NEW CERTIFICATE REQUEST"]),
    ("TRUSTED CERTIFICATE", ["CERTIFICATE", "X509 CERTIFICATE"]), ("PKCS7", ["CERTIFICATE", "PKCS #7 SIGNED DATA"]), ("CMS", ["CERTIFICATE", "PKCS7"])]

/-! ## Encrypted data -/

/-- A cipher, by its place among the older ones, with its vector. -/
abbrev Encryption := Nat × ByteArray

def isBlank (c : Char) : Bool := c = ' ' || c = '\t'

/-- What is behind a word, when the text begins with it. -/
def behind? (word : String) (own : List Char) : Option (List Char) := if word.toList.isPrefixOf own then some (own.drop word.length) else none

/-- The line `Proc-Type` has the version and how the data are protected, and `DEK-Info` has two values with a comma between them, "the encryption algorithm name as used by EVP_get_cipherbyname() and an initialization
vector used by the cipher encoded as a set of hexadecimal digits" (PEM_read_bio_PrivateKey(3)), by `PEM_get_EVP_CIPHER_INFO`. The outer `none` is a refusal. -/
def encryptionOf (headers : List (List UInt8)) : M (Option (Option Encryption)) := do
  if headers.isEmpty then return some none
  let refuse (reason : Nat) : M (Option (Option Encryption)) := do
    raise ofPem reason
    return none
  let text := headers.reverse.flatMap fun line => charactersOf line ++ ['\n']
  let some rest := behind? "Proc-Type:" text | return ← refuse notProcType
  let some rest := behind? "4," (rest.dropWhile isBlank) | return none
  let some rest := behind? "ENCRYPTED" (rest.dropWhile isBlank) | return ← refuse notEncrypted
  if !(rest.head?.any fun c => isBlank c || c = '\r' || c = '\n') then return ← refuse notEncrypted
  -- No line has blanks at its end any more.
  let some rest := behind? "\n" rest | return ← refuse shortHeader
  let some rest := behind? "DEK-Info:" rest | return ← refuse notDekInfo
  let rest := rest.dropWhile isBlank
  let name := rest.takeWhile fun c => !isBlank c && c != ','
  let some i ← olderBy .cipher olderCipherPlaces (String.ofList name) | return ← refuse unknownEncryption
  let rest := (rest.drop name.length).dropWhile isBlank
  let size := (← Ciphers.vectorSize (constant olderCipher i)).toNatClampNeg
  if size = 0 then return ← if rest.head? == some ',' then refuse unexpectedVector else pure (some (some (i, .empty)))
  let some rest := behind? "," rest | return ← refuse missingVector
  let digits := (rest.take (2 * size)).filterMap fun c => "0123456789abcdef".toList.idxOf? c.toLower
  if digits.length < 2 * size then return ← refuse badVector
  let octets := (List.range size).map fun k => UInt8.ofNat (16 * digits[2 * k]! + digits[2 * k + 1]!)
  return some (some (i, toBytes octets))

/-- "D_i = HASH^count(D_(i-1) || data || salt)" (EVP_BytesToKey(3)) with MD5 and a count of 1, as many as the key has octets. -/
def keyFrom (password salt : ByteArray) (size : Nat) : ByteArray :=
  let rec go : Nat → (last all : ByteArray) → ByteArray
    | 0, _, all => all
    | fuel + 1, last, all => if all.size ≥ size then all else
      let next := Crypto.Hash.md5.digest (last ++ password ++ salt)
      go fuel next (all ++ next)
  (go size .empty .empty).extract 0 size

/-- `PEM_BUFSIZE` -/
def roomForPassword : Nat := 1024

/-- The password: from the function of the caller, or without one its last argument as a text (`PEM_def_callback`). -/
def passwordFrom (asked : Asked) (f own : Ptr) : M (Option ByteArray) := do
  if f == .null then
    if own == .null then unsupported "a password that the library asks for at a terminal"
    return some (toBytes ((← bytesAt own).take roomForPassword))
  let to_ ← alloc roomForPassword
  let n ← asked.password f to_ (Int32.ofNat roomForPassword) 0 own
  let given ← if n < 0 then pure none else some <$> readBytes to_ n.toNatClampNeg
  Node.Cpp.free to_
  return given

/-- `PEM_do_header`: "[B]ytes of the salt are used (regardless of the size of the initialization vector)", which are 8, and the vector is 0 behind its end. -/
def decrypt (asked : Asked) (own : Encryption) (data : ByteArray) (f argument : Ptr) : M (Option ByteArray) := do
  let (i, vector) := own
  let some password ← passwordFrom asked f argument
    | raise ofPem badPassword
      return none
  let cipher := constant olderCipher i
  let key := keyFrom password ((vector ++ toBytes (List.replicate 8 0)).extract 0 8) (← Ciphers.keySize cipher).toNatClampNeg
  let (state, isRight) ← Ciphers.beginOn {} cipher (some fun _ => pure key) (some fun _ => pure vector) 0
  if isRight then
    let (state, first) ← Ciphers.updateOn state (some data) data.size true
    if let some (first, _) := first then
      if let (_, some (last, _)) ← Ciphers.finalOn state then return some (first ++ last)
  raise ofPem badDecrypt
  return none

/-! ## What the program calls -/

/-- The next block that counts as a label, with its own label and its octets. -/
def next (asked : Asked) (bio room : Ptr) (wanted : String) (f argument : Ptr) (own : Reader) : M (Option (String × ByteArray)) := do
  let (some label, own) ← start asked bio room true own | return none
  let (some block, own) ← inside asked bio room { label } own | return none
  if !counts block.label wanted then next asked bio room wanted f argument own
  else
    let (headers, data) := if block.part = .headers then (block.lines, []) else (block.headers, block.lines)
    let some octets := octetsOf data
      | raise ofPem badBase64
        return none
    if octets.size = 0 then return none
    let some encryption ← encryptionOf headers | return none
    match encryption with
    | none => return some (block.label, octets)
    | some encryption => return (← decrypt asked encryption octets f argument).map (block.label, ·)
  partial_fixpoint

/-- The next block for a label. When there is none the error says what was looked for. -/
def read (asked : Asked) (bio : Ptr) (wanted : String) (f argument : Ptr) : M (Option (String × ByteArray)) := do
  let room ← alloc 16
  let found ← next asked bio room wanted f argument {}
  Node.Cpp.free room
  if found.isNone && reasonOf (← peek) = noStart then onLatest fun own => if own.code == packed ofPem noStart then { own with text := asText s!"Expecting: {wanted}" } else own
  return found

/-- `PEM_bytes_read_bio(3)`: "The caller must free the storage pointed to by" what it gives, the label as well as the octets. -/
def bytes (asked : Asked) (data size name wanted bio f argument : Ptr) : M Int32 := do
  let some (label, octets) ← read asked bio (← C.pathAt wanted) f argument | return 0
  let to_ ← newMemory (UInt64.ofNat octets.size)
  putBytes to_ octets
  store data to_
  store size (Int64.ofNat octets.size)
  if name != .null then store name (← C.newText label)
  return 1

end NodeHost.Openssl.Pem
