import Crypto.Cms.SigningCertificate

/-!
# Messages of the Time-Stamp Protocol

What a program sends to a Time Stamping Authority, and what comes back (RFC 3161, 2.4): "In order to associate a datum with a particular point in time, a Time Stamp Authority (TSA) may need to be used. This Trusted Third Party provides a "proof-of-existence" for this particular datum at an instant in time" (RFC 3161, 1). Each message is read and written by DER with
the module of RFC 3161, C. What a token is worth is in `Crypto.Tsp.Accept`.
-/

namespace Crypto.Tsp

open Crypto.Asn1 Crypto.Ber
open Crypto.Pkix hiding Attribute attributeOf Content
open Crypto.Cms (SignedData Message)

/-- The module with those that it imports from, which are newer editions of them: `PKIFreeText` is from that of RFC 5912, 11. [RFC 3161: C/9] -/
def modules : Thunk Spec := .mk fun _ => specByNames ["PKIXTSP", "PKIX1Explicit88", "PKIX1Implicit88"] [("CryptographicMessageSyntax2004", "CryptographicMessageSyntax"), ("PKIXCMP-2009", "PKIXCMP")]

def readType (type : String) (own : ByteArray) (rules : Rules := .distinguished) : Result Val := do read? modules.get rules (← modules.get.type? "PKIXTSP" type) own
def writeType (type : String) (own : Val) : Result ByteArray := writeAs modules.get "PKIXTSP" type own

/-- `id-ct-TSTInfo`, "an object identifier that uniquely specifies the content type" (RFC 3161, 2.4.2). [RFC 3161: 2.4.2/35] -/
def idTstInfo : List Nat := [1, 2, 840, 113549, 1, 9, 16, 1, 4]

/-- The attribute of a signature that has a stamp on it, `id-aa-timeStampToken` (RFC 3161, A). [EN 319 122-1: 5.3/7, 8; RFC 3161: A/4] -/
def idTimeStampToken : List Nat := [1, 2, 840, 113549, 1, 9, 16, 2, 14]

/-! ## What is stamped, and when -/

/-- MessageImprint: "the hash of the datum to be time-stamped", with the identifier of the hash function; "[i]ts length MUST match the length of the hash value for that algorithm (e.g., 20 bytes for SHA-1 or 16 bytes for MD5)" (RFC 3161, 2.4.1). -/
structure Imprint where
  algorithm : AlgorithmIdentifier
  /-- [RFC 3161: 2.4.1/5] -/
  digest : ByteArray
deriving DecidableEq

def Imprint.of (data : ByteArray) (hash : Rsa.DigestAlgorithm := .sha256) : Imprint := { algorithm := { algorithm := hash.oid, parameters := some nullParameters }, digest := hash.hash.digest data }

/-- The hash function of an imprint, if it is one that is here and its digest has the right length. -/
def Imprint.hash (own : Imprint) : Result Rsa.DigestAlgorithm := do
  let hash ← Cms.messageDigestOf own.algorithm
  -- [RFC 3161: 2.4.1/6]
  if own.digest.size ≠ hash.hash.outputSize then throw ⟨"RFC 3161, 2.4.1", "the digest has another length than those of its hash function"⟩
  return hash

def imprintOf (own : Val) : Result Imprint := do
  return { algorithm := ← algorithmOf (← part own "hashAlgorithm"), digest := ← octets (← part own "hashedMessage") }

def Imprint.value (own : Imprint) : Val := .components [("hashAlgorithm", algorithmValue own.algorithm), ("hashedMessage", .octets own.digest)]

/-- Whether two imprints are of the same data by the same function. Parameters that are absent and ones that are NULL say the same (RFC 5754, 2). -/
def Imprint.same (own other : Imprint) : Bool :=
  let plain (own : AlgorithmIdentifier) : AlgorithmIdentifier := if own.parameters = some nullParameters then { own with parameters := none } else own
  plain own.algorithm = plain other.algorithm && own.digest = other.digest

/-- "genTime is the time at which the time-stamp token has been created by the TSA. It is expressed as UTC time", with a fraction of its second, whose digits are kept, if there is one: "The ASN.1 GeneralizedTime syntax can include fraction-of-second details" (RFC 3161, 2.4.2). -/
structure StampTime where
  /-- [RFC 3161: 2.4.2/58] -/
  second : Moment
  fraction : List Nat := []
deriving DecidableEq

/-- "GeneralizedTime values MUST include seconds", and "[t]he syntax is: YYYYMMDDhhmmss[.s...]Z"; "[t]he encoding MUST terminate with a "Z"", and the fraction "MUST omit all trailing 0's" (RFC 3161, 2.4.2). -/
def stampTimeOf (own : Val) : Result StampTime := do
  let wrong {α : Type} : Result α := throw ⟨"RFC 3161, 2.4.2", "this is no time in UTC with its seconds"⟩
  let .string codes := own | wrong
  -- [RFC 3161: 2.4.2/68, 70, 72]
  let some time := GeneralTime.read false (codes.map Char.ofNat) | wrong
  -- [RFC 3161: 2.4.2/65, 72]
  let (some minute, some second) := (time.clock.minute, time.clock.second) | wrong
  -- [RFC 3161: 2.4.2/65, 67, 72]
  if time.clock.zone != .utc || time.clock.fraction.getLast? = some 0 then wrong
  -- [RFC 3161: 2.4.2/62]
  return { second := momentAt time.year time.month time.day time.clock.hour minute second, fraction := time.clock.fraction }

/-- The value of a time, whose zeros at the end of a fraction go: "if the elements correspond to 0, they MUST be wholly omitted, and the decimal point element also MUST be omitted" (RFC 3161, 2.4.2). -/
def StampTime.value (own : StampTime) : Val :=
  let fraction := (own.fraction.reverse.dropWhile (· = 0)).reverse
  -- [RFC 3161: 2.4.2/70]
  match timeValue own.second with
  -- [RFC 3161: 2.4.2/64]
  | .string codes => if fraction.isEmpty then .string codes else .string (codes.dropLast ++ [0x2E] ++ fraction.map (0x30 + ·) ++ [0x5A])
  | own => own

/-- "accuracy represents the time deviation around the UTC time contained in GeneralizedTime", "in seconds, milliseconds (between 1-999) and microseconds (1-999)"; "[i]f either seconds, millis or micros is missing, then a value of zero MUST be taken for the missing field" (RFC 3161, 2.4.2): here in microseconds. -/
abbrev Accuracy := Nat

def accuracyOf (own : Val) : Result Accuracy := do
  let one (name : String) (isIn : Nat → Bool := fun n => 1 ≤ n && n ≤ 999) : Result Nat := do
    -- [RFC 3161: 2.4.2/74, 75]
    let some n ← optional own name natural | return 0
    -- [RFC 3161: 2.4.2/74]
    if isIn n then return n else throw ⟨"RFC 3161, 2.4.2", s!"the accuracy's `{name}` are between 1 and 999"⟩
  -- [RFC 3161: 2.4.2/74]
  return 1000000 * (← one "seconds" fun _ => true) + 1000 * (← one "millis") + (← one "micros")

def accuracyValue (own : Accuracy) : Val :=
  let one (name : String) (n : Nat) : List (String × Val) := if n = 0 then [] else [(name, number n)]
  .components (one "seconds" (own / 1000000) ++ one "millis" (own / 1000 % 1000) ++ one "micros" (own % 1000))

/-- A time in microseconds, rounded down. -/
def StampTime.micros (own : StampTime) : Int := 1000000 * own.second + (((own.fraction ++ List.replicate 6 0).take 6).foldl (fun n d => 10 * n + d) 0 : Nat)

/-! ## A token -/

/-- TSTInfo (RFC 3161, 2.4.2): "The policy field MUST indicate the TSA's policy under which the response was produced", and "[t]he serialNumber field is an integer assigned by the TSA to each TimeStampToken", of which users "MUST be ready to accommodate integers up to 160 bits". -/
structure TstInfo where
  /-- [RFC 3161: 2.4.2/40, 44, 45] -/
  version : Nat := 1
  /-- [RFC 3161: 2.4.2/40] -/
  policy : List Nat
  /-- [RFC 3161: 2.4.2/40] -/
  imprint : Imprint
  /-- [RFC 3161: 2.4.2/41, 42, 54; C/39] -/
  serial : Int
  /-- [RFC 3161: 2.4.2/42] -/
  time : StampTime
  /-- [RFC 3161: 2.4.2/42] -/
  accuracy : Option Accuracy := none
  /-- "If the ordering field is present and set to true, every time-stamp token from the same TSA can always be ordered based on the genTime field, regardless of the genTime accuracy." [RFC 3161: 2.4.2/42] -/
  isOrdered : Bool := false
  /-- [RFC 3161: 2.4.2/42] -/
  nonce : Option Int := none
  /-- "The purpose of the tsa field is to give a hint in identifying the name of the TSA." [RFC 3161: 2.4.2/43; C/41] -/
  authority : Option GeneralName := none
  /-- [RFC 3161: 2.4.2/43, 88, 89; C/41] -/
  extensions : Option (List Extension) := none

/-- "The eContent SHALL be the DER-encoded value of TSTInfo" (RFC 3161, 2.4.2). -/
def TstInfo.read (own : ByteArray) : Result TstInfo := do
  let value ← readType "TSTInfo" own
  return {
    version := ← natural (← part value "version"), policy := ← arcs (← part value "policy"), imprint := ← imprintOf (← part value "messageImprint"), serial := ← integer (← part value "serialNumber")
    time := ← stampTimeOf (← part value "genTime"), accuracy := ← optional value "accuracy" accuracyOf, isOrdered := (← optional value "ordering" boolean).getD false
    -- [RFC 3161: 2.4.2/46]
    nonce := ← optional value "nonce" integer, authority := ← optional value "tsa" generalNameOf, extensions := ← optional value "extensions" (each extensionOf) }

def TstInfo.write (own : TstInfo) : Result ByteArray := do
  writeType "TSTInfo" (.components ([("version", number own.version), ("policy", .arcs own.policy), ("messageImprint", own.imprint.value), ("serialNumber", .integer own.serial), ("genTime", own.time.value)] ++
    (own.accuracy.map fun own => ("accuracy", accuracyValue own)).toList ++ (if own.isOrdered then [("ordering", .boolean true)] else []) ++ (own.nonce.map fun own => ("nonce", Val.integer own)).toList ++
    (own.authority.map fun own => ("tsa", generalNameValue own)).toList ++ extensionsPart "extensions" own.extensions))

/-- A TimeStampToken: "a ContentInfo ([CMS])", which "SHALL encapsulate a signed data content type" (RFC 3161, 2.4.2), with its content read. -/
structure Token where
  signed : SignedData
  info : TstInfo
  /-- The octets that are signed. -/
  content : ByteArray

/-- A token is read by BER, since CMS lets it be so, and its content by DER. -/
def Token.read (own : ByteArray) : Result Token := do
  -- [RFC 3161: 2.4.2/31]
  let .signed signed ← Message.read own | throw ⟨"RFC 3161, 2.4.2", "a token has to be signed data"⟩
  if signed.content.type ≠ idTstInfo then throw ⟨"RFC 3161, 2.4.2", "the content is no time stamp"⟩
  -- [RFC 3161: 2.4.2/36]
  let some content := signed.content.content | throw ⟨"RFC 3161, 2.4.2", "the token has no content"⟩
  return { signed, info := ← TstInfo.read content, content }

/-! ## A request -/

/-- TimeStampReq (RFC 3161, 2.4.1): what is to be stamped, "the TSA policy under which the TimeStampToken SHOULD be provided", a nonce, "a large random number with a high probability that the client generates it only once (e.g., a 64 bit integer)", and whether the certificate of the authority is wanted with the answer. "The time-stamp request does not identify the
requester". [RFC 3161: 2.2/1] -/
structure Request where
  /-- [RFC 3161: 2.4.1/3] -/
  version : Nat := 1
  imprint : Imprint
  policy : Option (List Nat) := none
  nonce : Option Int := none
  wantsCertificate : Bool := false
  /-- [RFC 3161: 2.4.1/21, 22] -/
  extensions : Option (List Extension) := none

def Request.read (own : ByteArray) : Result Request := do
  let value ← readType "TimeStampReq" own
  return {
    version := ← natural (← part value "version"), imprint := ← imprintOf (← part value "messageImprint"), policy := ← optional value "reqPolicy" arcs, nonce := ← optional value "nonce" integer
    wantsCertificate := (← optional value "certReq" boolean).getD false, extensions := ← optional value "extensions" (each extensionOf) }

def Request.write (own : Request) : Result ByteArray :=
  writeType "TimeStampReq" (.components ([("version", number own.version), ("messageImprint", own.imprint.value)] ++ (own.policy.map fun own => ("reqPolicy", Val.arcs own)).toList ++
    (own.nonce.map fun own => ("nonce", Val.integer own)).toList ++ (if own.wantsCertificate then [("certReq", .boolean true)] else []) ++ extensionsPart "extensions" own.extensions))

/-! ## A response -/

/-- PKIStatus (RFC 3161, 2.4.2): "When the status contains the value zero or one, a TimeStampToken MUST be present. When status contains a value other than zero or one, a TimeStampToken MUST NOT be present." -/
inductive Status where
  /-- [RFC 3161: 2.4.2/7, 8, 11, 12] -/
  | granted | grantedWithMods | rejection | waiting | revocationWarning | revocationNotification
deriving DecidableEq, Repr

/-- [RFC 3161: 2.4.2/8] -/
def Status.all : List Status := [.granted, .grantedWithMods, .rejection, .waiting, .revocationWarning, .revocationNotification]

/-- Whether a token comes with it. [RFC 3161: 2.4.2/9, 10] -/
def Status.hasToken (own : Status) : Bool := own = .granted || own = .grantedWithMods

/-- PKIFailureInfo: "the failInfo indicates the reason why the time-stamp request was rejected", by the number of its bit (RFC 3161, 2.4.2). -/
inductive Failure where
  /-- [RFC 3161: 2.4.2/18, 25; C/29] -/
  | badAlg | badRequest | badDataFormat | timeNotAvailable | unacceptedPolicy | unacceptedExtension | addInfoNotAvailable | systemFailure
deriving DecidableEq, Repr

def Failure.bits : List (Nat × Failure) :=
  -- [RFC 3161: 2.4.2/16, 17, 19 to 24]
  [(0, .badAlg), (2, .badRequest), (5, .badDataFormat), (14, .timeNotAvailable), (15, .unacceptedPolicy), (16, .unacceptedExtension), (17, .addInfoNotAvailable), (25, .systemFailure)]

/-- TimeStampResp: the status, "reason text", the reasons, and the octets of a token. -/
structure Response where
  /-- [RFC 3161: 2.4.2/2, 4] -/
  status : Status
  /-- "The statusString field of PKIStatusInfo MAY be used to include reason text". [RFC 3161: 2.4.2/4] -/
  texts : List String := []
  /-- [RFC 3161: 2.4.2/4] -/
  failures : List Failure := []
  /-- [RFC 3161: 2.4.2/2] -/
  token : Option ByteArray := none
deriving DecidableEq

/-- "Compliant clients MUST generate an error if values it does not understand are present", of the status and of the reasons (RFC 3161, 2.4.2). -/
def Response.read (own : ByteArray) : Result Response := do
  let value ← readType "TimeStampResp" own .basic
  let info ← part value "status"
  let some status := Status.all[← natural (← part info "status")]? | throw ⟨"RFC 3161, 2.4.2", "nobody knows this status"⟩
  let texts := (← optional info "statusString" (each characters)).getD []
  let bits := (← optional info "failInfo" bits).getD []
  let failures ← (bits.zipIdx.filter (·.1)).mapM fun (_, i) => match Failure.bits.lookup i with
    | some own => pure own
    | none => throw ⟨"RFC 3161, 2.4.2", s!"nobody knows the reason {i}"⟩
  let token ← (value.component? "timeStampToken").mapM fun own => do write modules.get .basic (← modules.get.type? "PKIXTSP" "TimeStampToken") own
  -- [RFC 3161: 2.4.2/9, 10]
  if status.hasToken && token.isNone then throw ⟨"RFC 3161, 2.4.2", "the answer grants a token and has none"⟩
  if !status.hasToken && token.isSome then throw ⟨"RFC 3161, 2.4.2", "the answer has a token and grants none"⟩
  return { status, texts := texts.map fun own => String.ofList (own.map Char.ofNat), failures, token }

def Response.write (own : Response) : Result ByteArray := do
  let bits : List Bool := (List.range (((Failure.bits.filter fun (_, one) => own.failures.contains one).map (·.1 + 1)).foldl max 0)).map fun i => (Failure.bits.lookup i).any own.failures.contains
  let token ← own.token.toList.mapM fun own => do return ("timeStampToken", ← readType "TimeStampToken" own .basic)
  writeType "TimeStampResp" (.components ([("status", .components ([("status", number (Status.all.findIdx (· = own.status)))] ++ (if own.texts.isEmpty then [] else [("statusString", .list (own.texts.map fun one => .string (one.toList.map Char.toNat)))]) ++
    if own.failures.isEmpty then [] else [("failInfo", .bits bits)]))] ++ token))

end Crypto.Tsp
