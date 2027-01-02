import Crypto.Run.Certificates
import Crypto.Tsp.Accept
import Crypto.Tsp.Http

/-!
# Time stamps, asked by a request

What a request, an answer and a token say, whether a token is a stamp of some data at a time, and an answer to a request. A key is its PKCS #8 by DER, and an identifier of an algorithm its AlgorithmIdentifier by DER.
-/

namespace Crypto.Run

open Protocol (Json)
open Request
open Crypto.Pkix
open Crypto.Tsp (Token TstInfo StampTime Authority)

private def optionalBytes (r : Json) (name : String) : Except String (Option ByteArray) := if (r.field? name).isSome then some <$> bytes r name else return none

private def octetStrings (r : Json) (name : String) : List ByteArray := (((r.field? name).bind Json.arr?).getD []).filterMap Json.hex?

private def dottedOf (own : List Nat) : Json := .str (".".intercalate (own.map toString))

private def orFault {α : Type} (own : Asn1.Result α) (then_ : α → Answer) : Answer := match own with
  | .ok own => then_ own
  | .error why => return fault why

private def identifiers (r : Json) (name : String) : Option (List (List Nat)) := ((r.field? name).bind Json.arr?).map (·.filterMap identifier?)

private def algorithmIn (r : Json) (name : String) : Except String AlgorithmIdentifier := do (AlgorithmIdentifier.read (← bytes r name)).mapError (·.what)

/-- What somebody judges by, from a request: `anchors`, `others`, `lists` and `responses`; with `unknown`, a certificate counts of which nobody can tell whether it was revoked. -/
def evidenceIn (r : Json) : Evidence :=
  let certificates (name : String) := (octetStrings r name).filterMap fun own => (Pkix.Certificate.read own).toOption
  { anchors := (certificates "anchors").filterMap fun one => (TrustAnchor.ofCertificate one).map fun anchor => { anchor, certificate := some one }
    certificates := certificates "others", lists := (octetStrings r "lists").filterMap fun own => (RevocationList.read own).toOption, takesUnknown := flag r "unknown"
    responses := (octetStrings r "responses").filterMap fun own => match Ocsp.Response.read own with | .ok (.basic own) => some own | _ => none }

private def shownTime (own : StampTime) : Json := .obj [("second", .num own.second), ("fraction", .str (String.ofList (own.fraction.map fun d => Char.ofNat (48 + d))))]

private def shownInfo (own : TstInfo) : List (String × Json) := [
  ("version", .num (own.version : Nat)), ("policy", dottedOf own.policy), ("algorithm", dottedOf own.imprint.algorithm.algorithm), ("digest", .ofHex own.imprint.digest), ("serial", .str (toString own.serial)), ("time", shownTime own.time),
  ("accuracy", own.accuracy.elim .null fun n => .num (n : Nat)), ("ordered", .bool own.isOrdered), ("nonce", own.nonce.elim .null fun n => .str (toString n)), ("names its authority", .bool own.authority.isSome), ("extensions", own.extensions.elim .null fun all => .arr (all.map (dottedOf ·.id)))]

/-- What a message says, and whether it comes out the same when it is written again: `request`, `response` or `token`; an answer over HTTP by its `status`, `type` and `body`; and where a `certificate` says that its authority answers. -/
def readTsp (r : Json) : Answer := do
  if let some own ← optionalBytes r "certificate" then
    return ← orFault (Pkix.Certificate.read own) fun one => return .obj [("authorities", .arr ((Tsp.authoritiesOf one).map fun | .uri own => .str own | _ => .null))]
  if let some own ← optionalBytes r "body" then
    let status := ((r.field? "status").bind Json.nat?).getD 200
    return ← orFault (do (← Tsp.reply status ((r.field? "type").bind Json.str?) own).write) fun own => return .obj [("response", .ofHex own)]
  if let some own ← optionalBytes r "request" then
    return ← orFault (Tsp.Request.read own) fun one => return .obj [
      ("same", .bool (one.write.toOption == some own)), ("algorithm", dottedOf one.imprint.algorithm.algorithm), ("digest", .ofHex one.imprint.digest), ("policy", one.policy.elim .null dottedOf), ("nonce", one.nonce.elim .null fun n => .str (toString n)),
      ("certificate", .bool one.wantsCertificate), ("extensions", one.extensions.elim .null fun all => .arr (all.map (dottedOf ·.id)))]
  if let some own ← optionalBytes r "response" then
    return ← orFault (Tsp.Response.read own) fun one => return .obj [
      ("same", .bool (one.write.toOption == some own)), ("status", .str ((reprStr one.status).splitOn "." |>.getLast!)), ("texts", .arr (one.texts.map .str)), ("failures", .arr (one.failures.map fun own => .str ((reprStr own).splitOn "." |>.getLast!))),
      ("token", one.token.elim .null .ofHex)]
  orFault (Token.read (← bytes r "token")) fun one => return .obj (shownInfo one.info ++ [("same info", .bool (one.info.write.toOption == some one.content))])

/-- Whether an answer is one to a request (`response` and `request`), or a token a stamp of some data at a time (`token`, `data`, `now`, or `past` for a time of which later lists may say something), and the time that it proves. -/
def acceptTsp (r : Json) : Answer := do
  let evidence := evidenceIn r
  let rule : Tsp.ClientRule := { policies := identifiers r "policies", clock := do return (← (r.field? "clock").bind Json.int?, ← (r.field? "most").bind Json.nat?) }
  if let some own ← optionalBytes r "response" then
    let request ← bytes r "request"
    return ← orFault (do (← Tsp.Response.read own).accept (← Tsp.Request.read request) evidence.certificates rule) fun (token, certificate) => return .obj (shownInfo token.info ++ [("signer", .ofHex certificate.encoded)])
  let at_ : When := match (r.field? "past").bind Json.int? with
    | some time => .stamped time
    | none => .now (((r.field? "now").bind Json.int?).getD 0)
  let data ← bytes r "data"
  orFault (do (← Token.read (← (bytes r "token").mapError fun why => ⟨"", why⟩)).time data evidence at_ rule) fun time => return .obj [("time", .num time)]

/-- The time that the stamps on the signatures of a message of CMS prove, for each signature (RFC 3161, A). -/
def stampsTsp (r : Json) : Answer := do
  let evidence := evidenceIn r
  let now := ((r.field? "now").bind Json.int?).getD 0
  orFault (Cms.Message.read (← bytes r "message")) fun message => match message with
    | .signed own => return .obj [("times", .arr (own.signers.map fun one => (Tsp.provenTime? one evidence (.now now)).elim .null .num)), ("stamps", .arr (own.signers.map fun one => .num ((Tsp.stampsOn one).length : Nat)))]
    | _ => return failed "the message is not signed"

/-- A stamp on a signature of a message (RFC 3161, B, step A): what is to be stamped, which is the signature of its `signer`, counted from 0, and with a `token` the message that has it. -/
def stampTsp (r : Json) : Answer := do
  let n := ((r.field? "signer").bind Json.nat?).getD 0
  let token ← optionalBytes r "token"
  orFault (Cms.Message.read (← bytes r "message")) fun message => match message with
    | .signed own => match own.signers[n]?, token with
      | none, _ => return failed "the message has no such signature"
      | some one, none => return .obj [("signature", .ofHex one.signature)]
      | some one, some token => orFault (Cms.Message.write (.signed { own with signers := own.signers.set n (Tsp.stamped one token) })) fun own => return .obj [("message", .ofHex own)]
    | _ => return failed "the message is not signed"

/-- Whether each signature of a message counts, `now` or at the time that its stamps prove, with the content of the message or `data`. -/
def validateTsp (r : Json) : Answer := do
  let now := ((r.field? "now").bind Json.int?).getD 0
  let data ← optionalBytes r "data"
  orFault (Cms.Message.read (← bytes r "message")) fun message => match message with
    | .signed own => orFault (do return (← own.material.x509, ← own.material.crls)) fun (certificates, lists) =>
      let evidence := let given := evidenceIn r; { given with certificates := certificates ++ given.certificates, lists := lists ++ given.lists }
      match own.content.content.or data with
      | none => return failed "the message has no content"
      | some content => return .obj [("signatures", .arr (own.signers.map fun one => match Tsp.validate one (some own.content.type) content evidence (.now now) with
          | .ok valid => .obj [("time", .num valid.time), ("stamped", .bool valid.isStamped), ("signer", .ofHex valid.certificate.encoded), ("path", .num (valid.path.length : Nat))]
          | .error why => fault why))]
    | _ => return failed "the message is not signed"

/-- A request for a stamp of `data` or of a `digest`, and with an `address` what is sent there over HTTP. -/
def askTsp (r : Json) : Answer := do
  let wanted := ((r.field? "hash").bind identifier?).getD Rsa.DigestAlgorithm.sha256.oid
  match (digests ++ Cms.shakes).find? (·.oid = wanted) with
  | none => return failed "no such hash function"
  | some function => do
  let imprint ← match ← optionalBytes r "digest" with
    | some digest => pure { Tsp.Imprint.of .empty function with digest }
    | none => do pure (Tsp.Imprint.of (← bytes r "data") function)
  let request : Tsp.Request := { imprint, policy := (r.field? "policy").bind identifier?, nonce := (r.field? "nonce").bind Json.int?, wantsCertificate := flag r "certificate" }
  let over : Json := match (r.field? "address").bind Json.str? with
    | none => .null
    | some address => match Tsp.post address request with
      | .error _ => .null
      | .ok one => .obj [("post", .bool one.isPost), ("address", .str one.address), ("fields", .arr (one.fields.map fun (name, value) => .arr [.str name, .str value])), ("body", .ofHex one.body)]
  orFault request.write fun own => return .obj [("request", .ofHex own), ("http", over)]

/-- What an authority says to a request, with its time (`second` and `fraction`) and serial number. -/
def answerTsp (r : Json) : Answer := do
  let certificate ← (Pkix.Certificate.read (← bytes r "signer")).mapError (·.what)
  let key ← (privateKeyOfInfo (← bytes r "key")).mapError (·.what)
  let some policies := identifiers r "policies" | throw "`policies` has to be there"
  let authority : Authority := {
    certificate, key, digestAlgorithm := ← algorithmIn r "digest", signatureAlgorithm := ← algorithmIn r "algorithm", policies, accuracy := (r.field? "accuracy").bind Json.nat?, isOrdered := flag r "ordered", namesItself := flag r "names itself"
    others := (octetStrings r "chain").filterMap fun own => (Pkix.Certificate.read own).toOption }
  let time : Option StampTime := ((r.field? "second").bind Json.int?).map fun second => { second, fraction := ((((r.field? "fraction").bind Json.str?).getD "").toList.map fun c => c.toNat - 48) }
  let response := authority.answer (← bytes r "request") time (((r.field? "serial").bind Json.int?).getD 1) ((← optionalBytes r "random").getD .empty)
  orFault response.write fun own => return .obj [("response", .ofHex own)]

/-- Which of two tokens, `first` and `second`, is earlier, and between which times each was made, in microseconds. `same authority` says that both are of one, and `accuracy` is that of tokens that name none. -/
def orderTsp (r : Json) : Answer := do
  let (first, second) := (← bytes r "first", ← bytes r "second")
  let other (_ : TstInfo) : Option Tsp.Accuracy := (r.field? "accuracy").bind Json.nat?
  let bounds (own : TstInfo) : Json := (own.bounds? other).elim .null fun (from_, to) => .arr [.num from_, .num to]
  orFault (do return ((← Token.read first).info, (← Token.read second).info)) fun (first, second) => return .obj [
    ("earlier", match first.isBefore? second (flag r "same authority") other with | some true => .str "first" | some false => .str "second" | none => .null), ("bounds", .arr [bounds first, bounds second])]

/-- What somebody remembers who has a clock and no nonces: of the digests `sent`, each with its time, whether another `digest` can be sent `now`, and whether a `token` is an answer to one of them, in a window of `length` seconds. The hash function is SHA-256. -/
def windowTsp (r : Json) : Answer := do
  let imprint (digest : ByteArray) : Tsp.Imprint := { Tsp.Imprint.of .empty with digest }
  let sent := (((r.field? "sent").bind Json.arr?).getD []).filterMap fun own => do return (← (own.field? "time").bind Json.int?, imprint (← (own.field? "digest").bind Json.hex?))
  let window : Tsp.Window := { length := ((r.field? "length").bind Json.nat?).getD 0, sent }
  let now := ((r.field? "now").bind Json.int?).getD 0
  if let some own ← optionalBytes r "token" then
    return ← orFault (Token.read own) fun token => return .obj [("answers", .bool (window.takes now token))]
  return .obj [("window", ((window.add now (imprint (← bytes r "digest"))).elim .null fun own => .arr (own.sent.map fun (time, one) => .obj [("time", .num time), ("digest", .ofHex one.digest)])))]

/-- What can be asked about time stamps. -/
def ofTsp : List (String × (Json → Answer)) := [("tsp read", readTsp), ("tsp accept", acceptTsp), ("tsp stamps", stampsTsp), ("tsp stamp", stampTsp), ("tsp validate", validateTsp), ("tsp ask", askTsp), ("tsp answer", answerTsp), ("tsp order", orderTsp), ("tsp window", windowTsp)]

end Crypto.Run
