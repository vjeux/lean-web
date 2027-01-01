import Crypto.Ocsp.Http
import Crypto.Pkix.Formats
import Crypto.Run.Certificates

/-!
# OCSP, asked by a request

Reading messages, checking a response for a certificate, asking, and answering as a responder does, with every value that is drawn and every time as an argument.
-/

namespace Crypto.Run

open Protocol (Json)
open Request
open Crypto.Pkix (Certificate PrivateKey AlgorithmIdentifier Reason Extension GeneralName privateKeyOfInfo publicKeyOf)
open Crypto.Ocsp (CertId CertStatus SingleResponse BasicResponse Responder ClientRule)

private def dotted (own : List Nat) : Json := .str (".".intercalate (own.map toString))

private def certificateIn (r : Json) (name : String) : Except String Pkix.Certificate := do
  match Pkix.Certificate.read (← bytes r name) with
  | .ok own => return own
  | .error why => throw s!"`{name}` is no certificate: {why.what}"

private def maybe (r : Json) (name : String) : Except String (Option ByteArray) := if (r.field? name).isSome then some <$> bytes r name else return none

private def timeIn (r : Json) (name : String) : Except String (Option Int) := match r.field? name with
  | none => .ok none
  | some own => match own.int? with
    | some own => .ok (some own)
    | none => .error s!"`{name}` is a time in seconds"

private def reasonName (own : Reason) : Json := (Reason.names.find? (·.2 = own)).elim .null fun (name, _) => .str name

private def shownId (own : CertId) : Json := .obj [("hash", dotted own.hashAlgorithm.algorithm), ("name", .ofHex own.nameHash), ("key", .ofHex own.keyHash), ("serial", .str (toString own.serial))]

private def shownExtensions (own : Option (List Extension)) : Json := match own with
  | none => .null
  | some all => .arr (all.map fun one => .obj ([("id", dotted one.id), ("critical", .bool one.isCritical)] ++ match Ocsp.content? one with
      | none => []
      | some (.error why) => [("wrong", .str s!"{why.rule}: {why.what}")]
      | some (.ok content) => match content with
        | .nonce own => [("nonce", .ofHex own)]
        | .crl url number time => [("url", url.elim .null .str), ("number", number.elim .null fun own => .str (toString own)), ("time", time.elim .null .num)]
        | .acceptable types => [("types", .arr (types.map dotted))]
        | .archiveCutoff own => [("cutoff", .num own)]
        | .serviceLocator issuer locator => [("issuer parts", .num issuer.length), ("locators", locator.elim .null fun all => .arr (all.map fun one => match one.location with | .uri own => .str own | _ => .null))]
        | .preferred all => [("algorithms", .arr (all.map fun (one, _) => dotted one.algorithm))]
        | .extendedRevoke => [("extended revoke", .bool true)]
        | .entry (.crlReason own) => [("reason", reasonName own)]
        | .entry _ => []))

private def shownStatus : CertStatus → List (String × Json)
  | .good => [("status", .str "good")]
  | .unknown => [("status", .str "unknown")]
  | .revoked at_ reason => [("status", .str "revoked"), ("revoked", .num at_), ("reason", reason.elim .null reasonName)]

private def shownSingle (own : SingleResponse) : Json :=
  .obj (shownStatus own.status ++ [("id", shownId own.id), ("this", .num own.thisUpdate), ("next", own.nextUpdate.elim .null .num), ("extensions", shownExtensions own.extensions)])

/-- What a request or a response has (RFC 6960, 4.1.1 and 4.2.1), and whether it is written back as the same octets. -/
def ocspRead (r : Json) : Answer := do
  let same (own : Asn1.Result ByteArray) (of : ByteArray) : Json := .bool (own.toOption == some of)
  let url := (r.field? "url").bind Json.str?
  -- A request from the address of a GET.
  if let (some url, some address) := (url, (r.field? "address").bind Json.str?) then return value? "request" (Ocsp.requestIn url address) "the address has no request"
  if let some own ← maybe r "request" then
    match Ocsp.Request.read own with
    | .error why => return fault why
    | .ok request => return .obj [("asked", .arr (request.asked.map fun one => shownId one.id)), ("extensions", shownExtensions request.extensions), ("named", .bool request.requestor.isSome), ("signed", .bool request.signature.isSome), ("same", same request.write own),
        ("against the profile", .arr (request.wrongForLightweight.map fun one => .str one.rule)), ("address", url.elim .null fun url => .str (Ocsp.addressOf url own))]
  let own ← bytes r "response"
  match Ocsp.Response.read own with
  | .error why => return fault why
  | .ok response =>
    let common := [("same", same response.write own)]
    match response with
    | .error status => return .obj (common ++ [("status", (Ocsp.ResponseStatus.names.find? (·.2 = status)).elim .null fun (name, _) => .str name)])
    | .other type own => return .obj (common ++ [("status", .str "successful"), ("type", dotted type), ("octets", .ofHex own)])
    | .basic own => return .obj (common ++ [("status", .str "successful"), ("produced", .num own.producedAt), ("answers", .arr (own.responses.map shownSingle)), ("extensions", shownExtensions own.extensions),
        ("responder", match own.responder with | .name _ => .str "by name" | .key keyHash => .ofHex keyHash), ("algorithm", dotted own.algorithm.algorithm), ("certificates", .num (own.certificates.getD []).length)])

private def ruleIn (r : Json) : ClientRule :=
  let own : ClientRule := if flag r "lightweight" then .lightweight else {}
  let knows := ((r.field? "knows").bind Json.arr? |>.getD []).filterMap identifier?
  { own with recognizes := knows.contains, mostAge := nat? r "most age", tolerance := (nat? r "tolerance").getD 0, takesWithoutNonce := !flag r "needs nonce" }

/-- What a response says of a certificate at a time (RFC 6960, 3.2): `certificate` with its `issuer`, and with `nonce` what the request had. -/
def ocspStatus (r : Json) : Answer := do
  let (issuer, now) := (← certificateIn r "issuer", ← r.get "now" Json.int?)
  let .ok certificate := Pkix.Certificate.read (← bytes r "certificate") | return failed "the certificate isn't one"
  let some (.ok key) := publicKeyOf issuer.key | return failed "the issuer's key isn't one that is here"
  let asks := [("may ask", Json.bool (Ocsp.mayAsk certificate key now)), ("responders", .arr ((Ocsp.respondersOf certificate).map .str))]
  let some response ← maybe r "response" | return .obj asks
  match Ocsp.Response.read response (if flag r "basic" then .basic else .distinguished) with
  | .error why => return fault why
  | .ok (.error status) => return failed s!"RFC 6960, 2.3: {((Ocsp.ResponseStatus.names.find? (·.2 = status)).map (·.1)).getD ""}"
  | .ok (.other ..) => return failed "RFC 6960, 4.2.1: another type of response"
  | .ok (.basic own) => match own.status certificate issuer key now (← maybe r "nonce") (← certificatesOf r "others") (ruleIn r) with
    | .error why => return fault why
    | .ok one =>
      -- With `later`, what a client that keeps the answer says at other times, and whether it asks again then (RFC 9919, 7.1).
      let all := Ocsp.keep [] certificate one now (nat? r "max age")
      let later := ((r.field? "later").bind Json.arr? |>.getD []).filterMap Json.int?
      let at_ (time : Int) : Json := let (own, asks) := Ocsp.kept all certificate time; .obj [("answer", .bool own.isSome), ("asks", .bool asks)]
      return .obj (shownStatus one.status ++ [("this", .num one.thisUpdate), ("next", one.nextUpdate.elim .null .num)] ++ asks ++ if later.isEmpty then [] else [("later", .arr (later.map at_))])

private def hashIn (r : Json) : Except String Rsa.DigestAlgorithm := match (r.field? "hash").bind Json.str? with
  | none | some "SHA-256" => .ok .sha256
  | some "SHA-1" => .ok .sha1
  | some other => .error s!"no hash function `{other}` for a certificate's identifier"

private def algorithmsIn (r : Json) (name : String) : Except String (List AlgorithmIdentifier) := match (r.field? name).bind Json.arr? with
  | none => .ok []
  | some all => all.mapM fun one => match one.hex?.map fun own => AlgorithmIdentifier.read own with
    | some (.ok own) => .ok own
    | _ => .error s!"`{name}` are AlgorithmIdentifiers"

/-- A request for certificates, each with its issuer, and how it goes to `url` over HTTP (RFC 6960, 4.1 and A.1). -/
def ocspAsk (r : Json) : Answer := do
  let certificates ← ((r.field? "certificates").bind Json.arr? |>.getD []).mapM fun one => do return (← certificateIn one "certificate", ← certificateIn one "issuer")
  let preferred ← algorithmsIn r "preferred"
  let made : Asn1.Result Ocsp.Request := do
    let own ← Ocsp.Request.make certificates (← (hashIn r).mapError fun why => ⟨"", why⟩) ((maybe r "nonce").toOption.join)
    if preferred.isEmpty then return own
    let value ← Ocsp.writeType "PreferredSignatureAlgorithms" (.list (preferred.map fun one => .components [("sigIdentifier", Pkix.algorithmValue one)]))
    return { own with extensions := some (own.extensions.getD [] ++ [{ id := Ocsp.idPreferred, value }]) }
  let signed : Asn1.Result Ocsp.Request := match (r.field? "signer") with
    | none => made
    | some who => do
      let (key, algorithm) ← ((do return (← bytes who "key", ← bytes who "algorithm") : Except String _)).mapError fun why => ⟨"", why⟩
      (← made).sign (.dns "example.com") (← privateKeyOfInfo key) (← AlgorithmIdentifier.read algorithm)
  match signed >>= (·.write) with
  | .error why => return fault why
  | .ok own =>
    let over := ((r.field? "url").bind Json.str?).map fun url => Ocsp.httpRequest url own (flag r "got stale")
    return .obj ([("request", .ofHex own)] ++ (over.map fun one => [("post", Json.bool one.isPost), ("address", .str one.address), ("fields", .arr (one.fields.map fun (name, value) => .arr [.str name, .str value]))]).getD [])

/-- What a responder answers to a request (RFC 6960, 2.1 to 2.3), with the fields of HTTP. -/
def ocspAnswer (r : Json) : Answer := do
  let key ← match privateKeyOfInfo (← bytes r "key") with
    | .ok own => pure own
    | .error why => throw why.what
  let revoked ← ((r.field? "revoked").bind Json.arr? |>.getD []).mapM fun one => do
    let some serial := ((one.field? "serial").bind Json.str?).bind String.toInt? | throw "a serial number is a string of digits"
    return (serial, (← timeIn one "time").getD 0, ((one.field? "reason").bind Json.str?).bind fun name => Reason.names.lookup name)
  let issued := ((r.field? "issued").bind Json.arr?).map fun all => all.filterMap fun one => one.str?.bind String.toInt?
  let clients := ((r.field? "clients").bind Json.arr?).map fun all => all.filterMap fun one => (one.hex?.map fun own => Pkix.publicKeyOfInfo own).bind (·.toOption)
  let some this ← timeIn r "this" | throw "`this` is a time"
  let own : Responder := { issuer := ← certificateIn r "issuer", signer := ← certificateIn r "signer", key, algorithms := ← algorithmsIn r "algorithms", compromised := ← timeIn r "compromised", revoked, issued, thisUpdate := this, nextUpdate := ← timeIn r "next", clients, retention := nat? r "retention"
                           listAlgorithm := (← algorithmsIn r "list algorithm").head?, includesSigner := !flag r "without certificate" }
  let request ← match ← maybe r "request", (r.field? "address").bind Json.str?, (r.field? "url").bind Json.str? with
    | some own, _, _ => pure own
    | none, some address, some url => match Ocsp.requestIn url address with
      | some own => pure own
      | none => return failed "the address has no request"
    | none, _, _ => throw "`request`, or `address` and `url`, are missing"
  let now ← r.get "now" Json.int?
  match (own.answer request now ((← maybe r "random").getD .empty)).write with
  | .error why => return fault why
  | .ok response => return .obj [("response", .ofHex response), ("fields", .arr ((Ocsp.httpFields response now).map fun (name, value) => .arr [.str name, .str value]))]

/-- Times as HTTP writes them (RFC 9110, 5.6.7). -/
def ocspDates (r : Json) : Answer := do return .obj [("dates", .arr (((← r.get "times" Json.arr?).filterMap Json.int?).map fun own => .str (Ocsp.httpDate own)))]

def ofResponders : List (String × (Json → Answer)) := [("ocsp dates", ocspDates), ("ocsp read", ocspRead), ("ocsp status", ocspStatus), ("ocsp ask", ocspAsk), ("ocsp answer", ocspAnswer)]

end Crypto.Run
