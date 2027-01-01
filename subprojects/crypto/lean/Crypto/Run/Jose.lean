import Crypto.Jose.Tokens
import Crypto.Run.Keys

/-! # Keys, signatures and tokens of JOSE, and CBOR, asked by a request -/

namespace Crypto.Run

open Protocol (Json)
open Request
open Crypto.Jose Crypto.Pkix

/-- The members that every JSON Web Key can have (RFC 7517, 4), and whether it may be used for something. -/
def keyMembers (r : Json) : Answer := do
  match webKeyOf (← r.get "jwk" some) (keyRule r) with
  | .error why => return fault why
  | .ok own =>
    let text (name : String) (value : Option String) : List (String × Json) := (value.map fun value => (name, Json.str value)).toList
    let asked := ((r.field? "for").bind Json.str?).map fun name => ("allowed", Json.bool (own.allows (.ofName name)))
    let whole := (own.write.map fun own => ("jwk", ofLibrary own)).toList
    return .obj (text "use" own.use ++ text "alg" own.algorithm ++ text "kid" own.id ++ text "x5u" own.certificatesAt ++ asked.toList ++ whole ++
      (own.operations.map fun all => ("key_ops", Json.arr (all.map fun one => .str one.name))).toList ++ [("certificates", .num own.certificates.length)])

/-- A key of COSE with what it says besides (RFC 9052, 7.1), whether it may be used with an algorithm for an operation, and whether a credential of Web Authentication can have it. -/
def coseMembers (r : Json) : Answer := do
  match CoseKey.read (← bytes r "cose") with
  | .error why => return fault why
  | .ok own =>
    let label : Label → Json := fun | .inl n => .num n | .inr name => .str name
    let asked := match (r.field? "algorithm").bind Json.int?, (r.field? "operation").bind Json.int? with
      | some algorithm, some operation => [("allowed", Json.bool (own.allows algorithm operation))]
      | _, _ => []
    let again := match own.material, own.algorithm with
      | .publicKey key, some (.inl number) => writeCoseKey key (some number)
      | _, _ => none
    return .obj (formatsOf own.material ++ (again.map fun own => ("written", Json.ofHex own)).toList ++ (own.id.map fun id => ("kid", Json.ofHex id)).toList ++ (own.algorithm.map fun own => ("algorithm", label own)).toList ++
      (own.operations.map fun all => ("operations", Json.arr (all.map label))).toList ++ (own.baseIv.map fun own => ("base iv", Json.ofHex own)).toList ++ [("for credentials", .bool own.isForCredentials)] ++ asked)

/-- A signature by a key and an algorithm of COSE: made with a private one, or checked. -/
def coseSignature (r : Json) : Answer := do
  match CoseKey.read (← bytes r "cose") with
  | .error why => return fault why
  | .ok own =>
    let (algorithm, message) := (← r.get "algorithm" Json.int?, ← bytes r "message")
    if let some signature := (r.field? "signature").bind Json.hex? then return .obj [("valid", .bool (own.verifies algorithm message signature))]
    return value? "signature" (own.sign algorithm message (((r.field? "random").bind Json.hex?).getD .empty)) "no such signature"

/-- The keys of a set (RFC 7517, 5; RFC 9052, 7): each in its formats, or why it is none. -/
def keySet (r : Json) : Answer := do
  let members (own : Option Encoding.Json) : Json := (own.map ofLibrary).getD .null
  let shown (written : List Json) (all : List (Asn1.Result Material)) : Json := .obj [("jwks", .arr written), ("keys", .arr (all.map fun | .ok own => .obj (formatsOf own) | .error why => fault why))]
  if let some own := (r.field? "cose").bind Json.hex? then match coseKeySet own with
    | .ok all => return shown (all.map fun own => members (own.toOption.bind (·.material.members.map .object))) (all.map ((·.material) <$> ·))
    | .error why => return fault why
  match webKeySet (← string r "jwks") (keyRule r) with
  | .ok all => return shown (all.map fun own => members (own.toOption.bind (·.write))) (all.map ((·.material) <$> ·))
  | .error why => return fault why

/-- The hash function that a request names, where it names one. -/
def hash? (r : Json) : Option Hash := (Request.hash r).toOption.map (·.1)

/-- The value of a data item: numbers as their digits, strings of bytes and numbers with a point as their octets, and a map as its pairs. -/
def valueOf : Encoding.Cbor.Item → Json
  | .integer own => .obj [("integer", .str (toString own))]
  | .bytes own => .obj [("bytes", .ofHex own)]
  | .text own => .str own
  | .array own => .arr (all own)
  | .map own => .obj [("map", .arr (pairs own))]
  | .tagged number own => .obj [("tag", .num number), ("content", valueOf own)]
  | .simple own => .obj (("simple", .num own) :: ((Encoding.Cbor.meaning? own).map fun name => ("means", Json.str name)).toList)
  | .float own _ => .obj [("float", .ofHex (ofNatBE 8 own.toNat))]
where
  all : List Encoding.Cbor.Item → List Json
    | [] => []
    | own :: more => valueOf own :: all more
  pairs : List (Encoding.Cbor.Item × Encoding.Cbor.Item) → List Json
    | [] => []
    | (key, value) :: more => .arr [valueOf key, valueOf value] :: pairs more

/-- A data item of CBOR in its deterministic encodings (RFC 8949, 4.2), and whether it was in one. -/
def cbor (r : Json) : Answer := do
  let own ← bytes r "octets"
  match Encoding.Cbor.decode own with
  | none => return failed "not well-formed, or not valid"
  | some item =>
    let written (order : Encoding.Cbor.Order) : Json := match Encoding.Cbor.encode item order with | some own => .ofHex own | none => .null
    return .obj [("value", valueOf item), ("as it is", written .given), ("bytewise", written .bytewise), ("length first", written .lengthFirst), ("major type first", written .majorFirst), ("deterministic", .bool (Encoding.Cbor.isDeterministic own)), ("ctap", .bool (Encoding.Cbor.isCtapCanonical own))]

/-! ## Signatures and tokens of JOSE -/

/-- The keys of a request for checking: `key` as in `keyOfRequest` or JSON Web Keys in `keys`, whose own members count. Of several, those that are none are left out as in a set (RFC 7517, 5), as long as one is a key. -/
def webKeysOf (r : Json) : Except String (Asn1.Result (List WebKey)) := do
  match r.field? "keys" with
  | some (.arr all) =>
    let read := all.map (webKeyOf · (keyRule r))
    return match read.filterMap (·.toOption), read with
      | [], .error why :: _ => .error why
      | keys, _ => .ok keys
  | _ => match r.field? "key" with
    | none => return .ok []
    | some own => match own.field? "jwk" with
      | some own => return (fun one => [one]) <$> webKeyOf own (keyRule r)
      | none => return (fun own => [{ material := own }]) <$> (← keyOfRequest r "key")

def checksOf (r : Json) : SignatureChecks :=
  let names (field : String) : Option (List String) := (r.field? field).bind fun all => all.arr?.bind (·.mapM Json.str?)
  { takesUnsecured := flag r "takes unsecured", accepts := fun name => (names "algorithms").all (·.contains name), understands := fun name => (names "understands").any (·.contains name) }

/-- A JWS checked by some keys (RFC 7515, 5.2): its payload, and what each signature is. -/
def jwsCheck (r : Json) : Answer := do
  let text ← string r "jws"
  match ← webKeysOf r, if flag r "json" then Jws.readJson text else Jws.readCompact text with
  | .error why, _ | _, .error why => return fault why
  | .ok keys, .ok own =>
    match own.check keys (checksOf r) with
    | .error why => return fault why
    | .ok results => return .obj [("payload", .ofHex own.payload), ("signatures", .arr (results.map fun | .ok _ => .bool true | .error _ => .bool false))]

/-- What the headers of a JWS say of their keys and of what is in it (RFC 7515, 4.1.2 to 4.1.10): of each signature where its keys and certificates are, whether that is protected, and the media types. With `anchors` and `now` also the key of its certificates
as a path from one of them. -/
def jwsHeaders (r : Json) : Answer := do
  let text ← string r "jws"
  let (anchors, now) := (← certificatesOf r "anchors", ((r.field? "now").bind Json.int?).getD 0)
  let anchors : List Anchored := anchors.filterMap fun one => (TrustAnchor.ofCertificate one).map fun anchor => { anchor, certificate := some one }
  let written (name : String) (own : Option String) : List (String × Json) := (own.map fun own => (name, Json.str own)).toList
  match if flag r "json" then Jws.readJson text else Jws.readCompact text with
  | .error why => return fault why
  | .ok own =>
    let headers : Asn1.Result (List Json) := own.signatures.mapM fun one => do
      let source ← one.keySource
      let key ← if anchors.isEmpty then pure none else some <$> source.validated (fun of => { now, anchor := of.anchor }) {} anchors
      return Json.obj (written "keys at" source.keysAt ++ written "certificates at" source.certificatesAt ++ written "typ" (mediaTypeOf one.header "typ") ++ written "cty" (mediaTypeOf one.header "cty") ++
        ((source.key.bind (·.write)).map fun own => ("key", ofLibrary own)).toList ++ ((key.bind (·.toDer.toOption)).map fun own => ("spki", Json.ofHex own)).toList ++
        [("certificates", Json.arr (source.certificates.map fun one => Json.ofHex one.encoded)), ("protected", Json.bool source.isProtected)])
    match headers with
    | .error why => return fault why
    | .ok all => return .obj [("headers", .arr all)]

/-- One signature of a request: `protected` is the members of the protected header, or `protected text` how it is written, `header` the other one, `keys` or `key` what it is made with, and `random` what its algorithm draws. -/
def signingOf (r : Json) : Except String (Asn1.Result Signing) := do
  let members (field : String) : List (String × Encoding.Json) := ((r.field? field).bind fun own => membersOf (toLibrary own)).getD []
  let written := ((r.field? "protected text").bind Json.str?).getD (if (members "protected").isEmpty then "" else (Encoding.Json.object (members "protected")).write)
  return (fun keys => { written, unprotected := members "header", key := keys.head?, random := ((r.field? "random").bind Json.hex?).getD .empty }) <$> (← webKeysOf r)

/-- A JWS made with a key (RFC 7515, 5.1), or with several, each with its headers in `signers`. -/
def jwsSign (r : Json) : Answer := do
  let payload ← bytes r "payload"
  let signers ← match r.field? "signers" with
    | some (.arr all) => all.mapM signingOf
    | _ => return ← made payload [← signingOf r]
  made payload signers
where
  made (payload : ByteArray) (signers : List (Asn1.Result Signing)) : Answer := do
    match signers.mapM id with
    | .error why => return fault why
    | .ok signers => match (Jws.of payload signers).bind fun own => if flag r "json" then (·.write) <$> own.writeJson (flag r "flat") else own.writeCompact with
      | some text => return .obj [("jws", .str text)]
      | none => return failed "no such signature"

/-- A token (RFC 7519, 7.2), at the time `now` and for `audience`. -/
def jwtCheck (r : Json) : Answer := do
  match ← webKeysOf r with
  | .error why => return fault why
  | .ok keys => match Token.read (← string r "jwt") keys (checksOf r) with
    | .error why => return fault why
    | .ok own =>
      if let some now := nat? r "now" then
        if let some why := own.claims.wrong? now ((r.field? "audience").bind Json.str?) ((nat? r "leeway").getD 0) then return fault why
      return .obj [("claims", .str own.claims.all.write)]

/-- A token of some claims, both as they are written, and around it as many others as `around` has headers (RFC 7519, 7.1). -/
def jwtWrite (r : Json) : Answer := do
  match ← webKeysOf r with
  | .error why => return fault why
  | .ok keys =>
    let random := ((r.field? "random").bind Json.hex?).getD .empty
    let headers := ((r.field? "around").bind Json.arr?).getD []
    let made := do
      let inside ← Token.write (← ((r.field? "claims").bind Json.str?)) (← ((r.field? "header").bind Json.str?)) keys.head? random
      headers.foldlM (fun inside own => do Token.writeAround inside (← membersOf (toLibrary own)) keys.head? random) inside
    match made with
    | some text => return .obj [("jwt", .str text)]
    | none => return failed "no such token"

/-- What a thumbprint of a key is made of, and the thumbprint by a hash function, SHA-256 if none is there (RFC 7638, 3). -/
def keyThumbprint (r : Json) : Answer := do
  match ← keyOfRequest r "key" with
  | .error why => return fault why
  | .ok own => match own.thumbprintInput, (hash? r).getD .sha256 with
    | some text, function => return .obj [("input", .str text), ("thumbprint", .str (((own.thumbprint function).map base64urlOf).getD ""))]
    | none, _ => return failed "no such key"

def ofJose : List (String × (Json → Answer)) := [("key members", keyMembers), ("key set", keySet), ("key thumbprint", keyThumbprint), ("cbor", cbor), ("jws check", jwsCheck), ("jws headers", jwsHeaders), ("jws sign", jwsSign), ("jwt check", jwtCheck), ("jwt write", jwtWrite), ("cose key", coseMembers), ("cose signature", coseSignature)]

end Crypto.Run
