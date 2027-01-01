import Net.Http.Alternatives
import Net.Http.Origins
import Net.Run.Read
import Net.Run.Values

/-!
# Where else an origin is, asked line by line

Two things that a client keeps beside its connections: the alternative services of origins, and for which origins a connection is. `ask` is one
of these:

- `altSvc` reads the `lines` of a field `Alt-Svc`, and writes what they say again.
- `places` begins with no alternative service, and with `rules` by the names of `Net.AltSvc.Rules`. `hear` has a response to a request for `uri`:
  its `status` and `fields`, when it was `asked` for and when it `came`; `told` has the `value` of a frame ALTSVC about the origin `uri`, which counts when
  the connection is authoritative for it (`isAuthoritative`). `ways` gives the ways to `uri` at `now`, in the order in which the client tries them, with the
  `name` that TLS says and the field that a request has there; with `isProxied` there is only the one. `plan` says which connection a request
  `takes` and which one the client `opens`, when those of `there` are open and those of `failed` are of no use: each a service, or `null` for the origin itself. `moved` says that the client is in another network, `forget` has the `uris` whose data is cleared, and
  `refused` a service, `[<protocol>, <host>, <port>]`, that has answered 421 for `uri`.
- `isAssured` says whether a connection to a `service` can take requests for `uri`: with the `names` and `addresses` of its certificate, the
  protocol that the handshake has `chosen`, and whether `meetsPins`.
- `set` begins a connection of HTTP/2 to `uri`, with `rules` by the names of `Net.Http.OriginRules`, the `serverName` and the `address` and `port` that
  it went to, and whether it goes to a proxy, `isProxy`, and speaks `h2`. `add` has the `origins` of a frame ORIGIN, `misdirected` the `uri` of a request
  that got a 421, and `mayGo` asks whether a request for `uri` can go there, with the `names` and `addresses` of the certificate and the `reachable` hosts.
  `givesWay` has the sets of `others`, and `choose` says which of `connections` a request for `uri` takes, by its place: each has what `mayGo` has, with
  its `set` and the `made` origin that it was opened for.
-/

namespace Net.Run

open Protocol (Json)
open Net.Http Net.AltSvc

/-- What lasts: what a client knows of alternative services, and the set of one connection. -/
structure Places where
  rules : Rules := {}
  known : List Known := []
  originRules : OriginRules := {}
  set : OriginSet := none
  /-- The origin that the connection was made for, and the one that its set would begin with. -/
  made : Origin := { scheme := .empty, host := .empty, port := 0 }
  initial : Origin := { scheme := .empty, host := .empty, port := 0 }
  isProxy : Bool := false
  isNominated : Bool := true

def originFrom (r : Json) (name : String := "uri") : Except String Origin := do
  match (← uri r name).origin? with
  | some own => return own
  | none => throw s!"`{name}` has no origin"

def serviceOf (own : Service) : Json := .arr [.ofBytes own.protocol, .ofBytes own.host, ofNat own.port]

def serviceIn : Json → Option Service
  | .arr [protocol, host, .num (.ofNat port)] => do return { protocol := ← protocol.bytes?, host := lower (← host.bytes?), port }
  | _ => none

def serviceFrom (r : Json) (name : String) : Except String Service := r.get name serviceIn

def knownOf (own : Known) : Json :=
  .obj [("origin", .ofBytes own.origin.ascii), ("service", serviceOf own.service), ("until", .num own.until_), ("persists", .bool own.persists)]

def setOf (own : OriginSet) : Json := ofOption (fun all => .arr (all.map (.ofBytes ·.ascii))) own

/-- What a certificate is for, when there is one. -/
def identitiesFrom (r : Json) : Except String (Option Identities) := do
  if (r.field? "names").isNone && (r.field? "addresses").isNone then return none
  let some addresses := (← r.getD "addresses" Json.arr? []).mapM Json.hex? | throw "an address is in hexadecimal digits"
  return some { names := (← strings r "names").map String.toUTF8, addresses }

/-- The rules for names with a wildcard are those of RFC 9525, which is not written yet. -/
private def isNamedAs (pattern host : Bytes) : Bool := lower pattern == lower host

def altRules (r : Json) : Except String Rules := do
  let own : Rules := {}
  let r ← r.getD "rules" some (.obj [])
  r.only ["usesThem", "speaks", "staysOnHost", "needsHttps", "sendsNames", "fallsBack", "saysUsed"]
  return {
    usesThem := ← flag r "usesThem" own.usesThem, speaks := (← strings r "speaks").map String.toUTF8
    staysOnHost := ← flag r "staysOnHost" own.staysOnHost, needsHttps := ← flag r "needsHttps" own.needsHttps
    sendsNames := ← flag r "sendsNames" own.sendsNames, fallsBack := ← flag r "fallsBack" own.fallsBack
    saysUsed := ← flag r "saysUsed" own.saysUsed }

def originRules (r : Json) : Except String OriginRules := do
  let own : OriginRules := {}
  let r ← r.getD "rules" some (.obj [])
  r.only ["usesIt", "most", "trustsIt"]
  return { usesIt := ← flag r "usesIt" own.usesIt, most := ← r.getD "most" Json.nat? own.most, trustsIt := ← flag r "trustsIt" own.trustsIt }

/-- The answer to a question about places, and what is known behind it; `none` for another question. -/
def askPlaces (own : Places) (r : Json) : Except String (Option (Json × Places)) := do
  let kept (known : List Known) : Option (Json × Places) := some (.arr (known.map knownOf), { own with known })
  match ← r.get "ask" Json.str? with
  | "altSvc" =>
    let said := Offered.read? ((← strings r "lines").map String.toUTF8)
    return some (ofOption (fun (own : Offered) => .ofBytes own.write) said, own)
  | "places" => return some (.obj [], { own with rules := ← altRules r, known := [] })
  | "hear" =>
    let came ← time r "came"
    return kept (Known.hear own.known (← originFrom r) (← nat r "status") (← fields r) (← r.getD "asked" Json.int? came) came)
  | "told" =>
    let origin ← originFrom r
    let isAuthoritative ← flag r "isAuthoritative" true
    return kept (Known.told own.known (fun _ => isAuthoritative) (fun _ => none) (.origin origin) (← bytes r "value") (← time r "came"))
  | "ways" =>
    let ways := Known.ways own.rules own.known (← originFrom r) (← time r "now") (← flag r "isProxied")
    let shown (way : Way) : Json :=
      let (host, port) := way.place
      .obj [("to", .arr [.ofBytes host, ofNat port]), ("protocol", ofOption (.ofBytes ·.protocol) way.service),
        ("name", ofOption .ofBytes way.serverName), ("fields", ofFields (way.used own.rules))]
    return some (.arr (ways.map shown), own)
  | "plan" =>
    let origin ← originFrom r
    let services (name : String) : Except String (List Way) := do
      let some all := (← r.getD name Json.arr? []).mapM fun one => if one == .null then some none else (serviceIn one).map some
        | throw s!"`{name}` has services"
      return all.map fun service => { origin, service }
    let plan := Known.plan own.rules own.known origin (← time r "now") (← services "there") (← services "failed") (← flag r "isProxied")
    let shown (way : Option Way) : Json := ofOption (fun way => let (host, port) := way.place; .arr [.ofBytes host, ofNat port]) way
    return some (.obj [("takes", shown plan.takes), ("opens", shown plan.opens)], own)
  | "moved" => return kept (Known.changeNetwork own.known)
  | "forget" =>
    let origins := (← strings r "uris").filterMap fun uri => (Uri.parse uri.toUTF8).origin?
    return kept (Known.forget own.known origins.contains)
  | "refused" => return kept (Known.misdirected own.known (← originFrom r) (← serviceFrom r "service"))
  | "isAssured" =>
    let way : Way := { origin := ← originFrom r, service := some (← serviceFrom r "service") }
    let meetsPins ← flag r "meetsPins" true
    return some (.bool (way.isAssured isNamedAs (fun _ => meetsPins) (← identitiesFrom r) (← bytes? r "chosen")), own)
  | "set" =>
    let initial := OriginSet.initial (← bytes? r "serverName") (← bytes r "address") (← nat r "port")
    return some (setOf none, { own with
      originRules := ← originRules r, set := none, made := ← originFrom r, initial
      isProxy := ← flag r "isProxy", isNominated := ← flag r "isH2" true })
  | "add" =>
    let all := (← strings r "origins").filterMap fun own => Origin.parse? own.toUTF8
    return some (match OriginSet.add own.originRules own.isProxy own.isNominated own.initial own.set all with
      | some set => (setOf set, { own with set })
      | none => (.str "tooMany", own))
  | "misdirected" =>
    let set := own.set.misdirected (← originFrom r)
    return some (setOf set, { own with set })
  | "mayGo" =>
    let reachable ← strings r "reachable"
    let peer : Peer := { origin := own.made, identities := ← identitiesFrom r, isReachable := fun host => reachable.any (·.toUTF8 == host) }
    return some (.bool (own.set.isFor own.originRules isNamedAs own.isProxy peer (← originFrom r)), own)
  | "choose" =>
    let all ← (← r.get "connections" Json.arr?).mapM fun one => do
      let set ← one.getD "set" (fun all => (Json.arr? all).bind (·.mapM fun own => (Json.bytes? own).bind Origin.parse?) |>.map some) none
      let reachable ← strings one "reachable"
      let peer : Peer := {
        origin := ← originFrom one "made", identities := ← identitiesFrom one, isReachable := fun host => reachable.any (·.toUTF8 == host) }
      return ({ set, peer, isProxy := ← flag one "isProxy" } : HeldConnection)
    return some (ofOption ofNat (HeldConnection.choose (← originRules r) isNamedAs all (← originFrom r)), own)
  | "givesWay" =>
    let some others := (← r.get "others" Json.arr?).mapM (fun
      | .null => some none
      | .arr all => (all.mapM fun one => (Json.bytes? one).bind Origin.parse?).map some
      | _ => none) | throw "`others` has sets of origins"
    return some (.bool (own.set.givesWay others), own)
  | _ => return none

end Net.Run
