import Net.Dns.Srv
import Net.Run.Read

/-!
# Names, and where a service is

`ask` is one of these. A record is `{"name": <name>, "type": <number>, "data": <hexadecimal digits>}`, with a `class` where that is not the
Internet's and a `ttl`, or `{"name": <name>, "service": [<priority>, <weight>, <port>, <target>]}`; a name is a text with dots, where `\.` is a dot
in a label and `\009` a byte that cannot be seen.

- `domainName` takes a name apart, from `value` or from its bytes, `hex`, writes it in both ways, and says whether it is the same as `other`
  or in that domain.
- `records` gives those of `all` that are about a `name` and of a `type`, with the seconds for which they can be kept, and the name that it
  stands for.
- `service` says for which name to ask to find a `service` of a `protocol` in a `domain`.
- `locate` puts the servers in the records of an answer (`answers`, `additional`, its `code`, and whether it `isCut`) in order: those about
  `question`, by the numbers of `draws` one after the other. It says whose addresses are still unknown, and where to connect to with those that
  the records of `known` have, at `port` when the `domain` itself is asked.
-/

namespace Net.Run

open Protocol (Json)
open Net.Dns

/-- A name of a domain as text. -/
def domainName (own : Json) : Option Name := own.bytes?.bind Name.read?

def ofDomainName (own : Name) : Json := .ofBytes own.write

def record? (own : Json) : Option Record := do
  let name ← (own.field? "name").bind domainName
  let class_ := ((own.field? "class").bind Json.nat?).getD Class.internet
  let ttl := ((own.field? "ttl").bind Json.nat?).getD 0
  match own.field? "service" with
  | some (.arr [priority, weight, port, target]) =>
    let own : Srv := { priority := ← priority.nat?, weight := ← weight.nat?, port := ← port.nat?, target := ← domainName target }
    return { name, type := Type.service, class_, ttl, data := ← (Srv.codec.write own).toOption }
  | some _ => none
  | none => return { name, type := ← (← own.field? "type").nat?, class_, ttl, data := ← (← own.field? "data").hex? }

def records (r : Json) (name : String) : Except String (List Record) :=
  r.getD name (fun own => own.arr?.bind (·.mapM record?)) []

/-- The next of some numbers, none above `most`, and 0 behind the last one. -/
def drawnFrom (most : Nat) : List Nat → Nat × List Nat
  | one :: more => (min one most, more)
  | [] => (0, [])

def ofServer (own : Srv × List Bytes) : Json :=
  .obj [("priority", ofNat own.1.priority), ("weight", ofNat own.1.weight), ("port", ofNat own.1.port),
    ("target", ofDomainName own.1.target), ("addresses", .arr (own.2.map .ofHex))]

/-- What is asked of names. -/
def ofNames : List (String × (Json → Answer)) := [
  ("domainName", fun r => do
    let own ← match r.field? "hex" with
      | some own => pure (own.hex?.bind fun own => (Name.codec.parse own).toOption)
      | none => pure (Name.read? (← bytes r "value"))
    let other := (r.field? "other").bind domainName
    return ofOption (fun own : Name => .obj [("labels", .arr (own.map .ofBytes)), ("written", ofDomainName own),
      ("bytes", ofOption .ofHex (Name.codec.write own).toOption), ("isSame", ofOption (.bool ∘ own.isSame) other),
        ("isIn", ofOption (.bool ∘ own.isIn) other)]) own),
  ("records", fun r => do
    let all ← records r "all"
    let name ← r.get "name" domainName
    let type ← nat r "type"
    let shown (one : Record) : Json :=
      .obj [("name", ofDomainName one.name), ("seconds", ofNat one.seconds), ("data", .ofHex one.data)]
    return .obj [("canonical", ofOption ofDomainName (canonical? all name)),
      ("records", .arr ((((canonical? all name).map (recordsOf all · type)).getD []).map shown)),
      ("addresses", .arr ((addressesOf all name).map .ofHex))]),
  ("service", fun r => do
    let domain ← r.get "domain" domainName
    return ofOption ofDomainName (Srv.question? (← bytes r "service") (← bytes r "protocol") domain)),
  ("locate", fun r => do
    let reply : Reply := { code := ← r.getD "code" Json.nat? 0, isCut := ← flag r "isCut", answers := ← records r "answers"
                           additional := ← records r "additional" }
    let some draws := (← r.getD "draws" Json.arr? []).mapM Json.nat? | throw "a number is drawn"
    let question ← r.get "question" domainName
    let domain ← r.getD "domain" domainName root
    let known ← records r "known"
    let port ← r.getD "port" Json.nat? 0
    let shown (own : Srv.Found) : Json := .obj [("found", named own),
      ("servers", .arr (match own with | .servers all => all.map ofServer | _ => [])),
      ("unknown", .arr ((own.unknown domain known).map ofDomainName)),
      ("attempts", .arr ((own.attempts domain port known).map fun (address, port) => .arr [.ofHex address, ofNat port]))]
    return ofOption (fun (found, _) => shown found) (reply.locate? drawnFrom draws question (← flag r "takesOthers" true)))]

end Net.Run
