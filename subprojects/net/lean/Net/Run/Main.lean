import Net.Run.Client
import Net.Run.Connections
import Net.Run.Dns
import Net.Run.Named
import Net.Run.Places
import Net.Run.Secured
import Net.Run.Tls

/-!
# The program that answers about protocols

`lean-web-net` answers a line of JSON for each line of JSON (spec 069 FR21). `ask` says what is asked for:

- values that stand for themselves, with one answer each: `Net.Run.Values`;
- what a client does, and a cache that lasts from one line to the next: `Net.Run.Client`;
- where else the resources of an origin are, and for which origins a connection is, which last as well: `Net.Run.Places`;
- a connection of HTTP/1.1 or HTTP/2, or messages of the first, which last until the next one: `Net.Run.Connections`;
- a connection of TLS, which has its own lines, `Net.Run.Tls`, and what else TLS has, `Net.Run.Secured`;
- names of domains, and which servers have a service: `Net.Run.Dns`;
- every structure, rule, table and range of codes by the name that its text gives it: `Net.Run.Named`.

So a program that is asked for a TLS connection has a `connect`, and one for HTTP an `http1`, `messages` or `http2`; `over` hands what comes
next to TLS or to HTTP, by the names `tls` and `http`, when there are both.
-/

namespace Net.Run

open Protocol (Json)

/-- What lasts from one line to the next. -/
structure All where
  tls : State := {}
  http : Option Http := none
  cache : CacheState := {}
  places : Places := {}
  /-- Whether the last connection that began was one of HTTP. -/
  isHttp : Bool := false

/-- The questions that have an answer by themselves. -/
def alone : List (String × (Json → Answer)) := readings ++ meanings ++ contents ++ decisions ++ ofNames ++ byName ++ ofTls

/-- The answer to a line, and what lasts. -/
def respondAll (own : All) (r : Json) : Except String (IO (Json × All)) := do
  let ask ← r.get "ask" Json.str?
  let isHttp ← match r.field? "over" with
    | none => pure (own.isHttp || ["http1", "messages", "http2"].contains ask)
    | some _ => oneOf [("http", true), ("tls", false)] r "over"
  if let some (said, places) ← askPlaces own.places r then return pure (said, { own with places })
  if let some answer := alone.lookup ask then
    let said ← answer r
    return pure (said, own)
  if let some (said, cache) ← askCache own.cache r then return pure (said, { own with cache })
  if isHttp && ask != "connect" then
    match ← askHttp own.http r with
    | some (said, http) => return pure (said, { own with http, isHttp := true })
    | none => throw s!"nothing to answer to `{ask}`"
  let next ← respond own.tls r
  return do
    let (said, tls) ← next
    return (said, { own with tls, isHttp := false })

end Net.Run

def main : IO UInt32 := Protocol.serveFrom {} Net.Run.respondAll
