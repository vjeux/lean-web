import Protocol.Batch
import Run.Harness

/-!
# `lean-web-wpt`

It answers the suite `wpt`, a line of JSON for a line of JSON (spec 004 FR2, FR18), and talks with the suite's own model of the server of web-platform-tests while a page runs.

- `{"open": "<address>", "type": "<its Content-Type>", "file": "<path>", "steps": <n>}` opens a page, with its bytes in a file, or as hexadecimal digits in `body`.
- It answers `{"wants": [["GET", "<address>"], …]}` where the page waits for the network. Then `{"brings": [<answer>, …]}` has an answer for each: `{"status", "reason", "headers": [[name, value], …], "file": "<path>"}`, or `"body"`
  with the bytes as hexadecimal digits in the place of `file`; `{"error": true}` for a network error; or `{"stops": "<why>"}` where the server would run a program that the suite has no model of.
- It answers `{"said": […], "stops": [[<why>, "<numbers of subtests>"], …], "waits": […], "errors": […], "over": null, "steps": <n>}` when the results are there or nothing goes on any more, with the reason in `over` when the page
  can't. What `said` has is the business of `tests/wpt/report.js`, and `waits` names what would have gone on and isn't written yet.

The window of an origin and the texts that were parsed are kept for the next page.
-/

open Ecma Run Run.Harness
open Protocol (Json)

/-- What the program keeps between two lines. -/
structure Kept (R : Interfaces.Ready) where
  window : Option (Window R) := none
  trees : Machine.Trees Interfaces.M R.program.parser := []
  page : Option ((S : Setting R) × List (Utf16 × Utf16) × Machine.Again (Live S)) := none

def textOfUnits (s : Utf16) : String := Interfaces.textOf (.str (Interfaces.M.strLit s))

def answerOf {R : Interfaces.Ready} (window : Option (Window R)) {S : Setting R} : Came S → Json × Kept R
  | .over live why =>
    let page := live.config.host.page
    (.obj [("said", .arr (page.printed.reverse.map .str)), ("stops", .arr (live.stops.reverse.map fun (why, tests) => .arr [.str why, .str tests])), ("waits", .arr ((waitsFor live).map .str)),
      ("errors", .arr (page.page.ledger.errors.reverse.map fun one => .str (if one.name.isEmpty then one.message else s!"{one.name}: {one.message}"))),
      ("over", match why with | some why => .str why | none => .null), ("steps", .num live.config.steps)], { window, trees := live.trees })
  | .wants requests live =>
    (.obj [("wants", .arr (requests.map fun (method, url) => .arr [.str (textOfUnits method), .str (textOfUnits url)]))], { window, trees := [], page := some ⟨S, requests, live⟩ })

/-- The bytes that a request has, in a file or as they are. -/
def bytesIn (request : Json) : Except String (IO ByteArray) := do
  if let some (.str file) := request.field? "file" then return IO.FS.readBinFile file
  let body ← request.get "body" Json.hex?
  return pure body

/-- An answer of the server to one request: a route, or why there is none. -/
def read (request : Utf16 × Utf16) (answer : Json) : Except String (IO (Web.Route ⊕ (Utf16 × Utf16 × String))) := do
  let (method, url) := request
  let route (r : Host.ResponseSpec) : Web.Route ⊕ (Utf16 × Utf16 × String) := .inl { method, url, responses := [r] }
  if let some why := answer.field? "stops" then
    let some why := why.str? | .error "`stops` is a text"
    return pure (.inr (method, url, why))
  if (answer.field? "error").isSome then return pure (route .networkError)
  let status ← answer.get "status" Json.nat?
  let reason ← answer.get "reason" Json.str?
  let headers ← (← answer.get "headers" Json.arr?).mapM fun one => match one with
    | .arr [.str name, .str value] => .ok (name.toUTF8, value.toUTF8)
    | _ => .error "a header is `[name, value]`"
  let body ← bytesIn answer
  return do return route (.response { status, statusText := reason.toUTF8, headers, body := ← body })

/-- The part of an address that says whose page it is: its scheme, host and port. -/
def originOf (address : String) : String := "/".intercalate ((address.splitOn "/").take 3)

def answer (R : Interfaces.Ready) (kept : Kept R) (request : Json) : Except String (IO (Json × Kept R)) := do
  match request.field? "brings", kept.page with
  | some (.arr answers), some ⟨_, requests, live⟩ =>
    if answers.length != requests.length then .error "an answer for each request" else
    let read ← (requests.zip answers).mapM fun (request, answer) => read request answer
    return do
      let all ← read.mapM id
      return answerOf kept.window (goOnWith (all.filterMap fun | .inl route => some route | _ => none) (all.filterMap fun | .inr stop => some stop | _ => none) live)
  | some _, _ => .error "no page waits for answers"
  | none, _ =>
    request.only ["open", "type", "file", "body", "steps"]
    let address ← request.get "open" Json.str?
    let type ← request.get "type" Json.str?
    let bytes ← bytesIn request
    let steps ← request.get "steps" Json.nat?
    let isOfIt (W : Window R) : Bool := originOf W.setting.address == originOf address
    let window ← match kept.window.filter isOfIt with
      | some window => .ok window
      | none => Window.new R (originOf address ++ "/") steps
    return do return answerOf (some window) (openIn window kept.trees address type (← bytes) steps)

def main : IO UInt32 := do
  match ready with
  | .ok R => Protocol.serveFrom {} (answer R)
  | .error why => IO.eprintln why; return 2
