import Net.Cookies.Request
import Net.Run.Read

/-!
# The cookies of a client, asked from outside

`{"ask": "cookies", "do": …, "now": <milliseconds since 1970>, "suffixes": [<public suffixes>]}`, where `do` is one of these, and the cookies last from one line to the next:

- `begin` forgets all of them, and takes `limits` and a `policy`.
- `send` says the `Cookie` field of a request for `uri`, and `receive` takes the `status` and the `fields` of its response. `documents` are the origins of whoever asks, from the document to that of the window, or `worker` with the
  `documents` that it is for; without either nobody asks. `isTopNavigation` and `isSafe` say what the request is, and `reloads` of which site it was the first time.
- `read` says what `document.cookie` is in a document at `uri` with the `documents` around it, and `write` sets it to `value`.
- `end` ends the session, and `all` tells what there is.
- `host` is the canonical form of a `host`, whose labels of other characters than ASCII have their A-labels in `labels`.

Cookies go out in hexadecimal digits, for they are bytes.
-/

namespace Net.Run

open Protocol (Json)
open Net.Http Net.Cookies

/-- The cookies, and how they are kept. -/
structure CookieJar where
  jar : Jar := {}
  limits : Limits := {}
  policy : Policy := {}

def originsOf (r : Json) (name : String) : Except String (Option (List (Option Origin))) :=
  r.getD name (fun
    | .arr all => some (some (all.map fun own => own.bytes?.bind fun own => (Uri.parse own).origin?))
    | _ => none) none

def sameSiteName : SameSite → String
  | .strict => "strict"
  | .lax => "lax"
  | .unset => "unset"
  | .none => "none"

def cookieOf (own : Cookie) : Json :=
  .obj [("name", .ofHex own.name), ("value", .ofHex own.value), ("host", .ofBytes own.host), ("path", .ofHex own.path.write), ("hostOnly", .bool own.hostOnly), ("secure", .bool own.secure),
    ("httpOnly", .bool own.httpOnly), ("sameSite", .str (sameSiteName own.sameSite)), ("expires", ofOption (fun time : Int => .str (toString time)) own.expiry)]

def askCookies (own : CookieJar) (r : Json) : Except String (Json × CookieJar) := do
  let ask ← r.get "do" Json.str?
  if ask == "host" then
    let labels ← r.getD "labels" (fun own => (Json.arr? own).bind (·.mapM pair?)) []
    return (ofOption .ofBytes (canonicalHost? (fun label => labels.lookup label) (← bytes r "host")), own)
  if ask == "begin" then
    let limits ← r.getD "limits" some (.obj [])
    limits.only ["age", "perHost", "total", "unsafeFor"]
    let policy ← r.getD "policy" some (.obj [])
    policy.only ["isOn", "endsWithSession", "blocksOtherSites"]
    let first : Limits := {}
    return (.null, {
      limits := { age := (← nat? limits "age").elim first.age Int.ofNat, perHost := (← nat? limits "perHost").getD first.perHost, total := (← nat? limits "total").getD first.total
                  unsafeFor := (← nat? limits "unsafeFor").elim first.unsafeFor Int.ofNat }
      policy := { isOn := ← flag policy "isOn" true, endsWithSession := ← flag policy "endsWithSession", blocksOtherSites := ← flag policy "blocksOtherSites" } })
  if ask == "end" then return (.null, { own with jar := own.jar.endSession })
  if ask == "all" then return (.arr (own.jar.cookies.map cookieOf), own)
  let now : Int := ← nat r "now"
  let suffixes := (← strings r "suffixes").map String.toUTF8
  let isSuffix : Suffixes := suffixes.contains
  let uri ← uri r "uri"
  let documents ← originsOf r "documents"
  let client ← match ← bytes? r "worker" with
    | some worker => pure (some (siteOfWorker isSuffix (Uri.parse worker).origin? (documents.getD [])))
    | none => pure (documents.map (siteForCookies isSuffix))
  let asking : Asking := { uri, client, isTopNavigation := ← flag r "isTopNavigation", isSafe := ← flag r "isSafe" true
                           reloads := ← r.getD "reloads" (fun | .bool own => some (some own) | _ => none) none }
  match ask with
  | "send" =>
    let (jar, field) := own.jar.sent isSuffix own.limits own.policy now asking
    return (.obj [("cookie", ofOption (fun own : Field => .ofHex own.value) field)], { own with jar })
  | "receive" => return (.null, { own with jar := own.jar.received isSuffix own.limits own.policy now asking (← nat r "status") (← fields r) })
  | "read" =>
    let (jar, value) := own.jar.seen isSuffix own.limits now uri (client.getD uri.origin?)
    return (.obj [("cookie", .ofHex value)], { own with jar })
  | "write" => return (.null, { own with jar := own.jar.set isSuffix own.limits now uri (client.getD uri.origin?) (← digits r "value") })
  | other => throw s!"nothing to do for `{other}`"

end Net.Run
