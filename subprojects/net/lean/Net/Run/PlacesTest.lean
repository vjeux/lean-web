import Net.Run.Places

/-!
# What the program says of other places

The answers of `Net.Run.Places` to requests, one behind the other, as they are printed.
-/

namespace Net.Run.PlacesTest

open Protocol (Json)

/-- What is answered to these requests, each behind what the ones before it have left; `none` for one that is no request. -/
def said (all : List (String × List (String × Json))) : List (Option String) :=
  (all.foldl (fun (own, out) (ask, fields) =>
    match askPlaces own (.obj (("ask", .str ask) :: fields)) with
    | .ok (some (answer, own)) => (own, out ++ [some (toString answer)])
    | _ => (own, out ++ [none])) (({} : Places), [])).2

private def text (name value : String) : String × Json := (name, .str value)

private def number (name : String) (value : Int) : String × Json := (name, .num value)

private def list (name : String) (all : List String) : String × Json := (name, .arr (all.map Json.str))

/-- spec 069 FR18, FR21: a client that hears of an alternative service, goes there, and hears that it was the wrong place: the values of RFC 7838, 3.1. -/
def answers_about_services : Bool :=
  let a := text "uri" "https://www.example.com/x"
  let service : Json := .arr [.str "h2", .str "www.example.com", .num 8000]
  let known := "[{\"origin\":\"https://www.example.com\",\"service\":[\"h2\",\"www.example.com\",8000],\"until\":130,\"persists\":false}]"
  let itself := "{\"to\":[\"www.example.com\",443],\"protocol\":null,\"name\":\"www.example.com\",\"fields\":[]}"
  said [("altSvc", [list "lines" ["h2=\":8000\"; ma=60; x=y, h3=\"b.test:1\"; ma=\"86400\""]]), ("altSvc", [list "lines" ["x"]]),
    ("hear", [a, number "status" 200, number "came" 100, ("fields", .arr [.arr [.str "Age", .str "30"], .arr [.str "Alt-Svc", .str "h2=\":8000\"; ma=60"]])]),
    ("ways", [a, number "now" 129]), ("plan", [a, number "now" 129, ("there", .arr [.null])]),
    ("isAssured", [a, ("service", service), text "chosen" "h2", list "names" ["www.example.com"]]),
    ("isAssured", [a, ("service", service), text "chosen" "h2", list "names" ["other.example.com"]]),
    ("refused", [a, ("service", service)]), ("ways", [a, number "now" 129]),
    ("told", [a, text "value" "h2=\":8000\"; ma=30", number "came" 100]), ("moved", []), ("places", [("rules", .obj [("odd", .bool true)])])] ==
  [some "\"h2=\\\":8000\\\"; ma=60, h3=\\\"b.test:1\\\"\"", some "null", some known,
    some ("[{\"to\":[\"www.example.com\",8000],\"protocol\":\"h2\",\"name\":\"www.example.com\",\"fields\":[[\"Alt-Used\",\"www.example.com:8000\"]]}," ++ itself ++ "]"),
    some "{\"takes\":[\"www.example.com\",443],\"opens\":[\"www.example.com\",8000]}", some "true", some "false",
    some "[]", some ("[" ++ itself ++ "]"), some known, some "[]", none]

#guard answers_about_services

/-- spec 069 FR18, FR21: the origins of a connection to an alternative service, by the example of RFC 8336, 2.3: the first one has the port of the service, so that the
origin itself has to be named. -/
def answers_about_origins : Bool :=
  let a := text "uri" "https://example.com"
  let names := list "names" ["example.com"]
  said [("set", [a, text "serverName" "example.com", text "address" "192.0.2.1", number "port" 8443]), ("mayGo", [a, names]), ("add", [list "origins" []]),
    ("mayGo", [a, names]), ("add", [list "origins" ["https://example.com", "x"]]), ("mayGo", [a, names]), ("mayGo", [a]), ("misdirected", [a]), ("mayGo", [a, names]),
    ("givesWay", [("others", .arr [.null, .arr [.str "https://example.com:8443", .str "https://b.test"]])]),
    ("choose", [a, ("connections", .arr [.obj [text "made" "https://b.test"], .obj [text "made" "https://example.com"]])]), ("add", [list "origins" ((List.range 1000).map fun n => s!"https://a{n}")])] ==
  [some "null", some "true", some "[\"https://example.com:8443\"]", some "false", some "[\"https://example.com:8443\",\"https://example.com\"]", some "true", some "false",
    some "[\"https://example.com:8443\"]", some "false", some "true", some "1", some "\"tooMany\""]

#guard answers_about_origins

end Net.Run.PlacesTest
