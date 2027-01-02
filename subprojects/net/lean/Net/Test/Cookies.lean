import Net.Cookies.Request

/-!
# Tests of cookies

What `Set-Cookie` says and which cookies a request has, by the two drafts, at the limits of their sentences. What three browsers do with the same is in `spec-data/layered-cookies/02/examples.txt` and
`spec-data/httpbis-rfc6265bis/22/examples.txt`; here is besides what no page can show: how room is made, and what somebody has set.
-/

namespace Net.Test.Cookies

open Net.Http Net.Cookies

def text (own : Bytes) : String := (String.fromUTF8? own).getD "?"

def isSuffix : Suffixes := fun host => ["example", "io", "github.io"].contains (text host)

/-- Jan 2 2027, in milliseconds. -/
def now : Int := 1798848000000

def asking (uri : String) (client : Option String := none) (isTopNavigation := false) (isSafe := true) : Asking :=
  { uri := Uri.parse uri.toUTF8, client := client.map fun own => (Uri.parse own.toUTF8).origin?, isTopNavigation, isSafe }

/-- The cookies behind some responses, each with its address and one `Set-Cookie`. -/
def jar (all : List (String × String)) (limits : Limits := {}) (policy : Policy := {}) : Jar :=
  (all.zipIdx.foldl (fun (own : Jar) ((uri, value), i) =>
    own.received isSuffix limits policy (now + i) (asking uri) 200 [field "Set-Cookie" value]) {})

/-- What a request has as `Cookie`, "-" for none. -/
def sent (own : Jar) (to : Asking) (later : Int := 1000) (policy : Policy := {}) : String :=
  ((own.sent isSuffix {} policy (now + later) to).2.map fun own => text own.value).getD "-"

def both (set at_ : String) (value : String) (later : Int := 1000) : String := sent (jar [(set, value)]) (asking at_) later

/-- spec 069 FR13: dates in the forms that there are, and where a part of one stops being one. -/
def dates_of_cookies : Bool :=
  let read (own : String) : Option Int := readDate own.toUTF8
  ["Thu, 01 Jan 1970 00:00:10 GMT", "1 jan 70 0:0:10", "00:00:10 1970 Jan 1", "Jan 1 00:00:10 1970", "1-Jan-1970 00:00:10", "1 January 1970 00:00:10.5", "1 Jan 01970 000:00:0010", "1 Jan 1970 00:00:10x"].all (fun own => read own == some 10) &&
  read "Wed, 09 Jun 2021 10:18:15 GMT" == some 1623233895 && read "Sun, 06 Nov 1994 08:49:37 GMT" == some 784111777 && read "29 Feb 2000 00:00:00" == some 951782400 &&
  read "1 Jan 69 00:00:00" == some 3124224000 && read "1 Jan 0999 00:00:00" == some (-30641760000) &&
  ["", "1 Jan 1970", "1 Jan 1970 00:00", "1 Jan 00:00:00", "Jan 1970 00:00:00", "1 1970 00:00:00", "1st Jan 1970 00:00:00", "001 Jan 1970 00:00:00", "1 Jan 1970x 00:00:00", "1 Jan 7 00:00:00", "1 Jan 970 00:00:00",
    "0 Jan 1970 00:00:00", "32 Jan 1970 00:00:00", "31 Apr 1970 00:00:00", "29 Feb 1900 00:00:00", "1 Jan 1970 24:00:00", "1 Jan 1970 00:60:00", "1 Jan 1970 00:00:60"].all fun own => (read own).isNone

#guard dates_of_cookies

/-- spec 069 FR13: where a cookie goes by its path, and which one it has without one (draft-ietf-httpbis-layered-cookies, 5.3.3 and 5.3.4). -/
def paths_of_cookies : Bool :=
  let goes (request cookie : String) : Bool := (Path.parse request.toUTF8).matches (.parse cookie.toUTF8)
  let default (own : String) : String := text (Path.default (.parse own.toUTF8)).write
  goes "/foo" "/foo" && goes "/foo/" "/foo" && goes "/foo/bar" "/foo" && goes "/foo/bar" "/foo/" && goes "/a" "/" && !goes "/foobar" "/foo" && !goes "/foo" "/foo/" && !goes "/Foo" "/foo" && !goes "/" "/foo" &&
  default "/" == "/" && default "/a" == "/" && default "/a/b" == "/a" && default "/a/b/" == "/a/b" && default "/a//" == "/a/"

#guard paths_of_cookies

/-- spec 069 FR13: to which hosts a cookie goes: the one that set it, or with `Domain` one above it and all below that, but no public suffix; and none below an address. -/
def hosts_of_cookies : Bool :=
  let at_ (set value : String) : List String := ["https://site.example/", "https://www.site.example/", "https://a.www.site.example/"].map (both set · value)
  at_ "https://www.site.example/" "a=b" == ["-", "a=b", "-"] && at_ "https://www.site.example/" "a=b; Domain=site.example" == ["a=b", "a=b", "a=b"] &&
  at_ "https://www.site.example/" "a=b; Domain=.SITE.example" == ["a=b", "a=b", "a=b"] && at_ "https://www.site.example/" "a=b; Domain=" == ["-", "a=b", "-"] &&
  ["ite.example", "a.www.site.example", "other.example", "example", "..site.example", ".", "%73ite.example", "site.example.", "ü.site.example"].all (fun own => at_ "https://www.site.example/" s!"a=b; Domain={own}" == ["-", "-", "-"]) &&
  both "https://github.io/" "https://github.io/" "a=b; Domain=github.io" == "a=b" && both "https://github.io/" "https://a.github.io/" "a=b; Domain=github.io" == "-" &&
  both "http://10.0.0.1/" "http://10.0.0.1/" "a=b; Domain=10.0.0.1" == "a=b" && both "http://10.0.0.1/" "http://10.0.0.1/" "a=b; Domain=0.0.1" == "-" &&
  domainMatches "1.2.3.4".toUTF8 "3.4".toUTF8 == false && domainMatches "a.3.4x".toUTF8 "3.4x".toUTF8

#guard hosts_of_cookies

/-- spec 069 FR13: the canonical form of a host (draft-ietf-httpbis-rfc6265bis, 5.1.2): lower case, and the A-label of a label in other letters, which who calls it makes. -/
def canonical_hosts : Bool :=
  let toAscii (own : Bytes) : Option Bytes := if text own == "bücher" then some "xn--bcher-kva".toUTF8 else if text own == "xn--bcher-kva" then some own else none
  let of (own : String) : Option String := (canonicalHost? toAscii own.toUTF8).map text
  of "WWW.Example" == some "www.example" && of "bücher.example" == some "xn--bcher-kva.example" && of "XN--bcher-kva.example" == some "xn--bcher-kva.example" && of "xn--x.example" == none && of "a_b.example" == none && of "ab--c.example" == none

#guard canonical_hosts

/-- spec 069 FR13: names and values: what stands around `=`, what has neither or too much, and which bytes end it all (draft-ietf-httpbis-layered-cookies, 5.4.2). -/
def names_and_values : Bool :=
  let of (own : String) : Option (String × String) := (parse {} now [.empty] own.toUTF8).map fun own => (text own.name, text own.value)
  let many (n : Nat) : String := "".pushn 'a' n
  of " a = b ; Path=/" == some ("a", "b") && of "a" == some ("", "a") && of "=a=b" == some ("", "a=b") && of "a=" == some ("a", "") && of "a=b=c" == some ("a", "b=c") && of "a=\"b\"" == some ("a", "\"b\"") && of "a=%41" == some ("a", "%41") &&
  of "a=b\tc" == some ("a", "b\tc") && ["", "=", " ; Path=/", "a=b\x01", "a=b\x7f", "a=b; Path=/\x1f"].all (fun own => (of own).isNone) &&
  (of (many 4096)).isSome && (of (many 4097)).isNone && (of s!"a={many 4095}").isSome && (of s!"a={many 4096}").isNone

#guard names_and_values

/-- spec 069 FR13: attributes: their names in any case, the last one of a name, and `Max-Age` before `Expires` (draft-ietf-httpbis-layered-cookies, 5.4.2). -/
def attributes_of_cookies : Bool :=
  let of (own : String) : Option Cookie := parse {} now ["a".toUTF8, "b".toUTF8] own.toUTF8
  let expiry (own : String) : Option (Option Int) := (of s!"a=b; {own}").map (·.expiry)
  let path (own : String) : Option (String × Bool) := (of s!"a=b; {own}").map fun own => (text own.path.write, own.hasPath)
  let site (own : String) : Option SameSite := (of s!"a=b; {own}").map (·.sameSite)
  expiry "Max-Age=10" == some (some (now + 10000)) && expiry "max-age=10; Expires=Thu, 01 Jan 1970 00:00:00 GMT" == some (some (now + 10000)) && expiry "Expires=Thu, 01 Jan 1970 00:00:10 GMT" == some (some 10000) &&
  expiry "Expires=Thu, 01 Jan 1970 00:00:00 GMT; Expires=x" == some none && expiry "Max-Age=0; Max-Age=x" == some (some earliest) && expiry "Max-Age=-5" == some (some earliest) && expiry "Max-Age=0" == some (some earliest) &&
  expiry "Max-Age=99999999999" == some (some (now + 34560000000)) && expiry "Expires=Fri, 01 Jan 2038 00:00:00 GMT" == some (some (now + 34560000000)) &&
  ["Max-Age=", "Max-Age=+1", "Max-Age=1x", "Max-Age=-", "Max-Age=--1", "Max-Age=\"1\"", s!"Max-Age={"".pushn '1' 1025}"].all (fun own => expiry own == some none) &&
  path "Path=/x" == some ("/x", true) && path "PATH=/x; Path=y" == some ("/a", false) && path "Path=/x; Path=" == some ("/a", false) && path "" == some ("/a", false) && path s!"Path=/x; Path=/{"".pushn 'y' 1024}" == some ("/x", true) &&
  site "SameSite=none" == some .none && site "SameSite=STRICT" == some .strict && site "SameSite=Lax; SameSite=x" == some .lax && site "SameSite=x" == some .unset &&
  (of "a=b; secure=no; HttpOnly").map (fun own => (own.secure, own.httpOnly)) == some (true, true) && (of "a=b; Secured; HttpOnly2").map (fun own => (own.secure, own.httpOnly)) == some (false, false)

#guard attributes_of_cookies

/-- spec 069 FR13: names that say more than is so are refused, in any case, and so are values without a name that say it (draft-ietf-httpbis-layered-cookies, 5.4.3). -/
def prefixes_of_cookies : Bool :=
  let keeps (own : String) : Bool := both "https://site.example/a/b" "https://site.example/a/b" own != "-"
  ["__Secure-a=b; Secure", "__Host-a=b; Secure; Path=/", "__Http-a=b; Secure; HttpOnly", "__Host-Http-a=b; Secure; HttpOnly; Path=/", "__Secure=b", "x__Host-a=b", "=__Secure"].all keeps &&
  ["__Secure-a=b", "__secure-a=b", "__Host-a=b; Path=/", "__Host-a=b; Secure", "__HOST-a=b; Secure; Path=/a", "__Host-a=b; Secure; Path=/; Domain=site.example", "__Http-a=b; Secure", "__http-a=b; HttpOnly", "__Host-Http-a=b; Secure; Path=/",
    "__Host-Http-a=b; Secure; HttpOnly", "=__Secure-a", "__host-a; Secure; Path=/", "=__HTTP-a; Secure; HttpOnly"].all (!keeps ·)

#guard prefixes_of_cookies

/-- spec 069 FR13: a cookie of the same name, host and path is replaced and keeps its place; a script replaces none for HTTP alone, and a connection that is not secure none that is (draft-ietf-httpbis-layered-cookies, 5.4.3). -/
def cookies_that_replace_others : Bool :=
  let site := "https://site.example/"
  let script (own : Jar) (value : String) : Jar := own.set isSuffix {} (now + 10) (Uri.parse site.toUTF8) (Uri.parse site.toUTF8).origin? value.toUTF8
  let all (own : List (String × String)) : String := sent (jar own) (asking site)
  all [(site, "a=b"), (site, "a=c")] == "a=c" && all [(site, "a=b"), (site, "c=d"), (site, "a=e; Secure")] == "a=e; c=d" && all [(site, "a=b"), (site, "c=d"), (site, "a=e; Max-Age=0"), (site, "a=f")] == "c=d; a=f" &&
  all [(site, "a=b"), (site, "a=c; Domain=site.example")] == "a=b; a=c" && all [(site, "a=b; Secure"), ("http://site.example/", "a=c")] == "a=b" && all [(site, "a=b; Secure"), ("http://site.example/", "c=d")] == "a=b; c=d" &&
  sent (script (jar [(site, "a=b; HttpOnly")]) "a=c") (asking site) == "a=b" && sent (script (jar [(site, "a=b")]) "a=c") (asking site) == "a=c" && sent (script {} "a=b; HttpOnly") (asking site) == "-" &&
  text ((jar [(site, "a=b; HttpOnly"), (site, "c=d")]).seen isSuffix {} (now + 10) (Uri.parse site.toUTF8) (Uri.parse site.toUTF8).origin?).2 == "c=d"

#guard cookies_that_replace_others

/-- spec 069 FR13: which cookies go where who asks is of another site: with `Strict` none, with `Lax` those of a window that goes there by a safe method, without a word these and for two minutes those of a form, and with `None` all. -/
def sites_of_requests : Bool :=
  let site := "https://site.example/"
  let other := some "https://other.example/"
  let ways := [asking site other, asking site other true, asking site other true false, asking site (some "https://www.site.example/"), asking site, asking site (some "http://site.example/")]
  let of (value : String) (later : Int := 1000) : List Bool := ways.map fun way => sent (jar [(site, value)]) way later != "-"
  of "a=b; SameSite=Strict" == [false, false, false, true, true, false] && of "a=b; SameSite=Lax" == [false, true, false, true, true, false] && of "a=b" == [false, true, true, true, true, false] &&
  of "a=b" 120001 == [false, true, false, true, true, false] && of "a=b; SameSite=None; Secure" == [true, true, true, true, true, true] && of "a=b; SameSite=None" == [false, false, false, false, false, false]

#guard sites_of_requests

/-- spec 069 FR13: the site for cookies of a document in others, and of a worker (draft-ietf-httpbis-rfc6265bis, 5.2.1 and 5.2.2.1), and what a document asked for again had (5.2). -/
def sites_for_cookies : Bool :=
  let origin (own : String) : Option Origin := (Uri.parse own.toUTF8).origin?
  let (a, b, c) := (origin "https://a.site.example", origin "https://site.example", origin "https://other.example")
  siteForCookies isSuffix [a, b] == b && siteForCookies isSuffix [a] == a && siteForCookies isSuffix [a, c, b] == none && siteForCookies isSuffix [a, none, b] == none && siteForCookies isSuffix [c, b] == none &&
  siteOfWorker isSuffix a [b, a] == a && siteOfWorker isSuffix a [b, c] == none && siteOfWorker isSuffix a [] == a && siteOfWorker isSuffix a [none] == none &&
  isSameSite isSuffix (origin "https://a.github.io") (origin "https://b.github.io") == false && isSameSite isSuffix (origin "https://github.io") (origin "https://github.io") && isSameSite isSuffix (origin "http://10.0.0.1") (origin "http://10.0.0.1:81") &&
  ({ asking "https://site.example/" (some "https://other.example") with reloads := some true }).isSameSite isSuffix && !({ asking "https://site.example/" with reloads := some false }).isSameSite isSuffix

#guard sites_for_cookies

/-- spec 069 FR13: a cookie whose time is over is out of the store when another one comes (draft-ietf-httpbis-layered-cookies, 5.5.3): a secure one hides none that is set without TLS, one for HTTP alone keeps no script from setting its name, and the new one has a place and a time of its own. While it lasts it does all three. -/
def cookies_that_expired : Bool :=
  let site := "https://site.example/"
  let after (first : List (String × String)) (next : Jar → Jar) : String := sent (next (jar first)) (asking site) 10000
  let plain (own : Jar) : Jar := own.received isSuffix {} {} (now + 10000) (asking "http://site.example/") 200 [field "Set-Cookie" "a=2"]
  let again (own : Jar) : Jar := own.received isSuffix {} {} (now + 10000) (asking site) 200 [field "Set-Cookie" "a=2"]
  let script (own : Jar) : Jar := own.set isSuffix {} (now + 10000) (Uri.parse site.toUTF8) (Uri.parse site.toUTF8).origin? "a=2".toUTF8
  after [(site, "a=1; Secure; Max-Age=1")] plain == "a=2" && after [(site, "a=1; Secure; Max-Age=100")] plain == "a=1" &&
  after [(site, "a=1; HttpOnly; Max-Age=1")] script == "a=2" && after [(site, "a=1; HttpOnly; Max-Age=100")] script == "a=1" &&
  after [(site, "a=1; Max-Age=1"), (site, "b=1")] again == "b=1; a=2" && after [(site, "a=1; Max-Age=100"), (site, "b=1")] again == "a=2; b=1"

#guard cookies_that_expired

/-- spec 069 FR13: how room is made: what has expired, then those of a host that are too many, which are not secure first and which were used the longest ago, and then those of all hosts; and what a session leaves (draft-ietf-httpbis-layered-cookies, 5.2). -/
def room_for_cookies : Bool :=
  let site := "https://site.example/"
  let limits : Limits := { perHost := 2, total := 3 }
  let all (own : Jar) : List String := own.cookies.map fun own => text own.name
  let three := jar [(site, "a=1; Secure"), (site, "b=2"), (site, "c=3; Secure")] limits
  let used := (jar [(site, "a=1"), (site, "b=2")] limits).sent isSuffix limits {} (now + 50) { asking site with uri := Uri.parse "https://site.example/".toUTF8 }
  let four := jar [("https://a.example/", "a=1"), ("https://b.example/", "b=2"), ("https://c.example/", "c=3"), ("https://d.example/", "d=4")] limits
  all three == ["a", "c"] && all four == ["b", "c", "d"] && all used.1 == ["a", "b"] && all (jar [(site, "a=1"), (site, "b=2"), (site, "c=3")] limits) == ["b", "c"] &&
  all (jar [(site, "a=1; Max-Age=10"), (site, "b=2")]).endSession == ["a"] && sent (jar [(site, "a=1; Max-Age=10")]) (asking site) 9000 == "a=1" && sent (jar [(site, "a=1; Max-Age=10")]) (asking site) 10001 == "-" &&
  ((jar [(site, "a=1; Max-Age=10"), (site, "b=2")]).collect {} (now + 20000) "site.example".toUTF8).2.map (fun own => text own.name) == ["a"]

#guard room_for_cookies

/-- spec 069 FR13: what somebody has set: no cookies at all, none that outlast the session, and none for requests of other sites (draft-ietf-httpbis-layered-cookies, 7); and a response with a status below 200 sets none. -/
def policies_of_cookies : Bool :=
  let site := "https://site.example/"
  let of (policy : Policy) : Jar := jar [(site, "a=1; Max-Age=10"), (site, "b=2; SameSite=None; Secure")] {} policy
  (of { isOn := false }).cookies.isEmpty && sent (of {}) (asking site) 1000 { isOn := false } == "-" && (of { endsWithSession := true }).endSession.cookies.isEmpty && (of {}).endSession.cookies.length == 1 &&
  sent (of {}) (asking site (some "https://other.example/")) 1000 { blocksOtherSites := true } == "-" && sent (of {}) (asking site (some "https://other.example/")) == "b=2" &&
  (({} : Jar).received isSuffix {} {} now (asking site) 103 [field "Set-Cookie" "a=b"]).cookies.isEmpty && (({} : Jar).received isSuffix {} {} now (asking site) 404 [field "Set-Cookie" "a=b"]).cookies.length == 1

#guard policies_of_cookies

/-- spec 069 FR13: the order of cookies in a request: the longer path first, then the older one; and one without a name is its value (draft-ietf-httpbis-layered-cookies, 5.4.5 and 5.4.6). -/
def order_of_cookies : Bool :=
  let at_ := "https://site.example/x/y"
  sent (jar [(at_, "a=1; Path=/"), (at_, "b=2; Path=/x/y"), (at_, "c=3; Path=/x"), (at_, "d=4; Path=/")]) (asking at_) == "b=2; c=3; a=1; d=4" && sent (jar [(at_, "a"), (at_, "b=")]) (asking at_) == "a; b=" &&
  -- Two without a name have the same one.
  sent (jar [(at_, "a"), (at_, "b="), (at_, "=c")]) (asking at_) == "c; b="

#guard order_of_cookies

end Net.Test.Cookies
