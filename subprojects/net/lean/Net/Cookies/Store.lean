import Net.Cookies.Cookie

/-!
# Reading `Set-Cookie`, and the cookies that a client has

"Parse a Cookie", "Store a Cookie", "Retrieve Cookies" and "Serialize Cookies" of draft-ietf-httpbis-layered-cookies, 5.4, and what makes room, 5.2. Everything here gets the time, in
milliseconds since 1970, from whoever calls it, and which domains are public suffixes.
-/

namespace Net.Cookies

open Net.Http

/-- What the text leaves to a client. -/
structure Limits where
  /-- How long a cookie lasts at most, whatever it says: 400 days or less (draft-ietf-httpbis-layered-cookies, 5.1.1), here in milliseconds.
  [draft-ietf-httpbis-layered-cookies: 5.1.1/7, 8; draft-ietf-httpbis-rfc6265bis: 5.5/1 to 4; 5.6.1/7; 5.6.2/11] -/
  age : Int := 400 * 86400000
  /-- How many cookies a host can have: 50 or more (draft-ietf-httpbis-layered-cookies, 5.1.1).
  [draft-ietf-httpbis-layered-cookies: 5.1.1/3, 4; draft-ietf-httpbis-rfc6265bis: 6.1/2, 3, 5] -/
  perHost : Nat := 180
  /-- How many there can be of all hosts: 3000 or more (draft-ietf-httpbis-layered-cookies, 5.1.1).
  [draft-ietf-httpbis-layered-cookies: 5.1.1/5, 6; draft-ietf-httpbis-rfc6265bis: 6.1/2, 4, 5] -/
  total : Nat := 3300
  /-- How long a cookie that says nothing of `SameSite` also goes with a form that another site sends, "Lax-allowing-unsafe": two minutes are enough for the sites that need it (draft-ietf-httpbis-rfc6265bis, 5.6.7.2).
  [draft-ietf-httpbis-rfc6265bis: 5.6.7.2/2, 5, 6, 8 to 11, 14, 16] -/
  unsafeFor : Int := 120000
deriving DecidableEq, Repr

/-- The earliest time that there is: the one that ECMAScript has. -/
def earliest : Int := -8640000000000000

/-! ## Reading one -/

/-- Bytes between each `;`. -/
def piecesOf (own : Bytes) : List Bytes := (own.toList.splitOn 0x3b).map fun piece => ⟨piece.toArray⟩

/-- What stands in front of the first `=` and behind it, without white space around either; none in front where there is no `=`. -/
def pairOf (own : Bytes) : Option Bytes × Bytes :=
  let (first, rest) := own.toList.span (· != 0x3d)
  match rest with
  | _ :: value => (some (trim ⟨first.toArray⟩), trim ⟨value.toArray⟩)
  | [] => (none, trim own)

/-- A cookie while its attributes are read, with the times that `Expires` and `Max-Age` say. -/
structure Reading where
  cookie : Cookie
  expires : Option Int := none
  maxAge : Option Int := none

/-- How long a cookie lasts by `Max-Age`: digits, perhaps behind a `-`, and nothing else; at most as long as the limit, and until the earliest time for 0 and less. [draft-ietf-httpbis-layered-cookies: 5.4.2/74, 76,
78, 80, 82, 84, 85; draft-ietf-httpbis-rfc6265bis: 5.6.2/3, 5, 7, 9, 13, 15, 16] -/
def maxAgeOf (limits : Limits) (now : Int) (value : Bytes) : Option Int :=
  let (isLess, digits) := match value.toList with
    | 0x2d :: rest => (true, rest)
    | all => (false, all)
  let (number, rest) := digitsAt digits
  if number.isEmpty || !rest.isEmpty then none
  else
    let time := min ((numberOf number : Int) * 1000) limits.age
    some (if isLess || time = 0 then earliest else now + time)

/-- One attribute more (draft-ietf-httpbis-layered-cookies, 5.4.2). Names are the same in any case; one that nobody knows says nothing, and one whose value has more than 1,024 bytes is not looked at.

* `Expires`: a date, and no later one than the limit. One that cannot be read undoes the one before it, as in all browsers; by the draft it does nothing.
* `Max-Age` counts before `Expires`, wherever it stands (`Reading.whole`).
* `Domain`: a host in lower case, without one `.` in front. An empty one says nothing, and undoes the one before it, by the older text and in all browsers. The draft has the host parser of the URL Standard read it, for which
  `%73ite.example` is `site.example` and `10.1` an address; browsers take the characters as they are.
* `Path` counts when it begins with `/`. Another one stands for the default path, and undoes the one before it, by the older text and in all browsers.
* `Secure` and `HttpOnly`, whatever their value is, and `SameSite` with a value that is known.

[draft-ietf-httpbis-layered-cookies: 5.4.2/46, 48, 50, 52, 54, 56, 58, 60, 62, 64, 66, 68, 70, 72, 87, 89, 91, 93, 95, 97, 99, 101, 103, 105, 107, 109, 111, 113, 115, 117, 119, 121, 123, 125, 127;
draft-ietf-httpbis-rfc6265bis: 5.6/44, 46, 47, 49, 51, 53, 55, 58; 5.6.1/1, 3, 5, 9, 11, 13; 5.6.2/1, 18; 5.6.3/1, 3, 5, 7, 9; 5.6.4/1, 3, 5, 6, 8, 10; 5.6.5/1; 5.6.6/1; 5.6.7/1, 5, 7, 9, 11; 5.7/32, 34, 36, 38, 40, 72, 73, 75, 76, 80, 81, 97, 98] -/
def Reading.with (limits : Limits) (now : Int) (default : Path) (own : Reading) (piece : Bytes) : Reading :=
  let (name, value) := match pairOf piece with
    | (some name, value) => (name, value)
    | (none, name) => (name, .empty)
  let is (one : String) : Bool := sameName name one.toUTF8
  let says (one : String) : Bool := sameName value one.toUTF8
  let cookie := own.cookie
  if 1024 < value.size then own
  else if is "Expires" then { own with expires := (readDate value).map fun time => max earliest (min (time * 1000) (now + limits.age)) }
  else if is "Max-Age" then { own with maxAge := (maxAgeOf limits now value).or own.maxAge }
  else if is "Domain" then
    let host : Bytes := if value[0]? == some 0x2e then value.extract 1 value.size else value
    let isAscii := value.toList.all (· < 0x80)
    { own with cookie := { cookie with domain := if value.size = 0 then .absent else if host.size = 0 || !isAscii then .failure else .host (lower host) } }
  else if is "Path" then
    if value[0]? == some 0x2f then { own with cookie := { cookie with path := .parse value, hasPath := true } }
    else { own with cookie := { cookie with path := default, hasPath := false } }
  else if is "Secure" then { own with cookie := { cookie with secure := true } }
  else if is "HttpOnly" then { own with cookie := { cookie with httpOnly := true } }
  else if is "SameSite" then
    let sameSite := if says "None" then .none else if says "Strict" then .strict else if says "Lax" then .lax else cookie.sameSite
    { own with cookie := { cookie with sameSite } }
  else own

/-- `Max-Age` counts before `Expires`, wherever the two stand (draft-ietf-httpbis-layered-cookies, 4.1.2.2). In the algorithm the flag that says so is set back for each attribute, so that it would say nothing.
[draft-ietf-httpbis-layered-cookies: 5.4.2/35, 128; draft-ietf-httpbis-rfc6265bis: 5.7/16, 20, 25] -/
def Reading.whole (own : Reading) : Cookie := { own.cookie with expiry := own.maxAge.or own.expires }

/-- Whether a byte may not stand in what is read: a control character other than a tab. [draft-ietf-httpbis-layered-cookies: 5.4.2/4; draft-ietf-httpbis-rfc6265bis: 5.6/13; 5.7/9] -/
def isControl (b : UInt8) : Bool := b ≤ 0x08 || 0x0a ≤ b && b ≤ 0x1f || b = 0x7f

/-- A cookie as `Set-Cookie` has it (draft-ietf-httpbis-layered-cookies, 5.4.2): what stands in front of the first `;` is its name and its value, and without `=` it has no name. Both are bytes, and no escape in them is undone. Together they
have at least one and at most 4,096. Behind each `;` is an attribute. None for a field that says no cookie. [draft-ietf-httpbis-layered-cookies: 5.4.2/1, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 33, 37, 38, 40, 42, 44;
draft-ietf-httpbis-rfc6265bis: 5.6/2, 10, 11, 13, 15, 17, 18, 20, 22, 23, 25, 27, 29, 30, 32, 34, 36, 38, 39, 41, 42, 59; 5.7/7, 9, 11, 13, 14] -/
def parse (limits : Limits) (now : Int) (request : Path) (input : Bytes) : Option Cookie :=
  if input.toList.any isControl then none
  else
    let all := piecesOf input
    let (name, value) := pairOf (all.headD .empty)
    let name := name.getD .empty
    let size := name.size + value.size
    if size = 0 || 4096 < size then none
    else
      let begun : Reading := { cookie := { name, value, path := request.default, creation := now, lastAccess := now } }
      some ((all.drop 1).foldl (·.with limits now request.default ·) begun).whole

/-! ## Keeping them -/

/-- The cookies of a client, none at first (draft-ietf-httpbis-layered-cookies, 5.1.1). [draft-ietf-httpbis-layered-cookies: 5.1.1/1, 2] -/
structure Jar where
  cookies : List Cookie := []
  /-- How many it has had. -/
  count : Nat := 0
deriving DecidableEq, Repr

/-- Whether a domain is a public suffix, by the list of them. -/
abbrev Suffixes := Bytes → Bool

/-- With what a cookie comes: whether the connection is a secure one, to which host and path the request went, and what the caller allows. [draft-ietf-httpbis-layered-cookies: 5.5.1/5, 7, 9, 11, 13, 15] -/
structure Coming where
  isSecure : Bool
  host : Bytes
  path : Path
  /-- False for what a script sets. -/
  httpOnlyAllowed : Bool := true
  /-- Whether a cookie may be for all below a public suffix. -/
  allowsPublicSuffix : Bool := false
  /-- Whether the request was one of the same site, or a navigation (`Asking.maySetStrict`). -/
  sameSiteAllowed : Bool := true
deriving DecidableEq, Repr

/-- Whether a name, or the value of a cookie without one, says more of it than is so: `__Secure-`, `__Host-`, `__Http-` and `__Host-Http-`, in any case (draft-ietf-httpbis-layered-cookies, 5.4.3).
[draft-ietf-httpbis-layered-cookies: 5.4.3/55, 58, 60, 62, 64 to 69; draft-ietf-httpbis-rfc6265bis: 5.4/1, 5, 9, 12, 16, 18; 5.7/113, 115, 123 to 125] -/
def breaksPrefix (own : Cookie) : Bool :=
  let has (text : Bytes) (one : String) : Bool := startsWith (lower text) one.toUTF8
  let all := ["__secure-", "__host-", "__http-", "__host-http-"]
  has own.name "__secure-" && !own.secure || has own.name "__host-" && !own.isOfHost || has own.name "__http-" && !own.isOfHttp ||
    has own.name "__host-http-" && !(own.isOfHost && own.isOfHttp) || own.name.size = 0 && all.any (has own.value)

/-- The host of a cookie that comes from `host`, and whether it is for that one alone; none for one that may not be (draft-ietf-httpbis-layered-cookies, 5.4.3). A public suffix is a host of its own only.
[draft-ietf-httpbis-layered-cookies: 5.4.3/7, 11, 13, 15, 19, 21, 23, 24, 26, 28, 30; draft-ietf-httpbis-rfc6265bis: 5.7/42, 48, 50, 51, 53, 56, 58, 60, 61, 63, 65, 66, 68, 70] -/
def scopeOf (isSuffix : Suffixes) (from_ : Coming) : Domain → Option (Bytes × Bool)
  | .failure => none
  | .absent => some (from_.host, true)
  | .host own =>
    if !from_.allowsPublicSuffix && isSuffix own then if own == from_.host then some (from_.host, true) else none
    else if domainMatches from_.host own then some (own, false) else none

/-- The host of a cookie that is kept, which always has one. -/
def Cookie.host (own : Cookie) : Bytes := match own.domain with
  | .host host => host
  | _ => .empty

/-- Whether two cookies are the same one: name, host, whether it is for that alone, and path. [draft-ietf-httpbis-layered-cookies: 5.4.3/71; draft-ietf-httpbis-rfc6265bis: 5.7/127, 129] -/
def Cookie.isSame (a b : Cookie) : Bool := a.name == b.name && a.domain == b.domain && a.hostOnly == b.hostOnly && a.path == b.path

/-- "Remove Expired Cookies": the cookies without these, and these (draft-ietf-httpbis-layered-cookies, 5.2.1). [draft-ietf-httpbis-layered-cookies: 5.2.1/2, 4, 6, 7; 5.5.3/1; draft-ietf-httpbis-rfc6265bis: 5.7/140, 144] -/
def Jar.withoutExpired (own : Jar) (now : Int) : Jar × List Cookie :=
  ({ own with cookies := own.cookies.filter (!·.isExpired now) }, own.cookies.filter (·.isExpired now))

/-- "Store a Cookie": the cookies with this one, and the one as it is kept, or nothing where it is not (draft-ietf-httpbis-layered-cookies, 5.4.3). It goes only if

* it may be for its host;
* no script sets one that scripts may not see;
* a connection that is not secure sets none that is, and hides none that is there, of the same name, for the same path, and for a host above or below;
* another site's request sets only one that is for all sites, `SameSite=None`, and such a one is secure;
* and its name says nothing that is not so.

One that is there already is replaced, and the new one keeps its place. A script replaces none that it may not see. One whose time is over is there no more: it hides none, and gives no other one its place. By the draft nothing is done when the attributes are the same, so that `a=c` would not replace `a=b`; all browsers replace it, as the older text says.
[draft-ietf-httpbis-layered-cookies: 5.4.3/3, 5, 9, 32, 34, 36, 38, 40, 42, 44, 46, 47, 51, 53, 71, 73, 75, 77, 79, 82, 83;
draft-ietf-httpbis-rfc6265bis: 5.7/2, 78, 83, 85, 87, 89, 91, 93, 100, 102, 104, 106, 109, 111, 127, 129, 132, 134, 136, 138] -/
def Jar.store (isSuffix : Suffixes) (own : Jar) (from_ : Coming) (now : Int) (cookie : Cookie) : Jar × Option Cookie :=
  let own := (own.withoutExpired now).1
  match scopeOf isSuffix from_ cookie.domain with
  | none => (own, none)
  | some (host, hostOnly) =>
    let cookie := { cookie with domain := .host host, hostOnly, creation := now, lastAccess := now, order := own.count }
    let hides (old : Cookie) : Bool := old.name == cookie.name && old.secure && (domainMatches old.host host || domainMatches host old.host) && cookie.path.matches old.path
    let old := own.cookies.find? (·.isSame cookie)
    if !from_.httpOnlyAllowed && (cookie.httpOnly || old.any (·.httpOnly)) || !from_.isSecure && (cookie.secure || own.cookies.any hides) ||
        cookie.sameSite != .none && !from_.sameSiteAllowed || cookie.sameSite == .none && !cookie.secure || breaksPrefix cookie then (own, none)
    else
      let cookie := old.elim cookie fun old => { cookie with creation := old.creation, order := old.order }
      ({ cookies := own.cookies.filter (!·.isSame cookie) ++ [cookie], count := own.count + 1 }, some cookie)

/-! ## Making room -/

/-- The cookies that were used the longest ago. -/
def oldestFirst (all : List Cookie) : List Cookie := all.mergeSort fun a b => a.lastAccess ≤ b.lastAccess

def Jar.without (own : Jar) (gone : List Cookie) : Jar := { own with cookies := own.cookies.filter (!gone.contains ·) }

/-- "Remove Excess Cookies for Host": as many as there are too many of a host, those first that are not secure, and among these the one that was used the longest ago
(draft-ietf-httpbis-layered-cookies, 5.2.2). [draft-ietf-httpbis-layered-cookies: 5.2.2/3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 24, 26, 28, 30, 32, 33; draft-ietf-httpbis-rfc6265bis: 5.7/141, 143, 146, 148, 150] -/
def Jar.withinHost (own : Jar) (limits : Limits) (host : Bytes) : Jar × List Cookie :=
  let all := own.cookies.filter (·.host == host)
  let gone := (oldestFirst (all.filter (!·.secure)) ++ oldestFirst (all.filter (·.secure))).take (all.length - limits.perHost)
  (own.without gone, gone)

/-- Without those of all hosts that are too many (draft-ietf-httpbis-layered-cookies, 5.2.3). [draft-ietf-httpbis-layered-cookies: 5.2.3/3, 5, 7, 9, 11, 13, 15, 16; draft-ietf-httpbis-rfc6265bis: 5.7/142, 149, 150] -/
def Jar.withinTotal (own : Jar) (limits : Limits) : Jar × List Cookie :=
  let gone := (oldestFirst own.cookies).take (own.cookies.length - limits.total)
  (own.without gone, gone)

/-- "Garbage Collect Cookies": all three, and which cookies are gone (draft-ietf-httpbis-layered-cookies, 5.4.4). [draft-ietf-httpbis-layered-cookies: 5.4.4/3, 5, 7, 9, 11, 13, 14] -/
def Jar.collect (own : Jar) (limits : Limits) (now : Int) (host : Bytes) : Jar × List Cookie :=
  let (own, expired) := own.withoutExpired now
  let (own, ofHost) := own.withinHost limits host
  let (own, others) := own.withinTotal limits
  (own, expired ++ ofHost ++ others)

/-- "the current session is over": what has no time to end goes (draft-ietf-httpbis-layered-cookies, 5.5.3). [draft-ietf-httpbis-layered-cookies: 5.5.3/2; draft-ietf-httpbis-rfc6265bis: 5.7/151] -/
def Jar.endSession (own : Jar) : Jar := { own with cookies := own.cookies.filter (·.expiry.isSome) }

/-! ## Giving them out -/

/-- Which cookies a request may have, by who makes it (draft-ietf-httpbis-layered-cookies, 5.4.5). [draft-ietf-httpbis-layered-cookies: 5.4.5/3; 5.5.2/14] -/
inductive SiteMode where
  | strictOrLess | laxOrLess | unsetOrLess | none
deriving DecidableEq, Repr

/-- To what the cookies go. [draft-ietf-httpbis-layered-cookies: 5.5.2/6, 8, 10, 12; draft-ietf-httpbis-rfc6265bis: 5.8/4] -/
structure Going where
  isSecure : Bool
  host : Bytes
  path : Path
  httpOnlyAllowed : Bool := true
  sameSite : SiteMode := .strictOrLess
deriving DecidableEq, Repr

/-- Whether `SameSite` lets a cookie go. One that says nothing goes as one with `Lax`, and with a form of another site only while it is new. [draft-ietf-httpbis-layered-cookies: 5.4.5/20 to 23;
draft-ietf-httpbis-rfc6265bis: 5.6.7.2/2, 14, 16; 5.8.3/23 to 26] -/
def Cookie.goesTo (limits : Limits) (now : Int) (own : Cookie) : SiteMode → Bool
  | .strictOrLess => true
  | .laxOrLess => own.sameSite != .strict
  | .unsetOrLess => own.sameSite == .none || own.sameSite == .unset && now - own.creation ≤ limits.unsafeFor
  | .none => own.sameSite == .none

/-- Whether a cookie goes there: its host is the same one or one above, unless that has become a public suffix; its path is that of the request or above it; and it is secure, for scripts, and for other sites only where that fits.
[draft-ietf-httpbis-layered-cookies: 5.4.5/5, 7, 8, 10, 12, 14, 15, 17, 18; draft-ietf-httpbis-rfc6265bis: 5.8.3/7 to 12, 16, 17, 21] -/
def Cookie.fits (isSuffix : Suffixes) (limits : Limits) (now : Int) (to : Going) (own : Cookie) : Bool :=
  (if own.hostOnly then to.host == own.host else domainMatches to.host own.host && !isSuffix own.host) && to.path.matches own.path &&
    (!own.secure || to.isSecure) && (!own.httpOnly || to.httpOnlyAllowed) && own.goesTo limits now to.sameSite && !own.isExpired now

/-- Whether one goes before another one: first those with the longer path, and among these the older one. A path is as long as it is written, so that `/x` goes before `/`; in the draft both have a size of one segment. [draft-ietf-httpbis-layered-cookies: 5.4.5/26, 27; draft-ietf-httpbis-rfc6265bis: 5.8.3/28 to 30] -/
def Cookie.isBefore (a b : Cookie) : Bool :=
  let (one, other) := (a.path.write.size, b.path.write.size)
  other < one || one = other && a.order ≤ b.order

/-- "Retrieve Cookies": those that go there, in their order, and the store in which they were used now (draft-ietf-httpbis-layered-cookies, 5.4.5). [draft-ietf-httpbis-layered-cookies: 5.4.5/5, 26, 27, 29, 30;
draft-ietf-httpbis-rfc6265bis: 5.8.3/1, 7, 28, 33] -/
def Jar.retrieve (isSuffix : Suffixes) (limits : Limits) (own : Jar) (now : Int) (to : Going) : Jar × List Cookie :=
  let fits := Cookie.fits isSuffix limits now to
  ({ own with cookies := own.cookies.map fun cookie => if fits cookie then { cookie with lastAccess := now } else cookie },
    (own.cookies.filter fits).mergeSort Cookie.isBefore)

/-- "Serialize Cookies": `a=b; c=d`, and a value alone where there is no name (draft-ietf-httpbis-layered-cookies, 5.4.6). No attribute goes with them. [draft-ietf-httpbis-layered-cookies: 4.2.2/3; 5.4.6/3, 5, 7, 9, 11, 12;
draft-ietf-httpbis-rfc6265bis: 5.8.3/35, 37, 39, 41] -/
def serialize (all : List Cookie) : Bytes :=
  join "; ".toUTF8 (all.map fun own => if own.name.size = 0 then own.value else own.name ++ "=".toUTF8 ++ own.value)

/-! ## What can be relied on -/

/-- spec 069 FR13, FR23: a cookie with `Secure` never goes over a connection that is not secure, whoever asks for it. -/
theorem secure_cookies_never_cleartext {isSuffix : Suffixes} {limits : Limits} {own : Jar} {now : Int} {to : Going} {cookie : Cookie} (h : to.isSecure = false)
    (goes : cookie ∈ (own.retrieve isSuffix limits now to).2) : cookie.secure = false := by
  have fits := (List.mem_filter.mp (List.mem_mergeSort.mp goes)).2
  simp only [Cookie.fits, h, Bool.and_eq_true, Bool.or_false, Bool.not_eq_eq_eq_not, Bool.not_true] at fits
  exact fits.1.1.1.2

/-- spec 069 FR13, FR23: a cookie with `SameSite=Strict` goes only where the request is one of the same site. -/
theorem strict_cookies_same_site {isSuffix : Suffixes} {limits : Limits} {own : Jar} {now : Int} {to : Going} {cookie : Cookie} (h : cookie.sameSite = .strict)
    (goes : cookie ∈ (own.retrieve isSuffix limits now to).2) : to.sameSite = .strictOrLess := by
  have fits := (List.mem_filter.mp (List.mem_mergeSort.mp goes)).2
  simp only [Cookie.fits, Bool.and_eq_true] at fits
  have goesTo := fits.1.2
  revert goesTo
  cases to.sameSite <;> simp [Cookie.goesTo, h]

end Net.Cookies
