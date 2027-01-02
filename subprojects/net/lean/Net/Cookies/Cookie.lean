import Net.Gen.Grammar.Cookie
import Net.Http.Client

/-!
# What a cookie is, and how `Set-Cookie` says one

By draft-ietf-httpbis-layered-cookies-02, "the draft" here, which takes the place of draft-ietf-httpbis-rfc6265bis-22 and says the same in an order that Fetch and HTML can
call. `Cookie.parse` reads a field, or what `document.cookie` is set to; `readDate` reads a date; and hosts and paths are compared here. `Net.Cookies.Store` keeps cookies.

Where all three browsers do otherwise than the draft says, so does this, and `DIFFERENCES.md` has the entry. In most of these places the older text says what they do.
-/

namespace Net.Cookies

open Net.Http

/-! ## Paths -/

/-- A path as the URL Standard has it: what stands between its slashes. `/a/b` is `a` and `b`, and `/` is one empty segment. -/
abbrev Path := List Bytes

/-- The segments of a path that begins with `/`. -/
def Path.parse (own : Bytes) : Path :=
  let rec cut (segment : List UInt8) : List UInt8 → Path
    | [] => [⟨segment.reverse.toArray⟩]
    | b :: more => if b = 0x2f then ⟨segment.reverse.toArray⟩ :: cut [] more else cut (b :: segment) more
  cut [] (own.toList.drop 1)

/-- A path as text: each segment behind a `/`. -/
def Path.write (own : Path) : Bytes := own.foldl (fun all segment => all ++ "/".toUTF8 ++ segment) .empty

/-- "Cookie Default Path": the path of a request without its last segment, and the one empty segment where there is no other
(draft-ietf-httpbis-layered-cookies, 5.3.3). [draft-ietf-httpbis-layered-cookies: 5.3.3/1, 4, 6, 8, 9; draft-ietf-httpbis-rfc6265bis: 5.1.4/1, 3, 5, 7, 9] -/
def Path.default (own : Path) : Path := if 1 < own.length then own.dropLast else [.empty]

def startsWith (own beginning : Bytes) : Bool := own.extract 0 beginning.size == beginning

/-- "Path-Matches": the path of a request is that of the cookie, or has it in front; and then the cookie's ends with `/`, or a `/` follows
(draft-ietf-httpbis-layered-cookies, 5.3.4; draft-ietf-httpbis-rfc6265bis, 5.1.4). The draft's last step has the two turned around: by it `/foobar` has the path `/foo`, which no browser says.
[draft-ietf-httpbis-layered-cookies: 5.3.4/1, 4, 6, 8, 10, 12; draft-ietf-httpbis-rfc6265bis: 5.1.4/11, 13, 14] -/
def Path.matches (request cookie : Path) : Bool :=
  let (request, cookie) := (request.write, cookie.write)
  let slash := "/".toUTF8
  request == cookie || startsWith request cookie && cookie.extract (cookie.size - 1) cookie.size == slash ||
    startsWith request (cookie ++ slash)

/-! ## Hosts -/

/-- Whether a host is a domain, and no address. -/
def isDomain (host : Bytes) : Bool := Reference.of host matches .name _

/-- "Domain-Matches": a host is that one, or a domain below it (draft-ietf-httpbis-layered-cookies, 5.3.2). [draft-ietf-httpbis-layered-cookies: 5.3.2/2, 4, 5;
draft-ietf-httpbis-rfc6265bis: 5.1.3/3, 6, 7, 8] -/
def domainMatches (host domain : Bytes) : Bool :=
  let behind := ".".toUTF8 ++ domain
  host == domain || isDomain host && behind.size ≤ host.size && host.extract (host.size - behind.size) host.size == behind

/-- The canonical form of a host's name (draft-ietf-httpbis-rfc6265bis, 5.1.2): its labels in lower case, each one of letters, digits and hyphens, and one with other characters as the A-label that
`toAscii` makes of it. None when a label is neither, nor when one begins as an A-label and is none, which `toAscii` says too. The host of an address is in this form already, by the URL Standard.
[draft-ietf-httpbis-rfc6265bis: 5.1.2/3, 5, 6, 8, 10, 12; 5.7/44, 46; 5.8.3/3, 5] -/
def canonicalHost? (toAscii : Bytes → Option Bytes) (host : Bytes) : Option Bytes := do
  let isPlain (b : UInt8) : Bool := 0x61 ≤ b && b ≤ 0x7a || 0x30 ≤ b && b ≤ 0x39 || b = 0x2d
  let labels ← (host.toList.splitOn 0x2e).mapM fun own =>
    let label : Bytes := lower ⟨own.toArray⟩
    -- "--" behind two letters is reserved, and only an A-label has it.
    if label.toList.all isPlain && label.extract 2 4 != "--".toUTF8 then some label else toAscii label
  return join ".".toUTF8 labels

/-! ## Cookies -/

/-- To whom a cookie goes across sites. [draft-ietf-httpbis-layered-cookies: 5.1.2/16; draft-ietf-httpbis-rfc6265bis: 5.6.7/3] -/
inductive SameSite where
  | strict | lax | unset | none
deriving DecidableEq, Repr

/-- The host of a cookie while it is read: a domain or an address; none, as at first; or one that could not be read (draft-ietf-httpbis-layered-cookies, 5.1.2).
[draft-ietf-httpbis-layered-cookies: 5.1.2/8, 9] -/
inductive Domain where
  | absent | failure
  | host (own : Bytes)
deriving DecidableEq, Repr

/-- A cookie, which a server gives a client to have it sent back (draft-ietf-httpbis-layered-cookies, 5.1.2): its name and its value always, and the other
things as they are when nobody says anything of them. Times are in milliseconds since 1970. `order` counts the cookies of a store, for two can come in the same millisecond.
[draft-ietf-httpbis-layered-cookies: 5.1.2/1 to 7, 11 to 21, 25, 26; draft-ietf-httpbis-rfc6265bis: 5.7/1] -/
structure Cookie where
  name : Bytes
  value : Bytes
  secure : Bool := false
  domain : Domain := .absent
  hostOnly : Bool := false
  path : Path
  hasPath : Bool := false
  sameSite : SameSite := .unset
  httpOnly : Bool := false
  creation : Int := 0
  /-- None for a cookie that goes with the session, which the older text calls not persistent. [draft-ietf-httpbis-layered-cookies: 5.1.2/22, 23; draft-ietf-httpbis-rfc6265bis: 5.7/18, 23, 26, 28, 30] -/
  expiry : Option Int := none
  lastAccess : Int := 0
  order : Nat := 0
deriving DecidableEq, Repr

/-- Whether a cookie has an end, and that has passed (draft-ietf-httpbis-layered-cookies, 5.1.2.1).
[draft-ietf-httpbis-layered-cookies: 5.1.2.1/1; draft-ietf-httpbis-rfc6265bis: 5.7/139] -/
def Cookie.isExpired (own : Cookie) (now : Int) : Bool := own.expiry.any (· < now)

/-- "Host-prefix compatible": secure, for its host only, and with a `Path` of its own, which is `/` (draft-ietf-httpbis-layered-cookies, 5.1.2.1).
[draft-ietf-httpbis-layered-cookies: 5.1.2.1/4, 6, 8, 10; draft-ietf-httpbis-rfc6265bis: 5.7/117, 119, 121] -/
def Cookie.isOfHost (own : Cookie) : Bool := own.secure && own.hostOnly && own.hasPath && own.path == [.empty]

/-- "Http-prefix compatible": secure, and not for scripts. In the draft it has to be one that scripts may see (draft-ietf-httpbis-layered-cookies, 5.1.2.1), against what it says of such names before
(draft-ietf-httpbis-layered-cookies, 4.1.3.3); all browsers keep one that has both attributes. [draft-ietf-httpbis-layered-cookies: 5.1.2.1/13, 15] -/
def Cookie.isOfHttp (own : Cookie) : Bool := own.secure && own.httpOnly

/-! ## Dates -/

/-- Whether a byte stands between the parts of a date: `delimiter` of the grammar (draft-ietf-httpbis-layered-cookies, 5.3.1). -/
def isDelimiter (b : UInt8) : Bool := b = 0x09 || 0x20 ≤ b && b ≤ 0x2f || 0x3b ≤ b && b ≤ 0x40 || 0x5b ≤ b && b ≤ 0x60 || 0x7b ≤ b && b ≤ 0x7e

/-- The digits at the beginning of a part, and what is behind them. -/
def digitsAt (own : List UInt8) : List UInt8 × List UInt8 := own.span fun b => 0x30 ≤ b && b ≤ 0x39

def numberOf (digits : List UInt8) : Nat := digits.foldl (fun n b => n * 10 + (b.toNat - 0x30)) 0

/-- What is known of a date: the flags of the text, each with its value. [draft-ietf-httpbis-layered-cookies: 5.3.1/3; draft-ietf-httpbis-rfc6265bis: 5.1.1/2] -/
structure DateParts where
  time : Option (Nat × Nat × Nat) := none
  day : Option Nat := none
  month : Option Nat := none
  /-- With how many digits it stood there. -/
  year : Option (Nat × Nat) := none

/-- One more part of a date, `date-token` (draft-ietf-httpbis-layered-cookies, 5.3.1): the time, else the day, else the month, else the year, whichever is not known yet and looks like it.

By the grammar a number of the time has one digit or two, a year two to four, and behind a day and a year any other sign may stand. All browsers take numbers of the time with zeros in front, and years of five digits; and
they take no day and no year with a sign of ASCII behind it, such as `1st` or `1970x`. [draft-ietf-httpbis-layered-cookies: 5.3.1/12, 13, 15, 16, 18, 19, 21, 22; draft-ietf-httpbis-rfc6265bis: 5.1.1/11, 12, 14, 15, 17, 18, 20, 21] -/
def DateParts.with (own : DateParts) (token : List UInt8) : DateParts :=
  let (first, rest) := digitsAt token
  
  let time : Option (Nat × Nat × Nat) := match rest with
    | 0x3a :: rest =>
      let (second, rest) := digitsAt rest
      match rest with
      | 0x3a :: rest =>
        let (third, _) := digitsAt rest
        if !first.isEmpty && !second.isEmpty && !third.isEmpty then some (numberOf first, numberOf second, numberOf third) else none
      | _ => none
    | _ => none
  let isEnd := rest.head?.all (0x80 ≤ ·)
  let isDay := 1 ≤ first.length && first.length ≤ 2 && isEnd
  let isYear := 2 ≤ first.length && first.length ≤ 5 && isEnd
  let month := months.findIdx? fun name => lower name.toUTF8 == lower ⟨(token.take 3).toArray⟩
  if own.time.isNone && time.isSome then { own with time }
  else if own.day.isNone && isDay then { own with day := numberOf first }
  else if own.month.isNone && month.isSome then { own with month }
  else if own.year.isNone && isYear then { own with year := (numberOf first, first.length) }
  else own

/-- "Parse a Date": seconds since 1970, or nothing (draft-ietf-httpbis-layered-cookies, 5.3.1). A year of two digits is one from 1970 to 2069. A time that no day has is none, nor a day that its month has not. By the draft no year
before 1601 is one; all browsers take those that have four digits. [draft-ietf-httpbis-layered-cookies: 5.3.1/1, 5, 10, 24, 26, 30 to 37, 40, 41, 43; draft-ietf-httpbis-rfc6265bis: 5.1.1/1, 4, 9, 23, 25, 29 to 35, 38, 39, 41] -/
def readDate (value : Bytes) : Option Int := do
  let tokens := (value.toList.splitBy fun a b => isDelimiter a == isDelimiter b).filter (·.head?.any (!isDelimiter ·))
  let found := tokens.foldl DateParts.with {}
  let (hour, minute, second) ← found.time
  let (day, month) := (← found.day, (← found.month) + 1)
  let (year, size) ← found.year
  let year := if 70 ≤ year && year ≤ 99 then year + 1900 else if year ≤ 69 then year + 2000 else year
  guard (1 ≤ day && day ≤ 31 && hour ≤ 23 && minute ≤ 59 && second ≤ 59 && (1601 ≤ year || 4 ≤ size))
  let days := dayNumber year month day
  guard (dateOf days == ((year : Int), (month : Int), (day : Int)))
  return days * 86400 + hour * 3600 + minute * 60 + second

end Net.Cookies
