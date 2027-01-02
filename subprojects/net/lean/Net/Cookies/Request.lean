import Net.Cookies.Store

/-!
# Which cookies a request has, and which ones its response sets

Of which site a request is, by draft-ietf-httpbis-rfc6265bis-22, 5.2, and the fields `Cookie` and `Set-Cookie` by draft-ietf-httpbis-layered-cookies, 5.5, and draft-ietf-httpbis-rfc6265bis, 5.3 and 5.8. Fetch decides the same for a browser
in steps of its own, and then calls `Jar.store` and `Jar.retrieve`.
-/

namespace Net.Cookies

open Net.Http

/-! ## Sites -/

/-- The domain that somebody can register, which is a public suffix with one label in front; none for an address and for a public suffix. -/
def registrable? (isSuffix : Suffixes) (host : Bytes) : Option Bytes :=
  let rec find : List (List UInt8) → Option Bytes
    | own :: parent :: more =>
      let text (labels : List (List UInt8)) : Bytes := ⟨(List.intercalate [0x2e] labels).toArray⟩
      if isSuffix (text (parent :: more)) then if isSuffix (text (own :: parent :: more)) then none else some (text (own :: parent :: more))
      else find (parent :: more)
    | _ => none
  if isDomain host then find (host.toList.splitOn 0x2e) else none

/-- Whether two origins are of one site, as HTML has it (draft-ietf-httpbis-rfc6265bis, 5.2): the same scheme, and the same registrable domain, or the same host where there is none. `none` is an opaque origin, which is of the
same site as no other. [draft-ietf-httpbis-rfc6265bis: 5.2/1] -/
def isSameSite (isSuffix : Suffixes) : Option Origin → Option Origin → Bool
  | some a, some b => a.scheme == b.scheme && match registrable? isSuffix a.host, registrable? isSuffix b.host with
    | some one, some other => one == other
    | none, none => a.host == b.host
    | _, _ => false
  | _, _ => false

/-- The "site for cookies" of a document: the origin of the top one, if that is same-site with the document and every one that the document is in, and else an opaque one (draft-ietf-httpbis-rfc6265bis, 5.2.1). `documents` are their origins from
the document to the top one. One that is sandboxed stands there with the origin of its address. [draft-ietf-httpbis-rfc6265bis: 5.2.1/3, 4, 6, 7, 10, 12, 14, 16, 18, 20, 21] -/
def siteForCookies (isSuffix : Suffixes) (documents : List (Option Origin)) : Option Origin :=
  let top := documents.getLast?.join
  if documents.all (isSameSite isSuffix top) then top else none

/-- The "site for cookies" of a worker: its own origin, if that of each of its documents is same-site with it, and else an opaque one (draft-ietf-httpbis-rfc6265bis, 5.2.2.1). A dedicated worker has one document, and a shared one can have several. A service worker has
none, and is by itself what it is for, as the text of service workers has it. [draft-ietf-httpbis-rfc6265bis: 5.2.2.1/2, 4, 7, 9, 11, 13, 14; 5.2.2.2/2] -/
def siteOfWorker (isSuffix : Suffixes) (worker : Option Origin) (sites : List (Option Origin)) : Option Origin :=
  if sites.all (isSameSite isSuffix worker) then worker else none

/-- A request, as far as cookies go. -/
structure Asking where
  /-- Where it goes now, behind redirections. -/
  uri : Uri
  /-- The site for cookies of who asks; absent when nobody does, as for an address that somebody typed. -/
  client : Option (Option Origin) := none
  /-- It loads the document of a whole window. -/
  isTopNavigation : Bool := false
  /-- Its method is a safe one (RFC 9110, 9.2.1). -/
  isSafe : Bool := true
  /-- Somebody asked for the same document again, which was asked for so: by another site, or not. [draft-ietf-httpbis-rfc6265bis: 5.2/4, 7] -/
  reloads : Option Bool := none
deriving Repr

/-- Whether a request is of the same site, and otherwise it is of another one (draft-ietf-httpbis-rfc6265bis, 5.2). [draft-ietf-httpbis-rfc6265bis: 5.2/4, 6, 7, 8] -/
def Asking.isSameSite (isSuffix : Suffixes) (own : Asking) : Bool :=
  match own.reloads, own.client with
  | some wasSameSite, _ => wasSameSite
  | none, none => true
  | none, some site => Cookies.isSameSite isSuffix site own.uri.origin?

/-- Which cookies it may have: all of its own site; from another one, those with `Lax` and those that say nothing for a document of a whole window, by a safe method, and by another one only the new ones of the second; else those with `None` alone
(draft-ietf-httpbis-rfc6265bis, 5.8.3). [draft-ietf-httpbis-rfc6265bis: 5.6.7.2/2, 5, 9 to 11, 14; 5.8.3/23 to 26; draft-ietf-httpbis-layered-cookies: 5.5.2/14] -/
def Asking.mode (isSuffix : Suffixes) (own : Asking) : SiteMode :=
  if own.isSameSite isSuffix then .strictOrLess
  else if !own.isTopNavigation then .none
  else if own.isSafe then .laxOrLess else .unsetOrLess

/-- Whether its response may set cookies that are not for all sites: that of a request of the same site, or of one that loads the document of a window (draft-ietf-httpbis-rfc6265bis, 5.7).
[draft-ietf-httpbis-rfc6265bis: 5.7/104, 106, 109; draft-ietf-httpbis-layered-cookies: 5.5.1/15] -/
def Asking.maySetStrict (isSuffix : Suffixes) (own : Asking) : Bool := own.isTopNavigation || own.isSameSite isSuffix

/-- Whether the connection is a secure one, which the draft leaves to the client (draft-ietf-httpbis-layered-cookies, 5.5.1): by the scheme, as Fetch has it. -/
def Asking.isSecure (own : Asking) : Bool := own.uri.scheme.any fun scheme => lower scheme == "https".toUTF8 || lower scheme == "wss".toUTF8

def Asking.host (own : Asking) : Bytes := lower (Authority.parse (own.uri.authority.getD .empty)).host

def Asking.path (own : Asking) : Path := if own.uri.path.size = 0 then [.empty] else .parse own.uri.path

/-! ## The fields -/

/-- What somebody has set for cookies. [draft-ietf-httpbis-layered-cookies: 7.1/7; 7.2/1; 7.3/5, 8; draft-ietf-httpbis-rfc6265bis: 5.3/1] -/
structure Policy where
  /-- Without cookies no request has a `Cookie`, and no `Set-Cookie` is looked at (draft-ietf-httpbis-layered-cookies, 7.3). -/
  isOn : Bool := true
  /-- Every cookie ends with the session, whatever it says (draft-ietf-httpbis-layered-cookies, 7.3). -/
  endsWithSession : Bool := false
  /-- A request of another site has no cookies and sets none: the draft wants a policy as strict as sites can bear (draft-ietf-httpbis-layered-cookies, 7.1). Firefox keeps them apart for each site, and Chromium gives them. -/
  blocksOtherSites : Bool := false
deriving DecidableEq, Repr

def Policy.allows (own : Policy) (isSuffix : Suffixes) (asking : Asking) : Bool :=
  own.isOn && !(own.blocksOtherSites && !asking.maySetStrict isSuffix)

/-- The `Set-Cookie` fields of a response, one after the other: each is read, kept, and then there is room made (draft-ietf-httpbis-layered-cookies, 5.5.1). A status of 400 or 500 makes no difference, and one below 200 can be left out, as here.
[draft-ietf-httpbis-layered-cookies: 5.4.1/3, 5, 7; 5.5.1/1 to 3, 5, 7, 9, 11, 13, 15, 17, 19, 21; 7.2/1; 7.3/5, 8; draft-ietf-httpbis-rfc6265bis: 5.3/1 to 3; 5.6/1; 5.7/2, 4] -/
def Jar.received (isSuffix : Suffixes) (limits : Limits) (policy : Policy) (own : Jar) (now : Int) (asking : Asking) (status : Nat) (headers : Fields) : Jar :=
  if status < 200 || !policy.allows isSuffix asking then own
  else
    let from_ : Coming := { isSecure := asking.isSecure, host := asking.host, path := asking.path, sameSiteAllowed := asking.maySetStrict isSuffix }
    (headers.values "Set-Cookie").foldl (fun own value =>
      match parse limits now from_.path value with
      | none => own
      | some cookie =>
        let cookie := if policy.endsWithSession && !cookie.isExpired now then { cookie with expiry := none } else cookie
        match own.store isSuffix from_ now cookie with
        | (own, none) => own
        | (own, some cookie) => (own.collect limits now cookie.host).1) own

/-- The `Cookie` field of a request: one, or none where there are no cookies for it (draft-ietf-httpbis-layered-cookies, 5.5.2). Over HTTP/2 and HTTP/3 it can go in pieces, which is for these.
[draft-ietf-httpbis-layered-cookies: 5.5.2/1 to 4, 6, 8, 10, 12, 14, 16, 18; 7.3/5; draft-ietf-httpbis-rfc6265bis: 5.8.1/1, 2, 4] -/
def Jar.sent (isSuffix : Suffixes) (limits : Limits) (policy : Policy) (own : Jar) (now : Int) (asking : Asking) : Jar × Option Field :=
  if !policy.allows isSuffix asking then (own, none)
  else
    let to : Going := { isSecure := asking.isSecure, host := asking.host, path := asking.path, sameSite := asking.mode isSuffix }
    match own.retrieve isSuffix limits now to with
    | (own, []) => (own, none)
    | (own, all) => (own, some { name := "Cookie".toUTF8, value := serialize all })

/-- What a script of a document sees of its cookies: none that are for HTTP alone, and in a document of another site than the window's only those for all sites (draft-ietf-httpbis-rfc6265bis, 5.8.2). `site` is the document's site for cookies.
[draft-ietf-httpbis-rfc6265bis: 5.8.2/1 to 3; 5.8.3/21] -/
def Jar.seen (isSuffix : Suffixes) (limits : Limits) (own : Jar) (now : Int) (document : Uri) (site : Option Origin) : Jar × Bytes :=
  let asking : Asking := { uri := document, client := some site }
  let to : Going := { isSecure := asking.isSecure, host := asking.host, path := asking.path, httpOnlyAllowed := false, sameSite := asking.mode isSuffix }
  let (own, all) := own.retrieve isSuffix limits now to
  (own, serialize all)

/-- What a script of a document sets, which is read as a field is. [draft-ietf-httpbis-layered-cookies: 5.4.1/3, 5, 7; draft-ietf-httpbis-rfc6265bis: 5.7/83, 102, 132; 5.8.2/1] -/
def Jar.set (isSuffix : Suffixes) (limits : Limits) (own : Jar) (now : Int) (document : Uri) (site : Option Origin) (value : Bytes) : Jar :=
  let asking : Asking := { uri := document, client := some site }
  let from_ : Coming :=
    { isSecure := asking.isSecure, host := asking.host, path := asking.path, httpOnlyAllowed := false, sameSiteAllowed := asking.isSameSite isSuffix }
  match (parse limits now from_.path value).map (own.store isSuffix from_ now) with
  | some (own, some cookie) => (own.collect limits now cookie.host).1
  | _ => own

end Net.Cookies
