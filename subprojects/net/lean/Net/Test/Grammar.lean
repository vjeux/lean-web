import Net.Gen.Examples.Abnf
import Net.Gen.Examples.Rfc3890
import Net.Gen.Examples.Rfc3986
import Net.Gen.Examples.Rfc4585
import Net.Gen.Examples.Rfc5861
import Net.Gen.Examples.Rfc6266
import Net.Gen.Examples.Rfc6455
import Net.Gen.Examples.Rfc6750
import Net.Gen.Examples.Rfc7064
import Net.Gen.Examples.Rfc7065
import Net.Gen.Examples.Rfc7838
import Net.Gen.Examples.Rfc8285
import Net.Gen.Examples.Rfc8288
import Net.Gen.Examples.Rfc8827
import Net.Gen.Examples.Rfc8839
import Net.Gen.Examples.Rfc8851
import Net.Gen.Examples.Rfc8853
import Net.Gen.Examples.Rfc8866
import Net.Gen.Examples.Rfc9110
import Net.Gen.Examples.Rfc9111
import Net.Gen.Examples.Rfc9112
import Net.Gen.Examples.Rfc9651
import Net.Gen.Grammar.AltSvc
import Net.Gen.Grammar.Bearer
import Net.Gen.Grammar.ContentDisposition
import Net.Gen.Grammar.ContentId
import Net.Gen.Grammar.Cookie
import Net.Gen.Grammar.Core
import Net.Gen.Grammar.Domain
import Net.Gen.Grammar.Http1
import Net.Gen.Grammar.HttpCaching
import Net.Gen.Grammar.HttpStale
import Net.Gen.Grammar.Link
import Net.Gen.Grammar.SdpBandwidth
import Net.Gen.Grammar.SdpExtensions
import Net.Gen.Grammar.SdpFeedback
import Net.Gen.Grammar.SdpIce
import Net.Gen.Grammar.SdpIdentity
import Net.Gen.Grammar.SdpRid
import Net.Gen.Grammar.SdpSimulcast
import Net.Gen.Grammar.StructuredFields
import Net.Gen.Grammar.StunUri
import Net.Gen.Grammar.TurnUri
import Net.Gen.Grammar.WebSocket
import Net.Grammar.Find

/-!
# Tests of the grammars of the texts

What the texts show as examples (`Net/Gen/Examples/`) is held to their own rules, and the grammar of ABNF to itself. That `find`
is right for every grammar is a theorem (`Net.Abnf.find_isSome`), so what the kernel would need seconds for is only run here.
-/

namespace Net.Test.Grammar

open Net.Grammar

/-- Whether a rule gives a text. `deep` is how often a rule may stand in itself. -/
def gives (rule : Abnf) (deep : Nat) (text : String) : Bool :=
  rule.accepts text.toUTF8 deep

/-- The texts of one rule in a text that another one gives. -/
def found (whole rule : Abnf) (text : String) (deep : Nat := 0) : Option (List Bytes) := do
  Found.texts text.toUTF8 rule (← whole.find text.toUTF8 deep)

def are (all : List String) : Option (List Bytes) :=
  some (all.map String.toUTF8)

/-- spec 069 FR2: the grammar of ABNF gives every rule of ABNF as RFC 5234 and RFC 7405 write it, with its comments and over all
of its lines. A group can stand in a group. Two of the 41 rules have words of errata, and are not in the list. -/
def rules_of_abnf : Bool :=
  Examples.Abnf.rules.length == 39 && Examples.Abnf.rules.all (gives Core.rulelist 4)

#guard rules_of_abnf

/-- spec 069 FR2: what ABNF's grammar does not give: a rule without elements, and a group without an end. -/
theorem no_rules_of_abnf :
    ["a = \r\n", "a = (b\r\n", "a = <b>\r\n", "a = [b]\r\n"].map (gives Core.rule 1) = [false, false, true, true] := by
  decide +kernel

/-- spec 069 FR2: the elements of a grammar as RFC 5234 and RFC 7405 show them, in the order of both texts: a text in any case and one as it stands there,
bytes by their numbers, one element behind the other, one of several, a range, and an element that can be missing. -/
def elements_of_abnf : Bool :=
  let takes (rule : Abnf) (all : List String) : List Bool := all.map (gives rule 0)
  let (foo, bar) := (Abnf.bytes [0x61], Abnf.bytes [0x62])
  let all := ["abc", "Abc", "aBc", "abC", "ABc", "aBC", "AbC", "ABC"]
  let line := Abnf.inOrder [.bytes [0x0d, 0x0a], .range 0x20 0x7e, .bytes [0x0d, 0x0a]]
  let digits := ["0", "1", "2", "3", "4", "5", "6", "7", "8", "9"]
  -- RFC 5234, 2.3
  takes (.bytes [13]) ["\r", "\n"] == [true, false] && takes (.bytes [13, 10]) ["\r\n", "\r", "\n\r"] == [true, false, false] && takes Core.CR ["\r", "\n"] == [true, false] &&
  takes (.text "command string") ["command string", "Command String", "command  string"] == [true, true, false] &&
  takes (.text "abc") all == all.map (fun _ => true) && takes (.text "aBc") all == all.map (fun _ => true) && takes (.bytes [97, 98, 99]) all == all.map (· == "abc") &&
  takes (.inOrder [.bytes [97], .bytes [98], .bytes [99]]) all == all.map (· == "abc") &&
  -- RFC 5234, 3.1, 3.2, 3.4 and 3.8
  takes (.inOrder [foo, bar, foo]) ["aba", "ab", "abab"] == [true, false, false] && takes (.oneOf [foo, bar]) ["a", "b", "ab", ""] == [true, true, false, false] &&
  [Abnf.range 0x30 0x39, .oneOf (digits.map .text)].all (fun rule => takes rule digits == digits.map (fun _ => true) && takes rule ["/", ":", "12"] == [false, false, false]) &&
  takes line ["\r\na\r\n", "\r\n~\r\n", "\r\n\x7f\r\n", "a\r\n"] == [true, true, false, false] &&
  [Abnf.optional (.inOrder [foo, bar]), .times 0 (some 1) (.inOrder [foo, bar])].all (fun rule => takes rule ["ab", "", "abab", "a"] == [true, true, false, false]) &&
  -- RFC 7405, 2.1
  takes (.exactly "aBc") all == all.map (· == "aBc") && takes (.bytes [0x61, 0x62, 0x63]) all == all.map (· == "abc")

#guard elements_of_abnf

/-- spec 069 FR2: the addresses that RFC 3986, 1.1.2 shows, with their schemes, and what the host of two of them is: of several
elements that give the same bytes the first one is meant, so four numbers are an address and not a name (RFC 3986, 3.2.2). -/
def uris_of_rfc3986 : Bool := decide <|
  Examples.Rfc3986.uris.map (found Uri.URI Uri.scheme) =
    ["ftp", "http", "ldap", "mailto", "news", "tel", "telnet", "urn"].map (are [·]) ∧
  found Uri.URI Uri.IPv4address "telnet://192.0.2.16:80/" = are ["192.0.2.16"] ∧
  found Uri.URI Uri.reg_name "telnet://192.0.2.16:80/" = are [] ∧
  found Uri.URI Uri.IPv6address "ldap://[2001:db8::7]/c=GB?objectClass?one" = are ["2001:db8::7"]

#guard uris_of_rfc3986

/-- spec 069 FR2: lists as RFC 9110, 5.6.1 has them: who reads one ignores its empty elements and needs one that is not, and who
writes one has none that is empty. -/
theorem lists_of_rfc9110 :
    let list (who : Side) := Http.list who 1 Http.token
    Examples.Rfc9110.lists.map (found (list .recipient) Http.token) =
      [are ["foo", "bar"], are ["foo", "bar"], are ["foo", "bar", "charlie"]] ∧
    Examples.Rfc9110.no_lists.map (gives (list .recipient) 0) = [false, false, false] ∧
    Examples.Rfc9110.lists.map (gives (list .sender) 0) = [true, false, false] ∧
    -- Where a list can be empty, so can its text.
    Examples.Rfc9110.no_lists.map (gives (Http.list .recipient 0 Http.token) 0) = [true, true, true] := by
  decide +kernel

/-- spec 069 FR2: dates, media types and ranges that RFC 9110 shows, with the three forms of a date, and an empty place behind
`=`. -/
theorem fields_of_rfc9110 :
    Examples.Rfc9110.dates.map (gives Http.HTTP_date 0) = [true, true, true] ∧
    Examples.Rfc9110.dates.map (gives Http.IMF_fixdate 0) = [true, false, false] ∧
    Examples.Rfc9110.media_types.map (gives Http.media_type 0) = [true, true, true, true] ∧
    Examples.Rfc9110.ranges.map (found (Http.ranges_specifier .recipient) Http.int_range) =
      [are ["500-999"], are [], are ["9500-"], are ["0-0"], are ["0-999", "4500-5499"], are ["500-600", "601-999"],
        are ["500-700", "601-999"]] := by
  decide +kernel

/-- spec 069 FR2: a comment can have comments in it, as many as somebody allows. -/
theorem comments_in_comments :
    let agent := "Mozilla/5.0 (X11; Linux (x86_64)) AppleWebKit/537.36 (KHTML, like Gecko)"
    found Http.User_Agent Http.comment agent 1 = are ["(X11; Linux (x86_64))", "(KHTML, like Gecko)"] ∧
    found Http.User_Agent Http.comment agent 0 = none ∧
    found Http.User_Agent Http.product agent 1 = are ["Mozilla/5.0", "AppleWebKit/537.36"] := by
  decide +kernel

/-- spec 069 FR2: requests that RFC 9112, 3.2 shows, one for each form of what is asked for. -/
def requests_of_rfc9112 : Bool := decide <|
  Examples.Rfc9112.requests.map (found Http1.HTTP_message Http1.request_target) =
    ["/where?q=now", "http://www.example.org/pub/WWW/TheProject.html", "www.example.com:80",
      "http://www.example.org:8001", "*"].map (are [·]) ∧
  Examples.Rfc9112.requests.map (found Http1.HTTP_message Http1.field_name) =
    [are ["Host"], are [], are ["Host"], are [], are []]

#guard requests_of_rfc9112

/-- spec 069 FR2: what a cache is told, with the directives that RFC 5861 adds, and one that nobody knows (RFC 9111, 5.2.3). -/
theorem directives_of_caches :
    (Examples.Rfc5861.directives ++ Examples.Rfc9111.directives).map
        (found (HttpCaching.Cache_Control .sender) HttpCaching.cache_directive) =
      [are ["max-age=600", "stale-while-revalidate=30"], are ["max-age=600", "stale-if-error=1200"],
        are ["private", "community=\"UCI\""]] ∧
    gives HttpStale.stale_while_revalidate 0 "stale-while-revalidate=30" = true ∧
    gives HttpStale.stale_if_error 0 "stale-while-revalidate=30" = false := by
  decide +kernel

/-- spec 069 FR2: a comment in a comment is found as one, with its name and its place. A rule that is a set of bytes has no name
that could be found, and whoever asks for its texts is told. -/
theorem rules_in_themselves :
    let text := "(a(b)c)".toUTF8
    let inside := (Http.comment.find text 1).map (·.flatMap Found.parts)
    inside.map (·.map fun own => (own.rule, own.text text)) = some [("Http.comment", "(b)".toUTF8)] ∧
    (Http.token.find "abc".toUTF8).map (Found.texts "abc".toUTF8 Http.tchar) = some none := by
  decide +kernel

/-- spec 069 FR2, FR14: the names of hosts as RFC 1035, 2.3.1 prefers them. Its `<digit>` is RFC 5234's `DIGIT` by the sentence
that defines it, and not itself. -/
theorem names_of_rfc1035 :
    ["a", "a1", "a-1", "1a", "a-", "ab-"].map (gives Domain.label 0) = [true, true, true, false, false, false] ∧
    gives Domain.digit 0 "7" = true := by
  decide +kernel

/-- spec 069 FR2: fields of other texts of HTTP: alternative services, a bearer's token, the extensions of WebSocket, whose text
lets white space stand between any two words (RFC 2616, 2.1), and structured fields. -/
def fields_of_other_texts : Bool := decide <|
  Examples.Rfc7838.alternatives.map (found (AltSvc.Alt_Svc .sender) AltSvc.alternative) =
    [are ["h2=\":8000\""], are ["h2=\"new.example.org:80\""], are ["h2=\"alt.example.com:8000\"", "h2=\":443\""],
      are ["h2=\":443\""], are ["h2=\":443\""]] ∧
  Examples.Rfc6750.credentials.map (gives Bearer.credentials 0) = [true] ∧
  Examples.Rfc6455.extensions.map (found (WebSocket.Sec_WebSocket_Extensions .recipient) WebSocket.extension) =
    [are ["foo", "bar; baz=2"]] ∧
  Examples.Rfc9651.lists.all (gives StructuredFields.sf_list 0) = true ∧
  Examples.Rfc9651.dictionaries.all (gives StructuredFields.sf_dictionary 0) = true ∧
  Examples.Rfc9651.items.all (gives StructuredFields.sf_item 0) = true ∧
  Examples.Rfc9651.lists.map (gives StructuredFields.sf_item 0) = [false, false, false, false]

#guard fields_of_other_texts

/-- spec 069 FR2: what a browser is told to do with a file (RFC 6266, 5): white space can stand beside a separator, though the
grammar has none. -/
def dispositions_of_rfc6266 : Bool := decide <|
  Examples.Rfc6266.dispositions.map
      (found ContentDisposition.content_disposition ContentDisposition.disposition_parm) =
    [are ["filename=example.html"], are ["FILENAME= \"an example.html\""], are ["filename*= UTF-8''%e2%82%ac%20rates"],
      are ["filename=\"EURO rates\"", "filename*=utf-8''%e2%82%ac%20rates"]]

#guard dispositions_of_rfc6266

/-- spec 069 FR2: links with their parameters (RFC 8288, 3.5), each with its address in angles; an empty element of a list is no
link. -/
def links_of_rfc8288 : Bool := decide <|
  Examples.Rfc8288.links.map (found (Link.Link .sender) Uri.URI_reference) =
    [are ["http://example.com/TheBook/chapter2"], are ["/"], are ["/terms"], are ["/TheBook/chapter2", "/TheBook/chapter4"],
      are ["http://example.org/"], are ["https://example.org/", "https://example.org/index"]] ∧
  found (Link.Link .recipient) Link.link_param "</a>; rel=x; title = \"y, z\",, </b>" = are ["rel=x", "title = \"y, z\""] ∧
  gives (Link.Link .recipient) 0 "/a; rel=x" = false

#guard links_of_rfc8288

/-- spec 069 FR2: the description of a session that RFC 8866, 5 shows, with its media and where they come from. -/
def description_of_rfc8866 : Bool :=
  let all (rule : Abnf) := Examples.Rfc8866.descriptions.map (found Sdp.session_description rule)
  decide (all Sdp.media = [are ["audio", "audio", "video"]] ∧
    all Sdp.connection_address = [are ["198.51.100.1", "2001:db8::2"]])

#guard description_of_rfc8866

/-- spec 069 FR2: attributes that other texts add to a description. -/
def attributes_of_descriptions : Bool := decide <|
  Examples.Rfc8839.candidates.map (found SdpIce.candidate_attribute SdpIce.rel_port) = [are ["rport 8998"]] ∧
  Examples.Rfc8839.remote_candidates.map (gives SdpIce.remote_candidate_att 0) = [true, true] ∧
  Examples.Rfc8839.options.map (found SdpIce.ice_options SdpIce.ice_option_tag) = [are ["ice2", "rtp+ecn"]] ∧
  Examples.Rfc4585.feedback.map (fun own => gives SdpFeedback.rtcp_fb_syntax 0 ("a=rtcp-fb" ++ own ++ "\r\n")) = [true] ∧
  Examples.Rfc8285.extensions.map (found SdpExtensions.extmap_value SdpExtensions.extensionname) =
    [are ["http://example.com/082005/ext.htm#ttime"], are ["http://example.com/082005/ext.htm#xmeta"]] ∧
  Examples.Rfc8851.restrictions.all (fun own => gives SdpRid.rid_syntax 0 ("a=rid" ++ own)) = true ∧
  Examples.Rfc8853.streams.map (gives SdpSimulcast.sc_value 0) = [true, true, true]

#guard attributes_of_descriptions

/-- spec 069 FR2: the lines of a text that begin with these words, each with its end. -/
def lines (text start : String) : List String :=
  (text.splitOn "\r\n").filter (·.startsWith start) |>.map (· ++ "\r\n")

/-- spec 069 FR2: bandwidths without what carries a stream, and its packets in a second (RFC 3890, 6.7), and who somebody says to be, as a page gives it to another one (RFC 8827, 5). -/
def attributes_of_webrtc : Bool := decide <|
  Examples.Rfc3890.descriptions.map (fun own => (lines own "b=TIAS").map (gives SdpBandwidth.TIAS_bandwidth_def 0)) =
    [[true, true, true]] ∧
  Examples.Rfc3890.descriptions.map (fun own => (lines own "a=maxprate").map (gives SdpBandwidth.max_p_rate_def 0)) =
    [[true, true, true]] ∧
  ["a=maxprate:28.\r\n", "a=maxprate:28\r\n", "b=TIAS:1.5\r\n"].map
      (fun own => gives SdpBandwidth.max_p_rate_def 0 own || gives SdpBandwidth.TIAS_bandwidth_def 0 own) = [false, true, false] ∧
  Examples.Rfc8827.identities.map (gives SdpIdentity.identity_assertion 0) = [true] ∧
  ["aWQ= a=b c", "aWQ= a=;", "a!"].map (gives SdpIdentity.identity_assertion 0) = [true, false, false]

#guard attributes_of_webrtc

/-- spec 069 FR2: the address of a TURN server, and what RFC 7065, A says that it is: whether it is secure, its port, and what it is spoken to over, where TCP that is secure is TLS. -/
def isAsShown (row : String) : Bool := match row.splitOn "|" with
  | [uri, secure, port, over] => decide <|
    found TurnUri.turnURI TurnUri.scheme uri = are [if secure == "true" then "turns" else "turn"] ∧
    found TurnUri.turnURI Uri.port uri = are (if port.isEmpty then [] else [port]) ∧
    found TurnUri.turnURI TurnUri.transport uri =
      are (if over.isEmpty then [] else [if over == "TLS" then "tcp" else over.toLower])
  | _ => false

/-- spec 069 FR2: the addresses of STUN and TURN servers that RFC 7064 and RFC 7065 show. They have no `//`, and one of STUN does not say what it is spoken to over. -/
def servers_of_ice : Bool := decide <|
  Examples.Rfc7064.uris.map (found StunUri.stunURI StunUri.scheme) = [are ["stun"], are ["stuns"], are ["stun"]] ∧
  Examples.Rfc7065.uris.map isAsShown = [true, true, true, true, true, true] ∧
  ["stun://example.org", "stun:example.org?transport=udp", "stun:[2001:db8::1]:3478"].map (gives StunUri.stunURI 0) =
    [false, false, true] ∧
  ["turn:example.org?transport=", "turn:example.org?transport=sctp"].map (gives TurnUri.turnURI 0) = [false, true]

#guard servers_of_ice

/-- spec 069 FR2: cookies as a request has them, and what a date of one is cut into (draft-ietf-httpbis-layered-cookies, 4.2.1 and 5.3.1). -/
def cookies_and_their_dates : Bool := decide <|
  found Cookie.cookie_string Cookie.cookie_pair "a=b; c=\"d\"" = are ["a=b", "c=\"d\""] ∧
  ["a=b;c=d", "a=b; ", "a"].map (gives Cookie.cookie_string 0) = [false, false, false] ∧
  found Cookie.cookie_date Cookie.date_token "Wed, 09-Jun-2030 10:18:14 GMT" =
    are ["Wed", "09", "Jun", "2030", "10:18:14", "GMT"] ∧
  ["10:18:14", "1:2:3x", "10:18", "100:1:1"].map (gives Cookie.time 0) = [true, true, false, false] ∧
  ["9", "09th", "123", "x1"].map (gives Cookie.day_of_month 0) = [true, true, false, false] ∧
  ["JUNE", "ju"].map (gives Cookie.month 0) = [true, false] ∧ ["30", "2030", "3", "20300"].map (gives Cookie.year 0) = [true, true, false, false]

#guard cookies_and_their_dates

/-- spec 069 FR2: addresses of the parts of a message (RFC 2392, 2). -/
def parts_of_a_message : Bool := decide <|
  ["cid:foo4%25foo1@bar.net", "cid:foo"].map (gives ContentId.cid_url 0) = [true, false] ∧
  found ContentId.mid_url ContentId.content_id "mid:960830.1639@XIson.com/partA.960830.1639@XIson.com" = are ["partA.960830.1639@XIson.com"]

#guard parts_of_a_message

end Net.Test.Grammar
