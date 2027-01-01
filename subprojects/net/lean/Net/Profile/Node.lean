import Net.Http.Http1Messages
import Net.Http.Http2Departures

/-!
# How Node 26.15.1 speaks HTTP

Its `http` reads with llhttp 9.5.0, and its `http2` with nghttp2 1.71.0. This is for the comparison with it alone, `cargo xtask
differential net/http1` and `net/http2`: with these values every difference that nobody knows yet shows. Nothing else goes
through it, also not our Node: that does what the texts say, and `DIFFERENCES.md` says where the pinned one does not (DEC-15).
-/

namespace Net.Node

open Net.Http1

/-- What llhttp does where RFC 9112 lets it choose, when it is not told to be lenient. -/
def reader : Reader := {
  takesLf := false, takesAnySpace := false, isStrictLength := true, rejectsBothLengths := true
  rejectsCodingParameters := false }

/-- What it, or the client of Node behind it, does where the texts leave it open. -/
def leeway : Leeway := {
  skipsLinesBefore := true, takesOtherNames := true, refusesControls := true, mostLength := some (2 ^ 64 - 1)
  mostHead := some (16 * 1024), checksExtensions := true, mostExtensions := some (16 * 1024), mostFields := some 1000
  checksAllLengths := true, splitsConnection := true, closesLoosely := true, closesByProxyConnection := true
  closesBehindHead := true, endsWhenIdle := true, needsUpgrade := true }

/-- Where they do not go by the text. -/
def departures : Departures := {
  leeway with
  onlyVersions := some [⟨0, 9⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨2, 0⟩]
  refusesFolds := true, refusesBadSpace := true, refusesNoCoding := true, splitsAnywhere := true, countsEmptyCoding := true
  readsOldChunks := true, prefersKeepAlive := true, takesProxyConnection := true, endsBehindInterim := true
  forgetsVersion := true, forgetsClose := true, alwaysTunnels := true }

/-- The methods that it has: `http.METHODS`. -/
def methods : List String := ["ACL", "BIND", "CHECKOUT", "CONNECT", "COPY", "DELETE", "GET", "HEAD", "LINK", "LOCK", "M-SEARCH",
  "MERGE", "MKACTIVITY", "MKCALENDAR", "MKCOL", "MOVE", "NOTIFY", "OPTIONS", "PATCH", "POST", "PROPFIND", "PROPPATCH", "PURGE",
  "PUT", "QUERY", "REBIND", "REPORT", "SEARCH", "SOURCE", "SUBSCRIBE", "TRACE", "UNBIND", "UNLINK", "UNLOCK", "UNSUBSCRIBE"]

/-- What its server does where the texts let it choose. -/
def serving : Serving := {
  methods := some (methods.map String.toUTF8), mostExtensions := none, majors := [0, 1, 2], takesSpaces := true, needsHost := false
  asksWithoutName := true
  otherNames := [
    ("RTSP", ["ANNOUNCE", "DESCRIBE", "FLUSH", "GET", "GET_PARAMETER", "OPTIONS", "PAUSE", "PLAY", "POST", "RECORD", "REDIRECT",
      "SETUP", "SET_PARAMETER", "TEARDOWN"].map String.toUTF8),
    ("ICE", ["SOURCE".toUTF8])] }

/-- Where it does not go by the text. -/
def served : Served := {
  serving with
  takesAnyTarget := true, takesNoVersion := true, takesAnyHost := true, takesUnknownCodings := true, switchesOld := true
  tellsUnreadable := true, stopsForUpgrade := true, refusesLate := true, countsTrailers := true }

/-- What a request of an agent that keeps connections says of its connection. -/
def habit : Habit := { alwaysSaysKeepAlive := true }

/-! ## HTTP/2 -/

/-- What nghttp2 does where RFC 9113 lets it choose. -/
def choices : Http2.Choices := { takesPushes := true, checksPadding := false, mostReserved := 200, hpack := { string := 65536 } }

/-- What it, or Node behind it, does where the texts leave it open. -/
def leeway2 : Http2.Leeway := {
  dropsBehindEnd := true, checksEveryScheme := true, endsForOrder := true, endsForWindows := true, endsForSizes := true
  endsForNoPadding := true, endsForLength := true, endsForPongs := true, endsWithPeer := true, checksLast := true
  keepsCodes := true, checksLengths := true, mostContinuations := some 8, mostSettings := some 32, mostFields := some 128
  dropsCutOrigins := true, endsForNoValue := true }

/-- Where they do not go by the text. -/
def departures2 : Http2.Departures := {
  leeway2 with
  ignoresPriorities := true, takesEmptyData := true, takesResetForEnd := true, dropsBadFields := true
  takesAnyPromise := true, takesAnyPath := true, takesTe := true, endsForAltSvc := true, swapsOriginFlags := true
  dropsPromises := true, stopsWhenDone := true }

end Net.Node
