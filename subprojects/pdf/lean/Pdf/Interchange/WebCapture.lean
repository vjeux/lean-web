import Crypto.Hash.Md
import Pdf.Interchange.Metadata

/-!
# Pages that were made of other documents (ISO 32000-2, 14.10)

A file can say of its pages and images which page of the web they were made of, and how to make them again.

Told to whoever writes files: 14.10.1: 0xd0a0564a, 0x094904bc, 0x70fd62f3; 14.10.3.4, 0x9b393dc1; 14.10.4.2: 0x8d321767, 0x88b48290;
14.10.4.3, 0x5360b3b9; 14.10.5.1: 0xb8dbe6a0, 0x0b7c658b; 14.10.5.3: 0x87c81a0d, 0x68b7acd5; 14.10.5.4: 0x9050e413, 0x1a06fc95, 0x3be033f5;
tables 386 and 391 to 395: 0x1de52dfb, 0xa39de0d8, 0xa5bb572c.
-/

namespace Pdf

namespace WebCapture

/-! ## Names for what was captured (14.10.3) -/

/-- `.` and `..` in a path (RFC 3986, 5.2.4): `..` takes the part before it away, but nothing that stands before the path. What ends in one of them
ends in a `/`, and a path that begins with one always does so. -/
def withoutDots (path : String) : String :=
  let isAbsolute := path.startsWith "/"
  let rec go : List String → List String → List String
    | [], out => out
    | ["."], out => "" :: out
    | [".."], out => "" :: out.drop 1
    | "." :: rest, out => go rest out
    | ".." :: rest, out => go rest (out.drop 1)
    | part :: rest, out => go rest (part :: out)
  (if isAbsolute then "/" else "") ++ "/".intercalate (go ((path.splitOn "/").drop (if isAbsolute then 1 else 0)) []).reverse

/-- A URL as a key of the tree `URLS` (14.10.3.2: 0x19828dbe, 0x2aeeb64e): absolute (0x5f8bc3e7: `resolve` makes it so), without its
fragment (0x5dec71f7), the scheme and the host in small letters (0x4713a71d, 0x53b487a4), without a host that is this one (0xb6a62df1),
without the port that the scheme has anyway (0xcc417045), and without dots in its path. -/
def canonical (resolve : String → String) (url : String) : String :=
  let small (s : String) : String := s.map fun c => if 'A' ≤ c && c ≤ 'Z' then c.toLower else c
  let url := ((resolve url).splitOn "#").headD ""
  match url.splitOn ":" with
  | scheme :: rest@(_ :: _) =>
    let (scheme, rest) := (small scheme, ":".intercalate rest)
    if rest.startsWith "//" then
      let behind := (rest.drop 2).toString
      let own := (behind.toList.takeWhile fun c => c != '/' && c != '?')
      let (host, path) := (String.ofList own, String.ofList (behind.toList.drop own.length))
      let host := match host.splitOn "@" with
        | [host] => small host
        | parts => "@".intercalate (parts.dropLast ++ [small (parts.getLastD "")])
      let host := if scheme == "file" && host == "localhost" then "" else host
      let port := match scheme with | "http" => ":80" | "ftp" => ":21" | _ => ""
      let host := if port != "" && host.endsWith port then (host.dropEnd port.length).toString else host
      let (way, query) := (path.toList.takeWhile (· != '?'), path.toList.dropWhile (· != '?'))
      s!"{scheme}://{host}{withoutDots (.ofList way)}{String.ofList query}"
    else s!"{scheme}:{rest}"
  | _ => url

/-- spec 070 FR25: URLs in their canonical form (14.10.3.2). -/
def canonical_urls : Bool := canonical id "HTTP://WWW.Example.COM:80/a/../B/./c.html#top" == "http://www.example.com/B/c.html"
    && canonical id "FILE://LocalHost/x/y" == "file:///x/y" && canonical id "ftp://h:21/" == "ftp://h/"
    && canonical id "HTTP://Example.COM:80/a/../..#x" == "http://example.com/" && canonical id "http://h" == "http://h"
    && ["/..", "/a/b/../../..", "/a/..", "/a/./b/.", "/../a", "/a/b/c/./../../g", "/", "a/../b", "/a//..", ""].map withoutDots
      == ["/", "/", "/", "/a/b/", "/a", "/a/g", "/", "b", "/a/", ""]

#guard canonical_urls

/-- The identifier of a page set (14.10.3.3: 0x37012380, 0x60bfe822, 0x900d4633, 0xf6da87f0): MD5 of the data and then of the identifiers of
what else they use, each once and in the order in which it is first used. A PDF file and an image have nothing else (0x0573013c,
0x315a6a85). -/
def identifierOf (source : ByteArray) (uses : List ByteArray) : ByteArray :=
  let once := uses.foldl (fun all one => if all.contains one then all else all ++ [one]) []
  Crypto.Md5.digest { bytes := once.foldl (· ++ ·) source }

/-- The identifier as a part of a name (14.10.3.4: 0x189bd72d, 0x10a83e4f; table 387). -/
def escaped (identifier : ByteArray) : List UInt8 := identifier.toList.flatMap fun byte =>
  match Gen.webCaptureEscapes.find? (·.code == byte.toNat) with
  | some one => one.escape
  | none => [byte]

/-- A name for a destination that no other set has (14.10.3.4: 0xad5ce3d2, 0x8315738f), and one for a field, where each byte is two letters
from `A` to `P` (0x9501dcea). -/
def uniqueName (name identifier : ByteArray) (isField : Bool) : ByteArray :=
  let own := escaped identifier
  let own := if isField then own.flatMap fun byte => [65 + byte / 16, 65 + byte % 16] else own
  ⟨(name.toList ++ own).toArray⟩

/-- spec 070 FR25: the bytes that table 387 has an escape for, and two letters for each byte in the name of a field. -/
theorem unique_names : (uniqueName ⟨#[0x61]⟩ ⟨#[0, 0x2E, 0x5C, 0x41]⟩ false).toList = [0x61, 0x5C, 0x30, 0x5C, 0x70, 0x5C, 0x5C, 0x41]
    ∧ (uniqueName ⟨#[0x61]⟩ ⟨#[0x2F]⟩ true).toList = [0x61, 67, 80] := by decide +kernel

/-! ## Commands (14.10.5.3) -/

/-- How a program gets something again (table 393; 14.10.5.3: 0xa59f3a13, 0xf0765089, 0x3f8a0e0d, 0xb6bb60a7, 0x20ce18a3). -/
structure Command where
  url : String
  /-- How far to follow links: 1 is only the page itself. -/
  levels : Nat
  /-- Only what is on the same host, and only what is in the same directory (0x6715e645). -/
  isSameSite : Bool
  isSamePath : Bool
  /-- For a form: `POST` where there are data (0x10eef3be, 0x57d5e022), and otherwise they are in the URL of a `GET` (0x6570c795,
  0xcb9c4f8e). -/
  method : String
  posted : Option ByteArray
  /-- Only for data that are posted (0x79e5781d, 0xfa1b6f05). -/
  contentType : Option String
  /-- Lines with their ends (0x1b78af54, 0xbb194720). -/
  headers : String
  settings : Dictionary

def Command.read (place : Place) (entries : Dictionary) : Command :=
  let get := Gen.WebCaptureCommand.get place entries
  let flags := ((get Gen.WebCaptureCommand.F).bind Object.flags?).getD 0
  let has (name : String) : Bool := Flag.isSet Gen.webCaptureFlags name flags
  let posted := match get Gen.WebCaptureCommand.P with | some (.string bytes) => some bytes | some (.stream _ data) => some data | _ => none
  { url := (textOf? (get Gen.WebCaptureCommand.URL)).getD "", levels := ((get Gen.WebCaptureCommand.L).bind Object.natural?).getD 1
    isSameSite := has "SameSite", isSamePath := has "SamePath", method := if posted.isSome then "POST" else "GET", posted
    contentType := if posted.isSome then textOf? (get Gen.WebCaptureCommand.CT) else none
    headers := (textOf? (get Gen.WebCaptureCommand.H)).getD ""
    settings := ((get Gen.WebCaptureCommand.S).map Object.entries).getD [] }

/-- Whether a link is followed, by the flags and the first URL (0xbfc7d4f5): the scheme and the host without regard to large and small
letters, and the path with it. -/
def Command.follows (command : Command) (url : String) : Bool :=
  let parts (url : String) : String × String := match url.splitOn "/" with
    | scheme :: empty :: host :: path => ("/".intercalate [scheme.toLower, empty, host.toLower], "/".intercalate path)
    | _ => (url, "")
  let ((site, path), (other, way)) := (parts command.url, parts url)
  let folder := String.ofList (path.toList.reverse.dropWhile (· != '/')).reverse
  !(command.isSameSite || command.isSamePath) || site == other && (!command.isSamePath || way.startsWith folder)

/-- The settings for an engine and a type of content, and those for all engines (14.10.5.4: 0x3245d8e8, 0xc0729498, 0xf7f82393, 0x78d8dc4d;
table 395: 0x0a92fb72, 0x77e7e115): a name of four fields with colons between them, of which the version can be empty. -/
def Command.settingsFor (command : Command) (place : Place) (company product version contentType : String) : Dictionary × Dictionary :=
  let get := Gen.WebCaptureSettings.get place command.settings
  let part (entry : Entry) : Dictionary := ((get entry).map Object.entries).getD []
  let engines := part Gen.WebCaptureSettings.C
  (part Gen.WebCaptureSettings.G,
      (((place.find? engines s!"{company}:{product}:{version}:{contentType}").map place.follow).map Object.entries).getD [])

/-! ## Sets (14.10.4, 14.10.5) -/

/-- Where something came from (14.10.5.1: 0xb0ee6457, 0x89e56181; table 391): a URL, and the ways to it by which one was sent from one to
the next (14.10.5.2: 0x1a1050d6, 0xfeee5373). -/
structure Source where
  url : String
  chains : List (List String)
  /-- When it was still the same as here, and when it is no more so (0x34f9761f). -/
  checked : Option Date
  expires : Option Date
  /-- 0 no form, 1 one that was sent by `GET`, 2 one by `POST` (0xdb02eb3d). -/
  submission : Nat
  command : Option Command

def Source.read (place : Place) (entries : Dictionary) : Source :=
  let get := Gen.SourceInformation.get place entries
  let (url, chains) : String × List (List String) := match get Gen.SourceInformation.AU with
    | some (.dictionary own) =>
      ((textOf? (Gen.UrlAlias.get place own Gen.UrlAlias.U)).getD "", match Gen.UrlAlias.get place own Gen.UrlAlias.C with
      | some (.array items) => items.map fun item => match place.follow item with
        | .array urls => urls.filterMap fun url => textOf? (some (place.follow url))
        | _ => []
      | _ => [])
    | other => ((textOf? other).getD "", [])
  { url, chains, checked := (textOf? (get Gen.SourceInformation.TS)).bind date?
    expires := (textOf? (get Gen.SourceInformation.E)).bind date?
    submission := match get Gen.SourceInformation.S with
      | some (.integer n) => n.toNat
      | _ => 0, command := ((get Gen.SourceInformation.C).map Object.entries).map (Command.read place) }

/-- What was made of one source (14.10.3.1: 0xf57794c7, 0x9610b98f, 0x39626007; tables 388 to 390): pages in the order in which they were
added, or images with how many pages use each of them (0x457b0240, 0x0f9da9e6). -/
structure ContentSet where
  isImages : Bool
  identifier : ByteArray
  objects : List (Nat × Nat)
  counts : List Nat
  sources : List Source
  contentType : Option String
  created : Option Date
  title : Option String
  textIdentifier : Option ByteArray

def ContentSet.read (place : Place) (entries : Dictionary) : ContentSet :=
  let get := Gen.ContentSet.get place entries
  let list : Option Object → List Object | some (.array items) => items | some object => [object] | none => []
  let string : Option Object → Option ByteArray | some (.string bytes) => some bytes | _ => none
  { isImages := nameIn (get Gen.ContentSet.S) == "SIS", identifier := (string (get Gen.ContentSet.ID)).getD .empty
    objects := (list (get Gen.ContentSet.O)).filterMap place.identifier?
    counts := (list (Gen.ImageSet.get place entries Gen.ImageSet.R)).map fun item => match place.follow item with
      | .integer n => n.toNat
      | _ => 0
    sources := (list (get Gen.ContentSet.SI)).map fun item => .read place (place.follow item).entries
    contentType := textOf? (get Gen.ContentSet.CT), created := (textOf? (get Gen.ContentSet.TS)).bind date?
    title := textOf? (Gen.PageSet.get place entries Gen.PageSet.T)
    textIdentifier := string (Gen.PageSet.get place entries Gen.PageSet.TID) }

/-- A set of images after a page that used some of them is gone or has come (14.10.4.3: 0xd8cbcbbe, 0x78f780a9): each counts a page once,
and one without any leaves the set together with its count (0xae14d5d9, 0x775297f2). -/
def ContentSet.after (set : ContentSet) (used : List (Nat × Nat)) (hasCome : Bool) : ContentSet :=
  let counted := (set.objects.zip set.counts).map fun (object, count) =>
    (object, if !used.contains object then count else if hasCome then count + 1 else count - 1)
  let left := counted.filter (·.2 != 0)
  { set with objects := left.map (·.1), counts := left.map (·.2) }

end WebCapture

/-- The sets that a tree of names has for a key: `URLS` has URLs in their canonical form, and `IDS` identifiers (14.10.5.1, 0xb35015d0). -/
def File.contentSets (file : File) (tree : String) (key : ByteArray) : Except Fault (List WebCapture.ContentSet) := do
  let place := file.place
  return match ((← file.namesOf tree).lookup key).map place.follow with
    | some (.array items) => items.map fun item => .read place (place.follow item).entries
    | some (.dictionary entries) => [.read place entries]
    | _ => []

/-- The set that a page or an image is of: it has the identifier of the set (14.10.6: 0xf5e284a0, 0x98f6656c), and of several with that one
it is the one that has it. -/
def File.contentSetOf? (file : File) (object : Nat × Nat) : Except Fault (Option WebCapture.ContentSet) := do
  let entries := (file.objects[object]?.map Object.entries).getD []
  let some (.string identifier) := (file.place.find? entries "ID").map file.place.follow | return none
  return match ← file.contentSets "IDS" identifier with
    | [one] => some one
    | all => all.find? (·.objects.contains object)

/-- The commands that a document was made with, in their order (14.10.2, 0xa099c03a; table 386, 0xbdf25d89). Table 29, 0xf2dd1981. -/
def File.captureCommands (file : File) : List WebCapture.Command :=
  let own := (((file.place.find? file.catalog "SpiderInfo").map file.place.follow).map Object.entries).getD []
  match Gen.WebCapture.get file.place own Gen.WebCapture.C with
  | some (.array items) => items.map fun item => .read file.place (file.place.follow item).entries
  | _ => []

end Pdf
