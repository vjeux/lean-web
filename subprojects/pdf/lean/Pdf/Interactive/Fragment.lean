import Pdf.Gen.Data.Interaction
import Pdf.Interactive.Session

/-!
# What stands behind a URL (ISO 32000-2, annex O; RFC 8118, §3)

`#page=3&zoom=200` says which part of a document to show and what to do with it: `Fragment.opened` does it, one parameter after the other
from left to right, and those that lead to a page show that one (table O.1: 0x43c736b3, 0x67af2de0, 0x5fe4982c). Coordinates are in the space
of the page, but those of a window and of a rectangle to mark are counted from the upper left corner of the page.

Told to whoever writes a URL: O.2.2, 0xfcd2d985; tables O.1 and O.2: 0x5168791c, 0x834249ae.
-/

namespace Pdf

open Raster (Point)

namespace Fragment

/-- One parameter (tables O.1 and O.2). -/
inductive Parameter where
  /-- From 0 on; the first page is 1 in a URL (0xa364b820, 0x2708f90f, 0x691b7b01). -/
  | page (index : Nat)
  /-- A name of the document (0x779369ee, 0x897fa6ed). -/
  | destination (name : ByteArray)
  /-- An element of its structure (0x37e2168f). -/
  | element (name : ByteArray)
  /-- An annotation (0x26a7bc94). -/
  | comment (name : ByteArray)
  /-- A file in the document (0x85f8a031), and all that stands behind it for that one, as it stands there (0x158bb331). -/
  | embedded (name : ByteArray) (rest : String)
  /-- By how much the page is larger, and what of it is in the upper left corner (0x7dee522c, 0x7b92d624, 0xaac01f00, 0x03a18548). -/
  | zoom (scale : Rat) (corner : Option (Rat × Rat))
  /-- A destination of table 149, but for its page (0x894a40a8, 0x02f6ad3b, 0x5b7c498f). -/
  | view (fit : Fit)
  /-- What of the page fills the window (0x45a22e2a, 0xf43bc1f3). -/
  | window (left top width height : Rat)
  /-- A rectangle to mark (0xafc2308f, 0x34a27df5). -/
  | highlight (left right top bottom : Rat)
  /-- Words to look for (0xf0c8bd27, 0x6368d476). -/
  | search (words : List String)
  /-- An FDF or XFDF file for the form (0xabc52500, 0x77838f07). -/
  | data (uri : String)
deriving DecidableEq

/-! ## Reading -/

/-- A number: an integer, or one with a point. -/
def number? (text : String) : Option Rat :=
  let (isNegative, digits) := match text.toList with | '-' :: rest => (true, rest) | rest => (false, rest)
  let (whole, part) := (digits.takeWhile (· != '.'), (digits.dropWhile (· != '.')).drop 1)
  if (whole ++ part).isEmpty || !(whole ++ part).all Char.isDigit then none
  else
    let value (all : List Char) : Nat := all.foldl (fun n c => 10 * n + (c.toNat - 48)) 0
    let size : Rat := value whole + (value part : Rat) / (10 ^ part.length : Nat)
    some (if isNegative then -size else size)

/-- The bytes of a text in a URL: `%` and two digits are one (RFC 3986, 2.1). -/
def bytesOf : List Char → List UInt8
  | '%' :: a :: b :: rest => match digit? a, digit? b with
    | some x, some y => (16 * x + y).toUInt8 :: bytesOf rest
    | _, _ => 0x25 :: bytesOf (a :: b :: rest)
  | c :: rest => (String.singleton c).toUTF8.toList ++ bytesOf rest
  | [] => []
where
  digit? (c : Char) : Option Nat :=
    if c.isDigit then some (c.toNat - 48) else if 'a' ≤ c.toLower && c.toLower ≤ 'f' then some (c.toLower.toNat - 87) else none

/-- A text without its escapes, which are another way to write the same characters: those that need none too (RFC 3986, 2.3). -/
def text (value : String) : String := (String.fromUTF8? ⟨(bytesOf value.toList).toArray⟩).getD value

/-- The words of a list, which stands in quotation marks (table O.2, 0x6368d476; RFC 8118, §3), with spaces between them. -/
def words? (value : String) : Option (List String) := match (text value).toList with
  | '"' :: rest => match rest.reverse with
    | '"' :: inner => match (String.ofList inner.reverse).splitOn " " |>.filter (· != "") with
      | [] => none
      | words => some words
    | _ => none
  | _ => none

/-- One parameter, whose name and value are there: nothing for one that nobody knows, or that has other arguments than its table says (O.2:
0xd9f4d767). A comma between two of them is no part of either, so escapes are undone in each by itself. `rest` is all that stands behind
it. -/
def parameter? (name value rest : String) : Option Parameter := do
  let arguments := (value.splitOn ",").map text
  let numbers := arguments.mapM number?
  let bytes : ByteArray := ⟨(bytesOf value.toList).toArray⟩
  match text name with
  | "page" => match numbers with | some [n] => if 1 ≤ n && n.den = 1 then some (.page (n.num.toNat - 1)) else none | _ => none
  | "nameddest" => some (.destination bytes)
  | "structelem" => some (.element bytes)
  | "comment" => some (.comment bytes)
  | "ef" => some (.embedded bytes rest)
  | "zoom" => match numbers with
    | some [scale] => if 0 < scale then some (.zoom (scale / 100) none) else none
    | some [scale, left, top] => if 0 < scale then some (.zoom (scale / 100) (some (left, top))) else none
    | _ => none
  | "view" => match arguments with
    | keyword :: positions => do
      -- Table 149 has `null` for what stays as it is, and says how many numbers a keyword has. RFC 8118, §3, writes them all.
      let form ← Gen.destinations.find? (·.name == keyword)
      let items ← positions.mapM fun one => if one == "null" then some Object.null else (number? one).map .real
      if form.parameters.length < items.length then none
      else (GoTo.ofArray? { version := ⟨2, 0⟩ } false (.integer 0 :: .name keyword :: items)).map fun goTo => .view goTo.fit
    | [] => none
  | "viewrect" => match numbers with
    | some [left, top, width, height] => if 0 < width && 0 < height then some (.window left top width height) else none
    | _ => none
  | "highlight" => match numbers with | some [left, right, top, bottom] => some (.highlight left right top bottom) | _ => none
  | "search" => (words? value).map .search
  | "fdf" => some (.data (text value))
  | _ => none

/-- Tables O.1 and O.2 have a parameter of this name. -/
def IsParameter (name : String) : Prop := ∃ one ∈ Gen.fragmentIdentifiers ++ Gen.openParameters, one.name = name

/-- spec 070 FR18: only parameters of the two tables are read. -/
theorem parameter?_name {name value rest : String} (h : (parameter? name value rest).isSome) : IsParameter (text name) := by
  unfold parameter? at h
  split at h <;> first
    | (simp [IsParameter, Gen.fragmentIdentifiers, Gen.openParameters, *]; done)
    | simp at h

/-- All that a fragment says, from left to right (O.2: 0x61bb05d0, 0xd75814b5, 0x7f1d9965), without what nobody knows. What stands behind a
file is for that one alone, by its own type, and is no parameter here. -/
def read (fragment : String) : List Parameter := go (fragment.splitOn "&")
where
  go : List String → List Parameter
    | [] => []
    | part :: rest => match part.splitOn "=" with
      | name :: value :: more => match parameter? name ("=".intercalate (value :: more)) ("&".intercalate rest) with
        | some (.embedded name rest) => [.embedded name rest]
        | some own => own :: go rest
        | none => go rest
      | _ => go rest

/-- spec 070 FR18: every name of the two tables is read, with escapes in names, numbers and keywords, `null` for a position, and words only
in quotation marks; and what stands behind `ef` stays as it is. -/
def all_parameters_are_read : Bool :=
  read "page=3&other=1&nameddest=a%20b" == [.page 2, .destination "a b".toUTF8]
    && read "%70age=%32&view=F%69t" == [.page 1, .view (.whole false)]
    && read "view=XYZ,null,100,null&view=FitH" == [.view (.place none (some 100) none), .view (.width false none)]
    && read "view=Nothing&view=Fit,1&zoom=0&page=0&viewrect=1,2,0,4&page" == []
    && read "search=a b&search=\"a%20b\"&search=%22c%22&search=\"\"" == [.search ["a", "b"], .search ["c"]]
    && read "page=2&ef=a.html&section2&page=3" == [.page 1, .embedded "a.html".toUTF8 "section2&page=3"]
    && (Gen.fragmentIdentifiers ++ Gen.openParameters).all fun one => match one.name with
    | "page" => read "page=1" == [.page 0]
    | "zoom" => read "zoom=50" == [.zoom (1 / 2) none] && read "zoom=200,10,20.5" == [.zoom 2 (some (10, 41 / 2))]
    | "view" => read "view=FitH,100" == [.view (.width false (some 100))]
    | "viewrect" => read "viewrect=1,2,3,4" == [.window 1 2 3 4]
    | "highlight" => read "highlight=1,2,3,4" == [.highlight 1 2 3 4]
    | "search" => read "search=\"a b\"" == [.search ["a", "b"]]
    | name => (read (name ++ "=x")).length = 1

#guard all_parameters_are_read

/-! ## What it does -/

/-- The parameters one after the other, each with what those before it have left (O.2: 0x7f1d9965; O.2.2: 0x0341f85f). A page is turned to
by its place (table O.1, 0x43c736b3), by a name of the document (0x67af2de0), or as that of the first content of an element of its structure
(0x5fe4982c). A page that nothing leads to is the first one (0x2da4099f), and a page that a document does not have changes nothing. Data
that lead to scripts give these as effects. -/
def after (viewer : Viewer) : List Parameter → Session → Except Stop (Session × List Session.Effect)
  | [], session => .ok (session, [])
  | parameter :: rest, session => do
    let file := session.file
    let place := file.place
    let limits := viewer.reading.limits
    let pages ← file.pages
    let some page := pages[session.page]? | return (session, [])
    let some box := page.shownBox? file | throw (.wrong ⟨0, .node⟩)
    let quarters := page.quarters file viewer.reading.profile
    -- A point that is counted from the upper left corner of the page as it is seen (tables O.2, 0x03a18548; 0x34a27df5).
    let fromCorner (x y : Rat) : Point :=
      let seen := box.quarterTurn quarters
      quarterTurn (4 - quarters % 4) ⟨seen.left + x, seen.top - y⟩
    let between (left top right bottom : Rat) : Rectangle :=
      let (p, q) := (fromCorner left top, fromCorner right bottom)
      ⟨min p.x q.x, min p.y q.y, max p.x q.x, max p.y q.y⟩
    let (next, effects) : Session × List Session.Effect ← match parameter with
      | .page index => pure (if index < pages.length then session.turnedTo index else session, [])
      | .destination name =>
        -- 12.3.2.4: a string in the tree, or a name in the dictionary of older versions.
        let named ← GoTo.read? file (.string name)
        let named ← match named with
          | some goal => pure (some goal)
          | none => GoTo.read? file (.name (String.ofList (name.toList.map fun c => Char.ofNat c.toNat)))
        match named with
        | none => pure (session, [])
        | some goal => pure (← session.goTo viewer goal, [])
      | .element name =>
        let root := ((Gen.Catalog.get place file.catalog Gen.Catalog.StructTreeRoot).map Object.entries).getD []
        let element := (← place.namesIn root "IDTree").lookup name
        let page := (← element.mapM (GoTo.pageOfElement? place limits)).join
        pure (session.turnedTo ((page.bind fun page => pages.findIdx? (·.identifier = page)).getD 0), [])
      | .comment name =>
        -- It is one of the page that is selected here (RFC 8118, §3).
        match (page.annotations file).findIdx? (·.uniqueName? place = some name) with
        | some index => pure ({ session with comment := some (session.page, index) }, [])
        | none => pure (session, [])
      | .embedded name rest => pure ({ session with embedded := ((← file.attachments).lookup name).map (·, rest) }, [])
      | .zoom scale corner =>
        let window := session.window.getD (Session.firstWindow box quarters)
        let corner := match corner with | some (x, y) => fromCorner x y | none => ⟨window.left, window.top⟩
        pure ({ session with window := some { left := corner.x, top := corner.y, zoom := scale } }, [])
      | .view fit => pure (← session.fitted viewer fit, [])
      | .window left top width height => pure (← session.fitted viewer (.rectangle (between left top (left + width) (top + height))), [])
      | .highlight left right top bottom =>
        pure ({ session with highlights := session.highlights ++ [(session.page, between left top right bottom)] }, [])
      | .search words =>
        let found ← pages.zipIdx.findSomeM? fun (page, i) => do
          let some box := page.mediaBox? file | return none
          let (_, _, marks, _) ← page.marks file viewer.reading {} box
          let contents := Structure.contentsOf marks
          let letters := Structure.lettersOf place false contents
          return (Structure.firstMatch? viewer.unicode words letters).map fun letters => (i, Structure.areasOf letters)
        match found with
        | some (index, areas) => pure ({ session.turnedTo index with found := some (index, areas) }, [])
        | none => pure (session, [])
      | .data uri => match viewer.fetch file.baseUri? uri with
        | some (_, true) => throw (.unsupported "data of a form in XFDF (ISO 19444-1)")
        | some (bytes, false) => session.withData viewer bytes
        | none => pure (session, [])
    let (last, more) ← after viewer rest next
    return (last, effects ++ more)

/-- What a document shows for a URL with a fragment, and what is to be done: what the document says itself first (O.2.2, 0xfcd2d985), and
then what the fragment says. -/
def opened (file : File) (viewer : Viewer) (fragment : String) : Except Stop (Session × List Session.Effect) := do
  let (first, effects) ← Session.opened file viewer
  let (last, more) ← after viewer (read fragment) first
  return (last, effects ++ more)

end Fragment

end Pdf
