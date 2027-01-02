# PDF

PDF documents as browsers show them: the file and its objects, decryption, the stream filters and the decoders PDF adds (CCITT fax, JBIG2, JPEG 2000), fonts, content streams drawn as a display list, annotations and forms, and each browser's viewer as a profile.

**What is here today:** files are read and written: their objects, streams, pages and trees, encrypted ones too, and each dictionary can be checked by the standard's own tables. What a page draws is worked out as the standard says it, and you can ask for its color at any point or in any pixel: paths, colors, also those by an ICC profile, patterns, shadings, images, forms and transparency, and the fields and texts that a file has no picture of. A document can be opened, clicked and filled in: its actions, its forms with the data that come in and go out, its groups, and what a URL with a fragment asks for. Annotations, outlines, the structure of a document and its text are read as well.

`lean-web-pdf` shows a page of a file, and says what is on it: each glyph with its text and its place, and what the document has around its pages.

The viewers of Chromium and Firefox were shown small pages for most of this, and `tests/profiles/iso32000-2/` in the root of the repository has each page with what they showed. On a screen it does what both of them do, also where the standard has it otherwise ([DIFFERENCES.md](../../DIFFERENCES.md), *PDF*), and a profile for each has what only one of them does. Paper goes by the standard alone.

**What is still to come:** fonts of Type 1, and those that a file only names: a page with one of these is refused with a reason. Hints of fonts and smooth edges aren't there, for these are each viewer's own. Colors that JPEG 2000 says itself stop by name but for the plain ones.

This is a sub-project of lean-web: it uses nothing of JavaScript, and everything of it is in this folder ([spec 060](../../specs/060-sub-projects/spec.md)).

- [Spec 070](specs/070-pdf/spec.md) says what it has to do, and which tests hold it to that.
- `lean/Pdf/` is its library, `Pdf`. It may import `Unicode`, `Compression`, `Crypto`, `Fonts`, `Raster` and `Images`, and Lean's own library.
- `crates/` has its Rust tools: `pdf-tables` reads the standard's tables, `itu-tables` those of the ITU's texts for the decoders, and `adobe-data` what Adobe gives out: the names and widths of glyphs, and the codes of Chinese, Japanese and Korean with their characters. `pdf-tests` has the suites. `tests/` has files for them and what they are expected to do.

## Build it

`lake build Pdf` needs nothing but Lean. What is generated from the standard's tables is here, with none of the standard's words: a sentence stands there by a number that its words give.

Only whoever has these tables generated again needs the standard, ISO 32000-2. Each copy names the person who got it, so it is not here, and no program can bring it: the PDF Association gives it to whoever asks at <https://pdfa.org/sponsored-standards>. With yours:

```
cargo xtask fetch iso32000-2 --from ~/Downloads
cargo xtask gen Pdf
cargo xtask full-check --cycle --sub-project pdf
```

## Show a page

`lean-web-pdf` answers one question per line, each as JSON. `"pixels"` has the colors of an sRGB screen, two hexadecimal digits for each of red, green and blue, row after row from the top. The first pages of three standards took 9 to 19 seconds at 48 pixels per inch, for a page is worked out in exact fractions, and every pixel is painted that a shape touches (10.7.4). With `"middles": true` only those are whose middle a shape has, in about half of the time.

```
lake build lean-web-pdf
echo '{"page": {"file": "blake2.pdf", "index": 0, "textOnly": true}}' | .lake/build/bin/lean-web-pdf
echo '{"page": {"file": "vp9.pdf", "index": 0, "resolution": 48}}' | .lake/build/bin/lean-web-pdf
echo '{"document": {"file": "vp9.pdf", "about": ["information", "outline"]}}' | .lake/build/bin/lean-web-pdf
```

It takes two mistakes of real files as other programs do: `q … Q` and marked content that cross each other, as the viewers of Chromium and Firefox, and a font whose `cmap` says that it is longer than it is, as FreeType and Firefox's viewer. Any other mistake stops the page. With `"profile": "chromium"` or `"firefox"` a page is as that browser's viewer has it, and without one only what both do counts beside the standard. A glyph that has to be painted and can't be read stops the page with its name, and so does a font of Type 1 or one that isn't in the file. Where an ICC profile can't be read, the space beside it is used without a word.

## Ask about a document

`"about"` picks from what a document says. For the whole file these are `information`, `outline`, `text`, `structure`, `form`, `signatures`, `files`, `media`, `captured`, `optional` and `parts`. For each page they are `annotations`, `actions`, `models`, `measures`, `production`, `redactions`, `fonts` and `beside`. Without `"about"` you get all of them.

Some answers need to know more. Which film a document plays depends on who watches it, so `"system"` says that. Whether a signature is genuine depends on whom you trust and when you ask, so `"trust"` has the certificates of these `anchors`, and with them the other `certificates`, the revocation `lists` and the `answers` of OCSP that you have beside those of the document, each by its bytes as hexadecimal digits; `"now"` is the time in seconds since 1970. The module of each answer says what a request can have, in [`lean/Pdf/Run`](lean/Pdf/Run).

Five more questions are about the file and about paper:

```
echo '{"bytes": {"file": "blake2.pdf", "same": true}}' | .lake/build/bin/lean-web-pdf
echo '{"write": {"file": "blake2.pdf", "as": "compressed"}}' | .lake/build/bin/lean-web-pdf
echo '{"print": {"file": "vp9.pdf", "resolution": 6, "device": {"space": "gray", "steps": 1, "screen": {"spot": "Round"}}}}' | .lake/build/bin/lean-web-pdf
```

- `bytes` says whether the file is made for a slow connection and which bytes each page needs then, and with `"same"` which objects are in it twice.
- `write` gives the file back as bytes: anew, with its objects in streams (`compressed`), or as a change behind the old ones (`update`), and encrypted for whoever asks. With `"redact": [0]` the redactions of the first page are applied before: what its annotations mark is gone from the file, text, lines, parts of images and what says the same in another way. A page where a pattern or a soft mask takes part in that is refused.
- `print` makes a page for a device that has few grays, or inks in place of light, dot by dot. It is slow: the page above took 26 seconds.
- `send` says what a form sends when somebody presses its button, and `data` reads such data.

## Use it from Lean

How to add lean-web to your project is in the [main README](../../README.md#use-it-from-lean).

**Read a file.** `File.read` takes its bytes, and a password if it needs one. This one is a paper that you can [get here](https://www.blake2.net/blake2.pdf), or take any other.

```lean
import Pdf.Document

open Pdf

/-- What a document says of itself, and the size of its first page, in points. -/
def about (path : String) : IO Unit := do
  match File.read (← IO.FS.readBinFile path) with
  | .error stop => IO.println (repr stop)
  | .ok file =>
    let place := file.place
    let pages := file.pages.toOption.getD []
    IO.println s!"PDF {place.version.major}.{place.version.minor}, {file.objects.size} objects, {pages.length} pages"
    if let some page := pages.head? then
      IO.println (repr ((page.get file Gen.Page.MediaBox).bind place.rectangle?))
    let about := (Gen.Trailer.get place file.trailer Gen.Trailer.Info).map Object.entries
    if let some (.string title) := about.bind (Gen.DocumentInformation.get place · Gen.DocumentInformation.Title) then
      IO.println (textOf title)

#eval about "blake2.pdf"
-- PDF 1.4, 488 objects, 20 pages
-- some { left := 0, bottom := 0, right := (148819 : Rat)/250, top := (84189 : Rat)/100 }
-- BLAKE2
```

It reads by the standard. An object that is wrong is not there, `file.faults` says so, and the others are read. A file is refused with a reason when its header, its end or its cross-reference table is not what the standard asks for: browsers repair many of these, and that is still to come. What nobody has built yet stops as `unsupported` with its clause, such as a file that is encrypted by the public keys of its readers.

A small file can ask for a lot of memory, so give `limits` for one that you don't know: how many bytes a stream may have when it is decoded, and how many arrays and dictionaries may be inside each other.

**Write one, and read what it has.** `Write.file?` takes the objects by their numbers and the trailer. `Write.compressedFile?` puts them in object streams, and `Write.update?` adds a change to the end of a file, whose own bytes stay as they are.

```lean
import Pdf.Document
import Pdf.Write

open Pdf

/-- A document with one page. -/
def objects : List (Nat × Object) := [
  (1, .dictionary [("Type", .name "Catalog"), ("Pages", .reference 2 0)]),
  (2, .dictionary [("Type", .name "Pages"), ("Kids", .array [.reference 3 0]), ("Count", .integer 1)]),
  (3, .dictionary [("Type", .name "Page"), ("Parent", .reference 2 0), ("Resources", .dictionary []), ("Contents", .reference 4 0),
    ("MediaBox", .array ([0, 0, 200, 100].map .integer))]),
  (4, .stream [("Filter", .name "ASCIIHexDecode")] "71 51>".toUTF8)]

def file : ByteArray := (Write.file? ⟨1, 7⟩ objects [("Root", .reference 1 0)]).get!

/-- The operators that draw the first page, as the file has them. -/
def drawing (file : File) : Option String := do
  let page ← (← file.pages.toOption).head?
  let .stream entries data ← page.get file Gen.Page.Contents | none
  String.fromUTF8? (← (decoded file.place entries data).toOption)

#eval (File.read file).toOption.bind drawing
-- some "qQ"
```

**Encrypted files** open without a password when they have an empty one for users, as many do, and otherwise with that of the owner or of a user. All revisions of the standard security handler that ISO 32000-2 describes are here, RC4 and AES. `Security.permits` says what may be done with an open file: by its owner everything, and by others what the file says, which revision 6 has a second time under the file's key. `Encrypt.file` writes such files, and takes the random bytes from you.

**Signed files.** `File.judge` looks at every signature of a document, from the last one to the first: whether its bytes are those that somebody signed, whether that was who you think, and whether what was changed since is allowed. Who verifies is a `Verifier`, and `Trust.verifier` is one by the standards, with the certificates that you trust.

```lean
import Pdf.Interactive.Verdict
import Pdf.Interactive.Verifier

open Pdf
open Crypto.Pkix (Certificate TrustAnchor)

/-- What somebody goes by who trusts some authorities, each by its certificate in DER. -/
def trust (authorities : List ByteArray) : Signature.Trust :=
  { anchors := (authorities.filterMap fun one => (Certificate.read one).toOption).filterMap fun one => (TrustAnchor.ofCertificate one).map ({ anchor := ·, certificate := some one }) }

/-- The verdict on each signature of a file at a time, in seconds since 1970, with the name of its field. -/
def verdicts (path : String) (authorities : List ByteArray) (now : Int) : IO Unit := do
  match File.read (← IO.FS.readBinFile path) >>= fun file => file.judge (trust authorities).verifier now with
  | .error stop => IO.println (repr stop)
  | .ok all =>
    for one in all do IO.println s!"{one.field.elim "" (·.name)}: {repr one.verdict}"
    IO.println s!"{all.length} signatures"

#eval verdicts "blake2.pdf" [] 1798761600
-- 0 signatures
```

A verdict is `valid`, `invalid` or `unknown` with its reason. It is unknown where something is missing that somebody else could have, such as a path to somebody whom you trust or a list that says whether a certificate was revoked. Nothing here asks a network for them.

**What a dictionary may have.** `Pdf.Gen` has a table for each kind of dictionary, 306 of them, and a definition for each of their 1,712 entries: its types, whether it has to be there and when, the version it came with, its values, and the one that holds when it is not there. `Table.check` says what a table refuses of a dictionary, and `Table.get` gives a value.

```lean
import Pdf.Check
import Pdf.Gen.Tables
open Pdf

/-- What a reader knows of the file around a dictionary: here the object with the number 2 is a page tree, and there is nothing else. -/
def place : Place where
  version := ⟨1, 7⟩
  objects := .of [(2, .dictionary [("Type", .name "Pages"), ("Kids", .array []), ("Count", .integer 0)])]

def catalog : Dictionary := [("Type", .name "Catalog"), ("Pages", .reference 2 0)]

#eval Gen.Catalog.check place catalog
-- []
#eval Gen.Catalog.check place [("Type", .name "Catalog"), ("PageLayout", .integer 1)]
-- [(Pdf.Key.name "Pages", Pdf.Problem.missing), (Pdf.Key.name "PageLayout", Pdf.Problem.kind)]
#eval Gen.Catalog.get place catalog Gen.Catalog.PageLayout
-- some .name "SinglePage"

/-- Whoever has checked a catalog needs no other case for one without a page tree. -/
theorem has_a_page_tree (place : Place) (catalog : Dictionary) (h : Gen.Catalog.check place catalog = []) :
    (Gen.Catalog.Pages.find? place catalog).isSome :=
  (Table.found_iff rfl).mp (Table.required_is_there h (by simp [Gen.Catalog]) rfl)
```

What a page or a field has not itself it can have from the ones above it. Both functions go up through `Parent` for that, and `Place.above` can say which ones they are where `Parent` does not. Some conditions of the text are not in the dictionary, such as whether the document is encrypted. `Place.isSo` answers those, and where nobody has said it nothing is refused.

**Ask what a page looks like.** `Page.sheet` reads all that a page draws, for a device and a number of pixels per point, and `Sheet.at` has the color at a point of it, counted from the upper left corner. Numbers are fractions and exact, so a half is `1/2`. This one draws a blue square half over a red one.

```lean
import Pdf.Graphics.Page
import Pdf.Write

open Pdf

/-- A page of 100 points with two squares, the second one half transparent. -/
def bytes : ByteArray := (Write.file? ⟨2, 0⟩ [
  (1, .dictionary [("Type", .name "Catalog"), ("Pages", .reference 2 0)]),
  (2, .dictionary [("Type", .name "Pages"), ("Kids", .array [.reference 3 0]), ("Count", .integer 1)]),
  (3, .dictionary [("Type", .name "Page"), ("Parent", .reference 2 0), ("Contents", .reference 4 0),
    ("Resources", .dictionary [("ExtGState", .dictionary [("Half", .dictionary [("ca", .real (1 / 2))])])]),
    ("MediaBox", .array ([0, 0, 100, 100].map .integer))]),
  (4, .stream [] "1 0 0 rg 10 10 40 40 re f /Half gs 0 0 1 rg 30 30 40 40 re f".toUTF8)] [("Root", .reference 1 0)]).get!

/-- A screen: how it turns the light of a color space of CIE into its own colors is up to you. -/
def screen : Device where
  space := .rgb
  ofLight _ _ _ _ _ light := .ok [light.x, light.y, light.z]
  ofProfile? _ _ _ := none

/-- No text here, so no program of a font. -/
def reading : Page.Reading where
  program _ := .error (.unsupported "programs of fonts")
  unicode := { named? := fun _ => none }

/-- The color of the first page at a point, on white. -/
def color (x y : Rat) : String := Id.run do
  let .ok file := File.read bytes | return "no file"
  let .ok (page :: _) := file.pages | return "no page"
  let .ok sheet := page.sheet file reading screen 1 | return "it can't be read"
  match sheet.at [1, 1, 1] ⟨x, y⟩ with
  | .ok color => return toString color
  | .error why => return toString (repr why)

#eval (color 20 80, color 40 60, color 60 40, color 90 10)
-- ("[1, 0, 0]", "[1/2, 0, 1/2]", "[1/2, 1/2, 1]", "[1, 1, 1]")
```

What is wrong in the content of a page stops it with a reason and never draws something else instead. What a function in a file can't answer is said at the point where it is asked for.

**Open a document, and click in it.** `Session.opened` shows a document as it says it wants to be shown, and does what it asks for then. `Session.clicked` does what an annotation at a point does, and gives you the document as it is after that, with what is left for you to do, such as going to an address. This one has a check box and a link behind it.

```lean
import Pdf.Interactive.Session
import Pdf.Write

open Pdf

def numbers (all : List Int) : Object := .array (all.map .integer)

/-- A page with a check box at the left and a link at the right. -/
def bytes : ByteArray := (Write.file? ⟨2, 0⟩ [
  (1, .dictionary [("Type", .name "Catalog"), ("Pages", .reference 2 0), ("AcroForm", .dictionary [("Fields", .array [.reference 4 0])])]),
  (2, .dictionary [("Type", .name "Pages"), ("Kids", .array [.reference 3 0]), ("Count", .integer 1)]),
  (3, .dictionary [("Type", .name "Page"), ("Parent", .reference 2 0), ("Resources", .dictionary []), ("MediaBox", numbers [0, 0, 100, 100]),
    ("Annots", .array [.reference 4 0, .reference 5 0])]),
  (4, .dictionary [("Type", .name "Annot"), ("Subtype", .name "Widget"), ("Rect", numbers [0, 0, 20, 20]), ("FT", .name "Btn"),
    ("T", .string "agreed".toUTF8), ("AP", .dictionary [("N", .dictionary [("Yes", .reference 6 0)])])]),
  (5, .dictionary [("Type", .name "Annot"), ("Subtype", .name "Link"), ("Rect", numbers [50, 0, 70, 20]),
    ("A", .dictionary [("S", .name "URI"), ("URI", .string "https://a.example/".toUTF8)])]),
  (6, .stream [("Type", .name "XObject"), ("Subtype", .name "Form"), ("BBox", numbers [0, 0, 20, 20])] "0 0 20 20 re f".toUTF8)]
    [("Root", .reference 1 0)]).get!

def viewer : Viewer where
  reading := { program := fun _ => .error (.unsupported "programs of fonts"), unicode := { named? := fun _ => none } }
  width := 800
  height := 600
  unicode := Unicode.reference

/-- Click on both, and say what came of it. -/
def clicks : Except Stop (Option String × List String) := do
  let (session, _) ← Session.opened (← File.read bytes) viewer
  let (session, _) ← session.clicked viewer ⟨10, 10⟩
  let (session, effects) ← session.clicked viewer ⟨60, 10⟩
  let value := (session.file.form?.toOption.join.bind (·.field? "agreed")).bind (·.value? session.file.place)
  return (value.map nameIn, effects.map fun | .uri _ uri => uri | _ => "something else")

#eval clicks.toOption
-- some (some "Yes", ["https://a.example/"])
```

`Fragment.opened` does the same for an address with a fragment, such as `#page=3&zoom=200`.

**Read and write a fax.** Scanned pages in PDF and TIFF files are often lines of black and white in one of the codings of fax machines. `Fax.decode` reads all of them, and `Fax.Encode.picture` writes them. A line is given by the places where its color changes.

```lean
import Pdf.Fax.Encode

open Pdf

/-- Group 4, with 16 dots in a line. `blackIs1` lets a 1 of the decoded bytes be black. -/
def parameters : Fax.Parameters := { k := -1, columns := 16, blackIs1 := true }

/-- An arrow: the first line is black from 7 up to 9, the second one from 6 up to 10, and so on. -/
def arrow : ByteArray := Fax.Encode.picture parameters [[7, 9], [6, 10], [5, 11], [7, 9], [7, 9]]

/-- The lines as text. -/
def shown (data : ByteArray) : String := match Fax.decode data parameters with
  | .error why => toString (repr why)
  | .ok (bytes, _) => String.join (bytes.toList.mapIdx fun i byte =>
    String.ofList ((List.range 8).map fun j => if byte.toNat.testBit (7 - j) then '#' else '.') ++ if i % 2 = 1 then "\n" else "")

#eval IO.print s!"{arrow.size} bytes\n{shown arrow}"
-- 8 bytes
-- .......##.......
-- ......####......
-- .....######.....
-- .......##.......
-- .......##.......
```

**Read and write JBIG2.** It keeps scans of text in much less than a fax does, for a letter that a page has often is stored once. `Jbig2.readPages` reads a file with all of its pages, and `Jbig2.Encode` has a function for each kind of part.

```lean
import Pdf.Jbig2.Write

open Pdf.Jbig2

/-- Two letters, 1 for black. -/
def letters : List Bitmap := [
  ⟨3, 3, ⟨#[1, 0, 1, 1, 1, 1, 1, 0, 1]⟩⟩,
  ⟨1, 3, ⟨#[1, 0, 1]⟩⟩]

/-- What the page is: 12 by 3 dots, white at first. -/
def about : PageInfo :=
  { width := 12, height := some 3, resolution := (0, 0), isLossless := true, hasRefinements := false, needsBuffers := false
    pixel := 0, operator := .or, isOverridden := false, stripe := none }

/-- The first letter, the second one, and both again, each two dots behind the last dot of the one before it. -/
def line : List Encode.Instance := [0, 1, 0, 1].mapIdx fun i symbol => { distance := if i = 0 then 0 else 2, symbol }

/-- A file: the page, a dictionary with the letters, the line, and the end of the page. -/
def file : ByteArray :=
  let everywhere : Info := { width := 12, height := 3, x := 0, y := 0, operator := .or }
  Encode.file 1 <| Encode.segment 0 48 1 [] (Encode.page about) ++
    Encode.segment 1 0 1 [] (Encode.symbolSegment letters {}) ++
    Encode.segment 2 6 1 [1] (Encode.textSegment everywhere { count := 4, symbolBits := 1 } letters.toArray [(0, line)]) ++
    Encode.segment 3 49 1 [] []

/-- The rows of the only page, with `#` for black. -/
def shown (file : ByteArray) : List String := match readPages file with
  | .ok ([(1, .ok { picture, .. })], []) => (List.range picture.height).map fun (y : Nat) =>
    .ofList ((List.range picture.width).map fun (x : Nat) => if picture.pixelAt x y = 1 then '#' else '.')
  | _ => ["no page"]

#eval IO.print (String.join ((shown file).map (· ++ "\n")))
-- #.#.#.#.#.#.
-- ###...###...
-- #.#.#.#.#.#.
```

**What the standard lists.** `Pdf.Gen` has a list for each of 127 other tables: the operators with their operands, the flags with their bits, the characters with their codes in each encoding, the filters, actions and annotations, and what can be in what in the structure of a document.

```lean
import Pdf.Gen.Data.Fonts
import Pdf.Gen.Data.Interaction
import Pdf.Gen.Data.Operators
open Pdf

/-- What stands before an operator, for each of its forms. -/
def operands (name : String) : Option (List (List String)) :=
  (Gen.graphicsStateOperators.find? (·.name == name)).map (·.operands)

#eval operands "cm"
-- some [["a", "b", "c", "d", "e", "f"]]

/-- The names of the flags that an annotation has set, from its entry `F`. -/
def names (flags : Nat) : List String :=
  Gen.annotationFlags.filterMap fun flag => if flags.testBit (flag.bits.1 - 1) then flag.name else none

#eval names 6
-- ["Hidden", "Print"]

#eval (Gen.latinCharacters.find? (·.winAnsi == some 128)).map (·.name)
-- some "Euro"
```

**What the tables do not say.** A sentence of its own in a cell is no term. Each entry has the numbers of its sentences in `prose`, 3,961 in all, and so has each row of the other tables, 1,552. Where the code does what one of them asks for, a comment has its number. `cargo run -p pdf-tables -- read table 29` shows a table with them from your copy, and `read open all` those that no code names yet: today these are only of the three formats of pictures that are still to come.
