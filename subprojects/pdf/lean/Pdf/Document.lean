import Pdf.File
import Pdf.TextString
import Pdf.Tree

/-!
# A document (ISO 32000-2, 7.7 and 7.9.5)

The catalog leads to everything else of a document. Its pages are the ends of a tree, in the order of that (`Pdf.Tree`).
-/

namespace Pdf

/-- Four numbers of a file as a rectangle: two of its corners across from each other, whichever they are (7.9.5, 0x5b0be79f). -/
structure Rectangle where
  left : Rat
  bottom : Rat
  right : Rat
  top : Rat
deriving Repr, DecidableEq

def Place.rectangle? (place : Place) (object : Object) : Option Rectangle := do
  let .array items := place.follow object | none
  let [a, b, c, d] ← items.mapM fun item => (place.follow item).number? | none
  some ⟨min a c, min b d, max a c, max b d⟩

/-! ## Pages (7.7.3) -/

/-- A page, with the nodes above it, the nearest first: from these it has what it lacks itself (7.7.3.4). -/
structure Page where
  /-- The number and the generation of its object. -/
  identifier : Nat × Nat
  entries : Dictionary
  above : List Dictionary

namespace Page

/-- What is around the entries of a page. -/
def place (page : Page) (file : File) : Place := { file.place with above := some page.above }

/-- The value of an entry of a page: its own, or the one of the nearest node that has it (0x9970eeb2, 0x7d744caf), or the one that holds
without any. -/
def get (page : Page) (file : File) (entry : Entry) : Option Object := Gen.Page.get (page.place file) page.entries entry

/-- Whether a page has an attribute only from a node above it, which no page of a linearized file has (0x7d744caf). -/
def inheritsSomething (page : Page) (file : File) : Bool :=
  let place := page.place file
  Gen.Page.entries.any fun entry => (entry.own? place page.entries).isNone && (entry.find? place page.entries).isSome

end Page

namespace File

/-- The catalog (7.7.2, 0x2dd0060d). -/
def catalog (file : File) : Dictionary :=
  ((Gen.Trailer.get file.place file.trailer Gen.Trailer.Root).map Object.entries).getD []

/-- The pages of a document, from the first to the last: the ends of the tree that the catalog leads to (table 29, 0xa7455345). -/
def pages (file : File) : Except Fault (List Page) := do
  let nodes ← file.place.nodes file.place.pageKids ((file.catalog.lookup "Pages").getD .null)
  return nodes.filterMap fun node =>
    if node.isPage file.place then node.identifier.map fun identifier => { identifier, entries := node.entries, above := node.above }
    else none

/-- The pairs of one of the trees that `Names` in the catalog has (table 32), by its key there. -/
def namesOf (file : File) (key : String) : Except Fault (List (ByteArray × Object)) :=
  file.place.namesIn (((Gen.Catalog.get file.place file.catalog Gen.Catalog.Names).map Object.entries).getD []) key

end File

end Pdf
