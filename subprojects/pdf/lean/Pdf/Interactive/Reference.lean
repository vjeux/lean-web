import Pdf.Interactive.Document
import Pdf.Interchange.Metadata

/-!
# Pages of other documents (ISO 32000-2, 8.10.4)

A form can stand for a page of another file. Who has that file paints its page there, and everybody else paints the form
(`Machine.paintForm`).
-/

namespace Pdf

open Raster (Transform)

/-- What a form refers to (8.10.4.1: 0x088fa835, 0x19b7bd8c; table 95): a file, a page of it by its index or its label, and the identifier
that the file had. -/
structure PageReference where
  file : FileSpecification
  page : Nat ⊕ String
  identifier : Option (ByteArray × ByteArray) := none

namespace PageReference

/-- The `Ref` of a form (table 95: 0xaf909b0e, 0x8ee8862b, 0xbb6b2ae3, 0xac240263). -/
def of? (place : Place) (form : Dictionary) : Option PageReference := do
  let entries := (place.follow (← Gen.FormXObject.get place form Gen.FormXObject.Ref)).entries
  let get := Gen.FormReference.get place entries
  let file ← (get Gen.FormReference.F).bind place.fileSpecification?
  let page ← match get Gen.FormReference.Page with
    | some (.integer n) => if 0 ≤ n then some (.inl n.toNat) else none
    | some (.string label) => some (.inr (textOf label))
    | _ => none
  let identifier := match get Gen.FormReference.ID with
    | some (.array [first, second]) => match place.follow first, place.follow second with
      | .string first, .string second => some (first, second)
      | _, _ => none
    | _ => none
  return { file, page, identifier }

/-- What is painted in place of a form that refers to a page of another document (`Context.elsewhere`), with documents of others in that one
as deep as `depth` says. `find` has the documents that somebody can get, by the file that the form names, which can be inside of this one
(8.10.4.1, 0xf4ed75f0). One with other identifiers than the form says is another version of it, and the form stands for it.

- The page is moved and clipped as the form is (0x43e29f16), and in the group that the form has (0xf7fbf358; table 93, 0x24eafdff). For a
  form without one the group is that of the page itself (11.4.7, 0x361d0168).
- All of its annotations that have an appearance and are seen, on a screen and on paper, come with it (8.10.4.3, 0xda194815). -/
def elsewhere (find : PageReference → Option File) (reading : Page.Reading) : (depth : Nat) → Place → (form : Dictionary) → Transform
    → Clip → (budget : Nat) → Except Stop (Option (List Mark) × Nat)
  | 0, place, form, _, _, budget =>
    if ((of? place form).bind find).isSome then .error (.limit "documents in each other") else .ok (none, budget)
  | depth + 1, place, form, matrix, clip, budget => do
    let some reference := of? place form | return (none, budget)
    let some file := find reference | return (none, budget)
    if reference.identifier.isSome && file.identifiers?.isSome && reference.identifier != file.identifiers? then return (none, budget)
    let pages ← file.pages
    let index ← match reference.page with
      | .inl index => pure (some index)
      | .inr label => pure ((← file.pageLabels pages.length).findIdx? (· == label))
    let some page := index.bind (pages[·]?) | return (none, budget)
    let reading := { reading with limits := { reading.limits with operators := budget }, byHand := [],
                                  elsewhere := elsewhere find reading depth file.place }
    let (machine, context, content, left) ← page.marks file reading matrix ⟨0, 0, 0, 0⟩ (some clip)
    let (own, left) ← (page.annotations file).foldlM (init := ([], left)) fun (acc, budget) annotation => do
      let isOn ← Machine.isVisible context (context.place.find? annotation.entries "OC")
      match annotation.appearance? context.place .normal with
      | some form =>
        if annotation.isShown context.place true true isOn context.profile && annotation.isShown context.place false true isOn context.profile then
          let (drawn, left) ← Annotation.marks context machine.state {} form annotation.area budget
          return (drawn :: acc, left)
        else pure (acc, budget)
      | none => pure (acc, budget)
    let all := content ++ own.reverse.flatten
    if (Gen.FormXObject.get place form Gen.FormXObject.Group).isSome then return (some all, left)
    let group ← Machine.groupOf context context.resources (page.get file Gen.Page.Group)
    let (isIsolated, isKnockout, space) := group.getD (false, false, none)
    return (some [.group isIsolated isKnockout space all { clip }], left)

end PageReference

/-- A reading of a document for which somebody has others. -/
def Page.Reading.withDocuments (reading : Page.Reading) (file : File) (find : PageReference → Option File) : Page.Reading :=
  { reading with elsewhere := PageReference.elsewhere find reading reading.limits.depth file.place }

end Pdf
