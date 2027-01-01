import Pdf.File

/-!
# JavaScript and XFA guard (ISO 32000-2, 12.6.4.14, 12.6.4.17, tables 151 and 165, and Annex K)

`File.hasJavaScript?` and `File.hasXfa?` detect documents carrying JavaScript or an XFA form so opening a document can stop as
`unsupported` unless the viewer handles them (spec 070 FR16). Every recursive search returns `Except Stop _` and ends with
`.error (.limit ...)` when its fuel runs out while work remains, and the set of visited action references is threaded across all entry
points so shared `Next` chains are traversed at most once.
-/

namespace Pdf.File

/-- A set of indirect object identifiers. -/
private abbrev Refs := Std.TreeSet (Nat × Nat) (compareLex (compareOn Prod.fst) (compareOn Prod.snd))

/-- Whether an action dictionary is a JavaScript action (12.6.4.17) or a rendition action carrying `JS` (12.6.4.14). -/
private def isJavaScriptAction (place : Place) (entries : Dictionary) : Bool :=
  match (place.find? entries "S").map place.follow with
  | some (.name "JavaScript") => true
  | some (.name "Rendition") => (place.find? entries "JS").isSome
  | _ => false

/-- Whether any of these action objects, or an action chained through `Next`, is a JavaScript action (12.6.4.17, 12.6.4.14).
Threads `seen` so shared chains across annotations, fields, and outline items are visited at most once.
Ends with `.error (.limit ...)` if `fuel` runs out while actions remain. -/
private def hasJavaScriptAction (place : Place) : (fuel : Nat) → Refs → List Object → Except Stop (Bool × Refs)
  | _, seen, [] => .ok (false, seen)
  | 0, _, _ :: _ => .error (.limit "actions one after the other")
  | fuel + 1, seen, object :: rest =>
    let identifier := place.identifier? object
    if identifier.any seen.contains then hasJavaScriptAction place fuel seen rest
    else
      let seen := identifier.elim seen seen.insert
      match place.follow object with
      | .dictionary entries =>
        if isJavaScriptAction place entries then .ok (true, seen)
        else
          let next := match place.find? entries "Next" with
            | none => []
            | some item => match place.follow item with
              | .array items => items
              | _ => [item]
          hasJavaScriptAction place fuel seen (next ++ rest)
      | _ => hasJavaScriptAction place fuel seen rest

/-- Whether a dictionary has a JavaScript action in its `AA` entry, or in `A` as well when `withA` is true.
Threads `seen` across calls. -/
private def hasJavaScriptInEntries (place : Place) (fuel : Nat) (seen : Refs) (entries : Dictionary) (withA : Bool := false) :
    Except Stop (Bool × Refs) :=
  let a := if withA then (place.find? entries "A").toList else []
  let aa := match (place.find? entries "AA").map place.follow with
    | some (.dictionary own) => own.map (·.2)
    | _ => []
  let actions := a ++ aa
  if actions.isEmpty then .ok (false, seen) else hasJavaScriptAction place fuel seen actions

/-- Whether the catalog has a non-empty `JavaScript` name tree under `Names` (table 32, 12.6.4.17). -/
private def hasJavaScriptNameTree (place : Place) (catalog : Dictionary) : Bool :=
  match (place.find? catalog "Names").map place.follow with
  | some (.dictionary names) =>
    match (place.find? names "JavaScript").map place.follow with
    | some (.dictionary root) =>
      let hasNonEmpty (key : String) := match (place.find? root key).map place.follow with
        | some (.array items) => !items.isEmpty
        | _ => false
      hasNonEmpty "Names" || hasNonEmpty "Kids"
    | _ => false
  | _ => false

/-- Whether any outline item under `Outlines` has a JavaScript action in its `A` entry (table 151).
Ends with `.error (.limit ...)` if `fuel` runs out while outline items remain. -/
private def hasJavaScriptInOutlines (place : Place) (actionFuel : Nat) :
    (fuel : Nat) → Refs → Refs → List Object → Except Stop (Bool × Refs)
  | _, _, actionSeen, [] => .ok (false, actionSeen)
  | 0, _, _, _ :: _ => .error (.limit "outline items in a document")
  | fuel + 1, seen, actionSeen, object :: rest =>
    let identifier := place.identifier? object
    if identifier.any seen.contains then hasJavaScriptInOutlines place actionFuel fuel seen actionSeen rest
    else
      let seen := identifier.elim seen seen.insert
      match place.follow object with
      | .dictionary entries => do
        let (found, actionSeen) ← match place.find? entries "A" with
          | some action => hasJavaScriptAction place actionFuel actionSeen [action]
          | none => pure (false, actionSeen)
        if found then return (true, actionSeen)
        let children := (place.find? entries "First").toList ++ (place.find? entries "Next").toList
        hasJavaScriptInOutlines place actionFuel fuel seen actionSeen (children ++ rest)
      | _ => hasJavaScriptInOutlines place actionFuel fuel seen actionSeen rest

/-- Whether an action of a navigation node (`NA` and `PA`, table 165) that `Next` or `Prev` leads to is a JavaScript action. A page's `PresSteps`
has the first of them (12.4.4.2).
Ends with `.error (.limit ...)` if `fuel` runs out while nodes remain. -/
private def hasJavaScriptInNodes (place : Place) (actionFuel : Nat) :
    (fuel : Nat) → Refs → Refs → List Object → Except Stop (Bool × Refs)
  | _, _, actionSeen, [] => .ok (false, actionSeen)
  | 0, _, _, _ :: _ => .error (.limit "navigation nodes of a page")
  | fuel + 1, seen, actionSeen, object :: rest =>
    let identifier := place.identifier? object
    if identifier.any seen.contains then hasJavaScriptInNodes place actionFuel fuel seen actionSeen rest
    else
      let seen := identifier.elim seen seen.insert
      match place.follow object with
      | .dictionary entries => do
        let actions := (place.find? entries "NA").toList ++ (place.find? entries "PA").toList
        let (found, actionSeen) ← hasJavaScriptAction place actionFuel actionSeen actions
        if found then return (true, actionSeen)
        let others := (place.find? entries "Next").toList ++ (place.find? entries "Prev").toList
        hasJavaScriptInNodes place actionFuel fuel seen actionSeen (others ++ rest)
      | _ => hasJavaScriptInNodes place actionFuel fuel seen actionSeen rest

/-- Whether any node of a page tree has JavaScript in its `AA`, in its navigation nodes (`PresSteps`), or in `A` or `AA` of any of its `Annots`.
Ends with `.error (.limit ...)` if `fuel` runs out while page nodes remain. -/
private def hasJavaScriptInPages (place : Place) (actionFuel : Nat) :
    (fuel : Nat) → Refs → Refs → List Object → Except Stop (Bool × Refs)
  | _, _, actionSeen, [] => .ok (false, actionSeen)
  | 0, _, _, _ :: _ => .error (.limit "pages in a document")
  | fuel + 1, seen, actionSeen, object :: rest =>
    let identifier := place.identifier? object
    if identifier.any seen.contains then hasJavaScriptInPages place actionFuel fuel seen actionSeen rest
    else
      let seen := identifier.elim seen seen.insert
      match place.follow object with
      | .dictionary entries => do
        let (inPage, actionSeen) ← hasJavaScriptInEntries place actionFuel actionSeen entries
        if inPage then return (true, actionSeen)
        let (inNodes, actionSeen) ← hasJavaScriptInNodes place actionFuel actionFuel {} actionSeen (place.find? entries "PresSteps").toList
        if inNodes then return (true, actionSeen)
        let (inAnnots, actionSeen) ←
          match (place.find? entries "Annots").map place.follow with
          | some (.array items) =>
            items.foldlM (init := (false, actionSeen)) fun (found, actionSeen) item => do
              if found then return (true, actionSeen)
              match place.follow item with
              | .dictionary annot => hasJavaScriptInEntries place actionFuel actionSeen annot true
              | _ => pure (false, actionSeen)
          | _ => pure (false, actionSeen)
        if inAnnots then return (true, actionSeen)
        let kids := match (place.find? entries "Kids").map place.follow with
          | some (.array items) => items
          | _ => []
        hasJavaScriptInPages place actionFuel fuel seen actionSeen (kids ++ rest)
      | _ => hasJavaScriptInPages place actionFuel fuel seen actionSeen rest

/-- Whether any field (or nested kid field or widget) has JavaScript in its `A` or `AA` entry.
Ends with `.error (.limit ...)` if `fuel` runs out while fields remain. -/
private def hasJavaScriptInFields (place : Place) (actionFuel : Nat) :
    (fuel : Nat) → Refs → Refs → List Object → Except Stop (Bool × Refs)
  | _, _, actionSeen, [] => .ok (false, actionSeen)
  | 0, _, _, _ :: _ => .error (.limit "fields in a document")
  | fuel + 1, seen, actionSeen, object :: rest =>
    let identifier := place.identifier? object
    if identifier.any seen.contains then hasJavaScriptInFields place actionFuel fuel seen actionSeen rest
    else
      let seen := identifier.elim seen seen.insert
      match place.follow object with
      | .dictionary entries => do
        let (inField, actionSeen) ← hasJavaScriptInEntries place actionFuel actionSeen entries true
        if inField then return (true, actionSeen)
        let kids := match (place.find? entries "Kids").map place.follow with
          | some (.array items) => items
          | _ => []
        hasJavaScriptInFields place actionFuel fuel seen actionSeen (kids ++ rest)
      | _ => hasJavaScriptInFields place actionFuel fuel seen actionSeen rest

/-- Whether the document carries an XFA form (`AcroForm` `XFA`, table 224, 0xe18443e1, and Annex K; spec 070 FR16). What is in it nobody reads here. -/
def hasXfa? (file : File) : Bool :=
  let place := file.place
  let catalog := ((place.find? file.trailer "Root").map fun root => (place.follow root).entries).getD []
  match (place.find? catalog "AcroForm").map place.follow with
  | some (.dictionary form) => (place.find? form "XFA").isSome
  | _ => false

/-- Whether the document carries JavaScript in its catalog (`OpenAction`, `AA`, `Names/JavaScript`), outlines (`A`), pages with their navigation
nodes and annotations (`AA`; `NA`, `PA`; `A`, `AA`), or form fields (`A`, `AA`), including rendition actions with `JS` (spec 070 FR16).
Ends with `.error (.limit ...)` if any recursive search runs out of fuel before finishing. -/
def hasJavaScript? (file : File) (limits : Limits := {}) : Except Stop Bool := do
  let place := file.place
  let catalog := ((place.find? file.trailer "Root").map fun root => (place.follow root).entries).getD []
  let fuel := max limits.depth (4 * place.objects.size + 16)
  let actionSeen : Refs := {}
  let (openAction, actionSeen) ← match place.find? catalog "OpenAction" with
    | some action => hasJavaScriptAction place fuel actionSeen [action]
    | none => pure (false, actionSeen)
  if openAction then return true
  let (catAA, actionSeen) ← hasJavaScriptInEntries place fuel actionSeen catalog
  if catAA then return true
  if hasJavaScriptNameTree place catalog then return true
  let (outlinesJS, actionSeen) ← match place.find? catalog "Outlines" with
    | some outlines => hasJavaScriptInOutlines place fuel fuel {} actionSeen [outlines]
    | none => pure (false, actionSeen)
  if outlinesJS then return true
  let (pagesJS, actionSeen) ← match place.find? catalog "Pages" with
    | some root => hasJavaScriptInPages place fuel fuel {} actionSeen [root]
    | none => pure (false, actionSeen)
  if pagesJS then return true
  match (place.find? catalog "AcroForm").map place.follow with
  | some (.dictionary form) =>
    let fields := match (place.find? form "Fields").map place.follow with
      | some (.array items) => items
      | _ => []
    let (fieldsJS, _) ← hasJavaScriptInFields place fuel fuel {} actionSeen fields
    return fieldsJS
  | _ => return false

/-- Whether the document carries JavaScript or an XFA form (spec 070 FR16).
Ends with `.error (.limit ...)` if any recursive search runs out of fuel before finishing. -/
def unsupported? (file : File) (limits : Limits := {}) : Except Stop (Option String) := do
  if ← file.hasJavaScript? limits then return some "JavaScript (12.6.4.17)"
  if file.hasXfa? then return some "XFA (Annex K)"
  return none

end Pdf.File
