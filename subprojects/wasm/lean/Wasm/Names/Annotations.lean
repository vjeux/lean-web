import Wasm.Metadata
import Wasm.Names.Text

/-!
# The annotations of a text

Beside names, a text can have custom sections, `(@custom "…" (after data) "…")`, and hints for its branches, `(@metadata.code.branch_hint "\01")`. `written` reads all of them, and `Written.fit` says whether they fit the module
of the text. The module is what it is without them (spec 016 FR17).
-/

namespace Wasm.Annotations

open Wasm.Text
open Extended (NameSection Problem Declared isNote unnotedAll)

/-- A hint for the branch that is this instruction of this function. The instructions are counted from 0, in the order of `Limit.instrsOfEach`. -/
structure Hint where
  function : Nat
  instruction : Nat
  hint : BranchHint
deriving DecidableEq, Repr

/-- What the annotations of a text say. -/
structure Annotations where
  /-- What `@name` gives. -/
  names : NameSection
  /-- The custom sections, as they come. -/
  sections : List CustomSection
  /-- What those of them say that are name sections. -/
  given : List NameSection
  hints : List Hint

/-- Why annotations are wrong. -/
inductive Refused where
  /-- One with this id is none, or stands where it cannot. -/
  | annotation (id : String) (e : Fault)
  /-- The contents of a custom section with names. -/
  | names (why : Problem) (contents : ByteArray)
  /-- The hint from there on is for an instruction that is no branch with a condition, or for none. -/
  | target (source : List Char)

/-- An annotation with this id: where it begins, and what is in it. -/
def withId? (id : String) : Node → Option (List Char × List Node)
  | .list source (.atom ⟨_, .annotation own, _⟩ :: inside) => if own = id.toList then some (source, inside) else none
  | _ => none

mutual
/-- The first annotation with this id, however deep. -/
def first? (id : String) (n : Node) : Option (List Char) := match n with
  | .atom _ => none
  | .list source nodes => if (withId? id (.list source nodes)).isSome then some source else firstOf? id nodes
def firstOf? (id : String) (nodes : List Node) : Option (List Char) := match nodes with
  | [] => none
  | n :: ns => (first? id n).or (firstOf? id ns)
end

/-- What is in the module behind its name, and the annotations that stand outside of it. -/
def fieldsOf (nodes : List Node) : List Node × List Node := match unnotedAll nodes, nodes.find? (!isNote ·) with
  | [.list _ (.atom ⟨"module", .word, _⟩ :: _)], some (.list _ (_ :: inside)) => ((id? inside).2, nodes.filter isNote)
  | _, _ => (nodes, [])

/-! ## Custom sections -/

/-- `Tsec`, by its words. -/
def sec? : String → Option Sec
  | "type" => some .type | "import" => some .import_ | "func" => some .func | "table" => some .table | "memory" => some .memory | "global" => some .global_ | "export" => some .export_
  | "start" => some .start | "elem" => some .elem | "code" => some .code | "data" => some .data | "datacount" => some .datacount
  | _ => none

/-- spec 016 FR17: these are the words of the document. -/
theorem sec?_iff {t : String} {s : Sec} : sec? t = some s ↔ Spec.Tsec t s := by
  constructor
  · intro h
    unfold sec? at h
    split at h <;> cases h <;> constructor
  · rintro ⟨⟩ <;> rfl

/-- `Tcustomplace?` and what stands behind it: "When the placement directive is omitted, it defaults to `(after last)`." -/
def placement : List Node → Except Fault (Placement × List Node)
  | .list source (.atom ⟨side, .word, _⟩ :: inside) :: rest =>
    let section_ (f : Sec → Placement) : Except Fault (Placement × List Node) := match inside with
      | [.atom ⟨word, .word, _⟩] => match sec? word with
        | some s => .ok (f s, rest)
        | none => .error ⟨.sectionKind, source⟩
      | _ => .error ⟨.sectionKind, source⟩
    match side, inside with
    | "before", [.atom ⟨"first", .word, _⟩] => .ok (.beforeFirst, rest)
    | "after", [.atom ⟨"last", .word, _⟩] => .ok (.afterLast, rest)
    | "before", _ => section_ .before
    | "after", _ => section_ .after
    | _, _ => .error ⟨.placement, source⟩
  | .list source _ :: _ => .error ⟨.placement, source⟩
  | nodes => .ok (.afterLast, nodes)

/-- `Tdatastring` to the end of an annotation. -/
def dataOf : List Node → Except Fault (List Byte)
  | [] => .ok []
  | .atom ⟨_, .string bytes, _⟩ :: rest => do pure (bytes ++ (← dataOf rest))
  | .atom t :: _ => .error ⟨.unexpectedToken t.text, t.source⟩
  | .list source _ :: _ => .error ⟨.unexpectedToken "(", source⟩

/-- `Tcustomannot`, behind its id. -/
def customSection (source : List Char) : List Node → Except Fault CustomSection
  | .atom ⟨_, .string bytes, s⟩ :: rest => match nameOf bytes with
    | none => .error ⟨.utf8, s⟩
    | some nm => do
      let (p, rest) ← placement rest
      pure ⟨nm, p, ← dataOf rest⟩
  | _ => .error ⟨.sectionNameExpected, source⟩

/-- The custom sections of a module: "They must occur anywhere after the `module` keyword, or if present, after the following module identifier. They must not be nested into other constructs." -/
def customSections (nodes : List Node) : Except Fault (List CustomSection) := do
  let (fields, outside) := fieldsOf nodes
  -- An identifier is still among them where an annotation stands in front of it.
  let isId : Node → Bool | .atom ⟨_, .id _, _⟩ => true | _ => false
  let early := if fields.any isId then fields.takeWhile (!isId ·) else []
  if let some source := firstOf? "custom" (outside ++ early) then throw ⟨.misplacedCustom, source⟩
  let all ← fields.mapM fun n => match withId? "custom" n with
    | some (source, inside) => some <$> customSection source inside
    | none => match first? "custom" n with
      | some source => .error ⟨.misplacedCustom, source⟩
      | none => .ok none
  pure (all.filterMap id)

/-- The known sections of a module's binary encoding that has no empty one, and says how many data segments there are only where a function needs to know. -/
def knownSections (m : Module) : List Sec := allSections.filter fun
  | .type => !m.types.isEmpty | .import_ => !m.imports.isEmpty | .func | .code => !m.funcs.isEmpty | .table => !m.tables.isEmpty | .memory => !m.mems.isEmpty | .tag => !m.tags.isEmpty
  | .global_ => !m.globals.isEmpty | .export_ => !m.exports.isEmpty | .start => m.start?.isSome | .elem => !m.elems.isEmpty | .data => !m.datas.isEmpty
  | .datacount => !((Spec.dataidx_funcs m.funcs).getD []).isEmpty

/-- All sections of a module with its annotations, in their order. -/
def Annotations.order (a : Annotations) (m : Module) : List (Piece NameSection) := placed (knownSections m) a.sections (if a.names = {} then none else some a.names)

/-- The custom sections whose annotations place them beside a section that the module does not have. That one "must exist and be non-empty", and the document's own example has two of these (`wasm-words-beside-rules`). -/
def Annotations.beside (a : Annotations) (m : Module) : List CustomSection :=
  let there := knownSections m
  a.sections.filter fun c => match c.placement with
    | .before s | .after s => !there.contains s
    | _ => false

/-- spec 016 FR17: and these are all that may not stand where they do. -/
theorem beside_iff {a : Annotations} {m : Module} {c : CustomSection} : c ∈ a.beside m ↔ c ∈ a.sections ∧ ¬c.placement.MayStand (knownSections m) := by
  unfold Annotations.beside Placement.MayStand
  rw [List.mem_filter]
  cases c.placement <;> simp

/-- The contents of a custom section with these bytes that has names: that name comes first. -/
def nameContents (data : List Byte) : ByteArray := ⟨(0x04 :: "name".toUTF8.data.toList ++ data).toArray⟩

end Wasm.Annotations
