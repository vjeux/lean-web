import Wasm.Names.Annotations
import Wasm.Names.Metadata

/-!
# Branch hints in a text

`(@metadata.code.branch_hint "\01")` is a hint for the instruction behind it. `written` has these with the names and the custom sections of a text, and `Written.fit` says what all of them say of its module (spec 016 FR17).
-/

namespace Wasm.Annotations

open Wasm.Text
open Extended (Declared isNote unnotedAll)

/-- The id of the annotations. -/
def hintId : String := "metadata.code.branch_hint"

/-- The words that begin an instruction and have no row in the table of `plain`. -/
def otherInstructions : List String := ["select", "br_table", "br_on_cast", "br_on_cast_fail", "call_indirect", "return_call_indirect", "ref.null", "ref.test", "ref.cast", "array.new_fixed",
  "i32.const", "i64.const", "f32.const", "f64.const", "v128.const", "i8x16.shuffle"]

/-- `BeginsInstr` -/
def beginsInstr (t : Token) : Bool := (match t.kind with | .word => true | _ => false) && (isBlockWord t.text || rowOf.contains t.text || otherInstructions.contains t.text)

/-- `Tcodemetadataannot(Bbranchhint)`, behind its id: a string with the one byte of the payload. -/
def hintIn (source : List Char) : List Node → Except Fault BranchHint
  | [.atom ⟨_, .string bytes, s⟩] => match bytes with
    | [0x00] => .ok .unlikely
    | [0x01] => .ok .likely
    | _ => .error ⟨.hintPayload, s⟩
  | _ => .error ⟨.hintPayload, source⟩

/-- A hint in a text, from its bracket on. -/
abbrev Waiting := Option (List Char × BranchHint)

mutual
/-- The instructions of a node in the order in which they run, each with the hint in front of it. A hint is "considered attached to the first instruction that follows", as the text is written, where an `if` stands in front of its
condition: `waiting` is one that has no instruction yet. -/
def hinted (waiting : Waiting) (n : Node) : Except Refused (Waiting × List Waiting) := match n with
  | .atom t => if beginsInstr t then .ok (none, [waiting]) else .ok (waiting, [])
  | .list source nodes => match withId? hintId (.list source nodes) with
    | some (source, inside) => match waiting, hintIn source inside with
      | some _, _ => .error (.annotation hintId ⟨.severalHints, source⟩)
      | none, .error e => .error (.annotation hintId e)
      | none, .ok h => .ok (some (source, h), [])
    | none => if isNote (.list source nodes) then .ok (waiting, []) else match nodes with
      | [] => .ok (waiting, [])
      | first :: rest => do
        let word := match first with
          | .atom t => if beginsInstr t then t.text else ""
          | .list _ _ => ""
        if word.isEmpty then do
          let (left, before, behind) ← hintedAll waiting (first :: rest)
          pure (left, before ++ behind)
        else do
          let (left, before, behind) ← hintedAll none rest
          pure (left, if word = "if" then before ++ waiting :: behind else if isBlockWord word then waiting :: (before ++ behind) else before ++ behind ++ [waiting])
/-- The same of several nodes: those in front of the first `(then …)`, and those from there on. -/
def hintedAll (waiting : Waiting) (nodes : List Node) : Except Refused (Waiting × List Waiting × List Waiting) := match nodes with
  | [] => .ok (waiting, [], [])
  | n :: ns => do
    let (left, is) ← hinted waiting n
    let (left, before, behind) ← hintedAll left ns
    pure (if (group? "then" [n]).isSome then (left, [], is ++ before ++ behind) else (left, is ++ before, behind))
end

/-- For each function that a text defines its instructions with their hints. None stands outside of a function. -/
def hintsIn (nodes : List Node) : Except Refused (List (List Waiting)) := do
  let (fields, outside) := fieldsOf nodes
  let isDefined (n : Node) : Bool := match group? "func" [n] with
    | some (inside, _) => inside.all fun n => (group? "import" [n]).isNone
    | none => false
  if let some source := firstOf? hintId (outside ++ fields.filter (!isDefined ·)) then throw (.annotation hintId ⟨.hintOutside, source⟩)
  (fields.filter isDefined).mapM fun n => do match ← hinted none n with
    | (none, is) => pure is
    | (some (source, _), _) => throw (.target source)

/-! ## All annotations -/

/-- What the annotations of a text say, before anybody asks whether it fits the module. -/
structure Written where
  name : Option Name
  declared : Declared
  sections : List CustomSection
  hints : List (List Waiting)

/-- The annotations among the nodes of a text. -/
def written (nodes : List Node) : Except Refused Written := do
  let (name, declared) ← (Extended.declaredIn nodes).mapError (.annotation "name")
  pure ⟨name, declared, ← (customSections nodes).mapError (.annotation "custom"), ← hintsIn nodes⟩

/-- What annotations say of the module `m` of their text. A hint "can only be attached to `br_if` and `if` instructions". -/
def Written.fit (w : Written) (m : Module) : Except Refused Annotations := do
  let given ← (w.sections.filter fun c => c.name = "name".toList).mapM fun c => let contents := nameContents c.data; (Extended.ofContents m contents).mapError (.names · contents)
  let imported := (m.imports.filter fun i => match i.externtype with | .FUNC _ => true | _ => false).length
  let hints ← ((w.hints.zip m.funcs).zipIdx imported).mapM fun ((own, f), x) => do
    let is := (Limit.instrsOfEach f.expr).toArray
    own.zipIdx.filterMapM fun (waiting, n) => match waiting with
      | none => pure none
      | some (source, h) => if (is[n]?.map fun i => decide (BranchHint.MayStandAt i)).getD false then pure (some ⟨x, n, h⟩) else throw (.target source)
  pure ⟨w.declared.section_ m w.name, w.sections, given, hints.flatten⟩

/-- A module in the text format, or what is wrong with it, and what its annotations say. -/
def ofText (source : List Char) (f : Features := {}) : Except Fault (Module × Except Refused Annotations) := do
  let nodes ← nodesOf source (keep := true)
  let (_, m) ← moduleOfNodes (unnotedAll nodes) f
  pure (m, do (← written nodes).fit m)

end Wasm.Annotations
