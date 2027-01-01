import Wasm.Limits.Modules
import Wasm.Metadata
import Wasm.Names.Binary

/-!
# Branch hints in the bytes of a module

The custom section `metadata.code.branch_hint` has a hint for some branches: which function, at which byte of its declaration, and whether the branch is likely to be taken. `ofBytes` reads it, and `likelihoods`
says for each branch of a module what is known of it. A module with a section that is wrong is the module that it is without it (spec 016 FR17).
-/

namespace Wasm.Metadata

open Wasm.Binary (Bu32 Bname Bfuncidx Blist sized)

variable {α : Type}

/-! ## Reading them -/

/-- `Bbranchhint` -/
def hint : Reading BranchHint := .byFirst (G := Spec.Bbranchhint) [.byte 0x00 _ (.unlikely .mk), .byte 0x01 _ (.likely .mk)] (fun _ => .hintPayload) (by
    intro bs v g
    cases g with
    | unlikely g | likely g => cases g; exact Complete.intro rfl Reading.pure_intro)

/-- `Bcodemetadataitem`, with the reader of a format's payload. -/
def item (f : MetadataFormat α) (payload : Reading α) (same : ∀ bs v, payload.derives bs v ↔ f.payload bs v) : Reading (CodeMetadataItem α) :=
  (Reading.map2 (fun off data => ⟨off, data⟩) Bu32 (sized payload)).of (Spec.Bcodemetadataitem f) fun bs v => by
    constructor
    · rintro ⟨off, data, bs_1, _, rfl, g_1, ⟨size, bs_2, bs_3, rfl, g_2, g_3, long⟩, rfl⟩
      rw [← List.append_assoc]; exact .mk g_1 g_2 ((same _ _).mp g_3) long.symm
    · rintro @⟨bs, bs_1, bs_2, off, size, data, g_1, g_2, g_3, long⟩
      rw [List.append_assoc]; exact ⟨off, data, bs, _, rfl, g_1, ⟨size, bs_1, bs_2, rfl, g_2, (same _ _).mpr g_3, long.symm⟩, rfl⟩

/-- `Bcodemetadatafunc` -/
def function (f : MetadataFormat α) (payload : Reading α) (same : ∀ bs v, payload.derives bs v ↔ f.payload bs v) : Reading (CodeMetadataFunc α) :=
  (Reading.map2 (fun x items => ⟨x, items⟩) Bfuncidx (Blist (item f payload same))).of (Spec.Bcodemetadatafunc f) fun _ _ =>
    ⟨by rintro ⟨_, _, _, _, rfl, g_1, g_2, rfl⟩; exact .mk g_1 g_2, by rintro ⟨g_1, g_2⟩; exact ⟨_, _, _, _, rfl, g_1, g_2, rfl⟩⟩

instance (fs : List (CodeMetadataFunc α)) : Decidable (MetadataOrdered fs) := inferInstanceAs (Decidable (_ ∧ _))

/-- `Bcodemetadata` -/
def metadata (f : MetadataFormat α) (payload : Reading α) (same : ∀ bs v, payload.derives bs v ↔ f.payload bs v) : Reading (List (CodeMetadataFunc α)) :=
  (Reading.bind (Bname.check (fun nm => if nm = f.sectionName then some () else none) .hintSection) fun _ =>
    (Blist (function f payload same)).check (fun fs => if MetadataOrdered fs then some fs else none) .hintOrder).of (Spec.Bcodemetadata f) fun bs v => by
    constructor
    · rintro ⟨_, bs_1, bs_2, rfl, ⟨nm, g, e⟩, ⟨fs, g', e'⟩⟩
      dsimp only at e e'
      split at e
      · next here =>
        split at e'
        · next ordered => cases e'; exact .mk (here ▸ g) g' ordered
        · cases e'
      · cases e
    · rintro @⟨bs, bs_1, fs, g, g', ordered⟩
      exact ⟨(), bs, bs_1, rfl, ⟨_, g, ite_eq_left rfl⟩, ⟨_, g', ite_eq_left ordered⟩⟩

/-- The contents of the section with a module's branch hints. -/
def hints : Reading (List (CodeMetadataFunc BranchHint)) := metadata branchHints hint fun _ _ => .rfl

/-- spec 016 FR2, FR17: **branch hints are read exactly where the grammar derives them** from the contents of their section. -/
theorem hints_iff {a : ByteArray} {fs : List (CodeMetadataFunc BranchHint)} : hints.read a 0 = .ok fs a.size ↔ Spec.Bcodemetadata branchHints a.data.toList fs := Reads.whole (hints.reads a.size)

/-! ## The places of instructions -/

open Limit (behind behindList)

/-- The instructions from a place on, each with its place, and where they end: none begins with a byte that ends others. -/
def row (a : ByteArray) : (fuel : Nat) → Nat → List (Nat × Instr) × Nat
  | 0, i => ([], i)
  | n + 1, i => match Binary.instr (a.size - i) a i with
    | .ok j k => let (js, last) := row a n k; ((i, j) :: js, last)
    | .fail _ _ => ([], i)

/-- Those in the clauses of a legacy `try`, where the first clause begins at this place. -/
def clauses (a : ByteArray) : (fuel : Nat) → Nat → List (Nat × Instr)
  | 0, _ => []
  | n + 1, i =>
    let inside (k : Nat) := let (js, last) := row a a.size k; js ++ clauses a n last
    match a[i]? with
    | some 0x07 => ((behind Bu32 a (i + 1)).map inside).getD []
    | some 0x19 => inside (i + 1)
    | _ => []

/-- What stands right in an instruction that begins at this place (`InBlock`). -/
def children (a : ByteArray) (i : Nat) (j : Instr) : List (Nat × Instr) :=
  let type := behind Binary.Bblocktype a (i + 1)
  let inside (first : Option Nat) (others : Nat → List (Nat × Instr)) := match first with
    | some k => let (js, last) := row a a.size k; js ++ others last
    | none => []
  match j with
  | .BLOCK _ _ | .LOOP _ _ | .TRY_DELEGATE _ _ _ => inside type fun _ => []
  | .IF_ELSE _ _ _ => inside type fun last => if a[last]? = some 0x05 then (row a a.size (last + 1)).1 else []
  | .TRY_TABLE _ _ _ => inside (type.bind (behindList Binary.Bcatch a)) fun _ => []
  | .TRY _ _ cs => inside type (clauses a cs.length)
  | _ => []

/-- An instruction and all in its blocks, in the order of their bytes (`InstrAt`). -/
def below (a : ByteArray) : (fuel : Nat) → Nat × Instr → List (Nat × Instr)
  | 0, x => [x]
  | n + 1, (i, j) => (i, j) :: (children a i j).flatMap (below a n)

/-- All instructions in the declaration of a function, whose bytes begin with the locals, each with its offset (`CodeAt`). -/
def instructionsOf (a : ByteArray) : List (Nat × Instr) := match behindList Binary.Bgroup a 0 with
  | some k => (row a a.size k).1.flatMap (below a a.size)
  | none => []

/-! ## The hints of a module -/

/-- The declarations of a module's functions: the bytes from their locals on, to which the offsets of hints are relative. -/
def declarations (bytes : ByteArray) : List ByteArray := (Limit.codesOf bytes).map fun (i, j) => bytes.extract i j

instance : DecidablePred BranchHint.MayStandAt := fun i => by unfold BranchHint.MayStandAt; split <;> infer_instance

/-- The branches that can have a hint: the index of a function, of which the first `imported` have no code, and the offset in it. -/
def branchesOf (imported : Nat) (bytes : ByteArray) : List (FuncIdx × U32) := ((declarations bytes).zipIdx imported).flatMap fun (a, x) =>
  (instructionsOf a).filterMap fun (i, j) => if BranchHint.MayStandAt j then some (BitVec.ofNat 32 x, BitVec.ofNat 32 i) else none

/-- What is wrong with a section of branch hints. A module with one that is wrong is still that module. -/
inductive Problem where
  /-- Its bytes are none, from this place of its contents on. -/
  | malformed (why : Malformed) (place : Nat)
  /-- There is no branch at this offset of the function. -/
  | noBranch (x : FuncIdx) (offset : U32)
deriving DecidableEq, Repr

/-- The hints in the contents of a section with their name, for a module with these branches (`BranchHintsOk`). -/
def ofContents (branches : List (FuncIdx × U32)) (contents : ByteArray) : Except Problem (List (CodeMetadataFunc BranchHint)) := match hints.read contents 0 with
  | .fail why place => .error (.malformed why place)
  | .ok fs _ => match (fs.flatMap fun f => f.items.map fun i => (f.function, i.offset)).find? fun at_ => !branches.contains at_ with
    | some (x, offset) => .error (.noBranch x offset)
    | none => .ok fs

/-- Every section of branch hints in the bytes of a module: "All branch hints for a module are contained in a single code metadata section", and nobody has to refuse one that has more. -/
def ofBytes (m : Module) (bytes : ByteArray) : List (Except Problem (List (CodeMetadataFunc BranchHint))) :=
  let imported := (m.imports.filter fun i => match i.externtype with | .FUNC _ => true | _ => false).length
  (Limit.sectionsOf bytes bytes.size 8).filterMap fun (id, i, j) =>
    let contents := bytes.extract i j
    if id = 0 then match Binary.name contents 0 with
      | .ok nm _ => if nm = branchHints.sectionName then some (ofContents (branchesOf imported bytes) contents) else none
      | .fail _ _ => none
    else none

/-- What is known of each branch in the bytes of a module: whether it is likely to be taken, or nothing. -/
def likelihoods (m : Module) (bytes : ByteArray) : Except Problem (List ((FuncIdx × U32) × Option BranchHint)) := do
  let fs ← (ofBytes m bytes).head?.getD (.ok [])
  let imported := (m.imports.filter fun i => match i.externtype with | .FUNC _ => true | _ => false).length
  pure ((branchesOf imported bytes).map fun (x, offset) => ((x, offset), hintAt fs x offset))

end Wasm.Metadata
