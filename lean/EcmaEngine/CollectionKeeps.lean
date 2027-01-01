import Ecma.Machine.Addresses.Taken
import EcmaEngine.CollectionLines
import EcmaEngine.CollectionLinesAnnexB

/-!
# ES2026 keeps to what a step needs to get no further than what it has

`es2026_keeps` and `annexB_keeps` (spec 013 FR5): `Ecma.Machine.Addresses.Keeps` is computed over the lowered code.
-/

namespace EcmaEngine.CollectionKeeps

open Ecma Ecma.Machine Ecma.Machine.Addresses

/-- Whether this is the instruction that takes the garbage. -/
def isTaking : Instr → Bool
  | .act .takeGarbage [.var 3, .var 1, .var 4] => true
  | _ => false

/-- Whether an algorithm is the one that collects, as it is lowered: no syntax-directed operation, with twelve instructions, the last five of which ask for the jobs. -/
def isCollector (q : Proc) : Bool := q.node.isNone && Nat.beq q.code.size 12 && (List.range 5).all (fun i => match q.code.toList[7 + i]? with
    | some l => isAskingLine (7 + i) l.instr
    | none => false) &&
  match q.code.toList[6]? with
  | some l => isTaking l.instr
  | none => false

/-- Whether the algorithm that collects is among these definitions. -/
def haveCollector (defs : Notation.NameMap (List (AlgId × Def))) : Bool := match defIn defs collector with
  | some (.proc q) => isCollector q
  | _ => false

section
variable {P : Machine.Program} (h : haveCollector P.defs = true)
include h

theorem collector_is {q : Proc} (hq : P.def? collector = some (.proc q)) : isCollector q = true := by
  unfold haveCollector at h
  rw [show defIn P.defs collector = P.def? collector from rfl, hq] at h
  exact h

/-- The instruction that takes the garbage is number 6 of it. -/
theorem takes_at_six : ∃ p, fetch P collector 6 = some ⟨p, takes⟩ := by
  have hc := h
  unfold haveCollector at hc
  rw [show defIn P.defs collector = P.def? collector from rfl] at hc
  unfold fetch
  split at hc
  · next q hq =>
    rw [hq]
    simp only [isCollector, Bool.and_eq_true] at hc
    have h6 := hc.2
    split at h6
    · next l hl =>
      have hi : l.instr = takes := by
        unfold isTaking at h6
        split at h6
        · assumption
        · cases h6
      refine ⟨l.at, ?_⟩
      show item? q.code 6 = _
      rw [item?_eq]
      show q.code[6]? = _
      rw [← Array.getElem?_toList, hl, ← hi]
    · cases h6
  · cases hc

/-- A program keeps to it all when its instructions are fine, its intrinsic objects are plain, and it has that algorithm. -/
theorem keeps_of (lines : ∀ {a pc l}, fetch P a pc = some l → l.instr.isFine = true) (intrinsics : P.intrinsics.all intrinsicIsPlain = true) : Keeps P where
  lines := lines
  intrinsics := intrinsics
  node hq := by
    have hc := collector_is h hq
    simp only [isCollector, Bool.and_eq_true] at hc
    exact Option.isNone_iff_eq_none.1 hc.1.1.1
  asks {pc l} hp hf := by
    unfold fetch at hf
    split at hf
    · next q hq =>
      have hc := collector_is h hq
      simp only [isCollector, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hc
      rw [item?_eq] at hf
      have hlt : pc < 12 := by
        have := (Array.getElem?_eq_some_iff.1 hf).1
        rw [Nat.eq_of_beq_eq_true hc.1.1.2] at this; exact this
      have := hc.1.2 (pc - 7) (by omega)
      rw [Nat.add_sub_cancel' hp, Array.getElem?_toList, show q.code[pc]? = some l from hf] at this
      exact this
    · cases hf

end

/-- What is asked of the definitions alone needs no parser. -/
def noParser : ParserOps := { parse := fun _ _ _ _ => .error .limit }

theorem es2026_collects (parser : ParserOps) : haveCollector (lower Gen.Es2026.program parser).defs = true :=
  show haveCollector (lower Gen.Es2026.program noParser).defs = true by decide +kernel

theorem annexB_collects (parser : ParserOps) : haveCollector (lower Gen.Es2026.AnnexB.program parser).defs = true :=
  show haveCollector (lower Gen.Es2026.AnnexB.program noParser).defs = true by decide +kernel

/-- spec 013 FR5: ES2026 keeps to all of it. -/
theorem es2026_keeps (parser : ParserOps) : Keeps (lower Gen.Es2026.program parser) :=
  keeps_of (es2026_collects parser) CollectionLines.lines_are_fine (show (lower Gen.Es2026.program noParser).intrinsics.all intrinsicIsPlain = true by decide +kernel)

/-- spec 013 FR5: and so does ES2026 with Annex B. -/
theorem annexB_keeps (parser : ParserOps) : Keeps (lower Gen.Es2026.AnnexB.program parser) :=
  keeps_of (annexB_collects parser) CollectionLinesAnnexB.lines_are_fine (show (lower Gen.Es2026.AnnexB.program noParser).intrinsics.all intrinsicIsPlain = true by decide +kernel)

end EcmaEngine.CollectionKeeps
