import Ecma.Machine.Addresses.Taken
import EcmaEngine.CollectionLines
import EcmaEngine.CollectionLinesAnnexB

/-!
# ES2026 keeps to what a step needs to get no further than what it has

`es2026_keeps` and `annexB_keeps` (spec 013 FR5): `Ecma.Machine.Addresses.Keeps` is computed over the lowered code. `es2026_atomic` and `annexB_atomic` say with which hosts it collects atomically.
-/

namespace EcmaEngine.CollectionKeeps

open Ecma Ecma.Machine Ecma.Machine.Addresses

/-- Whether an algorithm is the one that collects, as it is lowered: no syntax-directed operation, with twelve instructions. Number 6 takes the garbage, and the others ask for the jobs. -/
def isCollector (q : Proc) : Bool := q.node.isNone && Nat.beq q.code.size 12 && (List.range 6).all fun i => match q.code.toList[6 + i]? with
  | some l => isCollectorLine (6 + i) l.instr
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

/-- Its lines from number 6 on. -/
theorem collector_line {pc : Nat} {l : Line} (hp : 6 ≤ pc) (hf : fetch P collector pc = some l) : isCollectorLine pc l.instr = true := by
  unfold fetch at hf
  split at hf
  · next q hq =>
    have hc := collector_is h hq
    simp only [isCollector, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hc
    rw [item?_eq] at hf
    have hlt : pc < 12 := by
      have := (Array.getElem?_eq_some_iff.1 hf).1
      rw [Nat.eq_of_beq_eq_true hc.1.2] at this; exact this
    have := hc.2 (pc - 6) (by omega)
    rw [Nat.add_sub_cancel' hp, Array.getElem?_toList, show q.code[pc]? = some l from hf] at this
    exact this
  · cases hf

/-- The instruction that takes the garbage is number 6 of it. -/
theorem takes_at_six : ∃ p, fetch P collector 6 = some ⟨p, takes⟩ := by
  have hc := h
  unfold haveCollector at hc
  rw [show defIn P.defs collector = P.def? collector from rfl] at hc
  split at hc
  · next q hq =>
    simp only [isCollector, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hc
    have h6 := hc.2 0 (by decide)
    split at h6
    · next l hl =>
      have hf : fetch P collector 6 = some l := by
        unfold fetch
        rw [hq]
        show item? q.code 6 = _
        rw [item?_eq]
        show q.code[6]? = _
        rw [← Array.getElem?_toList]; exact hl
      have hi : l.instr = takes := by
        have := collector_line h (Nat.le_refl 6) hf
        unfold isCollectorLine at this
        split at this <;> first | assumption | (next h _ => cases h) | cases this
      exact ⟨l.at, by rw [hf, ← hi]⟩
    · cases h6
  · cases hc

/-- A program keeps to it all when its instructions are fine, its intrinsic objects are plain, and it has that algorithm. -/
theorem keeps_of (lines : ∀ {a pc l}, fetch P a pc = some l → l.instr.isFine = true) (intrinsics : P.intrinsics.all intrinsicIsPlain = true) : Keeps P where
  lines := lines
  intrinsics := intrinsics
  node hq := by
    have hc := collector_is h hq
    simp only [isCollector, Bool.and_eq_true] at hc
    exact Option.isNone_iff_eq_none.1 hc.1.1
  asks := collector_line h

end

/-! ## Collections at once -/

/-- Whether these algorithms call only each other, and neither collect, nor suspend a context, nor let one go on; and whether the one that collects asks for its jobs by one of them. -/
def areQuiet (P : Machine.Program) (ids : List AlgId) : Bool :=
  (match fetch P collector 9 with
    | some l => staysQuiet (fun b => ids.any (Nat.beq b)) l.instr
    | none => true) &&
  ids.all fun a => match P.def? a with
    | some (.proc q) => ids.any (Nat.beq q.id) && q.code.toList.all fun l => staysQuiet (fun b => ids.any (Nat.beq b)) l.instr
    | _ => true

/-- spec 013 FR5: what is computed is so. -/
theorem quiet_of {P : Machine.Program} {ids : List AlgId} (h : areQuiet P ids = true) : Quiet P fun b => ids.any (Nat.beq b) := by
  unfold areQuiet at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  have mem {a : AlgId} (ha : ids.any (Nat.beq a) = true) : a ∈ ids := by
    obtain ⟨b, hb, he⟩ := List.any_eq_true.1 ha
    rw [Nat.eq_of_beq_eq_true he]; exact hb
  refine ⟨fun {l d b es} hf hi => ?_, fun {a pc l} ha hf => ?_, fun {a q} ha hq => ?_⟩
  · have h := h.1
    rw [hf] at h
    simp only [hi] at h
    exact h
  · have h := h.2 a (mem ha)
    unfold fetch at hf
    split at hf
    · next q hq =>
      rw [hq] at h
      simp only [Bool.and_eq_true, List.all_eq_true] at h
      rw [item?_eq] at hf
      exact h.2 l (Array.mem_toList_iff.2 (Array.mem_of_getElem? hf))
    · cases hf
  · have h := h.2 a (mem ha)
    rw [hq] at h
    simp only [Bool.and_eq_true] at h
    exact h.1

/-- What a collection asks for (§9.9.4.1). In ES2026 it is an operation of the host. -/
def enqueues : AlgId := n%"HostEnqueueFinalizationRegistryCleanupJob"

section
variable {M : Model} {H : HostOps M}

/-- A host that answers such a request by itself, and not with an algorithm of the program. The steps of a collection are performed "atomically" (§9.9.3), and "an implementation of
HostEnqueueFinalizationRegistryCleanupJob schedules _cleanupJob_ to be performed at some future time" (§9.9.4.1). So no host that conforms cleans up at once. One that conforms can also answer with an
algorithm that only queues the job. Then `atomic_of` asks that algorithm, and what it calls. -/
def SchedulesItself (H : HostOps M) : Prop := ∀ {args k σ h b vs τ s}, H.op enqueues args k σ h ≠ .call b vs τ s

theorem stays_of {P : Machine.Program} (hs : SchedulesItself H) : HostStays P H fun b => [enqueues].any (Nat.beq b) := by
  intro a args k σ h b vs τ s ha _ ho
  have ha : (Nat.beq a enqueues || false) = true := ha
  rw [Bool.or_false] at ha
  rw [Nat.eq_of_beq_eq_true ha] at ho
  exact absurd ho hs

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

/-- `areQuiet` for the definitions alone. -/
def quietIn (defs : Notation.NameMap (List (AlgId × Def))) (ids : List AlgId) : Bool := areQuiet { defs, parser := noParser } ids

theorem quietIn_eq (P : Machine.Program) (ids : List AlgId) : areQuiet P ids = quietIn P.defs ids := rfl

theorem es2026_quiet (parser : ParserOps) : areQuiet (lower Gen.Es2026.program parser) [enqueues] = true :=
  (quietIn_eq _ _).trans (show quietIn (lower Gen.Es2026.program noParser).defs [enqueues] = true by decide +kernel)

theorem annexB_quiet (parser : ParserOps) : areQuiet (lower Gen.Es2026.AnnexB.program parser) [enqueues] = true :=
  (quietIn_eq _ _).trans (show quietIn (lower Gen.Es2026.AnnexB.program noParser).defs [enqueues] = true by decide +kernel)

section
variable {M : Model} {H : HostOps M} [Holds H.State]

/-- spec 013 FR5, §9.9.3: ES2026 collects atomically with every host that schedules the jobs itself. -/
theorem es2026_atomic (hM : CellLaws M) (hA : AnswersAdd M) (parser : ParserOps) (hH : Reach.HostKeeps H) (hs : SchedulesItself H) : CollectsAtomically (lower Gen.Es2026.program parser) H :=
  atomic_of hM hA (es2026_keeps parser) (quiet_of (es2026_quiet parser)) hH (stays_of hs)

/-- spec 013 FR5, §9.9.3: and so does ES2026 with Annex B. -/
theorem annexB_atomic (hM : CellLaws M) (hA : AnswersAdd M) (parser : ParserOps) (hH : Reach.HostKeeps H) (hs : SchedulesItself H) : CollectsAtomically (lower Gen.Es2026.AnnexB.program parser) H :=
  atomic_of hM hA (annexB_keeps parser) (quiet_of (annexB_quiet parser)) hH (stays_of hs)

end

end EcmaEngine.CollectionKeeps
