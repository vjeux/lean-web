import Ecma.Machine.Addresses.Shortcuts

/-!
# The locals of an activation

All locals count that an activation still reads (`readsFrom`): the algorithm that collects garbage has it in its first four locals until it returns. `Keeps` is what a program has to keep to.
-/

namespace Ecma.Machine.Addresses

open Ecma Ecma.Machine Ecma.Notation

/-- What a program has to keep to, so that a step gets no further than what it has. All of it can be computed. -/
structure Keeps (P : Program) : Prop where
  lines : ∀ {a pc l}, fetch P a pc = some l → l.instr.isFine = true
  intrinsics : P.intrinsics.all intrinsicIsPlain = true
  /-- The algorithm that collects is no syntax-directed operation. -/
  node : ∀ {q}, P.def? collector = some (.proc q) → q.node = none
  /-- It reads none of its first four locals once it has taken what it takes. -/
  asks : ∀ {pc l}, 6 ≤ pc → fetch P collector pc = some l → isCollectorLine pc l.instr = true

/-- The algorithms that can run while a collection asks for its jobs, `S`: what it asks for is one of them, and they call only each other. All of it can be computed. -/
structure Quiet (P : Program) (S : AlgId → Bool) : Prop where
  first : ∀ {l d b es}, fetch P collector 9 = some l → l.instr = .call d (.alg b) es → S b = true
  lines : ∀ {a pc l}, S a = true → fetch P a pc = some l → staysQuiet S l.instr = true
  ids : ∀ {a q}, S a = true → P.def? a = some (.proc q) → S q.id = true

namespace Reach

variable {M : Model} {G : Reach M} {σ τ : M.Store} {a : AlgId} {pc pc' : Nat} {L : Locals M}

/-- The locals of an activation that count can be got to. -/
abbrev TopIn (G : Reach M) (σ : M.Store) (a : AlgId) (pc : Nat) (L : Locals M) : Prop := G.In σ (L.toList.drop (readsFrom a pc))

theorem topIn_of (h : G.Here σ L) : G.TopIn σ a pc L := in_drop h

/-- Where the algorithm isn't the one that asks, all of them count. -/
theorem TopIn.all (h : G.TopIn σ a pc L) (hn : ¬(a = collector ∧ 7 ≤ pc)) : G.Here σ L := by unfold TopIn at h; rw [readsFrom_else hn] at h; exact h

theorem TopIn.on (h : G.TopIn σ a pc L) (hp : pc ≤ pc') : G.TopIn σ a pc' L := in_sub h fun v hv => by
  have := readsFrom_mono (a := a) hp
  rw [← Nat.add_sub_cancel' this, ← List.drop_drop] at hv
  exact List.mem_of_mem_drop hv

theorem TopIn.set {d : Nat} {v : Value M} (h : G.TopIn σ a pc L) (hv : G.In σ v) : G.TopIn σ a pc (setLocal L d v) := by
  show G.In σ ((setNth v L.toList d).drop (readsFrom a pc))
  rw [setNth_eq, List.drop_set]
  split
  · exact h
  · exact in_set h hv

/-- A local that counts. -/
theorem local_drop {i n : Nat} (h : G.In σ (L.toList.drop n)) (hi : n ≤ i) : G.In σ (local? L i) := by
  unfold local?
  rw [nth_eq, List.getD_eq_getElem?_getD]
  cases hv : L.toList[i]? with
  | none => rw [Option.getD_none, in_absent]; trivial
  | some v =>
    refine in_list.1 h v (List.mem_of_getElem? (i := i - n) ?_)
    rw [List.getElem?_drop, Nat.add_sub_cancel' hi]; exact hv

end Reach

end Ecma.Machine.Addresses
