import Ecma.Machine.Addresses.Shortcuts

/-!
# The locals of an activation

`Keeps` is what a program has to keep to, so that no step reads a local that does not count after a collection. `Suits` is the part of it that depends on the view.
-/

namespace Ecma.Machine.Addresses

open Ecma Ecma.Machine Ecma.Notation

/-- What a program has to keep to, so that a step gets no further than what it has. All of it can be computed. -/
structure Keeps (P : Program) : Prop where
  lines : ∀ {a pc l}, fetch P a pc = some l → l.instr.isFine = true
  intrinsics : P.intrinsics.all intrinsicIsPlain = true
  /-- The algorithm that collects is no syntax-directed operation. -/
  node : ∀ {q}, P.def? collector = some (.proc q) → q.node = none
  /-- Its lines are known. It reads none of its first four locals once it has taken what it takes. -/
  asks : ∀ {pc l}, fetch P collector pc = some l → isCollectorLine pc l.instr = true

/-- The algorithms that can run while a collection asks for its jobs, `S`: what it asks for is one of them, and they call only each other. All of it can be computed. -/
structure Quiet (P : Program) (S : AlgId → Bool) : Prop where
  first : ∀ {l d b es}, fetch P collector 9 = some l → l.instr = .call d (.alg b) es → S b = true
  lines : ∀ {a pc l}, S a = true → fetch P a pc = some l → staysQuiet S l.instr = true
  ids : ∀ {a q}, S a = true → P.def? a = some (.proc q) → S q.id = true

/-- What a view asks of a program: all locals of a syntax-directed operation count, for the Parse Node that is evaluated is in one of them, and no intrinsic object is called Intrinsics. -/
structure Suits (P : Program) (V : View) : Prop where
  nodes : ∀ {a q}, P.def? a = some (.proc q) → q.node ≠ none → ∀ pc i r, V.drops a pc i r = false
  intrinsics : P.intrinsics.all intrinsicIsPlain = true

theorem Keeps.suits {P : Program} (h : Keeps P) : Suits P afterwards where
  nodes {a q} hq hn pc i r := by
    show (Nat.beq a collector && Nat.ble 7 pc && Nat.blt i 4) = false
    cases ha : Nat.beq a collector with
    | false => rfl
    | true => rw [Nat.eq_of_beq_eq_true ha] at hq; exact absurd (h.node hq) hn
  intrinsics := h.intrinsics

namespace Reach

variable {M : Model} {G : Reach M} {σ τ : M.Store} {a : AlgId} {pc pc' : Nat} {L : Locals M}

theorem topIn_of (h : G.Here σ L) : G.TopIn σ a pc L := fun _ r hr _ => h r (mem_refs_vals.2 (mem_locals.2 ⟨_, hr⟩))

/-- Where nothing is dropped, all of them count. -/
theorem TopIn.all (h : G.TopIn σ a pc L) (hn : ∀ i r, G.V.drops a pc i r = false) : G.Here σ L := fun r hr =>
  have ⟨i, hr⟩ := mem_locals.1 (mem_refs_vals.1 hr)
  h i r hr (hn i r)

theorem mem_setLocal {d i : Nat} {v : Value M} {r : Ref} (h : r ∈ (local? (setLocal L d v) i).refs) : r ∈ v.refs ∨ i ≠ d ∧ r ∈ (local? L i).refs := by
  by_cases hi : d = i
  · subst hi
    by_cases hs : d < L.size
    · rw [local?_same v hs] at h; exact .inl h
    · have none_ : local? (setLocal L d v) d = .absent := by
        unfold local?
        rw [nth_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by have := size_setLocal L d v; simp only [Array.size] at this hs; omega)]; rfl
      rw [none_] at h; cases h
  · rw [local?_apart v hi] at h; exact .inr ⟨fun e => hi e.symm, h⟩

theorem TopIn.set {d : Nat} {v : Value M} (h : G.TopIn σ a pc L) (hv : G.In σ v) : G.TopIn σ a pc (setLocal L d v) := fun i r hr hd =>
  (mem_setLocal hr).elim (hv r) fun hr => h i r hr.2 hd

/-- A local that counts. -/
theorem TopIn.at {i : Nat} (h : G.TopIn σ a pc L) (hi : ∀ r, G.V.drops a pc i r = false) : G.In σ (local? L i) := fun r hr => h i r hr (hi r)

/-- After a collection an activation drops more and more. -/
theorem TopIn.on (hV : G.V = afterwards) (h : G.TopIn σ a pc L) (hp : pc ≤ pc') : G.TopIn σ a pc' L := fun i r hr hd => h i r hr (by
  rw [hV] at hd ⊢
  change (Nat.beq a collector && Nat.ble 7 pc' && Nat.blt i 4) = false at hd
  show (Nat.beq a collector && Nat.ble 7 pc && Nat.blt i 4) = false
  cases hk : Nat.ble 7 pc with
  | false => rw [Bool.and_false]; rfl
  | true => rw [Nat.ble_eq_true_of_le (Nat.le_trans (Nat.le_of_ble_eq_true hk) hp)] at hd; exact hd)

end Reach

end Ecma.Machine.Addresses
