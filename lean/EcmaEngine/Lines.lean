import Ecma.Lower.Program
import Ecma.Machine.Addresses.Tables
import Ecma.Machine.Step
import EcmaEngine.Everywhere

/-!
# What holds of every instruction of a program

`fetch_all`: what a test says of each instruction that the algorithms of a program are lowered to holds of every one that a run gets to. The kernel asks the tables of the notation, each in parts, as
`EcmaEngine.Everywhere` does it: the table of the lowered program is a sorted one, and to sort it takes stock Lean more than 2 GB.
-/

namespace EcmaEngine.Lines

open Ecma Ecma.Machine EcmaEngine.Everywhere
open Ecma.Notation (Alg)

/-- Whether a test holds of each instruction of these definitions. -/
def allLines (test : Instr → Bool) (ds : List (AlgId × Def)) : Bool := ds.all fun p => match p.2 with
  | .proc q => q.code.toList.all fun l => test l.instr
  | .host => true

/-- The same of what an algorithm is lowered to that is called by name. -/
def inAlg (p : Notation.Program) (test : Instr → Bool) (a : Alg) : Bool := allLines test (match Lower.reservedParameters a with
  | 0 => Lower.defineAlg p.productions (Lower.tellEnvironment a)
  | n => (Lower.defineAlg p.productions a).map fun (x, d) => (x, Lower.refuseLocale n d))

/-- The same of a rule of a syntax-directed operation. -/
def inRule (p : Notation.Program) (test : Instr → Bool) (a : Alg) : Bool := allLines test (Lower.defineRule p.productions a)

/-- The same of all rules of a syntax-directed operation. -/
def inSdo (p : Notation.Program) (test : Instr → Bool) (o : Notation.Sdo) : Bool := all (fun cases => cases.all fun c => inRule p test c.alg) o.rules &&
  match o.otherwise with
  | some a => inRule p test a
  | none => true

/-- The same of the early errors. -/
def inErrors (p : Notation.Program) (test : Instr → Bool) : Notation.NameMap (List Notation.EarlyCase) → Bool := fun m =>
  all (allLines test) (m.mapWith fun alt cs => Lower.defineEarly p.productions alt 1 cs)

/-- The same of the algorithms that every program has, and of the second MakeDay. -/
def inOwn (p : Notation.Program) (test : Instr → Bool) : Bool := Lower.Prose.algorithms.all (fun a => allLines test (Lower.defineAlg p.productions a)) &&
  match p.algs.find? n%"MakeDay" with
  | some a => allLines test (Lower.defineAlg p.productions { a with id := Lower.everyDay })
  | none => true

theorem find?_all {α : Type} {p : α → Bool} {x : Name} {v : α} : ∀ {m : Notation.NameMap α}, all p m = true → m.find? x = some v → p v = true
  | .leaf, _, h => by cases h
  | .node k w l r, h, hf => by
    simp only [all, Bool.and_eq_true] at h
    unfold Notation.NameMap.find? at hf
    split at hf
    · cases hf; exact h.1.1
    · split at hf
      · exact find?_all h.1.2 hf
      · exact find?_all h.2 hf

theorem find?_mem {α : Type} {x : Name} {v : α} : ∀ {l : List (Name × α)}, Ecma.find? x l = some v → ∃ y, (y, v) ∈ l
  | [], h => by cases h
  | (y, w) :: l, h => by
    unfold Ecma.find? at h
    split at h
    · cases h; exact ⟨y, .head _⟩
    · obtain ⟨y, hy⟩ := find?_mem h; exact ⟨y, .tail _ hy⟩

theorem find?_keys {α β : Type} (f : Name → α → β) (x : Name) : ∀ m : Notation.NameMap α, (m.mapWith f).find? x = (m.find? x).map (f x)
  | .leaf => rfl
  | .node k v l r => by
    unfold Notation.NameMap.mapWith Notation.NameMap.find?
    cases h : Nat.beq x k with
    | true => obtain rfl := Nat.eq_of_beq_eq_true h; rfl
    | false => cases Nat.ble x k with
      | true => exact find?_keys f x l
      | false => exact find?_keys f x r

/-- The only algorithm that a program has under two names. -/
theorem copy_mem {p : Notation.Program} {x id of : Name} (h : (x, Lower.Source.copy id of) ∈ Lower.sources p) : id = Lower.everyDay ∧ of = n%"MakeDay" := by
  unfold Lower.sources Lower.sdoSources at h
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_cons, Prod.mk.injEq, reduceCtorEq, and_false, exists_false, or_false, false_or] at h
  rcases h with ⟨e, _, h⟩ | h
  · generalize e.2.otherwise = o at h
    cases o with
    | some a => simp at h
    | none => cases h
  · simpa using h.2

/-- What a source is lowered to. -/
theorem source_lines {p : Notation.Program} {test : Instr → Bool} (h₁ : all (inAlg p test) p.algs = true) (h₂ : all (inSdo p test) p.sdos = true) (h₃ : inErrors p test p.earlyErrors = true)
    (h₄ : inOwn p test = true) : ∀ s ∈ Lower.sources p, allLines test (s.2.define p) = true := by
  rintro ⟨x, s⟩ hs
  unfold inOwn at h₄
  rw [Bool.and_eq_true] at h₄
  show allLines test (s.define p) = true
  unfold Lower.Source.define
  cases s with
  | alg id =>
    simp only
    split
    · next a ha =>
      have h : inAlg p test a = true := find?_all h₁ ha
      exact h
    · rfl
  | copy id of =>
    obtain ⟨rfl, rfl⟩ := copy_mem hs
    simp only
    have h := h₄.2
    split
    · next a ha => rw [ha] at h; exact h
    · rfl
  | prose i =>
    simp only
    split
    · next a ha => exact List.all_eq_true.1 h₄.1 a (List.mem_of_getElem? ha)
    · rfl
  | rule op alt i =>
    simp only
    split
    · next c hc =>
      obtain ⟨o, ho, hc⟩ := Option.bind_eq_some_iff.1 hc
      obtain ⟨cases, hcs, hc⟩ := Option.bind_eq_some_iff.1 hc
      have h := find?_all h₂ ho
      unfold inSdo at h
      rw [Bool.and_eq_true] at h
      exact List.all_eq_true.1 (find?_all (p := fun cases => cases.all fun c => inRule p test c.alg) h.1 hcs) c (List.mem_of_getElem? hc)
    · rfl
  | otherwise op =>
    simp only
    split
    · next a ha =>
      obtain ⟨o, ho, ha⟩ := Option.bind_eq_some_iff.1 ha
      have h := find?_all h₂ ho
      unfold inSdo at h
      rw [Bool.and_eq_true, ha] at h
      exact h.2
    · rfl
  | early alt =>
    simp only
    split
    · next cs hc =>
      refine find?_all (x := alt) h₃ ?_
      rw [find?_keys, hc]; rfl
    · rfl

/-- spec 013 FR5, spec 011 FR4: a test that holds of each instruction that the algorithms of a program are lowered to holds of each one that a run gets to. -/
theorem fetch_all {p : Notation.Program} {test : Instr → Bool} (h₁ : all (inAlg p test) p.algs = true) (h₂ : all (inSdo p test) p.sdos = true) (h₃ : inErrors p test p.earlyErrors = true)
    (h₄ : inOwn p test = true) {parser : ParserOps} {a : AlgId} {pc : Nat} {l : Line} (hf : fetch (lower p parser) a pc = some l) : test l.instr = true := by
  unfold fetch at hf
  split at hf
  · next q hq =>
    unfold Program.def? defIn at hq
    split at hq
    · next ds hds =>
      obtain ⟨y, hy⟩ := find?_mem hq
      change ((Notation.NameMap.ofEntries (Lower.sources p)).mapWith fun _ s => s.define p).find? _ = some ds at hds
      rw [find?_keys] at hds
      obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 hds
      have all_ : allLines test (s.define p) = true := Addresses.find_entries (Q := fun s => allLines test (s.define p) = true) (source_lines h₁ h₂ h₃ h₄) hs
      have := List.all_eq_true.1 all_ _ hy
      refine List.all_eq_true.1 this l ?_
      rw [item?_eq] at hf
      exact Array.mem_toList_iff.2 (Array.mem_of_getElem? hf)
    · cases hq
  · cases hf

end EcmaEngine.Lines
