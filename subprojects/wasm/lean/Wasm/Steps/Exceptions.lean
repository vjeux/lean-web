import Wasm.Steps.Machine

/-!
# Exceptions on their way

An exception goes out of a block after the other, until a clause takes it. The machine looks for that clause at once, where the relation tries one clause in each step (spec 016 FR16).
-/

namespace Wasm.Machine

open Steps

variable {H : Host} {P : Choices} {z : State} {a : ExnAddr}

/-- An exception of the machine's store, by a tag of the function's module. -/
theorem fields_of (s : Store) (f : Frame) (a : ExnAddr) (x : TagIdx) : fieldsOf ⟨s.spec, f.spec⟩ a x = fieldsIf f.home.tags s.exns[a]? x := by
  unfold fieldsOf fieldsIf
  simp only [Store.spec, Frame.spec, Instance.spec, List.getElem?_map, Array.getElem?_toList]
  cases s.exns[a]? with
  | none => rfl
  | some e => cases f.home.tags[x.toNat]? <;> rfl

/-- An exception in the instructions of a block goes, with what stands beside it. -/
theorem thrown_beside {l : List Instr} (v : Leaves l) (us : List Val) (is : List Instr) : Goes H P ⟨z, valueCode us ++ (l ++ is)⟩ ⟨z, l⟩ := leaves_rest v us is

/-- What an exception does in a block, by what the relation says of the parts around it. -/
theorem thrown_through {b : Block} {l : List Instr} (v : Leaves l) (o : Out H P l) (h : ∀ x ∈ b.around, exitOf z x l = some l) : Goes H P ⟨z, b.within l⟩ ⟨z, l⟩ :=
  .trans (passes o h) (thrown_beside v _ _)

theorem exit_thrown (o : Around) : exitOf z o (thrown a) = some (thrownTo z a o) := by simp [exitOf, front, value?]

/-- The clauses of a `try_table`, which are tried in their order: the branch of the first one that fits, or the exception again. -/
theorem clauses {s : Store} {f : Frame} {n : Nat} {us : List Val} {is : List Instr} : ∀ (cs : List Catch), match clauseFor f.home.tags a s.exns[a]? cs with
    | some (l, vs) => ∃ k : LabelIdx, k.toNat = l ∧ Goes H P ⟨⟨s.spec, f.spec⟩, valueCode us ++ .HANDLER n cs (thrown a) :: is⟩ ⟨⟨s.spec, f.spec⟩, valueCode us ++ (valueCode vs.reverse ++ [.BR k] ++ is)⟩
    | none => Goes H P ⟨⟨s.spec, f.spec⟩, valueCode us ++ .HANDLER n cs (thrown a) :: is⟩ ⟨⟨s.spec, f.spec⟩, valueCode us ++ (thrown a ++ is)⟩
  | [] => goes_out (.handler n []) ((out_thrown a).halts _) (out_thrown (H := H) (P := P) a).quiet (exit_thrown _) us is
  | c :: cs => by
    have first := goes_out (H := H) (P := P) (.handler n (c :: cs)) (z := ⟨s.spec, f.spec⟩) ((out_thrown a).halts _) (out_thrown (H := H) (P := P) a).quiet (exit_thrown _) us is
    have rest := clauses (s := s) (f := f) (n := n) (us := us) (is := is) cs
    cases c with
    | CATCH x l =>
      simp only [clauseFor, thrownTo, fields_of] at first ⊢
      cases e : fieldsIf f.home.tags s.exns[a]? x with
      | some vs => rw [e] at first; exact ⟨l, rfl, by simpa [Around.wrap] using first⟩
      | none =>
        rw [e] at first
        simp only
        split at rest
        · obtain ⟨k, e, g⟩ := rest; exact ⟨k, e, first.trans g⟩
        · exact first.trans rest
    | CATCH_REF x l =>
      simp only [clauseFor, thrownTo, fields_of] at first ⊢
      cases e : fieldsIf f.home.tags s.exns[a]? x with
      | some vs => rw [e] at first; exact ⟨l, rfl, by simpa [Around.wrap, valueCode, Val.toInstr] using first⟩
      | none =>
        rw [e] at first
        simp only
        split at rest
        · obtain ⟨k, e, g⟩ := rest; exact ⟨k, e, first.trans g⟩
        · exact first.trans rest
    | CATCH_ALL l => exact ⟨l, rfl, by simpa [thrownTo, Around.wrap] using first⟩
    | CATCH_ALL_REF l => exact ⟨l, rfl, by simpa [thrownTo, Around.wrap, Val.toInstr] using first⟩

/-- The clauses of a legacy `try`: the instructions of the first one that fits, in the block, or the exception again. -/
theorem legacy_clauses {s : Store} {f : Frame} {n : Nat} : ∀ (cs : List Clause), match legacyFor f.home.tags s.exns[a]? cs with
    | some (vs, body) => Goes H P ⟨⟨s.spec, f.spec⟩, [.LEGACY n cs (thrown a)]⟩ ⟨⟨s.spec, f.spec⟩, [.CAUGHT n a (valueCode vs.reverse ++ body)]⟩
    | none => Goes H P ⟨⟨s.spec, f.spec⟩, [.LEGACY n cs (thrown a)]⟩ ⟨⟨s.spec, f.spec⟩, thrown a⟩
  | [] => out_of (.legacy n []) (out_thrown a) (exit_thrown _)
  | c :: cs => by
    have first := out_of (H := H) (P := P) (.legacy n (c :: cs)) (z := ⟨s.spec, f.spec⟩) (out_thrown a) (exit_thrown _)
    have rest := legacy_clauses (s := s) (f := f) (n := n) cs
    cases c with
    | CATCH x body =>
      simp only [legacyFor, thrownTo, fields_of] at first ⊢
      cases e : fieldsIf f.home.tags s.exns[a]? x with
      | some vs => rw [e] at first; simpa [Around.wrap] using first
      | none =>
        rw [e] at first
        simp only
        split at rest <;> exact first.trans rest
    | CATCH_ALL body => simpa [legacyFor, thrownTo, Around.wrap] using first

end Wasm.Machine
