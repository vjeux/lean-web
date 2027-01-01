import Wasm.Steps.BulkTables

/-!
# Structures and arrays that are made of something else

The source puts the values on the stack, and another instruction makes the structure or the array of them. The machine does both at once (spec 016 FR16).
-/

namespace Wasm.Machine

open Steps Types

variable {H : Host} {P : Profile} {c : Config}

/-- An instruction that puts values on the stack for another one: what the machine answers for both is what it answers for the second one. -/
theorem Right.second {P : Choices} {i i' : Instr} {vals : List Val} {answer : Option Next} (r : Right H P c i (some (.step (c.go vals [i'])))) (p : Plain i) (h : Does H P ((c.with_ vals c.frame.code).taking i') answer) (later : Later answer) : Does H P (c.taking i) answer :=
  h.behind (r.does p).must later

theorem plain_new_fixed {x : Idx} {n : uN 32} : Plain (.ARRAY_NEW_FIXED x n) := ⟨rfl, by simp, fun b m => by cases b <;> simp [Around.wrap]⟩
theorem plain_array_new {x : Idx} : Plain (.ARRAY_NEW x) := ⟨rfl, by simp, fun b m => by cases b <;> simp [Around.wrap]⟩
theorem plain_array_new_default {x : Idx} : Plain (.ARRAY_NEW_DEFAULT x) := ⟨rfl, by simp, fun b m => by cases b <;> simp [Around.wrap]⟩
theorem plain_array_new_elem {x y : Idx} : Plain (.ARRAY_NEW_ELEM x y) := ⟨rfl, by simp, fun b m => by cases b <;> simp [Around.wrap]⟩
theorem plain_array_new_data {x y : Idx} : Plain (.ARRAY_NEW_DATA x y) := ⟨rfl, by simp, fun b m => by cases b <;> simp [Around.wrap]⟩
theorem plain_struct_new {x : Idx} : Plain (.STRUCT_NEW x) := ⟨rfl, by simp, fun b m => by cases b <;> simp [Around.wrap]⟩
theorem plain_struct_new_default {x : Idx} : Plain (.STRUCT_NEW_DEFAULT x) := ⟨rfl, by simp, fun b m => by cases b <;> simp [Around.wrap]⟩

theorem newArray_later {c : Config} (x : Idx) (fields : Array FieldVal) (vs : List Val) : Later (c.newArray x fields vs) := by rw [newArray_eq]; cases Spec.type c.state x <;> trivial

theorem newArray_with (vals : List Val) (x : Idx) (fields : Array FieldVal) (vs : List Val) : (c.with_ vals c.frame.code).newArray x fields vs = c.newArray x fields vs := rfl

theorem split_append (taken below : List Val) : split taken.length (taken ++ below) = some (taken, below) := split_iff.mpr ⟨rfl, rfl⟩

/-- So many values on the stack, and the array that is made of them. -/
theorem fixed_answer {x : Idx} {n : Nat} {rs below : List Val} (l : rs.length = n) : arrayNewFixed (c.with_ (rs.reverse ++ below) c.frame.code) x n (rs.reverse ++ below) =
    ((c.element? x).bind fun zt => rs.mapM (Spec.packfield_ zt)).bind fun fields => c.newArray x fields.toArray below := by
  have s : split n (rs.reverse ++ below) = some (rs.reverse, below) := split_iff.mpr ⟨rfl, by rw [List.length_reverse, l]⟩
  unfold arrayNewFixed
  simp only [s, Option.bind_eq_bind, Option.bind_some, List.reverse_reverse, newArray_with]
  show (c.element? x).bind _ = _
  cases c.element? x <;> rfl

theorem later_bind {α : Type} {o : Option α} {f : α → Option Next} (h : ∀ a, o = some a → Later (f a)) : Later (o.bind f) := by
  cases o with
  | none => trivial
  | some a => exact h a rfl

theorem mapM_replicate {α β : Type} (f : α → Option β) (a : α) : ∀ n, (List.replicate n a).mapM f = if n = 0 then some [] else (f a).map (List.replicate n)
  | 0 => by simp
  | n + 1 => by
    rw [List.replicate_succ, List.mapM_cons, mapM_replicate f a n]
    cases f a with
    | none => rfl
    | some b =>
      by_cases zero : n = 0
      · subst zero; rfl
      · simp only [ite_eq_right zero, Option.map_some, ite_eq_right (Nat.succ_ne_zero n)]; rfl

/-- spec 016 FR16: `array.new`. -/
theorem does_array_new (t : TypesOf c.frame.home) {x : Idx} : Does H P.choices (c.taking (.ARRAY_NEW x)) (arrayNew c x c.frame.vals) := by
  have only {vs z' o} (r : Redex H P.choices c.state vs (.ARRAY_NEW x) z' o) : ∃ (v : Val) (n : Num_ .I32), vs = [v, .CONST .I32 n] ∧ z' = c.state ∧ o = List.replicate n.toNat v.toInstr ++ [.ARRAY_NEW_FIXED x n] := by
    cases r with | array_new => exact ⟨_, _, rfl, rfl, rfl⟩
  by_cases shape : ∃ (n : Num_ .I32) (v : Val) (vs : List Val), c.frame.vals = .CONST .I32 n :: v :: vs
  · obtain ⟨n, v, vs, e⟩ := shape
    have first : Right H P.choices c (.ARRAY_NEW x) (some (.step (c.go ((List.replicate n.toNat v).reverse ++ vs) [.ARRAY_NEW_FIXED x n]))) := by
      refine right_says (vs := [v, .CONST .I32 n]) (below := vs) (o := some (valueCode (List.replicate n.toNat v) ++ [.ARRAY_NEW_FIXED x n])) e (fun ws' vs' z' o' e' r => ?_) (fun o' h => by cases h; rw [valueCode, List.map_replicate]; exact .array_new c.state) (.go _ _)
      obtain ⟨v', n', rfl, rfl, rfl⟩ := only r
      rw [e] at e'; cases e'
      exact ⟨rfl, rfl, by rw [valueCode, List.map_replicate]⟩
    refine first.second plain_array_new (answer := arrayNew c x c.frame.vals) ?_ ?_
    · have second := (right_array_new_fixed (H := H) (P := P) (c := c.with_ ((List.replicate n.toNat v).reverse ++ vs) c.frame.code) (x := x) (n := n) t).does plain_new_fixed
      have same : arrayNewFixed (c.with_ ((List.replicate n.toNat v).reverse ++ vs) c.frame.code) x n.toNat ((List.replicate n.toNat v).reverse ++ vs) = arrayNew c x c.frame.vals := by
        rw [fixed_answer List.length_replicate, e]
        unfold arrayNew
        simp only [int?, Option.bind_eq_bind, Option.bind_some]
        cases c.element? x with
        | none => rfl
        | some zt =>
          simp only [Option.bind_some, mapM_replicate]
          cases Spec.packfield_ zt v with
          | none => unfold copies; split <;> rfl
          | some f =>
            unfold copies
            split
            · next zero => rw [zero]; rfl
            · simp
      rw [← same]; exact second
    · rw [e]
      unfold arrayNew
      simp only [int?, Option.bind_eq_bind, Option.bind_some]
      exact later_bind fun _ _ => later_bind fun _ _ => newArray_later _ _ _
  · have : arrayNew c x c.frame.vals = none := by
      unfold arrayNew
      generalize c.frame.vals = vals at shape
      rcases vals with _ | ⟨n, _ | ⟨v, vs⟩⟩
      · rfl
      · rfl
      · cases n' : int? n with
        | none => simp only [n', Option.bind_eq_bind, Option.bind_none]
        | some n'' => obtain ⟨k, rfl, _⟩ := int?_some n'; exact (shape ⟨k, v, vs, rfl⟩).elim
    rw [this]
    refine (right_none fun ws vs z' o e r => ?_).does plain_array_new
    obtain ⟨v, n, rfl, _⟩ := only r
    exact shape ⟨n, v, ws, e⟩

/-- A default value is one that its field can hold. -/
theorem default_packed {zt : StorageType} {v : Val} (h : Spec.default_ (Spec.unpack zt) = some (some v)) : ∃ f, Spec.packfield_ zt v = some f := by
  cases zt with
  | I8 => cases h; exact ⟨_, rfl⟩
  | I16 => cases h; exact ⟨_, rfl⟩
  | _ => exact ⟨_, rfl⟩

theorem defaultField_eq (zt : StorageType) : defaultField zt = ((Spec.default_ (Spec.unpack zt)).bind id).bind (Spec.packfield_ zt) := by
  unfold defaultField
  simp only [Option.bind_eq_bind]
  cases Spec.default_ (Spec.unpack zt) with
  | none => rfl
  | some v? => cases v? <;> rfl

/-- spec 016 FR16: `array.new_default`. -/
theorem does_array_new_default (t : TypesOf c.frame.home) {x : Idx} : Does H P.choices (c.taking (.ARRAY_NEW_DEFAULT x)) (arrayNewDefault c x c.frame.vals) := by
  have only {vs z' o} (r : Redex H P.choices c.state vs (.ARRAY_NEW_DEFAULT x) z' o) : ∃ (zt : StorageType) (v : Val) (n : Num_ .I32), vs = [.CONST .I32 n] ∧ z' = c.state ∧ c.element? x = some zt ∧ Spec.default_ (Spec.unpack zt) = some (some v) ∧
      o = List.replicate n.toNat v.toInstr ++ [.ARRAY_NEW_FIXED x n] := by
    cases r with | array_new_default type exp value => exact ⟨_, _, _, rfl, rfl, (array_type t).mpr ⟨_, _, type, exp⟩, value, rfl⟩
  by_cases shape : ∃ (n : Num_ .I32) (vs : List Val) (zt : StorageType) (v : Val), c.frame.vals = .CONST .I32 n :: vs ∧ c.element? x = some zt ∧ Spec.default_ (Spec.unpack zt) = some (some v)
  · obtain ⟨n, vs, zt, v, e, elem, value⟩ := shape
    obtain ⟨dt, m, type, exp⟩ := (array_type t).mp elem
    obtain ⟨f, pack⟩ := default_packed value
    have first : Right H P.choices c (.ARRAY_NEW_DEFAULT x) (some (.step (c.go ((List.replicate n.toNat v).reverse ++ vs) [.ARRAY_NEW_FIXED x n]))) := by
      refine right_says (vs := [.CONST .I32 n]) (below := vs) (o := some (valueCode (List.replicate n.toNat v) ++ [.ARRAY_NEW_FIXED x n])) e (fun ws' vs' z' o' e' r => ?_) (fun o' h => by cases h; rw [valueCode, List.map_replicate]; exact .array_new_default type exp value) (.go _ _)
      obtain ⟨zt', v', n', rfl, rfl, elem', value', rfl⟩ := only r
      cases elem.symm.trans elem'
      cases value.symm.trans value'
      rw [e] at e'; cases e'
      exact ⟨rfl, rfl, by rw [valueCode, List.map_replicate]⟩
    have answer : arrayNewDefault c x c.frame.vals = c.newArray x (Array.replicate n.toNat f) vs := by
      rw [e]; unfold arrayNewDefault
      simp only [int?, Option.bind_eq_bind, Option.bind_some, elem, defaultField_eq, value, id, pack]
    rw [answer]
    refine first.second plain_array_new_default ?_ (newArray_later _ _ _)
    have second := (right_array_new_fixed (H := H) (P := P) (c := c.with_ ((List.replicate n.toNat v).reverse ++ vs) c.frame.code) (x := x) (n := n) t).does plain_new_fixed
    have same : arrayNewFixed (c.with_ ((List.replicate n.toNat v).reverse ++ vs) c.frame.code) x n.toNat ((List.replicate n.toNat v).reverse ++ vs) = c.newArray x (Array.replicate n.toNat f) vs := by
      rw [fixed_answer List.length_replicate, elem]
      simp only [Option.bind_some, mapM_replicate, pack]
      split
      · next zero => rw [zero]; rfl
      · simp
    rw [← same]; exact second
  · have : arrayNewDefault c x c.frame.vals = none := by
      unfold arrayNewDefault
      generalize c.frame.vals = vals at shape
      rcases vals with _ | ⟨n, vs⟩
      · rfl
      · cases n' : int? n with
        | none => simp only [n', Option.bind_eq_bind, Option.bind_none]
        | some n'' =>
          obtain ⟨k, rfl, _⟩ := int?_some n'
          cases elem : c.element? x with
          | none => simp only [n', Option.bind_eq_bind, Option.bind_some, Option.bind_none]
          | some zt =>
            cases value : Spec.default_ (Spec.unpack zt) with
            | none => simp only [n', Option.bind_eq_bind, Option.bind_some, Option.bind_none, defaultField_eq, value]
            | some v? => cases v? with
              | none => simp only [n', Option.bind_eq_bind, Option.bind_some, Option.bind_none, defaultField_eq, value, id]
              | some v => exact (shape ⟨k, vs, zt, v, rfl, elem, value⟩).elim
    rw [this]
    refine (right_none fun ws vs z' o e r => ?_).does plain_array_new_default
    obtain ⟨zt, v, n, rfl, _, elem, value, _⟩ := only r
    exact shape ⟨n, ws, zt, v, e, elem, value⟩

end Wasm.Machine
