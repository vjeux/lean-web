import Wasm.Steps.Fields

/-!
# Many fields of an array

(spec 016 FR16)
-/

namespace Wasm.Machine

open Steps Types

variable {H : Host} {P : Profile} {c : Config}

/-! ## One field -/

/-- The state with other fields in the array `a`. -/
def withArr (z : State) (a : Nat) (type : DefType) (fields : List FieldVal) : State := ⟨{ z.store with ARRAYS := z.store.ARRAYS.set a ⟨type, fields⟩ }, z.frame⟩

theorem withArr_twice (z : State) (a : Nat) (type : DefType) (one two : List FieldVal) : withArr (withArr z a type one) a type two = withArr z a type two := by simp [withArr, List.set_set]

theorem withArr_same {a : Nat} {s : Arr} (g : c.store.arrays[a]? = some s) : withArr c.state a s.type s.fields.toList = c.state := by
  have h : (c.store.arrays.toList.map Arr.spec)[a]? = some s.spec := by rw [List.getElem?_map, Array.getElem?_toList, g]; rfl
  show (⟨{ c.store.spec with ARRAYS := (c.store.arrays.toList.map Arr.spec).set a s.spec }, c.frame.spec⟩ : State) = ⟨c.store.spec, c.frame.spec⟩
  have same {α : Type} {l : List α} {a : Nat} {x : α} (h : l[a]? = some x) : l.set a x = l := by
    obtain ⟨less, rfl⟩ := List.getElem?_eq_some_iff.mp h; exact List.set_getElem_self less
  rw [same h]; rfl

theorem state_field {a : Nat} {s : Arr} (g : c.store.arrays[a]? = some s) (vs : List Val) (i : Nat) (f : FieldVal) : ((c.put vs).withField a i f).state = withArr c.state a s.type (s.fields.set! i f).toList :=
  (state_arrays (c := c.put vs) g _).trans rfl

theorem state_all_fields {a : Nat} {s : Arr} (g : c.store.arrays[a]? = some s) (vs : List Val) (i : Nat) (part : Array FieldVal) : ((c.put vs).withFields a i part).state = withArr c.state a s.type (putEach s.fields i part).toList :=
  (state_arrays (c := c.put vs) g _).trans rfl

theorem withField_there {a : Nat} {s : Arr} (g : c.store.arrays[a]? = some s) (vs : List Val) (i : Nat) (f : FieldVal) : ((c.put vs).withField a i f).store.arrays[a]? = some ⟨s.type, s.fields.set! i f⟩ := by
  show (c.store.arrays.modify a _)[a]? = _
  rw [Array.getElem?_modify, ite_eq_left rfl, g]; rfl

theorem withField_other {a a' : Nat} {s : Arr} (g : c.store.arrays[a]? = some s) (other : a' ≠ a) (vs : List Val) (i : Nat) (f : FieldVal) : ((c.put vs).withField a' i f).store.arrays[a]? = some s := by
  show (c.store.arrays.modify a' _)[a]? = _
  rw [Array.getElem?_modify, ite_eq_right other, g]

/-- After a field of one array was written, another part of an array is as it was, also if it is the same array. -/
theorem other_fields {a_1 a_2 : Nat} {s_1 s_2 : Arr} (g₁ : c.store.arrays[a_1]? = some s_1) (g₂ : c.store.arrays[a_2]? = some s_2) {j : Nat} (less : j < s_1.fields.size) (f : FieldVal) (vs : List Val) :
    ∃ s', ((c.put vs).withField a_1 j f).store.arrays[a_2]? = some s' ∧ s'.fields.size = s_2.fields.size ∧ ∀ i n, j + 1 ≤ i ∨ i + n ≤ j → entries s'.fields i n = entries s_2.fields i n := by
  by_cases same : a_1 = a_2
  · subst same
    cases g₁.symm.trans g₂
    refine ⟨_, withField_there g₂ vs _ _, by simp, fun i n apart => ?_⟩
    simp only [entries]
    rw [refs_set _ _ _ less]
    exact part_splice (one := [_]) (by rw [Array.length_toList]; exact less) apart
  · exact ⟨s_2, withField_other g₂ same vs _ _, rfl, fun _ _ _ => rfl⟩

theorem set_field {x : Idx} {a : Nat} {s : Arr} {zt : StorageType} {v : Val} {f : FieldVal} (g : c.store.arrays[a]? = some s) (elem : c.element? x = some zt) (pack : Spec.packfield_ zt v = some f) {i : Num_ .I32} (less : nat32 i < s.fields.size) (vs : List Val) :
    arraySet c x (v :: .CONST .I32 i :: .REF_ARRAY_ADDR a :: vs) = some (.step ((c.put vs).withField a (nat32 i) f)) := by
  unfold arraySet
  simp only [int?_nat32, array?, Option.bind_eq_bind, Option.bind_some, arrayLength_eq, g, Option.map_some, elem, pack]
  rw [ite_eq_left less]

theorem get_field {sx? : Option Sx} {x : Idx} {a : Nat} {s : Arr} {zt : StorageType} {v : Val} {f : FieldVal} (g : c.store.arrays[a]? = some s) (elem : c.element? x = some zt) {i : Num_ .I32} (there : s.fields[nat32 i]? = some f) (unpack : Spec.unpackfield_ zt sx? f = some v) (vs : List Val) :
    arrayGet c sx? x (.CONST .I32 i :: .REF_ARRAY_ADDR a :: vs) = some (.step (c.put (v :: vs))) := by
  unfold arrayGet
  simp only [int?_nat32, array?, Option.bind_eq_bind, Option.bind_some, g, there, elem, unpack]

theorem plain_array_set {x : Idx} : Plain (.ARRAY_SET x) := ⟨rfl, by simp, fun b m => by cases b <;> simp [Around.wrap]⟩
theorem plain_array_get {sx? : Option Sx} {x : Idx} : Plain (.ARRAY_GET sx? x) := ⟨rfl, by simp, fun b m => by cases b <;> simp [Around.wrap]⟩
theorem plain_array_fill {x : Idx} : Plain (.ARRAY_FILL x) := ⟨rfl, by simp, fun b m => by cases b <;> simp [Around.wrap]⟩
theorem plain_array_copy {x_1 x_2 : Idx} : Plain (.ARRAY_COPY x_1 x_2) := ⟨rfl, by simp, fun b m => by cases b <;> simp [Around.wrap]⟩
theorem plain_array_init_elem {x y : Idx} : Plain (.ARRAY_INIT_ELEM x y) := ⟨rfl, by simp, fun b m => by cases b <;> simp [Around.wrap]⟩
theorem plain_array_init_data {x y : Idx} : Plain (.ARRAY_INIT_DATA x y) := ⟨rfl, by simp, fun b m => by cases b <;> simp [Around.wrap]⟩

/-- The value that an array is, or null. -/
def arrayVal : Option Nat → Val
  | none => .REF_NULL_ADDR
  | some a => .REF_ARRAY_ADDR a

theorem array?_iff {v : Val} {a? : Option Nat} : array? v = some a? ↔ v = arrayVal a? := by
  constructor
  · intro h; rcases array?_some h with ⟨rfl, rfl⟩ | ⟨a, rfl, rfl⟩ <;> rfl
  · rintro rfl; cases a? <;> rfl

theorem arrayVal_inj {a? b? : Option Nat} (h : arrayVal a? = arrayVal b?) : a? = b? := by cases a? <;> cases b? <;> cases h <;> rfl

/-- There is an array, and some of these places are beyond its end. -/
def beyondArray (c : Config) (a i n : Nat) : Bool := (c.arrayLength a).any (i + n > ·)

theorem beyondArray_iff {a i n : Nat} : beyondArray c a i n = true ↔ ∃ s, (Spec.s c.state).ARRAYS[a]? = some s ∧ i + n > s.FIELDS.length := by
  unfold beyondArray
  rw [arrayLength_eq, arrays_eq]
  cases c.store.arrays[a]? with
  | none => simp
  | some s => simp [Arr.spec]

theorem not_beyondArray {a : Nat} {s : Arr} (g : c.store.arrays[a]? = some s) (vs : List Val) (is : List Instr) {i n : Nat} (h : i + n ≤ s.fields.size) : ¬ beyondArray (c.with_ vs is) a i n = true := by
  show ¬ (c.arrayLength a).any _ = true
  rw [arrayLength_eq, g]; simp; omega

/-! ## `array.fill` -/

def fillingFields (c : Config) (x : Idx) (a? : Option Nat) (i : Num_ .I32) (w : Val) (k : Num_ .I32) : Option (List Instr) := match a? with
  | none => some [.TRAP]
  | some a =>
    if beyondArray c a (nat32 i) (nat32 k) then some [.TRAP]
    else if nat32 k = 0 then some []
    else if nat32 i + 1 < reach .I32 then some (valueCode [.REF_ARRAY_ADDR a, .CONST .I32 i, w] ++ [.ARRAY_SET x, .REF_ARRAY_ADDR a, following .I32 (nat32 i), w.toInstr, (i32 (nat32 k - 1)).toInstr, .ARRAY_FILL x])
    else none

theorem fill_field_lists {z z' : State} {a a' : Nat} {i k i' k' : Num_ .I32} {w w' : Val} {o o' : Instr}
    (e : (⟨z, [.REF_ARRAY_ADDR a, .CONST .I32 i, w.toInstr, .CONST .I32 k, o]⟩ : Wasm.Config) = ⟨z', [.REF_ARRAY_ADDR a', .CONST .I32 i', w'.toInstr, .CONST .I32 k', o']⟩) : z = z' ∧ a = a' ∧ i = i' ∧ k = k' ∧ o = o' := by
  obtain ⟨rfl, l⟩ := Wasm.Config.mk.inj e
  generalize w.toInstr = u at l
  generalize w'.toInstr = u' at l
  cases l; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem array_fill_only {x : Idx} {vs : List Val} {z' : State} {o : List Instr} (r : Redex H P.choices c.state vs (.ARRAY_FILL x) z' o) :
    ∃ (a? : Option Nat) (i : Num_ .I32) (w : Val) (k : Num_ .I32), vs = [arrayVal a?, .CONST .I32 i, w, .CONST .I32 k] ∧ z' = c.state ∧ fillingFields c x a? i w k = some o := by
  cases r with
  | array_fill_null => exact ⟨none, _, _, _, rfl, rfl, rfl⟩
  | array_fill_oob g over => exact ⟨some _, _, _, _, rfl, rfl, ite_eq_left (beyondArray_iff.mpr ⟨_, g, over⟩)⟩
  | array_fill_zero before zero =>
    refine ⟨some _, _, _, _, rfl, rfl, ?_⟩
    have zero : nat32 _ = 0 := zero
    unfold fillingFields
    simp only
    rw [ite_eq_right fun h => ?_, ite_eq_left zero]
    obtain ⟨_, g, over⟩ := beyondArray_iff.mp h
    exact before (.array_fill_oob g over)
  | array_fill_succ before next some_ less =>
    refine ⟨some _, _, _, _, rfl, rfl, ?_⟩
    have some_ : ¬ nat32 _ = 0 := Nat.one_le_iff_ne_zero.mp some_
    have next : uN.mk? 32 (nat32 _ + 1) = some _ := next
    have less : uN.mk? 32 (nat32 _ - 1) = some _ := less
    unfold fillingFields
    simp only
    rw [ite_eq_right fun h => ?_, ite_eq_right some_, ite_eq_left (mk_less32 next), i32_instr less, following32_instr next]
    · rfl
    · obtain ⟨_, g, over⟩ := beyondArray_iff.mp h
      exact before (.array_fill_oob g over)

theorem array_fill_has {x : Idx} {a? : Option Nat} {i : Num_ .I32} {w : Val} {k : Num_ .I32} {o : List Instr} (h : fillingFields c x a? i w k = some o) :
    Redex H P.choices c.state [arrayVal a?, .CONST .I32 i, w, .CONST .I32 k] (.ARRAY_FILL x) c.state o := by
  cases a? with
  | none => cases h; exact .array_fill_null
  | some a =>
    unfold fillingFields at h
    simp only at h
    by_cases over : beyondArray c a (nat32 i) (nat32 k) = true
    · rw [ite_eq_left over] at h
      obtain ⟨_, g, over⟩ := beyondArray_iff.mp over
      cases h; exact .array_fill_oob g over
    · rw [ite_eq_right over] at h
      by_cases zero : nat32 k = 0
      · rw [ite_eq_left zero] at h
        cases h
        refine .array_fill_zero (fun h => ?_) zero
        generalize e : (⟨c.state, [.REF_ARRAY_ADDR a, .CONST .I32 i, w.toInstr, .CONST .I32 k, .ARRAY_FILL x]⟩ : Wasm.Config) = C at h
        cases h with | array_fill_oob g over' => obtain ⟨rfl, rfl, rfl, rfl, _⟩ := fill_field_lists e; exact over (beyondArray_iff.mpr ⟨_, g, over'⟩)
      · rw [ite_eq_right zero] at h
        split at h
        · next near =>
          cases h
          have next : uN.mk? 32 (nat32 i + 1) = some _ := mk_some near
          have less := one_less k
          rw [i32_instr less, following32_instr next]
          refine .array_fill_succ (fun h => ?_) next (Nat.one_le_iff_ne_zero.mpr zero) less
          generalize e : (⟨c.state, [.REF_ARRAY_ADDR a, .CONST .I32 i, w.toInstr, .CONST .I32 k, .ARRAY_FILL x]⟩ : Wasm.Config) = C at h
          cases h with
          | array_fill_oob g over' => obtain ⟨rfl, rfl, rfl, rfl, _⟩ := fill_field_lists e; exact over (beyondArray_iff.mpr ⟨_, g, over'⟩)
          | array_fill_zero zero' => obtain ⟨_, _, _, rfl, _⟩ := fill_field_lists e; exact zero zero'
        · cases h

/-- What `array.fill` takes. -/
theorem fill_field_ops (vals : List Val) : (∃ (a? : Option Nat) (i : Num_ .I32) (w : Val) (k : Num_ .I32) (vs : List Val), vals = .CONST .I32 k :: w :: .CONST .I32 i :: arrayVal a? :: vs) ∨
    ∀ (a? : Option Nat) (i : Num_ .I32) (w : Val) (k : Num_ .I32) (vs : List Val), vals ≠ .CONST .I32 k :: w :: .CONST .I32 i :: arrayVal a? :: vs := by
  by_cases h : ∃ (a? : Option Nat) (i : Num_ .I32) (w : Val) (k : Num_ .I32) (vs : List Val), vals = .CONST .I32 k :: w :: .CONST .I32 i :: arrayVal a? :: vs
  · exact .inl h
  · exact .inr fun a? i w k vs e => h ⟨a?, i, w, k, vs, e⟩

theorem fillFieldsOne_eq {x : Idx} (a? : Option Nat) (i : Num_ .I32) (w : Val) (k : Num_ .I32) (vs : List Val) : fillFieldsOne c x (.CONST .I32 k :: w :: .CONST .I32 i :: arrayVal a? :: vs) = match a? with
    | none => c.trap .nullArray
    | some a =>
      if beyondArray c a (nat32 i) (nat32 k) then c.trap .arrayBounds
      else if nat32 k = 0 then some (.step (c.put vs))
      else if nat32 i + 1 < reach .I32 then some (.step (c.go (w :: .CONST .I32 i :: .REF_ARRAY_ADDR a :: vs) [.ARRAY_SET x, .REF_ARRAY_ADDR a, following .I32 (nat32 i), w.toInstr, (i32 (nat32 k - 1)).toInstr, .ARRAY_FILL x]))
      else none := by
  unfold fillFieldsOne
  simp only [int?_nat32, array?_iff.mpr rfl, Option.bind_eq_bind, Option.bind_some, i32_nat]
  cases a? <;> rfl

theorem fillFieldsOne_none {x : Idx} {vals : List Val} (no : ∀ (a? : Option Nat) (i : Num_ .I32) (w : Val) (k : Num_ .I32) (vs : List Val), vals ≠ .CONST .I32 k :: w :: .CONST .I32 i :: arrayVal a? :: vs) : fillFieldsOne c x vals = none := by
  unfold fillFieldsOne
  rcases vals with _ | ⟨n, _ | ⟨w, _ | ⟨i, _ | ⟨r, vs⟩⟩⟩⟩
  · rfl
  · rfl
  · rfl
  · rfl
  · cases h : int? n with
    | none => simp only [h, Option.bind_eq_bind, Option.bind_none]
    | some _ =>
      obtain ⟨k, rfl, _⟩ := int?_some h
      cases h' : int? i with
      | none => simp only [h, h', Option.bind_eq_bind, Option.bind_some, Option.bind_none]
      | some _ =>
        obtain ⟨i, rfl, _⟩ := int?_some h'
        cases h'' : array? r with
        | none => simp only [h, h', h'', Option.bind_eq_bind, Option.bind_some, Option.bind_none]
        | some a? => exact (no a? i w k vs (by rw [array?_iff.mp h''])).elim

/-- spec 016 FR16: one field of `array.fill`, as the rules take it. -/
theorem right_array_fill_one {x : Idx} : Right H P.choices c (.ARRAY_FILL x) (fillFieldsOne c x c.frame.vals) := by
  rcases fill_field_ops c.frame.vals with ⟨a?, i, w, k, vs, e⟩ | no
  · rw [e, fillFieldsOne_eq]
    refine right_says (vs := [arrayVal a?, .CONST .I32 i, w, .CONST .I32 k]) (below := vs) (o := fillingFields c x a? i w k) e (fun ws' vs' z' o' e' r => ?_) (fun o' h => array_fill_has h) ?_
    · obtain ⟨a', i', w', k', rfl, rfl, h⟩ := array_fill_only r
      rw [e] at e'
      generalize ha : arrayVal a? = va at e'
      cases e'
      cases arrayVal_inj ha
      exact ⟨rfl, rfl, h⟩
    · cases a? with
      | none => exact .trap _
      | some a =>
        unfold fillingFields
        simp only
        split
        · exact .trap _
        · split
          · exact .go [] []
          · split
            · exact .go [.REF_ARRAY_ADDR a, .CONST .I32 i, w] _
            · exact .none_
  · rw [fillFieldsOne_none no]
    refine right_none fun ws vs z' o e r => ?_
    obtain ⟨a?, i, w, k, rfl, _⟩ := array_fill_only r
    exact no a? i w k ws e

/-- Everything stays as it is, and nothing happens any more. -/
theorem through_end {a i : Nat} {s : Arr} {vs : List Val} {is : List Instr} {D : Config} (g : c.store.arrays[a]? = some s) (th : Through c (withArr c.state a s.type (splice s.fields.toList i [])) vs is D) : Must H P.choices (c.with_ vs is).spec D.spec := by
  rw [splice_nil, withArr_same g] at th
  rw [Through.spec (c := c) (D := c.with_ vs is) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ th]; exact .here

/-- A field that is written, and then others behind it. -/
theorem field_first {a : Nat} {s : Arr} (g : c.store.arrays[a]? = some s) (vs : List Val) {i : Nat} (f : FieldVal) (more : List FieldVal) (fits : i + 1 + more.length ≤ s.fields.size) :
    withArr ((c.put vs).withField a i f).state a s.type (splice (s.fields.set! i f).toList (i + 1) more) = withArr c.state a s.type (splice s.fields.toList i (f :: more)) := by
  rw [state_field g, withArr_twice, refs_set _ _ _ (by omega)]
  have l := Array.length_toList (xs := s.fields)
  have := splice_splice s.fields.toList [f] more (i := i) (by rw [List.length_singleton, l]; exact fits)
  rw [List.length_singleton] at this
  rw [this]; rfl

/-- **All of `array.fill`**: field by field. -/
theorem array_fill_loop {x : Idx} {a : Nat} {zt : StorageType} {w : Val} {f : FieldVal} (pack : Spec.packfield_ zt w = some f) {vs : List Val} {is : List Instr} : ∀ (n : Nat) (c : Config) (i : Nat) (s : Arr), TypesOf c.frame.home → c.element? x = some zt → c.store.arrays[a]? = some s → i + n ≤ s.fields.size → i + n < reach .I32 →
    ∀ D, Through c (withArr c.state a s.type (splice s.fields.toList i (List.replicate n f))) vs is D →
    Must H P.choices ((c.with_ (i32 n :: w :: i32 i :: .REF_ARRAY_ADDR a :: vs) is).taking (.ARRAY_FILL x)) D.spec := by
  intro n
  induction n with
  | zero =>
    intro c i s types elem g fits far D th
    obtain ⟨k, e, p⟩ := i32_less (n := 0) (reach_pos .I32)
    obtain ⟨j, e', p'⟩ := i32_less (n := i) (by omega)
    refine Right.on (right_array_fill_one (c := c.with_ (i32 0 :: w :: i32 i :: .REF_ARRAY_ADDR a :: vs) is)) plain_array_fill (c' := c.with_ vs is) ?_ (through_end g th)
    rw [e, e']
    show fillFieldsOne _ x (.CONST .I32 k :: w :: .CONST .I32 j :: arrayVal (some a) :: vs) = _
    rw [fillFieldsOne_eq]
    simp only
    rw [ite_eq_right (not_beyondArray g _ _ (by omega)), ite_eq_left p]; rfl
  | succ n ih =>
    intro c i s types elem g fits far D th
    obtain ⟨k, e, p⟩ := i32_less (n := n + 1) (by omega)
    obtain ⟨j, e', p'⟩ := i32_less (n := i) (by omega)
    let c₁ := (c.put vs).withField a i f
    refine Right.on (right_array_fill_one (c := c.with_ (i32 (n + 1) :: w :: i32 i :: .REF_ARRAY_ADDR a :: vs) is)) plain_array_fill
      (c' := c.with_ (w :: .CONST .I32 j :: .REF_ARRAY_ADDR a :: vs) ([.ARRAY_SET x, (Val.REF_ARRAY_ADDR a).toInstr, following .I32 i, w.toInstr, (i32 n).toInstr, .ARRAY_FILL x] ++ is)) ?_ ?_
    · rw [e, e']
      show fillFieldsOne _ x (.CONST .I32 k :: w :: .CONST .I32 j :: arrayVal (some a) :: vs) = _
      rw [fillFieldsOne_eq]
      simp only
      rw [ite_eq_right (not_beyondArray g _ _ (by omega)), ite_eq_right (by omega), ite_eq_left (by omega), p, p', Nat.add_sub_cancel]; rfl
    · let c₂ := c.with_ (w :: .CONST .I32 j :: .REF_ARRAY_ADDR a :: vs) ([(Val.REF_ARRAY_ADDR a).toInstr, following .I32 i, w.toInstr, (i32 n).toInstr, .ARRAY_FILL x] ++ is)
      refine Right.on (c := c₂) (right_array_set (c := c₂) types) plain_array_set (set_field (c := c₂) (i := j) g elem pack (by omega) vs) ?_
      have next : ((c₂.put vs).withField a (nat32 j) f).spec = (c₁.with_ (i32 n :: w :: i32 (i + 1) :: .REF_ARRAY_ADDR a :: vs) is).taking (.ARRAY_FILL x) := by
        rw [p']
        show (c₁.with_ vs ((Val.REF_ARRAY_ADDR a).toInstr :: (i32 (i + 1)).toInstr :: w.toInstr :: (i32 n).toInstr :: .ARRAY_FILL x :: is)).spec = _
        rw [value_next, value_next, value_next, value_next, instr_next]
      rw [next]
      refine ih c₁ (i + 1) _ types elem (withField_there g vs _ _) (by simp; omega) (by omega) D ?_
      have same := field_first g vs (i := i) f (List.replicate n f) (by rw [List.length_replicate]; omega)
      exact ⟨th.state.trans same.symm, th.vals, th.code, th.arity, th.blocks, th.callers⟩

theorem through_fields {a : Nat} {s : Arr} (g : c.store.arrays[a]? = some s) (vs : List Val) (i : Nat) (part : Array FieldVal) (fits : i + part.size ≤ s.fields.size) :
    Through c (withArr c.state a s.type (splice s.fields.toList i part.toList)) vs c.frame.code ((c.put vs).withFields a i part) :=
  ⟨by rw [state_all_fields g, putEach_eq fits], rfl, rfl, rfl, rfl, rfl⟩

/-- spec 016 FR16: `array.fill`. -/
theorem does_array_fill (t : TypesOf c.frame.home) {x : Idx} : Does H P.choices (c.taking (.ARRAY_FILL x)) (match fillFields c x c.frame.vals with
    | some (a, i, f, n, vs) => writeFields c (a, i, Array.replicate n f, vs)
    | none => fillFieldsOne c x c.frame.vals) := by
  cases all : fillFields c x c.frame.vals with
  | none => exact right_array_fill_one.does plain_array_fill
  | some p =>
    obtain ⟨a, i, f, n, vs⟩ := p
    obtain ⟨k, w, j, s, zt, e, g, elem, pack, rfl, rfl, fits, far⟩ : ∃ (k : Num_ .I32) (w : Val) (j : Num_ .I32) (s : Arr) (zt : StorageType), c.frame.vals = .CONST .I32 k :: w :: .CONST .I32 j :: .REF_ARRAY_ADDR a :: vs ∧
        c.store.arrays[a]? = some s ∧ c.element? x = some zt ∧ Spec.packfield_ zt w = some f ∧ nat32 j = i ∧ nat32 k = n ∧ i + n ≤ s.fields.size ∧ i + n < reach .I32 := by
      unfold fillFields at all
      split at all
      · next v₁ w v₂ a' vs' e =>
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at all
        obtain ⟨_, h₁, _, h₂, _, h₃, _, h₄, _, h₅, all⟩ := all
        obtain ⟨k, rfl, rfl⟩ := int?_some h₁
        obtain ⟨j, rfl, rfl⟩ := int?_some h₂
        obtain ⟨s, g, rfl⟩ := Option.map_eq_some_iff.mp h₃
        split at all
        · next ok => cases all; exact ⟨k, w, j, s, _, e, g, h₄, h₅, rfl, rfl, ok.1, ok.2⟩
        · cases all
      · cases all
    refine does_all rfl ?_ ⟨rfl, rfl, rfl, rfl⟩
    rw [taking_eq e, ← i32_nat k, ← i32_nat j]
    refine array_fill_loop pack (nat32 k) c (nat32 j) s t elem g fits far _ ?_
    have := through_fields g vs (nat32 j) (Array.replicate (nat32 k) f) (by simpa using fits)
    rw [Array.toList_replicate] at this; exact this

/-! ## `array.init_elem` -/

/-- There is a segment, and some of these places are beyond its end. -/
def beyondElem (c : Config) (y : Idx) (j n : Nat) : Bool := (elem? c y).any fun (_, size) => j + n > size

theorem beyondElem_iff {y : Idx} {j n : Nat} : beyondElem c y j n = true ↔ ∃ d, Spec.elem c.state y = some d ∧ j + n > d.REFS.length := by
  unfold beyondElem
  rw [elem?_eq, elem_eq]
  cases c.elements? y with
  | none => simp
  | some q => simp [length_elem]

def initingElem (c : Config) (x y : Idx) (a? : Option Nat) (i j k : Num_ .I32) : Option (List Instr) := match a? with
  | none => some [.TRAP]
  | some a =>
    if beyondArray c a (nat32 i) (nat32 k) then some [.TRAP]
    else if beyondElem c y (nat32 j) (nat32 k) then some [.TRAP]
    else if nat32 k = 0 then some []
    else if nat32 i + 1 < reach .I32 ∧ nat32 j + 1 < reach .I32 then ((c.elements? y).bind fun p => p.2.refs[nat32 j]?).map fun r =>
      valueCode [.REF_ARRAY_ADDR a, .CONST .I32 i, r.toVal] ++ [.ARRAY_SET x, .REF_ARRAY_ADDR a, following .I32 (nat32 i), following .I32 (nat32 j), (i32 (nat32 k - 1)).toInstr, .ARRAY_INIT_ELEM x y]
    else none

theorem init_field_lists {z z' : State} {a a' : Nat} {i j k i' j' k' : Num_ .I32} {o o' : Instr}
    (e : (⟨z, [.REF_ARRAY_ADDR a, .CONST .I32 i, .CONST .I32 j, .CONST .I32 k, o]⟩ : Wasm.Config) = ⟨z', [.REF_ARRAY_ADDR a', .CONST .I32 i', .CONST .I32 j', .CONST .I32 k', o']⟩) : z = z' ∧ a = a' ∧ i = i' ∧ j = j' ∧ k = k' ∧ o = o' := by
  cases e; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem array_init_elem_only {x y : Idx} {vs : List Val} {z' : State} {o : List Instr} (r : Redex H P.choices c.state vs (.ARRAY_INIT_ELEM x y) z' o) :
    ∃ (a? : Option Nat) (i j k : Num_ .I32), vs = [arrayVal a?, .CONST .I32 i, .CONST .I32 j, .CONST .I32 k] ∧ z' = c.state ∧ (initingElem c x y a? i j k = some o ∨ ∃ a, a? = some a ∧ o = [.TRAP] ∧ beyondElem c y (nat32 j) (nat32 k) = true) := by
  cases r with
  | array_init_elem_null => exact ⟨none, _, _, _, rfl, rfl, .inl rfl⟩
  | array_init_elem_oob1 g over => exact ⟨some _, _, _, _, rfl, rfl, .inl (ite_eq_left (beyondArray_iff.mpr ⟨_, g, over⟩))⟩
  | array_init_elem_oob2 g over => exact ⟨some _, _, _, _, rfl, rfl, .inr ⟨_, rfl, rfl, beyondElem_iff.mpr ⟨_, g, over⟩⟩⟩
  | array_init_elem_zero before zero =>
    refine ⟨some _, _, _, _, rfl, rfl, .inl ?_⟩
    have zero : nat32 _ = 0 := zero
    unfold initingElem
    simp only
    rw [ite_eq_right fun h => ?_, ite_eq_right fun h => ?_, ite_eq_left zero]
    · obtain ⟨_, g, over⟩ := beyondElem_iff.mp h; exact before (.array_init_elem_oob2 g over)
    · obtain ⟨_, g, over⟩ := beyondArray_iff.mp h; exact before (.array_init_elem_oob1 g over)
  | array_init_elem_succ before g there next next' some_ less =>
    refine ⟨some _, _, _, _, rfl, rfl, .inl ?_⟩
    have some_ : ¬ nat32 _ = 0 := Nat.one_le_iff_ne_zero.mp some_
    have next : uN.mk? 32 (nat32 _ + 1) = some _ := next
    have next' : uN.mk? 32 (nat32 _ + 1) = some _ := next'
    have less : uN.mk? 32 (nat32 _ - 1) = some _ := less
    unfold initingElem
    simp only
    rw [ite_eq_right fun h => ?_, ite_eq_right fun h => ?_, ite_eq_right some_, ite_eq_left ⟨mk_less32 next, mk_less32 next'⟩, i32_instr less, following32_instr next, following32_instr next']
    · rw [elem_eq] at g
      obtain ⟨p, e, rfl⟩ := Option.map_eq_some_iff.mp g
      have there : p.2.refs[nat32 _]? = some _ := Array.getElem?_toList.symm.trans there
      rw [e, Option.bind_some, there, Option.map_some]
      show some [_, _, Val.toInstr _, _, _, _, _, _, _] = _
      rw [code_one_ref]; rfl
    · obtain ⟨_, g, over⟩ := beyondElem_iff.mp h; exact before (.array_init_elem_oob2 g over)
    · obtain ⟨_, g, over⟩ := beyondArray_iff.mp h; exact before (.array_init_elem_oob1 g over)

/-- Of both traps there is one answer. -/
theorem array_init_elem_one {x y : Idx} {a? : Option Nat} {i j k : Num_ .I32} {o : List Instr} (h : initingElem c x y a? i j k = some o ∨ ∃ a, a? = some a ∧ o = [.TRAP] ∧ beyondElem c y (nat32 j) (nat32 k) = true) : initingElem c x y a? i j k = some o := by
  rcases h with h | ⟨a, rfl, rfl, over⟩
  · exact h
  · unfold initingElem
    simp only
    split <;> first | rfl | rw [ite_eq_left over]

theorem array_init_elem_has {x y : Idx} {a? : Option Nat} {i j k : Num_ .I32} {o : List Instr} (h : initingElem c x y a? i j k = some o) :
    Redex H P.choices c.state [arrayVal a?, .CONST .I32 i, .CONST .I32 j, .CONST .I32 k] (.ARRAY_INIT_ELEM x y) c.state o := by
  cases a? with
  | none => cases h; exact .array_init_elem_null
  | some a =>
    unfold initingElem at h
    simp only at h
    by_cases over₁ : beyondArray c a (nat32 i) (nat32 k) = true
    · rw [ite_eq_left over₁] at h
      obtain ⟨_, g, over⟩ := beyondArray_iff.mp over₁
      cases h; exact .array_init_elem_oob1 g over
    · rw [ite_eq_right over₁] at h
      by_cases over₂ : beyondElem c y (nat32 j) (nat32 k) = true
      · rw [ite_eq_left over₂] at h
        obtain ⟨_, g, over⟩ := beyondElem_iff.mp over₂
        cases h; exact .array_init_elem_oob2 g over
      · rw [ite_eq_right over₂] at h
        by_cases zero : nat32 k = 0
        · rw [ite_eq_left zero] at h
          cases h
          refine .array_init_elem_zero (fun h => ?_) zero
          generalize e : (⟨c.state, [.REF_ARRAY_ADDR a, .CONST .I32 i, .CONST .I32 j, .CONST .I32 k, .ARRAY_INIT_ELEM x y]⟩ : Wasm.Config) = C at h
          cases h with
          | array_init_elem_oob1 g over => obtain ⟨rfl, rfl, rfl, rfl, rfl, _⟩ := init_field_lists e; exact over₁ (beyondArray_iff.mpr ⟨_, g, over⟩)
          | array_init_elem_oob2 g over => obtain ⟨rfl, rfl, rfl, rfl, rfl, e'⟩ := init_field_lists e; obtain ⟨rfl, rfl⟩ := Instr.ARRAY_INIT_ELEM.inj e'; exact over₂ (beyondElem_iff.mpr ⟨_, g, over⟩)
        · rw [ite_eq_right zero] at h
          split at h
          · next near =>
            obtain ⟨r, there, rfl⟩ := Option.map_eq_some_iff.mp h
            obtain ⟨p, seg, there⟩ := Option.bind_eq_some_iff.mp there
            have next : uN.mk? 32 (nat32 i + 1) = some _ := mk_some near.1
            have next' : uN.mk? 32 (nat32 j + 1) = some _ := mk_some near.2
            have less := one_less k
            show Redex H P.choices c.state _ _ _ [_, _, r.toVal.toInstr, _, _, _, _, _, _]
            rw [i32_instr less, following32_instr next, following32_instr next', code_one_ref]
            refine .array_init_elem_succ (fun h => ?_) (by rw [elem_eq, seg]; rfl) (Array.getElem?_toList.trans there) next next' (Nat.one_le_iff_ne_zero.mpr zero) less
            generalize e : (⟨c.state, [.REF_ARRAY_ADDR a, .CONST .I32 i, .CONST .I32 j, .CONST .I32 k, .ARRAY_INIT_ELEM x y]⟩ : Wasm.Config) = C at h
            cases h with
            | array_init_elem_oob1 g over => obtain ⟨rfl, rfl, rfl, rfl, rfl, _⟩ := init_field_lists e; exact over₁ (beyondArray_iff.mpr ⟨_, g, over⟩)
            | array_init_elem_oob2 g over => obtain ⟨rfl, rfl, rfl, rfl, rfl, e'⟩ := init_field_lists e; obtain ⟨rfl, rfl⟩ := Instr.ARRAY_INIT_ELEM.inj e'; exact over₂ (beyondElem_iff.mpr ⟨_, g, over⟩)
            | array_init_elem_zero zero' => obtain ⟨_, _, _, _, rfl, _⟩ := init_field_lists e; exact zero zero'
          · cases h

/-- What `array.init_elem` and `array.init_data` take. -/
theorem init_field_ops (vals : List Val) : (∃ (a? : Option Nat) (i j k : Num_ .I32) (vs : List Val), vals = .CONST .I32 k :: .CONST .I32 j :: .CONST .I32 i :: arrayVal a? :: vs) ∨
    ∀ (a? : Option Nat) (i j k : Num_ .I32) (vs : List Val), vals ≠ .CONST .I32 k :: .CONST .I32 j :: .CONST .I32 i :: arrayVal a? :: vs := by
  by_cases h : ∃ (a? : Option Nat) (i j k : Num_ .I32) (vs : List Val), vals = .CONST .I32 k :: .CONST .I32 j :: .CONST .I32 i :: arrayVal a? :: vs
  · exact .inl h
  · exact .inr fun a? i j k vs e => h ⟨a?, i, j, k, vs, e⟩

theorem initElemOne_eq {x y : Idx} (a? : Option Nat) (i j k : Num_ .I32) (vs : List Val) : initElemOne c x y (.CONST .I32 k :: .CONST .I32 j :: .CONST .I32 i :: arrayVal a? :: vs) = match a? with
    | none => c.trap .nullArray
    | some a =>
      if beyondArray c a (nat32 i) (nat32 k) then c.trap .arrayBounds
      else if beyondElem c y (nat32 j) (nat32 k) then c.trap .elemBounds
      else if nat32 k = 0 then some (.step (c.put vs))
      else if nat32 i + 1 < reach .I32 ∧ nat32 j + 1 < reach .I32 then ((c.elements? y).bind fun p => p.2.refs[nat32 j]?).map fun r =>
        .step (c.go (r.toVal :: .CONST .I32 i :: .REF_ARRAY_ADDR a :: vs) [.ARRAY_SET x, .REF_ARRAY_ADDR a, following .I32 (nat32 i), following .I32 (nat32 j), (i32 (nat32 k - 1)).toInstr, .ARRAY_INIT_ELEM x y])
      else none := by
  unfold initElemOne
  simp only [int?_nat32, array?_iff.mpr rfl, Option.bind_eq_bind, Option.bind_some, i32_nat]
  cases a? with
  | none => rfl
  | some a =>
    have last {f : Ref → Next} : (c.frame.home.elems[y.toNat]?).bind (fun b => (c.store.elems[b]?).bind fun d => (d.refs[nat32 j]?).bind fun r => some (f r)) = ((c.elements? y).bind fun p => p.2.refs[nat32 j]?).map f := by
      unfold Config.elements?
      cases c.frame.home.elems[y.toNat]? with
      | none => rfl
      | some b =>
        simp only [Option.bind_some]
        cases c.store.elems[b]? with
        | none => rfl
        | some d => simp only [Option.bind_some, Option.map_some]; cases d.refs[nat32 j]? <;> rfl
    simp only
    rw [← last]; rfl

theorem initElemOne_none {x y : Idx} {vals : List Val} (no : ∀ (a? : Option Nat) (i j k : Num_ .I32) (vs : List Val), vals ≠ .CONST .I32 k :: .CONST .I32 j :: .CONST .I32 i :: arrayVal a? :: vs) : initElemOne c x y vals = none := by
  unfold initElemOne
  rcases vals with _ | ⟨n, _ | ⟨j, _ | ⟨i, _ | ⟨r, vs⟩⟩⟩⟩
  · rfl
  · rfl
  · rfl
  · rfl
  · cases h : int? n with
    | none => simp only [h, Option.bind_eq_bind, Option.bind_none]
    | some _ =>
      obtain ⟨k, rfl, _⟩ := int?_some h
      cases h₂ : int? j with
      | none => simp only [h, h₂, Option.bind_eq_bind, Option.bind_some, Option.bind_none]
      | some _ =>
        obtain ⟨j, rfl, _⟩ := int?_some h₂
        cases h' : int? i with
        | none => simp only [h, h', h₂, Option.bind_eq_bind, Option.bind_some, Option.bind_none]
        | some _ =>
          obtain ⟨i, rfl, _⟩ := int?_some h'
          cases h'' : array? r with
          | none => simp only [h, h', h₂, h'', Option.bind_eq_bind, Option.bind_some, Option.bind_none]
          | some a? => exact (no a? i j k vs (by rw [array?_iff.mp h''])).elim

/-- spec 016 FR16: one field of `array.init_elem`, as the rules take it. -/
theorem right_array_init_elem_one {x y : Idx} : Right H P.choices c (.ARRAY_INIT_ELEM x y) (initElemOne c x y c.frame.vals) := by
  rcases init_field_ops c.frame.vals with ⟨a?, i, j, k, vs, e⟩ | no
  · rw [e, initElemOne_eq]
    refine right_says (vs := [arrayVal a?, .CONST .I32 i, .CONST .I32 j, .CONST .I32 k]) (below := vs) (o := initingElem c x y a? i j k) e (fun ws' vs' z' o' e' r => ?_) (fun o' h => array_init_elem_has h) ?_
    · obtain ⟨a', i', j', k', rfl, rfl, h⟩ := array_init_elem_only r
      rw [e] at e'
      generalize ha : arrayVal a? = va at e'
      cases e'
      cases arrayVal_inj ha
      exact ⟨rfl, rfl, array_init_elem_one h⟩
    · cases a? with
      | none => exact .trap _
      | some a =>
        unfold initingElem
        simp only
        split
        · exact .trap _
        · split
          · exact .trap _
          · split
            · exact .go [] []
            · split
              · cases (c.elements? y).bind fun p => p.2.refs[nat32 j]? with
                | none => exact .none_
                | some r => exact .go [.REF_ARRAY_ADDR a, .CONST .I32 i, r.toVal] _
              · exact .none_
  · rw [initElemOne_none no]
    refine right_none fun ws vs z' o e r => ?_
    obtain ⟨a?, i, j, k, rfl, _⟩ := array_init_elem_only r
    exact no a? i j k ws e

theorem map_entries {α β : Type} (f : α → β) (xs : Array α) {j n : Nat} : (entries xs j n).map f = entries (xs.map f) j n := by simp [entries, List.map_take, List.map_drop]

/-- **All of `array.init_elem`**: field by field. -/
theorem array_init_elem_loop {x y : Idx} {a : Nat} {zt : StorageType} (whole : isPacked zt = false) {vs : List Val} {is : List Instr} : ∀ (n : Nat) (c : Config) (i j : Nat) (s : Arr) (p : Nat × Elem), TypesOf c.frame.home → c.element? x = some zt → c.store.arrays[a]? = some s →
    c.elements? y = some p → i + n ≤ s.fields.size → j + n ≤ p.2.refs.size → i + n < reach .I32 → j + n < reach .I32 →
    ∀ D, Through c (withArr c.state a s.type (splice s.fields.toList i ((entries p.2.refs j n).map Ref.toFieldVal))) vs is D →
    Must H P.choices ((c.with_ (i32 n :: i32 j :: i32 i :: .REF_ARRAY_ADDR a :: vs) is).taking (.ARRAY_INIT_ELEM x y)) D.spec := by
  intro n
  have inside (c : Config) (p : Nat × Elem) (seg : c.elements? y = some p) (vs : List Val) (is : List Instr) {j n : Nat} (h : j + n ≤ p.2.refs.size) : ¬ beyondElem (c.with_ vs is) y j n = true := by
    show ¬ (elem? c y).any _ = true
    rw [elem?_eq, seg]; simp; omega
  induction n with
  | zero =>
    intro c i j s p types elem g seg fits₁ fits₂ far₁ far₂ D th
    obtain ⟨k, e, pk⟩ := i32_less (n := 0) (reach_pos .I32)
    obtain ⟨i', e', p'⟩ := i32_less (n := i) (by omega)
    obtain ⟨j', e'', p''⟩ := i32_less (n := j) (by omega)
    refine Right.on (right_array_init_elem_one (c := c.with_ (i32 0 :: i32 j :: i32 i :: .REF_ARRAY_ADDR a :: vs) is)) plain_array_init_elem (c' := c.with_ vs is) ?_ (through_end (i := i) g (by rw [show entries p.2.refs j 0 = [] by simp [entries]] at th; exact th))
    rw [e, e', e'']
    show initElemOne _ x y (.CONST .I32 k :: .CONST .I32 j' :: .CONST .I32 i' :: arrayVal (some a) :: vs) = _
    rw [initElemOne_eq]
    simp only
    rw [ite_eq_right (not_beyondArray g _ _ (by omega)), ite_eq_right (inside c p seg _ _ (by omega)), ite_eq_left pk]; rfl
  | succ n ih =>
    intro c i j s p types elem g seg fits₁ fits₂ far₁ far₂ D th
    obtain ⟨k, e, pk⟩ := i32_less (n := n + 1) (by omega)
    obtain ⟨i', e', p'⟩ := i32_less (n := i) (by omega)
    obtain ⟨j', e'', p''⟩ := i32_less (n := j) (by omega)
    have less₂ : j < p.2.refs.size := by omega
    have there : p.2.refs[j]? = some p.2.refs[j] := Array.getElem?_eq_getElem less₂
    generalize p.2.refs[j] = r at there
    have pack : Spec.packfield_ zt r.toVal = some r.toFieldVal := by rw [packed_ref, whole]; rfl
    let c₁ := (c.put vs).withField a i r.toFieldVal
    refine Right.on (right_array_init_elem_one (c := c.with_ (i32 (n + 1) :: i32 j :: i32 i :: .REF_ARRAY_ADDR a :: vs) is)) plain_array_init_elem
      (c' := c.with_ (r.toVal :: .CONST .I32 i' :: .REF_ARRAY_ADDR a :: vs) ([.ARRAY_SET x, (Val.REF_ARRAY_ADDR a).toInstr, following .I32 i, following .I32 j, (i32 n).toInstr, .ARRAY_INIT_ELEM x y] ++ is)) ?_ ?_
    · rw [e, e', e'']
      show initElemOne _ x y (.CONST .I32 k :: .CONST .I32 j' :: .CONST .I32 i' :: arrayVal (some a) :: vs) = _
      have seg' : (c.with_ (.CONST .I32 k :: .CONST .I32 j' :: .CONST .I32 i' :: .REF_ARRAY_ADDR a :: vs) is).elements? y = some p := seg
      rw [initElemOne_eq]
      simp only
      rw [ite_eq_right (not_beyondArray g _ _ (by omega)), ite_eq_right (inside c p seg _ _ (by omega)), ite_eq_right (by omega), ite_eq_left (by omega), seg', Option.bind_some, p'', there, Option.map_some, pk, p', Nat.add_sub_cancel]; rfl
    · let c₂ := c.with_ (r.toVal :: .CONST .I32 i' :: .REF_ARRAY_ADDR a :: vs) ([(Val.REF_ARRAY_ADDR a).toInstr, following .I32 i, following .I32 j, (i32 n).toInstr, .ARRAY_INIT_ELEM x y] ++ is)
      refine Right.on (c := c₂) (right_array_set (c := c₂) types) plain_array_set (set_field (c := c₂) (i := i') g elem pack (by omega) vs) ?_
      have next : ((c₂.put vs).withField a (nat32 i') r.toFieldVal).spec = (c₁.with_ (i32 n :: i32 (j + 1) :: i32 (i + 1) :: .REF_ARRAY_ADDR a :: vs) is).taking (.ARRAY_INIT_ELEM x y) := by
        rw [p']
        show (c₁.with_ vs ((Val.REF_ARRAY_ADDR a).toInstr :: (i32 (i + 1)).toInstr :: (i32 (j + 1)).toInstr :: (i32 n).toInstr :: .ARRAY_INIT_ELEM x y :: is)).spec = _
        rw [value_next, value_next, value_next, value_next, instr_next]
      rw [next]
      refine ih c₁ (i + 1) (j + 1) _ p types elem (withField_there g vs _ _) seg (by simp; omega) (by omega) (by omega) (by omega) D ?_
      have l := length_entries (refs := p.2.refs) (i := j + 1) (n := n) (by omega)
      have same := field_first g vs (i := i) r.toFieldVal ((entries p.2.refs (j + 1) n).map Ref.toFieldVal) (by rw [List.length_map, l]; omega)
      have all : (entries p.2.refs j (n + 1)).map Ref.toFieldVal = r.toFieldVal :: (entries p.2.refs (j + 1) n).map Ref.toFieldVal := by
        rw [entries, entries, part_cons (by rw [Array.getElem?_toList]; exact there), List.map_cons]
      rw [all] at th
      exact ⟨th.state.trans same.symm, th.vals, th.code, th.arity, th.blocks, th.callers⟩

/-- spec 016 FR16: `array.init_elem`. -/
theorem does_array_init_elem (t : TypesOf c.frame.home) {x y : Idx} : Does H P.choices (c.taking (.ARRAY_INIT_ELEM x y)) (match initElem c x y c.frame.vals with
    | some all => writeFields c all
    | none => initElemOne c x y c.frame.vals) := by
  cases all : initElem c x y c.frame.vals with
  | none => exact right_array_init_elem_one.does plain_array_init_elem
  | some q =>
    obtain ⟨a, i, part, vs⟩ := q
    obtain ⟨k, j', i', s, zt, p, e, g, elem, seg, whole, rfl, rfl, fits₁, fits₂, far₁, far₂⟩ : ∃ (k j' i' : Num_ .I32) (s : Arr) (zt : StorageType) (p : Nat × Elem), c.frame.vals = .CONST .I32 k :: .CONST .I32 j' :: .CONST .I32 i' :: .REF_ARRAY_ADDR a :: vs ∧
        c.store.arrays[a]? = some s ∧ c.element? x = some zt ∧ c.elements? y = some p ∧ isPacked zt = false ∧ nat32 i' = i ∧ part = (p.2.refs.extract (nat32 j') (nat32 j' + nat32 k)).map Ref.toFieldVal ∧
        i + nat32 k ≤ s.fields.size ∧ nat32 j' + nat32 k ≤ p.2.refs.size ∧ i + nat32 k < reach .I32 ∧ nat32 j' + nat32 k < reach .I32 := by
      unfold initElem at all
      split at all
      · next v₁ v₂ v₃ a' vs' e =>
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at all
        obtain ⟨_, h₁, _, h₂, _, h₃, _, h₄, _, h₅, b, h₆, d, h₇, all⟩ := all
        obtain ⟨k, rfl, rfl⟩ := int?_some h₁
        obtain ⟨j', rfl, rfl⟩ := int?_some h₂
        obtain ⟨i', rfl, rfl⟩ := int?_some h₃
        obtain ⟨s, g, rfl⟩ := Option.map_eq_some_iff.mp h₄
        split at all
        · next ok => cases all; exact ⟨k, j', i', s, _, (b, d), e, g, h₅, by unfold Config.elements?; rw [h₆, Option.bind_some, h₇]; rfl, by simpa using ok.2.2, rfl, rfl, ok.1.1, ok.1.2, ok.2.1.1, ok.2.1.2⟩
        · cases all
      · cases all
    refine does_all rfl ?_ ⟨rfl, rfl, rfl, rfl⟩
    rw [taking_eq e, ← i32_nat k, ← i32_nat j', ← i32_nat i']
    refine array_init_elem_loop whole (nat32 k) c (nat32 i') (nat32 j') s p t elem g seg fits₁ fits₂ far₁ far₂ _ ?_
    have := through_fields g vs (nat32 i') ((p.2.refs.extract (nat32 j') (nat32 j' + nat32 k)).map Ref.toFieldVal) (by rw [Array.size_map, size_entries fits₂]; exact fits₁)
    rw [Array.toList_map, entries_extract] at this; exact this

/-! ## `array.init_data` -/

/-- There is a segment, and some of these places, each as wide as a field, are beyond its end. -/
def beyondData (c : Config) (x y : Idx) (j n : Nat) : Bool := (fieldBytes c x).any fun w => (data? c y).any fun (_, size) => j + n * w > size

theorem fieldBytes_eq (x : Idx) : fieldBytes c x = ((c.element? x).bind Spec.zsize).map (· / 8) := by
  unfold fieldBytes
  simp only [Option.bind_eq_bind]
  cases c.element? x with
  | none => rfl
  | some zt => simp only [Option.bind_some]; cases Spec.zsize zt <;> rfl

theorem any_some {α : Type} {o : Option α} {f : α → Bool} (h : o.any f = true) : ∃ a, o = some a ∧ f a = true := by
  cases o with
  | none => cases h
  | some a => exact ⟨a, rfl, h⟩

theorem beyondData_iff (t : TypesOf c.frame.home) {x y : Idx} {j n : Nat} : beyondData c x y j n = true ↔ ∃ dt m zt N d, Spec.type c.state x = some dt ∧ Spec.Expand dt (.ARRAY (.mk m zt)) ∧ Spec.zsize zt = some N ∧ Spec.data c.state y = some d ∧
    (j : Rat) + ((n * N : Nat) : Rat) / 8 > (d.BYTES.length : Rat) := by
  unfold beyondData
  rw [fieldBytes_eq, data?_eq, data_eq]
  constructor
  · intro h
    obtain ⟨w, e₁, h⟩ := any_some h
    obtain ⟨⟨_, size⟩, e₂, h⟩ := any_some h
    obtain ⟨N, found, rfl⟩ := Option.map_eq_some_iff.mp e₁
    obtain ⟨zt, elem, size'⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨⟨b, s⟩, seg, e₂⟩ := Option.map_eq_some_iff.mp e₂
    cases e₂
    obtain ⟨dt, m, type, exp⟩ := (array_type t).mp elem
    refine ⟨dt, m, zt, N, _, type, exp, size', by rw [seg]; rfl, ?_⟩
    rw [show (DataInst.mk (bytesIn s)).BYTES.length = s.size from length_bytesIn s]
    exact (bits_over (zsize_whole size')).mpr (by simpa using h)
  · rintro ⟨dt, m, zt, N, d, type, exp, size, g, over⟩
    obtain ⟨⟨b, s⟩, seg, rfl⟩ := Option.map_eq_some_iff.mp g
    rw [show (DataInst.mk (bytesIn s)).BYTES.length = s.size from length_bytesIn s] at over
    have over := (bits_over (zsize_whole size)).mp over
    rw [(array_type t).mpr ⟨dt, m, type, exp⟩, seg]
    simp [size]; omega

/-- What the rule reads for one field. -/
def initingData (c : Config) (x y : Idx) (a? : Option Nat) (i j k : Num_ .I32) : Option (List Instr) := match a? with
  | none => some [.TRAP]
  | some a =>
    if beyondArray c a (nat32 i) (nat32 k) then some [.TRAP]
    else if beyondData c x y (nat32 j) (nat32 k) then some [.TRAP]
    else if nat32 k = 0 then some []
    else (c.element? x).bind fun zt => (fieldBytes c x).bind fun w => (c.segment? y).bind fun p =>
      if nat32 j + w ≤ p.2.size ∧ nat32 i + 1 < reach .I32 ∧ nat32 j + w < reach .I32 then (valueAt p.2 (nat32 j) zt).map fun v =>
        valueCode [.REF_ARRAY_ADDR a, .CONST .I32 i, v] ++ [.ARRAY_SET x, .REF_ARRAY_ADDR a, following .I32 (nat32 i), (i32 (nat32 j + w)).toInstr, (i32 (nat32 k - 1)).toInstr, .ARRAY_INIT_DATA x y]
      else none

theorem next_place {j N n : Nat} (whole : 8 ∣ N) : Rat.toNat? ((j : Rat) + (N : Rat) / 8) = some n ↔ n = j + N / 8 := by
  have : (N : Rat) / 8 = ((N / 8 : Nat) : Rat) := by
    obtain ⟨q, rfl⟩ := whole
    have : ((8 * q : Nat) : Rat) / 8 = (q : Rat) := by rw [Rat.natCast_mul, Rat.mul_comm]; exact Rat.mul_div_cancel (by decide : ((8 : Nat) : Rat) ≠ 0)
    rw [this, Nat.mul_div_cancel_left q (by decide)]
  rw [this, ← Rat.natCast_add, toNat?_nat]
  exact ⟨fun h => (Option.some.inj h).symm, fun h => by rw [h]⟩

theorem array_init_data_only (t : TypesOf c.frame.home) {x y : Idx} {vs : List Val} {z' : State} {o : List Instr} (r : Redex H P.choices c.state vs (.ARRAY_INIT_DATA x y) z' o) :
    ∃ (a? : Option Nat) (i j k : Num_ .I32), vs = [arrayVal a?, .CONST .I32 i, .CONST .I32 j, .CONST .I32 k] ∧ z' = c.state ∧ (initingData c x y a? i j k = some o ∨ ∃ a, a? = some a ∧ o = [.TRAP] ∧ beyondData c x y (nat32 j) (nat32 k) = true) := by
  cases r with
  | array_init_data_null => exact ⟨none, _, _, _, rfl, rfl, .inl rfl⟩
  | array_init_data_oob1 g over => exact ⟨some _, _, _, _, rfl, rfl, .inl (ite_eq_left (beyondArray_iff.mpr ⟨_, g, over⟩))⟩
  | array_init_data_oob2 type exp size g over => exact ⟨some _, _, _, _, rfl, rfl, .inr ⟨_, rfl, rfl, (beyondData_iff t).mpr ⟨_, _, _, _, _, type, exp, size, g, over⟩⟩⟩
  | array_init_data_zero before zero =>
    refine ⟨some _, _, _, _, rfl, rfl, .inl ?_⟩
    have zero : nat32 _ = 0 := zero
    unfold initingData
    simp only
    rw [ite_eq_right fun h => ?_, ite_eq_right fun h => ?_, ite_eq_left zero]
    · obtain ⟨_, _, _, _, _, type, exp, size, g, over⟩ := (beyondData_iff t).mp h; exact before (.array_init_data_oob2 type exp size g over)
    · obtain ⟨_, g, over⟩ := beyondArray_iff.mp h; exact before (.array_init_data_oob1 g over)
  | array_init_data_num before type exp g size whole fits bytes unpack number next behind next' some_ less =>
    refine ⟨some _, _, _, _, rfl, rfl, .inl ?_⟩
    have some_ : ¬ nat32 _ = 0 := Nat.one_le_iff_ne_zero.mp some_
    have next : uN.mk? 32 (nat32 _ + 1) = some _ := next
    have less : uN.mk? 32 (nat32 _ - 1) = some _ := less
    obtain rfl := (next_place whole).mp behind
    have next' : uN.mk? 32 (nat32 _ + _) = some _ := next'
    obtain ⟨b, s, seg, same, l⟩ := data_there g
    have elem := (array_type t).mpr ⟨_, _, type, exp⟩
    have fits : nat32 _ + _ ≤ _ := fits
    rw [l] at fits
    rw [same] at bytes
    obtain ⟨v, value, e⟩ := (value_there size fits (o := Spec.const _ _)).mp ⟨_, bytes, by unfold literal; rw [unpack, Option.bind_some, number]; rfl⟩
    unfold initingData
    simp only
    rw [ite_eq_right fun h => ?_, ite_eq_right fun h => ?_, ite_eq_right some_, elem, fieldBytes_eq, elem, Option.bind_some, Option.bind_some, size, Option.map_some, Option.bind_some, seg, Option.bind_some,
      ite_eq_left ⟨fits, mk_less32 next, mk_less32 next'⟩, value, i32_instr less, following32_instr next, i32_instr next', e]
    · rfl
    · obtain ⟨_, _, _, _, _, type, exp, size, g, over⟩ := (beyondData_iff t).mp h; exact before (.array_init_data_oob2 type exp size g over)
    · obtain ⟨_, g, over⟩ := beyondArray_iff.mp h; exact before (.array_init_data_oob1 g over)

theorem array_init_data_one {x y : Idx} {a? : Option Nat} {i j k : Num_ .I32} {o : List Instr} (h : initingData c x y a? i j k = some o ∨ ∃ a, a? = some a ∧ o = [.TRAP] ∧ beyondData c x y (nat32 j) (nat32 k) = true) : initingData c x y a? i j k = some o := by
  rcases h with h | ⟨a, rfl, rfl, over⟩
  · exact h
  · unfold initingData
    simp only
    split <;> first | rfl | rw [ite_eq_left over]

theorem array_init_data_has (t : TypesOf c.frame.home) {x y : Idx} {a? : Option Nat} {i j k : Num_ .I32} {o : List Instr} (h : initingData c x y a? i j k = some o) :
    Redex H P.choices c.state [arrayVal a?, .CONST .I32 i, .CONST .I32 j, .CONST .I32 k] (.ARRAY_INIT_DATA x y) c.state o := by
  cases a? with
  | none => cases h; exact .array_init_data_null
  | some a =>
    unfold initingData at h
    simp only at h
    by_cases over₁ : beyondArray c a (nat32 i) (nat32 k) = true
    · rw [ite_eq_left over₁] at h
      obtain ⟨_, g, over⟩ := beyondArray_iff.mp over₁
      cases h; exact .array_init_data_oob1 g over
    · rw [ite_eq_right over₁] at h
      by_cases over₂ : beyondData c x y (nat32 j) (nat32 k) = true
      · rw [ite_eq_left over₂] at h
        obtain ⟨_, _, _, _, _, type, exp, size, g, over⟩ := (beyondData_iff t).mp over₂
        cases h; exact .array_init_data_oob2 type exp size g over
      · rw [ite_eq_right over₂] at h
        by_cases zero : nat32 k = 0
        · rw [ite_eq_left zero] at h
          cases h
          refine .array_init_data_zero (fun h => ?_) zero
          generalize e : (⟨c.state, [.REF_ARRAY_ADDR a, .CONST .I32 i, .CONST .I32 j, .CONST .I32 k, .ARRAY_INIT_DATA x y]⟩ : Wasm.Config) = C at h
          cases h with
          | array_init_data_oob1 g over => obtain ⟨rfl, rfl, rfl, rfl, rfl, _⟩ := init_field_lists e; exact over₁ (beyondArray_iff.mpr ⟨_, g, over⟩)
          | array_init_data_oob2 type exp size g over =>
            obtain ⟨rfl, rfl, rfl, rfl, rfl, e'⟩ := init_field_lists e; obtain ⟨rfl, rfl⟩ := Instr.ARRAY_INIT_DATA.inj e'; exact over₂ ((beyondData_iff t).mpr ⟨_, _, _, _, _, type, exp, size, g, over⟩)
        · rw [ite_eq_right zero] at h
          obtain ⟨zt, elem, h⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨w, width, h⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨p, seg, h⟩ := Option.bind_eq_some_iff.mp h
          rw [fieldBytes_eq, elem, Option.bind_some] at width
          obtain ⟨N, size, rfl⟩ := Option.map_eq_some_iff.mp width
          split at h
          · next near =>
            obtain ⟨v, value, rfl⟩ := Option.map_eq_some_iff.mp h
            obtain ⟨dt, m, type, exp⟩ := (array_type t).mp elem
            obtain ⟨cc, bytes, lit⟩ := (value_there size near.1 (o := v.toInstr)).mpr ⟨v, value, rfl⟩
            obtain ⟨ct, unpack, lit⟩ := Option.bind_eq_some_iff.mp lit
            obtain ⟨number, num, e⟩ := Option.map_eq_some_iff.mp lit
            have next : uN.mk? 32 (nat32 i + 1) = some _ := mk_some near.2.1
            have next' : uN.mk? 32 (nat32 j + N / 8) = some _ := mk_some near.2.2
            have less := one_less k
            have whole := zsize_whole size
            have len : (DataInst.mk (bytesIn p.2)).BYTES.length = p.2.size := length_bytesIn p.2
            show Redex H P.choices c.state _ _ _ [_, _, v.toInstr, _, _, _, _, _, _]
            rw [i32_instr less, following32_instr next, i32_instr next', ← e]
            refine .array_init_data_num (fun h => ?_) type exp (by rw [data_eq, seg]; rfl) size whole (by rw [len]; exact near.1) bytes unpack num next ((next_place whole).mpr rfl) next' (Nat.one_le_iff_ne_zero.mpr zero) less
            generalize e : (⟨c.state, [.REF_ARRAY_ADDR a, .CONST .I32 i, .CONST .I32 j, .CONST .I32 k, .ARRAY_INIT_DATA x y]⟩ : Wasm.Config) = C at h
            cases h with
            | array_init_data_oob1 g over => obtain ⟨rfl, rfl, rfl, rfl, rfl, _⟩ := init_field_lists e; exact over₁ (beyondArray_iff.mpr ⟨_, g, over⟩)
            | array_init_data_oob2 type exp size g over =>
              obtain ⟨rfl, rfl, rfl, rfl, rfl, e'⟩ := init_field_lists e; obtain ⟨rfl, rfl⟩ := Instr.ARRAY_INIT_DATA.inj e'; exact over₂ ((beyondData_iff t).mpr ⟨_, _, _, _, _, type, exp, size, g, over⟩)
            | array_init_data_zero zero' => obtain ⟨_, _, _, _, rfl, _⟩ := init_field_lists e; exact zero zero'
          · cases h

theorem initDataOne_eq {x y : Idx} (a? : Option Nat) (i j k : Num_ .I32) (vs : List Val) : initDataOne c x y (.CONST .I32 k :: .CONST .I32 j :: .CONST .I32 i :: arrayVal a? :: vs) = match a? with
    | none => c.trap .nullArray
    | some a =>
      if beyondArray c a (nat32 i) (nat32 k) then c.trap .arrayBounds
      else if beyondData c x y (nat32 j) (nat32 k) then c.trap .dataBounds
      else if nat32 k = 0 then some (.step (c.put vs))
      else (c.element? x).bind fun zt => (fieldBytes c x).bind fun w => (c.segment? y).bind fun p =>
        if nat32 j + w ≤ p.2.size ∧ nat32 i + 1 < reach .I32 ∧ nat32 j + w < reach .I32 then (valueAt p.2 (nat32 j) zt).map fun v =>
          .step (c.go (v :: .CONST .I32 i :: .REF_ARRAY_ADDR a :: vs) [.ARRAY_SET x, .REF_ARRAY_ADDR a, following .I32 (nat32 i), (i32 (nat32 j + w)).toInstr, (i32 (nat32 k - 1)).toInstr, .ARRAY_INIT_DATA x y])
        else none := by
  unfold initDataOne
  simp only [int?_nat32, array?_iff.mpr rfl, Option.bind_eq_bind, Option.bind_some, i32_nat]
  cases a? with
  | none => rfl
  | some a =>
    have last {ok : ByteArray → Prop} [∀ d, Decidable (ok d)] {zt : StorageType} {f : Val → Next} : (c.frame.home.datas[y.toNat]?).bind (fun b => (c.store.datas[b]?).bind fun d => if ok d then (valueAt d (nat32 j) zt).bind fun v => some (f v) else none) =
        (c.segment? y).bind fun p => if ok p.2 then (valueAt p.2 (nat32 j) zt).map f else none := by
      unfold Config.segment?
      cases c.frame.home.datas[y.toNat]? with
      | none => rfl
      | some b =>
        simp only [Option.bind_some]
        cases c.store.datas[b]? with
        | none => rfl
        | some d => simp only [Option.bind_some, Option.map_some]; cases valueAt d (nat32 j) zt <;> rfl
    simp only
    show (if beyondArray c a (nat32 i) (nat32 k) = true then _ else if beyondData c x y (nat32 j) (nat32 k) = true then _ else if nat32 k = 0 then _ else _) = _
    congr 3
    cases c.element? x with
    | none => rfl
    | some zt =>
      simp only [Option.bind_some]
      cases fieldBytes c x with
      | none => rfl
      | some w => simp only [Option.bind_some]; exact last (ok := fun d => nat32 j + w ≤ d.size ∧ nat32 i + 1 < reach .I32 ∧ nat32 j + w < reach .I32)

theorem initDataOne_none {x y : Idx} {vals : List Val} (no : ∀ (a? : Option Nat) (i j k : Num_ .I32) (vs : List Val), vals ≠ .CONST .I32 k :: .CONST .I32 j :: .CONST .I32 i :: arrayVal a? :: vs) : initDataOne c x y vals = none := by
  unfold initDataOne
  rcases vals with _ | ⟨n, _ | ⟨j, _ | ⟨i, _ | ⟨r, vs⟩⟩⟩⟩
  · rfl
  · rfl
  · rfl
  · rfl
  · cases h : int? n with
    | none => simp only [h, Option.bind_eq_bind, Option.bind_none]
    | some _ =>
      obtain ⟨k, rfl, _⟩ := int?_some h
      cases h₂ : int? j with
      | none => simp only [h, h₂, Option.bind_eq_bind, Option.bind_some, Option.bind_none]
      | some _ =>
        obtain ⟨j, rfl, _⟩ := int?_some h₂
        cases h' : int? i with
        | none => simp only [h, h', h₂, Option.bind_eq_bind, Option.bind_some, Option.bind_none]
        | some _ =>
          obtain ⟨i, rfl, _⟩ := int?_some h'
          cases h'' : array? r with
          | none => simp only [h, h', h₂, h'', Option.bind_eq_bind, Option.bind_some, Option.bind_none]
          | some a? => exact (no a? i j k vs (by rw [array?_iff.mp h''])).elim

/-- spec 016 FR16: one field of `array.init_data`, as the rules take it. -/
theorem right_array_init_data_one (t : TypesOf c.frame.home) {x y : Idx} : Right H P.choices c (.ARRAY_INIT_DATA x y) (initDataOne c x y c.frame.vals) := by
  rcases init_field_ops c.frame.vals with ⟨a?, i, j, k, vs, e⟩ | no
  · rw [e, initDataOne_eq]
    refine right_says (vs := [arrayVal a?, .CONST .I32 i, .CONST .I32 j, .CONST .I32 k]) (below := vs) (o := initingData c x y a? i j k) e (fun ws' vs' z' o' e' r => ?_) (fun o' h => array_init_data_has t h) ?_
    · obtain ⟨a', i', j', k', rfl, rfl, h⟩ := array_init_data_only t r
      rw [e] at e'
      generalize ha : arrayVal a? = va at e'
      cases e'
      cases arrayVal_inj ha
      exact ⟨rfl, rfl, array_init_data_one h⟩
    · cases a? with
      | none => exact .trap _
      | some a =>
        unfold initingData
        simp only
        split
        · exact .trap _
        · split
          · exact .trap _
          · split
            · exact .go [] []
            · cases c.element? x with
              | none => exact .none_
              | some zt =>
                simp only [Option.bind_some]
                cases fieldBytes c x with
                | none => exact .none_
                | some w =>
                  simp only [Option.bind_some]
                  cases c.segment? y with
                  | none => exact .none_
                  | some p =>
                    simp only [Option.bind_some]
                    split
                    · cases valueAt p.2 (nat32 j) zt with
                      | none => exact .none_
                      | some v => exact .go [.REF_ARRAY_ADDR a, .CONST .I32 i, v] _
                    · exact .none_
  · rw [initDataOne_none no]
    refine right_none fun ws vs z' o e r => ?_
    obtain ⟨a?, i, j, k, rfl, _⟩ := array_init_data_only t r
    exact no a? i j k ws e

/-- The fields that the segment has. -/
def fieldList (b : ByteArray) (zt : StorageType) (w : Nat) : Nat → Nat → Option (List FieldVal)
  | 0, _ => some []
  | n + 1, j => (fieldAt b j zt).bind fun f => (fieldList b zt w n (j + w)).map (f :: ·)

theorem fieldList_eq (b : ByteArray) (zt : StorageType) (w : Nat) : ∀ n j, fieldList b zt w n j = (valuesAt b zt w n j).bind fun vs => vs.mapM (Spec.packfield_ zt)
  | 0, j => by simp [fieldList, valuesAt]
  | n + 1, j => by
    rw [fieldList, ← value_field, fieldList_eq b zt w n (j + w), valuesAt]
    cases valueAt b j zt with
    | none => rfl
    | some v =>
      simp only [Option.bind_some]
      cases pack : Spec.packfield_ zt v with
      | none =>
        cases valuesAt b zt w n (j + w) with
        | none => rfl
        | some vs => simp [pack]
      | some f =>
        simp only [Option.bind_some]
        cases valuesAt b zt w n (j + w) with
        | none => rfl
        | some vs =>
          simp only [Option.bind_some, Option.map_some, List.mapM_cons, pack, Option.bind_eq_bind]
          cases vs.mapM (Spec.packfield_ zt) <;> rfl

theorem fieldList_length {b : ByteArray} {zt : StorageType} {w : Nat} : ∀ {n j : Nat} {fs : List FieldVal}, fieldList b zt w n j = some fs → fs.length = n
  | 0, _, _, h => by cases h; rfl
  | n + 1, j, fs, h => by
    obtain ⟨f, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨fs', e, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [List.length_cons, fieldList_length e]

/-- **All of `array.init_data`**: field by field. -/
theorem array_init_data_loop {x y : Idx} {a : Nat} {zt : StorageType} {w : Nat} {vs : List Val} {is : List Instr} : ∀ (n : Nat) (c : Config) (i j : Nat) (s : Arr) (p : Nat × ByteArray) (fs : List FieldVal), TypesOf c.frame.home → c.element? x = some zt → fieldBytes c x = some w →
    c.store.arrays[a]? = some s → c.segment? y = some p → i + n ≤ s.fields.size → j + n * w ≤ p.2.size → i + n < reach .I32 → j + n * w < reach .I32 → fieldList p.2 zt w n j = some fs →
    ∀ D, Through c (withArr c.state a s.type (splice s.fields.toList i fs)) vs is D →
    Must H P.choices ((c.with_ (i32 n :: i32 j :: i32 i :: .REF_ARRAY_ADDR a :: vs) is).taking (.ARRAY_INIT_DATA x y)) D.spec := by
  intro n
  have inside (c : Config) (p : Nat × ByteArray) (width : fieldBytes c x = some w) (seg : c.segment? y = some p) (vs : List Val) (is : List Instr) {j n : Nat} (h : j + n * w ≤ p.2.size) : ¬ beyondData (c.with_ vs is) x y j n = true := by
    show ¬ (fieldBytes c x).any (fun w => (data? c y).any _) = true
    rw [width, data?_eq, seg]; simp; omega
  induction n with
  | zero =>
    intro c i j s p fs types elem width g seg fits₁ fits₂ far₁ far₂ read D th
    cases read
    obtain ⟨k, e, pk⟩ := i32_less (n := 0) (reach_pos .I32)
    obtain ⟨i', e', p'⟩ := i32_less (n := i) (by omega)
    obtain ⟨j', e'', p''⟩ := i32_less (n := j) (by omega)
    refine Right.on (right_array_init_data_one (c := c.with_ (i32 0 :: i32 j :: i32 i :: .REF_ARRAY_ADDR a :: vs) is) types) plain_array_init_data (c' := c.with_ vs is) ?_ (through_end (i := i) g th)
    rw [e, e', e'']
    show initDataOne _ x y (.CONST .I32 k :: .CONST .I32 j' :: .CONST .I32 i' :: arrayVal (some a) :: vs) = _
    rw [initDataOne_eq]
    simp only
    rw [ite_eq_right (not_beyondArray g _ _ (by omega)), ite_eq_right (inside c p width seg _ _ (by rw [pk, p'']; omega)), ite_eq_left pk]; rfl
  | succ n ih =>
    intro c i j s p fs types elem width g seg fits₁ fits₂ far₁ far₂ read D th
    have more : (n + 1) * w = w + n * w := by rw [Nat.succ_mul, Nat.add_comm]
    rw [more] at fits₂ far₂
    obtain ⟨k, e, pk⟩ := i32_less (n := n + 1) (by omega)
    obtain ⟨i', e', p'⟩ := i32_less (n := i) (by omega)
    obtain ⟨j', e'', p''⟩ := i32_less (n := j) (by omega)
    obtain ⟨f, field, read'⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨fs', rest, rfl⟩ := Option.map_eq_some_iff.mp read'
    rw [← value_field] at field
    obtain ⟨v, value, pack⟩ := Option.bind_eq_some_iff.mp field
    let c₁ := (c.put vs).withField a i f
    refine Right.on (right_array_init_data_one (c := c.with_ (i32 (n + 1) :: i32 j :: i32 i :: .REF_ARRAY_ADDR a :: vs) is) types) plain_array_init_data
      (c' := c.with_ (v :: .CONST .I32 i' :: .REF_ARRAY_ADDR a :: vs) ([.ARRAY_SET x, (Val.REF_ARRAY_ADDR a).toInstr, following .I32 i, (i32 (j + w)).toInstr, (i32 n).toInstr, .ARRAY_INIT_DATA x y] ++ is)) ?_ ?_
    · rw [e, e', e'']
      show initDataOne _ x y (.CONST .I32 k :: .CONST .I32 j' :: .CONST .I32 i' :: arrayVal (some a) :: vs) = _
      have seg' : (c.with_ (.CONST .I32 k :: .CONST .I32 j' :: .CONST .I32 i' :: .REF_ARRAY_ADDR a :: vs) is).segment? y = some p := seg
      have elem' : (c.with_ (.CONST .I32 k :: .CONST .I32 j' :: .CONST .I32 i' :: .REF_ARRAY_ADDR a :: vs) is).element? x = some zt := elem
      have width' : fieldBytes (c.with_ (.CONST .I32 k :: .CONST .I32 j' :: .CONST .I32 i' :: .REF_ARRAY_ADDR a :: vs) is) x = some w := width
      rw [initDataOne_eq]
      simp only
      rw [ite_eq_right (not_beyondArray g _ _ (by omega)), ite_eq_right (inside c p width seg _ _ (by rw [pk, p'', more]; omega)), ite_eq_right (by omega), elem', Option.bind_some, width', Option.bind_some, seg', Option.bind_some, ite_eq_left (by omega), p'', value, Option.map_some,
        pk, p', Nat.add_sub_cancel]; rfl
    · let c₂ := c.with_ (v :: .CONST .I32 i' :: .REF_ARRAY_ADDR a :: vs) ([(Val.REF_ARRAY_ADDR a).toInstr, following .I32 i, (i32 (j + w)).toInstr, (i32 n).toInstr, .ARRAY_INIT_DATA x y] ++ is)
      refine Right.on (c := c₂) (right_array_set (c := c₂) types) plain_array_set (set_field (c := c₂) (i := i') g elem pack (by omega) vs) ?_
      have next : ((c₂.put vs).withField a (nat32 i') f).spec = (c₁.with_ (i32 n :: i32 (j + w) :: i32 (i + 1) :: .REF_ARRAY_ADDR a :: vs) is).taking (.ARRAY_INIT_DATA x y) := by
        rw [p']
        show (c₁.with_ vs ((Val.REF_ARRAY_ADDR a).toInstr :: (i32 (i + 1)).toInstr :: (i32 (j + w)).toInstr :: (i32 n).toInstr :: .ARRAY_INIT_DATA x y :: is)).spec = _
        rw [value_next, value_next, value_next, value_next, instr_next]
      rw [next]
      refine ih c₁ (i + 1) (j + w) _ p fs' types elem width (withField_there g vs _ _) seg (by simp; omega) (by omega) (by omega) (by omega) rest D ?_
      have same := field_first g vs (i := i) f fs' (by rw [fieldList_length rest]; omega)
      exact ⟨th.state.trans same.symm, th.vals, th.code, th.arity, th.blocks, th.callers⟩

/-- spec 016 FR16: `array.init_data`. -/
theorem does_array_init_data (t : TypesOf c.frame.home) {x y : Idx} : Does H P.choices (c.taking (.ARRAY_INIT_DATA x y)) (match initData c x y c.frame.vals with
    | some all => writeFields c all
    | none => initDataOne c x y c.frame.vals) := by
  cases all : initData c x y c.frame.vals with
  | none => exact (right_array_init_data_one t).does plain_array_init_data
  | some q =>
    obtain ⟨a, i, part, vs⟩ := q
    obtain ⟨k, j', i', s, zt, w, p, e, g, elem, width, seg, read, rfl, fits₁, fits₂, far₁, far₂⟩ : ∃ (k j' i' : Num_ .I32) (s : Arr) (zt : StorageType) (w : Nat) (p : Nat × ByteArray), c.frame.vals = .CONST .I32 k :: .CONST .I32 j' :: .CONST .I32 i' :: .REF_ARRAY_ADDR a :: vs ∧
        c.store.arrays[a]? = some s ∧ c.element? x = some zt ∧ fieldBytes c x = some w ∧ c.segment? y = some p ∧ fieldsAt p.2 (nat32 j') (nat32 k) zt w = some part ∧ nat32 i' = i ∧
        i + nat32 k ≤ s.fields.size ∧ nat32 j' + nat32 k * w ≤ p.2.size ∧ i + nat32 k < reach .I32 ∧ nat32 j' + nat32 k * w < reach .I32 := by
      unfold initData at all
      split at all
      · next v₁ v₂ v₃ a' vs' e =>
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at all
        obtain ⟨_, h₁, _, h₂, _, h₃, _, h₄, zt, h₅, w, h₆, b, h₇, d, h₈, all⟩ := all
        obtain ⟨k, rfl, rfl⟩ := int?_some h₁
        obtain ⟨j', rfl, rfl⟩ := int?_some h₂
        obtain ⟨i', rfl, rfl⟩ := int?_some h₃
        obtain ⟨s, g, rfl⟩ := Option.map_eq_some_iff.mp h₄
        split at all
        · next ok =>
          obtain ⟨fs, h₉, all⟩ := Option.bind_eq_some_iff.mp all
          cases all; exact ⟨k, j', i', s, zt, w, (b, d), e, g, h₅, h₆, by unfold Config.segment?; rw [h₇, Option.bind_some, h₈]; rfl, h₉, rfl, ok.1.1, ok.1.2, ok.2.1, ok.2.2⟩
        · cases all
      · cases all
    refine does_all rfl ?_ ⟨rfl, rfl, rfl, rfl⟩
    rw [taking_eq e, ← i32_nat k, ← i32_nat j', ← i32_nat i']
    rw [fields_eq, ← fieldList_eq] at read
    obtain ⟨fs, found, rfl⟩ := Option.map_eq_some_iff.mp read
    exact array_init_data_loop (nat32 k) c (nat32 i') (nat32 j') s p fs t elem width g seg fits₁ fits₂ far₁ far₂ found _
      (through_fields g vs (nat32 i') fs.toArray (by rw [List.size_toArray, fieldList_length found]; exact fits₁))

/-! ## `array.copy` -/

/-- A field of a type that both arrays have: what is read of it is written as it was. -/
theorem field_again {zt_1 zt_2 : StorageType} {f : FieldVal} (h : (hasKind zt_1 f && hasKind zt_2 f) = true) : ∃ v, Spec.unpackfield_ zt_2 (Spec.sx zt_2) f = some v ∧ Spec.packfield_ zt_1 v = some f := by
  have back {N : Nat} (pos : 1 ≤ N) (less : N ≤ 32) (i : iN N) : ∃ j : iN 32, Spec.extend__ N 32 .S i = some j ∧ Spec.wrap__ 32 N j = i := by
    refine ⟨_, extend_nat pos less .S i, ?_⟩
    apply BitVec.eq_of_toNat_eq
    have small := i.isLt
    have wide : 2 ^ N ∣ 2 ^ 32 := Nat.pow_dvd_pow 2 less
    have big := Nat.pow_le_pow_right (n := 2) (by decide) less
    rw [Spec.wrap__, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ wide]
    show (if i.toNat < 2 ^ (N - 1) then i.toNat else i.toNat + 2 ^ 32 - 2 ^ N) % 2 ^ N = i.toNat
    split
    · exact Nat.mod_eq_of_lt small
    · obtain ⟨q, e⟩ := wide
      rw [e] at big ⊢
      have pos' : 0 < 2 ^ N := Nat.two_pow_pos N
      have q_pos : 1 ≤ q := Nat.pos_of_ne_zero (by rintro rfl; rw [Nat.mul_zero] at big; omega)
      obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
      rw [Nat.mul_add, Nat.mul_one, ← Nat.add_assoc, Nat.add_sub_cancel, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt small
  simp only [Bool.and_eq_true] at h
  obtain ⟨h₁, h₂⟩ := h
  cases f with
  | PACK pt i =>
    cases pt with
    | I8 =>
      cases zt_2 <;> cases h₂
      cases zt_1 <;> cases h₁
      obtain ⟨j, e, w⟩ := back (N := 8) (by decide) (by decide) i
      exact ⟨.CONST .I32 j, by show (Spec.extend__ 8 32 .S i).bind _ = _; rw [e]; rfl, congrArg (fun i => some (FieldVal.PACK .I8 i)) w⟩
    | I16 =>
      cases zt_2 <;> cases h₂
      cases zt_1 <;> cases h₁
      obtain ⟨j, e, w⟩ := back (N := 16) (by decide) (by decide) i
      exact ⟨.CONST .I32 j, by show (Spec.extend__ 16 32 .S i).bind _ = _; rw [e]; rfl, congrArg (fun i => some (FieldVal.PACK .I16 i)) w⟩
  | _ => cases zt_2 <;> cases h₂ <;> cases zt_1 <;> cases h₁ <;> exact ⟨_, rfl, rfl⟩

theorem isRef_some {v : Val} (h : isRef v = true) : ∃ r : Ref, v = r.toVal := by
  cases v with
  | CONST | VCONST => cases h
  | REF_I31_NUM n => exact ⟨.REF_I31_NUM n, rfl⟩
  | REF_NULL_ADDR => exact ⟨.REF_NULL_ADDR, rfl⟩
  | REF_STRUCT_ADDR a => exact ⟨.REF_STRUCT_ADDR a, rfl⟩
  | REF_ARRAY_ADDR a => exact ⟨.REF_ARRAY_ADDR a, rfl⟩
  | REF_FUNC_ADDR a => exact ⟨.REF_FUNC_ADDR a, rfl⟩
  | REF_EXN_ADDR a => exact ⟨.REF_EXN_ADDR a, rfl⟩
  | REF_HOST_ADDR a => exact ⟨.REF_HOST_ADDR a, rfl⟩
  | REF_EXTERN r => exact ⟨.REF_EXTERN r, rfl⟩

/-- Two references of which one is null. -/
def nullOf (r_1 r_2 : Val) : Prop := (r_1 = .REF_NULL_ADDR ∧ isRef r_2) ∨ (r_2 = .REF_NULL_ADDR ∧ isRef r_1)

instance (r_1 r_2 : Val) : Decidable (nullOf r_1 r_2) := inferInstanceAs (Decidable (_ ∨ _))

/-- What the rules give for `array.copy` of two arrays. -/
def copyingArrays (c : Config) (x_1 x_2 : Idx) (a_1 : Nat) (i_1 : Num_ .I32) (a_2 : Nat) (i_2 k : Num_ .I32) : Option (List Instr) :=
  if beyondArray c a_1 (nat32 i_1) (nat32 k) ∨ beyondArray c a_2 (nat32 i_2) (nat32 k) then some [.TRAP]
  else if nat32 k = 0 then some []
  else (c.element? x_2).bind fun zt =>
    if nat32 i_1 ≤ nat32 i_2 then
      if nat32 i_1 + 1 < reach .I32 ∧ nat32 i_2 + 1 < reach .I32 then
        some (valueCode [.REF_ARRAY_ADDR a_1, .CONST .I32 i_1, .REF_ARRAY_ADDR a_2, .CONST .I32 i_2] ++
          [.ARRAY_GET (Spec.sx zt) x_2, .ARRAY_SET x_1, .REF_ARRAY_ADDR a_1, following .I32 (nat32 i_1), .REF_ARRAY_ADDR a_2, following .I32 (nat32 i_2), (i32 (nat32 k - 1)).toInstr, .ARRAY_COPY x_1 x_2])
      else none
    else if nat32 i_1 + nat32 k ≤ reach .I32 ∧ nat32 i_2 + nat32 k ≤ reach .I32 then
      some (valueCode [.REF_ARRAY_ADDR a_1, i32 (nat32 i_1 + nat32 k - 1), .REF_ARRAY_ADDR a_2, i32 (nat32 i_2 + nat32 k - 1)] ++
        [.ARRAY_GET (Spec.sx zt) x_2, .ARRAY_SET x_1, .REF_ARRAY_ADDR a_1, .CONST .I32 i_1, .REF_ARRAY_ADDR a_2, .CONST .I32 i_2, (i32 (nat32 k - 1)).toInstr, .ARRAY_COPY x_1 x_2])
    else none

def copyingFields (c : Config) (x_1 x_2 : Idx) (r_1 : Val) (i_1 : Num_ .I32) (r_2 : Val) (i_2 k : Num_ .I32) : Option (List Instr) :=
  if nullOf r_1 r_2 then some [.TRAP]
  else ((array? r_1).bind id).bind fun a_1 => ((array? r_2).bind id).bind fun a_2 => copyingArrays c x_1 x_2 a_1 i_1 a_2 i_2 k

theorem copying_arrays {x_1 x_2 : Idx} {a_1 a_2 : Nat} {i_1 i_2 k : Num_ .I32} : copyingFields c x_1 x_2 (.REF_ARRAY_ADDR a_1) i_1 (.REF_ARRAY_ADDR a_2) i_2 k = copyingArrays c x_1 x_2 a_1 i_1 a_2 i_2 k := by
  unfold copyingFields
  rw [ite_eq_right (by simp [nullOf])]; rfl

theorem array_copy_only (t : TypesOf c.frame.home) {x_1 x_2 : Idx} {vs : List Val} {z' : State} {o : List Instr} (r : Redex H P.choices c.state vs (.ARRAY_COPY x_1 x_2) z' o) :
    ∃ (r_1 : Val) (i_1 : Num_ .I32) (r_2 : Val) (i_2 k : Num_ .I32), vs = [r_1, .CONST .I32 i_1, r_2, .CONST .I32 i_2, .CONST .I32 k] ∧ z' = c.state ∧ copyingFields c x_1 x_2 r_1 i_1 r_2 i_2 k = some o := by
  cases r with
  | array_copy_null1 => exact ⟨_, _, _, _, _, rfl, rfl, ite_eq_left (.inl ⟨rfl, isRef_toVal _⟩)⟩
  | array_copy_null2 => exact ⟨_, _, _, _, _, rfl, rfl, ite_eq_left (.inr ⟨rfl, isRef_toVal _⟩)⟩
  | array_copy_oob1 g over => exact ⟨_, _, _, _, _, rfl, rfl, copying_arrays.trans (ite_eq_left (.inl (beyondArray_iff.mpr ⟨_, g, over⟩)))⟩
  | array_copy_oob2 g over => exact ⟨_, _, _, _, _, rfl, rfl, copying_arrays.trans (ite_eq_left (.inr (beyondArray_iff.mpr ⟨_, g, over⟩)))⟩
  | array_copy_zero before zero =>
    refine ⟨_, _, _, _, _, rfl, rfl, copying_arrays.trans ?_⟩
    have zero : nat32 _ = 0 := zero
    unfold copyingArrays
    rw [ite_eq_right fun h => ?_, ite_eq_left zero]
    rcases h with h | h <;> obtain ⟨_, g, over⟩ := beyondArray_iff.mp h
    · exact before (.array_copy_oob1 g over)
    · exact before (.array_copy_oob2 g over)
  | array_copy_le before type exp le sign next next' some_ less =>
    subst sign
    refine ⟨_, _, _, _, _, rfl, rfl, copying_arrays.trans ?_⟩
    have some_ : ¬ nat32 _ = 0 := Nat.one_le_iff_ne_zero.mp some_
    have next : uN.mk? 32 (nat32 _ + 1) = some _ := next
    have next' : uN.mk? 32 (nat32 _ + 1) = some _ := next'
    have less : uN.mk? 32 (nat32 _ - 1) = some _ := less
    have le : nat32 _ ≤ nat32 _ := le
    unfold copyingArrays
    rw [ite_eq_right fun h => ?_, ite_eq_right some_, (array_type t).mpr ⟨_, _, type, exp⟩, Option.bind_some, ite_eq_left le, ite_eq_left ⟨mk_less32 next, mk_less32 next'⟩, i32_instr less, following32_instr next, following32_instr next']
    · rfl
    · rcases h with h | h <;> obtain ⟨_, g, over⟩ := beyondArray_iff.mp h
      · exact before (.array_copy_oob1 g over)
      · exact before (.array_copy_oob2 g over)
  | @array_copy_gt _ a_1 i_1 a_2 i_2 n _ _ _ m zt _ c₁ c₂ c₃ before type exp sign p last p' last' some_ less =>
    subst sign
    refine ⟨_, _, _, _, _, rfl, rfl, copying_arrays.trans ?_⟩
    have some_ : ¬ nat32 n = 0 := Nat.one_le_iff_ne_zero.mp some_
    have last : uN.mk? 32 (nat32 i_1 + nat32 n - 1) = some _ := last
    have last' : uN.mk? 32 (nat32 i_2 + nat32 n - 1) = some _ := last'
    have less : uN.mk? 32 (nat32 n - 1) = some _ := less
    have lower : ¬ nat32 i_1 ≤ nat32 i_2 := fun le => before (.array_copy_le type exp le rfl)
    have l₁ := mk_less32 last
    have l₂ := mk_less32 last'
    unfold copyingArrays
    rw [ite_eq_right fun h => ?_, ite_eq_right some_, (array_type t).mpr ⟨_, _, type, exp⟩, Option.bind_some, ite_eq_right lower, ite_eq_left ⟨by omega, by omega⟩, i32_instr less]
    · show some [_, (i32 _).toInstr, _, (i32 _).toInstr, _, _, _, _, _, _, _, _] = _
      rw [i32_instr last, i32_instr last']; rfl
    · rcases h with h | h <;> obtain ⟨_, g, over⟩ := beyondArray_iff.mp h
      · exact before (.array_copy_oob1 g over)
      · exact before (.array_copy_oob2 g over)

theorem copy_arrays_has (t : TypesOf c.frame.home) {x_1 x_2 : Idx} {a_1 a_2 : Nat} {i_1 i_2 k : Num_ .I32} {o : List Instr} (h : copyingArrays c x_1 x_2 a_1 i_1 a_2 i_2 k = some o) :
    Redex H P.choices c.state [.REF_ARRAY_ADDR a_1, .CONST .I32 i_1, .REF_ARRAY_ADDR a_2, .CONST .I32 i_2, .CONST .I32 k] (.ARRAY_COPY x_1 x_2) c.state o := by
  unfold copyingArrays at h
  by_cases over : beyondArray c a_1 (nat32 i_1) (nat32 k) = true ∨ beyondArray c a_2 (nat32 i_2) (nat32 k) = true
  · rw [ite_eq_left over] at h
    cases h
    rcases over with h | h <;> obtain ⟨_, g, over⟩ := beyondArray_iff.mp h
    · exact .array_copy_oob1 g over
    · exact .array_copy_oob2 g over
  · rw [ite_eq_right over] at h
    by_cases zero : nat32 k = 0
    · rw [ite_eq_left zero] at h
      cases h
      refine .array_copy_zero (fun h => ?_) zero
      generalize e : (⟨c.state, [.REF_ARRAY_ADDR a_1, .CONST .I32 i_1, .REF_ARRAY_ADDR a_2, .CONST .I32 i_2, .CONST .I32 k, .ARRAY_COPY x_1 x_2]⟩ : Wasm.Config) = C at h
      cases h with
      | array_copy_oob1 g over' => cases e; exact over (.inl (beyondArray_iff.mpr ⟨_, g, over'⟩))
      | array_copy_oob2 g over' => cases e; exact over (.inr (beyondArray_iff.mpr ⟨_, g, over'⟩))
    · rw [ite_eq_right zero] at h
      obtain ⟨zt, elem, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨dt, m, type, exp⟩ := (array_type t).mp elem
      have less := one_less k
      have some_ : 1 ≤ nat32 k := Nat.one_le_iff_ne_zero.mpr zero
      split at h
      · next le =>
        split at h
        · next near =>
          cases h
          have next : uN.mk? 32 (nat32 i_1 + 1) = some _ := mk_some near.1
          have next' : uN.mk? 32 (nat32 i_2 + 1) = some _ := mk_some near.2
          rw [i32_instr less, following32_instr next, following32_instr next']
          refine .array_copy_le (fun h => ?_) type exp le rfl next next' some_ less
          generalize e : (⟨c.state, [.REF_ARRAY_ADDR a_1, .CONST .I32 i_1, .REF_ARRAY_ADDR a_2, .CONST .I32 i_2, .CONST .I32 k, .ARRAY_COPY x_1 x_2]⟩ : Wasm.Config) = C at h
          cases h with
          | array_copy_oob1 g over' => cases e; exact over (.inl (beyondArray_iff.mpr ⟨_, g, over'⟩))
          | array_copy_oob2 g over' => cases e; exact over (.inr (beyondArray_iff.mpr ⟨_, g, over'⟩))
          | array_copy_zero zero' => cases e; exact zero zero'
        · cases h
      · next lower =>
        split at h
        · next far =>
          cases h
          have f₁ : nat32 i_1 + nat32 k - 1 < 2 ^ 32 := by have : nat32 i_1 + nat32 k ≤ 2 ^ 32 := far.1; omega
          have f₂ : nat32 i_2 + nat32 k - 1 < 2 ^ 32 := by have : nat32 i_2 + nat32 k ≤ 2 ^ 32 := far.2; omega
          have last := mk_some f₁
          have last' := mk_some f₂
          show Redex H P.choices c.state _ _ _ [_, (i32 _).toInstr, _, (i32 _).toInstr, _, _, _, _, _, _, _, _]
          rw [i32_instr less, i32_instr last, i32_instr last']
          refine .array_copy_gt (fun h => ?_) type exp rfl (Nat.le_trans some_ (Nat.le_add_left _ _)) last (Nat.le_trans some_ (Nat.le_add_left _ _)) last' some_ less
          generalize e : (⟨c.state, [.REF_ARRAY_ADDR a_1, .CONST .I32 i_1, .REF_ARRAY_ADDR a_2, .CONST .I32 i_2, .CONST .I32 k, .ARRAY_COPY x_1 x_2]⟩ : Wasm.Config) = C at h
          cases h with
          | array_copy_oob1 g over' => cases e; exact over (.inl (beyondArray_iff.mpr ⟨_, g, over'⟩))
          | array_copy_oob2 g over' => cases e; exact over (.inr (beyondArray_iff.mpr ⟨_, g, over'⟩))
          | array_copy_zero zero' => cases e; exact zero zero'
          | array_copy_le _ _ le _ => cases e; exact lower le
        · cases h

theorem array_copy_has (t : TypesOf c.frame.home) {x_1 x_2 : Idx} {r_1 r_2 : Val} {i_1 i_2 k : Num_ .I32} {o : List Instr} (h : copyingFields c x_1 x_2 r_1 i_1 r_2 i_2 k = some o) :
    Redex H P.choices c.state [r_1, .CONST .I32 i_1, r_2, .CONST .I32 i_2, .CONST .I32 k] (.ARRAY_COPY x_1 x_2) c.state o := by
  unfold copyingFields at h
  by_cases null : nullOf r_1 r_2
  · rw [ite_eq_left null] at h
    cases h
    rcases null with ⟨rfl, ref⟩ | ⟨rfl, ref⟩
    · obtain ⟨r, rfl⟩ := isRef_some ref; exact .array_copy_null1
    · obtain ⟨r, rfl⟩ := isRef_some ref; exact .array_copy_null2
  · rw [ite_eq_right null] at h
    obtain ⟨a_1, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a_2, h₂, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, h₁, e₁⟩ := Option.bind_eq_some_iff.mp h₁
    obtain ⟨_, h₂, e₂⟩ := Option.bind_eq_some_iff.mp h₂
    cases e₁
    cases e₂
    rw [array?_iff.mp h₁, array?_iff.mp h₂]
    exact copy_arrays_has t h

/-- What `array.copy` takes. -/
theorem copy_field_ops (vals : List Val) : (∃ (r_1 : Val) (i_1 : Num_ .I32) (r_2 : Val) (i_2 k : Num_ .I32) (vs : List Val), vals = .CONST .I32 k :: .CONST .I32 i_2 :: r_2 :: .CONST .I32 i_1 :: r_1 :: vs) ∨
    ∀ (r_1 : Val) (i_1 : Num_ .I32) (r_2 : Val) (i_2 k : Num_ .I32) (vs : List Val), vals ≠ .CONST .I32 k :: .CONST .I32 i_2 :: r_2 :: .CONST .I32 i_1 :: r_1 :: vs := by
  by_cases h : ∃ (r_1 : Val) (i_1 : Num_ .I32) (r_2 : Val) (i_2 k : Num_ .I32) (vs : List Val), vals = .CONST .I32 k :: .CONST .I32 i_2 :: r_2 :: .CONST .I32 i_1 :: r_1 :: vs
  · exact .inl h
  · exact .inr fun r_1 i_1 r_2 i_2 k vs e => h ⟨r_1, i_1, r_2, i_2, k, vs, e⟩

theorem copyFieldsOne_none {x_1 x_2 : Idx} {vals : List Val} (no : ∀ (r_1 : Val) (i_1 : Num_ .I32) (r_2 : Val) (i_2 k : Num_ .I32) (vs : List Val), vals ≠ .CONST .I32 k :: .CONST .I32 i_2 :: r_2 :: .CONST .I32 i_1 :: r_1 :: vs) : copyFieldsOne c x_1 x_2 vals = none := by
  unfold copyFieldsOne
  rcases vals with _ | ⟨n, _ | ⟨j, _ | ⟨r_2, _ | ⟨i, _ | ⟨r_1, vs⟩⟩⟩⟩⟩
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · cases h : int? n with
    | none => simp only [h, Option.bind_eq_bind, Option.bind_none]
    | some _ =>
      obtain ⟨k, rfl, _⟩ := int?_some h
      cases h₂ : int? j with
      | none => simp only [h, h₂, Option.bind_eq_bind, Option.bind_some, Option.bind_none]
      | some _ =>
        obtain ⟨j, rfl, _⟩ := int?_some h₂
        cases h' : int? i with
        | none => simp only [h, h', h₂, Option.bind_eq_bind, Option.bind_some, Option.bind_none]
        | some _ => obtain ⟨i, rfl, _⟩ := int?_some h'; exact (no r_1 i r_2 j k vs rfl).elim

/-- What the machine answers for one field of two arrays. -/
def copyArraysOne (c : Config) (x_1 x_2 : Idx) (a_1 : Nat) (i_1 : Num_ .I32) (a_2 : Nat) (i_2 k : Num_ .I32) (vs : List Val) : Option Next :=
  if beyondArray c a_1 (nat32 i_1) (nat32 k) ∨ beyondArray c a_2 (nat32 i_2) (nat32 k) then c.trap .arrayBounds
  else if nat32 k = 0 then some (.step (c.put vs))
  else (c.element? x_2).bind fun zt =>
    if nat32 i_1 ≤ nat32 i_2 then
      if nat32 i_1 + 1 < reach .I32 ∧ nat32 i_2 + 1 < reach .I32 then
        some (.step (c.go (.CONST .I32 i_2 :: .REF_ARRAY_ADDR a_2 :: .CONST .I32 i_1 :: .REF_ARRAY_ADDR a_1 :: vs)
          [.ARRAY_GET (Spec.sx zt) x_2, .ARRAY_SET x_1, .REF_ARRAY_ADDR a_1, following .I32 (nat32 i_1), .REF_ARRAY_ADDR a_2, following .I32 (nat32 i_2), (i32 (nat32 k - 1)).toInstr, .ARRAY_COPY x_1 x_2]))
      else none
    else if nat32 i_1 + nat32 k ≤ reach .I32 ∧ nat32 i_2 + nat32 k ≤ reach .I32 then
      some (.step (c.go (i32 (nat32 i_2 + nat32 k - 1) :: .REF_ARRAY_ADDR a_2 :: i32 (nat32 i_1 + nat32 k - 1) :: .REF_ARRAY_ADDR a_1 :: vs)
        [.ARRAY_GET (Spec.sx zt) x_2, .ARRAY_SET x_1, .REF_ARRAY_ADDR a_1, .CONST .I32 i_1, .REF_ARRAY_ADDR a_2, .CONST .I32 i_2, (i32 (nat32 k - 1)).toInstr, .ARRAY_COPY x_1 x_2]))
    else none

theorem copyFieldsOne_eq {x_1 x_2 : Idx} (r_1 : Val) (i_1 : Num_ .I32) (r_2 : Val) (i_2 k : Num_ .I32) (vs : List Val) : copyFieldsOne c x_1 x_2 (.CONST .I32 k :: .CONST .I32 i_2 :: r_2 :: .CONST .I32 i_1 :: r_1 :: vs) =
    if nullOf r_1 r_2 then c.trap .nullArray else ((array? r_1).bind id).bind fun a_1 => ((array? r_2).bind id).bind fun a_2 => copyArraysOne c x_1 x_2 a_1 i_1 a_2 i_2 k vs := by
  unfold copyFieldsOne
  simp only [int?_nat32, Option.bind_eq_bind, Option.bind_some, i32_nat]
  show (if nullOf r_1 r_2 then _ else _) = _
  by_cases null : nullOf r_1 r_2
  · rw [ite_eq_left null, ite_eq_left null]
  · rw [ite_eq_right null, ite_eq_right null]
    cases h₁ : array? r_1 with
    | none => rfl
    | some a? =>
      cases a? with
      | none => rfl
      | some a_1 =>
        cases h₂ : array? r_2 with
        | none => rfl
        | some b? =>
          cases b? with
          | none => rfl
          | some a_2 =>
            obtain rfl := array?_iff.mp h₁
            obtain rfl := array?_iff.mp h₂
            simp only [Option.bind_some, id]
            unfold copyArraysOne
            show (if beyondArray c a_1 (nat32 i_1) (nat32 k) = true ∨ beyondArray c a_2 (nat32 i_2) (nat32 k) = true then _ else _) = _
            congr 2

/-- spec 016 FR16: one field of `array.copy`, as the rules take it. -/
theorem right_array_copy_one (t : TypesOf c.frame.home) {x_1 x_2 : Idx} : Right H P.choices c (.ARRAY_COPY x_1 x_2) (copyFieldsOne c x_1 x_2 c.frame.vals) := by
  rcases copy_field_ops c.frame.vals with ⟨r_1, i_1, r_2, i_2, k, vs, e⟩ | no
  · rw [e, copyFieldsOne_eq]
    refine right_says (vs := [r_1, .CONST .I32 i_1, r_2, .CONST .I32 i_2, .CONST .I32 k]) (below := vs) (o := copyingFields c x_1 x_2 r_1 i_1 r_2 i_2 k) e (fun ws' vs' z' o' e' r => ?_) (fun o' h => array_copy_has t h) ?_
    · obtain ⟨_, _, _, _, _, rfl, rfl, h⟩ := array_copy_only t r
      rw [e] at e'
      cases e'
      exact ⟨rfl, rfl, h⟩
    · unfold copyingFields
      split
      · exact .trap _
      · cases h₁ : array? r_1 with
        | none => exact .none_
        | some a? => cases a? with
          | none => exact .none_
          | some a_1 => cases h₂ : array? r_2 with
            | none => exact .none_
            | some b? => cases b? with
              | none => exact .none_
              | some a_2 =>
                simp only [Option.bind_some, id]
                unfold copyingArrays copyArraysOne
                split
                · exact .trap _
                · split
                  · exact .go [] []
                  · cases c.element? x_2 with
                    | none => exact .none_
                    | some zt =>
                      simp only [Option.bind_some]
                      split
                      · split
                        · exact .go [.REF_ARRAY_ADDR a_1, .CONST .I32 i_1, .REF_ARRAY_ADDR a_2, .CONST .I32 i_2] _
                        · exact .none_
                      · split
                        · exact .go [.REF_ARRAY_ADDR a_1, i32 _, .REF_ARRAY_ADDR a_2, i32 _] _
                        · exact .none_
  · rw [copyFieldsOne_none no]
    refine right_none fun ws vs z' o e r => ?_
    obtain ⟨r_1, i_1, r_2, i_2, k, rfl, _⟩ := array_copy_only t r
    exact no r_1 i_1 r_2 i_2 k ws e

theorem copy_two_arrays {x_1 x_2 : Idx} (a_1 : Nat) (i_1 : Num_ .I32) (a_2 : Nat) (i_2 k : Num_ .I32) (vs : List Val) : copyFieldsOne c x_1 x_2 (.CONST .I32 k :: .CONST .I32 i_2 :: .REF_ARRAY_ADDR a_2 :: .CONST .I32 i_1 :: .REF_ARRAY_ADDR a_1 :: vs) =
    copyArraysOne c x_1 x_2 a_1 i_1 a_2 i_2 k vs := by
  rw [copyFieldsOne_eq, ite_eq_right (by simp [nullOf])]; rfl

/-- One field from one place to another, and what stands behind. -/
theorem copy_field {c : Config} (types : TypesOf c.frame.home) {x_1 x_2 : Idx} {a_1 a_2 : Nat} {s_1 s_2 : Arr} {zt_1 zt_2 : StorageType} (elem₁ : c.element? x_1 = some zt_1) (elem₂ : c.element? x_2 = some zt_2)
    (g₁ : c.store.arrays[a_1]? = some s_1) (g₂ : c.store.arrays[a_2]? = some s_2) {j_1 j_2 : Num_ .I32} (less₁ : nat32 j_1 < s_1.fields.size) {f : FieldVal} (there : s_2.fields[nat32 j_2]? = some f) (kind : (hasKind zt_1 f && hasKind zt_2 f) = true)
    (w₁ w₂ w₃ w₄ w₅ : Val) (i : Instr) (vs : List Val) (is : List Instr) {D : Wasm.Config}
    (rest : Must H P.choices ((((c.put vs).withField a_1 (nat32 j_1) f).with_ (w₅ :: w₄ :: w₃ :: w₂ :: w₁ :: vs) is).taking i) D) :
    Must H P.choices (c.with_ (.CONST .I32 j_2 :: .REF_ARRAY_ADDR a_2 :: .CONST .I32 j_1 :: .REF_ARRAY_ADDR a_1 :: vs)
      ([.ARRAY_GET (Spec.sx zt_2) x_2, .ARRAY_SET x_1, w₁.toInstr, w₂.toInstr, w₃.toInstr, w₄.toInstr, w₅.toInstr, i] ++ is)).spec D := by
  obtain ⟨v, unpack, pack⟩ := field_again kind
  let c₁ := c.with_ (.CONST .I32 j_2 :: .REF_ARRAY_ADDR a_2 :: .CONST .I32 j_1 :: .REF_ARRAY_ADDR a_1 :: vs) ([.ARRAY_SET x_1, w₁.toInstr, w₂.toInstr, w₃.toInstr, w₄.toInstr, w₅.toInstr, i] ++ is)
  refine Right.on (c := c₁) (right_array_get (c := c₁) types) plain_array_get (get_field (c := c₁) (i := j_2) g₂ elem₂ there unpack _) ?_
  let c₂ := c.with_ (v :: .CONST .I32 j_1 :: .REF_ARRAY_ADDR a_1 :: vs) ([w₁.toInstr, w₂.toInstr, w₃.toInstr, w₄.toInstr, w₅.toInstr, i] ++ is)
  refine Right.on (c := c₂) (right_array_set (c := c₂) types) plain_array_set (set_field (c := c₂) (i := j_1) g₁ elem₁ pack less₁ vs) ?_
  have next : ((c₂.put vs).withField a_1 (nat32 j_1) f).spec = (((c.put vs).withField a_1 (nat32 j_1) f).with_ (w₅ :: w₄ :: w₃ :: w₂ :: w₁ :: vs) is).taking i := by
    show ((((c.put vs).withField a_1 (nat32 j_1) f)).with_ vs (w₁.toInstr :: w₂.toInstr :: w₃.toInstr :: w₄.toInstr :: w₅.toInstr :: i :: is)).spec = _
    rw [value_next, value_next, value_next, value_next, value_next, instr_next]
  rw [next]; exact rest

theorem no_fields {α : Type} (xs : Array α) (j : Nat) : entries xs j 0 = [] := by simp [entries]

theorem array_copy_end {x_1 x_2 : Idx} {a_1 a_2 : Nat} {s_1 s_2 : Arr} {vs : List Val} {is : List Instr} {c : Config} {i_1 i_2 : Nat} (types : TypesOf c.frame.home) (g₁ : c.store.arrays[a_1]? = some s_1) (g₂ : c.store.arrays[a_2]? = some s_2)
    (fits₁ : i_1 ≤ s_1.fields.size) (fits₂ : i_2 ≤ s_2.fields.size) {D : Config} (th : Through c (withArr c.state a_1 s_1.type (splice s_1.fields.toList i_1 [])) vs is D) :
    Must H P.choices ((c.with_ (i32 0 :: i32 i_2 :: .REF_ARRAY_ADDR a_2 :: i32 i_1 :: .REF_ARRAY_ADDR a_1 :: vs) is).taking (.ARRAY_COPY x_1 x_2)) D.spec := by
  obtain ⟨k, e, p⟩ := i32_less (n := 0) (reach_pos .I32)
  obtain ⟨j_1, e₁, p₁⟩ := i32_num i_1
  obtain ⟨j_2, e₂, p₂⟩ := i32_num i_2
  refine Right.on (right_array_copy_one (c := c.with_ (i32 0 :: i32 i_2 :: .REF_ARRAY_ADDR a_2 :: i32 i_1 :: .REF_ARRAY_ADDR a_1 :: vs) is) types) plain_array_copy (c' := c.with_ vs is) ?_ (through_end (i := i_1) g₁ th)
  rw [e, e₁, e₂]
  show copyFieldsOne _ x_1 x_2 (.CONST .I32 k :: .CONST .I32 j_2 :: .REF_ARRAY_ADDR a_2 :: .CONST .I32 j_1 :: .REF_ARRAY_ADDR a_1 :: vs) = _
  have := Nat.mod_le i_1 (reach .I32)
  have := Nat.mod_le i_2 (reach .I32)
  rw [copy_two_arrays, copyArraysOne, ite_eq_right (not_or.mpr ⟨not_beyondArray g₁ _ _ (by omega), not_beyondArray g₂ _ _ (by omega)⟩), ite_eq_left p]; rfl

/-- **All of `array.copy` from the front**. -/
theorem array_copy_up {x_1 x_2 : Idx} {a_1 a_2 : Nat} {zt_1 zt_2 : StorageType} {vs : List Val} {is : List Instr} : ∀ (n : Nat) (c : Config) (i_1 i_2 : Nat) (s_1 s_2 : Arr), TypesOf c.frame.home → c.element? x_1 = some zt_1 → c.element? x_2 = some zt_2 →
    c.store.arrays[a_1]? = some s_1 → c.store.arrays[a_2]? = some s_2 → (∀ f ∈ entries s_2.fields i_2 n, (hasKind zt_1 f && hasKind zt_2 f) = true) → i_1 ≤ i_2 → i_1 + n ≤ s_1.fields.size → i_2 + n ≤ s_2.fields.size → i_1 + n < reach .I32 → i_2 + n < reach .I32 →
    ∀ D, Through c (withArr c.state a_1 s_1.type (splice s_1.fields.toList i_1 (entries s_2.fields i_2 n))) vs is D →
    Must H P.choices ((c.with_ (i32 n :: i32 i_2 :: .REF_ARRAY_ADDR a_2 :: i32 i_1 :: .REF_ARRAY_ADDR a_1 :: vs) is).taking (.ARRAY_COPY x_1 x_2)) D.spec := by
  intro n
  induction n with
  | zero =>
    intro c i_1 i_2 s_1 s_2 types elem₁ elem₂ g₁ g₂ _ _ fits₁ fits₂ far₁ far₂ D th
    rw [no_fields] at th
    exact array_copy_end types g₁ g₂ fits₁ fits₂ th
  | succ n ih =>
    intro c i_1 i_2 s_1 s_2 types elem₁ elem₂ g₁ g₂ kinds le fits₁ fits₂ far₁ far₂ D th
    obtain ⟨k, e, p⟩ := i32_less (n := n + 1) (by omega)
    obtain ⟨j_1, e₁, p₁⟩ := i32_less (n := i_1) (by omega)
    obtain ⟨j_2, e₂, p₂⟩ := i32_less (n := i_2) (by omega)
    have less₂ : i_2 < s_2.fields.size := by omega
    have there : s_2.fields[i_2]? = some s_2.fields[i_2] := Array.getElem?_eq_getElem less₂
    generalize s_2.fields[i_2] = f at there
    have parts : entries s_2.fields i_2 (n + 1) = f :: entries s_2.fields (i_2 + 1) n := part_cons (by rw [Array.getElem?_toList]; exact there)
    rw [parts] at kinds th
    refine Right.on (right_array_copy_one (c := c.with_ (i32 (n + 1) :: i32 i_2 :: .REF_ARRAY_ADDR a_2 :: i32 i_1 :: .REF_ARRAY_ADDR a_1 :: vs) is) types) plain_array_copy
      (c' := c.with_ (.CONST .I32 j_2 :: .REF_ARRAY_ADDR a_2 :: .CONST .I32 j_1 :: .REF_ARRAY_ADDR a_1 :: vs)
        ([.ARRAY_GET (Spec.sx zt_2) x_2, .ARRAY_SET x_1, (Val.REF_ARRAY_ADDR a_1).toInstr, (i32 (i_1 + 1)).toInstr, (Val.REF_ARRAY_ADDR a_2).toInstr, (i32 (i_2 + 1)).toInstr, (i32 n).toInstr, .ARRAY_COPY x_1 x_2] ++ is)) ?_ ?_
    · rw [e, e₁, e₂]
      show copyFieldsOne _ x_1 x_2 (.CONST .I32 k :: .CONST .I32 j_2 :: .REF_ARRAY_ADDR a_2 :: .CONST .I32 j_1 :: .REF_ARRAY_ADDR a_1 :: vs) = _
      have elem₂' : (c.with_ (.CONST .I32 k :: .CONST .I32 j_2 :: .REF_ARRAY_ADDR a_2 :: .CONST .I32 j_1 :: .REF_ARRAY_ADDR a_1 :: vs) is).element? x_2 = some zt_2 := elem₂
      rw [copy_two_arrays, copyArraysOne, ite_eq_right (not_or.mpr ⟨not_beyondArray g₁ _ _ (by omega), not_beyondArray g₂ _ _ (by omega)⟩), ite_eq_right (by omega), elem₂', Option.bind_some, ite_eq_left (by omega), ite_eq_left (by omega), p, p₁, p₂, Nat.add_sub_cancel]; rfl
    · refine copy_field (H := H) (P := P) types elem₁ elem₂ g₁ g₂ (j_1 := j_1) (j_2 := j_2) (by omega) (by rw [p₂]; exact there) (kinds f (by simp)) (.REF_ARRAY_ADDR a_1) (i32 (i_1 + 1)) (.REF_ARRAY_ADDR a_2) (i32 (i_2 + 1)) (i32 n) (.ARRAY_COPY x_1 x_2) vs is (D := D.spec) ?_
      rw [p₁]
      obtain ⟨s', g₂', size, same⟩ := other_fields g₁ g₂ (j := i_1) (by omega) f vs
      have rest := same (i_2 + 1) n (.inl (by omega))
      refine ih ((c.put vs).withField a_1 i_1 f) (i_1 + 1) (i_2 + 1) ⟨s_1.type, s_1.fields.set! i_1 f⟩ s' types elem₁ elem₂ (withField_there g₁ vs _ _) g₂' (by rw [rest]; exact fun f' m => kinds f' (by simp [m])) (by omega) (by simp; omega) (by omega) (by omega) (by omega) D ?_
      rw [rest]
      have same := field_first g₁ vs (i := i_1) f (entries s_2.fields (i_2 + 1) n) (by rw [length_entries (by omega)]; omega)
      exact ⟨th.state.trans same.symm, th.vals, th.code, th.arity, th.blocks, th.callers⟩

/-- **And from the end**. -/
theorem array_copy_down {x_1 x_2 : Idx} {a_1 a_2 : Nat} {zt_1 zt_2 : StorageType} {vs : List Val} {is : List Instr} : ∀ (n : Nat) (c : Config) (i_1 i_2 : Nat) (s_1 s_2 : Arr), TypesOf c.frame.home → c.element? x_1 = some zt_1 → c.element? x_2 = some zt_2 →
    c.store.arrays[a_1]? = some s_1 → c.store.arrays[a_2]? = some s_2 → (∀ f ∈ entries s_2.fields i_2 n, (hasKind zt_1 f && hasKind zt_2 f) = true) → i_2 < i_1 → i_1 + n ≤ s_1.fields.size → i_2 + n ≤ s_2.fields.size → i_1 + n ≤ reach .I32 → i_2 + n ≤ reach .I32 →
    n < reach .I32 → ∀ D, Through c (withArr c.state a_1 s_1.type (splice s_1.fields.toList i_1 (entries s_2.fields i_2 n))) vs is D →
    Must H P.choices ((c.with_ (i32 n :: i32 i_2 :: .REF_ARRAY_ADDR a_2 :: i32 i_1 :: .REF_ARRAY_ADDR a_1 :: vs) is).taking (.ARRAY_COPY x_1 x_2)) D.spec := by
  intro n
  induction n with
  | zero =>
    intro c i_1 i_2 s_1 s_2 types elem₁ elem₂ g₁ g₂ _ _ fits₁ fits₂ far₁ far₂ _ D th
    rw [no_fields] at th
    exact array_copy_end types g₁ g₂ fits₁ fits₂ th
  | succ n ih =>
    intro c i_1 i_2 s_1 s_2 types elem₁ elem₂ g₁ g₂ kinds lt fits₁ fits₂ far₁ far₂ small D th
    obtain ⟨k, e, p⟩ := i32_less (n := n + 1) small
    obtain ⟨j_1, e₁, p₁⟩ := i32_less (n := i_1) (by omega)
    obtain ⟨j_2, e₂, p₂⟩ := i32_less (n := i_2) (by omega)
    obtain ⟨l_1, e₁', p₁'⟩ := i32_less (n := i_1 + n) (by omega)
    obtain ⟨l_2, e₂', p₂'⟩ := i32_less (n := i_2 + n) (by omega)
    have less₂ : i_2 + n < s_2.fields.size := by omega
    have there : s_2.fields[i_2 + n]? = some s_2.fields[i_2 + n] := Array.getElem?_eq_getElem less₂
    generalize s_2.fields[i_2 + n] = f at there
    have parts : entries s_2.fields i_2 (n + 1) = entries s_2.fields i_2 n ++ [f] := part_snoc (by rw [Array.getElem?_toList]; exact there)
    rw [parts] at kinds th
    refine Right.on (right_array_copy_one (c := c.with_ (i32 (n + 1) :: i32 i_2 :: .REF_ARRAY_ADDR a_2 :: i32 i_1 :: .REF_ARRAY_ADDR a_1 :: vs) is) types) plain_array_copy
      (c' := c.with_ (.CONST .I32 l_2 :: .REF_ARRAY_ADDR a_2 :: .CONST .I32 l_1 :: .REF_ARRAY_ADDR a_1 :: vs)
        ([.ARRAY_GET (Spec.sx zt_2) x_2, .ARRAY_SET x_1, (Val.REF_ARRAY_ADDR a_1).toInstr, (i32 i_1).toInstr, (Val.REF_ARRAY_ADDR a_2).toInstr, (i32 i_2).toInstr, (i32 n).toInstr, .ARRAY_COPY x_1 x_2] ++ is)) ?_ ?_
    · rw [e, e₁, e₂]
      show copyFieldsOne _ x_1 x_2 (.CONST .I32 k :: .CONST .I32 j_2 :: .REF_ARRAY_ADDR a_2 :: .CONST .I32 j_1 :: .REF_ARRAY_ADDR a_1 :: vs) = _
      have elem₂' : (c.with_ (.CONST .I32 k :: .CONST .I32 j_2 :: .REF_ARRAY_ADDR a_2 :: .CONST .I32 j_1 :: .REF_ARRAY_ADDR a_1 :: vs) is).element? x_2 = some zt_2 := elem₂
      rw [copy_two_arrays, copyArraysOne, ite_eq_right (not_or.mpr ⟨not_beyondArray g₁ _ _ (by omega), not_beyondArray g₂ _ _ (by omega)⟩), ite_eq_right (by omega), elem₂', Option.bind_some, ite_eq_right (by omega), ite_eq_left (by omega), p, p₁, p₂, Nat.add_sub_cancel,
        show i_1 + (n + 1) - 1 = i_1 + n by omega, show i_2 + (n + 1) - 1 = i_2 + n by omega, e₁', e₂']; rfl
    · refine copy_field (H := H) (P := P) types elem₁ elem₂ g₁ g₂ (j_1 := l_1) (j_2 := l_2) (by omega) (by rw [p₂']; exact there) (kinds f (by simp)) (.REF_ARRAY_ADDR a_1) (i32 i_1) (.REF_ARRAY_ADDR a_2) (i32 i_2) (i32 n) (.ARRAY_COPY x_1 x_2) vs is (D := D.spec) ?_
      rw [p₁']
      obtain ⟨s', g₂', size, same⟩ := other_fields g₁ g₂ (j := i_1 + n) (by omega) f vs
      have rest := same i_2 n (.inr (by omega))
      refine ih ((c.put vs).withField a_1 (i_1 + n) f) i_1 i_2 ⟨s_1.type, s_1.fields.set! (i_1 + n) f⟩ s' types elem₁ elem₂ (withField_there g₁ vs _ _) g₂' (by rw [rest]; exact fun f' m => kinds f' (by simp [m])) lt (by simp; omega) (by omega) (by omega) (by omega) (by omega) D ?_
      rw [rest]
      have same : withArr ((c.put vs).withField a_1 (i_1 + n) f).state a_1 s_1.type (splice (s_1.fields.set! (i_1 + n) f).toList i_1 (entries s_2.fields i_2 n)) = withArr c.state a_1 s_1.type (splice s_1.fields.toList i_1 (entries s_2.fields i_2 n ++ [f])) := by
        rw [state_field g₁, withArr_twice, refs_set _ _ _ (by omega)]
        have l := length_entries (refs := s_2.fields) (i := i_2) (n := n) (by omega)
        have l' := Array.length_toList (xs := s_1.fields)
        have := splice_before s_1.fields.toList [f] (entries s_2.fields i_2 n) (i := i_1) (by rw [l, List.length_singleton, l']; omega)
        rw [l] at this
        rw [this]
      exact ⟨th.state.trans same.symm, th.vals, th.code, th.arity, th.blocks, th.callers⟩

/-- spec 016 FR16: `array.copy`. -/
theorem does_array_copy (t : TypesOf c.frame.home) {x_1 x_2 : Idx} : Does H P.choices (c.taking (.ARRAY_COPY x_1 x_2)) (match copyFields c x_1 x_2 c.frame.vals with
    | some all => writeFields c all
    | none => copyFieldsOne c x_1 x_2 c.frame.vals) := by
  cases all : copyFields c x_1 x_2 c.frame.vals with
  | none => exact (right_array_copy_one t).does plain_array_copy
  | some q =>
    obtain ⟨a_1, i_1, part, vs⟩ := q
    obtain ⟨k, j_2, a_2, j_1, s_1, s_2, zt_1, zt_2, e, g₁, g₂, elem₁, elem₂, rfl, rfl, fits₁, fits₂, far₁, far₂, kinds⟩ : ∃ (k j_2 : Num_ .I32) (a_2 : Nat) (j_1 : Num_ .I32) (s_1 s_2 : Arr) (zt_1 zt_2 : StorageType),
        c.frame.vals = .CONST .I32 k :: .CONST .I32 j_2 :: .REF_ARRAY_ADDR a_2 :: .CONST .I32 j_1 :: .REF_ARRAY_ADDR a_1 :: vs ∧ c.store.arrays[a_1]? = some s_1 ∧ c.store.arrays[a_2]? = some s_2 ∧ c.element? x_1 = some zt_1 ∧ c.element? x_2 = some zt_2 ∧
        nat32 j_1 = i_1 ∧ part = s_2.fields.extract (nat32 j_2) (nat32 j_2 + nat32 k) ∧ i_1 + nat32 k ≤ s_1.fields.size ∧ nat32 j_2 + nat32 k ≤ s_2.fields.size ∧ i_1 + nat32 k < reach .I32 ∧ nat32 j_2 + nat32 k < reach .I32 ∧
        ∀ f ∈ entries s_2.fields (nat32 j_2) (nat32 k), (hasKind zt_1 f && hasKind zt_2 f) = true := by
      unfold copyFields at all
      split at all
      · next v₁ v₂ b₂ v₃ b₁ vs' e =>
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at all
        obtain ⟨_, h₁, _, h₂, _, h₃, _, h₄, _, h₅, zt_1, h₆, zt_2, h₇, s_2, h₈, all⟩ := all
        obtain ⟨k, rfl, rfl⟩ := int?_some h₁
        obtain ⟨j_2, rfl, rfl⟩ := int?_some h₂
        obtain ⟨j_1, rfl, rfl⟩ := int?_some h₃
        obtain ⟨s_1, g₁, rfl⟩ := Option.map_eq_some_iff.mp h₄
        obtain ⟨s', g₂, rfl⟩ := Option.map_eq_some_iff.mp h₅
        obtain rfl : s' = s_2 := Option.some.inj (g₂.symm.trans h₈)
        split at all
        · next ok =>
          cases all
          refine ⟨k, j_2, b₂, j_1, s_1, s', zt_1, zt_2, e, g₁, g₂, h₆, h₇, rfl, rfl, ok.1.1, ok.1.2, ok.2.1.1, ok.2.1.2, fun f m => ?_⟩
          rw [← entries_extract] at m
          exact Array.all_eq_true'.mp ok.2.2 f (Array.mem_toList_iff.mp m)
        · cases all
      · cases all
    refine does_all rfl ?_ ⟨rfl, rfl, rfl, rfl⟩
    rw [taking_eq e, ← i32_nat k, ← i32_nat j_1, ← i32_nat j_2]
    have th := through_fields g₁ vs (nat32 j_1) (s_2.fields.extract (nat32 j_2) (nat32 j_2 + nat32 k)) (by rw [size_entries fits₂]; exact fits₁)
    rw [entries_extract] at th
    by_cases le : nat32 j_1 ≤ nat32 j_2
    · exact array_copy_up (nat32 k) c (nat32 j_1) (nat32 j_2) s_1 s_2 t elem₁ elem₂ g₁ g₂ kinds le fits₁ fits₂ far₁ far₂ _ th
    · exact array_copy_down (nat32 k) c (nat32 j_1) (nat32 j_2) s_1 s_2 t elem₁ elem₂ g₁ g₂ kinds (Nat.lt_of_not_le le) fits₁ fits₂ (Nat.le_of_lt far₁) (Nat.le_of_lt far₂) (nat32_lt k) _ th

end Wasm.Machine
