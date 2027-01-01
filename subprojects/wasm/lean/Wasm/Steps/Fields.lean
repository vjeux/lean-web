import Wasm.Steps.NewArrays

/-!
# Fields that are read from a data segment

(spec 016 FR16)
-/

namespace Wasm.Machine

open Steps Types

variable {H : Host} {P : Profile} {c : Config}

attribute [local irreducible] natAt Spec.ibytes_ Spec.fbytes_ Spec.inv_fbytes_

/-- The instruction that a literal of a storage type stands for, as the rules unpack it. -/
def literal (zt : StorageType) (c : Lit_ zt) : Option Instr := (Spec.cunpack zt).bind fun ct => (Spec.cunpacknum_ zt c ct).map (Spec.const ct)

theorem numAt_int32 (b : ByteArray) (j : Nat) : numAt b j .I32 = some (BitVec.ofNat 32 (natAt b j 4)) := rfl

/-- The bytes of a number of `N` bits. -/
theorem ibytes_at {b : ByteArray} {j N n : Nat} (size : N = 8 * n) (h : j + n ≤ b.size) {i : iN N} : Spec.ibytes_ N i = some (part b j n) ↔ i = BitVec.ofNat N (natAt b j n) := by
  have small := natAt_lt h
  rw [show 256 ^ n = 2 ^ N by rw [size, Nat.pow_mul]] at small
  rw [ibytes_spelt, length_part h, part, ← natAt_eq h]
  constructor
  · rintro ⟨_, e⟩
    apply BitVec.eq_of_toNat_eq
    rw [← e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  · rintro rfl
    exact ⟨size.symm, by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]⟩

/-- Where a literal is a number of so many bits. -/
theorem there_int {b : ByteArray} {j n N : Nat} {o : Instr} {v : Val} (size : N = 8 * n) (h : j + n ≤ b.size) (g : iN N → Option Instr) (e : g (BitVec.ofNat N (natAt b j n)) = some v.toInstr) :
    (∃ c : iN N, Spec.ibytes_ N c = some (part b j n) ∧ g c = some o) ↔ ∃ w, some v = some w ∧ o = w.toInstr := by
  constructor
  · rintro ⟨c, bytes, lit⟩
    rw [(ibytes_at size h).mp bytes, e] at lit
    cases lit; exact ⟨v, rfl, rfl⟩
  · rintro ⟨w, e', rfl⟩
    cases e'
    exact ⟨_, (ibytes_at size h).mpr rfl, e⟩

/-- Where it is a number of a type of numbers. -/
theorem there_float {b : ByteArray} {j : Nat} {o : Instr} (nt : NumType) (h : j + Spec.size nt / 8 ≤ b.size) {zt : StorageType} (g : Num_ nt → Option Instr) (same : valueAt b j zt = (loaded b j nt none).map (Val.CONST nt))
    (e : ∀ c, g c = some (.CONST nt c)) : (∃ c : Num_ nt, Spec.nbytes_ nt c = some (part b j (Spec.size nt / 8)) ∧ g c = some o) ↔ ∃ w, valueAt b j zt = some w ∧ o = w.toInstr := by
  rw [same]
  constructor
  · rintro ⟨c, bytes, lit⟩
    rw [e] at lit
    cases lit; exact ⟨.CONST nt c, by rw [(loaded_whole nt h).mpr bytes]; rfl, rfl⟩
  · rintro ⟨w, e', rfl⟩
    obtain ⟨c, got, rfl⟩ := Option.map_eq_some_iff.mp e'
    exact ⟨c, (loaded_whole nt h).mp got, e c⟩

theorem small_packed {b : ByteArray} {j n N : Nat} (less : N ≤ 32) : Spec.extend__ N 32 .U (BitVec.ofNat N (natAt b j n)) = some (BitVec.ofNat 32 (BitVec.ofNat N (natAt b j n)).toNat) := by
  refine mk_some (Nat.lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by decide) less))

/-- **A value that is read** is the one of the literal whose bytes are there. -/
theorem value_there {b : ByteArray} {j N : Nat} {zt : StorageType} (size : Spec.zsize zt = some N) (h : j + N / 8 ≤ b.size) {o : Instr} :
    (∃ c : Lit_ zt, Spec.zbytes_ zt c = some (part b j (N / 8)) ∧ literal zt c = some o) ↔ ∃ v, valueAt b j zt = some v ∧ o = v.toInstr := by
  cases zt with
  | I32 => cases size; exact there_int (N := 32) (n := 4) (v := .CONST .I32 (BitVec.ofNat 32 (natAt b j 4))) rfl h (literal .I32) rfl
  | I64 => cases size; exact there_int (N := 64) (n := 8) (v := .CONST .I64 (BitVec.ofNat 64 (natAt b j 8))) rfl h (literal .I64) rfl
  | V128 => cases size; exact there_int (N := 128) (n := 16) (v := .VCONST .V128 (BitVec.ofNat 128 (natAt b j 16))) rfl h (literal .V128) rfl
  | I8 =>
    cases size
    exact there_int (N := 8) (n := 1) (v := i32 (BitVec.ofNat 8 (natAt b j 1)).toNat) rfl h (literal .I8) (congrArg (Option.map _) (small_packed (N := 8) (n := 1) (by decide)))
  | I16 =>
    cases size
    exact there_int (N := 16) (n := 2) (v := i32 (BitVec.ofNat 16 (natAt b j 2)).toNat) rfl h (literal .I16) (congrArg (Option.map _) (small_packed (N := 16) (n := 2) (by decide)))
  | F32 => cases size; exact there_float .F32 h (literal .F32) (by show ((numAt b j .F32).map _).bind _ = (numAt b j .F32).map _; cases numAt b j .F32 <;> rfl) fun _ => rfl
  | F64 => cases size; exact there_float .F64 h (literal .F64) (by show ((numAt b j .F64).map _).bind _ = (numAt b j .F64).map _; cases numAt b j .F64 <;> rfl) fun _ => rfl
  | _ => cases size

/-- The values of `n` fields from `j` on. -/
def valuesAt (b : ByteArray) (zt : StorageType) (size : Nat) : Nat → Nat → Option (List Val)
  | 0, _ => some []
  | n + 1, j => (valueAt b j zt).bind fun v => (valuesAt b zt size n (j + size)).map (v :: ·)

theorem valuesAt_length {b : ByteArray} {zt : StorageType} {size : Nat} : ∀ {n j : Nat} {vs : List Val}, valuesAt b zt size n j = some vs → vs.length = n
  | 0, _, _, h => by cases h; rfl
  | n + 1, j, vs, h => by
    obtain ⟨v, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨vs', e, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [List.length_cons, valuesAt_length e]

theorem literal_eq (zt : StorageType) (c : Lit_ zt) : (do
    let consttype ← Spec.cunpack zt
    let lit ← Spec.cunpacknum_ zt c consttype
    some (Spec.const consttype lit)) = literal zt c := by
  unfold literal
  simp only [Option.bind_eq_bind]
  cases Spec.cunpack zt with
  | none => rfl
  | some ct => simp only [Option.bind_some]; cases Spec.cunpacknum_ zt c ct <;> rfl

theorem zbytes_length {zt : StorageType} {N : Nat} (size : Spec.zsize zt = some N) {c : Lit_ zt} {bs : List Byte} (h : Spec.zbytes_ zt c = some bs) : bs.length = N / 8 := by
  have int {N n : Nat} (size : N = 8 * n) {c : iN N} (h : Spec.ibytes_ N c = some bs) : bs.length = n := by have := (ibytes_spelt.mp h).1; omega
  cases zt with
  | I32 => cases size; exact int (n := 4) rfl h
  | I64 => cases size; exact int (n := 8) rfl h
  | V128 => cases size; exact int (n := 16) rfl h
  | I8 => cases size; exact int (n := 1) rfl h
  | I16 => cases size; exact int (n := 2) rfl h
  | F32 => cases size; exact (Numbers.coded_float Numbers.width_32 (k := 4) rfl).length c |> fun ⟨bs', e, l⟩ => by cases h.symm.trans e; exact l
  | F64 => cases size; exact (Numbers.coded_float Numbers.width_64 (k := 8) rfl).length c |> fun ⟨bs', e, l⟩ => by cases h.symm.trans e; exact l
  | _ => cases size

/-- The source's concatenation of pieces that all have `w` elements. -/
theorem concatn_iff {X : Type} : ∀ {xss : List (List X)} {w : Nat} {ys : List X}, Spec.concatn_ xss w = some ys ↔ (∀ xs ∈ xss, xs.length = w) ∧ ys = xss.flatten
  | [], w, ys => by simp [Spec.concatn_, eq_comm]
  | xs :: xss, w, ys => by
    unfold Spec.concatn_
    constructor
    · intro h
      split at h
      · next ok =>
        obtain ⟨zs, e, h⟩ := Option.bind_eq_some_iff.mp h
        cases h
        obtain ⟨all, rfl⟩ := concatn_iff.mp e
        refine ⟨fun l m => ?_, by simp⟩
        rcases List.mem_cons.mp m with rfl | m
        · exact ok.1.symm
        · rw [all l m]; exact ok.1.symm
      · cases h
    · rintro ⟨all, rfl⟩
      have first := all xs (by simp)
      have rest : ∀ l ∈ xss, l.length = xs.length := fun l m => by rw [all l (by simp [m]), first]
      rw [ite_eq_left ⟨first.symm, rest⟩, concatn_iff.mpr ⟨rest, rfl⟩]; simp

theorem mapM_cons_some {α β : Type} {f : α → Option β} {x : α} {xs : List α} {ys : List β} : (x :: xs).mapM f = some ys ↔ ∃ y ys', f x = some y ∧ xs.mapM f = some ys' ∧ ys = y :: ys' := by
  simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨y, h, ys', h', e⟩; cases e; exact ⟨y, ys', h, h', rfl⟩
  · rintro ⟨y, ys', h, h', rfl⟩; exact ⟨y, h, ys', h', rfl⟩

theorem part_add {b : ByteArray} {j m n : Nat} : part b j (m + n) = part b j m ++ part b (j + m) n := by
  unfold part
  rw [List.take_add, List.drop_drop]

/-- **The values that are read** are those of the literals whose bytes are there, one behind the other. -/
theorem values_there {b : ByteArray} {N : Nat} {zt : StorageType} (size : Spec.zsize zt = some N) : ∀ {n j : Nat} {os : List Instr}, j + n * (N / 8) ≤ b.size →
    ((∃ (cs : List (Lit_ zt)) (bss : List (List Byte)), cs.length = n ∧ cs.mapM (fun c => Spec.zbytes_ zt c) = some bss ∧ Spec.concatn_ bss (N / 8) = some (part b j (n * (N / 8))) ∧ cs.mapM (literal zt) = some os) ↔
      ∃ vs, valuesAt b zt (N / 8) n j = some vs ∧ os = valueCode vs)
  | 0, j, os, _ => by
    constructor
    · rintro ⟨cs, bss, l, _, _, h⟩
      cases List.length_eq_zero_iff.mp l
      cases h; exact ⟨[], rfl, rfl⟩
    · rintro ⟨vs, h, rfl⟩
      cases h
      exact ⟨[], [], rfl, rfl, by simp [Spec.concatn_, part], rfl⟩
  | n + 1, j, os, h => by
    have more : (n + 1) * (N / 8) = N / 8 + n * (N / 8) := by rw [Nat.succ_mul, Nat.add_comm]
    rw [more] at h ⊢
    have here : j + N / 8 ≤ b.size := by omega
    have rest : j + N / 8 + n * (N / 8) ≤ b.size := by omega
    have ih (os : List Instr) := values_there (b := b) (zt := zt) size (n := n) (j := j + N / 8) (os := os) rest
    constructor
    · rintro ⟨cs, bss, l, bytes, together, lits⟩
      cases cs with
      | nil => cases l
      | cons c cs =>
        obtain ⟨bs, bss', e₁, e₂, rfl⟩ := mapM_cons_some.mp bytes
        obtain ⟨o, os', e₃, e₄, rfl⟩ := mapM_cons_some.mp lits
        obtain ⟨all, e₅⟩ := concatn_iff.mp together
        rw [part_add, List.flatten_cons] at e₅
        obtain ⟨e₆, e₇⟩ := List.append_inj e₅ (by rw [length_part here, zbytes_length size e₁])
        obtain ⟨v, e₈, rfl⟩ := (value_there size here).mp ⟨c, by rw [e₆]; exact e₁, e₃⟩
        obtain ⟨vs, e₉, rfl⟩ := (ih os').mp ⟨cs, bss', by simpa using l, e₂, concatn_iff.mpr ⟨fun l m => all l (by simp [m]), e₇⟩, e₄⟩
        exact ⟨v :: vs, by rw [valuesAt, e₈, Option.bind_some, e₉]; rfl, rfl⟩
    · rintro ⟨vs, h', rfl⟩
      rw [valuesAt] at h'
      obtain ⟨v, e₁, h'⟩ := Option.bind_eq_some_iff.mp h'
      obtain ⟨vs', e₂, rfl⟩ := Option.map_eq_some_iff.mp h'
      obtain ⟨c, bytes, lit⟩ := (value_there size here (o := v.toInstr)).mpr ⟨v, e₁, rfl⟩
      obtain ⟨cs, bss, l, e₃, e₄, e₅⟩ := (ih (valueCode vs')).mpr ⟨vs', e₂, rfl⟩
      obtain ⟨all, e₆⟩ := concatn_iff.mp e₄
      refine ⟨c :: cs, part b j (N / 8) :: bss, by simp [l], mapM_cons_some.mpr ⟨_, _, bytes, e₃, rfl⟩, concatn_iff.mpr ⟨fun l m => ?_, ?_⟩, mapM_cons_some.mpr ⟨_, _, lit, e₅, rfl⟩⟩
      · rcases List.mem_cons.mp m with rfl | m
        · exact length_part here
        · exact all l m
      · rw [part_add, e₆, List.flatten_cons]

/-- A field of a data segment is its value, packed again. -/
theorem value_field (b : ByteArray) (j : Nat) (zt : StorageType) : (valueAt b j zt).bind (Spec.packfield_ zt) = fieldAt b j zt := by
  have back {N : Nat} (n : Nat) (less : N ≤ 32) : Spec.wrap__ 32 N (BitVec.ofNat 32 (BitVec.ofNat N n).toNat) = BitVec.ofNat N n := by
    apply BitVec.eq_of_toNat_eq
    have small : (BitVec.ofNat N n).toNat < 2 ^ 32 := Nat.lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by decide) less)
    rw [Spec.wrap__, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt (BitVec.isLt _)]
  cases zt with
  | I8 => exact congrArg (fun i => some (FieldVal.PACK .I8 i)) (back (N := 8) (natAt b j 1) (by decide))
  | I16 => exact congrArg (fun i => some (FieldVal.PACK .I16 i)) (back (N := 16) (natAt b j 2) (by decide))
  | I32 => rfl
  | I64 => rfl
  | V128 => rfl
  | F32 => show (((numAt b j .F32).map _).bind _).bind _ = (numAt b j .F32).map _; cases numAt b j .F32 <;> rfl
  | F64 => show (((numAt b j .F64).map _).bind _).bind _ = (numAt b j .F64).map _; cases numAt b j .F64 <;> rfl
  | _ => rfl

theorem fields_go (b : ByteArray) (zt : StorageType) (size : Nat) : ∀ (n j : Nat) (fs : Array FieldVal), fieldsAt.go b zt size n j fs = ((valuesAt b zt size n j).bind fun vs => vs.mapM (Spec.packfield_ zt)).map fun more => fs ++ more.toArray
  | 0, j, fs => by simp [fieldsAt.go, valuesAt]
  | n + 1, j, fs => by
    rw [fieldsAt.go, ← value_field, valuesAt]
    cases valueAt b j zt with
    | none => rfl
    | some v =>
      simp only [Option.bind_some]
      cases pack : Spec.packfield_ zt v with
      | none =>
        cases valuesAt b zt size n (j + size) with
        | none => rfl
        | some vs => simp [pack]
      | some f =>
        show fieldsAt.go b zt size n (j + size) (fs.push f) = _
        rw [fields_go b zt size n (j + size) (fs.push f)]
        cases valuesAt b zt size n (j + size) with
        | none => rfl
        | some vs =>
          simp only [Option.bind_some, Option.map_some, List.mapM_cons, pack, Option.bind_eq_bind]
          cases vs.mapM (Spec.packfield_ zt) with
          | none => rfl
          | some fields => simp

/-- All fields that are read at once. -/
theorem fields_eq (b : ByteArray) (zt : StorageType) (size n j : Nat) : fieldsAt b j n zt size = ((valuesAt b zt size n j).bind fun vs => vs.mapM (Spec.packfield_ zt)).map List.toArray := by
  unfold fieldsAt
  rw [fields_go]
  congr 1
  funext l
  apply Array.ext'
  simp [Array.emptyWithCapacity]

/-! ## Arrays of what a segment has -/

/-- A reference in a field is as it was, and no packed field has one. -/
theorem packed_ref (zt : StorageType) (r : Ref) : Spec.packfield_ zt r.toVal = if isPacked zt then none else some r.toFieldVal := by
  cases zt <;> cases r <;> rfl

theorem packed_refs (zt : StorageType) : ∀ rs : List Ref, (rs.map Ref.toVal).mapM (Spec.packfield_ zt) = if isPacked zt ∧ rs ≠ [] then none else some (rs.map Ref.toFieldVal)
  | [] => by simp
  | r :: rs => by
    rw [List.map_cons, List.mapM_cons, packed_ref, packed_refs zt rs]
    cases isPacked zt <;> simp

theorem two32 (vals : List Val) : (∃ (n j : Num_ .I32) (vs : List Val), vals = .CONST .I32 n :: .CONST .I32 j :: vs) ∨ ∀ (n j : Num_ .I32) (vs : List Val), vals ≠ .CONST .I32 n :: .CONST .I32 j :: vs := by
  by_cases h : ∃ (n j : Num_ .I32) (vs : List Val), vals = .CONST .I32 n :: .CONST .I32 j :: vs
  · exact .inl h
  · exact .inr fun n j vs e => h ⟨n, j, vs, e⟩

theorem int?_nat32 (k : Num_ .I32) : int? (.CONST .I32 k) = some (nat32 k) := rfl

theorem code_refs (rs : List Ref) : rs.map Ref.toInstr = valueCode (rs.map Ref.toVal) := by
  rw [valueCode, List.map_map]; exact List.map_congr_left fun r _ => (code_one_ref r).symm

theorem element_refs {y : Idx} {d : ElemInst} (g : Spec.elem c.state y = some d) : ∃ b e, c.elements? y = some (b, e) ∧ d = e.spec ∧ d.REFS.length = e.refs.size := by
  rw [elem_eq] at g
  obtain ⟨⟨b, e⟩, h, rfl⟩ := Option.map_eq_some_iff.mp g
  exact ⟨b, e, h, rfl, length_elem e⟩

/-- spec 016 FR16: `array.new_elem`. -/
theorem does_array_new_elem (t : TypesOf c.frame.home) {x y : Idx} : Does H P.choices (c.taking (.ARRAY_NEW_ELEM x y)) (arrayNewElem c x y c.frame.vals) := by
  have only {vs z' o} (r : Redex H P.choices c.state vs (.ARRAY_NEW_ELEM x y) z' o) : ∃ (i n : Num_ .I32) (b : Nat) (e : Elem), vs = [.CONST .I32 i, .CONST .I32 n] ∧ z' = c.state ∧ c.elements? y = some (b, e) ∧
      o = if nat32 i + nat32 n > e.refs.size then [.TRAP] else valueCode ((entries e.refs (nat32 i) (nat32 n)).map Ref.toVal) ++ [.ARRAY_NEW_FIXED x n] := by
    cases r with
    | array_new_elem_oob g over =>
      obtain ⟨b, e, h, rfl, l⟩ := element_refs g
      rw [l] at over
      exact ⟨_, _, b, e, rfl, rfl, h, (ite_eq_left over).symm⟩
    | array_new_elem_alloc _ g fits refs =>
      obtain ⟨b, e, h, rfl, l⟩ := element_refs g
      rw [l] at fits
      refine ⟨_, _, b, e, rfl, rfl, h, ?_⟩
      have fits : ¬ nat32 _ + nat32 _ > e.refs.size := Nat.not_lt.mpr fits
      rw [ite_eq_right fits, ← code_refs, refs]; rfl
  have answer (n j : Num_ .I32) (vs : List Val) : arrayNewElem c x y (.CONST .I32 n :: .CONST .I32 j :: vs) = (c.elements? y).bind fun p => if nat32 j + nat32 n > p.2.refs.size then c.trap .elemBounds
      else (c.element? x).bind fun zt => if isPacked zt ∧ nat32 n ≠ 0 then none else c.newArray x ((p.2.refs.extract (nat32 j) (nat32 j + nat32 n)).map Ref.toFieldVal) vs := by
    unfold arrayNewElem Config.elements?
    simp only [int?_nat32, Option.bind_eq_bind, Option.bind_some]
    cases c.frame.home.elems[y.toNat]? with
    | none => rfl
    | some b => simp only [Option.bind_some]; cases c.store.elems[b]? <;> rfl
  rcases two32 c.frame.vals with ⟨n, j, vs, e⟩ | no
  · rw [e, answer]
    cases g : c.elements? y with
    | none =>
      refine (right_none fun ws vs z' o e' r => ?_).does plain_array_new_elem
      obtain ⟨_, _, _, _, _, _, g', _⟩ := only r
      rw [g] at g'; cases g'
    | some p =>
      obtain ⟨b, d⟩ := p
      have there : Spec.elem c.state y = some d.spec := by rw [elem_eq, g]; rfl
      simp only [Option.bind_some]
      have rule : Right H P.choices c (.ARRAY_NEW_ELEM x y) (if nat32 j + nat32 n > d.refs.size then c.trap .elemBounds else some (.step (c.go (((entries d.refs (nat32 j) (nat32 n)).map Ref.toVal).reverse ++ vs) [.ARRAY_NEW_FIXED x n]))) := by
        refine right_says (vs := [.CONST .I32 j, .CONST .I32 n]) (below := vs) (o := some (if nat32 j + nat32 n > d.refs.size then [.TRAP] else valueCode ((entries d.refs (nat32 j) (nat32 n)).map Ref.toVal) ++ [.ARRAY_NEW_FIXED x n])) e
          (fun ws' vs' z' o' e' r => ?_) (fun o' h => ?_) ?_
        · obtain ⟨i', n', _, _, rfl, rfl, g', rfl⟩ := only r
          cases g.symm.trans g'
          rw [e] at e'; cases e'
          exact ⟨rfl, rfl, rfl⟩
        · cases h
          split
          · next over => exact .array_new_elem_oob there (by rw [length_elem]; exact over)
          · next fits =>
            have fits : nat32 j + nat32 n ≤ d.refs.size := Nat.not_lt.mp fits
            rw [← code_refs]
            exact .array_new_elem_alloc (length_entries fits) there (by rw [length_elem]; exact fits) rfl
        · split
          · exact .trap _
          · exact .go _ _
      by_cases over : nat32 j + nat32 n > d.refs.size
      · rw [ite_eq_left over] at rule ⊢
        exact rule.does plain_array_new_elem
      · rw [ite_eq_right over] at rule ⊢
        have fits : nat32 j + nat32 n ≤ d.refs.size := Nat.not_lt.mp over
        have l : ((entries d.refs (nat32 j) (nat32 n)).map Ref.toVal).length = nat32 n := by rw [List.length_map, length_entries fits]
        refine rule.second plain_array_new_elem ?_ ?_
        · have second := (right_array_new_fixed (H := H) (P := P) (c := c.with_ (((entries d.refs (nat32 j) (nat32 n)).map Ref.toVal).reverse ++ vs) c.frame.code) (x := x) (n := n) t).does plain_new_fixed
          have same : arrayNewFixed (c.with_ (((entries d.refs (nat32 j) (nat32 n)).map Ref.toVal).reverse ++ vs) c.frame.code) x (nat32 n) (((entries d.refs (nat32 j) (nat32 n)).map Ref.toVal).reverse ++ vs) =
              (c.element? x).bind fun zt => if isPacked zt ∧ nat32 n ≠ 0 then none else c.newArray x ((d.refs.extract (nat32 j) (nat32 j + nat32 n)).map Ref.toFieldVal) vs := by
            rw [fixed_answer l]
            cases c.element? x with
            | none => rfl
            | some zt =>
              simp only [Option.bind_some, packed_refs]
              have empty : entries d.refs (nat32 j) (nat32 n) ≠ [] ↔ nat32 n ≠ 0 := by
                have l := length_entries fits
                exact not_congr ⟨fun h => by rw [h] at l; exact l.symm, fun h => List.length_eq_zero_iff.mp (l.trans h)⟩
              simp only [empty]
              split
              · rfl
              · simp only [Option.bind_some]
                congr 1
                apply Array.ext'
                rw [Array.toList_map, entries_extract]
          rw [← same]; exact second
        · refine later_bind fun zt _ => ?_
          split
          · trivial
          · exact newArray_later _ _ _
  · have : arrayNewElem c x y c.frame.vals = none := by
      unfold arrayNewElem
      generalize c.frame.vals = vals at no
      rcases vals with _ | ⟨n, _ | ⟨j, vs⟩⟩
      · rfl
      · rfl
      · cases n' : int? n with
        | none => simp only [n', Option.bind_eq_bind, Option.bind_none]
        | some n'' =>
          obtain ⟨k, rfl, _⟩ := int?_some n'
          cases j' : int? j with
          | none => simp only [n', j', Option.bind_eq_bind, Option.bind_some, Option.bind_none]
          | some j'' => obtain ⟨i, rfl, _⟩ := int?_some j'; exact (no k i vs rfl).elim
    rw [this]
    refine (right_none fun ws vs z' o e r => ?_).does plain_array_new_elem
    obtain ⟨i, n, _, _, rfl, _⟩ := only r
    exact no n i ws e

theorem data_there {y : Idx} {d : DataInst} (g : Spec.data c.state y = some d) : ∃ b s, c.segment? y = some (b, s) ∧ d.BYTES = bytesIn s ∧ d.BYTES.length = s.size := by
  rw [data_eq] at g
  obtain ⟨⟨b, s⟩, h, rfl⟩ := Option.map_eq_some_iff.mp g
  exact ⟨b, s, h, rfl, length_bytesIn s⟩

/-- The rules count in bits what the machine counts in bytes. -/
theorem bits_over {i n N l : Nat} (whole : 8 ∣ N) : ((i : Rat) + ((n * N : Nat) : Rat) / 8 > (l : Rat)) ↔ i + n * (N / 8) > l := by
  rw [above_iff (Nat.dvd_mul_left_of_dvd whole n), Nat.mul_div_assoc n whole]

theorem zsize_whole {zt : StorageType} {N : Nat} (h : Spec.zsize zt = some N) : 8 ∣ N := by cases zt <;> cases h <;> decide

/-- spec 016 FR16: `array.new_data`. -/
theorem does_array_new_data (t : TypesOf c.frame.home) {x y : Idx} : Does H P.choices (c.taking (.ARRAY_NEW_DATA x y)) (arrayNewData c x y c.frame.vals) := by
  have only {vs z' o} (r : Redex H P.choices c.state vs (.ARRAY_NEW_DATA x y) z' o) : ∃ (i n : Num_ .I32) (b : Nat) (s : ByteArray) (zt : StorageType) (N : Nat), vs = [.CONST .I32 i, .CONST .I32 n] ∧ z' = c.state ∧ c.segment? y = some (b, s) ∧
      c.element? x = some zt ∧ Spec.zsize zt = some N ∧ ((nat32 i + nat32 n * (N / 8) > s.size ∧ o = [.TRAP]) ∨ nat32 i + nat32 n * (N / 8) ≤ s.size ∧ ∃ vs, valuesAt s zt (N / 8) (nat32 n) (nat32 i) = some vs ∧ o = valueCode vs ++ [.ARRAY_NEW_FIXED x n]) := by
    cases r with
    | array_new_data_oob type exp size g over =>
      obtain ⟨b, s, h, _, l⟩ := data_there g
      rw [l] at over
      exact ⟨_, _, b, s, _, _, rfl, rfl, h, (array_type t).mpr ⟨_, _, type, exp⟩, size, .inl ⟨(bits_over (zsize_whole size)).mp over, rfl⟩⟩
    | array_new_data_num type exp len bytes size whole g _ fits together lits =>
      obtain ⟨b, s, h, same, l⟩ := data_there g
      rw [l, Nat.mul_div_assoc _ whole] at fits
      rw [same, Nat.mul_div_assoc _ whole] at together
      refine ⟨_, _, b, s, _, _, rfl, rfl, h, (array_type t).mpr ⟨_, _, type, exp⟩, size, .inr ⟨fits, ?_⟩⟩
      obtain ⟨vs, e, rfl⟩ := (values_there size fits).mp ⟨_, _, len, bytes, together, by rw [← funext (literal_eq _)]; exact lits⟩
      exact ⟨vs, e, rfl⟩
  have answer (n j : Num_ .I32) (vs : List Val) : arrayNewData c x y (.CONST .I32 n :: .CONST .I32 j :: vs) = (c.segment? y).bind fun p => (c.element? x).bind fun zt => (Spec.zsize zt).bind fun N =>
      if nat32 j + nat32 n * (N / 8) > p.2.size then c.trap .dataBounds else (fieldsAt p.2 (nat32 j) (nat32 n) zt (N / 8)).bind fun fields => c.newArray x fields vs := by
    unfold arrayNewData Config.segment?
    simp only [int?_nat32, Option.bind_eq_bind, Option.bind_some]
    cases c.frame.home.datas[y.toNat]? with
    | none => rfl
    | some b => simp only [Option.bind_some]; cases c.store.datas[b]? <;> rfl
  rcases two32 c.frame.vals with ⟨n, j, vs, e⟩ | no
  · rw [e, answer]
    have missing {answer : Option Next} (none_ : answer = none) (h : ∀ b s zt N, c.segment? y = some (b, s) → c.element? x = some zt → Spec.zsize zt = some N → False) : Does H P.choices (c.taking (.ARRAY_NEW_DATA x y)) answer := by
      rw [none_]
      refine (right_none fun ws vs z' o e' r => ?_).does plain_array_new_data
      obtain ⟨_, _, _, _, _, _, _, _, h₁, h₂, h₃, _⟩ := only r
      exact h _ _ _ _ h₁ h₂ h₃
    cases g : c.segment? y with
    | none => exact missing rfl fun _ _ _ _ h₁ _ _ => by rw [g] at h₁; cases h₁
    | some p =>
      obtain ⟨b, s⟩ := p
      cases elem : c.element? x with
      | none => exact missing rfl fun _ _ _ _ _ h₂ _ => by rw [elem] at h₂; cases h₂
      | some zt =>
        simp only [Option.bind_some]
        cases size : Spec.zsize zt with
        | none => exact missing rfl fun _ _ _ _ _ h₂ h₃ => by cases elem.symm.trans h₂; rw [size] at h₃; cases h₃
        | some N =>
          have there : Spec.data c.state y = some ⟨bytesIn s⟩ := by rw [data_eq, g]; rfl
          obtain ⟨dt, m, type, exp⟩ := (array_type t).mp elem
          simp only [Option.bind_some]
          have rule : Right H P.choices c (.ARRAY_NEW_DATA x y) (if nat32 j + nat32 n * (N / 8) > s.size then c.trap .dataBounds else
              (valuesAt s zt (N / 8) (nat32 n) (nat32 j)).map fun rs => .step (c.go (rs.reverse ++ vs) [.ARRAY_NEW_FIXED x n])) := by
            refine right_says (vs := [.CONST .I32 j, .CONST .I32 n]) (below := vs) (o := if nat32 j + nat32 n * (N / 8) > s.size then some [.TRAP] else
              (valuesAt s zt (N / 8) (nat32 n) (nat32 j)).map fun rs => valueCode rs ++ [.ARRAY_NEW_FIXED x n]) e (fun ws' vs' z' o' e' r => ?_) (fun o' h => ?_) ?_
            · obtain ⟨i', n', _, _, _, _, rfl, rfl, h₁, h₂, h₃, out⟩ := only r
              cases g.symm.trans h₁
              cases elem.symm.trans h₂
              cases size.symm.trans h₃
              rw [e] at e'; cases e'
              refine ⟨rfl, rfl, ?_⟩
              rcases out with ⟨over, rfl⟩ | ⟨fits, rs, h₄, rfl⟩
              · exact ite_eq_left over
              · rw [ite_eq_right (Nat.not_lt.mpr fits), h₄]; rfl
            · split at h
              · next over => cases h; exact .array_new_data_oob type exp size there ((bits_over (zsize_whole size)).mpr (by rw [show (DataInst.mk (bytesIn s)).BYTES.length = s.size from length_bytesIn s]; exact over))
              · next fits =>
                have fits : nat32 j + nat32 n * (N / 8) ≤ s.size := Nat.not_lt.mp fits
                obtain ⟨rs, h₄, rfl⟩ := Option.map_eq_some_iff.mp h
                obtain ⟨cs, bss, l, bytes, together, lits⟩ := (values_there size fits).mpr ⟨rs, h₄, rfl⟩
                have whole := zsize_whole size
                refine .array_new_data_num type exp l bytes size whole there (Nat.dvd_mul_left_of_dvd whole _) ?_ ?_ (by rw [funext (literal_eq zt)]; exact lits)
                · rw [Nat.mul_div_assoc _ whole, show (DataInst.mk (bytesIn s)).BYTES.length = s.size from length_bytesIn s]; exact fits
                · rw [Nat.mul_div_assoc _ whole]; exact together
            · split
              · exact .trap _
              · cases valuesAt s zt (N / 8) (nat32 n) (nat32 j) with
                | none => exact .none_
                | some rs => exact .go _ _
          by_cases over : nat32 j + nat32 n * (N / 8) > s.size
          · rw [ite_eq_left over] at rule ⊢
            exact rule.does plain_array_new_data
          · rw [ite_eq_right over] at rule ⊢
            rw [fields_eq]
            cases read : valuesAt s zt (N / 8) (nat32 n) (nat32 j) with
            | none => rw [read] at rule; exact rule.does plain_array_new_data
            | some rs =>
              rw [read] at rule
              have l : rs.length = nat32 n := valuesAt_length read
              refine rule.second plain_array_new_data ?_ ?_
              · have second := (right_array_new_fixed (H := H) (P := P) (c := c.with_ (rs.reverse ++ vs) c.frame.code) (x := x) (n := n) t).does plain_new_fixed
                have same : arrayNewFixed (c.with_ (rs.reverse ++ vs) c.frame.code) x (nat32 n) (rs.reverse ++ vs) = (((some rs).bind fun vs => vs.mapM (Spec.packfield_ zt)).map List.toArray).bind fun fields => c.newArray x fields vs := by
                  rw [fixed_answer l, elem]
                  simp only [Option.bind_some]
                  cases rs.mapM (Spec.packfield_ zt) <;> rfl
                rw [← same]; exact second
              · exact later_bind fun _ _ => newArray_later _ _ _
  · have : arrayNewData c x y c.frame.vals = none := by
      unfold arrayNewData
      generalize c.frame.vals = vals at no
      rcases vals with _ | ⟨n, _ | ⟨j, vs⟩⟩
      · rfl
      · rfl
      · cases n' : int? n with
        | none => simp only [n', Option.bind_eq_bind, Option.bind_none]
        | some n'' =>
          obtain ⟨k, rfl, _⟩ := int?_some n'
          cases j' : int? j with
          | none => simp only [n', j', Option.bind_eq_bind, Option.bind_some, Option.bind_none]
          | some j'' => obtain ⟨i, rfl, _⟩ := int?_some j'; exact (no k i vs rfl).elim
    rw [this]
    refine (right_none fun ws vs z' o e r => ?_).does plain_array_new_data
    obtain ⟨i, n, _, _, _, _, rfl, _⟩ := only r
    exact no n i ws e

/-! ## Default structures -/

theorem defaults_packed : ∀ {zts : List StorageType} {vs : List Val}, vs.length = zts.length → (∀ v zt, (v, zt) ∈ vs.zip zts → Spec.default_ (Spec.unpack zt) = some (some v)) → (vs.zip zts).mapM (fun (v, zt) => Spec.packfield_ zt v) = zts.mapM defaultField
  | [], [], _, _ => rfl
  | zt :: zts, v :: vs, l, h => by
    have first := h v zt (by simp)
    have rest := defaults_packed (zts := zts) (vs := vs) (by simpa using l) fun v zt m => h v zt (by simp [m])
    simp only [List.zip_cons_cons, List.mapM_cons]
    rw [rest, defaultField_eq, first]; rfl
  | [], _ :: _, l, _ => by simp at l
  | _ :: _, [], l, _ => by simp at l

theorem defaults_some : ∀ {zts : List StorageType} {vs : List Val}, vs.length = zts.length → (∀ v zt, (v, zt) ∈ vs.zip zts → Spec.default_ (Spec.unpack zt) = some (some v)) → ∃ fs, zts.mapM defaultField = some fs
  | [], _, _, _ => ⟨[], rfl⟩
  | zt :: zts, v :: vs, l, h => by
    have first := h v zt (by simp)
    obtain ⟨f, pack⟩ := default_packed first
    obtain ⟨fs, e⟩ := defaults_some (zts := zts) (vs := vs) (by simpa using l) fun v zt m => h v zt (by simp [m])
    exact ⟨f :: fs, mapM_cons_some.mpr ⟨f, fs, by rw [defaultField_eq, first]; exact pack, e, rfl⟩⟩
  | _ :: _, [], l, _ => by simp at l

/-- The default values of these types, if each has one. -/
theorem defaults_exist : ∀ {zts : List StorageType} {fs : List FieldVal}, zts.mapM defaultField = some fs → ∃ vs : List Val, vs.length = zts.length ∧ ∀ v zt, (v, zt) ∈ vs.zip zts → Spec.default_ (Spec.unpack zt) = some (some v)
  | [], _, _ => ⟨[], rfl, fun _ _ m => by simp at m⟩
  | zt :: zts, fs, h => by
    obtain ⟨f, fs', h₁, h₂, rfl⟩ := mapM_cons_some.mp h
    obtain ⟨vs, l, all⟩ := defaults_exist h₂
    rw [defaultField_eq] at h₁
    obtain ⟨v, h₁, _⟩ := Option.bind_eq_some_iff.mp h₁
    obtain ⟨v?, h₁, h₃⟩ := Option.bind_eq_some_iff.mp h₁
    cases h₃
    refine ⟨v :: vs, by simp [l], fun w zt' m => ?_⟩
    have m : (w, zt') = (v, zt) ∨ (w, zt') ∈ vs.zip zts := List.mem_cons.mp m
    rcases m with m | m
    · cases m; exact h₁
    · exact all w zt' m

theorem defaults_unique {zts : List StorageType} {vs ws : List Val} (l : vs.length = zts.length) (l' : ws.length = zts.length) (h : ∀ v zt, (v, zt) ∈ vs.zip zts → Spec.default_ (Spec.unpack zt) = some (some v)) (h' : ∀ v zt, (v, zt) ∈ ws.zip zts → Spec.default_ (Spec.unpack zt) = some (some v)) : vs = ws := by
  induction zts generalizing vs ws with
  | nil => rw [List.length_eq_zero_iff.mp l, List.length_eq_zero_iff.mp l']
  | cons zt zts ih =>
    cases vs with
    | nil => simp at l
    | cons v vs => cases ws with
      | nil => simp at l'
      | cons w ws =>
        have a := h v zt (by simp)
        have b := h' w zt (by simp)
        cases a.symm.trans b
        rw [ih (vs := vs) (ws := ws) (by simpa using l) (by simpa using l') (fun v zt m => h v zt (by simp [m])) fun v zt m => h' v zt (by simp [m])]

/-- spec 016 FR16: `struct.new_default`. -/
theorem does_struct_new_default (t : TypesOf c.frame.home) {x : Idx} : Does H P.choices (c.taking (.STRUCT_NEW_DEFAULT x)) (structNewDefault c x c.frame.vals) := by
  have only {vs z' o} (r : Redex H P.choices c.state vs (.STRUCT_NEW_DEFAULT x) z' o) : ∃ muts zts rs, vs = [] ∧ z' = c.state ∧ muts.length = zts.length ∧ c.fields? x = some (fieldTypes muts zts) ∧ rs.length = zts.length ∧
      (∀ v zt, (v, zt) ∈ rs.zip zts → Spec.default_ (Spec.unpack zt) = some (some v)) ∧ o = valueCode rs ++ [.STRUCT_NEW x] := by
    cases r with | struct_new_default type len exp many all => exact ⟨_, _, _, rfl, rfl, len, struct_type t type exp, many, all, rfl⟩
  have answer : structNewDefault c x c.frame.vals = (c.fields? x).bind fun fts => ((fts.map storageOf).mapM defaultField).bind fun fs => c.newStruct x fs.toArray c.frame.vals := by
    unfold structNewDefault
    simp only [Option.bind_eq_bind]
    cases c.fields? x with
    | none => rfl
    | some fts =>
      simp only [Option.bind_some, List.mapM_map]
      exact congrArg (fun f : FieldType → Option FieldVal => Option.bind (List.mapM f fts) fun fs => c.newStruct x fs.toArray c.frame.vals) (funext fun ⟨_, _⟩ => rfl)
  rw [answer]
  cases f : c.fields? x with
  | none =>
    refine (right_none fun ws vs z' o _ r => ?_).does plain_struct_new_default
    obtain ⟨_, _, _, _, _, _, f', _⟩ := only r
    rw [f] at f'; cases f'
  | some fts =>
    obtain ⟨dt, muts, zts, type, len, exp, rfl⟩ := struct_type' t f
    simp only [Option.bind_some, fieldTypes_storage len]
    have other {muts' zts'} (len' : muts'.length = zts'.length) (f' : c.fields? x = some (fieldTypes muts' zts')) : zts' = zts := by
      rw [f] at f'
      have same := congrArg (List.map storageOf) (Option.some.inj f')
      rw [fieldTypes_storage len, fieldTypes_storage len'] at same; exact same.symm
    cases d : zts.mapM defaultField with
    | none =>
      refine (right_none fun ws vs z' o _ r => ?_).does plain_struct_new_default
      obtain ⟨_, _, rs, _, _, len', f', many, all, _⟩ := only r
      obtain rfl := other len' f'
      obtain ⟨fs, e⟩ := defaults_some many all
      rw [d] at e; cases e
    | some fs =>
      obtain ⟨rs, many, all⟩ := defaults_exist d
      have rule : Right H P.choices c (.STRUCT_NEW_DEFAULT x) (some (.step (c.go (rs.reverse ++ c.frame.vals) [.STRUCT_NEW x]))) := by
        refine right_says (vs := []) (below := c.frame.vals) (o := some (valueCode rs ++ [.STRUCT_NEW x])) rfl (fun ws' vs' z' o' e' r => ?_) (fun o' h => by cases h; exact .struct_new_default type len exp many all) (.go _ _)
        obtain ⟨_, _, rs', rfl, rfl, len', f', many', all', rfl⟩ := only r
        obtain rfl := other len' f'
        rw [defaults_unique many many' all all']
        exact ⟨e'.symm, rfl, rfl⟩
      refine rule.second plain_struct_new_default ?_ (by unfold Config.newStruct; rw [← type_eq, type]; trivial)
      have second := (right_struct_new (H := H) (P := P) (c := c.with_ (rs.reverse ++ c.frame.vals) c.frame.code) (x := x) t).does plain_struct_new
      have same : structNew (c.with_ (rs.reverse ++ c.frame.vals) c.frame.code) x (rs.reverse ++ c.frame.vals) = c.newStruct x fs.toArray c.frame.vals := by
        have s : split (fieldTypes muts zts).length (rs.reverse ++ c.frame.vals) = some (rs.reverse, c.frame.vals) := split_iff.mpr ⟨rfl, by rw [List.length_reverse, many]; simp [fieldTypes, len]⟩
        unfold structNew
        show (c.fields? x).bind _ = _
        rw [f, Option.bind_some, s]
        simp only [Option.bind_eq_bind, Option.bind_some, List.reverse_reverse]
        refine (congrArg (Option.bind · _) ((fields_packed len rs).trans ((defaults_packed many all).trans d))).trans ?_
        rfl
      show Does H P.choices _ (c.newStruct x fs.toArray c.frame.vals)
      rw [← same]; exact second

end Wasm.Machine
