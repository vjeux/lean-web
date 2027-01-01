import Wasm.Steps.Bulk

/-!
# Many entries of a table

(spec 016 FR16)
-/

namespace Wasm.Machine

open Steps Types

variable {H : Host} {P : Profile} {c : Config}

/-! ## One entry -/

/-- The state with other references in the table `a`. -/
def withRefs (z : State) (a : Nat) (type : TableType) (refs : List Ref) : State := ⟨{ z.store with TABLES := z.store.TABLES.set a ⟨type, refs⟩ }, z.frame⟩

theorem withRefs_twice (z : State) (a : Nat) (type : TableType) (one two : List Ref) : withRefs (withRefs z a type one) a type two = withRefs z a type two := by simp [withRefs, List.set_set]

theorem withRefs_same {x : Idx} {a : Nat} {t : Table} (g : c.entries? x = some (a, t)) : withRefs c.state a t.type t.refs.toList = c.state := by
  have h : (c.store.tables.toList.map Table.spec)[a]? = some t.spec := by rw [List.getElem?_map, Array.getElem?_toList, (entries?_some g).2]; rfl
  show (⟨{ c.store.spec with TABLES := (c.store.tables.toList.map Table.spec).set a t.spec }, c.frame.spec⟩ : State) = ⟨c.store.spec, c.frame.spec⟩
  have same {α : Type} {l : List α} {a : Nat} {x : α} (h : l[a]? = some x) : l.set a x = l := by
    obtain ⟨less, rfl⟩ := List.getElem?_eq_some_iff.mp h; exact List.set_getElem_self less
  rw [same h]; rfl

theorem state_refs {x : Idx} {a : Nat} {t : Table} (g : c.entries? x = some (a, t)) (vs : List Val) (f : Array Ref → Array Ref) : ((c.put vs).withTable a f).state = withRefs c.state a t.type (f t.refs).toList :=
  (state_table (c := c.put vs) g _).trans rfl

theorem refs_set {α : Type} (refs : Array α) (i : Nat) (r : α) (h : i < refs.size) : (refs.set! i r).toList = splice refs.toList i [r] := by
  rw [Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds]
  have := set_splice (old := refs.toList) (new := []) (i := i) (a := r) (by simpa using h)
  rw [splice_nil] at this; exact this

theorem set_entry {x : Idx} {a : Nat} {t : Table} (g : c.entries? x = some (a, t)) {at_ : AddrType} {i : Num_ at_.toNumType} {r : Ref} {vs : List Val} (e : c.frame.vals = r.toVal :: .CONST at_.toNumType i :: vs) (less : place i < t.refs.size) :
    tables P (.TABLE_SET x) c = some (.step ((c.put vs).withTable a (·.set! (place i) r))) := by
  unfold tables
  rw [e]
  simp only [table?_eq, g, nat?_addr, ref?_toVal, Option.bind_eq_bind, Option.bind_some, Option.map_some]
  rw [ite_eq_left less]

theorem get_entry {x : Idx} {a : Nat} {t : Table} (g : c.entries? x = some (a, t)) {at_ : AddrType} {i : Num_ at_.toNumType} {r : Ref} {vs : List Val} (e : c.frame.vals = .CONST at_.toNumType i :: vs) (there : t.refs[place i]? = some r) :
    tables P (.TABLE_GET x) c = some (.step (c.put (r.toVal :: vs))) := by
  unfold tables
  rw [e]
  simp only [table?_eq, g, nat?_addr, Option.bind_eq_bind, Option.bind_some, Option.map_some, (entries?_some g).2, there]

theorem withTable_entries {x : Idx} {a : Nat} {t : Table} (g : c.entries? x = some (a, t)) (vs : List Val) (f : Array Ref → Array Ref) : ((c.put vs).withTable a f).entries? x = some (a, ⟨t.type, f t.refs⟩) := by
  obtain ⟨h₁, h₂⟩ := entries?_some g
  have : ((c.put vs).withTable a f).store.tables[a]? = some ⟨t.type, f t.refs⟩ := by
    show (c.store.tables.modify a _)[a]? = _
    rw [Array.getElem?_modify, ite_eq_left rfl, h₂]; rfl
  unfold Config.entries?
  rw [show ((c.put vs).withTable a f).frame.home.tables[x.toNat]? = some a from h₁]
  simp only [Option.bind_some, this, Option.map_some]

theorem withTable_other {x : Idx} {a a' : Nat} {t : Table} (g : c.entries? x = some (a, t)) (other : a' ≠ a) (vs : List Val) (f : Array Ref → Array Ref) : ((c.put vs).withTable a' f).entries? x = some (a, t) := by
  obtain ⟨h₁, h₂⟩ := entries?_some g
  have : ((c.put vs).withTable a' f).store.tables[a]? = some t := by
    show (c.store.tables.modify a' _)[a]? = _
    rw [Array.getElem?_modify, ite_eq_right other, h₂]
  unfold Config.entries?
  rw [show ((c.put vs).withTable a' f).frame.home.tables[x.toNat]? = some a from h₁]
  simp only [Option.bind_some, this, Option.map_some]

/-- The entries of a table from `i` on, `n` of them. -/
def entries {α : Type} (refs : Array α) (i n : Nat) : List α := (refs.toList.drop i).take n

theorem length_entries {α : Type} {refs : Array α} {i n : Nat} (h : i + n ≤ refs.size) : (entries refs i n).length = n := by rw [entries, List.length_take, List.length_drop, Array.length_toList]; omega

theorem entries_extract {α : Type} (refs : Array α) {i n : Nat} : (refs.extract i (i + n)).toList = entries refs i n := by
  rw [Array.toList_extract, List.extract_eq_take_drop, Nat.add_sub_cancel_left]; rfl

theorem size_entries {α : Type} {refs : Array α} {i n : Nat} (h : i + n ≤ refs.size) : (refs.extract i (i + n)).size = n := by rw [← Array.length_toList, entries_extract, length_entries h]

/-- After an entry of one table was written, another part of a table is as it was, also if it is the same table. -/
theorem other_entries {x_1 x_2 : Idx} {a_1 a_2 : Nat} {t_1 t_2 : Table} (g₁ : c.entries? x_1 = some (a_1, t_1)) (g₂ : c.entries? x_2 = some (a_2, t_2)) {j : Nat} (less : j < t_1.refs.size) (r : Ref) (vs : List Val) :
    ∃ t', ((c.put vs).withTable a_1 (·.set! j r)).entries? x_2 = some (a_2, t') ∧ t'.refs.size = t_2.refs.size ∧ ∀ i n, j + 1 ≤ i ∨ i + n ≤ j → entries t'.refs i n = entries t_2.refs i n := by
  by_cases same : a_1 = a_2
  · subst same
    have e : t_1 = t_2 := Option.some.inj ((entries?_some g₁).2.symm.trans (entries?_some g₂).2)
    subst e
    refine ⟨_, withTable_entries g₂ vs _, by simp, fun i n apart => ?_⟩
    simp only [entries]
    rw [refs_set _ _ _ less]
    exact part_splice (one := [_]) (by rw [Array.length_toList]; exact less) apart
  · exact ⟨t_2, withTable_other g₂ same vs _, rfl, fun _ _ _ => rfl⟩

theorem plain_table_set {x : Idx} : Plain (.TABLE_SET x) := ⟨rfl, by simp, fun b m => by cases b <;> simp [Around.wrap]⟩
theorem plain_table_get {x : Idx} : Plain (.TABLE_GET x) := ⟨rfl, by simp, fun b m => by cases b <;> simp [Around.wrap]⟩
theorem plain_table_fill {x : Idx} : Plain (.TABLE_FILL x) := ⟨rfl, by simp, fun b m => by cases b <;> simp [Around.wrap]⟩
theorem plain_table_copy {x_1 x_2 : Idx} : Plain (.TABLE_COPY x_1 x_2) := ⟨rfl, by simp, fun b m => by cases b <;> simp [Around.wrap]⟩
theorem plain_table_init {x y : Idx} : Plain (.TABLE_INIT x y) := ⟨rfl, by simp, fun b m => by cases b <;> simp [Around.wrap]⟩

/-- The next address, as the rules for tables and arrays ask for it. -/
theorem following_instr {at_ : AddrType} {n : Nat} {i : uN (Spec.size at_.toNumType)} (h : uN.mk? (Spec.size at_.toNumType) (n + 1) = some i) : following at_ n = .CONST at_.toNumType (cast (Num__of_AddrType_2 at_) i) := address_instr h

/-! ## `table.fill` -/

/-- There is a table, and some of these places are beyond its end. -/
def beyondTable (c : Config) (x : Idx) (i n : Nat) : Bool := (c.table? x).any fun (_, size) => i + n > size

theorem beyondTable_iff {x : Idx} {i n : Nat} : beyondTable c x i n = true ↔ ∃ t, Spec.table c.state x = some t ∧ i + n > t.REFS.length := by
  unfold beyondTable
  rw [table?_eq, table_eq]
  cases c.entries? x with
  | none => simp
  | some p => simp [length_refs]

def fillingTable (c : Config) (x : Idx) {at_ : AddrType} (i : Num_ at_.toNumType) (w : Val) (k : Num_ at_.toNumType) : Option (List Instr) :=
  if beyondTable c x (place i) (place k) then some [.TRAP]
  else if place k = 0 then some []
  else if place i + 1 < reach at_ then some (valueCode [.CONST at_.toNumType i, w] ++ [.TABLE_SET x, following at_ (place i), w.toInstr, (address at_ (place k - 1)).toInstr, .TABLE_FILL x])
  else none

theorem fill_lists {z z' : State} {at_ at' : AddrType} {i k : Num_ at_.toNumType} {i' k' : Num_ at'.toNumType} {w w' : Val} {o o' : Instr}
    (e : (⟨z, [.CONST at_.toNumType i, w.toInstr, .CONST at_.toNumType k, o]⟩ : Wasm.Config) = ⟨z', [.CONST at'.toNumType i', w'.toInstr, .CONST at'.toNumType k', o']⟩) : z = z' ∧ place i = place i' ∧ place k = place k' ∧ o = o' := by
  obtain ⟨rfl, l⟩ := Wasm.Config.mk.inj e
  obtain ⟨-, p₁, l⟩ := instrs_addr l
  obtain ⟨-, l⟩ := instrs_value l
  obtain ⟨-, p₂, l⟩ := instrs_addr l
  exact ⟨rfl, p₁, p₂, (List.cons.inj l).1⟩

theorem table_fill_only {x : Idx} {vs : List Val} {z' : State} {o : List Instr} (r : Redex H P.choices c.state vs (.TABLE_FILL x) z' o) :
    ∃ (at_ : AddrType) (i : Num_ at_.toNumType) (w : Val) (k : Num_ at_.toNumType), vs = [.CONST at_.toNumType i, w, .CONST at_.toNumType k] ∧ z' = c.state ∧ fillingTable c x i w k = some o := by
  cases r with
  | table_fill_oob g over =>
    refine ⟨_, _, _, _, rfl, rfl, ?_⟩
    unfold fillingTable
    exact ite_eq_left (beyondTable_iff.mpr ⟨_, g, by rw [place_cast]; exact over⟩)
  | table_fill_zero before zero =>
    refine ⟨_, _, _, _, rfl, rfl, ?_⟩
    unfold fillingTable
    rw [ite_eq_right fun h => ?_, ite_eq_left (by rw [place_cast]; exact zero)]
    obtain ⟨_, g, over⟩ := beyondTable_iff.mp h
    exact before (.table_fill_oob g (by rw [place_cast] at over; exact over))
  | table_fill_succ before next some_ less =>
    refine ⟨_, _, _, _, rfl, rfl, ?_⟩
    rw [uncast] at next
    unfold fillingTable
    rw [ite_eq_right fun h => ?_, ite_eq_right (by rw [place_cast]; omega), ite_eq_left (mk_less next), place_cast, address_instr less, following_instr next]
    · rfl
    · obtain ⟨_, g, over⟩ := beyondTable_iff.mp h
      exact before (.table_fill_oob g (by rw [place_cast] at over; exact over))

theorem table_fill_has {x : Idx} {at_ : AddrType} (i : Num_ at_.toNumType) (w : Val) (k : Num_ at_.toNumType) {o : List Instr} (h : fillingTable c x i w k = some o) :
    Redex H P.choices c.state [.CONST at_.toNumType i, w, .CONST at_.toNumType k] (.TABLE_FILL x) c.state o := by
  obtain ⟨n, rfl, e⟩ := num_cast k
  unfold fillingTable at h
  rw [← e] at h
  by_cases over : beyondTable c x (place i) n.toNat = true
  · rw [ite_eq_left over] at h
    obtain ⟨_, g, over⟩ := beyondTable_iff.mp over
    cases h; exact .table_fill_oob g over
  · rw [ite_eq_right over] at h
    have in_ {z : State} {t : TableInst} {at' : AddrType} {i' : Num_ at'.toNumType} {w' : Val} {n' : uN (Spec.size at'.toNumType)} {x' : Idx}
        (e : (⟨c.state, [.CONST at_.toNumType i, w.toInstr, .CONST at_.toNumType (cast (Num__of_AddrType_2 at_) n), .TABLE_FILL x]⟩ : Wasm.Config) = ⟨z, [.CONST at'.toNumType i', w'.toInstr, .CONST at'.toNumType (cast (Num__of_AddrType_2 at') n'), .TABLE_FILL x']⟩)
        (g : Spec.table z x' = some t) (beyond : (cast (Num__of_AddrType at') i').toNat + n'.toNat > t.REFS.length) : False := by
      obtain ⟨rfl, p₁, p₂, e'⟩ := fill_lists e
      cases e'
      rw [place_cast, place_cast] at p₂
      exact over (beyondTable_iff.mpr ⟨_, g, by rw [p₁, p₂]; exact beyond⟩)
    by_cases zero : n.toNat = 0
    · rw [ite_eq_left zero] at h
      cases h
      refine .table_fill_zero (fun h => ?_) zero
      generalize e : (⟨c.state, [.CONST at_.toNumType i, w.toInstr, .CONST at_.toNumType (cast (Num__of_AddrType_2 at_) n), .TABLE_FILL x]⟩ : Wasm.Config) = C at h
      cases h with | table_fill_oob g over' => exact in_ e g over'
    · rw [ite_eq_right zero] at h
      split at h
      · next near =>
        cases h
        have less := mk_some (N := Spec.size at_.toNumType) (n := n.toNat - 1) (by have := n.isLt; omega)
        have next := mk_some (N := Spec.size at_.toNumType) near
        rw [address_instr less, following_instr next]
        refine .table_fill_succ (fun h => ?_) next (by omega) less
        generalize e : (⟨c.state, [.CONST at_.toNumType i, w.toInstr, .CONST at_.toNumType (cast (Num__of_AddrType_2 at_) n), .TABLE_FILL x]⟩ : Wasm.Config) = C at h
        cases h with
        | table_fill_oob g over' => exact in_ e g over'
        | table_fill_zero zero' =>
          obtain ⟨-, -, p₂, -⟩ := fill_lists e
          rw [place_cast, place_cast] at p₂; omega
      · cases h

theorem fillTableOne_eq {x : Idx} {at_ : AddrType} (i : Num_ at_.toNumType) (w : Val) (k : Num_ at_.toNumType) (vs : List Val) : fillTableOne c x (.CONST at_.toNumType k :: w :: .CONST at_.toNumType i :: vs) =
    if beyondTable c x (place i) (place k) then c.trap .tableBounds else if place k = 0 then some (.step (c.put vs))
    else if place i + 1 < reach at_ then some (.step (c.go (w :: .CONST at_.toNumType i :: vs) [.TABLE_SET x, following at_ (place i), w.toInstr, (address at_ (place k - 1)).toInstr, .TABLE_FILL x])) else none := by
  unfold fillTableOne
  simp only [addr?_addr, natOf_addr, Option.bind_eq_bind, Option.bind_some]; rfl

theorem fillTableOne_none {x : Idx} {vals : List Val} (no : ∀ (at_ : AddrType) (i : Num_ at_.toNumType) (w : Val) (k : Num_ at_.toNumType) (vs : List Val), vals ≠ .CONST at_.toNumType k :: w :: .CONST at_.toNumType i :: vs) : fillTableOne c x vals = none := by
  unfold fillTableOne
  rcases vals with _ | ⟨n, _ | ⟨w, _ | ⟨v, vs⟩⟩⟩
  · rfl
  · rfl
  · rfl
  · cases h : addr? v with
    | none => simp only [h, Option.bind_eq_bind, Option.bind_none]
    | some p =>
      obtain ⟨at_, j⟩ := p
      obtain ⟨i, rfl, _⟩ := addr?_some h
      cases h' : natOf at_.toNumType n with
      | none => simp only [h, h', Option.bind_eq_bind, Option.bind_some, Option.bind_none]
      | some m => obtain ⟨k, rfl, _⟩ := natOf_some h'; exact (no at_ i w k vs rfl).elim

/-- spec 016 FR16: one entry of `table.fill`, as the rules take it. -/
theorem right_table_fill_one {x : Idx} : Right H P.choices c (.TABLE_FILL x) (fillTableOne c x c.frame.vals) := by
  rcases fill_ops c.frame.vals with ⟨at_, i, w, k, vs, e⟩ | no
  · rw [e, fillTableOne_eq]
    refine right_says (vs := [.CONST at_.toNumType i, w, .CONST at_.toNumType k]) (below := vs) (o := fillingTable c x i w k) e (fun ws' vs' z' o' e' r => ?_) (fun o' h => table_fill_has i w k h) ?_
    · obtain ⟨at', i', w', k', rfl, rfl, h⟩ := table_fill_only r
      rw [e] at e'
      generalize hk : Val.CONST at_.toNumType k = vk at e'
      generalize hi : Val.CONST at_.toNumType i = vi at e'
      cases e'
      obtain ⟨rfl, p₁⟩ := addr_inj hk
      obtain ⟨-, p₂⟩ := addr_inj hi
      refine ⟨rfl, rfl, ?_⟩
      rw [← h]
      unfold fillingTable
      rw [p₁, p₂, hi]
    · unfold fillingTable
      split
      · exact .trap _
      · split
        · exact .go [] []
        · split
          · exact .go [.CONST at_.toNumType i, w] _
          · exact .none_
  · rw [fillTableOne_none no]
    refine right_none fun ws vs z' o e r => ?_
    obtain ⟨at_, i, w, k, rfl, _⟩ := table_fill_only r
    exact no at_ i w k ws e

theorem not_beyondTable {x : Idx} {a : Nat} {t : Table} (g : c.entries? x = some (a, t)) (vs : List Val) (is : List Instr) {i n : Nat} (h : i + n ≤ t.refs.size) : ¬ beyondTable (c.with_ vs is) x i n = true := by
  show ¬ (c.table? x).any _ = true
  rw [table?_eq, g]; simp; omega

/-- **All of `table.fill`**: entry by entry. -/
theorem table_fill_loop {x : Idx} {a : Nat} {at_ : AddrType} {r : Ref} {vs : List Val} {is : List Instr} : ∀ (n : Nat) (c : Config) (i : Nat) (t : Table), c.entries? x = some (a, t) → i + n ≤ t.refs.size → i + n < reach at_ →
    ∀ D, Through c (withRefs c.state a t.type (splice t.refs.toList i (List.replicate n r))) vs is D →
    Must H P.choices ((c.with_ (address at_ n :: r.toVal :: address at_ i :: vs) is).taking (.TABLE_FILL x)) D.spec := by
  intro n
  induction n with
  | zero =>
    intro c i t g fits far D th
    obtain ⟨k, e, p⟩ := address_less (at_ := at_) (n := 0) (reach_pos at_)
    obtain ⟨j, e', p'⟩ := address_less (at_ := at_) (n := i) far
    refine Right.on (right_table_fill_one (c := c.with_ (address at_ 0 :: r.toVal :: address at_ i :: vs) is)) plain_table_fill (c' := c.with_ vs is) ?_ ?_
    · rw [e, e']
      show fillTableOne _ x (.CONST at_.toNumType k :: r.toVal :: .CONST at_.toNumType j :: vs) = _
      rw [fillTableOne_eq, ite_eq_right (not_beyondTable g _ _ (by omega)), ite_eq_left p]; rfl
    · rw [List.replicate_zero, splice_nil, withRefs_same g] at th
      rw [Through.spec (c := c) (D := c.with_ vs is) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ th]; exact .here
  | succ n ih =>
    intro c i t g fits far D th
    obtain ⟨k, e, p⟩ := address_less (at_ := at_) (n := n + 1) (by omega)
    obtain ⟨j, e', p'⟩ := address_less (at_ := at_) (n := i) (by omega)
    let c₁ := (c.put vs).withTable a (·.set! i r)
    refine Right.on (right_table_fill_one (c := c.with_ (address at_ (n + 1) :: r.toVal :: address at_ i :: vs) is)) plain_table_fill
      (c' := c.with_ (r.toVal :: .CONST at_.toNumType j :: vs) ([.TABLE_SET x, following at_ i, r.toVal.toInstr, (address at_ n).toInstr, .TABLE_FILL x] ++ is)) ?_ ?_
    · rw [e, e']
      show fillTableOne _ x (.CONST at_.toNumType k :: r.toVal :: .CONST at_.toNumType j :: vs) = _
      rw [fillTableOne_eq, ite_eq_right (not_beyondTable g _ _ (by omega)), ite_eq_right (by omega), ite_eq_left (by omega), p, p', Nat.add_sub_cancel]; rfl
    · let c₂ := c.with_ (r.toVal :: .CONST at_.toNumType j :: vs) ([following at_ i, r.toVal.toInstr, (address at_ n).toInstr, .TABLE_FILL x] ++ is)
      refine Right.on (c := c₂) right_table_set plain_table_set (set_entry (P := P) (c := c₂) g rfl (by omega)) ?_
      have next : ((c₂.put vs).withTable a (·.set! (place j) r)).spec = (c₁.with_ (address at_ n :: r.toVal :: address at_ (i + 1) :: vs) is).taking (.TABLE_FILL x) := by
        rw [p']
        show (c₁.with_ vs ((address at_ (i + 1)).toInstr :: r.toVal.toInstr :: (address at_ n).toInstr :: .TABLE_FILL x :: is)).spec = _
        rw [value_next, value_next, value_next, instr_next]
      rw [next]
      refine ih c₁ (i + 1) _ (withTable_entries g vs _) (by simp; omega) (by omega) D ?_
      have same : withRefs c₁.state a t.type (splice (t.refs.set! i r).toList (i + 1) (List.replicate n r)) = withRefs c.state a t.type (splice t.refs.toList i (List.replicate (n + 1) r)) := by
        rw [state_refs g, withRefs_twice, refs_set _ _ _ (by omega)]
        have := splice_splice t.refs.toList [r] (List.replicate n r) (i := i) (by have l := Array.length_toList (xs := t.refs); rw [List.length_replicate, List.length_singleton, l]; omega)
        rw [List.length_singleton] at this
        rw [this]; rfl
      exact ⟨th.state.trans same.symm, th.vals, th.code, th.arity, th.blocks, th.callers⟩

theorem refs_fold (refs : Array Ref) (i : Nat) (r : Ref) : ∀ n, i + n ≤ refs.size → (n.fold (init := refs) fun k _ refs => refs.set! (i + k) r).toList = splice refs.toList i (List.replicate n r)
  | 0, _ => by simp [splice_nil]
  | n + 1, h => by
    have ih := refs_fold refs i r n (by omega)
    have size : (n.fold (init := refs) fun k _ refs => refs.set! (i + k) r).size = refs.size := by
      rw [← Array.length_toList, ih, length_splice (by rw [List.length_replicate, Array.length_toList]; omega), Array.length_toList]
    rw [Nat.fold_succ, refs_set _ _ _ (by rw [size]; omega), ih]
    have := splice_splice refs.toList (List.replicate n r) [r] (i := i) (by have l := Array.length_toList (xs := refs); rw [List.length_replicate, List.length_singleton, l]; omega)
    rw [List.length_replicate] at this
    rw [this, List.replicate_succ']

/-- spec 016 FR16: `table.fill`. -/
theorem does_table_fill {x : Idx} : Does H P.choices (c.taking (.TABLE_FILL x)) (tables P (.TABLE_FILL x) c) := by
  have step : tables P (.TABLE_FILL x) c = match fillTable c x c.frame.vals with
      | some (a, i, r, n, vs) => some (.step ((c.put vs).withTable a fun refs => n.fold (init := refs) fun k _ refs => refs.set! (i + k) r))
      | none => fillTableOne c x c.frame.vals := by unfold tables; cases c.frame.vals <;> rfl
  rw [step]
  cases all : fillTable c x c.frame.vals with
  | none => exact right_table_fill_one.does plain_table_fill
  | some p =>
    obtain ⟨a, i, r, n, vs⟩ := p
    obtain ⟨at_, k, j, t, e, g, rfl, rfl, fits, far⟩ : ∃ (at_ : AddrType) (k j : Num_ at_.toNumType) (t : Table), c.frame.vals = .CONST at_.toNumType k :: r.toVal :: .CONST at_.toNumType j :: vs ∧
        c.entries? x = some (a, t) ∧ place j = i ∧ place k = n ∧ i + n ≤ t.refs.size ∧ i + n < reach at_ := by
      unfold fillTable at all
      split at all
      · next v₁ w v₂ vs' e =>
        rw [table?_eq] at all
        cases g : c.entries? x with
        | none => rw [g] at all; cases all
        | some p =>
          rw [g] at all
          cases h : addr? v₂ with
          | none => rw [h] at all; cases all
          | some q =>
            obtain ⟨at_, j'⟩ := q
            obtain ⟨j, rfl, pj⟩ := addr?_some h
            rw [h] at all
            cases h'' : ref? w with
            | none => rw [h''] at all; cases all
            | some r' =>
              cases h' : natOf at_.toNumType v₁ with
              | none => simp only [h', h'', Option.map_some, Option.bind_eq_bind, Option.bind_some, Option.bind_none] at all; cases all
              | some n' =>
                obtain ⟨k, rfl, pk⟩ := natOf_some h'
                simp only [h', h'', Option.map_some, Option.bind_eq_bind, Option.bind_some] at all
                split at all
                · next ok => cases all; exact ⟨at_, k, j, p.2, by rw [e, ref?_some h''], rfl, pj, pk, ok⟩
                · cases all
      · cases all
    refine does_all rfl ?_ ⟨rfl, rfl, rfl, rfl⟩
    rw [taking_eq e, ← address_place k, ← address_place j]
    refine table_fill_loop (place k) c (place j) t g fits far _ ⟨?_, rfl, rfl, rfl, rfl, rfl⟩
    rw [state_refs g, refs_fold _ _ _ _ fits]

/-! ## `table.copy` -/

theorem outsideTable_iff {x_1 x_2 : Idx} {i_1 i_2 n : Nat} : outside (c.table? x_1) (c.table? x_2) i_1 i_2 n = true ↔
    ∃ t_1 t_2, Spec.table c.state x_1 = some t_1 ∧ Spec.table c.state x_2 = some t_2 ∧ (i_1 + n > t_1.REFS.length ∨ i_2 + n > t_2.REFS.length) := by
  rw [table?_eq, table?_eq, table_eq, table_eq]
  cases c.entries? x_1 with
  | none => simp [outside]
  | some p => cases c.entries? x_2 with
    | none => simp [outside]
    | some q => simp [outside, length_refs]

/-- What the rules give for `table.copy`, if they give something. -/
def copyingTable (c : Config) (x_1 x_2 : Idx) {at_1 at_2 at' : AddrType} (i_1 : Num_ at_1.toNumType) (i_2 : Num_ at_2.toNumType) (k : Num_ at'.toNumType) : Option (List Instr) :=
  if outside (c.table? x_1) (c.table? x_2) (place i_1) (place i_2) (place k) then some [.TRAP]
  else if place k = 0 then some []
  else if place i_1 ≤ place i_2 then
    if place i_1 + 1 < reach at_1 ∧ place i_2 + 1 < reach at_2 then
      some (valueCode [.CONST at_1.toNumType i_1, .CONST at_2.toNumType i_2] ++ [.TABLE_GET x_2, .TABLE_SET x_1, following at_1 (place i_1), following at_2 (place i_2), (address at' (place k - 1)).toInstr, .TABLE_COPY x_1 x_2])
    else none
  else if place i_1 + place k ≤ reach at_1 ∧ place i_2 + place k ≤ reach at_2 then
    some (valueCode [address at_1 (place i_1 + place k - 1), address at_2 (place i_2 + place k - 1)] ++ [.TABLE_GET x_2, .TABLE_SET x_1, .CONST at_1.toNumType i_1, .CONST at_2.toNumType i_2, (address at' (place k - 1)).toInstr, .TABLE_COPY x_1 x_2])
  else none

theorem table_copy_only {x_1 x_2 : Idx} {vs : List Val} {z' : State} {o : List Instr} (r : Redex H P.choices c.state vs (.TABLE_COPY x_1 x_2) z' o) :
    ∃ (at_1 at_2 at' : AddrType) (i_1 : Num_ at_1.toNumType) (i_2 : Num_ at_2.toNumType) (k : Num_ at'.toNumType), vs = [.CONST at_1.toNumType i_1, .CONST at_2.toNumType i_2, .CONST at'.toNumType k] ∧ z' = c.state ∧ copyingTable c x_1 x_2 i_1 i_2 k = some o := by
  cases r with
  | table_copy_oob g g' over =>
    refine ⟨_, _, _, _, _, _, rfl, rfl, ?_⟩
    rw [copyingTable, ite_eq_left (outsideTable_iff.mpr ⟨_, _, g, g', by rw [place_cast]; exact over⟩)]
  | table_copy_zero before zero =>
    refine ⟨_, _, _, _, _, _, rfl, rfl, ?_⟩
    rw [copyingTable, ite_eq_right fun h => ?_, ite_eq_left (by rw [place_cast]; exact zero)]
    obtain ⟨_, _, g, g', over⟩ := outsideTable_iff.mp h
    exact before (.table_copy_oob g g' (by rw [place_cast] at over; exact over))
  | table_copy_le before le a b some_ less =>
    refine ⟨_, _, _, _, _, _, rfl, rfl, ?_⟩
    rw [uncast] at a b
    rw [copyingTable, ite_eq_right fun h => ?_, ite_eq_right (by rw [place_cast]; omega), ite_eq_left le, ite_eq_left ⟨mk_less a, mk_less b⟩, place_cast, address_instr less, following_instr a, following_instr b]
    · rfl
    · obtain ⟨_, _, g, g', over⟩ := outsideTable_iff.mp h
      exact before (.table_copy_oob g g' (by rw [place_cast] at over; exact over))
  | table_copy_gt before p a p' b some_ less =>
    refine ⟨_, _, _, _, _, _, rfl, rfl, ?_⟩
    rename_i at_1 i_1 at_2 i_2 at' n c₁ c₂ c₃
    have lower : ¬ place i_1 ≤ place i_2 := fun le => before (.table_copy_le le)
    rw [uncast] at a b
    have la := mk_less a
    have lb := mk_less b
    rw [copyingTable, ite_eq_right fun h => ?_, ite_eq_right (by rw [place_cast]; omega), ite_eq_right lower, ite_eq_left (by rw [place_cast]; omega), place_cast, address_instr less]
    · show some [(address at_1 _).toInstr, (address at_2 _).toInstr, _, _, _, _, _, _] = _
      rw [address_instr a, address_instr b]
    · obtain ⟨_, _, g, g', over⟩ := outsideTable_iff.mp h
      exact before (.table_copy_oob g g' (by rw [place_cast] at over; exact over))

theorem table_copy_has {x_1 x_2 : Idx} {at_1 at_2 at' : AddrType} (i_1 : Num_ at_1.toNumType) (i_2 : Num_ at_2.toNumType) (k : Num_ at'.toNumType) {o : List Instr} (h : copyingTable c x_1 x_2 i_1 i_2 k = some o) :
    Redex H P.choices c.state [.CONST at_1.toNumType i_1, .CONST at_2.toNumType i_2, .CONST at'.toNumType k] (.TABLE_COPY x_1 x_2) c.state o := by
  obtain ⟨n, rfl, e⟩ := num_cast k
  unfold copyingTable at h
  rw [← e] at h
  by_cases over : outside (c.table? x_1) (c.table? x_2) (place i_1) (place i_2) n.toNat = true
  · rw [ite_eq_left over] at h
    obtain ⟨_, _, g, g', over⟩ := outsideTable_iff.mp over
    cases h; exact .table_copy_oob g g' over
  · rw [ite_eq_right over] at h
    have in_ {z : State} {m m' : TableInst} {at_1' at_2' at'' : AddrType} {j_1 : Num_ at_1'.toNumType} {j_2 : Num_ at_2'.toNumType} {n' : uN (Spec.size at''.toNumType)} {y_1 y_2 : Idx}
        (e : (⟨c.state, [.CONST at_1.toNumType i_1, .CONST at_2.toNumType i_2, .CONST at'.toNumType (cast (Num__of_AddrType_2 at') n), .TABLE_COPY x_1 x_2]⟩ : Wasm.Config) =
          ⟨z, [.CONST at_1'.toNumType j_1, .CONST at_2'.toNumType j_2, .CONST at''.toNumType (cast (Num__of_AddrType_2 at'') n'), .TABLE_COPY y_1 y_2]⟩)
        (g : Spec.table z y_1 = some m) (g' : Spec.table z y_2 = some m') (beyond : (cast (Num__of_AddrType at_1') j_1).toNat + n'.toNat > m.REFS.length ∨ (cast (Num__of_AddrType at_2') j_2).toNat + n'.toNat > m'.REFS.length) : False := by
      obtain ⟨rfl, p₁, p₂, p₃, e⟩ := copy_lists e
      cases e
      rw [place_cast, place_cast] at p₃
      refine over (outsideTable_iff.mpr ⟨_, _, g, g', ?_⟩)
      rw [p₁, p₂, p₃]; exact beyond
    by_cases zero : n.toNat = 0
    · rw [ite_eq_left zero] at h
      cases h
      refine .table_copy_zero (fun h => ?_) zero
      generalize e : (⟨c.state, [.CONST at_1.toNumType i_1, .CONST at_2.toNumType i_2, .CONST at'.toNumType (cast (Num__of_AddrType_2 at') n), .TABLE_COPY x_1 x_2]⟩ : Wasm.Config) = C at h
      cases h with | table_copy_oob g g' over' => exact in_ e g g' over'
    · rw [ite_eq_right zero] at h
      have less := mk_some (N := Spec.size at'.toNumType) (n := n.toNat - 1) (by have := n.isLt; omega)
      have not_zero {at_1' at_2' at'' : AddrType} {j_1 : Num_ at_1'.toNumType} {j_2 : Num_ at_2'.toNumType} {n' : uN (Spec.size at''.toNumType)} {y_1 y_2 : Idx} {z : State}
          (e : (⟨c.state, [.CONST at_1.toNumType i_1, .CONST at_2.toNumType i_2, .CONST at'.toNumType (cast (Num__of_AddrType_2 at') n), .TABLE_COPY x_1 x_2]⟩ : Wasm.Config) =
            ⟨z, [.CONST at_1'.toNumType j_1, .CONST at_2'.toNumType j_2, .CONST at''.toNumType (cast (Num__of_AddrType_2 at'') n'), .TABLE_COPY y_1 y_2]⟩) (zero' : n'.toNat = 0) : False := by
        obtain ⟨-, -, -, p₃, -⟩ := copy_lists e
        rw [place_cast, place_cast] at p₃; omega
      by_cases le : place i_1 ≤ place i_2
      · rw [ite_eq_left le] at h
        split at h
        · next near =>
          cases h
          have a := mk_some (N := Spec.size at_1.toNumType) near.1
          have b := mk_some (N := Spec.size at_2.toNumType) near.2
          rw [address_instr less, following_instr a, following_instr b]
          refine .table_copy_le (fun h => ?_) le a b (by omega) less
          generalize e : (⟨c.state, [.CONST at_1.toNumType i_1, .CONST at_2.toNumType i_2, .CONST at'.toNumType (cast (Num__of_AddrType_2 at') n), .TABLE_COPY x_1 x_2]⟩ : Wasm.Config) = C at h
          cases h with
          | table_copy_oob g g' over' => exact in_ e g g' over'
          | table_copy_zero zero' => exact not_zero e zero'
        · cases h
      · rw [ite_eq_right le] at h
        split at h
        · next far =>
          cases h
          have a := mk_some (N := Spec.size at_1.toNumType) (n := place i_1 + n.toNat - 1) (by have := far.1; unfold reach at this; omega)
          have b := mk_some (N := Spec.size at_2.toNumType) (n := place i_2 + n.toNat - 1) (by have := far.2; unfold reach at this; omega)
          show Redex H P.choices c.state _ _ _ [(address at_1 _).toInstr, (address at_2 _).toInstr, _, _, _, _, _, _]
          rw [address_instr less, address_instr a, address_instr b]
          refine .table_copy_gt (fun h => ?_) (by rw [uncast]; omega) a (by rw [uncast]; omega) b (by omega) less
          generalize e : (⟨c.state, [.CONST at_1.toNumType i_1, .CONST at_2.toNumType i_2, .CONST at'.toNumType (cast (Num__of_AddrType_2 at') n), .TABLE_COPY x_1 x_2]⟩ : Wasm.Config) = C at h
          cases h with
          | table_copy_oob g g' over' => exact in_ e g g' over'
          | table_copy_zero zero' => exact not_zero e zero'
          | table_copy_le le' =>
            obtain ⟨-, p₁, p₂, -, -⟩ := copy_lists e
            rw [uncast, uncast] at le'; omega
        · cases h

theorem copyTableOne_eq {x_1 x_2 : Idx} {at_1 at_2 at' : AddrType} (i_1 : Num_ at_1.toNumType) (i_2 : Num_ at_2.toNumType) (k : Num_ at'.toNumType) (vs : List Val) :
    copyTableOne c x_1 x_2 (.CONST at'.toNumType k :: .CONST at_2.toNumType i_2 :: .CONST at_1.toNumType i_1 :: vs) =
    if outside (c.table? x_1) (c.table? x_2) (place i_1) (place i_2) (place k) then c.trap .tableBounds
    else if place k = 0 then some (.step (c.put vs))
    else if place i_1 ≤ place i_2 then
      if place i_1 + 1 < reach at_1 ∧ place i_2 + 1 < reach at_2 then
        some (.step (c.go (.CONST at_2.toNumType i_2 :: .CONST at_1.toNumType i_1 :: vs) [.TABLE_GET x_2, .TABLE_SET x_1, following at_1 (place i_1), following at_2 (place i_2), (address at' (place k - 1)).toInstr, .TABLE_COPY x_1 x_2]))
      else none
    else if place i_1 + place k ≤ reach at_1 ∧ place i_2 + place k ≤ reach at_2 then
      some (.step (c.go (address at_2 (place i_2 + place k - 1) :: address at_1 (place i_1 + place k - 1) :: vs)
        [.TABLE_GET x_2, .TABLE_SET x_1, .CONST at_1.toNumType i_1, .CONST at_2.toNumType i_2, (address at' (place k - 1)).toInstr, .TABLE_COPY x_1 x_2]))
    else none := by
  unfold copyTableOne
  simp only [addr?_addr, Option.bind_eq_bind, Option.bind_some]; rfl

theorem copyTableOne_none {x_1 x_2 : Idx} {vals : List Val} (no : ∀ (at_1 at_2 at' : AddrType) (i_1 : Num_ at_1.toNumType) (i_2 : Num_ at_2.toNumType) (k : Num_ at'.toNumType) (vs : List Val), vals ≠ .CONST at'.toNumType k :: .CONST at_2.toNumType i_2 :: .CONST at_1.toNumType i_1 :: vs) :
    copyTableOne c x_1 x_2 vals = none := by
  unfold copyTableOne
  rcases vals with _ | ⟨n, _ | ⟨w, _ | ⟨v, vs⟩⟩⟩
  · rfl
  · rfl
  · rfl
  · cases h : addr? v with
    | none => simp only [h, Option.bind_eq_bind, Option.bind_none]
    | some p =>
      obtain ⟨i, rfl, _⟩ := addr?_some (show addr? v = some (p.1, p.2) from h)
      cases h' : addr? w with
      | none => simp only [h, h', Option.bind_eq_bind, Option.bind_some, Option.bind_none]
      | some q =>
        obtain ⟨j, rfl, _⟩ := addr?_some (show addr? w = some (q.1, q.2) from h')
        cases h'' : addr? n with
        | none => simp only [h, h', h'', Option.bind_eq_bind, Option.bind_some, Option.bind_none]
        | some r => obtain ⟨k, rfl, _⟩ := addr?_some (show addr? n = some (r.1, r.2) from h''); exact (no _ _ _ i j k vs rfl).elim

/-- spec 016 FR16: one entry of `table.copy`, as the rules take it. -/
theorem right_table_copy_one {x_1 x_2 : Idx} : Right H P.choices c (.TABLE_COPY x_1 x_2) (copyTableOne c x_1 x_2 c.frame.vals) := by
  rcases copy_ops c.frame.vals with ⟨at_1, at_2, at', i_1, i_2, k, vs, e⟩ | no
  · rw [e, copyTableOne_eq]
    refine right_says (vs := [.CONST at_1.toNumType i_1, .CONST at_2.toNumType i_2, .CONST at'.toNumType k]) (below := vs) (o := copyingTable c x_1 x_2 i_1 i_2 k) e (fun ws' vs' z' o' e' r => ?_) (fun o' h => table_copy_has i_1 i_2 k h) ?_
    · obtain ⟨_, _, _, j_1, j_2, k', rfl, rfl, h⟩ := table_copy_only r
      rw [e] at e'
      generalize hk : Val.CONST at'.toNumType k = vk at e'
      generalize h₁ : Val.CONST at_1.toNumType i_1 = v₁ at e'
      generalize h₂ : Val.CONST at_2.toNumType i_2 = v₂ at e'
      cases e'
      obtain ⟨rfl, pk⟩ := addr_inj hk
      obtain ⟨rfl, p₁⟩ := addr_inj h₁
      obtain ⟨rfl, p₂⟩ := addr_inj h₂
      refine ⟨rfl, rfl, ?_⟩
      have i₁ : Instr.CONST at_1.toNumType i_1 = .CONST at_1.toNumType j_1 := congrArg Val.toInstr h₁
      have i₂ : Instr.CONST at_2.toNumType i_2 = .CONST at_2.toNumType j_2 := congrArg Val.toInstr h₂
      rw [← h]
      unfold copyingTable
      rw [pk, p₁, p₂, h₁, h₂, i₁, i₂]
    · unfold copyingTable
      split
      · exact .trap _
      · split
        · exact .go [] []
        · split
          · split
            · exact .go [.CONST at_1.toNumType i_1, .CONST at_2.toNumType i_2] _
            · exact .none_
          · split
            · exact .go [address at_1 _, address at_2 _] _
            · exact .none_
  · rw [copyTableOne_none no]
    refine right_none fun ws vs z' o e r => ?_
    obtain ⟨at_1, at_2, at', i_1, i_2, k, rfl, _⟩ := table_copy_only r
    exact no at_1 at_2 at' i_1 i_2 k ws e

theorem not_outsideTable {x_1 x_2 : Idx} {a_1 a_2 : Nat} {t_1 t_2 : Table} (g₁ : c.entries? x_1 = some (a_1, t_1)) (g₂ : c.entries? x_2 = some (a_2, t_2)) (vs : List Val) (is : List Instr) {i_1 i_2 n : Nat} (h₁ : i_1 + n ≤ t_1.refs.size) (h₂ : i_2 + n ≤ t_2.refs.size) :
    ¬ outside ((c.with_ vs is).table? x_1) ((c.with_ vs is).table? x_2) i_1 i_2 n = true := by
  show ¬ outside (c.table? x_1) (c.table? x_2) i_1 i_2 n = true
  rw [table?_eq, table?_eq, g₁, g₂]; simp [outside]; omega

/-- One reference from one place to another, and what stands behind. -/
theorem copy_entry {c : Config} {x_1 x_2 : Idx} {a_1 a_2 : Nat} {t_1 t_2 : Table} (g₁ : c.entries? x_1 = some (a_1, t_1)) (g₂ : c.entries? x_2 = some (a_2, t_2)) {at_1 at_2 : AddrType} {j_1 : Num_ at_1.toNumType} {j_2 : Num_ at_2.toNumType}
    (less₁ : place j_1 < t_1.refs.size) {r : Ref} (there : t_2.refs[place j_2]? = some r) (w₁ w₂ w₃ : Val) (i : Instr) (vs : List Val) (is : List Instr) {D : Wasm.Config}
    (rest : Must H P.choices ((((c.put vs).withTable a_1 (·.set! (place j_1) r)).with_ (w₃ :: w₂ :: w₁ :: vs) is).taking i) D) :
    Must H P.choices (c.with_ (.CONST at_2.toNumType j_2 :: .CONST at_1.toNumType j_1 :: vs) ([.TABLE_GET x_2, .TABLE_SET x_1, w₁.toInstr, w₂.toInstr, w₃.toInstr, i] ++ is)).spec D := by
  let c₁ := c.with_ (.CONST at_2.toNumType j_2 :: .CONST at_1.toNumType j_1 :: vs) ([.TABLE_SET x_1, w₁.toInstr, w₂.toInstr, w₃.toInstr, i] ++ is)
  refine Right.on (c := c₁) right_table_get plain_table_get (get_entry (P := P) (c := c₁) g₂ rfl there) ?_
  let c₂ := c.with_ (r.toVal :: .CONST at_1.toNumType j_1 :: vs) ([w₁.toInstr, w₂.toInstr, w₃.toInstr, i] ++ is)
  refine Right.on (c := c₂) right_table_set plain_table_set (set_entry (P := P) (c := c₂) g₁ rfl less₁) ?_
  have next : ((c₂.put vs).withTable a_1 (·.set! (place j_1) r)).spec = (((c.put vs).withTable a_1 (·.set! (place j_1) r)).with_ (w₃ :: w₂ :: w₁ :: vs) is).taking i := by
    show ((((c.put vs).withTable a_1 (·.set! (place j_1) r))).with_ vs (w₁.toInstr :: w₂.toInstr :: w₃.toInstr :: i :: is)).spec = _
    rw [value_next, value_next, value_next, instr_next]
  rw [next]; exact rest

theorem table_copy_end {x_1 x_2 : Idx} {a_1 a_2 : Nat} {t_1 t_2 : Table} {at_1 at_2 at' : AddrType} {vs : List Val} {is : List Instr} {c : Config} {i_1 i_2 : Nat} (g₁ : c.entries? x_1 = some (a_1, t_1)) (g₂ : c.entries? x_2 = some (a_2, t_2))
    (fits₁ : i_1 ≤ t_1.refs.size) (fits₂ : i_2 ≤ t_2.refs.size) {D : Config} (th : Through c (withRefs c.state a_1 t_1.type t_1.refs.toList) vs is D) :
    Must H P.choices ((c.with_ (address at' 0 :: address at_2 i_2 :: address at_1 i_1 :: vs) is).taking (.TABLE_COPY x_1 x_2)) D.spec := by
  obtain ⟨k, e, p⟩ := address_less (at_ := at') (n := 0) (reach_pos at')
  obtain ⟨j_1, e₁, p₁⟩ := address_num at_1 i_1
  obtain ⟨j_2, e₂, p₂⟩ := address_num at_2 i_2
  refine Right.on (right_table_copy_one (c := c.with_ (address at' 0 :: address at_2 i_2 :: address at_1 i_1 :: vs) is)) plain_table_copy (c' := c.with_ vs is) ?_ ?_
  · rw [e, e₁, e₂]
    show copyTableOne _ x_1 x_2 (.CONST at'.toNumType k :: .CONST at_2.toNumType j_2 :: .CONST at_1.toNumType j_1 :: vs) = _
    have := Nat.mod_le i_1 (reach at_1)
    have := Nat.mod_le i_2 (reach at_2)
    rw [copyTableOne_eq, ite_eq_right (not_outsideTable g₁ g₂ _ _ (by omega) (by omega)), ite_eq_left p]; rfl
  · rw [withRefs_same g₁] at th
    rw [Through.spec (c := c) (D := c.with_ vs is) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ th]; exact .here

/-- **All of `table.copy` from the front**. -/
theorem table_copy_up {x_1 x_2 : Idx} {a_1 a_2 : Nat} {at_1 at_2 at' : AddrType} {vs : List Val} {is : List Instr} : ∀ (n : Nat) (c : Config) (i_1 i_2 : Nat) (t_1 t_2 : Table), c.entries? x_1 = some (a_1, t_1) → c.entries? x_2 = some (a_2, t_2) →
    i_1 ≤ i_2 → i_1 + n ≤ t_1.refs.size → i_2 + n ≤ t_2.refs.size → i_1 + n < reach at_1 → i_2 + n < reach at_2 → n < reach at' →
    ∀ D, Through c (withRefs c.state a_1 t_1.type (splice t_1.refs.toList i_1 (entries t_2.refs i_2 n))) vs is D →
    Must H P.choices ((c.with_ (address at' n :: address at_2 i_2 :: address at_1 i_1 :: vs) is).taking (.TABLE_COPY x_1 x_2)) D.spec := by
  intro n
  induction n with
  | zero =>
    intro c i_1 i_2 t_1 t_2 g₁ g₂ _ fits₁ fits₂ _ _ _ D th
    rw [show entries t_2.refs i_2 0 = [] by simp [entries], splice_nil] at th
    exact table_copy_end g₁ g₂ fits₁ fits₂ th
  | succ n ih =>
    intro c i_1 i_2 t_1 t_2 g₁ g₂ le fits₁ fits₂ far₁ far₂ less D th
    obtain ⟨k, e, p⟩ := address_less less
    obtain ⟨j_1, e₁, p₁⟩ := address_less (at_ := at_1) (n := i_1) (by omega)
    obtain ⟨j_2, e₂, p₂⟩ := address_less (at_ := at_2) (n := i_2) (by omega)
    have less₂ : i_2 < t_2.refs.size := by omega
    have there : t_2.refs[i_2]? = some t_2.refs[i_2] := Array.getElem?_eq_getElem less₂
    generalize t_2.refs[i_2] = r at there
    refine Right.on (right_table_copy_one (c := c.with_ (address at' (n + 1) :: address at_2 i_2 :: address at_1 i_1 :: vs) is)) plain_table_copy
      (c' := c.with_ (.CONST at_2.toNumType j_2 :: .CONST at_1.toNumType j_1 :: vs) ([.TABLE_GET x_2, .TABLE_SET x_1, following at_1 i_1, following at_2 i_2, (address at' n).toInstr, .TABLE_COPY x_1 x_2] ++ is)) ?_ ?_
    · rw [e, e₁, e₂]
      show copyTableOne _ x_1 x_2 (.CONST at'.toNumType k :: .CONST at_2.toNumType j_2 :: .CONST at_1.toNumType j_1 :: vs) = _
      rw [copyTableOne_eq, ite_eq_right (not_outsideTable g₁ g₂ _ _ (by omega) (by omega)), ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (by omega), p, p₁, p₂, Nat.add_sub_cancel]; rfl
    · refine copy_entry (H := H) (P := P) g₁ g₂ (j_1 := j_1) (j_2 := j_2) (by omega) (by rw [p₂]; exact there) (address at_1 (i_1 + 1)) (address at_2 (i_2 + 1)) (address at' n) (.TABLE_COPY x_1 x_2) vs is (D := D.spec) ?_
      rw [p₁]
      obtain ⟨t', g₂', size, same⟩ := other_entries g₁ g₂ (j := i_1) (by omega) r vs
      refine ih _ (i_1 + 1) (i_2 + 1) ⟨t_1.type, t_1.refs.set! i_1 r⟩ t' (withTable_entries g₁ vs _) g₂' (by omega) (by simp; omega) (by omega) (by omega) (by omega) (by omega) D ?_
      have same : withRefs ((c.put vs).withTable a_1 (·.set! i_1 r)).state a_1 t_1.type (splice (t_1.refs.set! i_1 r).toList (i_1 + 1) (entries t'.refs (i_2 + 1) n)) =
          withRefs c.state a_1 t_1.type (splice t_1.refs.toList i_1 (entries t_2.refs i_2 (n + 1))) := by
        rw [same _ _ (.inl (by omega)), state_refs g₁, withRefs_twice, refs_set _ _ _ (by omega)]
        have l := length_entries (refs := t_2.refs) (i := i_2 + 1) (n := n) (by omega)
        have := splice_splice t_1.refs.toList [r] (entries t_2.refs (i_2 + 1) n) (i := i_1) (by have l' := Array.length_toList (xs := t_1.refs); rw [l, List.length_singleton, l']; omega)
        rw [List.length_singleton] at this
        rw [this, entries, entries, part_cons (by rw [Array.getElem?_toList]; exact there)]; rfl
      exact ⟨th.state.trans same.symm, th.vals, th.code, th.arity, th.blocks, th.callers⟩

/-- **And from the end**. -/
theorem table_copy_down {x_1 x_2 : Idx} {a_1 a_2 : Nat} {at_1 at_2 at' : AddrType} {vs : List Val} {is : List Instr} : ∀ (n : Nat) (c : Config) (i_1 i_2 : Nat) (t_1 t_2 : Table), c.entries? x_1 = some (a_1, t_1) → c.entries? x_2 = some (a_2, t_2) →
    i_2 < i_1 → i_1 + n ≤ t_1.refs.size → i_2 + n ≤ t_2.refs.size → i_1 + n ≤ reach at_1 → i_2 + n ≤ reach at_2 → n < reach at' →
    ∀ D, Through c (withRefs c.state a_1 t_1.type (splice t_1.refs.toList i_1 (entries t_2.refs i_2 n))) vs is D →
    Must H P.choices ((c.with_ (address at' n :: address at_2 i_2 :: address at_1 i_1 :: vs) is).taking (.TABLE_COPY x_1 x_2)) D.spec := by
  intro n
  induction n with
  | zero =>
    intro c i_1 i_2 t_1 t_2 g₁ g₂ _ fits₁ fits₂ _ _ _ D th
    rw [show entries t_2.refs i_2 0 = [] by simp [entries], splice_nil] at th
    exact table_copy_end g₁ g₂ fits₁ fits₂ th
  | succ n ih =>
    intro c i_1 i_2 t_1 t_2 g₁ g₂ lt fits₁ fits₂ far₁ far₂ less D th
    obtain ⟨k, e, p⟩ := address_less less
    obtain ⟨j_1, e₁, p₁⟩ := address_less (at_ := at_1) (n := i_1) (by omega)
    obtain ⟨j_2, e₂, p₂⟩ := address_less (at_ := at_2) (n := i_2) (by omega)
    obtain ⟨l_1, e₁', p₁'⟩ := address_less (at_ := at_1) (n := i_1 + n) (by omega)
    obtain ⟨l_2, e₂', p₂'⟩ := address_less (at_ := at_2) (n := i_2 + n) (by omega)
    have less₂ : i_2 + n < t_2.refs.size := by omega
    have there : t_2.refs[i_2 + n]? = some t_2.refs[i_2 + n] := Array.getElem?_eq_getElem less₂
    generalize t_2.refs[i_2 + n] = r at there
    refine Right.on (right_table_copy_one (c := c.with_ (address at' (n + 1) :: address at_2 i_2 :: address at_1 i_1 :: vs) is)) plain_table_copy
      (c' := c.with_ (.CONST at_2.toNumType l_2 :: .CONST at_1.toNumType l_1 :: vs) ([.TABLE_GET x_2, .TABLE_SET x_1, (address at_1 i_1).toInstr, (address at_2 i_2).toInstr, (address at' n).toInstr, .TABLE_COPY x_1 x_2] ++ is)) ?_ ?_
    · rw [e, e₁, e₂]
      show copyTableOne _ x_1 x_2 (.CONST at'.toNumType k :: .CONST at_2.toNumType j_2 :: .CONST at_1.toNumType j_1 :: vs) = _
      rw [copyTableOne_eq, ite_eq_right (not_outsideTable g₁ g₂ _ _ (by omega) (by omega)), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), p, p₁, p₂, Nat.add_sub_cancel,
        show i_1 + (n + 1) - 1 = i_1 + n by omega, show i_2 + (n + 1) - 1 = i_2 + n by omega, e₁', e₂']; rfl
    · refine copy_entry (H := H) (P := P) g₁ g₂ (j_1 := l_1) (j_2 := l_2) (by omega) (by rw [p₂']; exact there) (address at_1 i_1) (address at_2 i_2) (address at' n) (.TABLE_COPY x_1 x_2) vs is (D := D.spec) ?_
      rw [p₁']
      obtain ⟨t', g₂', size, same⟩ := other_entries g₁ g₂ (j := i_1 + n) (by omega) r vs
      refine ih _ i_1 i_2 ⟨t_1.type, t_1.refs.set! (i_1 + n) r⟩ t' (withTable_entries g₁ vs _) g₂' lt (by simp; omega) (by omega) (by omega) (by omega) (by omega) D ?_
      have same : withRefs ((c.put vs).withTable a_1 (·.set! (i_1 + n) r)).state a_1 t_1.type (splice (t_1.refs.set! (i_1 + n) r).toList i_1 (entries t'.refs i_2 n)) =
          withRefs c.state a_1 t_1.type (splice t_1.refs.toList i_1 (entries t_2.refs i_2 (n + 1))) := by
        rw [same _ _ (.inr (by omega)), state_refs g₁, withRefs_twice, refs_set _ _ _ (by omega)]
        have l := length_entries (refs := t_2.refs) (i := i_2) (n := n) (by omega)
        have := splice_before t_1.refs.toList [r] (entries t_2.refs i_2 n) (i := i_1) (by have l' := Array.length_toList (xs := t_1.refs); rw [l, List.length_singleton, l']; omega)
        rw [l] at this
        rw [this, entries, entries, part_snoc (by rw [Array.getElem?_toList]; exact there)]
      exact ⟨th.state.trans same.symm, th.vals, th.code, th.arity, th.blocks, th.callers⟩

/-- spec 016 FR16: `table.copy`. -/
theorem does_table_copy {x_1 x_2 : Idx} : Does H P.choices (c.taking (.TABLE_COPY x_1 x_2)) (tables P (.TABLE_COPY x_1 x_2) c) := by
  have step : tables P (.TABLE_COPY x_1 x_2) c = match copyTable c x_1 x_2 c.frame.vals with
      | some (a_1, a_2, i_1, i_2, n, vs) => (c.store.tables[a_2]?).bind fun t => some (.step ((c.put vs).withTable a_1 (putEach · i_1 (t.refs.extract i_2 (i_2 + n)))))
      | none => copyTableOne c x_1 x_2 c.frame.vals := by unfold tables; cases c.frame.vals <;> rfl
  rw [step]
  cases all : copyTable c x_1 x_2 c.frame.vals with
  | none => exact right_table_copy_one.does plain_table_copy
  | some p =>
    obtain ⟨a_1, a_2, i_1, i_2, n, vs⟩ := p
    obtain ⟨at_1, at_2, at', j_1, j_2, k, t_1, t_2, e, g₁, g₂, rfl, rfl, rfl, fits₁, fits₂, far₁, far₂⟩ : ∃ (at_1 at_2 at' : AddrType) (j_1 : Num_ at_1.toNumType) (j_2 : Num_ at_2.toNumType) (k : Num_ at'.toNumType) (t_1 t_2 : Table),
        c.frame.vals = .CONST at'.toNumType k :: .CONST at_2.toNumType j_2 :: .CONST at_1.toNumType j_1 :: vs ∧ c.entries? x_1 = some (a_1, t_1) ∧ c.entries? x_2 = some (a_2, t_2) ∧ place j_1 = i_1 ∧ place j_2 = i_2 ∧ place k = n ∧
        i_1 + n ≤ t_1.refs.size ∧ i_2 + n ≤ t_2.refs.size ∧ i_1 + n < reach at_1 ∧ i_2 + n < reach at_2 := by
      unfold copyTable at all
      split at all
      · next v₁ v₂ v₃ vs' e =>
        rw [table?_eq, table?_eq] at all
        cases g₁ : c.entries? x_1 with
        | none => rw [g₁] at all; cases all
        | some p₁ =>
          cases g₂ : c.entries? x_2 with
          | none => rw [g₁, g₂] at all; cases all
          | some p₂ =>
            rw [g₁, g₂] at all
            cases h₁ : addr? v₃ with
            | none => rw [h₁] at all; cases all
            | some q₁ =>
              cases h₂ : addr? v₂ with
              | none => rw [h₁, h₂] at all; cases all
              | some q₂ =>
                cases h₃ : addr? v₁ with
                | none => rw [h₁, h₂, h₃] at all; cases all
                | some q₃ =>
                  obtain ⟨j_1, rfl, e₁⟩ := addr?_some (show addr? v₃ = some (q₁.1, q₁.2) from h₁)
                  obtain ⟨j_2, rfl, e₂⟩ := addr?_some (show addr? v₂ = some (q₂.1, q₂.2) from h₂)
                  obtain ⟨k, rfl, e₃⟩ := addr?_some (show addr? v₁ = some (q₃.1, q₃.2) from h₃)
                  simp only [h₁, h₂, h₃, Option.map_some, Option.bind_eq_bind, Option.bind_some] at all
                  split at all
                  · next ok => cases all; exact ⟨_, _, _, j_1, j_2, k, p₁.2, p₂.2, e, rfl, rfl, e₁, e₂, e₃, ok.1.1, ok.1.2, ok.2.1, ok.2.2⟩
                  · cases all
      · cases all
    show Does H P.choices _ ((c.store.tables[a_2]?).bind _)
    rw [(entries?_some g₂).2]
    refine does_all rfl ?_ ⟨rfl, rfl, rfl, rfl⟩
    rw [taking_eq e, ← address_place k, ← address_place j_1, ← address_place j_2]
    have th : Through c (withRefs c.state a_1 t_1.type (splice t_1.refs.toList (place j_1) (entries t_2.refs (place j_2) (place k)))) vs c.frame.code
        ((c.put vs).withTable a_1 (putEach · (place j_1) (t_2.refs.extract (place j_2) (place j_2 + place k)))) :=
      ⟨by rw [state_refs g₁, putEach_eq (by rw [size_entries fits₂]; exact fits₁), entries_extract], rfl, rfl, rfl, rfl, rfl⟩
    by_cases le : place j_1 ≤ place j_2
    · exact table_copy_up (place k) c (place j_1) (place j_2) t_1 t_2 g₁ g₂ le fits₁ fits₂ far₁ far₂ (place_lt k) _ th
    · exact table_copy_down (place k) c (place j_1) (place j_2) t_1 t_2 g₁ g₂ (Nat.lt_of_not_le le) fits₁ fits₂ (Nat.le_of_lt far₁) (Nat.le_of_lt far₂) (place_lt k) _ th

/-! ## `table.init` -/

/-- The element segment `y`. -/
def Config.elements? (c : Config) (y : Idx) : Option (Nat × Elem) := (c.frame.home.elems[y.toNat]?).bind fun a => (c.store.elems[a]?).map (a, ·)

theorem elem?_eq (y : Idx) : elem? c y = (c.elements? y).map fun p => (p.1, p.2.refs.size) := by
  unfold elem? Config.elements?
  simp only [Option.bind_eq_bind]
  cases c.frame.home.elems[y.toNat]? with
  | none => rfl
  | some a => simp only [Option.bind_some]; cases c.store.elems[a]? <;> rfl

theorem elem_eq (y : Idx) : Spec.elem c.state y = (c.elements? y).map fun p => p.2.spec := by
  show (c.frame.home.elems.toList[y.toNat]?).bind (fun a => (c.store.elems.toList.map Elem.spec)[a]?) = _
  unfold Config.elements?
  rw [Array.getElem?_toList]
  cases c.frame.home.elems[y.toNat]? with
  | none => rfl
  | some a =>
    simp only [Option.bind_some, List.getElem?_map, Array.getElem?_toList]
    cases c.store.elems[a]? <;> rfl

theorem elements?_some {y : Idx} {a : Nat} {d : Elem} (h : c.elements? y = some (a, d)) : c.frame.home.elems[y.toNat]? = some a ∧ c.store.elems[a]? = some d := by
  unfold Config.elements? at h
  obtain ⟨a', e, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨d', e', h⟩ := Option.map_eq_some_iff.mp h
  cases h; exact ⟨e, e'⟩

theorem length_elem (e : Elem) : e.spec.REFS.length = e.refs.size := Array.length_toList

theorem outside_elem {x y : Idx} {i j n : Nat} : outside (c.table? x) (elem? c y) i j n = true ↔
    ∃ t d, Spec.table c.state x = some t ∧ Spec.elem c.state y = some d ∧ (i + n > t.REFS.length ∨ j + n > d.REFS.length) := by
  rw [table?_eq, elem?_eq, table_eq, elem_eq]
  cases c.entries? x with
  | none => simp [outside]
  | some p => cases c.elements? y with
    | none => simp [outside]
    | some q => simp [outside, length_refs, length_elem]

/-- What the rules give for `table.init`, if they give something. -/
def initingTable (c : Config) (x y : Idx) {at_ : AddrType} (i : Num_ at_.toNumType) (j k : Num_ .I32) : Option (List Instr) :=
  if outside (c.table? x) (elem? c y) (place i) (nat32 j) (nat32 k) then some [.TRAP]
  else if nat32 k = 0 then some []
  else if place i + 1 < reach at_ ∧ nat32 j + 1 < reach .I32 then
    ((c.elements? y).bind fun p => p.2.refs[nat32 j]?).map fun r =>
      valueCode [.CONST at_.toNumType i, r.toVal] ++ [.TABLE_SET x, following at_ (place i), following .I32 (nat32 j), (i32 (nat32 k - 1)).toInstr, .TABLE_INIT x y]
  else none

theorem following32_instr {n : Nat} {i : uN 32} (h : uN.mk? 32 (n + 1) = some i) : following .I32 n = .CONST .I32 i := address_instr (at_ := .I32) h

theorem mk_less32 {n : Nat} {i : uN 32} (h : uN.mk? 32 n = some i) : n < reach .I32 := mk_less (at_ := .I32) h

theorem code_one_ref (r : Ref) : r.toVal.toInstr = r.toInstr := by cases r <;> rfl

theorem table_init_only {x y : Idx} {vs : List Val} {z' : State} {o : List Instr} (r : Redex H P.choices c.state vs (.TABLE_INIT x y) z' o) :
    ∃ (at_ : AddrType) (i : Num_ at_.toNumType) (j k : Num_ .I32), vs = [.CONST at_.toNumType i, .CONST .I32 j, .CONST .I32 k] ∧ z' = c.state ∧ initingTable c x y i j k = some o := by
  cases r with
  | table_init_oob g g' over =>
    refine ⟨_, _, _, _, rfl, rfl, ?_⟩
    unfold initingTable
    exact ite_eq_left (outside_elem.mpr ⟨_, _, g, g', over⟩)
  | table_init_zero before zero =>
    refine ⟨_, _, _, _, rfl, rfl, ?_⟩
    have zero : nat32 _ = 0 := zero
    unfold initingTable
    rw [ite_eq_right fun h => ?_, ite_eq_left zero]
    obtain ⟨_, _, g, g', over⟩ := outside_elem.mp h
    exact before (.table_init_oob g g' over)
  | table_init_succ before g there a b some_ less =>
    refine ⟨_, _, _, _, rfl, rfl, ?_⟩
    have some_ : ¬ nat32 _ = 0 := Nat.one_le_iff_ne_zero.mp some_
    have less : uN.mk? 32 (nat32 _ - 1) = some _ := less
    have a : uN.mk? _ (place _ + 1) = some _ := a
    have b : uN.mk? 32 (nat32 _ + 1) = some _ := b
    unfold initingTable
    rw [ite_eq_right fun h => ?_, ite_eq_right some_, ite_eq_left ⟨mk_less a, mk_less32 b⟩, following_instr a, following32_instr b]
    · rw [elem_eq] at g
      obtain ⟨p, e, rfl⟩ := Option.map_eq_some_iff.mp g
      have there : p.2.refs[nat32 _]? = some _ := Array.getElem?_toList.symm.trans there
      rw [e, Option.bind_some, there, i32_instr less, Option.map_some]
      show some [_, Val.toInstr _, _, _, _, _, _] = _
      rw [code_one_ref]; rfl
    · obtain ⟨_, _, g, g', over⟩ := outside_elem.mp h
      exact before (.table_init_oob g g' over)

theorem table_init_has {x y : Idx} {at_ : AddrType} (i : Num_ at_.toNumType) (j k : Num_ .I32) {o : List Instr} (h : initingTable c x y i j k = some o) :
    Redex H P.choices c.state [.CONST at_.toNumType i, .CONST .I32 j, .CONST .I32 k] (.TABLE_INIT x y) c.state o := by
  unfold initingTable at h
  by_cases over : outside (c.table? x) (elem? c y) (place i) (nat32 j) (nat32 k) = true
  · rw [ite_eq_left over] at h
    obtain ⟨_, _, g, g', over⟩ := outside_elem.mp over
    cases h; exact .table_init_oob g g' over
  · rw [ite_eq_right over] at h
    have in_ {z : State} {m : TableInst} {d : ElemInst} {at' : AddrType} {i' : Num_ at'.toNumType} {j' k' : Num_ .I32} {x' y' : Idx}
        (e : (⟨c.state, [.CONST at_.toNumType i, .CONST .I32 j, .CONST .I32 k, .TABLE_INIT x y]⟩ : Wasm.Config) = ⟨z, [.CONST at'.toNumType i', .CONST .I32 j', .CONST .I32 k', .TABLE_INIT x' y']⟩)
        (g : Spec.table z x' = some m) (g' : Spec.elem z y' = some d) (beyond : place i' + nat32 k' > m.REFS.length ∨ nat32 j' + nat32 k' > d.REFS.length) : False := by
      obtain ⟨rfl, p₁, rfl, rfl, e'⟩ := init_lists e
      obtain ⟨rfl, rfl⟩ := Instr.TABLE_INIT.inj e'
      refine over (outside_elem.mpr ⟨_, _, g, g', ?_⟩)
      rw [p₁]; exact beyond
    by_cases zero : nat32 k = 0
    · rw [ite_eq_left zero] at h
      cases h
      refine .table_init_zero (fun h => ?_) zero
      generalize e : (⟨c.state, [.CONST at_.toNumType i, .CONST .I32 j, .CONST .I32 k, .TABLE_INIT x y]⟩ : Wasm.Config) = C at h
      cases h with | table_init_oob g g' over' => exact in_ e g g' over'
    · rw [ite_eq_right zero] at h
      split at h
      · next near =>
        obtain ⟨r, there, rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨p, seg, there⟩ := Option.bind_eq_some_iff.mp there
        have less := one_less k
        have a := mk_some (N := Spec.size at_.toNumType) near.1
        have b : uN.mk? 32 (nat32 j + 1) = some _ := mk_some near.2
        show Redex H P.choices c.state _ _ _ [_, r.toVal.toInstr, _, _, _, _, _]
        rw [following_instr a, i32_instr less, following32_instr b, code_one_ref]
        refine .table_init_succ (fun h => ?_) (by rw [elem_eq, seg]; rfl) (Array.getElem?_toList.trans there) a b (Nat.one_le_iff_ne_zero.mpr zero) less
        generalize e : (⟨c.state, [.CONST at_.toNumType i, .CONST .I32 j, .CONST .I32 k, .TABLE_INIT x y]⟩ : Wasm.Config) = C at h
        cases h with
        | table_init_oob g g' over' => exact in_ e g g' over'
        | table_init_zero zero' =>
          obtain ⟨-, -, -, rfl, -⟩ := init_lists e
          exact zero zero'
      · cases h

theorem initTableOne_eq {x y : Idx} {at_ : AddrType} (i : Num_ at_.toNumType) (j k : Num_ .I32) (vs : List Val) : initTableOne c x y (.CONST .I32 k :: .CONST .I32 j :: .CONST at_.toNumType i :: vs) =
    if outside (c.table? x) (elem? c y) (place i) (nat32 j) (nat32 k) then c.trap (if (c.table? x).any fun (_, size) => place i + nat32 k > size then .tableBounds else .elemBounds)
    else if nat32 k = 0 then some (.step (c.put vs))
    else if place i + 1 < reach at_ ∧ nat32 j + 1 < reach .I32 then ((c.elements? y).bind fun p => p.2.refs[nat32 j]?).map fun r =>
      .step (c.go (r.toVal :: .CONST at_.toNumType i :: vs) [.TABLE_SET x, following at_ (place i), following .I32 (nat32 j), (i32 (nat32 k - 1)).toInstr, .TABLE_INIT x y])
    else none := by
  have last : (c.frame.home.elems[y.toNat]?).bind (fun a => (c.store.elems[a]?).bind fun d => (d.refs[nat32 j]?).bind fun r =>
        some (Next.step (c.go (r.toVal :: .CONST at_.toNumType i :: vs) [.TABLE_SET x, following at_ (place i), following .I32 (nat32 j), (i32 (nat32 k - 1)).toInstr, .TABLE_INIT x y]))) =
      ((c.elements? y).bind fun p => p.2.refs[nat32 j]?).map fun r =>
        .step (c.go (r.toVal :: .CONST at_.toNumType i :: vs) [.TABLE_SET x, following at_ (place i), following .I32 (nat32 j), (i32 (nat32 k - 1)).toInstr, .TABLE_INIT x y]) := by
    unfold Config.elements?
    cases c.frame.home.elems[y.toNat]? with
    | none => rfl
    | some a =>
      simp only [Option.bind_some]
      cases c.store.elems[a]? with
      | none => rfl
      | some d => simp only [Option.bind_some, Option.map_some]; cases d.refs[nat32 j]? <;> rfl
  unfold initTableOne
  simp only [addr?_addr, natOf_i32, Option.bind_eq_bind, Option.bind_some]
  rw [← last]

theorem initTableOne_none {x y : Idx} {vals : List Val} (no : ∀ (at_ : AddrType) (i : Num_ at_.toNumType) (j k : Num_ .I32) (vs : List Val), vals ≠ .CONST .I32 k :: .CONST .I32 j :: .CONST at_.toNumType i :: vs) : initTableOne c x y vals = none := by
  unfold initTableOne
  rcases vals with _ | ⟨n, _ | ⟨w, _ | ⟨v, vs⟩⟩⟩
  · rfl
  · rfl
  · rfl
  · cases h : addr? v with
    | none => simp only [h, Option.bind_eq_bind, Option.bind_none]
    | some p =>
      obtain ⟨i, rfl, _⟩ := addr?_some (show addr? v = some (p.1, p.2) from h)
      cases h' : natOf .I32 w with
      | none => simp only [h, h', Option.bind_eq_bind, Option.bind_some, Option.bind_none]
      | some q =>
        obtain ⟨j, rfl, _⟩ := natOf32_some h'
        cases h'' : natOf .I32 n with
        | none => simp only [h, h', h'', Option.bind_eq_bind, Option.bind_some, Option.bind_none]
        | some r => obtain ⟨k, rfl, _⟩ := natOf32_some h''; exact (no _ i j k vs rfl).elim

/-- spec 016 FR16: one entry of `table.init`, as the rules take it. -/
theorem right_table_init_one {x y : Idx} : Right H P.choices c (.TABLE_INIT x y) (initTableOne c x y c.frame.vals) := by
  rcases init_ops c.frame.vals with ⟨at_, i, j, k, vs, e⟩ | no
  · rw [e, initTableOne_eq]
    refine right_says (vs := [.CONST at_.toNumType i, .CONST .I32 j, .CONST .I32 k]) (below := vs) (o := initingTable c x y i j k) e (fun ws' vs' z' o' e' r => ?_) (fun o' h => table_init_has i j k h) ?_
    · obtain ⟨_, i', j', k', rfl, rfl, h⟩ := table_init_only r
      rw [e] at e'
      generalize h₁ : Val.CONST at_.toNumType i = v₁ at e'
      cases e'
      obtain ⟨rfl, p₁⟩ := addr_inj h₁
      refine ⟨rfl, rfl, ?_⟩
      rw [← h]; unfold initingTable; rw [p₁, h₁]
    · unfold initingTable
      split
      · exact .trap _
      · split
        · exact .go [] []
        · split
          · cases (c.elements? y).bind fun p => p.2.refs[nat32 j]? with
            | none => exact .none_
            | some r => exact .go [.CONST at_.toNumType i, r.toVal] _
          · exact .none_
  · rw [initTableOne_none no]
    refine right_none fun ws vs z' o e r => ?_
    obtain ⟨at_, i, j, k, rfl, _⟩ := table_init_only r
    exact no at_ i j k ws e

/-- **All of `table.init`**: entry by entry. -/
theorem table_init_loop {x y : Idx} {a : Nat} {at_ : AddrType} {vs : List Val} {is : List Instr} : ∀ (n : Nat) (c : Config) (i j : Nat) (t : Table) (p : Nat × Elem), c.entries? x = some (a, t) → c.elements? y = some p → i + n ≤ t.refs.size → j + n ≤ p.2.refs.size →
    i + n < reach at_ → j + n < reach .I32 →
    ∀ D, Through c (withRefs c.state a t.type (splice t.refs.toList i (entries p.2.refs j n))) vs is D →
    Must H P.choices ((c.with_ (i32 n :: i32 j :: address at_ i :: vs) is).taking (.TABLE_INIT x y)) D.spec := by
  intro n
  induction n with
  | zero =>
    intro c i j t p g s fits₁ fits₂ far₁ far₂ D th
    obtain ⟨k, e, pk⟩ := i32_less (n := 0) (reach_pos .I32)
    obtain ⟨i', e', p'⟩ := address_less (at_ := at_) (n := i) (by omega)
    obtain ⟨j', e'', p''⟩ := i32_less (n := j) (by omega)
    refine Right.on (right_table_init_one (c := c.with_ (i32 0 :: i32 j :: address at_ i :: vs) is)) plain_table_init (c' := c.with_ vs is) ?_ ?_
    · rw [e, e'', e']
      show initTableOne _ x y (.CONST .I32 k :: .CONST .I32 j' :: .CONST at_.toNumType i' :: vs) = _
      have inside : ¬ outside (c.table? x) (elem? c y) (place i') (nat32 j') (nat32 k) = true := by
        rw [table?_eq, elem?_eq, g, s]; simp [outside]; omega
      have inside : ¬ outside ((c.with_ (.CONST .I32 k :: .CONST .I32 j' :: .CONST at_.toNumType i' :: vs) is).table? x) (elem? (c.with_ (.CONST .I32 k :: .CONST .I32 j' :: .CONST at_.toNumType i' :: vs) is) y) (place i') (nat32 j') (nat32 k) = true := inside
      rw [initTableOne_eq, ite_eq_right inside, ite_eq_left pk]; rfl
    · rw [show entries p.2.refs j 0 = [] by simp [entries], splice_nil, withRefs_same g] at th
      rw [Through.spec (c := c) (D := c.with_ vs is) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ th]; exact .here
  | succ n ih =>
    intro c i j t p g s fits₁ fits₂ far₁ far₂ D th
    obtain ⟨k, e, pk⟩ := i32_less (n := n + 1) (by omega)
    obtain ⟨i', e', p'⟩ := address_less (at_ := at_) (n := i) (by omega)
    obtain ⟨j', e'', p''⟩ := i32_less (n := j) (by omega)
    have less₂ : j < p.2.refs.size := by omega
    have there : p.2.refs[j]? = some p.2.refs[j] := Array.getElem?_eq_getElem less₂
    generalize p.2.refs[j] = r at there
    refine Right.on (right_table_init_one (c := c.with_ (i32 (n + 1) :: i32 j :: address at_ i :: vs) is)) plain_table_init
      (c' := c.with_ (r.toVal :: .CONST at_.toNumType i' :: vs) ([.TABLE_SET x, following at_ i, following .I32 j, (i32 n).toInstr, .TABLE_INIT x y] ++ is)) ?_ ?_
    · rw [e, e'', e']
      show initTableOne _ x y (.CONST .I32 k :: .CONST .I32 j' :: .CONST at_.toNumType i' :: vs) = _
      have inside : ¬ outside (c.table? x) (elem? c y) (place i') (nat32 j') (nat32 k) = true := by
        rw [table?_eq, elem?_eq, g, s]; simp [outside]; omega
      have inside : ¬ outside ((c.with_ (.CONST .I32 k :: .CONST .I32 j' :: .CONST at_.toNumType i' :: vs) is).table? x) (elem? (c.with_ (.CONST .I32 k :: .CONST .I32 j' :: .CONST at_.toNumType i' :: vs) is) y) (place i') (nat32 j') (nat32 k) = true := inside
      have s' : (c.with_ (.CONST .I32 k :: .CONST .I32 j' :: .CONST at_.toNumType i' :: vs) is).elements? y = some p := s
      rw [initTableOne_eq, ite_eq_right inside, ite_eq_right (by omega), ite_eq_left (by omega), s', Option.bind_some, p'', there, Option.map_some, p', pk, Nat.add_sub_cancel]; rfl
    · let c₂ := c.with_ (r.toVal :: .CONST at_.toNumType i' :: vs) ([following at_ i, following .I32 j, (i32 n).toInstr, .TABLE_INIT x y] ++ is)
      refine Right.on (c := c₂) right_table_set plain_table_set (set_entry (P := P) (c := c₂) g rfl (by omega)) ?_
      let c₁ := (c.put vs).withTable a (·.set! i r)
      have next : ((c₂.put vs).withTable a (·.set! (place i') r)).spec = (c₁.with_ (i32 n :: i32 (j + 1) :: address at_ (i + 1) :: vs) is).taking (.TABLE_INIT x y) := by
        rw [p']
        show (c₁.with_ vs ((address at_ (i + 1)).toInstr :: (i32 (j + 1)).toInstr :: (i32 n).toInstr :: .TABLE_INIT x y :: is)).spec = _
        rw [value_next, value_next, value_next, instr_next]
      rw [next]
      refine ih c₁ (i + 1) (j + 1) _ p (withTable_entries g vs _) s (by simp; omega) (by omega) (by omega) (by omega) D ?_
      have same : withRefs c₁.state a t.type (splice (t.refs.set! i r).toList (i + 1) (entries p.2.refs (j + 1) n)) = withRefs c.state a t.type (splice t.refs.toList i (entries p.2.refs j (n + 1))) := by
        rw [state_refs g, withRefs_twice, refs_set _ _ _ (by omega)]
        have l := length_entries (refs := p.2.refs) (i := j + 1) (n := n) (by omega)
        have := splice_splice t.refs.toList [r] (entries p.2.refs (j + 1) n) (i := i) (by have l' := Array.length_toList (xs := t.refs); rw [l, List.length_singleton, l']; omega)
        rw [List.length_singleton] at this
        rw [this, entries, entries, part_cons (by rw [Array.getElem?_toList]; exact there)]; rfl
      exact ⟨th.state.trans same.symm, th.vals, th.code, th.arity, th.blocks, th.callers⟩

/-- spec 016 FR16: `table.init`. -/
theorem does_table_init {x y : Idx} : Does H P.choices (c.taking (.TABLE_INIT x y)) (tables P (.TABLE_INIT x y) c) := by
  have step : tables P (.TABLE_INIT x y) c = match initTable c x y c.frame.vals with
      | some (a, b, i, j, n, vs) => (c.store.elems[b]?).bind fun d => some (.step ((c.put vs).withTable a (putEach · i (d.refs.extract j (j + n)))))
      | none => initTableOne c x y c.frame.vals := by unfold tables; cases c.frame.vals <;> rfl
  rw [step]
  cases all : initTable c x y c.frame.vals with
  | none => exact right_table_init_one.does plain_table_init
  | some p =>
    obtain ⟨a, b, i, j, n, vs⟩ := p
    obtain ⟨at_, i', j', k, t, d, e, g, s, rfl, rfl, rfl, fits₁, fits₂, far₁, far₂⟩ : ∃ (at_ : AddrType) (i' : Num_ at_.toNumType) (j' k : Num_ .I32) (t : Table) (d : Elem),
        c.frame.vals = .CONST .I32 k :: .CONST .I32 j' :: .CONST at_.toNumType i' :: vs ∧ c.entries? x = some (a, t) ∧ c.elements? y = some (b, d) ∧ place i' = i ∧ nat32 j' = j ∧ nat32 k = n ∧
        i + n ≤ t.refs.size ∧ j + n ≤ d.refs.size ∧ i + n < reach at_ ∧ j + n < reach .I32 := by
      unfold initTable at all
      split at all
      · next v₁ v₂ v₃ vs' e =>
        rw [table?_eq, elem?_eq] at all
        cases g : c.entries? x with
        | none => rw [g] at all; cases all
        | some p₁ =>
          cases s : c.elements? y with
          | none => rw [g, s] at all; cases all
          | some p₂ =>
            rw [g, s] at all
            cases h₁ : addr? v₃ with
            | none => rw [h₁] at all; cases all
            | some q₁ =>
              cases h₂ : natOf .I32 v₂ with
              | none => rw [h₁, h₂] at all; cases all
              | some q₂ =>
                cases h₃ : natOf .I32 v₁ with
                | none => rw [h₁, h₂, h₃] at all; cases all
                | some q₃ =>
                  obtain ⟨i', rfl, e₁⟩ := addr?_some (show addr? v₃ = some (q₁.1, q₁.2) from h₁)
                  obtain ⟨j', rfl, e₂⟩ := natOf32_some h₂
                  obtain ⟨k, rfl, e₃⟩ := natOf32_some h₃
                  simp only [h₁, h₂, h₃, Option.map_some, Option.bind_eq_bind, Option.bind_some] at all
                  split at all
                  · next ok => cases all; exact ⟨_, i', j', k, p₁.2, p₂.2, e, rfl, rfl, e₁, e₂, e₃, ok.1.1, ok.1.2, ok.2.1, ok.2.2⟩
                  · cases all
      · cases all
    show Does H P.choices _ ((c.store.elems[b]?).bind _)
    rw [(elements?_some s).2]
    refine does_all rfl ?_ ⟨rfl, rfl, rfl, rfl⟩
    rw [taking_eq e, ← i32_nat k, ← i32_nat j', ← address_place i']
    exact table_init_loop (nat32 k) c (place i') (nat32 j') t (b, d) g s fits₁ fits₂ far₁ far₂ _
      ⟨by rw [state_refs g, putEach_eq (by rw [size_entries fits₂]; exact fits₁), entries_extract], rfl, rfl, rfl, rfl, rfl⟩

end Wasm.Machine
