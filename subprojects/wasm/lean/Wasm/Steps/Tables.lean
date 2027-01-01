import Wasm.Steps.Grow

/-!
# The instructions on tables

(spec 016 FR16)
-/

namespace Wasm.Machine

open Steps Types

variable {H : Host} {P : Profile} {c : Config}

/-- The table `x` of the function that runs. -/
def Config.entries? (c : Config) (x : Idx) : Option (Nat × Table) := (c.frame.home.tables[x.toNat]?).bind fun a => (c.store.tables[a]?).map (a, ·)

theorem length_refs (t : Table) : t.spec.REFS.length = t.refs.size := Array.length_toList

theorem table_eq (x : Idx) : Spec.table c.state x = (c.entries? x).map fun p => p.2.spec := by
  show (c.frame.home.tables.toList[x.toNat]?).bind (fun a => (c.store.tables.toList.map Table.spec)[a]?) = _
  unfold Config.entries?
  rw [Array.getElem?_toList]
  cases c.frame.home.tables[x.toNat]? with
  | none => rfl
  | some a =>
    simp only [Option.bind_some, List.getElem?_map, Array.getElem?_toList]
    cases c.store.tables[a]? <;> rfl

theorem table?_eq (x : Idx) : c.table? x = (c.entries? x).map fun p => (p.1, p.2.refs.size) := by
  unfold Config.table? Config.entries?
  simp only [Option.bind_eq_bind]
  cases c.frame.home.tables[x.toNat]? with
  | none => rfl
  | some a => simp only [Option.bind_some]; cases c.store.tables[a]? <;> rfl

theorem entries?_some {x : Idx} {a : Nat} {t : Table} (h : c.entries? x = some (a, t)) : c.frame.home.tables[x.toNat]? = some a ∧ c.store.tables[a]? = some t := by
  unfold Config.entries? at h
  obtain ⟨a', e, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨t', e', h⟩ := Option.map_eq_some_iff.mp h
  cases h; exact ⟨e, e'⟩

theorem same_table {x : Idx} {a : Nat} {t : Table} (e : c.entries? x = some (a, t)) : Spec.table c.state x = some t.spec := (table_eq x).trans (congrArg _ e)

theorem is_table {x : Idx} {t' : TableInst} (g : Spec.table c.state x = some t') : ∃ a t, c.entries? x = some (a, t) ∧ t' = t.spec := by
  rw [table_eq] at g
  obtain ⟨⟨a, t⟩, e, rfl⟩ := Option.map_eq_some_iff.mp g
  exact ⟨a, t, e, rfl⟩

/-- The machine with another table at a place that has one. -/
theorem state_table {x : Idx} {a : Nat} {t : Table} (h : c.entries? x = some (a, t)) (f : Table → Table) :
    (c.mapTables (·.modify a f)).state = ⟨{ c.state.store with TABLES := c.state.store.TABLES.set a (f t).spec }, c.state.frame⟩ := by
  obtain ⟨⟨tags, globals, mems, tables, funcs, datas, elems, structs, arrays, exns, instances⟩, ⟨ar, lo, ho, bl, va, co⟩, ca, de⟩ := c
  obtain ⟨_, e⟩ := entries?_some h
  obtain ⟨less, rfl⟩ := Array.getElem?_eq_some_iff.mp e
  simp only [Config.state, Config.mapTables, Store.spec, State.mk.injEq, and_true]
  rw [modify_toList less, List.map_set]

theorem right_table_size {x : Idx} : Right H P.choices c (.TABLE_SIZE x) (tables P (.TABLE_SIZE x) c) := by
  have step : tables P (.TABLE_SIZE x) c = (c.entries? x).bind fun p => if p.2.refs.size < reach p.2.type.addrtype then some (.step (c.put (address p.2.type.addrtype p.2.refs.size :: c.frame.vals))) else none := by
    have : tables P (.TABLE_SIZE x) c = (c.table? x).bind fun p => (c.store.tables[p.1]?).bind fun t => if p.2 < reach t.type.addrtype then some (.step (c.put (address t.type.addrtype p.2 :: c.frame.vals))) else none := by
      unfold tables; cases c.frame.vals <;> rfl
    rw [this, table?_eq]
    cases e : c.entries? x with
    | none => rfl
    | some p => simp only [Option.map_some, Option.bind_some, (entries?_some (show c.entries? x = some (p.1, p.2) from e)).2]
  rw [step]
  have only {vs z' o} (r : Redex H P.choices c.state vs (.TABLE_SIZE x) z' o) : vs = [] ∧ z' = c.state ∧ ∃ a t, c.entries? x = some (a, t) ∧ t.refs.size < reach t.type.addrtype ∧ o = [(address t.type.addrtype t.refs.size).toInstr] := by
    cases r with
    | table_size g size type =>
      obtain ⟨a, t, e, rfl⟩ := is_table g
      refine ⟨rfl, rfl, a, t, e, ?_⟩
      rw [length_refs] at size
      have at' := congrArg TableType.addrtype type
      have at' : t.type.addrtype = _ := at'
      subst at'
      exact ⟨by rw [size]; exact BitVec.isLt _, by rw [address_of size.symm]; rfl⟩
  cases e : c.entries? x with
  | none =>
    refine right_none fun ws vs z' o _ r => ?_
    obtain ⟨_, _, a, t, e', _⟩ := only r
    rw [e] at e'; cases e'
  | some p =>
    obtain ⟨a, t⟩ := p
    simp only [Option.bind_some]
    by_cases fits : t.refs.size < reach t.type.addrtype
    · rw [ite_eq_left fits]
      refine right_one (vs := []) (rs := [address t.type.addrtype t.refs.size]) rfl ?_ (fun ws' vs' z' o e' r => ?_) rfl rfl
      · rw [address_eq]
        exact .table_size (same_table e) (by rw [length_refs, BitVec.toNat_ofNat]; exact (Nat.mod_eq_of_lt fits).symm) rfl
      · obtain ⟨rfl, rfl, a', t', e'', _, rfl⟩ := only r
        cases e.symm.trans e''
        exact ⟨e'.symm, rfl, rfl⟩
    · rw [ite_eq_right fits]
      refine right_none fun ws vs z' o _ r => ?_
      obtain ⟨_, _, a', t', e', less, _⟩ := only r
      cases e.symm.trans e'; exact fits less

theorem right_table_get {x : Idx} : Right H P.choices c (.TABLE_GET x) (tables P (.TABLE_GET x) c) := by
  generalize h : c.frame.vals = vals
  cases topAddr vals with
  | none_ no =>
    have step : tables P (.TABLE_GET x) c = none := by
      unfold tables
      rw [h]
      rcases vals with _ | ⟨v, vs⟩
      · rfl
      · simp only [nat?_none no, Option.bind_eq_bind, Option.bind_none]
        cases c.table? x with
        | none => rfl
        | some p => simp only [Option.bind_some]; cases c.store.tables[p.1]? <;> rfl
    rw [step]
    refine right_none fun ws vs z' o e r => ?_
    rw [h] at e
    cases r <;> exact no _ _ _ e
  | addr at_ k vs =>
    have only {ws vs' z' o} (e : c.frame.vals = vs'.reverse ++ ws) (r : Redex H P.choices c.state vs' (.TABLE_GET x) z' o) : ws = vs ∧ z' = c.state ∧ ∃ a t, c.entries? x = some (a, t) ∧
        ((t.refs.size ≤ place k ∧ o = [.TRAP]) ∨ ∃ r, t.refs[place k]? = some r ∧ o = [r.toInstr]) := by
      rw [h] at e
      generalize hv : Val.CONST at_.toNumType k = v at e
      cases r with
      | table_get_oob g over =>
        cases e
        obtain ⟨a, t, e, rfl⟩ := is_table g
        rw [length_refs] at over
        rw [(addr_inj hv).2]
        exact ⟨rfl, rfl, a, t, e, .inl ⟨over, rfl⟩⟩
      | table_get_val g _ got =>
        cases e
        obtain ⟨a, t, e, rfl⟩ := is_table g
        rw [(addr_inj hv).2]
        exact ⟨rfl, rfl, a, t, e, .inr ⟨_, by rw [← Array.getElem?_toList]; exact got, rfl⟩⟩
    have step : tables P (.TABLE_GET x) c = (c.entries? x).bind fun p => match p.2.refs[place k]? with | some r => some (.step (c.put (r.toVal :: vs))) | none => c.trap .tableBounds := by
      unfold tables
      rw [h]
      simp only [nat?_addr, Option.bind_eq_bind, Option.bind_some, table?_eq]
      cases e : c.entries? x with
      | none => rfl
      | some p => simp only [Option.map_some, Option.bind_some, (entries?_some (show c.entries? x = some (p.1, p.2) from e)).2]; rfl
    rw [step]
    cases e : c.entries? x with
    | none =>
      refine right_none fun ws vs' z' o e' r => ?_
      obtain ⟨_, _, a, t, e'', _⟩ := only e' r
      rw [e] at e''; cases e''
    | some p =>
      obtain ⟨a, t⟩ := p
      simp only [Option.bind_some]
      cases got : t.refs[place k]? with
      | none =>
        have over := Array.getElem?_eq_none_iff.mp got
        refine right_trap (vs := [.CONST at_.toNumType k]) h (.table_get_oob (same_table e) (by rw [length_refs]; exact over)) (fun ws' vs' z' o e' r => ?_) rfl
        obtain ⟨_, rfl, a', t', e'', ⟨_, rfl⟩ | ⟨r, got', _⟩⟩ := only e' r
        · exact ⟨rfl, rfl⟩
        · cases e.symm.trans e''; rw [got] at got'; cases got'
      | some r =>
        have less := (Array.getElem?_eq_some_iff.mp got).1
        refine right_one (vs := [.CONST at_.toNumType k]) (rs := [r.toVal]) h (by rw [code_ref]; exact .table_get_val (same_table e) (by rw [length_refs]; exact less) (by show t.refs.toList[place k]? = _; rw [Array.getElem?_toList]; exact got)) (fun ws' vs' z' o e' r' => ?_) rfl rfl
        obtain ⟨rfl, rfl, a', t', e'', ⟨over, rfl⟩ | ⟨r, got', rfl⟩⟩ := only e' r'
        · cases e.symm.trans e''; omega
        · cases e.symm.trans e''; cases got.symm.trans got'; exact ⟨rfl, rfl, (code_ref _).symm⟩

theorem tables_length : c.state.store.TABLES.length = c.store.tables.size := by show (c.store.tables.toList.map Table.spec).length = _; rw [List.length_map, Array.length_toList]

/-- What a write to a table gives, as the source says it. -/
theorem with_table_eq (x : Idx) (i : Nat) (r : Ref) : Spec.with_table c.state x i r = (c.entries? x).bind fun p =>
    if i < p.2.refs.size then some ⟨{ c.state.store with TABLES := c.state.store.TABLES.set p.1 ⟨p.2.type, p.2.refs.toList.set i r⟩ }, c.state.frame⟩ else none := by
  show (c.frame.home.tables.toList[x.toNat]?).bind (fun a => ((c.store.tables.toList.map Table.spec)[a]?).bind _) = _
  unfold Config.entries?
  rw [Array.getElem?_toList]
  cases c.frame.home.tables[x.toNat]? with
  | none => rfl
  | some a =>
    simp only [Option.bind_some, List.getElem?_map, Array.getElem?_toList]
    cases c.store.tables[a]? with
    | none => rfl
    | some t =>
      simp only [Option.map_some, Option.bind_some, Table.spec, Spec.sof, Spec.fof, Spec.store, Spec.frame, Array.length_toList]

theorem with_table_put {x : Idx} {a : Nat} {t : Table} (e : c.entries? x = some (a, t)) {i : Nat} (less : i < t.refs.size) (r : Ref) (vs : List Val) :
    Spec.with_table c.state x i r = some ((c.put vs).withTable a (·.set! i r)).state := by
  rw [with_table_eq, e]
  simp only [Option.bind_some, ite_eq_left less, Option.some.injEq]
  have : (c.put vs).entries? x = some (a, t) := e
  rw [Config.withTable, state_table this]
  simp only [Table.spec, Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds]; rfl

theorem withTable_rest (a : Nat) (f : Array Ref → Array Ref) (vs : List Val) : ((c.put vs).withTable a f).frame.vals = vs ∧ ((c.put vs).withTable a f).frame.code = c.frame.code ∧ ((c.put vs).withTable a f).frame.arity = c.frame.arity ∧
    ((c.put vs).withTable a f).frame.blocks = c.frame.blocks ∧ ((c.put vs).withTable a f).callers = c.callers := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- A reference on an address. -/
theorem set_ops (vs : List Val) : (∃ (r : Ref) (at_ : AddrType) (k : Num_ at_.toNumType) (below : List Val), vs = r.toVal :: .CONST at_.toNumType k :: below) ∨
    (∀ (r : Ref) (at_ : AddrType) (k : Num_ at_.toNumType) (below : List Val), vs ≠ r.toVal :: .CONST at_.toNumType k :: below) := by
  rcases one_ref vs with ⟨r, below, rfl⟩ | no
  · cases topAddr below with
    | addr at_ k vs => exact .inl ⟨r, at_, k, vs, rfl⟩
    | none_ no => exact .inr fun r' at_ k b h => no _ _ _ (List.cons.inj h).2
  · exact .inr fun r at_ k b h => no _ _ h

theorem right_table_set {x : Idx} : Right H P.choices c (.TABLE_SET x) (tables P (.TABLE_SET x) c) := by
  have only {vs z' o} (r : Redex H P.choices c.state vs (.TABLE_SET x) z' o) : ∃ (at_ : AddrType) (k : Num_ at_.toNumType) (r : Ref) (a : Nat) (t : Table), vs = [.CONST at_.toNumType k, r.toVal] ∧ c.entries? x = some (a, t) ∧
      ((t.refs.size ≤ place k ∧ z' = c.state ∧ o = [.TRAP]) ∨ place k < t.refs.size ∧ Spec.with_table c.state x (place k) r = some z' ∧ o = []) := by
    cases r with
    | table_set_oob g over =>
      obtain ⟨a, t, e, rfl⟩ := is_table g
      rw [length_refs] at over
      exact ⟨_, _, _, a, t, rfl, e, .inl ⟨over, rfl, rfl⟩⟩
    | table_set_val g less put =>
      obtain ⟨a, t, e, rfl⟩ := is_table g
      rw [length_refs] at less
      exact ⟨_, _, _, a, t, rfl, e, .inr ⟨less, put, rfl⟩⟩
  generalize h : c.frame.vals = vals
  rcases set_ops vals with ⟨r, at_, k, vs, rfl⟩ | no
  · have step : tables P (.TABLE_SET x) c = (c.entries? x).bind fun p => if place k < p.2.refs.size then some (.step ((c.put vs).withTable p.1 (·.set! (place k) r))) else c.trap .tableBounds := by
      unfold tables
      rw [h]
      simp only [nat?_addr, ref?_toVal, Option.bind_eq_bind, Option.bind_some, table?_eq]
      cases c.entries? x <;> rfl
    rw [step]
    cases e : c.entries? x with
    | none =>
      refine right_none fun ws vs' z' o e' r => ?_
      obtain ⟨_, _, _, a, t, _, e'', _⟩ := only r
      rw [e] at e''; cases e''
    | some p =>
      obtain ⟨a, t⟩ := p
      simp only [Option.bind_some]
      by_cases less : place k < t.refs.size
      · rw [ite_eq_left less]
        refine ⟨fun ws' vs' z' o e' r' => ?_, fun _ _ _ => ⟨vs, [.CONST at_.toNumType k, r.toVal], _, _, h, .table_set_val (same_table e) (by rw [length_refs]; exact less) (with_table_put e less r vs)⟩, fun cs h => by cases h⟩
        obtain ⟨at', k', r'', a', t', rfl, e'', out⟩ := only r'
        cases e.symm.trans e''
        rw [h] at e'
        generalize hv : Val.CONST at_.toNumType k = v at e'
        generalize hr : r.toVal = w at e'
        cases e'
        rw [(addr_inj hv).2] at less ⊢
        rw [← toVal_inj hr] at out
        rcases out with ⟨over, _⟩ | ⟨_, put, rfl⟩
        · omega
        · rw [with_table_put e less r ws'] at put
          obtain ⟨v, co, ar, bl, ca⟩ := withTable_rest (c := c) a (·.set! (place k') r) ws'
          exact ⟨_, rfl, Option.some.inj put, ⟨[], [], rfl, v, co⟩, ar, bl, ca⟩
      · rw [ite_eq_right less]
        refine right_trap (vs := [.CONST at_.toNumType k, r.toVal]) h (.table_set_oob (same_table e) (by rw [length_refs]; exact Nat.le_of_not_lt less)) (fun ws' vs' z' o e' r' => ?_) rfl
        obtain ⟨at', k', r'', a', t', rfl, e'', out⟩ := only r'
        cases e.symm.trans e''
        rw [h] at e'
        generalize hv : Val.CONST at_.toNumType k = v at e'
        generalize hr : r.toVal = w at e'
        cases e'
        rw [(addr_inj hv).2] at less
        rcases out with ⟨_, rfl, rfl⟩ | ⟨less', _⟩
        · exact ⟨rfl, rfl⟩
        · exact (less less').elim
  · have step : tables P (.TABLE_SET x) c = none := by
      unfold tables
      rw [h]
      rcases vals with _ | ⟨w, _ | ⟨v, vs⟩⟩
      · rfl
      · rfl
      · cases topAddr (v :: vs) with
        | none_ no' =>
          simp only [nat?_none no', Option.bind_eq_bind, Option.bind_none]
          cases c.table? x <;> rfl
        | addr at_ k vs =>
          have : ref? w = none := by
            cases e : ref? w with
            | none => rfl
            | some r => exact (no r at_ k vs (by rw [ref?_some e])).elim
          simp only [nat?_addr, this, Option.bind_eq_bind, Option.bind_some, Option.bind_none]
          cases c.table? x <;> rfl
    rw [step]
    refine right_none fun ws vs z' o e r => ?_
    obtain ⟨at_, k, q, _, _, rfl, _⟩ := only r
    rw [h] at e; exact no q at_ k _ e

/-- The store in which the table `a` has `n` entries more. -/
def Config.widened (c : Config) (a : Nat) (t : Table) (n : Nat) (r : Ref) : Config :=
  c.mapTables (·.modify a fun t' => ⟨.mk t.type.addrtype ⟨BitVec.ofNat 64 (t.refs.size + n), t.type.limits.u64?⟩ t.type.reftype, t'.refs ++ Array.replicate n r⟩)

/-- Whether a table can grow by so many entries, as the rules see it, with an old size that the instruction can say. -/
def Table.canGrow (t : Table) (at_ : AddrType) (n : Nat) : Prop := t.refs.size < reach at_ ∧ t.refs.size + n < reach t.type.addrtype ∧ ∀ j ∈ t.type.limits.u64?, t.refs.size + n ≤ j.toNat

theorem growtable_eq {t : Table} {n : Nat} {r : Ref} {ti : TableInst} : Spec.growtable t.spec n r = some ti ↔ t.refs.size + n < reach t.type.addrtype ∧ (∀ j ∈ t.type.limits.u64?, t.refs.size + n ≤ j.toNat) ∧
    ti = ⟨.mk t.type.addrtype ⟨BitVec.ofNat 64 (t.refs.size + n), t.type.limits.u64?⟩ t.type.reftype, (t.refs ++ Array.replicate n r).toList⟩ := by
  have small : reach t.type.addrtype ≤ 2 ^ 64 := by cases t.type.addrtype <;> decide
  have pos := reach_pos t.type.addrtype
  show (uN.mk? 64 (t.spec.REFS.length + n)).bind (fun c => if (∀ j ∈ t.type.limits.u64?, c.toNat ≤ j.toNat) ∧ (c.toNat : Int) ≤ ((reach t.type.addrtype : Nat) : Int) - 1 then
    some (⟨.mk t.type.addrtype ⟨c, t.type.limits.u64?⟩ t.type.reftype, t.spec.REFS ++ List.replicate n r⟩ : TableInst) else none) = some ti ↔ _
  have data : t.spec.REFS ++ List.replicate n r = (t.refs ++ Array.replicate n r).toList := by rw [Array.toList_append, Array.toList_replicate]; rfl
  rw [length_refs, data]
  by_cases fits : t.refs.size + n < 2 ^ 64
  · rw [mk_some fits, Option.bind_some, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
    constructor
    · intro h
      split at h
      · next ok => cases h; exact ⟨by have := ok.2; omega, ok.1, rfl⟩
      · cases h
    · rintro ⟨a, b, rfl⟩
      rw [ite_eq_left ⟨b, by omega⟩]
  · constructor
    · intro h
      cases e : uN.mk? 64 (t.refs.size + n) with
      | none => rw [e] at h; cases h
      | some c => have := uN.mk?_eq_some.mp e; have := c.isLt; omega
    · rintro ⟨a, _⟩; omega

theorem with_tableinst_eq (x : Idx) (ti : TableInst) : Spec.with_tableinst c.state x ti = (c.frame.home.tables[x.toNat]?).bind fun a => if a < c.store.tables.size then some ⟨{ c.state.store with TABLES := c.state.store.TABLES.set a ti }, c.state.frame⟩ else none := by
  show (c.frame.home.tables.toList[x.toNat]?).bind _ = _
  rw [Array.getElem?_toList]
  cases c.frame.home.tables[x.toNat]? with
  | none => rfl
  | some a =>
    show (if a < c.state.store.TABLES.length then _ else _) = if a < c.store.tables.size then _ else _
    by_cases less : a < c.store.tables.size
    · rw [ite_eq_left less, ite_eq_left (by rw [tables_length]; exact less)]; rfl
    · rw [ite_eq_right less, ite_eq_right (by rw [tables_length]; exact less)]

/-- An address on a reference. -/
theorem grow_ops (vs : List Val) : (∃ (at_ : AddrType) (k : Num_ at_.toNumType) (r : Ref) (below : List Val), vs = .CONST at_.toNumType k :: r.toVal :: below) ∨
    (∀ (at_ : AddrType) (k : Num_ at_.toNumType) (r : Ref) (below : List Val), vs ≠ .CONST at_.toNumType k :: r.toVal :: below) := by
  cases topAddr vs with
  | addr at_ k below =>
    rcases one_ref below with ⟨r, vs, rfl⟩ | no
    · exact .inl ⟨at_, k, r, vs, rfl⟩
    · exact .inr fun at_ k r b h => no _ _ (List.cons.inj h).2
  | none_ no => exact .inr fun at_ k r b h => no _ _ _ h

theorem addr?_none {v : Val} {vs : List Val} (no : ∀ (at_ : AddrType) (i : Num_ at_.toNumType) (ws : List Val), v :: vs ≠ .CONST at_.toNumType i :: ws) : addr? v = none := by
  cases e : addr? v with
  | none => rfl
  | some p => obtain ⟨i, rfl, _⟩ := addr?_some (show addr? v = some (p.1, p.2) from e); exact (no _ _ _ rfl).elim

/-- spec 016 FR16: `table.grow`, of a machine that has room for every size. -/
theorem right_table_grow {x : Idx} (room : P.entries = none) : Right H P.choices c (.TABLE_GROW x) (tables P (.TABLE_GROW x) c) := by
  have only {vs z' o} (r : Redex H P.choices c.state vs (.TABLE_GROW x) z' o) : ∃ (at_ : AddrType) (k : Num_ at_.toNumType) (r : Ref), vs = [r.toVal, .CONST at_.toNumType k] ∧
      ((z' = c.state ∧ o = [(address at_ (reach at_ - 1)).toInstr]) ∨ ∃ a t, c.entries? x = some (a, t) ∧ t.canGrow at_ (place k) ∧ z' = (c.widened a t (place k) r).state ∧ o = [(address at_ t.refs.size).toInstr]) := by
    cases r with
    | table_grow_fail one i => exact ⟨_, _, _, rfl, .inl ⟨rfl, by rw [← minus_one_eq one i]; rfl⟩⟩
    | table_grow_succeed g grow put size =>
      obtain ⟨a, t, e, rfl⟩ := is_table g
      obtain ⟨h₁, h₂⟩ := entries?_some e
      refine ⟨_, _, _, rfl, .inr ⟨a, t, e, ?_⟩⟩
      rw [length_refs] at size
      obtain ⟨f₁, f₂, rfl⟩ := growtable_eq.mp grow
      rw [with_tableinst_eq, h₁] at put
      simp only [Option.bind_some, ite_eq_left (Array.getElem?_eq_some_iff.mp h₂).1, Option.some.injEq] at put
      subst put
      rw [place_cast]
      refine ⟨⟨by rw [← uN.mk?_eq_some.mp size]; exact BitVec.isLt _, f₁, f₂⟩, ?_, by rw [address_of (uN.mk?_eq_some.mp size)]; rfl⟩
      rw [Config.widened, state_table e]; rfl
  have fail_ (at_ : AddrType) (k : Num_ at_.toNumType) (r : Ref) : Redex H P.choices c.state [r.toVal, .CONST at_.toNumType k] (.TABLE_GROW x) c.state [(address at_ (reach at_ - 1)).toInstr] := by
    have small : reach at_ - 1 < 2 ^ Spec.size at_.toNumType := Nat.sub_lt (reach_pos at_) (by decide)
    obtain ⟨n, rfl, _⟩ := num_cast k
    rw [address_eq]
    exact .table_grow_fail (minus_one at_) (mk_some small)
  generalize h : c.frame.vals = vals
  rcases grow_ops vals with ⟨at_, k, r, vs, rfl⟩ | no
  · cases m : c.entries? x with
    | none =>
      have step : tables P (.TABLE_GROW x) c = some (.step (c.put (address at_ (reach at_ - 1) :: vs))) := by
        unfold tables
        rw [h]
        simp only [addr?_addr, ref?_toVal, Option.bind_eq_bind, Option.bind_some, table?_eq, m, Option.map_none]
      rw [step]
      refine right_one (vs := [r.toVal, .CONST at_.toNumType k]) (rs := [address at_ (reach at_ - 1)]) h (fail_ at_ k r) (fun ws' vs' z' o e r' => ?_) rfl rfl
      obtain ⟨at', k', r'', rfl, ⟨rfl, rfl⟩ | ⟨_, _, e', _⟩⟩ := only r'
      · rw [h] at e
        generalize hv : Val.CONST at_.toNumType k = v at e
        generalize hr : r.toVal = w at e
        cases e
        obtain ⟨rfl, _⟩ := addr_inj hv
        exact ⟨rfl, rfl, rfl⟩
      · rw [m] at e'; cases e'
    | some p =>
      obtain ⟨a, t⟩ := p
      obtain ⟨fits, step, can_iff⟩ : ∃ fits : Bool, tables P (.TABLE_GROW x) c = growth at_ t.refs.size fits c vs (fun c => c.widened a t (place k) r) ∧ (fits = true ↔ t.canGrow at_ (place k)) := by
        refine ⟨_, by unfold tables; rw [h]; simp only [addr?_addr, ref?_toVal, Option.bind_eq_bind, Option.bind_some, table?_eq, m, Option.map_some, (entries?_some m).2]; rfl, ?_⟩
        rw [decide_eq_true_iff, room, not_exceeds, not_exceeds]
        unfold Table.canGrow
        simp
      rw [step]
      refine right_growth (vs := [r.toVal, .CONST at_.toNumType k]) h _ (fun c' => ⟨rfl, rfl⟩) (fun ws' vs' z' o e r' => ?_) (fail_ at_ k r) fun yes => ?_
      · obtain ⟨at', k', r'', rfl, out⟩ := only r'
        rw [h] at e
        generalize hv : Val.CONST at_.toNumType k = v at e
        generalize hr : r.toVal = w at e
        cases e
        obtain ⟨rfl, same⟩ := addr_inj hv
        cases toVal_inj hr
        refine ⟨rfl, ?_⟩
        rcases out with out | ⟨a', t', e', can, rfl, rfl⟩
        · exact .inl out
        · cases m.symm.trans e'
          rw [← same] at can ⊢
          exact .inr ⟨can_iff.mpr can, rfl, rfl⟩
      · obtain ⟨size, f₁, f₂⟩ := can_iff.mp yes
        obtain ⟨n, rfl, same⟩ := num_cast k
        rw [address_eq, ← same]
        rw [← same] at f₁ f₂
        refine .table_grow_succeed (same_table m) (growtable_eq.mpr ⟨f₁, f₂, rfl⟩) ?_ (by rw [length_refs]; exact mk_some size)
        rw [with_tableinst_eq, (entries?_some m).1]
        simp only [Option.bind_some, ite_eq_left (Array.getElem?_eq_some_iff.mp (entries?_some m).2).1, Option.some.injEq]
        rw [Config.widened, state_table m]; rfl
  · have step : tables P (.TABLE_GROW x) c = none := by
      unfold tables
      rw [h]
      rcases vals with _ | ⟨v, _ | ⟨w, vs⟩⟩
      · rfl
      · rfl
      · cases r : ref? w with
        | none => simp only [r, Option.bind_eq_bind, Option.bind_none]
        | some r' =>
          cases topAddr (v :: w :: vs) with
          | none_ no' => simp only [r, addr?_none no', Option.bind_eq_bind, Option.bind_some, Option.bind_none]
          | addr at_ k _ => exact (no at_ k r' vs (by rw [ref?_some r])).elim
    rw [step]
    refine right_none fun ws vs z' o e r => ?_
    obtain ⟨at_, k, q, rfl, _⟩ := only r
    rw [h] at e; exact no at_ k q _ e

theorem right_elem_drop {y : Idx} : Right H P.choices c (.ELEM_DROP y) (tables P (.ELEM_DROP y) c) := by
  have step : tables P (.ELEM_DROP y) c = (c.frame.home.elems[y.toNat]?).bind fun a => (c.store.elems[a]?).map fun e => .step { c with store := { c.store with elems := c.store.elems.set! a ⟨e.type, #[]⟩ } } := by
    have : tables P (.ELEM_DROP y) c = (c.frame.home.elems[y.toNat]?).bind fun a => (c.store.elems[a]?).bind fun e => some (.step { c with store := { c.store with elems := c.store.elems.set! a ⟨e.type, #[]⟩ } }) := by
      unfold tables; cases c.frame.vals <;> rfl
    rw [this]
    cases c.frame.home.elems[y.toNat]? with
    | none => rfl
    | some a => simp only [Option.bind_some]; cases c.store.elems[a]? <;> rfl
  rw [step]
  have same : Spec.with_elem c.state y [] = (c.frame.home.elems[y.toNat]?).bind fun a => (c.store.elems[a]?).map fun e => ({ c with store := { c.store with elems := c.store.elems.set! a ⟨e.type, #[]⟩ } } : Config).state := by
    show (c.frame.home.elems.toList[y.toNat]?).bind (fun a => ((c.store.elems.toList.map Elem.spec)[a]?).bind _) = _
    rw [Array.getElem?_toList]
    cases c.frame.home.elems[y.toNat]? with
    | none => rfl
    | some a =>
      simp only [Option.bind_some, List.getElem?_map, Array.getElem?_toList]
      cases c.store.elems[a]? with
      | none => rfl
      | some e =>
        simp only [Option.map_some, Option.bind_some, Config.state, Spec.sof, Spec.fof, Spec.store, Spec.frame, Store.spec, Option.some.injEq, State.mk.injEq, and_true]
        rw [Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds, List.map_set]; rfl
  cases e : c.frame.home.elems[y.toNat]? with
  | none =>
    rw [e] at same
    refine right_none fun ws vs z' o _ r => ?_
    cases r with | elem_drop h => cases same.symm.trans h
  | some a =>
    rw [e] at same
    simp only [Option.bind_some] at same ⊢
    cases e' : c.store.elems[a]? with
    | none =>
      rw [e'] at same
      refine right_none fun ws vs z' o _ r => ?_
      cases r with | elem_drop h => cases same.symm.trans h
    | some s =>
      rw [e'] at same
      refine ⟨fun ws' vs' z' o e r => ?_, fun _ _ _ => ⟨c.frame.vals, [], _, _, rfl, .elem_drop same⟩, fun cs h => by cases h⟩
      cases r with | elem_drop h => cases same.symm.trans h; exact ⟨_, rfl, rfl, ⟨[], [], rfl, e, rfl⟩, rfl, rfl, rfl⟩

end Wasm.Machine
