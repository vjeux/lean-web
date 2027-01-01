import Wasm.Steps.Stores

/-!
# The size of memories and tables, and how they grow

(spec 016 FR16)
-/

namespace Wasm.Machine

open Steps Types

variable {H : Host} {P : Profile} {c : Config}

theorem reach_pos (at_ : AddrType) : 0 < reach at_ := Nat.two_pow_pos _

/-- An address or a length, as a value. -/
theorem address_eq (at_ : AddrType) (n : Nat) : address at_ n = .CONST at_.toNumType (cast (Num__of_AddrType_2 at_) (BitVec.ofNat (Spec.size at_.toNumType) n)) := by cases at_ <;> rfl

theorem address_of {at_ : AddrType} {n : Nat} {i : uN (Spec.size at_.toNumType)} (h : i.toNat = n) : address at_ n = .CONST at_.toNumType (cast (Num__of_AddrType_2 at_) i) := by
  rw [address_eq, ← h, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem addr?_addr {at_ : AddrType} (i : Num_ at_.toNumType) : addr? (.CONST at_.toNumType i) = some (at_, place i) := by cases at_ <;> rfl

theorem addr?_some {v : Val} {at_ : AddrType} {n : Nat} (h : addr? v = some (at_, n)) : ∃ i : Num_ at_.toNumType, v = .CONST at_.toNumType i ∧ place i = n := by
  cases v with
  | CONST nt i => cases nt with
    | I32 => cases h; exact ⟨i, rfl, rfl⟩
    | I64 => cases h; exact ⟨i, rfl, rfl⟩
    | _ => cases h
  | _ => cases h

theorem place_lt {at_ : AddrType} (i : Num_ at_.toNumType) : place i < reach at_ := BitVec.isLt _

theorem place_cast {at_ : AddrType} (i : uN (Spec.size at_.toNumType)) : place (cast (Num__of_AddrType_2 at_) i) = i.toNat := by cases at_ <;> rfl

theorem mk_reach {at_ : AddrType} {n : Nat} {i : uN (Spec.size at_.toNumType)} : uN.mk? (Spec.size at_.toNumType) n = some i ↔ i.toNat = n := uN.mk?_eq_some

theorem mk_some {N n : Nat} (h : n < 2 ^ N) : uN.mk? N n = some (BitVec.ofNat N n) := uN.mk?_eq_some.mpr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h])

theorem size_pages {m : Memory} {at_ : AddrType} {n : uN (Spec.size at_.toNumType)} {lim : Limits} {share? : Option Share} (pages : n.toNat * (64 * Spec.Ki) = m.spec.BYTES.length) (type : m.spec.TYPE = .PAGE at_ lim share?) :
    (m.bytes.size % 65536 = 0 ∧ m.bytes.size / 65536 < reach m.type.addrtype) ∧ [Instr.CONST at_.toNumType (cast (Num__of_AddrType_2 at_) n)] = [(address m.type.addrtype (m.bytes.size / 65536)).toInstr] := by
  have pages : n.toNat * 65536 = m.bytes.size := by rw [← spec_size]; exact pages
  have at' : m.type.addrtype = at_ := congrArg MemType.addrtype type
  subst at'
  have many : m.bytes.size / 65536 = n.toNat := by rw [← pages, Nat.mul_div_cancel _ (by decide)]
  refine ⟨⟨by rw [← pages, Nat.mul_mod_left], by rw [many]; exact n.isLt⟩, ?_⟩
  rw [address_of many.symm]; rfl

theorem right_memory_size {x : Idx} (alone : Alone c.store) : Right H P.choices c (.MEMORY_SIZE x) (memory P (.MEMORY_SIZE x) c) := by
  have step : memory P (.MEMORY_SIZE x) c = (c.memory? x).bind fun p => if p.2.bytes.size % 65536 = 0 ∧ p.2.bytes.size / 65536 < reach p.2.type.addrtype then some (.step (c.put (address p.2.type.addrtype (p.2.bytes.size / 65536) :: c.frame.vals))) else none := by
    have : memory P (.MEMORY_SIZE x) c = (c.mem? x).bind fun p => (c.store.mems[p.1]?).bind fun m =>
        if p.2 % 65536 = 0 ∧ p.2 / 65536 < reach m.type.addrtype then some (.step (c.put (address m.type.addrtype (p.2 / 65536) :: c.frame.vals))) else none := by
      unfold memory; cases c.frame.vals <;> rfl
    rw [this, mem?_eq]
    cases e : c.memory? x with
    | none => rfl
    | some p => simp only [Option.map_some, Option.bind_some, (memory?_some (show c.memory? x = some (p.1, p.2) from e)).2]
  rw [step]
  cases e : c.memory? x with
  | none =>
    refine right_none fun ws vs z' o _ r => ?_
    cases r with | memory_size g _ _ => have := mem_eq alone x; rw [e] at this; cases this.symm.trans g
  | some p =>
    obtain ⟨a, m⟩ := p
    simp only [Option.bind_some]
    have only {vs z' o} (r : Redex H P.choices c.state vs (.MEMORY_SIZE x) z' o) : vs = [] ∧ z' = c.state ∧ (m.bytes.size % 65536 = 0 ∧ m.bytes.size / 65536 < reach m.type.addrtype) ∧ o = [(address m.type.addrtype (m.bytes.size / 65536)).toInstr] := by
      cases r with
      | memory_size g pages type =>
        obtain rfl := is_memory alone e g
        obtain ⟨a', b'⟩ := size_pages (m := m) pages type
        exact ⟨rfl, rfl, a', b'⟩
    by_cases fits : m.bytes.size % 65536 = 0 ∧ m.bytes.size / 65536 < reach m.type.addrtype
    · rw [ite_eq_left fits]
      refine right_one (vs := []) (rs := [address m.type.addrtype (m.bytes.size / 65536)]) rfl ?_ (fun ws' vs' z' o e' r => ?_) rfl rfl
      · rw [address_eq]
        refine .memory_size (n := BitVec.ofNat _ (m.bytes.size / 65536)) (same_memory alone e) ?_ (by show m.type = _; have := alone a m (memory?_some e).2; rw [← this])
        have small : m.bytes.size / 65536 % 2 ^ Spec.size m.type.addrtype.toNumType = m.bytes.size / 65536 := Nat.mod_eq_of_lt fits.2
        rw [spec_size, BitVec.toNat_ofNat, small, right_memory_size.page_size]; omega
      · obtain ⟨rfl, rfl, _, rfl⟩ := only r
        exact ⟨e'.symm, rfl, rfl⟩
    · rw [ite_eq_right fits]
      exact right_none fun ws vs z' o _ r => fits (only r).2.2.1
where
  page_size : 64 * Spec.Ki = 65536 := rfl

theorem right_data_drop {y : Idx} : Right H P.choices c (.DATA_DROP y) (memory P (.DATA_DROP y) c) := by
  have step : memory P (.DATA_DROP y) c = (c.frame.home.datas[y.toNat]?).bind fun a => if a < c.store.datas.size then some (.step { c with store := { c.store with datas := c.store.datas.set! a ByteArray.empty } }) else none := by
    unfold memory; cases c.frame.vals <;> rfl
  rw [step]
  have same : Spec.with_data c.state y [] = (c.frame.home.datas[y.toNat]?).bind fun a => if a < c.store.datas.size then some ({ c with store := { c.store with datas := c.store.datas.set! a ByteArray.empty } } : Config).state else none := by
    show (c.frame.home.datas.toList[y.toNat]?).bind (fun a => ((c.store.datas.toList.map fun b => (⟨b.data.toList⟩ : DataInst))[a]?).bind _) = _
    rw [Array.getElem?_toList]
    cases c.frame.home.datas[y.toNat]? with
    | none => rfl
    | some a =>
      simp only [Option.bind_some, List.getElem?_map, Array.getElem?_toList]
      by_cases less : a < c.store.datas.size
      · rw [ite_eq_left less, Array.getElem?_eq_getElem less]
        simp only [Option.map_some, Option.bind_some, Config.state, Spec.sof, Spec.fof, Spec.store, Spec.frame, Store.spec, Option.some.injEq, State.mk.injEq, and_true]
        rw [Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds, List.map_set]; rfl
      · rw [ite_eq_right less, Array.getElem?_eq_none (Nat.le_of_not_lt less)]; rfl
  cases e : c.frame.home.datas[y.toNat]? with
  | none =>
    rw [e] at same
    refine right_none fun ws vs z' o _ r => ?_
    cases r with | data_drop h => cases same.symm.trans h
  | some a =>
    rw [e] at same
    simp only [Option.bind_some] at same ⊢
    by_cases less : a < c.store.datas.size
    · rw [ite_eq_left less] at same ⊢
      refine ⟨fun ws' vs' z' o e r => ?_, fun _ _ _ => ⟨c.frame.vals, [], _, _, rfl, .data_drop same⟩, fun cs h => by cases h⟩
      cases r with | data_drop h => cases same.symm.trans h; exact ⟨_, rfl, rfl, ⟨[], [], rfl, e, rfl⟩, rfl, rfl, rfl⟩
    · rw [ite_eq_right less] at same ⊢
      refine right_none fun ws vs z' o _ r => ?_
      cases r with | data_drop h => cases same.symm.trans h

/-- The machine with another memory at a place that has one. -/
theorem state_memory {x : Idx} {a : Nat} {m : Memory} (h : c.memory? x = some (a, m)) (f : Memory → Memory) :
    (c.mapMems (·.modify a f)).state = ⟨{ c.state.store with MEMS := c.state.store.MEMS.set a (f m).spec }, c.state.frame⟩ := by
  obtain ⟨⟨tags, globals, mems, tables, funcs, datas, elems, structs, arrays, exns, instances⟩, ⟨ar, lo, ho, bl, va, co⟩, ca, de⟩ := c
  obtain ⟨_, e⟩ := memory?_some h
  obtain ⟨less, rfl⟩ := Array.getElem?_eq_some_iff.mp e
  simp only [Config.state, Config.mapMems, Store.spec, State.mk.injEq, and_true]
  rw [modify_toList less, List.map_set]

theorem with_meminst_eq (x : Idx) (mi : MemInst) : Spec.with_meminst c.state x mi = (c.frame.home.mems[x.toNat]?).bind fun a => if a < c.store.mems.size then some ⟨{ c.state.store with MEMS := c.state.store.MEMS.set a mi }, c.state.frame⟩ else none := by
  show (c.frame.home.mems.toList[x.toNat]?).bind _ = _
  rw [Array.getElem?_toList]
  cases c.frame.home.mems[x.toNat]? with
  | none => rfl
  | some a =>
    have size : c.state.store.MEMS.length = c.store.mems.size := by show (c.store.mems.toList.map Memory.spec).length = _; rw [List.length_map, Array.length_toList]
    show (if a < c.state.store.MEMS.length then _ else _) = if a < c.store.mems.size then _ else _
    by_cases less : a < c.store.mems.size
    · rw [ite_eq_left less, ite_eq_left (by rw [size]; exact less)]; rfl
    · rw [ite_eq_right less, ite_eq_right (by rw [size]; exact less)]

theorem bytes_append (a b : ByteArray) : bytesIn (a ++ b) = bytesIn a ++ bytesIn b := by
  show (a ++ b).data.toList = _; rw [ByteArray.data_append, Array.toList_append]

/-- So many zeros. -/
theorem bytes_zeros (n : Nat) : bytesIn (zeros n) = List.replicate n 0 := by
  have go : ∀ (k : Nat) (a : ByteArray), (∀ b ∈ bytesIn a, b = 0) → (∀ b ∈ bytesIn (zeros.go k a), b = 0) ∧ (zeros.go k a).size = 2 ^ k * a.size := by
    intro k
    induction k with
    | zero => intro a h; exact ⟨h, by simp [zeros.go]⟩
    | succ k ih =>
      intro a h
      have := ih (a ++ a) (by rw [bytes_append]; intro b m; rcases List.mem_append.mp m with m | m <;> exact h b m)
      refine ⟨this.1, ?_⟩
      rw [zeros.go, this.2, ByteArray.size_append, Nat.pow_succ, Nat.mul_assoc]; congr 1; omega
  have one : ∀ b ∈ bytesIn (ByteArray.empty.push 0), b = 0 := by intro b m; simpa [bytesIn, ByteArray.push] using m
  obtain ⟨all, size⟩ := go (n.log2 + 1) (ByteArray.empty.push 0) one
  have enough : n ≤ (zeros.go (n.log2 + 1) (ByteArray.empty.push 0)).size := by
    rw [size]
    have : (ByteArray.empty.push (0 : UInt8)).size = 1 := rfl
    rw [this, Nat.mul_one]
    exact Nat.le_of_lt Nat.lt_log2_self
  rw [zeros, bytesIn, extract_bytes, List.drop_zero, Nat.sub_zero]
  refine List.eq_replicate_iff.mpr ⟨by rw [List.length_take, length_bytesIn]; omega, fun b m => all b (List.mem_of_mem_take m)⟩

theorem toNat?_nat (n : Nat) : Rat.toNat? (n : Rat) = some n := by simp [Rat.toNat?, Rat.toInt?, Int.toNat?]

/-- Every address is the one of a number of bits. -/
theorem num_cast {at_ : AddrType} (k : Num_ at_.toNumType) : ∃ n : uN (Spec.size at_.toNumType), k = cast (Num__of_AddrType_2 at_) n ∧ n.toNat = place k := by cases at_ <;> exact ⟨k, rfl, rfl⟩

/-- What the rules make of a memory of whole pages that grows by `n` more, if it can. -/
theorem growmem_eq {m : Memory} (alone : m.type.share? = none) (whole : m.bytes.size % 65536 = 0) {n : Nat} {mi : MemInst} :
    Spec.growmem m.spec n = some mi ↔ m.bytes.size / 65536 + n ≤ 2 ^ (Spec.size m.type.addrtype.toNumType - 16) ∧ (∀ j ∈ m.type.limits.u64?, m.bytes.size / 65536 + n ≤ j.toNat) ∧
      mi = ⟨.PAGE m.type.addrtype ⟨BitVec.ofNat 64 (m.bytes.size / 65536 + n), m.type.limits.u64?⟩ none, bytesIn (m.bytes ++ zeros (n * 65536))⟩ := by
  have kilo : 64 * Spec.Ki = 65536 := rfl
  have small : 2 ^ (Spec.size m.type.addrtype.toNumType - 16) < 2 ^ 64 := by cases m.type.addrtype <;> decide
  have wide : 16 ≤ Spec.size m.type.addrtype.toNumType := by cases m.type.addrtype <;> decide
  have number : Rat.toNat? ((m.bytes.size : Rat) / ((64 * Spec.Ki : Nat) : Rat) + (n : Rat)) = some (m.bytes.size / 65536 + n) := by
    have : ((m.bytes.size / 65536 : Nat) : Rat) = (m.bytes.size : Rat) / ((65536 : Nat) : Rat) := (ratio (by decide)).mpr (by omega)
    rw [kilo, ← this, ← Rat.natCast_add, toNat?_nat]
  have data : m.spec.BYTES ++ List.replicate (n * (64 * Spec.Ki)) (UInt8.ofNat 0) = bytesIn (m.bytes ++ zeros (n * 65536)) := by rw [bytes_append, bytes_zeros]; rfl
  show (if m.type.share? = none ∧ 64 * Spec.Ki ≠ 0 then (Rat.toNat? (((m.spec.BYTES.length : Nat) : Rat) / ((64 * Spec.Ki : Nat) : Rat) + (n : Rat))).bind fun n_1 => (uN.mk? 64 n_1).bind fun c =>
    if (∀ j ∈ m.type.limits.u64?, c.toNat ≤ j.toNat) ∧ 16 ≤ Spec.size m.type.addrtype.toNumType ∧ c.toNat ≤ 2 ^ (Spec.size m.type.addrtype.toNumType - 16) then
      some (⟨.PAGE m.type.addrtype ⟨c, m.type.limits.u64?⟩ none, m.spec.BYTES ++ List.replicate (n * (64 * Spec.Ki)) (UInt8.ofNat 0)⟩ : MemInst) else none else none) = some mi ↔ _
  rw [ite_eq_left ⟨alone, by rw [kilo]; decide⟩, spec_size, number, data, Option.bind_some]
  by_cases fits : m.bytes.size / 65536 + n < 2 ^ 64
  · rw [mk_some fits, Option.bind_some, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
    constructor
    · intro h
      split at h
      · next ok => cases h; exact ⟨ok.2.2, ok.1, rfl⟩
      · cases h
    · rintro ⟨a, b, rfl⟩
      rw [ite_eq_left ⟨b, wide, a⟩]
  · constructor
    · intro h
      have : uN.mk? 64 (m.bytes.size / 65536 + n) = none := by
        cases e : uN.mk? 64 (m.bytes.size / 65536 + n) with
        | none => rfl
        | some c => have := uN.mk?_eq_some.mp e; have := c.isLt; omega
      rw [this] at h; cases h
    · rintro ⟨a, _⟩; omega

/-- The number -1, which says that there is no more. -/
theorem minus_one (at_ : AddrType) : Spec.inv_signed_ (Spec.size at_.toNumType) (-1) = some (reach at_ - 1) := by cases at_ <;> decide +kernel

theorem minus_one_eq {at_ : AddrType} {k : Nat} {i : uN (Spec.size at_.toNumType)} (h : Spec.inv_signed_ (Spec.size at_.toNumType) (-1) = some k) (e : uN.mk? (Spec.size at_.toNumType) k = some i) :
    Val.CONST at_.toNumType (cast (Num__of_AddrType_2 at_) i) = address at_ (reach at_ - 1) := by
  cases (minus_one at_).symm.trans h
  exact (address_of (uN.mk?_eq_some.mp e)).symm

/-- The store in which the memory `a` has `n` pages more. -/
def Config.grown (c : Config) (a : Nat) (m : Memory) (n : Nat) : Config :=
  c.mapMems (·.modify a fun m' => ⟨.PAGE m.type.addrtype ⟨BitVec.ofNat 64 (m.bytes.size / 65536 + n), m.type.limits.u64?⟩ m.type.share?, m'.bytes ++ zeros (n * 65536)⟩)

/-- Whether a memory can grow by so many pages, as the rules see it, with an old size that the instruction can say. -/
def Memory.canGrow (m : Memory) (at_ : AddrType) (n : Nat) : Prop := m.bytes.size % 65536 = 0 ∧ m.bytes.size / 65536 < reach at_ ∧ m.bytes.size / 65536 + n ≤ 2 ^ (Spec.size m.type.addrtype.toNumType - 16) ∧
  ∀ j ∈ m.type.limits.u64?, m.bytes.size / 65536 + n ≤ j.toNat

theorem not_exceeds (n : Nat) (most : Option Nat) : ¬exceeds n most = true ↔ ∀ m ∈ most, n ≤ m := by cases most <;> simp [exceeds]

theorem grown_rest (a : Nat) (m : Memory) (n : Nat) : (c.grown a m n).frame = c.frame ∧ (c.grown a m n).callers = c.callers := ⟨rfl, rfl⟩

/-- **A growth**: it can fail, and where there is room it can succeed, too. -/
theorem right_growth {i : Instr} {vs below : List Val} (e : c.frame.vals = vs.reverse ++ below) {at_ : AddrType} {old : Nat} {fits : Bool} (grown : Config → Config)
    (rest : ∀ c' : Config, (grown c').frame = c'.frame ∧ (grown c').callers = c'.callers)
    (only : ∀ ws' vs' z' o, c.frame.vals = vs'.reverse ++ ws' → Redex H P.choices c.state vs' i z' o → ws' = below ∧ ((z' = c.state ∧ o = [(address at_ (reach at_ - 1)).toInstr]) ∨ (fits = true ∧ z' = (grown c).state ∧ o = [(address at_ old).toInstr])))
    (fails : Redex H P.choices c.state vs i c.state [(address at_ (reach at_ - 1)).toInstr]) (grows : fits = true → Redex H P.choices c.state vs i (grown c).state [(address at_ old).toInstr]) :
    Right H P.choices c i (growth at_ old fits c below grown) := by
  have failed : After c below c.state [(address at_ (reach at_ - 1)).toInstr] (c.put (address at_ (reach at_ - 1) :: below)) := same_put (rs := [_]) rfl rfl
  have done : After c below (grown c).state [(address at_ old).toInstr] ((grown c).put (address at_ old :: below)) := by
    obtain ⟨f, g⟩ := rest c
    exact ⟨rfl, ⟨[address at_ old], [], rfl, rfl, by show (grown c).frame.code = _; rw [f]; rfl⟩, by show (grown c).frame.arity = _; rw [f], by show (grown c).frame.blocks = _; rw [f], g⟩
  unfold growth
  cases fits with
  | false =>
    refine ⟨fun ws' vs' z' o e' r => ?_, fun _ _ _ => ⟨below, vs, _, _, e, fails⟩, fun cs h => by cases h⟩
    obtain ⟨rfl, ⟨rfl, rfl⟩ | ⟨no, -⟩⟩ := only _ _ _ _ e' r
    · exact ⟨_, rfl, failed⟩
    · cases no
  | true =>
    refine ⟨fun ws' vs' z' o e' r => ⟨_, rfl, ?_⟩, fun n h no => by cases h; exact (no _ rfl).elim, fun cs h c' has => ?_⟩
    · obtain ⟨rfl, ⟨rfl, rfl⟩ | ⟨-, rfl, rfl⟩⟩ := only _ _ _ _ e' r
      · exact ⟨_, ⟨1, Nat.lt_succ_self 1, rfl⟩, failed⟩
      · exact ⟨_, ⟨0, Nat.zero_lt_succ 1, rfl⟩, done⟩
    · cases h
      obtain ⟨k, less, get⟩ := has
      have get : some (if k = 0 then (grown c).put (address at_ old :: below) else c.put (address at_ (reach at_ - 1) :: below)) = some c' := get
      cases get
      by_cases zero : k = 0
      · rw [ite_eq_left zero]; exact ⟨below, vs, _, _, e, grows rfl, done⟩
      · rw [ite_eq_right zero]; exact ⟨below, vs, _, _, e, fails, failed⟩

/-- spec 016 FR16: `memory.grow`, of a machine that has room for every size. -/
theorem right_memory_grow {x : Idx} (alone : Alone c.store) (room : P.pages = none) : Right H P.choices c (.MEMORY_GROW x) (memory P (.MEMORY_GROW x) c) := by
  have only {vs z' o} (r : Redex H P.choices c.state vs (.MEMORY_GROW x) z' o) : ∃ (at_ : AddrType) (k : Num_ at_.toNumType), vs = [.CONST at_.toNumType k] ∧
      ((z' = c.state ∧ o = [(address at_ (reach at_ - 1)).toInstr]) ∨ ∃ a m, c.memory? x = some (a, m) ∧ m.canGrow at_ (place k) ∧ z' = (c.grown a m (place k)).state ∧ o = [(address at_ (m.bytes.size / 65536)).toInstr]) := by
    cases r with
    | memory_grow_fail _ _ one i => exact ⟨_, _, rfl, .inl ⟨rfl, by rw [← minus_one_eq one i]; rfl⟩⟩
    | memory_grow_succeed g grow put _ whole size =>
      have there := mem_eq alone x
      rw [g] at there
      obtain ⟨⟨a, m⟩, e, rfl⟩ := Option.map_eq_some_iff.mp there.symm
      obtain ⟨h₁, h₂⟩ := memory?_some e
      have none_ := alone a m h₂
      refine ⟨_, _, rfl, .inr ⟨a, m, e, ?_⟩⟩
      rw [spec_size] at whole size
      have whole : m.bytes.size % 65536 = 0 := Nat.mod_eq_zero_of_dvd whole
      have size : uN.mk? _ (m.bytes.size / 65536) = some _ := size
      obtain ⟨f₁, f₂, rfl⟩ := (growmem_eq none_ whole).mp grow
      rw [with_meminst_eq, h₁] at put
      simp only [Option.bind_some, ite_eq_left (Array.getElem?_eq_some_iff.mp h₂).1, Option.some.injEq] at put
      subst put
      rw [place_cast]
      refine ⟨⟨whole, by rw [← uN.mk?_eq_some.mp size]; exact BitVec.isLt _, f₁, f₂⟩, ?_, by rw [address_of (uN.mk?_eq_some.mp size)]; rfl⟩
      rw [Config.grown, state_memory e, none_]; rfl
  have fail_ (at_ : AddrType) (k : Num_ at_.toNumType) : Redex H P.choices c.state [.CONST at_.toNumType k] (.MEMORY_GROW x) c.state [(address at_ (reach at_ - 1)).toInstr] := by
    have small : reach at_ - 1 < 2 ^ Spec.size at_.toNumType := Nat.sub_lt (reach_pos at_) (by decide)
    obtain ⟨n, rfl, _⟩ := num_cast k
    rw [address_eq]
    exact .memory_grow_fail (shared_eq alone x) (by simp) (minus_one at_) (mk_some small)
  generalize h : c.frame.vals = vals
  cases topAddr vals with
  | none_ no =>
    have step : memory P (.MEMORY_GROW x) c = none := by
      unfold memory
      rw [h]
      rcases vals with _ | ⟨v, vs⟩
      · rfl
      · have : addr? v = none := by
          cases e : addr? v with
          | none => rfl
          | some p => obtain ⟨i, rfl, _⟩ := addr?_some (show addr? v = some (p.1, p.2) from e); exact (no _ _ _ rfl).elim
        simp only [this, Option.bind_eq_bind, Option.bind_none]
    rw [step]
    refine right_none fun ws vs z' o e r => ?_
    obtain ⟨at_, k, rfl, _⟩ := only r
    rw [h] at e; exact no _ _ _ e
  | addr at_ k vs =>
    cases m : c.memory? x with
    | none =>
      have step : memory P (.MEMORY_GROW x) c = some (.step (c.put (address at_ (reach at_ - 1) :: vs))) := by
        unfold memory
        rw [h]
        simp only [addr?_addr, Option.bind_eq_bind, Option.bind_some, mem?_eq, m, Option.map_none]
      rw [step]
      refine right_one (vs := [.CONST at_.toNumType k]) (rs := [address at_ (reach at_ - 1)]) h (fail_ at_ k) (fun ws' vs' z' o e r => ?_) rfl rfl
      obtain ⟨at', k', rfl, ⟨rfl, rfl⟩ | ⟨_, _, e', _⟩⟩ := only r
      · rw [h] at e
        generalize hv : Val.CONST at_.toNumType k = v at e
        cases e
        obtain ⟨rfl, _⟩ := addr_inj hv
        exact ⟨rfl, rfl, rfl⟩
      · rw [m] at e'; cases e'
    | some p =>
      obtain ⟨a, m'⟩ := p
      have none_ := alone a m' (memory?_some m).2
      obtain ⟨fits, step, can_iff⟩ : ∃ fits : Bool, memory P (.MEMORY_GROW x) c = growth at_ (m'.bytes.size / 65536) fits c vs (fun c => c.grown a m' (place k)) ∧ (fits = true ↔ m'.canGrow at_ (place k)) := by
        refine ⟨_, by unfold memory; rw [h]; simp only [addr?_addr, Option.bind_eq_bind, Option.bind_some, mem?_eq, m, Option.map_some, (memory?_some m).2]; rfl, ?_⟩
        rw [decide_eq_true_iff, room, not_exceeds, not_exceeds]
        unfold Memory.canGrow
        simp
      rw [step]
      refine right_growth (vs := [.CONST at_.toNumType k]) h _ (fun c' => ⟨rfl, rfl⟩) (fun ws' vs' z' o e r => ?_) (fail_ at_ k) fun yes => ?_
      · obtain ⟨at', k', rfl, out⟩ := only r
        rw [h] at e
        generalize hv : Val.CONST at_.toNumType k = v at e
        cases e
        obtain ⟨rfl, same⟩ := addr_inj hv
        refine ⟨rfl, ?_⟩
        rcases out with out | ⟨a', m'', e', can, rfl, rfl⟩
        · exact .inl out
        · cases m.symm.trans e'
          rw [← same] at can ⊢
          exact .inr ⟨can_iff.mpr can, rfl, rfl⟩
      · obtain ⟨whole, size, f₁, f₂⟩ := can_iff.mp yes
        obtain ⟨n, rfl, same⟩ := num_cast k
        rw [address_eq, ← same]
        rw [← same] at f₁ f₂
        refine .memory_grow_succeed (same_memory alone m) ((growmem_eq none_ whole).mpr ⟨f₁, f₂, rfl⟩) ?_ (by decide) (by rw [spec_size]; exact Nat.dvd_of_mod_eq_zero whole) (by rw [spec_size]; exact mk_some size)
        rw [with_meminst_eq, (memory?_some m).1]
        simp only [Option.bind_some, ite_eq_left (Array.getElem?_eq_some_iff.mp (memory?_some m).2).1, Option.some.injEq]
        rw [Config.grown, state_memory m, none_]; rfl

end Wasm.Machine
