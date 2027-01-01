import Wasm.Steps.Chains

/-!
# Many places of a memory

(spec 016 FR16)
-/

namespace Wasm.Machine

open Steps Types

variable {H : Host} {P : Profile} {c : Config}

/-! ## What the operands are -/

theorem natOf_addr {at_ : AddrType} (k : Num_ at_.toNumType) : natOf at_.toNumType (.CONST at_.toNumType k) = some (place k) := by cases at_ <;> rfl

theorem natOf_some {at_ : AddrType} {v : Val} {n : Nat} (h : natOf at_.toNumType v = some n) : ∃ k : Num_ at_.toNumType, v = .CONST at_.toNumType k ∧ place k = n := by
  cases v with
  | CONST nt k =>
    cases at_ <;> cases nt
    case I32.I32 => cases h; exact ⟨k, rfl, rfl⟩
    case I64.I64 => cases h; exact ⟨k, rfl, rfl⟩
    all_goals cases h
  | _ => cases h

theorem natOf32 (k : Num_ .I32) : natOf .I32 (.CONST .I32 k) = some k.toNat := rfl

/-- An address in front of other instructions. -/
theorem instrs_addr {at_ at' : AddrType} {i : Num_ at_.toNumType} {i' : Num_ at'.toNumType} {l l' : List Instr} (e : Instr.CONST at_.toNumType i :: l = Instr.CONST at'.toNumType i' :: l') : at_ = at' ∧ place i = place i' ∧ l = l' := by
  obtain ⟨h, t⟩ := List.cons.inj e
  obtain ⟨a, b⟩ := addr_inj (Steps.toInstr_inj (v := .CONST at_.toNumType i) (w := .CONST at'.toNumType i') h)
  exact ⟨a, b, t⟩

theorem instrs_value {v w : Val} {l l' : List Instr} (e : v.toInstr :: l = w.toInstr :: l') : v = w ∧ l = l' := by
  obtain ⟨h, t⟩ := List.cons.inj e; exact ⟨Steps.toInstr_inj h, t⟩

theorem address_place {at_ : AddrType} (i : Num_ at_.toNumType) : address at_ (place i) = .CONST at_.toNumType i := by
  obtain ⟨n, rfl, e⟩ := num_cast i; exact address_of e

theorem address_instr {at_ : AddrType} {n : Nat} {i : uN (Spec.size at_.toNumType)} (h : uN.mk? (Spec.size at_.toNumType) n = some i) : (address at_ n).toInstr = .CONST at_.toNumType (cast (Num__of_AddrType_2 at_) i) := by
  rw [address_of (uN.mk?_eq_some.mp h)]; rfl

/-- The next address, as the rules for memories compute it. -/
theorem next_address {at_ : AddrType} {n : Nat} {i one next : uN (Spec.size at_.toNumType)} (h : uN.mk? (Spec.size at_.toNumType) n = some i) (h₁ : uN.mk? (Spec.size at_.toNumType) 1 = some one)
    (h₂ : uN.mk? (Spec.size at_.toNumType) (Spec.iadd_ (Spec.size at_.toNumType) i one).toNat = some next) : following at_ n = .CONST at_.toNumType (cast (Num__of_AddrType_2 at_) next) := by
  have e : next = BitVec.ofNat _ (n + 1) := by
    apply BitVec.eq_of_toNat_eq
    rw [uN.mk?_eq_some.mp h₂, Spec.iadd_, uN.mk?_eq_some.mp h, uN.mk?_eq_some.mp h₁]
  rw [following, address_eq, e]; rfl

theorem next_exists {at_ : AddrType} {n : Nat} (less : n < reach at_) : ∃ i one next, uN.mk? (Spec.size at_.toNumType) n = some i ∧ uN.mk? (Spec.size at_.toNumType) 1 = some one ∧
    uN.mk? (Spec.size at_.toNumType) (Spec.iadd_ (Spec.size at_.toNumType) i one).toNat = some next :=
  ⟨_, _, _, mk_some less, mk_some (by cases at_ <;> decide), mk_some (BitVec.isLt _)⟩

/-! ## `memory.fill` -/

/-- There is a memory, and some of these places are beyond its end. -/
def beyond (c : Config) (x : Idx) (i n : Nat) : Bool := (c.mem? x).any fun (_, size) => i + n > size

theorem beyond_iff (alone : Alone c.store) {x : Idx} {i n : Nat} : beyond c x i n = true ↔ ∃ m, Spec.mem c.state x = some m ∧ i + n > m.BYTES.length := by
  unfold beyond
  rw [mem?_eq, mem_eq alone]
  cases c.memory? x with
  | none => simp
  | some p => simp [spec_size]

/-- What the rules give for `memory.fill`. -/
def filling (c : Config) (x : Idx) {at_ : AddrType} (i : Num_ at_.toNumType) (w : Val) (k : Num_ at_.toNumType) : List Instr :=
  if beyond c x (place i) (place k) then [.TRAP]
  else if place k = 0 then []
  else valueCode [.CONST at_.toNumType i, w] ++ [store8 x, following at_ (place i), w.toInstr, (address at_ (place k - 1)).toInstr, .MEMORY_FILL x]

theorem fill_only (alone : Alone c.store) {x : Idx} {vs : List Val} {z' : State} {o : List Instr} (r : Redex H P.choices c.state vs (.MEMORY_FILL x) z' o) :
    ∃ (at_ : AddrType) (i : Num_ at_.toNumType) (w : Val) (k : Num_ at_.toNumType), vs = [.CONST at_.toNumType i, w, .CONST at_.toNumType k] ∧ z' = c.state ∧ o = filling c x i w k := by
  cases r with
  | memory_fill_oob g over =>
    refine ⟨_, _, _, _, rfl, rfl, ?_⟩
    rw [filling, ite_eq_left ((beyond_iff alone).mpr ⟨_, g, by rw [place_cast]; exact over⟩)]
  | memory_fill_zero before _ _ zero =>
    refine ⟨_, _, _, _, rfl, rfl, ?_⟩
    rw [filling, ite_eq_right fun h => ?_, ite_eq_left (by rw [place_cast]; exact zero)]
    obtain ⟨m, g, over⟩ := (beyond_iff alone).mp h
    exact before (.memory_fill_oob g (by rw [place_cast] at over; exact over))
  | memory_fill_succ h h' before shared no i₁ one next some_ less =>
    refine ⟨_, _, _, _, rfl, rfl, ?_⟩
    rw [filling, ite_eq_right fun h => ?_, ite_eq_right (by rw [place_cast]; omega), place_cast, address_instr less, next_address i₁ one next]
    · rfl
    · obtain ⟨m, g, over⟩ := (beyond_iff alone).mp h
      exact before (.memory_fill_oob g (by rw [place_cast] at over; exact over))

theorem fill_has (alone : Alone c.store) {x : Idx} {at_ : AddrType} (i : Num_ at_.toNumType) (w : Val) (k : Num_ at_.toNumType) :
    Redex H P.choices c.state [.CONST at_.toNumType i, w, .CONST at_.toNumType k] (.MEMORY_FILL x) c.state (filling c x i w k) := by
  obtain ⟨n, rfl, e⟩ := num_cast k
  unfold filling
  by_cases over : beyond c x (place i) (place (cast (Num__of_AddrType_2 at_) n)) = true
  · rw [ite_eq_left over]
    obtain ⟨m, g, over⟩ := (beyond_iff alone).mp over
    exact .memory_fill_oob g (by rw [place_cast] at over; exact over)
  · rw [ite_eq_right over]
    by_cases zero : place (cast (Num__of_AddrType_2 at_) n) = 0
    · rw [ite_eq_left zero]
      refine .memory_fill_zero (fun h => ?_) (shared_eq alone x) (by simp) (by rw [← place_cast]; exact zero)
      generalize e : (⟨c.state, [.CONST at_.toNumType i, w.toInstr, .CONST at_.toNumType (cast (Num__of_AddrType_2 at_) n), .MEMORY_FILL x]⟩ : Wasm.Config) = C at h
      cases h with
      | memory_fill_oob g over' =>
        obtain ⟨rfl, l⟩ := Wasm.Config.mk.inj e
        obtain ⟨-, p₁, l⟩ := instrs_addr l
        obtain ⟨-, l⟩ := instrs_value l
        obtain ⟨-, p₂, l⟩ := instrs_addr l
        cases l
        exact over ((beyond_iff alone).mpr ⟨_, g, by rw [p₁, p₂, place_cast]; exact over'⟩)
    · rw [ite_eq_right zero]
      obtain ⟨i₁, one, next, h₁, h₂, h₃⟩ := next_exists (place_lt i)
      have some_ : 1 ≤ n.toNat := by rw [← place_cast (at_ := at_)]; omega
      rw [place_cast, address_instr (mk_some (by have := n.isLt; omega)), next_address h₁ h₂ h₃]
      refine .memory_fill_succ _ _ (fun h => ?_) (shared_eq alone x) (by simp) h₁ h₂ h₃ some_ (mk_some (by have := n.isLt; omega))
      generalize e : (⟨c.state, [.CONST at_.toNumType i, w.toInstr, .CONST at_.toNumType (cast (Num__of_AddrType_2 at_) n), .MEMORY_FILL x]⟩ : Wasm.Config) = C at h
      cases h with
      | memory_fill_oob g over' =>
        obtain ⟨rfl, l⟩ := Wasm.Config.mk.inj e
        obtain ⟨-, p₁, l⟩ := instrs_addr l
        obtain ⟨-, l⟩ := instrs_value l
        obtain ⟨-, p₂, l⟩ := instrs_addr l
        cases l
        exact over ((beyond_iff alone).mpr ⟨_, g, by rw [p₁, p₂, place_cast]; exact over'⟩)
      | memory_fill_zero _ _ zero' =>
        obtain ⟨-, l⟩ := Wasm.Config.mk.inj e
        obtain ⟨-, -, l⟩ := instrs_addr l
        obtain ⟨-, l⟩ := instrs_value l
        obtain ⟨-, p₂, l⟩ := instrs_addr l
        exact zero (by rw [p₂, place_cast]; exact zero')

/-- An address, something and a length of the same type: what `fill` takes. -/
theorem fill_ops (vals : List Val) : (∃ (at_ : AddrType) (i : Num_ at_.toNumType) (w : Val) (k : Num_ at_.toNumType) (vs : List Val), vals = .CONST at_.toNumType k :: w :: .CONST at_.toNumType i :: vs) ∨
    ∀ (at_ : AddrType) (i : Num_ at_.toNumType) (w : Val) (k : Num_ at_.toNumType) (vs : List Val), vals ≠ .CONST at_.toNumType k :: w :: .CONST at_.toNumType i :: vs := by
  by_cases h : ∃ (at_ : AddrType) (i : Num_ at_.toNumType) (w : Val) (k : Num_ at_.toNumType) (vs : List Val), vals = .CONST at_.toNumType k :: w :: .CONST at_.toNumType i :: vs
  · exact .inl h
  · exact .inr fun at_ i w k vs e => h ⟨at_, i, w, k, vs, e⟩

theorem fillOne_eq {x : Idx} {at_ : AddrType} (i : Num_ at_.toNumType) (w : Val) (k : Num_ at_.toNumType) (vs : List Val) : fillOne c x (.CONST at_.toNumType k :: w :: .CONST at_.toNumType i :: vs) =
    if beyond c x (place i) (place k) then c.trap .memoryBounds else if place k = 0 then some (.step (c.put vs))
    else some (.step (c.go (w :: .CONST at_.toNumType i :: vs) [store8 x, following at_ (place i), w.toInstr, (address at_ (place k - 1)).toInstr, .MEMORY_FILL x])) := by
  unfold fillOne
  simp only [addr?_addr, natOf_addr, Option.bind_eq_bind, Option.bind_some]; rfl

theorem fillOne_none {x : Idx} {vals : List Val} (no : ∀ (at_ : AddrType) (i : Num_ at_.toNumType) (w : Val) (k : Num_ at_.toNumType) (vs : List Val), vals ≠ .CONST at_.toNumType k :: w :: .CONST at_.toNumType i :: vs) : fillOne c x vals = none := by
  unfold fillOne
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

/-- spec 016 FR16: one place of `memory.fill`, as the rules take it. -/
theorem right_fill_one (alone : Alone c.store) {x : Idx} : Right H P.choices c (.MEMORY_FILL x) (fillOne c x c.frame.vals) := by
  rcases fill_ops c.frame.vals with ⟨at_, i, w, k, vs, e⟩ | no
  · rw [e, fillOne_eq]
    refine right_says (vs := [.CONST at_.toNumType i, w, .CONST at_.toNumType k]) (below := vs) (o := some (filling c x i w k)) e (fun ws' vs' z' o' e' r => ?_) (fun o' h => by cases h; exact fill_has alone i w k) ?_
    · obtain ⟨at', i', w', k', rfl, rfl, rfl⟩ := fill_only alone r
      rw [e] at e'
      generalize hk : Val.CONST at_.toNumType k = vk at e'
      generalize hi : Val.CONST at_.toNumType i = vi at e'
      cases e'
      obtain ⟨rfl, p₁⟩ := addr_inj hk
      obtain ⟨-, p₂⟩ := addr_inj hi
      refine ⟨rfl, rfl, ?_⟩
      unfold filling
      rw [p₁, p₂, hi]
    · unfold filling
      split
      · exact .trap _
      · split
        · exact .go [] []
        · exact .go [.CONST at_.toNumType i, w] _
  · rw [fillOne_none no]
    refine right_none fun ws vs z' o e r => ?_
    obtain ⟨at_, i, w, k, rfl, _⟩ := fill_only alone r
    exact no at_ i w k ws e

theorem plain_fill {x : Idx} : Plain (.MEMORY_FILL x) := ⟨rfl, by simp, fun b m => by cases b <;> simp [Around.wrap]⟩
theorem plain_store {nt : NumType} {op : Option (StoreOp nt)} {x : Idx} {ao : MemArg} : Plain (.STORE nt op x ao) := ⟨rfl, by simp, fun b m => by cases b <;> simp [Around.wrap]⟩
theorem plain_load {nt : NumType} {op : Option (LoadOp nt)} {x : Idx} {ao : MemArg} : Plain (.LOAD nt op x ao) := ⟨rfl, by simp, fun b m => by cases b <;> simp [Around.wrap]⟩

/-! ## One byte -/

/-- The state with other bytes in the memory `a`. -/
def withBytes (z : State) (a : Nat) (type : MemType) (bytes : List Byte) : State := ⟨{ z.store with MEMS := z.store.MEMS.set a ⟨type, bytes⟩ }, z.frame⟩

theorem withBytes_twice (z : State) (a : Nat) (type : MemType) (one two : List Byte) : withBytes (withBytes z a type one) a type two = withBytes z a type two := by simp [withBytes, List.set_set]

theorem store_byte {x : Idx} {a : Nat} {m : Memory} (g : c.memory? x = some (a, m)) {at_ : AddrType} {i : Num_ at_.toNumType} {b : Num_ .I32} {vs : List Val} (e : c.frame.vals = .CONST .I32 b :: .CONST at_.toNumType i :: vs) (less : place i < m.bytes.size) :
    memory P (store8 x) c = some (.step ((c.put vs).withMem a fun bytes => putNat bytes (place i) 1 b.toNat)) := by
  unfold memory store8
  rw [e]
  simp only [mem?_eq, g, nat?_addr, Option.bind_eq_bind, Option.bind_some, Option.map_some]
  show (if place i + 1 > m.bytes.size then _ else _) = _
  rw [ite_eq_right (by omega)]; rfl

theorem withMem_memory {x : Idx} {a : Nat} {m : Memory} (g : c.memory? x = some (a, m)) (vs : List Val) (f : ByteArray → ByteArray) : ((c.put vs).withMem a f).memory? x = some (a, ⟨m.type, f m.bytes⟩) := by
  obtain ⟨h₁, h₂⟩ := memory?_some g
  have : ((c.put vs).withMem a f).store.mems[a]? = some ⟨m.type, f m.bytes⟩ := by
    show (c.store.mems.modify a _)[a]? = _
    rw [Array.getElem?_modify, ite_eq_left rfl, h₂]; rfl
  unfold Config.memory?
  rw [show ((c.put vs).withMem a f).frame.home.mems[x.toNat]? = some a from h₁]
  simp only [Option.bind_some, this, Option.map_some]

theorem withMem_alone (alone : Alone c.store) (a : Nat) (vs : List Val) (f : ByteArray → ByteArray) : Alone ((c.put vs).withMem a f).store := by
  intro b m h
  have h : (c.store.mems.modify a fun ⟨type, bytes⟩ => ⟨type, f bytes⟩)[b]? = some m := h
  rw [Array.getElem?_modify] at h
  split at h
  · obtain ⟨m', e, rfl⟩ := Option.map_eq_some_iff.mp h; exact alone b m' e
  · exact alone b m h

theorem state_bytes {x : Idx} {a : Nat} {m : Memory} (g : c.memory? x = some (a, m)) (vs : List Val) (f : ByteArray → ByteArray) : ((c.put vs).withMem a f).state = withBytes c.state a m.type (bytesIn (f m.bytes)) :=
  (state_withMem (c := c.put vs) g f).trans rfl

/-- What the machine's configuration is when it is through with an instruction: another state, these values, and the instructions behind. -/
structure Through (c : Config) (z : State) (vs : List Val) (is : List Instr) (D : Config) : Prop where
  state : D.state = z
  vals : D.frame.vals = vs
  code : D.frame.code = is
  arity : D.frame.arity = c.frame.arity
  blocks : D.frame.blocks = c.frame.blocks
  callers : D.callers = c.callers

theorem Through.spec {z : State} {vs : List Val} {is : List Instr} {D D' : Config} (h : Through c z vs is D) (h' : Through c z vs is D') : D.spec = D'.spec :=
  spec_eq (h.state.trans h'.state.symm) (h.vals.trans h'.vals.symm) (h.code.trans h'.code.symm) (h.arity.trans h'.arity.symm) (h.blocks.trans h'.blocks.symm) (h.callers.trans h'.callers.symm)

/-- Every address and every length is a number of its type, without what is beyond the last one. -/
theorem address_num (at_ : AddrType) (n : Nat) : ∃ k : Num_ at_.toNumType, address at_ n = .CONST at_.toNumType k ∧ place k = n % reach at_ :=
  ⟨_, address_eq at_ n, by rw [place_cast, BitVec.toNat_ofNat]; rfl⟩

theorem address_less {at_ : AddrType} {n : Nat} (less : n < reach at_) : ∃ k : Num_ at_.toNumType, address at_ n = .CONST at_.toNumType k ∧ place k = n := by
  obtain ⟨k, e, p⟩ := address_num at_ n; exact ⟨k, e, by rw [p, Nat.mod_eq_of_lt less]⟩

theorem withBytes_same {x : Idx} {a : Nat} {m : Memory} (g : c.memory? x = some (a, m)) : withBytes c.state a m.type (bytesIn m.bytes) = c.state := by
  have h : (c.store.mems.toList.map Memory.spec)[a]? = some m.spec := by rw [List.getElem?_map, Array.getElem?_toList, (memory?_some g).2]; rfl
  show (⟨{ c.store.spec with MEMS := (c.store.mems.toList.map Memory.spec).set a m.spec }, c.frame.spec⟩ : State) = ⟨c.store.spec, c.frame.spec⟩
  have same {α : Type} {l : List α} {a : Nat} {x : α} (h : l[a]? = some x) : l.set a x = l := by
    obtain ⟨less, rfl⟩ := List.getElem?_eq_some_iff.mp h; exact List.set_getElem_self less
  rw [same h]; rfl

/-- **All of `memory.fill`**: place by place, the rules come to where the machine is at once. -/
theorem fill_loop {x : Idx} {a : Nat} {at_ : AddrType} {b : Num_ .I32} {vs : List Val} {is : List Instr} : ∀ (n : Nat) (c : Config) (i : Nat) (m : Memory), Alone c.store → c.memory? x = some (a, m) → i + n ≤ m.bytes.size → i + n ≤ reach at_ → n < reach at_ →
    ∀ D, Through c (withBytes c.state a m.type (splice (bytesIn m.bytes) i (List.replicate n (UInt8.ofNat b.toNat)))) vs is D →
    Must H P.choices ((c.with_ (address at_ n :: .CONST .I32 b :: address at_ i :: vs) is).taking (.MEMORY_FILL x)) D.spec := by
  intro n
  induction n with
  | zero =>
    intro c i m alone g fits _ _ D th
    obtain ⟨k, e, p⟩ := address_num at_ 0
    obtain ⟨j, e', p'⟩ := address_num at_ i
    rw [Nat.zero_mod] at p
    refine Right.on (right_fill_one (c := c.with_ (address at_ 0 :: .CONST .I32 b :: address at_ i :: vs) is) alone) plain_fill (c' := c.with_ vs is) ?_ ?_
    · rw [e, e']
      show fillOne _ x (.CONST at_.toNumType k :: .CONST .I32 b :: .CONST at_.toNumType j :: vs) = _
      have : beyond (c.with_ (.CONST at_.toNumType k :: .CONST .I32 b :: .CONST at_.toNumType j :: vs) is) x (place j) (place k) = false := by
        rw [Bool.eq_false_iff]; intro h
        obtain ⟨m', g', over⟩ := (beyond_iff alone).mp h
        cases is_memory alone g g'
        rw [spec_size, p, p'] at over
        have := Nat.mod_le i (reach at_); omega
      rw [fillOne_eq, ite_eq_right (by rw [this]; decide), ite_eq_left p]; rfl
    · rw [List.replicate_zero, splice_nil, withBytes_same g] at th
      rw [Through.spec (c := c) (D := c.with_ vs is) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ th]; exact .here
  | succ n ih =>
    intro c i m alone g fits far less D th
    obtain ⟨k, e, p⟩ := address_less less
    obtain ⟨j, e', p'⟩ := address_less (at_ := at_) (n := i) (by omega)
    have low : place j < m.bytes.size := by rw [p']; omega
    let c₁ := (c.put vs).withMem a fun bytes => putNat bytes i 1 b.toNat
    refine Right.on (right_fill_one (c := c.with_ _ is) alone) plain_fill (c' := c.with_ (.CONST .I32 b :: .CONST at_.toNumType j :: vs) ([store8 x, following at_ i, .CONST .I32 b, (address at_ n).toInstr, .MEMORY_FILL x] ++ is)) ?_ ?_
    · rw [e, e']
      show fillOne _ x (.CONST at_.toNumType k :: .CONST .I32 b :: .CONST at_.toNumType j :: vs) = _
      have : beyond (c.with_ (.CONST at_.toNumType k :: .CONST .I32 b :: .CONST at_.toNumType j :: vs) is) x (place j) (place k) = false := by
        rw [Bool.eq_false_iff]; intro h
        obtain ⟨m', g', over⟩ := (beyond_iff alone).mp h
        cases is_memory alone g g'
        rw [spec_size, p, p'] at over; omega
      rw [fillOne_eq, ite_eq_right (by rw [this]; decide), ite_eq_right (by omega), p, p', Nat.add_sub_cancel]; rfl
    · let c₂ := c.with_ (.CONST .I32 b :: .CONST at_.toNumType j :: vs) ([following at_ i, .CONST .I32 b, (address at_ n).toInstr, .MEMORY_FILL x] ++ is)
      refine Right.on (c := c₂) (right_store_any alone) plain_store (store_byte (P := P) (c := c₂) g rfl low) ?_
      have next : (((c.with_ (.CONST .I32 b :: .CONST at_.toNumType j :: vs) ([following at_ i, .CONST .I32 b, (address at_ n).toInstr, .MEMORY_FILL x] ++ is)).put vs).withMem a fun bytes => putNat bytes (place j) 1 b.toNat).spec =
          (c₁.with_ (address at_ n :: .CONST .I32 b :: address at_ (i + 1) :: vs) is).taking (.MEMORY_FILL x) := by
        rw [p']
        show (c₁.with_ vs ((address at_ (i + 1)).toInstr :: (Val.CONST .I32 b).toInstr :: (address at_ n).toInstr :: .MEMORY_FILL x :: is)).spec = _
        rw [value_next, value_next, value_next, instr_next]
      rw [next]
      have g₁ : c₁.memory? x = some (a, ⟨m.type, putNat m.bytes i 1 b.toNat⟩) := withMem_memory g vs _
      refine ih c₁ (i + 1) _ (withMem_alone alone a vs _) g₁ (by rw [size_putNat]; omega) (by omega) (by omega) D ?_
      have same : withBytes c₁.state a m.type (splice (bytesIn (putNat m.bytes i 1 b.toNat)) (i + 1) (List.replicate n (UInt8.ofNat b.toNat))) = withBytes c.state a m.type (splice (bytesIn m.bytes) i (List.replicate (n + 1) (UInt8.ofNat b.toNat))) := by
        rw [state_bytes g, withBytes_twice, bytes_put _ _ _ (by omega)]
        have := splice_splice (bytesIn m.bytes) [UInt8.ofNat b.toNat] (List.replicate n (UInt8.ofNat b.toNat)) (i := i) (by rw [List.length_replicate, length_bytesIn, List.length_singleton]; omega)
        rw [List.length_singleton] at this
        rw [this]; rfl
      exact ⟨th.state.trans same.symm, th.vals, th.code, th.arity, th.blocks, th.callers⟩

/-- An address that is in front of what the function goes on with. -/
theorem taking_eq {c : Config} {i : Instr} {vals : List Val} (e : c.frame.vals = vals) : c.taking i = (c.with_ vals c.frame.code).taking i := by subst e; rfl

/-- spec 016 FR16: `memory.fill`. -/
theorem does_memory_fill (alone : Alone c.store) {x : Idx} : Does H P.choices (c.taking (.MEMORY_FILL x)) (memory P (.MEMORY_FILL x) c) := by
  have step : memory P (.MEMORY_FILL x) c = match fillAll c x c.frame.vals with
      | some (a, i, b, n, vs) => some (.step ((c.put vs).withMem a fun bytes => n.fold (init := bytes) fun k _ bytes => putByte bytes (i + k) b))
      | none => fillOne c x c.frame.vals := by unfold memory; cases c.frame.vals <;> rfl
  rw [step]
  cases all : fillAll c x c.frame.vals with
  | none => exact (right_fill_one alone).does plain_fill
  | some p =>
    obtain ⟨a, i, b, n, vs⟩ := p
    obtain ⟨at_, k, b', j, m, e, g, rfl, rfl, rfl, fits, far⟩ : ∃ (at_ : AddrType) (k : Num_ at_.toNumType) (b' : Num_ .I32) (j : Num_ at_.toNumType) (m : Memory), c.frame.vals = .CONST at_.toNumType k :: .CONST .I32 b' :: .CONST at_.toNumType j :: vs ∧
        c.memory? x = some (a, m) ∧ b = UInt8.ofNat b'.toNat ∧ place j = i ∧ place k = n ∧ i + n ≤ m.bytes.size ∧ i + n ≤ reach at_ := by
      unfold fillAll at all
      split at all
      · next v₁ b' v₂ vs' e =>
        rw [mem?_eq] at all
        cases g : c.memory? x with
        | none => rw [g] at all; cases all
        | some p =>
          obtain ⟨a', m⟩ := p
          rw [g] at all
          cases h : addr? v₂ with
          | none => rw [h] at all; cases all
          | some q =>
            obtain ⟨at_, j'⟩ := q
            obtain ⟨j, rfl, pj⟩ := addr?_some h
            rw [h] at all
            cases h' : natOf at_.toNumType v₁ with
            | none => simp only [h', Option.map_some, Option.bind_eq_bind, Option.bind_some, Option.bind_none] at all; cases all
            | some n' =>
              obtain ⟨k, rfl, pk⟩ := natOf_some h'
              simp only [h', Option.map_some, Option.bind_eq_bind, Option.bind_some] at all
              split at all
              · next ok => cases all; exact ⟨at_, k, b', j, m, e, rfl, rfl, pj, pk, ok⟩
              · cases all
      · cases all
    refine does_all rfl ?_ ⟨rfl, rfl, rfl, rfl⟩
    rw [taking_eq e, ← address_place k, ← address_place j]
    refine fill_loop (place k) c (place j) m alone g fits far (place_lt k) _ ⟨?_, rfl, rfl, rfl, rfl, rfl⟩
    rw [state_bytes g, bytes_fold _ _ _ _ fits]

/-! ## `memory.copy` -/

theorem outside_iff (alone : Alone c.store) {x_1 x_2 : Idx} {i_1 i_2 n : Nat} : outside (c.mem? x_1) (c.mem? x_2) i_1 i_2 n = true ↔
    ∃ m_1 m_2, Spec.mem c.state x_1 = some m_1 ∧ Spec.mem c.state x_2 = some m_2 ∧ (i_1 + n > m_1.BYTES.length ∨ i_2 + n > m_2.BYTES.length) := by
  rw [mem?_eq, mem?_eq, mem_eq alone, mem_eq alone]
  cases c.memory? x_1 with
  | none => simp [outside]
  | some p => cases c.memory? x_2 with
    | none => simp [outside]
    | some q => simp [outside, spec_size]

/-- What the rules give for `memory.copy`, if they give something. -/
def copying (c : Config) (x_1 x_2 : Idx) {at_1 at_2 at' : AddrType} (i_1 : Num_ at_1.toNumType) (i_2 : Num_ at_2.toNumType) (k : Num_ at'.toNumType) : Option (List Instr) :=
  if outside (c.mem? x_1) (c.mem? x_2) (place i_1) (place i_2) (place k) then some [.TRAP]
  else if place k = 0 then some []
  else if place i_1 ≤ place i_2 then
    some (valueCode [.CONST at_1.toNumType i_1, .CONST at_2.toNumType i_2] ++ [load8 x_2, store8 x_1, following at_1 (place i_1), following at_2 (place i_2), (address at' (place k - 1)).toInstr, .MEMORY_COPY x_1 x_2])
  else if place i_1 + place k ≤ reach at_1 ∧ place i_2 + place k ≤ reach at_2 then
    some (valueCode [address at_1 (place i_1 + place k - 1), address at_2 (place i_2 + place k - 1)] ++ [load8 x_2, store8 x_1, .CONST at_1.toNumType i_1, .CONST at_2.toNumType i_2, (address at' (place k - 1)).toInstr, .MEMORY_COPY x_1 x_2])
  else none

theorem mk_less {at_ : AddrType} {n : Nat} {i : uN (Spec.size at_.toNumType)} (h : uN.mk? (Spec.size at_.toNumType) n = some i) : n < reach at_ := by rw [← uN.mk?_eq_some.mp h]; exact i.isLt

theorem uncast {at_ : AddrType} (i : Num_ at_.toNumType) : (cast (Num__of_AddrType at_) i).toNat = place i := rfl

/-- Something that is no value, no address and not the instruction itself is in neither of two equal lists of instructions. -/
theorem copy_lists {z z' : State} {at_1 at_2 at' at_1' at_2' at'' : AddrType} {i_1 : Num_ at_1.toNumType} {i_2 : Num_ at_2.toNumType} {n : Num_ at'.toNumType} {j_1 : Num_ at_1'.toNumType} {j_2 : Num_ at_2'.toNumType} {n' : Num_ at''.toNumType} {i j : Instr}
    (e : (⟨z, [.CONST at_1.toNumType i_1, .CONST at_2.toNumType i_2, .CONST at'.toNumType n, i]⟩ : Wasm.Config) = ⟨z', [.CONST at_1'.toNumType j_1, .CONST at_2'.toNumType j_2, .CONST at''.toNumType n', j]⟩) :
    z = z' ∧ place i_1 = place j_1 ∧ place i_2 = place j_2 ∧ place n = place n' ∧ i = j := by
  obtain ⟨rfl, l⟩ := Wasm.Config.mk.inj e
  obtain ⟨-, p₁, l⟩ := instrs_addr l
  obtain ⟨-, p₂, l⟩ := instrs_addr l
  obtain ⟨-, p₃, l⟩ := instrs_addr l
  exact ⟨rfl, p₁, p₂, p₃, (List.cons.inj l).1⟩

theorem copy_only (alone : Alone c.store) {x_1 x_2 : Idx} {vs : List Val} {z' : State} {o : List Instr} (r : Redex H P.choices c.state vs (.MEMORY_COPY x_1 x_2) z' o) :
    ∃ (at_1 at_2 at' : AddrType) (i_1 : Num_ at_1.toNumType) (i_2 : Num_ at_2.toNumType) (k : Num_ at'.toNumType), vs = [.CONST at_1.toNumType i_1, .CONST at_2.toNumType i_2, .CONST at'.toNumType k] ∧ z' = c.state ∧ copying c x_1 x_2 i_1 i_2 k = some o := by
  cases r with
  | memory_copy_oob g g' over =>
    refine ⟨_, _, _, _, _, _, rfl, rfl, ?_⟩
    rw [copying, ite_eq_left ((outside_iff alone).mpr ⟨_, _, g, g', by rw [place_cast]; exact over⟩)]
  | memory_copy_zero before s no s' no' zero =>
    refine ⟨_, _, _, _, _, _, rfl, rfl, ?_⟩
    rw [copying, ite_eq_right fun h => ?_, ite_eq_left (by rw [place_cast]; exact zero)]
    obtain ⟨_, _, g, g', over⟩ := (outside_iff alone).mp h
    exact before (.memory_copy_oob g g' (by rw [place_cast] at over; exact over))
  | memory_copy_le h h₁ h₂ before s no s' no' le a b c' a' b' c'' some_ less =>
    refine ⟨_, _, _, _, _, _, rfl, rfl, ?_⟩
    rw [copying, ite_eq_right fun h => ?_, ite_eq_right (by rw [place_cast]; omega), ite_eq_left le, place_cast, address_instr less, next_address a b c', next_address a' b' c'']
    · rfl
    · obtain ⟨_, _, g, g', over⟩ := (outside_iff alone).mp h
      exact before (.memory_copy_oob g g' (by rw [place_cast] at over; exact over))
  | memory_copy_gt h h₁ h₂ before s no s' no' p a p' b some_ less =>
    refine ⟨_, _, _, _, _, _, rfl, rfl, ?_⟩
    rename_i at_1 i_1 at_2 i_2 at' n _ _ c₁ c₂ c₃
    have lower : ¬ place i_1 ≤ place i_2 := fun le => before (.memory_copy_le s no s' no' le)
    rw [uncast] at a b
    have la := mk_less a
    have lb := mk_less b
    rw [copying, ite_eq_right fun h => ?_, ite_eq_right (by rw [place_cast]; omega), ite_eq_right lower, ite_eq_left (by rw [place_cast]; omega), place_cast, address_instr less]
    · show some [(address at_1 _).toInstr, (address at_2 _).toInstr, _, _, _, _, _, _] = _
      rw [address_instr a, address_instr b]; rfl
    · obtain ⟨_, _, g, g', over⟩ := (outside_iff alone).mp h
      exact before (.memory_copy_oob g g' (by rw [place_cast] at over; exact over))

/-- The next address always is one, also behind the last one. -/
theorem copy_has (alone : Alone c.store) {x_1 x_2 : Idx} {at_1 at_2 at' : AddrType} (i_1 : Num_ at_1.toNumType) (i_2 : Num_ at_2.toNumType) (k : Num_ at'.toNumType) {o : List Instr} (h : copying c x_1 x_2 i_1 i_2 k = some o) :
    Redex H P.choices c.state [.CONST at_1.toNumType i_1, .CONST at_2.toNumType i_2, .CONST at'.toNumType k] (.MEMORY_COPY x_1 x_2) c.state o := by
  obtain ⟨n, rfl, e⟩ := num_cast k
  have shared := shared_eq alone
  unfold copying at h
  rw [← e] at h
  by_cases over : outside (c.mem? x_1) (c.mem? x_2) (place i_1) (place i_2) n.toNat = true
  · rw [ite_eq_left over] at h
    obtain ⟨_, _, g, g', over⟩ := (outside_iff alone).mp over
    cases h; exact .memory_copy_oob g g' over
  · rw [ite_eq_right over] at h
    have in_ {z : State} {m m' : MemInst} {at_1' at_2' at'' : AddrType} {j_1 : Num_ at_1'.toNumType} {j_2 : Num_ at_2'.toNumType} {n' : uN (Spec.size at''.toNumType)} {y_1 y_2 : Idx}
        (e : (⟨c.state, [.CONST at_1.toNumType i_1, .CONST at_2.toNumType i_2, .CONST at'.toNumType (cast (Num__of_AddrType_2 at') n), .MEMORY_COPY x_1 x_2]⟩ : Wasm.Config) =
          ⟨z, [.CONST at_1'.toNumType j_1, .CONST at_2'.toNumType j_2, .CONST at''.toNumType (cast (Num__of_AddrType_2 at'') n'), .MEMORY_COPY y_1 y_2]⟩)
        (g : Spec.mem z y_1 = some m) (g' : Spec.mem z y_2 = some m') (beyond : (cast (Num__of_AddrType at_1') j_1).toNat + n'.toNat > m.BYTES.length ∨ (cast (Num__of_AddrType at_2') j_2).toNat + n'.toNat > m'.BYTES.length) : False := by
      obtain ⟨rfl, p₁, p₂, p₃, e⟩ := copy_lists e
      cases e
      rw [place_cast, place_cast] at p₃
      refine over ((outside_iff alone).mpr ⟨_, _, g, g', ?_⟩)
      rw [p₁, p₂, p₃]; exact beyond
    by_cases zero : n.toNat = 0
    · rw [ite_eq_left zero] at h
      cases h
      refine .memory_copy_zero (fun h => ?_) (shared x_1) (by simp) (shared x_2) (by simp) zero
      generalize e : (⟨c.state, [.CONST at_1.toNumType i_1, .CONST at_2.toNumType i_2, .CONST at'.toNumType (cast (Num__of_AddrType_2 at') n), .MEMORY_COPY x_1 x_2]⟩ : Wasm.Config) = C at h
      cases h with | memory_copy_oob g g' over' => exact in_ e g g' over'
    · rw [ite_eq_right zero] at h
      have less := mk_some (N := Spec.size at'.toNumType) (n := n.toNat - 1) (by have := n.isLt; omega)
      have not_zero {at_1' at_2' at'' : AddrType} {j_1 : Num_ at_1'.toNumType} {j_2 : Num_ at_2'.toNumType} {n' : uN (Spec.size at''.toNumType)} {y_1 y_2 : Idx} {z : State}
          (e : (⟨c.state, [.CONST at_1.toNumType i_1, .CONST at_2.toNumType i_2, .CONST at'.toNumType (cast (Num__of_AddrType_2 at') n), .MEMORY_COPY x_1 x_2]⟩ : Wasm.Config) =
            ⟨z, [.CONST at_1'.toNumType j_1, .CONST at_2'.toNumType j_2, .CONST at''.toNumType (cast (Num__of_AddrType_2 at'') n'), .MEMORY_COPY y_1 y_2]⟩) (zero' : n'.toNat = 0) : False := by
        obtain ⟨-, -, -, p₃, -⟩ := copy_lists e
        rw [place_cast, place_cast] at p₃; omega
      by_cases le : place i_1 ≤ place i_2
      · rw [ite_eq_left le] at h
        cases h
        obtain ⟨i₁, one, next, h₁, h₂, h₃⟩ := next_exists (place_lt i_1)
        obtain ⟨i₁', one', next', h₁', h₂', h₃'⟩ := next_exists (place_lt i_2)
        rw [address_instr less, next_address h₁ h₂ h₃, next_address h₁' h₂' h₃']
        refine .memory_copy_le _ _ _ (fun h => ?_) (shared x_1) (by simp) (shared x_2) (by simp) le h₁ h₂ h₃ h₁' h₂' h₃' (by omega) less
        generalize e : (⟨c.state, [.CONST at_1.toNumType i_1, .CONST at_2.toNumType i_2, .CONST at'.toNumType (cast (Num__of_AddrType_2 at') n), .MEMORY_COPY x_1 x_2]⟩ : Wasm.Config) = C at h
        cases h with
        | memory_copy_oob g g' over' => exact in_ e g g' over'
        | memory_copy_zero _ _ _ _ zero' => exact not_zero e zero'
      · rw [ite_eq_right le] at h
        split at h
        · next far =>
          cases h
          have a := mk_some (N := Spec.size at_1.toNumType) (n := place i_1 + n.toNat - 1) (by have := far.1; unfold reach at this; omega)
          have b := mk_some (N := Spec.size at_2.toNumType) (n := place i_2 + n.toNat - 1) (by have := far.2; unfold reach at this; omega)
          show Redex H P.choices c.state _ _ _ [(address at_1 _).toInstr, (address at_2 _).toInstr, _, _, _, _, _, _]
          rw [address_instr less, address_instr a, address_instr b]
          refine .memory_copy_gt _ _ _ (fun h => ?_) (shared x_1) (by simp) (shared x_2) (by simp) (by rw [uncast]; omega) a (by rw [uncast]; omega) b (by omega) less
          generalize e : (⟨c.state, [.CONST at_1.toNumType i_1, .CONST at_2.toNumType i_2, .CONST at'.toNumType (cast (Num__of_AddrType_2 at') n), .MEMORY_COPY x_1 x_2]⟩ : Wasm.Config) = C at h
          cases h with
          | memory_copy_oob g g' over' => exact in_ e g g' over'
          | memory_copy_zero _ _ _ _ zero' => exact not_zero e zero'
          | memory_copy_le _ _ _ _ le' =>
            obtain ⟨-, p₁, p₂, -, -⟩ := copy_lists e
            rw [uncast, uncast] at le'; omega
        · cases h

/-- The bytes of a memory from `i` on, `n` of them. -/
def part (b : ByteArray) (i n : Nat) : List Byte := ((bytesIn b).drop i).take n

theorem length_part {b : ByteArray} {i n : Nat} (h : i + n ≤ b.size) : (part b i n).length = n := by rw [part, List.length_take, List.length_drop, length_bytesIn]; omega

theorem byte_there {b : ByteArray} {i : Nat} (less : i < b.size) : (bytesIn b)[i]? = some (UInt8.ofNat (natAt b i 1)) := by
  have e : natAt b i 1 = b[i]!.toNat := by simp [natAt]
  rw [e, UInt8.ofNat_toNat]
  show b.data.toList[i]? = _
  have size : i < b.data.size := less
  rw [Array.getElem?_toList, Array.getElem?_eq_getElem size]
  congr 1
  show _ = b[i]!
  rw [getElem!_pos b i less]; rfl

theorem load_byte {x : Idx} {a : Nat} {m : Memory} (g : c.memory? x = some (a, m)) {at_ : AddrType} {i : Num_ at_.toNumType} {vs : List Val} (e : c.frame.vals = .CONST at_.toNumType i :: vs) (less : place i < m.bytes.size) :
    ∃ b : Num_ .I32, memory P (load8 x) c = some (.step (c.put (.CONST .I32 b :: vs))) ∧ (bytesIn m.bytes)[place i]? = some (UInt8.ofNat b.toNat) := by
  refine ⟨BitVec.ofNat 32 (natAt m.bytes (place i) 1), ?_, ?_⟩
  · unfold memory load8
    rw [e]
    simp only [mem?_eq, g, nat?_addr, Option.bind_eq_bind, Option.bind_some, Option.map_some, (memory?_some g).2]
    show (if place i + 1 > m.bytes.size then _ else _) = _
    rw [ite_eq_right (by omega)]; rfl
  · rw [byte_there less]
    have small : natAt m.bytes (place i) 1 < 256 := by simpa using natAt_lt (b := m.bytes) (i := place i) (n := 1) (by omega)
    have e : (BitVec.ofNat 32 (natAt m.bytes (place i) 1)).toNat = natAt m.bytes (place i) 1 := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact congrArg (fun n => some (UInt8.ofNat n)) e.symm

theorem withMem_other {x : Idx} {a a' : Nat} {m : Memory} (g : c.memory? x = some (a, m)) (other : a' ≠ a) (vs : List Val) (f : ByteArray → ByteArray) : ((c.put vs).withMem a' f).memory? x = some (a, m) := by
  obtain ⟨h₁, h₂⟩ := memory?_some g
  have : ((c.put vs).withMem a' f).store.mems[a]? = some m := by
    show (c.store.mems.modify a' _)[a]? = _
    rw [Array.getElem?_modify, ite_eq_right other, h₂]
  unfold Config.memory?
  rw [show ((c.put vs).withMem a' f).frame.home.mems[x.toNat]? = some a from h₁]
  simp only [Option.bind_some, this, Option.map_some]

/-- After a byte of one memory was written, another part of a memory is as it was, also if it is the same memory. -/
theorem other_part {x_1 x_2 : Idx} {a_1 a_2 : Nat} {m_1 m_2 : Memory} (g₁ : c.memory? x_1 = some (a_1, m_1)) (g₂ : c.memory? x_2 = some (a_2, m_2)) {j : Nat} (less : j < m_1.bytes.size) (b : Nat) (vs : List Val) :
    ∃ m', ((c.put vs).withMem a_1 fun bytes => putNat bytes j 1 b).memory? x_2 = some (a_2, m') ∧ m'.bytes.size = m_2.bytes.size ∧ ∀ i n, j + 1 ≤ i ∨ i + n ≤ j → part m'.bytes i n = part m_2.bytes i n := by
  by_cases same : a_1 = a_2
  · subst same
    have e : m_1 = m_2 := Option.some.inj ((memory?_some g₁).2.symm.trans (memory?_some g₂).2)
    subst e
    refine ⟨_, withMem_memory g₂ vs _, size_putNat, fun i n apart => ?_⟩
    simp only [part]
    rw [bytes_put _ _ _ less]
    exact part_splice (one := [_]) (by rw [length_bytesIn]; exact less) apart
  · exact ⟨m_2, withMem_other g₂ same vs _, rfl, fun _ _ _ => rfl⟩

theorem plain_copy {x_1 x_2 : Idx} : Plain (.MEMORY_COPY x_1 x_2) := ⟨rfl, by simp, fun b m => by cases b <;> simp [Around.wrap]⟩

/-- One byte from one place to another, and what stands behind. -/
theorem copy_byte {c : Config} {x_1 x_2 : Idx} {a_1 a_2 : Nat} {m_1 m_2 : Memory} (alone : Alone c.store) (g₁ : c.memory? x_1 = some (a_1, m_1)) (g₂ : c.memory? x_2 = some (a_2, m_2)) {at_1 at_2 : AddrType} {j_1 : Num_ at_1.toNumType} {j_2 : Num_ at_2.toNumType}
    (less₁ : place j_1 < m_1.bytes.size) (less₂ : place j_2 < m_2.bytes.size) (w₁ w₂ w₃ : Val) (i : Instr) (vs : List Val) (is : List Instr) {D : Wasm.Config} :
    ∃ b : Num_ .I32, (bytesIn m_2.bytes)[place j_2]? = some (UInt8.ofNat b.toNat) ∧
      (Must H P.choices ((((c.put vs).withMem a_1 fun bytes => putNat bytes (place j_1) 1 b.toNat).with_ (w₃ :: w₂ :: w₁ :: vs) is).taking i) D →
        Must H P.choices (c.with_ (.CONST at_2.toNumType j_2 :: .CONST at_1.toNumType j_1 :: vs) ([load8 x_2, store8 x_1, w₁.toInstr, w₂.toInstr, w₃.toInstr, i] ++ is)).spec D) := by
  let c₁ := c.with_ (.CONST at_2.toNumType j_2 :: .CONST at_1.toNumType j_1 :: vs) ([store8 x_1, w₁.toInstr, w₂.toInstr, w₃.toInstr, i] ++ is)
  obtain ⟨b, load, byte⟩ := load_byte (P := P) (c := c₁) (x := x_2) g₂ rfl less₂
  refine ⟨b, byte, fun rest => ?_⟩
  refine Right.on (c := c₁) (right_load_any alone) plain_load load ?_
  let c₂ := c.with_ (.CONST .I32 b :: .CONST at_1.toNumType j_1 :: vs) ([w₁.toInstr, w₂.toInstr, w₃.toInstr, i] ++ is)
  refine Right.on (c := c₂) (right_store_any alone) plain_store (store_byte (P := P) (c := c₂) g₁ rfl less₁) ?_
  have next : ((c₂.put vs).withMem a_1 fun bytes => putNat bytes (place j_1) 1 b.toNat).spec = (((c.put vs).withMem a_1 fun bytes => putNat bytes (place j_1) 1 b.toNat).with_ (w₃ :: w₂ :: w₁ :: vs) is).taking i := by
    show ((((c.put vs).withMem a_1 fun bytes => putNat bytes (place j_1) 1 b.toNat)).with_ vs (w₁.toInstr :: w₂.toInstr :: w₃.toInstr :: i :: is)).spec = _
    rw [value_next, value_next, value_next, instr_next]
  rw [next]; exact rest

theorem copy_ops (vals : List Val) : (∃ (at_1 at_2 at' : AddrType) (i_1 : Num_ at_1.toNumType) (i_2 : Num_ at_2.toNumType) (k : Num_ at'.toNumType) (vs : List Val), vals = .CONST at'.toNumType k :: .CONST at_2.toNumType i_2 :: .CONST at_1.toNumType i_1 :: vs) ∨
    ∀ (at_1 at_2 at' : AddrType) (i_1 : Num_ at_1.toNumType) (i_2 : Num_ at_2.toNumType) (k : Num_ at'.toNumType) (vs : List Val), vals ≠ .CONST at'.toNumType k :: .CONST at_2.toNumType i_2 :: .CONST at_1.toNumType i_1 :: vs := by
  by_cases h : ∃ (at_1 at_2 at' : AddrType) (i_1 : Num_ at_1.toNumType) (i_2 : Num_ at_2.toNumType) (k : Num_ at'.toNumType) (vs : List Val), vals = .CONST at'.toNumType k :: .CONST at_2.toNumType i_2 :: .CONST at_1.toNumType i_1 :: vs
  · exact .inl h
  · exact .inr fun at_1 at_2 at' i_1 i_2 k vs e => h ⟨at_1, at_2, at', i_1, i_2, k, vs, e⟩

theorem copyOne_eq {x_1 x_2 : Idx} {at_1 at_2 at' : AddrType} (i_1 : Num_ at_1.toNumType) (i_2 : Num_ at_2.toNumType) (k : Num_ at'.toNumType) (vs : List Val) :
    copyOne c x_1 x_2 (.CONST at'.toNumType k :: .CONST at_2.toNumType i_2 :: .CONST at_1.toNumType i_1 :: vs) =
    if outside (c.mem? x_1) (c.mem? x_2) (place i_1) (place i_2) (place k) then c.trap .memoryBounds
    else if place k = 0 then some (.step (c.put vs))
    else if place i_1 ≤ place i_2 then
      some (.step (c.go (.CONST at_2.toNumType i_2 :: .CONST at_1.toNumType i_1 :: vs) [load8 x_2, store8 x_1, following at_1 (place i_1), following at_2 (place i_2), (address at' (place k - 1)).toInstr, .MEMORY_COPY x_1 x_2]))
    else if place i_1 + place k ≤ reach at_1 ∧ place i_2 + place k ≤ reach at_2 then
      some (.step (c.go (address at_2 (place i_2 + place k - 1) :: address at_1 (place i_1 + place k - 1) :: vs)
        [load8 x_2, store8 x_1, .CONST at_1.toNumType i_1, .CONST at_2.toNumType i_2, (address at' (place k - 1)).toInstr, .MEMORY_COPY x_1 x_2]))
    else none := by
  unfold copyOne
  simp only [addr?_addr, Option.bind_eq_bind, Option.bind_some]; rfl

theorem copyOne_none {x_1 x_2 : Idx} {vals : List Val} (no : ∀ (at_1 at_2 at' : AddrType) (i_1 : Num_ at_1.toNumType) (i_2 : Num_ at_2.toNumType) (k : Num_ at'.toNumType) (vs : List Val), vals ≠ .CONST at'.toNumType k :: .CONST at_2.toNumType i_2 :: .CONST at_1.toNumType i_1 :: vs) :
    copyOne c x_1 x_2 vals = none := by
  unfold copyOne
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

/-- spec 016 FR16: one place of `memory.copy`, as the rules take it. -/
theorem right_copy_one (alone : Alone c.store) {x_1 x_2 : Idx} : Right H P.choices c (.MEMORY_COPY x_1 x_2) (copyOne c x_1 x_2 c.frame.vals) := by
  rcases copy_ops c.frame.vals with ⟨at_1, at_2, at', i_1, i_2, k, vs, e⟩ | no
  · rw [e, copyOne_eq]
    refine right_says (vs := [.CONST at_1.toNumType i_1, .CONST at_2.toNumType i_2, .CONST at'.toNumType k]) (below := vs) (o := copying c x_1 x_2 i_1 i_2 k) e (fun ws' vs' z' o' e' r => ?_) (fun o' h => copy_has alone i_1 i_2 k h) ?_
    · obtain ⟨_, _, _, j_1, j_2, k', rfl, rfl, h⟩ := copy_only alone r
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
      unfold copying
      rw [pk, p₁, p₂, h₁, h₂, i₁, i₂]
    · unfold copying
      split
      · exact .trap _
      · split
        · exact .go [] []
        · split
          · exact .go [.CONST at_1.toNumType i_1, .CONST at_2.toNumType i_2] _
          · split
            · exact .go [address at_1 _, address at_2 _] _
            · exact .none_
  · rw [copyOne_none no]
    refine right_none fun ws vs z' o e r => ?_
    obtain ⟨at_1, at_2, at', i_1, i_2, k, rfl, _⟩ := copy_only alone r
    exact no at_1 at_2 at' i_1 i_2 k ws e

theorem not_outside {x_1 x_2 : Idx} {a_1 a_2 : Nat} {m_1 m_2 : Memory} (g₁ : c.memory? x_1 = some (a_1, m_1)) (g₂ : c.memory? x_2 = some (a_2, m_2)) (vs : List Val) (is : List Instr) {i_1 i_2 n : Nat} (h₁ : i_1 + n ≤ m_1.bytes.size) (h₂ : i_2 + n ≤ m_2.bytes.size) :
    ¬ outside ((c.with_ vs is).mem? x_1) ((c.with_ vs is).mem? x_2) i_1 i_2 n = true := by
  show ¬ outside (c.mem? x_1) (c.mem? x_2) i_1 i_2 n = true
  rw [mem?_eq, mem?_eq, g₁, g₂]; simp [outside]; omega

/-- No place is left: nothing happens any more. -/
theorem copy_end {x_1 x_2 : Idx} {a_1 a_2 : Nat} {m_1 m_2 : Memory} {at_1 at_2 at' : AddrType} {vs : List Val} {is : List Instr} {c : Config} {i_1 i_2 : Nat} (alone : Alone c.store) (g₁ : c.memory? x_1 = some (a_1, m_1)) (g₂ : c.memory? x_2 = some (a_2, m_2))
    (fits₁ : i_1 ≤ m_1.bytes.size) (fits₂ : i_2 ≤ m_2.bytes.size) {D : Config} (th : Through c (withBytes c.state a_1 m_1.type (bytesIn m_1.bytes)) vs is D) :
    Must H P.choices ((c.with_ (address at' 0 :: address at_2 i_2 :: address at_1 i_1 :: vs) is).taking (.MEMORY_COPY x_1 x_2)) D.spec := by
  obtain ⟨k, e, p⟩ := address_less (at_ := at') (n := 0) (reach_pos at')
  obtain ⟨j_1, e₁, p₁⟩ := address_num at_1 i_1
  obtain ⟨j_2, e₂, p₂⟩ := address_num at_2 i_2
  refine Right.on (right_copy_one (c := c.with_ (address at' 0 :: address at_2 i_2 :: address at_1 i_1 :: vs) is) alone) plain_copy (c' := c.with_ vs is) ?_ ?_
  · rw [e, e₁, e₂]
    show copyOne _ x_1 x_2 (.CONST at'.toNumType k :: .CONST at_2.toNumType j_2 :: .CONST at_1.toNumType j_1 :: vs) = _
    have := Nat.mod_le i_1 (reach at_1)
    have := Nat.mod_le i_2 (reach at_2)
    rw [copyOne_eq, ite_eq_right (not_outside g₁ g₂ _ _ (by omega) (by omega)), ite_eq_left p]; rfl
  · rw [withBytes_same g₁] at th
    rw [Through.spec (c := c) (D := c.with_ vs is) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ th]; exact .here

/-- **All of `memory.copy` from the front**: a byte that is still to be read isn't written before. -/
theorem copy_up {x_1 x_2 : Idx} {a_1 a_2 : Nat} {at_1 at_2 at' : AddrType} {vs : List Val} {is : List Instr} : ∀ (n : Nat) (c : Config) (i_1 i_2 : Nat) (m_1 m_2 : Memory), Alone c.store → c.memory? x_1 = some (a_1, m_1) → c.memory? x_2 = some (a_2, m_2) →
    i_1 ≤ i_2 → i_1 + n ≤ m_1.bytes.size → i_2 + n ≤ m_2.bytes.size → i_1 + n ≤ reach at_1 → i_2 + n ≤ reach at_2 → n < reach at' →
    ∀ D, Through c (withBytes c.state a_1 m_1.type (splice (bytesIn m_1.bytes) i_1 (part m_2.bytes i_2 n))) vs is D →
    Must H P.choices ((c.with_ (address at' n :: address at_2 i_2 :: address at_1 i_1 :: vs) is).taking (.MEMORY_COPY x_1 x_2)) D.spec := by
  intro n
  induction n with
  | zero =>
    intro c i_1 i_2 m_1 m_2 alone g₁ g₂ _ fits₁ fits₂ _ _ _ D th
    rw [show part m_2.bytes i_2 0 = [] by simp [part], splice_nil] at th
    exact copy_end alone g₁ g₂ fits₁ fits₂ th
  | succ n ih =>
    intro c i_1 i_2 m_1 m_2 alone g₁ g₂ le fits₁ fits₂ far₁ far₂ less D th
    obtain ⟨k, e, p⟩ := address_less less
    obtain ⟨j_1, e₁, p₁⟩ := address_less (at_ := at_1) (n := i_1) (by omega)
    obtain ⟨j_2, e₂, p₂⟩ := address_less (at_ := at_2) (n := i_2) (by omega)
    refine Right.on (right_copy_one (c := c.with_ (address at' (n + 1) :: address at_2 i_2 :: address at_1 i_1 :: vs) is) alone) plain_copy
      (c' := c.with_ (.CONST at_2.toNumType j_2 :: .CONST at_1.toNumType j_1 :: vs) ([load8 x_2, store8 x_1, following at_1 i_1, following at_2 i_2, (address at' n).toInstr, .MEMORY_COPY x_1 x_2] ++ is)) ?_ ?_
    · rw [e, e₁, e₂]
      show copyOne _ x_1 x_2 (.CONST at'.toNumType k :: .CONST at_2.toNumType j_2 :: .CONST at_1.toNumType j_1 :: vs) = _
      rw [copyOne_eq, ite_eq_right (not_outside g₁ g₂ _ _ (by omega) (by omega)), ite_eq_right (by omega), ite_eq_left (by omega), p, p₁, p₂, Nat.add_sub_cancel]; rfl
    · obtain ⟨b, byte, go⟩ := copy_byte (H := H) (P := P) alone g₁ g₂ (j_1 := j_1) (j_2 := j_2) (by omega) (by omega) (address at_1 (i_1 + 1)) (address at_2 (i_2 + 1)) (address at' n) (.MEMORY_COPY x_1 x_2) vs is (D := D.spec)
      refine go ?_
      rw [p₁]
      rw [p₂] at byte
      obtain ⟨m', g₂', size, same⟩ := other_part g₁ g₂ (j := i_1) (by omega) b.toNat vs
      refine ih _ (i_1 + 1) (i_2 + 1) ⟨m_1.type, putNat m_1.bytes i_1 1 b.toNat⟩ m' (withMem_alone alone a_1 vs _) (withMem_memory g₁ vs _) g₂' (by omega) (by rw [size_putNat]; omega) (by omega) (by omega) (by omega) (by omega) D ?_
      have same : withBytes ((c.put vs).withMem a_1 fun bytes => putNat bytes i_1 1 b.toNat).state a_1 m_1.type (splice (bytesIn (putNat m_1.bytes i_1 1 b.toNat)) (i_1 + 1) (part m'.bytes (i_2 + 1) n)) =
          withBytes c.state a_1 m_1.type (splice (bytesIn m_1.bytes) i_1 (part m_2.bytes i_2 (n + 1))) := by
        rw [same _ _ (.inl (by omega)), state_bytes g₁, withBytes_twice, bytes_put _ _ _ (by omega)]
        have l := length_part (b := m_2.bytes) (i := i_2 + 1) (n := n) (by omega)
        have := splice_splice (bytesIn m_1.bytes) [UInt8.ofNat b.toNat] (part m_2.bytes (i_2 + 1) n) (i := i_1) (by rw [l, length_bytesIn, List.length_singleton]; omega)
        rw [List.length_singleton] at this
        rw [this, part, part, part_cons byte]; rfl
      exact ⟨th.state.trans same.symm, th.vals, th.code, th.arity, th.blocks, th.callers⟩

/-- **And from the end**, where the places behind the first are still to be read. -/
theorem copy_down {x_1 x_2 : Idx} {a_1 a_2 : Nat} {at_1 at_2 at' : AddrType} {vs : List Val} {is : List Instr} : ∀ (n : Nat) (c : Config) (i_1 i_2 : Nat) (m_1 m_2 : Memory), Alone c.store → c.memory? x_1 = some (a_1, m_1) → c.memory? x_2 = some (a_2, m_2) →
    i_2 < i_1 → i_1 + n ≤ m_1.bytes.size → i_2 + n ≤ m_2.bytes.size → i_1 + n ≤ reach at_1 → i_2 + n ≤ reach at_2 → n < reach at' →
    ∀ D, Through c (withBytes c.state a_1 m_1.type (splice (bytesIn m_1.bytes) i_1 (part m_2.bytes i_2 n))) vs is D →
    Must H P.choices ((c.with_ (address at' n :: address at_2 i_2 :: address at_1 i_1 :: vs) is).taking (.MEMORY_COPY x_1 x_2)) D.spec := by
  intro n
  induction n with
  | zero =>
    intro c i_1 i_2 m_1 m_2 alone g₁ g₂ _ fits₁ fits₂ _ _ _ D th
    rw [show part m_2.bytes i_2 0 = [] by simp [part], splice_nil] at th
    exact copy_end alone g₁ g₂ fits₁ fits₂ th
  | succ n ih =>
    intro c i_1 i_2 m_1 m_2 alone g₁ g₂ lt fits₁ fits₂ far₁ far₂ less D th
    obtain ⟨k, e, p⟩ := address_less less
    obtain ⟨j_1, e₁, p₁⟩ := address_less (at_ := at_1) (n := i_1) (by omega)
    obtain ⟨j_2, e₂, p₂⟩ := address_less (at_ := at_2) (n := i_2) (by omega)
    obtain ⟨l_1, e₁', p₁'⟩ := address_less (at_ := at_1) (n := i_1 + n) (by omega)
    obtain ⟨l_2, e₂', p₂'⟩ := address_less (at_ := at_2) (n := i_2 + n) (by omega)
    refine Right.on (right_copy_one (c := c.with_ (address at' (n + 1) :: address at_2 i_2 :: address at_1 i_1 :: vs) is) alone) plain_copy
      (c' := c.with_ (.CONST at_2.toNumType l_2 :: .CONST at_1.toNumType l_1 :: vs) ([load8 x_2, store8 x_1, (address at_1 i_1).toInstr, (address at_2 i_2).toInstr, (address at' n).toInstr, .MEMORY_COPY x_1 x_2] ++ is)) ?_ ?_
    · rw [e, e₁, e₂]
      show copyOne _ x_1 x_2 (.CONST at'.toNumType k :: .CONST at_2.toNumType j_2 :: .CONST at_1.toNumType j_1 :: vs) = _
      rw [copyOne_eq, ite_eq_right (not_outside g₁ g₂ _ _ (by omega) (by omega)), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), p, p₁, p₂, Nat.add_sub_cancel,
        show i_1 + (n + 1) - 1 = i_1 + n by omega, show i_2 + (n + 1) - 1 = i_2 + n by omega, e₁', e₂']; rfl
    · obtain ⟨b, byte, go⟩ := copy_byte (H := H) (P := P) alone g₁ g₂ (j_1 := l_1) (j_2 := l_2) (by omega) (by omega) (address at_1 i_1) (address at_2 i_2) (address at' n) (.MEMORY_COPY x_1 x_2) vs is (D := D.spec)
      refine go ?_
      rw [p₁']
      rw [p₂'] at byte
      obtain ⟨m', g₂', size, same⟩ := other_part g₁ g₂ (j := i_1 + n) (by omega) b.toNat vs
      refine ih _ i_1 i_2 ⟨m_1.type, putNat m_1.bytes (i_1 + n) 1 b.toNat⟩ m' (withMem_alone alone a_1 vs _) (withMem_memory g₁ vs _) g₂' lt (by rw [size_putNat]; omega) (by omega) (by omega) (by omega) (by omega) D ?_
      have same : withBytes ((c.put vs).withMem a_1 fun bytes => putNat bytes (i_1 + n) 1 b.toNat).state a_1 m_1.type (splice (bytesIn (putNat m_1.bytes (i_1 + n) 1 b.toNat)) i_1 (part m'.bytes i_2 n)) =
          withBytes c.state a_1 m_1.type (splice (bytesIn m_1.bytes) i_1 (part m_2.bytes i_2 (n + 1))) := by
        rw [same _ _ (.inr (by omega)), state_bytes g₁, withBytes_twice, bytes_put _ _ _ (by omega)]
        have l := length_part (b := m_2.bytes) (i := i_2) (n := n) (by omega)
        have := splice_before (bytesIn m_1.bytes) [UInt8.ofNat b.toNat] (part m_2.bytes i_2 n) (i := i_1) (by rw [l, length_bytesIn, List.length_singleton]; omega)
        rw [l] at this
        rw [this, part, part, part_snoc byte]
      exact ⟨th.state.trans same.symm, th.vals, th.code, th.arity, th.blocks, th.callers⟩

theorem bytes_extract (b : ByteArray) {i n : Nat} : bytesIn (b.extract i (i + n)) = part b i n := by
  rw [bytesIn, extract_bytes, Nat.add_sub_cancel_left]; rfl

theorem size_extract {b : ByteArray} {i n : Nat} (h : i + n ≤ b.size) : (b.extract i (i + n)).size = n := by rw [← length_bytesIn, bytes_extract, length_part h]

/-- spec 016 FR16: `memory.copy`. -/
theorem does_memory_copy (alone : Alone c.store) {x_1 x_2 : Idx} : Does H P.choices (c.taking (.MEMORY_COPY x_1 x_2)) (memory P (.MEMORY_COPY x_1 x_2) c) := by
  have step : memory P (.MEMORY_COPY x_1 x_2) c = match copyAll c x_1 x_2 c.frame.vals with
      | some (a_1, a_2, i_1, i_2, n, vs) => (c.store.mems[a_2]?).bind fun m => some (.step ((c.put vs).withMem a_1 fun bytes => (m.bytes.extract i_2 (i_2 + n)).copySlice 0 bytes i_1 n))
      | none => copyOne c x_1 x_2 c.frame.vals := by unfold memory; cases c.frame.vals <;> rfl
  rw [step]
  cases all : copyAll c x_1 x_2 c.frame.vals with
  | none => exact (right_copy_one alone).does plain_copy
  | some p =>
    obtain ⟨a_1, a_2, i_1, i_2, n, vs⟩ := p
    obtain ⟨at_1, at_2, at', j_1, j_2, k, m_1, m_2, e, g₁, g₂, rfl, rfl, rfl, fits₁, fits₂, far₁, far₂⟩ : ∃ (at_1 at_2 at' : AddrType) (j_1 : Num_ at_1.toNumType) (j_2 : Num_ at_2.toNumType) (k : Num_ at'.toNumType) (m_1 m_2 : Memory),
        c.frame.vals = .CONST at'.toNumType k :: .CONST at_2.toNumType j_2 :: .CONST at_1.toNumType j_1 :: vs ∧ c.memory? x_1 = some (a_1, m_1) ∧ c.memory? x_2 = some (a_2, m_2) ∧ place j_1 = i_1 ∧ place j_2 = i_2 ∧ place k = n ∧
        i_1 + n ≤ m_1.bytes.size ∧ i_2 + n ≤ m_2.bytes.size ∧ i_1 + n ≤ reach at_1 ∧ i_2 + n ≤ reach at_2 := by
      unfold copyAll at all
      split at all
      · next v₁ v₂ v₃ vs' e =>
        rw [mem?_eq, mem?_eq] at all
        cases g₁ : c.memory? x_1 with
        | none => rw [g₁] at all; cases all
        | some p₁ =>
          cases g₂ : c.memory? x_2 with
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
    show Does H P.choices _ ((c.store.mems[a_2]?).bind _)
    rw [(memory?_some g₂).2]
    refine does_all rfl ?_ ⟨rfl, rfl, rfl, rfl⟩
    rw [taking_eq e, ← address_place k, ← address_place j_1, ← address_place j_2]
    have th : Through c (withBytes c.state a_1 m_1.type (splice (bytesIn m_1.bytes) (place j_1) (part m_2.bytes (place j_2) (place k)))) vs c.frame.code
        ((c.put vs).withMem a_1 fun bytes => (m_2.bytes.extract (place j_2) (place j_2 + place k)).copySlice 0 bytes (place j_1) (place k)) :=
      ⟨by rw [state_bytes g₁, bytes_copySlice _ _ (size_extract fits₂), bytes_extract], rfl, rfl, rfl, rfl, rfl⟩
    by_cases le : place j_1 ≤ place j_2
    · exact copy_up (place k) c (place j_1) (place j_2) m_1 m_2 alone g₁ g₂ le fits₁ fits₂ far₁ far₂ (place_lt k) _ th
    · exact copy_down (place k) c (place j_1) (place j_2) m_1 m_2 alone g₁ g₂ (Nat.lt_of_not_le le) fits₁ fits₂ far₁ far₂ (place_lt k) _ th

/-! ## `memory.init` -/

/-- The data segment `y`. -/
def Config.segment? (c : Config) (y : Idx) : Option (Nat × ByteArray) := (c.frame.home.datas[y.toNat]?).bind fun a => (c.store.datas[a]?).map (a, ·)

theorem data?_eq (y : Idx) : data? c y = (c.segment? y).map fun p => (p.1, p.2.size) := by
  unfold data? Config.segment?
  simp only [Option.bind_eq_bind]
  cases c.frame.home.datas[y.toNat]? with
  | none => rfl
  | some a => simp only [Option.bind_some]; cases c.store.datas[a]? <;> rfl

theorem data_eq (y : Idx) : Spec.data c.state y = (c.segment? y).map fun p => ⟨bytesIn p.2⟩ := by
  show (c.frame.home.datas.toList[y.toNat]?).bind (fun a => (c.store.datas.toList.map fun b => (⟨b.data.toList⟩ : DataInst))[a]?) = _
  unfold Config.segment?
  rw [Array.getElem?_toList]
  cases c.frame.home.datas[y.toNat]? with
  | none => rfl
  | some a =>
    simp only [Option.bind_some, List.getElem?_map, Array.getElem?_toList]
    cases c.store.datas[a]? <;> rfl

theorem segment?_some {y : Idx} {a : Nat} {d : ByteArray} (h : c.segment? y = some (a, d)) : c.frame.home.datas[y.toNat]? = some a ∧ c.store.datas[a]? = some d := by
  unfold Config.segment? at h
  obtain ⟨a', e, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨d', e', h⟩ := Option.map_eq_some_iff.mp h
  cases h; exact ⟨e, e'⟩

theorem outside_data (alone : Alone c.store) {x y : Idx} {i j n : Nat} : outside (c.mem? x) (data? c y) i j n = true ↔
    ∃ m d, Spec.mem c.state x = some m ∧ Spec.data c.state y = some d ∧ (i + n > m.BYTES.length ∨ j + n > d.BYTES.length) := by
  rw [mem?_eq, data?_eq, mem_eq alone, data_eq]
  cases c.memory? x with
  | none => simp [outside]
  | some p => cases c.segment? y with
    | none => simp [outside]
    | some q => simp [outside, spec_size]

/-- The number that an `i32` is. -/
def nat32 (k : Num_ .I32) : Nat := place (at_ := .I32) k

theorem nat32_lt (k : Num_ .I32) : nat32 k < reach .I32 := place_lt (at_ := .I32) k

theorem i32_nat (k : Num_ .I32) : i32 (nat32 k) = .CONST .I32 k := address_place (at_ := .I32) k

/-- What the rules give for `memory.init`, if they give something. -/
def initing (c : Config) (x y : Idx) {at_ : AddrType} (i : Num_ at_.toNumType) (j k : Num_ .I32) : Option (List Instr) :=
  if outside (c.mem? x) (data? c y) (place i) (nat32 j) (nat32 k) then some [.TRAP]
  else if nat32 k = 0 then some []
  else ((c.segment? y).bind fun p => (bytesIn p.2)[nat32 j]?).map fun b =>
    valueCode [.CONST at_.toNumType i, i32 b.toNat] ++ [store8 x, following at_ (place i), following .I32 (nat32 j), (i32 (nat32 k - 1)).toInstr, .MEMORY_INIT x y]

theorem one_less (k : Num_ .I32) : uN.mk? 32 (nat32 k - 1) = some (BitVec.ofNat 32 (nat32 k - 1)) := mk_some (by have : nat32 k < 2 ^ 32 := nat32_lt k; omega)

theorem init_lists {z z' : State} {at_ at' : AddrType} {i : Num_ at_.toNumType} {i' : Num_ at'.toNumType} {j k j' k' : Num_ .I32} {o o' : Instr}
    (e : (⟨z, [.CONST at_.toNumType i, .CONST .I32 j, .CONST .I32 k, o]⟩ : Wasm.Config) = ⟨z', [.CONST at'.toNumType i', .CONST .I32 j', .CONST .I32 k', o']⟩) : z = z' ∧ place i = place i' ∧ j = j' ∧ k = k' ∧ o = o' := by
  obtain ⟨rfl, l⟩ := Wasm.Config.mk.inj e
  obtain ⟨-, p₁, l⟩ := instrs_addr l
  cases l; exact ⟨rfl, p₁, rfl, rfl, rfl⟩

theorem following32 (j : Num_ .I32) : following .I32 (nat32 j) = .CONST .I32 (Spec.iadd_ 32 j 1#32) := rfl

theorem i32_instr {n : Nat} {i : uN 32} (h : uN.mk? 32 n = some i) : (i32 n).toInstr = .CONST .I32 i := address_instr (at_ := .I32) h

theorem init_only (alone : Alone c.store) {x y : Idx} {vs : List Val} {z' : State} {o : List Instr} (r : Redex H P.choices c.state vs (.MEMORY_INIT x y) z' o) :
    ∃ (at_ : AddrType) (i : Num_ at_.toNumType) (j k : Num_ .I32), vs = [.CONST at_.toNumType i, .CONST .I32 j, .CONST .I32 k] ∧ z' = c.state ∧ initing c x y i j k = some o := by
  cases r with
  | memory_init_oob g g' over =>
    refine ⟨_, _, _, _, rfl, rfl, ?_⟩
    unfold initing
    exact ite_eq_left ((outside_data alone).mpr ⟨_, _, g, g', over⟩)
  | memory_init_zero before s no zero =>
    refine ⟨_, _, _, _, rfl, rfl, ?_⟩
    have zero : nat32 _ = 0 := zero
    unfold initing
    rw [ite_eq_right fun h => ?_, ite_eq_left zero]
    obtain ⟨_, _, g, g', over⟩ := (outside_data alone).mp h
    exact before (.memory_init_oob g g' over)
  | memory_init_succ h h' before s no g byte num a b c' some_ less =>
    refine ⟨_, _, _, _, rfl, rfl, ?_⟩
    have some_ : ¬ nat32 _ = 0 := Nat.one_le_iff_ne_zero.mp some_
    have byte : _[nat32 _]? = some _ := byte
    have less : uN.mk? 32 (nat32 _ - 1) = some _ := less
    unfold initing
    rw [ite_eq_right fun h => ?_, ite_eq_right some_, next_address a b c']
    · rw [data_eq] at g
      obtain ⟨p, e, rfl⟩ := Option.map_eq_some_iff.mp g
      rw [e, Option.bind_some, byte, i32_instr less]
      show some [_, (i32 _).toInstr, _, _, _, _, _] = _
      rw [i32_instr num]; rfl
    · obtain ⟨_, _, g, g', over⟩ := (outside_data alone).mp h
      exact before (.memory_init_oob g g' over)

theorem init_has (alone : Alone c.store) {x y : Idx} {at_ : AddrType} (i : Num_ at_.toNumType) (j k : Num_ .I32) {o : List Instr} (h : initing c x y i j k = some o) :
    Redex H P.choices c.state [.CONST at_.toNumType i, .CONST .I32 j, .CONST .I32 k] (.MEMORY_INIT x y) c.state o := by
  have shared := shared_eq alone x
  unfold initing at h
  by_cases over : outside (c.mem? x) (data? c y) (place i) (nat32 j) (nat32 k) = true
  · rw [ite_eq_left over] at h
    obtain ⟨_, _, g, g', over⟩ := (outside_data alone).mp over
    cases h; exact .memory_init_oob g g' over
  · rw [ite_eq_right over] at h
    have in_ {z : State} {m : MemInst} {d : DataInst} {at' : AddrType} {i' : Num_ at'.toNumType} {j' k' : Num_ .I32} {x' y' : Idx}
        (e : (⟨c.state, [.CONST at_.toNumType i, .CONST .I32 j, .CONST .I32 k, .MEMORY_INIT x y]⟩ : Wasm.Config) = ⟨z, [.CONST at'.toNumType i', .CONST .I32 j', .CONST .I32 k', .MEMORY_INIT x' y']⟩)
        (g : Spec.mem z x' = some m) (g' : Spec.data z y' = some d) (beyond : place i' + nat32 k' > m.BYTES.length ∨ nat32 j' + nat32 k' > d.BYTES.length) : False := by
      obtain ⟨rfl, p₁, rfl, rfl, e'⟩ := init_lists e
      obtain ⟨rfl, rfl⟩ := Instr.MEMORY_INIT.inj e'
      refine over ((outside_data alone).mpr ⟨_, _, g, g', ?_⟩)
      rw [p₁]; exact beyond
    by_cases zero : nat32 k = 0
    · rw [ite_eq_left zero] at h
      cases h
      refine .memory_init_zero (fun h => ?_) shared (by simp) zero
      generalize e : (⟨c.state, [.CONST at_.toNumType i, .CONST .I32 j, .CONST .I32 k, .MEMORY_INIT x y]⟩ : Wasm.Config) = C at h
      cases h with | memory_init_oob g g' over' => exact in_ e g g' over'
    · rw [ite_eq_right zero] at h
      obtain ⟨b, byte, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨p, seg, byte⟩ := Option.bind_eq_some_iff.mp byte
      have less := one_less k
      have number := mk_some (N := 32) (n := b.toNat) (Nat.lt_trans b.toNat_lt (by decide))
      obtain ⟨i₁, one, next, h₁, h₂, h₃⟩ := next_exists (place_lt i)
      show Redex H P.choices c.state _ _ _ [_, (i32 _).toInstr, _, _, _, _, _]
      rw [next_address h₁ h₂ h₃, i32_instr less, following32, i32_instr number]
      refine .memory_init_succ _ _ (fun h => ?_) shared (by simp) (by rw [data_eq, seg]; rfl) byte number h₁ h₂ h₃ (Nat.one_le_iff_ne_zero.mpr zero) less
      generalize e : (⟨c.state, [.CONST at_.toNumType i, .CONST .I32 j, .CONST .I32 k, .MEMORY_INIT x y]⟩ : Wasm.Config) = C at h
      cases h with
      | memory_init_oob g g' over' => exact in_ e g g' over'
      | memory_init_zero _ _ zero' =>
        obtain ⟨-, -, -, rfl, -⟩ := init_lists e
        exact zero zero'

theorem init_ops (vals : List Val) : (∃ (at_ : AddrType) (i : Num_ at_.toNumType) (j k : Num_ .I32) (vs : List Val), vals = .CONST .I32 k :: .CONST .I32 j :: .CONST at_.toNumType i :: vs) ∨
    ∀ (at_ : AddrType) (i : Num_ at_.toNumType) (j k : Num_ .I32) (vs : List Val), vals ≠ .CONST .I32 k :: .CONST .I32 j :: .CONST at_.toNumType i :: vs := by
  by_cases h : ∃ (at_ : AddrType) (i : Num_ at_.toNumType) (j k : Num_ .I32) (vs : List Val), vals = .CONST .I32 k :: .CONST .I32 j :: .CONST at_.toNumType i :: vs
  · exact .inl h
  · exact .inr fun at_ i j k vs e => h ⟨at_, i, j, k, vs, e⟩

theorem natOf32_some {v : Val} {n : Nat} (h : natOf .I32 v = some n) : ∃ k : Num_ .I32, v = .CONST .I32 k ∧ nat32 k = n := natOf_some (at_ := .I32) h

theorem i32_num (n : Nat) : ∃ k : Num_ .I32, i32 n = .CONST .I32 k ∧ nat32 k = n % reach .I32 := address_num .I32 n

theorem i32_less {n : Nat} (less : n < reach .I32) : ∃ k : Num_ .I32, i32 n = .CONST .I32 k ∧ nat32 k = n := address_less (at_ := .I32) less

theorem natOf_i32 (k : Num_ .I32) : natOf .I32 (.CONST .I32 k) = some (nat32 k) := rfl

theorem initOne_eq {x y : Idx} {at_ : AddrType} (i : Num_ at_.toNumType) (j k : Num_ .I32) (vs : List Val) : initOne c x y (.CONST .I32 k :: .CONST .I32 j :: .CONST at_.toNumType i :: vs) =
    if outside (c.mem? x) (data? c y) (place i) (nat32 j) (nat32 k) then c.trap (if (c.mem? x).any fun (_, size) => place i + nat32 k > size then .memoryBounds else .dataBounds)
    else if nat32 k = 0 then some (.step (c.put vs))
    else ((c.segment? y).bind fun p => (bytesIn p.2)[nat32 j]?).map fun b =>
      .step (c.go (i32 b.toNat :: .CONST at_.toNumType i :: vs) [store8 x, following at_ (place i), following .I32 (nat32 j), (i32 (nat32 k - 1)).toInstr, .MEMORY_INIT x y]) := by
  have last : (data? c y).bind (fun p => if nat32 j < p.2 then (c.store.datas[p.1]?).bind fun d =>
        some (Next.step (c.go (i32 (natAt d (nat32 j) 1) :: .CONST at_.toNumType i :: vs) [store8 x, following at_ (place i), following .I32 (nat32 j), (i32 (nat32 k - 1)).toInstr, .MEMORY_INIT x y])) else none) =
      ((c.segment? y).bind fun p => (bytesIn p.2)[nat32 j]?).map fun b =>
        .step (c.go (i32 b.toNat :: .CONST at_.toNumType i :: vs) [store8 x, following at_ (place i), following .I32 (nat32 j), (i32 (nat32 k - 1)).toInstr, .MEMORY_INIT x y]) := by
    rw [data?_eq]
    cases s : c.segment? y with
    | none => rfl
    | some p =>
      simp only [Option.map_some, Option.bind_some, (segment?_some (show c.segment? y = some (p.1, p.2) from s)).2]
      by_cases less : nat32 j < p.2.size
      · rw [ite_eq_left less, byte_there less]
        have small : natAt p.2 (nat32 j) 1 < 256 := by simpa using natAt_lt (b := p.2) (i := nat32 j) (n := 1) (by omega)
        simp only [Option.map_some, UInt8.toNat_ofNat', Nat.mod_eq_of_lt small]
      · rw [ite_eq_right less, List.getElem?_eq_none (by rw [length_bytesIn]; omega)]; rfl
  unfold initOne
  simp only [addr?_addr, natOf_i32, Option.bind_eq_bind, Option.bind_some]
  rw [← last]

theorem initOne_none {x y : Idx} {vals : List Val} (no : ∀ (at_ : AddrType) (i : Num_ at_.toNumType) (j k : Num_ .I32) (vs : List Val), vals ≠ .CONST .I32 k :: .CONST .I32 j :: .CONST at_.toNumType i :: vs) : initOne c x y vals = none := by
  unfold initOne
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

/-- spec 016 FR16: one place of `memory.init`, as the rules take it. -/
theorem right_init_one (alone : Alone c.store) {x y : Idx} : Right H P.choices c (.MEMORY_INIT x y) (initOne c x y c.frame.vals) := by
  rcases init_ops c.frame.vals with ⟨at_, i, j, k, vs, e⟩ | no
  · rw [e, initOne_eq]
    refine right_says (vs := [.CONST at_.toNumType i, .CONST .I32 j, .CONST .I32 k]) (below := vs) (o := initing c x y i j k) e (fun ws' vs' z' o' e' r => ?_) (fun o' h => init_has alone i j k h) ?_
    · obtain ⟨_, i', j', k', rfl, rfl, h⟩ := init_only alone r
      rw [e] at e'
      generalize h₁ : Val.CONST at_.toNumType i = v₁ at e'
      cases e'
      obtain ⟨rfl, p₁⟩ := addr_inj h₁
      refine ⟨rfl, rfl, ?_⟩
      rw [← h]; unfold initing; rw [p₁, h₁]
    · unfold initing
      split
      · exact .trap _
      · split
        · exact .go [] []
        · cases (c.segment? y).bind fun p => (bytesIn p.2)[nat32 j]? with
          | none => exact .none_
          | some b => exact .go [.CONST at_.toNumType i, i32 b.toNat] _
  · rw [initOne_none no]
    refine right_none fun ws vs z' o e r => ?_
    obtain ⟨at_, i, j, k, rfl, _⟩ := init_only alone r
    exact no at_ i j k ws e

theorem plain_init {x y : Idx} : Plain (.MEMORY_INIT x y) := ⟨rfl, by simp, fun b m => by cases b <;> simp [Around.wrap]⟩

/-- **All of `memory.init`**: place by place. -/
theorem init_loop {x y : Idx} {a : Nat} {at_ : AddrType} {vs : List Val} {is : List Instr} : ∀ (n : Nat) (c : Config) (i j : Nat) (m : Memory) (p : Nat × ByteArray), Alone c.store → c.memory? x = some (a, m) → c.segment? y = some p → i + n ≤ m.bytes.size → j + n ≤ p.2.size →
    i + n ≤ reach at_ → j + n ≤ reach .I32 → n < reach .I32 →
    ∀ D, Through c (withBytes c.state a m.type (splice (bytesIn m.bytes) i (part p.2 j n))) vs is D →
    Must H P.choices ((c.with_ (i32 n :: i32 j :: address at_ i :: vs) is).taking (.MEMORY_INIT x y)) D.spec := by
  intro n
  induction n with
  | zero =>
    intro c i j m p alone g s fits _ _ _ _ D th
    obtain ⟨k, e, pk⟩ := i32_less (n := 0) (reach_pos .I32)
    obtain ⟨i', e', p'⟩ := address_num at_ i
    obtain ⟨j', e'', p''⟩ := i32_num j
    refine Right.on (right_init_one (c := c.with_ (i32 0 :: i32 j :: address at_ i :: vs) is) alone) plain_init (c' := c.with_ vs is) ?_ ?_
    · rw [e, e'', e']
      show initOne _ x y (.CONST .I32 k :: .CONST .I32 j' :: .CONST at_.toNumType i' :: vs) = _
      have := Nat.mod_le i (reach at_)
      have := Nat.mod_le j (reach .I32)
      have inside : ¬ outside (c.mem? x) (data? c y) (place i') (nat32 j') (nat32 k) = true := by
        rw [mem?_eq, data?_eq, g, s]; simp [outside]; omega
      have inside : ¬ outside ((c.with_ (.CONST .I32 k :: .CONST .I32 j' :: .CONST at_.toNumType i' :: vs) is).mem? x) (data? (c.with_ (.CONST .I32 k :: .CONST .I32 j' :: .CONST at_.toNumType i' :: vs) is) y) (place i') (nat32 j') (nat32 k) = true := inside
      rw [initOne_eq, ite_eq_right inside, ite_eq_left pk]; rfl
    · rw [show part p.2 j 0 = [] by simp [part], splice_nil, withBytes_same g] at th
      rw [Through.spec (c := c) (D := c.with_ vs is) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ th]; exact .here
  | succ n ih =>
    intro c i j m p alone g s fits₁ fits₂ far₁ far₂ less D th
    obtain ⟨k, e, pk⟩ := i32_less less
    obtain ⟨i', e', p'⟩ := address_less (at_ := at_) (n := i) (by omega)
    obtain ⟨j', e'', p''⟩ := i32_less (n := j) (by omega)
    have byte := byte_there (b := p.2) (i := j) (by omega)
    generalize UInt8.ofNat (natAt p.2 j 1) = b at byte
    obtain ⟨b', eb, pb⟩ := i32_less (n := b.toNat) (Nat.lt_trans b.toNat_lt (by decide))
    have pb : b'.toNat = b.toNat := pb
    refine Right.on (right_init_one (c := c.with_ (i32 (n + 1) :: i32 j :: address at_ i :: vs) is) alone) plain_init
      (c' := c.with_ (.CONST .I32 b' :: .CONST at_.toNumType i' :: vs) ([store8 x, following at_ i, following .I32 j, (i32 n).toInstr, .MEMORY_INIT x y] ++ is)) ?_ ?_
    · rw [e, e'', e']
      show initOne _ x y (.CONST .I32 k :: .CONST .I32 j' :: .CONST at_.toNumType i' :: vs) = _
      have inside : ¬ outside (c.mem? x) (data? c y) (place i') (nat32 j') (nat32 k) = true := by
        rw [mem?_eq, data?_eq, g, s]; simp [outside]; omega
      have inside : ¬ outside ((c.with_ (.CONST .I32 k :: .CONST .I32 j' :: .CONST at_.toNumType i' :: vs) is).mem? x) (data? (c.with_ (.CONST .I32 k :: .CONST .I32 j' :: .CONST at_.toNumType i' :: vs) is) y) (place i') (nat32 j') (nat32 k) = true := inside
      have s' : (c.with_ (.CONST .I32 k :: .CONST .I32 j' :: .CONST at_.toNumType i' :: vs) is).segment? y = some p := s
      rw [initOne_eq, ite_eq_right inside, ite_eq_right (by omega), s', Option.bind_some, p'', byte, Option.map_some, p', pk, Nat.add_sub_cancel, eb]; rfl
    · let c₂ := c.with_ (.CONST .I32 b' :: .CONST at_.toNumType i' :: vs) ([following at_ i, following .I32 j, (i32 n).toInstr, .MEMORY_INIT x y] ++ is)
      refine Right.on (c := c₂) (right_store_any alone) plain_store (store_byte (P := P) (c := c₂) g rfl (by omega)) ?_
      let c₁ := (c.put vs).withMem a fun bytes => putNat bytes i 1 b.toNat
      have next : ((c₂.put vs).withMem a fun bytes => putNat bytes (place i') 1 b'.toNat).spec = (c₁.with_ (i32 n :: i32 (j + 1) :: address at_ (i + 1) :: vs) is).taking (.MEMORY_INIT x y) := by
        rw [p', pb]
        show (c₁.with_ vs ((address at_ (i + 1)).toInstr :: (i32 (j + 1)).toInstr :: (i32 n).toInstr :: .MEMORY_INIT x y :: is)).spec = _
        rw [value_next, value_next, value_next, instr_next]
      rw [next]
      refine ih c₁ (i + 1) (j + 1) _ p (withMem_alone alone a vs _) (withMem_memory g vs _) s (by rw [size_putNat]; omega) (by omega) (by omega) (by omega) (by omega) D ?_
      have same : withBytes c₁.state a m.type (splice (bytesIn (putNat m.bytes i 1 b.toNat)) (i + 1) (part p.2 (j + 1) n)) = withBytes c.state a m.type (splice (bytesIn m.bytes) i (part p.2 j (n + 1))) := by
        rw [state_bytes g, withBytes_twice, bytes_put _ _ _ (by omega), UInt8.ofNat_toNat]
        have l := length_part (b := p.2) (i := j + 1) (n := n) (by omega)
        have := splice_splice (bytesIn m.bytes) [b] (part p.2 (j + 1) n) (i := i) (by rw [l, length_bytesIn, List.length_singleton]; omega)
        rw [List.length_singleton] at this
        rw [this, part, part, part_cons byte]; rfl
      exact ⟨th.state.trans same.symm, th.vals, th.code, th.arity, th.blocks, th.callers⟩

/-- spec 016 FR16: `memory.init`. -/
theorem does_memory_init (alone : Alone c.store) {x y : Idx} : Does H P.choices (c.taking (.MEMORY_INIT x y)) (memory P (.MEMORY_INIT x y) c) := by
  have step : memory P (.MEMORY_INIT x y) c = match initAll c x y c.frame.vals with
      | some (a, b, i, j, n, vs) => (c.store.datas[b]?).bind fun d => some (.step ((c.put vs).withMem a fun bytes => (d.extract j (j + n)).copySlice 0 bytes i n))
      | none => initOne c x y c.frame.vals := by unfold memory; cases c.frame.vals <;> rfl
  rw [step]
  cases all : initAll c x y c.frame.vals with
  | none => exact (right_init_one alone).does plain_init
  | some p =>
    obtain ⟨a, b, i, j, n, vs⟩ := p
    obtain ⟨at_, i', j', k, m, d, e, g, s, rfl, rfl, rfl, fits₁, fits₂, far₁, far₂⟩ : ∃ (at_ : AddrType) (i' : Num_ at_.toNumType) (j' k : Num_ .I32) (m : Memory) (d : ByteArray),
        c.frame.vals = .CONST .I32 k :: .CONST .I32 j' :: .CONST at_.toNumType i' :: vs ∧ c.memory? x = some (a, m) ∧ c.segment? y = some (b, d) ∧ place i' = i ∧ nat32 j' = j ∧ nat32 k = n ∧
        i + n ≤ m.bytes.size ∧ j + n ≤ d.size ∧ i + n ≤ reach at_ ∧ j + n ≤ reach .I32 := by
      unfold initAll at all
      split at all
      · next v₁ v₂ v₃ vs' e =>
        rw [mem?_eq, data?_eq] at all
        cases g : c.memory? x with
        | none => rw [g] at all; cases all
        | some p₁ =>
          cases s : c.segment? y with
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
    show Does H P.choices _ ((c.store.datas[b]?).bind _)
    rw [(segment?_some s).2]
    refine does_all rfl ?_ ⟨rfl, rfl, rfl, rfl⟩
    rw [taking_eq e, ← i32_nat k, ← i32_nat j', ← address_place i']
    exact init_loop (nat32 k) c (place i') (nat32 j') m (b, d) alone g s fits₁ fits₂ far₁ far₂ (nat32_lt k) _
      ⟨by rw [state_bytes g, bytes_copySlice _ _ (size_extract fits₂), bytes_extract], rfl, rfl, rfl, rfl, rfl⟩

end Wasm.Machine
