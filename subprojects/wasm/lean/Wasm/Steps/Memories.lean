import Wasm.Steps.Lanes
import Wasm.Steps.References

/-!
# The instructions on memories

(spec 016 FR16)
-/

namespace Wasm.Machine

open Steps Types

variable {H : Host} {P : Profile} {c : Config}

/-- The memory `x` of the function that runs. -/
def Config.memory? (c : Config) (x : Idx) : Option (Nat × Memory) := (c.frame.home.mems[x.toNat]?).bind fun a => (c.store.mems[a]?).map (a, ·)

/-- No memory is shared: what several threads do is another theorem. -/
def Alone (s : Store) : Prop := ∀ (a : Nat) (m : Memory), s.mems[a]? = some m → m.type.share? = none

theorem shared_eq (alone : Alone c.store) (x : Idx) : Spec.is_shared c.state x = some false := by
  unfold Spec.is_shared
  rw [ite_eq_right]
  rintro ⟨a, ha, m, hm, shared⟩
  have hm : (c.store.mems.toList.map Memory.spec)[a]? = some m := hm
  rw [List.getElem?_map, Array.getElem?_toList, Option.map_eq_some_iff] at hm
  obtain ⟨m, e, rfl⟩ := hm
  have := alone a m e
  have shared : m.type.share? = some .SHARED := shared
  rw [this] at shared; cases shared

theorem mem_eq (alone : Alone c.store) (x : Idx) : Spec.mem c.state x = (c.memory? x).map fun p => p.2.spec := by
  unfold Spec.mem
  rw [shared_eq alone]
  simp only [Option.bind_eq_bind, Option.bind_some, Bool.false_eq_true, not_false_eq_true, ite_true]
  show (c.frame.home.mems.toList[x.toNat]?).bind (fun a => (c.store.mems.toList.map Memory.spec)[a]?) = _
  unfold Config.memory?
  rw [Array.getElem?_toList]
  cases c.frame.home.mems[x.toNat]? with
  | none => rfl
  | some a =>
    simp only [Option.bind_some, List.getElem?_map, Array.getElem?_toList]
    cases c.store.mems[a]? <;> rfl

theorem mem?_eq (x : Idx) : c.mem? x = (c.memory? x).map fun p => (p.1, p.2.bytes.size) := by
  unfold Config.mem? Config.memory?
  simp only [Option.bind_eq_bind]
  cases c.frame.home.mems[x.toNat]? with
  | none => rfl
  | some a => simp only [Option.bind_some]; cases c.store.mems[a]? <;> rfl

theorem memory?_some {x : Idx} {a : Nat} {m : Memory} (h : c.memory? x = some (a, m)) : c.frame.home.mems[x.toNat]? = some a ∧ c.store.mems[a]? = some m := by
  unfold Config.memory? at h
  obtain ⟨a', e, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨m', e', h⟩ := Option.map_eq_some_iff.mp h
  cases h; exact ⟨e, e'⟩

/-- A store with another memory at a place that has one. -/
theorem state_withMem {x : Idx} {a : Nat} {m : Memory} (h : c.memory? x = some (a, m)) (f : ByteArray → ByteArray) :
    (c.withMem a f).state = ⟨{ c.state.store with MEMS := c.state.store.MEMS.set a ⟨m.type, bytesIn (f m.bytes)⟩ }, c.state.frame⟩ := by
  obtain ⟨⟨tags, globals, mems, tables, funcs, datas, elems, structs, arrays, exns, instances⟩, ⟨ar, lo, ho, bl, va, co⟩, ca, de⟩ := c
  obtain ⟨_, e⟩ := memory?_some h
  obtain ⟨less, rfl⟩ := Array.getElem?_eq_some_iff.mp e
  simp only [Config.state, Config.withMem, Config.mapMems, Store.spec, State.mk.injEq, and_true]
  rw [modify_toList less, List.map_set]; rfl

/-- What a store writes, as the source says it. -/
theorem with_mem_eq (alone : Alone c.store) (x : Idx) (i n : Nat) (bs : List Byte) : Spec.with_mem c.state x i n bs = (c.memory? x).bind fun p =>
    if i + n ≤ p.2.bytes.size then some ⟨{ c.state.store with MEMS := c.state.store.MEMS.set p.1 ⟨p.2.type, (bytesIn p.2.bytes).take i ++ bs ++ (bytesIn p.2.bytes).drop (i + n)⟩ }, c.state.frame⟩ else none := by
  unfold Spec.with_mem
  rw [shared_eq alone]
  simp only [Option.bind_eq_bind, Option.bind_some, Bool.false_eq_true, not_false_eq_true, ite_true]
  show (c.frame.home.mems.toList[x.toNat]?).bind (fun a => ((c.store.mems.toList.map Memory.spec)[a]?).bind _) = _
  unfold Config.memory?
  rw [Array.getElem?_toList]
  cases c.frame.home.mems[x.toNat]? with
  | none => rfl
  | some a =>
    simp only [Option.bind_some, List.getElem?_map, Array.getElem?_toList]
    cases c.store.mems[a]? with
    | none => rfl
    | some m =>
      simp only [Option.map_some, Option.bind_some, Memory.spec, Spec.sof, Spec.fof, Spec.store, Spec.frame, length_bytesIn]

/-! ## An access at a place -/

/-- The values on a stack of which the first one is an address, of either size. -/
inductive TopAddr : List Val → Prop where
  | addr (at_ : AddrType) (i : Num_ at_.toNumType) (vs : List Val) : TopAddr (.CONST at_.toNumType i :: vs)
  | none_ {vs : List Val} : (∀ (at_ : AddrType) (i : Num_ at_.toNumType) (ws : List Val), vs ≠ .CONST at_.toNumType i :: ws) → TopAddr vs

theorem topAddr (vs : List Val) : TopAddr vs := by
  rcases vs with _ | ⟨v, vs⟩
  · exact .none_ (by simp)
  · cases v with
    | CONST nt n => cases nt with
      | I32 => exact .addr .I32 n vs
      | I64 => exact .addr .I64 n vs
      | F32 => exact .none_ fun at_ i ws h => by cases at_ <;> cases h
      | F64 => exact .none_ fun at_ i ws h => by cases at_ <;> cases h
    | _ => exact .none_ fun at_ i ws h => by cases h

/-- The number that an address is. -/
abbrev place {at_ : AddrType} (i : Num_ at_.toNumType) : Nat := (cast (Num__of_AddrType at_) i).toNat

theorem nat?_addr {at_ : AddrType} (i : Num_ at_.toNumType) : nat? (.CONST at_.toNumType i) = some (place i) := by cases at_ <;> rfl

theorem nat?_none {v : Val} {vs : List Val} (no : ∀ (at_ : AddrType) (i : Num_ at_.toNumType) (ws : List Val), v :: vs ≠ .CONST at_.toNumType i :: ws) : nat? v = none := by
  cases v with
  | CONST nt n => cases nt with
    | I32 => exact (no .I32 n vs rfl).elim
    | I64 => exact (no .I64 n vs rfl).elim
    | _ => rfl
  | _ => rfl

theorem addr_inj {at_ at' : AddrType} {i : Num_ at_.toNumType} {i' : Num_ at'.toNumType} (h : Val.CONST at_.toNumType i = .CONST at'.toNumType i') : at_ = at' ∧ place i = place i' := by
  cases at_ <;> cases at' <;> cases h <;> exact ⟨rfl, rfl⟩

/-- Whole bytes, as the source compares them with the size of a memory. -/
theorem above_iff {k n l : Nat} (whole : 8 ∣ n) : ((k : Rat) + (n : Rat) / 8 > (l : Rat)) ↔ k + n / 8 > l := by
  obtain ⟨q, rfl⟩ := whole
  have e : ((8 * q : Nat) : Rat) / 8 = (q : Rat) := by
    rw [Rat.natCast_mul, Rat.mul_comm]; exact Rat.mul_div_cancel (by decide : ((8 : Nat) : Rat) ≠ 0)
  rw [e, Nat.mul_div_cancel_left q (by decide), ← Rat.natCast_add, gt_iff_lt, Rat.natCast_lt_natCast]

/-- An instruction that reads `n` bytes at the place `k`, and gives a value. -/
theorem right_read {i : Instr} {vs below : List Val} (e : c.frame.vals = vs.reverse ++ below) {k n size : Nat} (out : Option Val)
    (only : ∀ ws' vs' z' o, c.frame.vals = vs'.reverse ++ ws' → Redex H P.choices c.state vs' i z' o → ws' = below ∧ z' = c.state ∧ (k + n > size ∧ o = [.TRAP] ∨ k + n ≤ size ∧ ∃ v, out = some v ∧ o = [v.toInstr]))
    (trap_ : k + n > size → Redex H P.choices c.state vs i c.state [.TRAP]) (each : k + n ≤ size → ∀ v, out = some v → Redex H P.choices c.state vs i c.state [v.toInstr]) :
    Right H P.choices c i (if k + n > size then c.trap .memoryBounds else out.map fun v => .step (c.put (v :: below))) := by
  by_cases over : k + n > size
  · rw [ite_eq_left over]
    refine right_trap e (trap_ over) (fun ws' vs' z' o e' r => ?_) rfl
    obtain ⟨-, rfl, ⟨-, rfl⟩ | ⟨less, -⟩⟩ := only _ _ _ _ e' r
    · exact ⟨rfl, rfl⟩
    · omega
  · rw [ite_eq_right over]
    refine right_value e out (fun ws' vs' z' o e' r => ?_) fun v h => each (by omega) v h
    obtain ⟨h₁, h₂, ⟨more, -⟩ | ⟨-, x⟩⟩ := only _ _ _ _ e' r
    · exact (over more).elim
    · exact ⟨h₁, h₂, x⟩

/-- An instruction that writes `n` bytes at the place `k`. -/
theorem right_write {i : Instr} {vs below : List Val} (e : c.frame.vals = vs.reverse ++ below) {k n size : Nat} {c' : Config} (same : c'.frame.vals = below ∧ c'.frame.code = c.frame.code ∧ c'.frame.arity = c.frame.arity ∧ c'.frame.blocks = c.frame.blocks ∧ c'.callers = c.callers)
    (only : ∀ ws' vs' z' o, c.frame.vals = vs'.reverse ++ ws' → Redex H P.choices c.state vs' i z' o → ws' = below ∧ (k + n > size ∧ z' = c.state ∧ o = [.TRAP] ∨ k + n ≤ size ∧ z' = c'.state ∧ o = []))
    (trap_ : k + n > size → Redex H P.choices c.state vs i c.state [.TRAP]) (each : k + n ≤ size → Redex H P.choices c.state vs i c'.state []) :
    Right H P.choices c i (if k + n > size then c.trap .memoryBounds else some (.step c')) := by
  by_cases over : k + n > size
  · rw [ite_eq_left over]
    refine right_trap e (trap_ over) (fun ws' vs' z' o e' r => ?_) rfl
    obtain ⟨-, ⟨-, rfl, rfl⟩ | ⟨less, -⟩⟩ := only _ _ _ _ e' r
    · exact ⟨rfl, rfl⟩
    · omega
  · rw [ite_eq_right over]
    refine ⟨fun ws' vs' z' o e' r => ?_, fun _ _ _ => ⟨below, vs, _, _, e, each (by omega)⟩, fun cs h => by cases h⟩
    obtain ⟨rfl, ⟨more, -⟩ | ⟨-, rfl, rfl⟩⟩ := only _ _ _ _ e' r
    · exact (over more).elim
    · exact ⟨_, rfl, rfl, ⟨[], [], rfl, same.1, same.2.1⟩, same.2.2.1, same.2.2.2.1, same.2.2.2.2⟩

/-! ## Loads -/

theorem take_length {m : Memory} {k n : Nat} (h : k + n ≤ m.bytes.size) : (((bytesIn m.bytes).drop k).take n).length = n := by
  rw [List.length_take, List.length_drop, length_bytesIn]; omega

/-- The bytes that are read spell the number `v` of `n` bytes. -/
theorem bytes_there {N k n : Nat} {b : ByteArray} (size : N = 8 * n) (h : k + n ≤ b.size) {i : iN N} : Spec.ibytes_ N i = some (((bytesIn b).drop k).take n) ↔ i = BitVec.ofNat N (natAt b k n) := by
  have l : (((bytesIn b).drop k).take n).length = n := by rw [List.length_take, List.length_drop, length_bytesIn]; omega
  rw [ibytes_spelt, l, ← natAt_eq h]
  constructor
  · rintro ⟨_, e⟩; rw [e, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rintro rfl
    refine ⟨size.symm, ?_⟩
    have := natAt_lt h
    rw [show 256 ^ n = 2 ^ N by rw [size, Nat.pow_mul]] at this
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt this]

theorem extract_bytes (b : ByteArray) (i j : Nat) : (b.extract i j).data.toList = ((bytesIn b).drop i).take (j - i) := by
  rw [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop]

section
attribute [local irreducible] natAt Spec.ibytes_ Spec.fbytes_ Spec.inv_fbytes_

theorem some_iff {N : Nat} {v : Nat} {n : iN N} : some (BitVec.ofNat N v) = some n ↔ n = BitVec.ofNat N v := ⟨fun e => (Option.some.inj e).symm, fun e => by rw [e]⟩

/-- What a load of a whole number gives. -/
theorem loaded_whole {b : ByteArray} {k : Nat} (nt : NumType) (h : k + Spec.size nt / 8 ≤ b.size) {n : Num_ nt} :
    loaded b k nt none = some n ↔ Spec.nbytes_ nt n = some (((bytesIn b).drop k).take (Spec.size nt / 8)) := by
  cases nt with
  | I32 => exact some_iff.trans (bytes_there (N := 32) (n := 4) rfl h).symm
  | I64 => exact some_iff.trans (bytes_there (N := 64) (n := 8) rfl h).symm
  | F32 =>
    show Spec.inv_fbytes_ 32 (b.extract k (k + 4)).data.toList = some n ↔ _
    rw [extract_bytes, Nat.add_sub_cancel_left]; exact Numbers.inv_fbytes_iff Numbers.width_32
  | F64 =>
    show Spec.inv_fbytes_ 64 (b.extract k (k + 8)).data.toList = some n ↔ _
    rw [extract_bytes, Nat.add_sub_cancel_left]; exact Numbers.inv_fbytes_iff Numbers.width_64

end

theorem size_whole (nt : NumType) : 8 ∣ Spec.size nt := by cases nt <;> decide
theorem sz_whole (sz : Sz) : 8 ∣ sz.i := by obtain ⟨i, ((rfl | rfl) | rfl) | rfl⟩ := sz <;> decide

/-- **A load.** The machine reads `n` bytes at the address on top of the stack, if they are there; the rules say the same of the source's memory. -/
theorem right_load {i : Instr} {x : Idx} {ao : MemArg} (alone : Alone c.store) {n : Nat} (out : Memory → Nat → Option Val) {answer : Option Next}
    (none_ : (∀ (at_ : AddrType) (k : Num_ at_.toNumType) (ws : List Val), c.frame.vals ≠ .CONST at_.toNumType k :: ws) ∨ c.memory? x = none → answer = none)
    (some_ : ∀ (at_ : AddrType) (k : Num_ at_.toNumType) (vs : List Val) (a : Nat) (m : Memory), c.frame.vals = .CONST at_.toNumType k :: vs → c.memory? x = some (a, m) →
      answer = if place k + ao.OFFSET.toNat + n > m.bytes.size then c.trap .memoryBounds else (out m (place k + ao.OFFSET.toNat)).map fun v => .step (c.put (v :: vs)))
    (only : ∀ vs z' o, Redex H P.choices c.state vs i z' o → ∃ (at_ : AddrType) (k : Num_ at_.toNumType) (m : MemInst), vs = [.CONST at_.toNumType k] ∧ z' = c.state ∧ Spec.mem c.state x = some m ∧
      ∀ a m', c.memory? x = some (a, m') → (place k + ao.OFFSET.toNat + n > m'.bytes.size ∧ o = [.TRAP] ∨ place k + ao.OFFSET.toNat + n ≤ m'.bytes.size ∧ ∃ v, out m' (place k + ao.OFFSET.toNat) = some v ∧ o = [v.toInstr]))
    (trap_ : ∀ (at_ : AddrType) (k : Num_ at_.toNumType) a m, c.memory? x = some (a, m) → place k + ao.OFFSET.toNat + n > m.bytes.size → Redex H P.choices c.state [.CONST at_.toNumType k] i c.state [.TRAP])
    (each : ∀ (at_ : AddrType) (k : Num_ at_.toNumType) a m, c.memory? x = some (a, m) → place k + ao.OFFSET.toNat + n ≤ m.bytes.size → ∀ v, out m (place k + ao.OFFSET.toNat) = some v → Redex H P.choices c.state [.CONST at_.toNumType k] i c.state [v.toInstr]) :
    Right H P.choices c i answer := by
  generalize h : c.frame.vals = vals at none_ some_
  cases topAddr vals with
  | none_ no =>
    rw [none_ (.inl no)]
    refine right_none fun ws vs z' o e r => ?_
    obtain ⟨at_, k, m, rfl, -⟩ := only _ _ _ r
    rw [h] at e; exact no _ _ _ e
  | addr at_ k vs =>
    cases m : c.memory? x with
    | none =>
      rw [none_ (.inr m)]
      refine right_none fun ws vs' z' o e r => ?_
      obtain ⟨at_, k, m', -, -, g, -⟩ := only _ _ _ r
      have := mem_eq alone x
      rw [m] at this; cases this.symm.trans g
    | some p =>
      obtain ⟨a, m'⟩ := p
      rw [some_ at_ k vs a m' rfl m]
      refine right_read (vs := [.CONST at_.toNumType k]) h _ (fun ws' vs' z' o e r => ?_) (trap_ _ _ a m' m) (each _ _ a m' m)
      obtain ⟨at', k', m'', rfl, rfl, g, all⟩ := only _ _ _ r
      rw [h] at e
      generalize hv : Val.CONST at_.toNumType k = v at e
      cases e
      have := all a m' m
      rw [(addr_inj hv).2]
      exact ⟨rfl, rfl, this⟩

/-- Without an address on the stack or without the memory, the machine has no answer for a load. -/
macro "no_load " h:ident : tactic => `(tactic| (
  unfold memory
  rcases $h:ident with no | m
  · rcases vals : Config.frame _ |>.vals with _ | ⟨v, vs⟩
    · rfl
    · rw [vals] at no
      simp only [nat?_none no, Option.bind_eq_bind, Option.bind_none]
      cases Config.mem? _ _ <;> rfl
  · rcases vals : Config.frame _ |>.vals with _ | ⟨v, vs⟩
    · rfl
    · simp only [mem?_eq, m, Option.map_none, Option.bind_eq_bind, Option.bind_none]))

theorem spec_size (m : Memory) : m.spec.BYTES.length = m.bytes.size := length_bytesIn _

/-- A memory of the source and of the machine. -/
theorem same_memory (alone : Alone c.store) {x : Idx} {a : Nat} {m : Memory} (e : c.memory? x = some (a, m)) : Spec.mem c.state x = some m.spec := (mem_eq alone x).trans (congrArg _ e)

theorem is_memory (alone : Alone c.store) {x : Idx} {a : Nat} {m : Memory} (e : c.memory? x = some (a, m)) {m' : MemInst} (g : Spec.mem c.state x = some m') : m' = m.spec :=
  Option.some.inj (g.symm.trans (same_memory alone e))

/-- What the rule for a load of `n` bits that are extended gives. -/
theorem packed_bytes {b : ByteArray} {k n N : Nat} (sx : Sx) (whole : 8 ∣ n) (pos : 1 ≤ n) (longer : n ≤ N) (h : k + n / 8 ≤ b.size) {v : iN N} :
    v = BitVec.ofNat N (extendNat n N sx (natAt b k (n / 8))) ↔ ∃ i : iN n, Spec.ibytes_ n i = some (((bytesIn b).drop k).take (n / 8)) ∧ Spec.extend__ n N sx i = some v := by
  have size : n = 8 * (n / 8) := by omega
  have small := natAt_lt h
  rw [show 256 ^ (n / 8) = 2 ^ n by conv => rhs; rw [size, Nat.pow_mul]] at small
  constructor
  · rintro rfl
    refine ⟨BitVec.ofNat n (natAt b k (n / 8)), (bytes_there size h).mpr rfl, ?_⟩
    rw [extend_nat pos longer, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  · rintro ⟨i, e, e'⟩
    obtain rfl := (bytes_there size h).mp e
    rw [extend_nat pos longer, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small] at e'
    exact (Option.some.inj e').symm

theorem sz_pos (sz : Sz) : 1 ≤ sz.i := by obtain ⟨i, ((rfl | rfl) | rfl) | rfl⟩ := sz <;> decide

theorem bits_pack {inn : Inn} {op : LoadOp.Inn inn} : loadBits inn.toNumType (some (cast (LoadOp_of_Inn inn) op)) = (op.sz.i, op.sx) := by cases inn <;> rfl

theorem loaded_pack {inn : Inn} {op : LoadOp.Inn inn} {b : ByteArray} {k : Nat} : loaded b k inn.toNumType (some (cast (LoadOp_of_Inn inn) op)) =
    some (cast (Num__of_Inn inn) (BitVec.ofNat (Spec.size inn.toNumType) (extendNat op.sz.i (Spec.size inn.toNumType) op.sx (natAt b k (op.sz.i / 8))))) := by cases inn <;> rfl

/-- A packed load, by the type of its integers. -/
theorem load_op {nt : NumType} (op : LoadOp nt) : ∃ (inn : Inn) (op' : LoadOp.Inn inn), nt = inn.toNumType ∧ HEq op (cast (LoadOp_of_Inn inn) op') := by
  cases nt with
  | I32 => exact ⟨.I32, op, rfl, HEq.rfl⟩
  | I64 => exact ⟨.I64, op, rfl, HEq.rfl⟩
  | F32 => exact nomatch op
  | F64 => exact nomatch op

/-- spec 016 FR16: `load`, of every type and width. -/
theorem right_load_any {nt : NumType} {op : Option (LoadOp nt)} {x : Idx} {ao : MemArg} (alone : Alone c.store) : Right H P.choices c (.LOAD nt op x ao) (memory P (.LOAD nt op x ao) c) := by
  have whole_bits {nt : NumType} : (loadBits nt none).1 = Spec.size nt := by cases nt <;> rfl
  refine right_load alone (x := x) (ao := ao) (n := (loadBits nt op).1 / 8) (fun m k => (loaded m.bytes k nt op).map (Val.CONST nt)) (fun none_ => ?_) (fun at_ k vs a m h e => ?_) (fun vs z' o r => ?_)
    (fun at_ k a m e over => ?_) fun at_ k a m e fits v g => ?_
  · no_load none_
  · unfold memory
    rw [h]
    simp only [mem?_eq, e, Option.map_some, Option.bind_eq_bind, Option.bind_some, nat?_addr, (memory?_some e).2]
    split
    · rfl
    · cases loaded m.bytes (place k + ao.OFFSET.toNat) nt op <;> rfl
  · cases r with
    | load_num_oob g over =>
      refine ⟨_, _, _, rfl, rfl, g, fun a m e => .inl ⟨?_, rfl⟩⟩
      obtain rfl := is_memory alone e g
      have := (above_iff (size_whole nt)).mp over
      rw [spec_size] at this
      rw [whole_bits]; exact this
    | load_num_val g _ fits bytes =>
      refine ⟨_, _, _, rfl, rfl, g, fun a m e => .inr ?_⟩
      obtain rfl := is_memory alone e g
      rw [spec_size] at fits
      exact ⟨by rw [whole_bits]; exact fits, _, by rw [(loaded_whole nt fits).mpr bytes]; rfl, rfl⟩
    | load_pack_oob h' ok' g over =>
      refine ⟨_, _, _, rfl, rfl, g, fun a m e => .inl ⟨?_, rfl⟩⟩
      obtain rfl := is_memory alone e g
      have := (above_iff (sz_whole ⟨_, h'⟩)).mp over
      rw [bits_pack]; rwa [spec_size] at this
    | load_pack_val h' ok' g _ fits bytes ext =>
      refine ⟨_, _, _, rfl, rfl, g, fun a m e => .inr ?_⟩
      obtain rfl := is_memory alone e g
      rw [spec_size] at fits
      refine ⟨by rw [bits_pack]; exact fits, _, by rw [loaded_pack]; rfl, ?_⟩
      rw [(packed_bytes _ (sz_whole ⟨_, h'⟩) (sz_pos ⟨_, h'⟩) (Nat.le_of_lt ok') fits).mpr ⟨_, bytes, ext⟩]; rfl
  · cases op with
    | none =>
      rw [whole_bits] at over
      exact .load_num_oob (same_memory alone e) ((above_iff (size_whole nt)).mpr (by rw [spec_size]; exact over))
    | some op =>
      obtain ⟨inn, ⟨sz, sx, ok⟩, rfl, same⟩ := load_op op
      cases same
      rw [bits_pack] at over
      exact .load_pack_oob sz.h ok (same_memory alone e) ((above_iff (sz_whole sz)).mpr (by rw [spec_size]; exact over))
  · obtain ⟨n, got, rfl⟩ := Option.map_eq_some_iff.mp g
    cases op with
    | none =>
      rw [whole_bits] at fits
      exact .load_num_val (same_memory alone e) (size_whole nt) (by rw [spec_size]; exact fits) ((loaded_whole nt fits).mp got)
    | some op =>
      obtain ⟨inn, ⟨sz, sx, ok⟩, rfl, same⟩ := load_op op
      cases same
      rw [bits_pack] at fits
      rw [loaded_pack] at got
      cases got
      obtain ⟨i, e₁, e₂⟩ := (packed_bytes sx (sz_whole sz) (sz_pos sz) (Nat.le_of_lt ok) fits).mp rfl
      exact .load_pack_val sz.h ok (same_memory alone e) (sz_whole sz) (by rw [spec_size]; exact fits) e₁ e₂

/-! ## Loads of vectors -/

/-- So many bytes and so many bits. -/
theorem bytes_bits {n : Nat} (whole : 8 ∣ n) : 256 ^ (n / 8) = 2 ^ n := by
  obtain ⟨q, rfl⟩ := whole
  rw [Nat.mul_div_cancel_left q (by decide), Nat.pow_mul]

theorem sz_most (sz : Sz) : sz.i ≤ 128 := by obtain ⟨i, ((rfl | rfl) | rfl) | rfl⟩ := sz <;> decide

theorem ratio {a b : Nat} (pos : b ≠ 0) {m : Nat} : ((m : Rat) = (a : Rat) / (b : Rat)) ↔ m * b = a := by
  have pos' : (b : Rat) ≠ 0 := fun h => pos (Rat.natCast_eq_zero_iff.mp h)
  constructor
  · intro h
    have : (m : Rat) * (b : Rat) = (a : Rat) := by rw [h]; exact Rat.div_mul_cancel pos'
    rw [← Rat.natCast_mul] at this
    exact Rat.natCast_inj.mp this
  · intro h
    rw [← h, Rat.natCast_mul]; exact (Rat.mul_div_cancel pos').symm

/-- The integers of `n` bits that a vector has as its lanes. -/
theorem lanes_of_size (sz : Sz) : ∃ jnn : Jnn, sz.i = Spec.jsize jnn := by
  obtain ⟨i, ((rfl | rfl) | rfl) | rfl⟩ := sz
  · exact ⟨.I8, rfl⟩
  · exact ⟨.I16, rfl⟩
  · exact ⟨.I32, rfl⟩
  · exact ⟨.I64, rfl⟩

theorem shape_of_size {jnn : Jnn} {M : Dim} (h : M.i * Spec.jsize jnn = 128) : Shape.X_ok jnn.toLaneType M := by
  show Spec.lsize jnn.toLaneType * M.i = 128; rw [Nat.mul_comm]; exact h

/-- A vector of lanes of integers, by their numbers. -/
theorem lanes_numbers {jnn : Jnn} {M : Dim} (ok : Shape.X_ok jnn.toLaneType M) {ls : List (Lane_ jnn.toLaneType)} {ns : List Nat} (same : ls.map (laneNat _) = ns) (len : ns.length = M.i) {v : V128} :
    Spec.inv_lanes_ (.X jnn.toLaneType M ok) ls = some v ↔ v = BitVec.ofNat 128 (sideBySide (Spec.lsize jnn.toLaneType) ns) := by
  have size : Spec.lsize jnn.toLaneType * M.i = 128 := ok
  refine (inv_lanes_iff jnn ok).trans ?_
  rw [same]
  have l : ls.length = M.i := by rw [← len, ← same, List.length_map]
  have small := sideBySide_lt (b := Spec.lsize jnn.toLaneType) (ns := ns) fun m k => by
    rw [← same] at k; obtain ⟨l, _, rfl⟩ := List.mem_map.mp k; exact lane_small jnn l
  rw [len, Nat.mul_comm, size] at small
  constructor
  · rintro ⟨_, h⟩; rw [← h, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rintro rfl; exact ⟨l, by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]⟩

/-- All lanes the same one. -/
theorem splat_lanes {jnn : Jnn} {M : Dim} (ok : Shape.X_ok jnn.toLaneType M) {l : Lane_ jnn.toLaneType} {n : Nat} (same : laneNat _ l = n) {v : V128} :
    Spec.inv_lanes_ (.X jnn.toLaneType M ok) (List.replicate M.i l) = some v ↔ v = BitVec.ofNat 128 (sideBySide (Spec.lsize jnn.toLaneType) (List.replicate (128 / Spec.lsize jnn.toLaneType) n)) := by
  have size : Spec.lsize jnn.toLaneType * M.i = 128 := ok
  have pos : 0 < Spec.lsize jnn.toLaneType := by cases jnn <;> decide
  have many : 128 / Spec.lsize jnn.toLaneType = M.i := by rw [← size, Nat.mul_div_cancel_left _ pos]
  rw [many]
  have same' : (List.replicate M.i l).map (laneNat _) = List.replicate M.i n := by rw [List.map_replicate, same]
  exact lanes_numbers ok (ls := List.replicate M.i l) same' List.length_replicate

theorem cast_replicate (jnn : Jnn) (n : Nat) (l : uN (Spec.lsize jnn.toLaneType)) (h : List (uN (Spec.lsize jnn.toLaneType)) = List (Lane_ jnn.toLaneType)) :
    cast h (List.replicate n l) = List.replicate n (cast (Lane__of_Jnn jnn).symm l) := by cases jnn <;> rfl

theorem laneNat_cast (jnn : Jnn) (l : uN (Spec.lsize jnn.toLaneType)) (h : uN (Spec.lsize jnn.toLaneType) = Lane_ jnn.toLaneType) : laneNat _ (cast h l) = l.toNat := by cases jnn <;> rfl

theorem splat_cast {jnn : Jnn} {M : Dim} (ok : Shape.X_ok jnn.toLaneType M) {l : uN (Spec.lsize jnn.toLaneType)} {n : Nat} (same : l.toNat = n) {h : List (uN (Spec.lsize jnn.toLaneType)) = List (Lane_ jnn.toLaneType)} {v : V128} :
    Spec.inv_lanes_ (.X jnn.toLaneType M ok) (cast h (List.replicate M.i l)) = some v ↔ v = BitVec.ofNat 128 (sideBySide (Spec.lsize jnn.toLaneType) (List.replicate (128 / Spec.lsize jnn.toLaneType) n)) := by
  have e := cast_replicate jnn M.i l h
  exact (iff_of_eq (congrArg (fun ls => Spec.inv_lanes_ (.X jnn.toLaneType M ok) ls = some v) e)).trans (splat_lanes ok ((laneNat_cast _ _ _).trans same))

theorem laneNats_cast (jnn : Jnn) (ls : List (iN (Spec.jsizenn jnn))) (h : List (iN (Spec.jsizenn jnn)) = List (Lane_ jnn.toLaneType)) : (cast h ls).map (laneNat _) = ls.map BitVec.toNat := by cases jnn <;> rfl

/-- The numbers of `K` bits that stand one behind the other in a memory, each extended. -/
theorem packed_lanes {b : ByteArray} {k K N M : Nat} (sx : Sx) (whole : 8 ∣ K) (pos : 1 ≤ K) (longer : K ≤ N) (fits : k + M * (K / 8) ≤ b.size) {is : List (iN N)} :
    (∃ js : List (iN K), js.length = M ∧ (∀ j n, (j, n) ∈ js.zipIdx → Spec.ibytes_ K j = some (((bytesIn b).drop (k + n * (K / 8))).take (K / 8))) ∧ js.mapM (fun j => Spec.extend__ K N sx j) = some is) ↔
      is = (List.range M).map fun n => BitVec.ofNat N (extendNat K N sx (natAt b (k + n * (K / 8)) (K / 8))) := by
  have size : K = 8 * (K / 8) := by omega
  have here {n : Nat} (less : n < M) : k + n * (K / 8) + K / 8 ≤ b.size := by
    have := Nat.mul_le_mul_right (K / 8) (show n + 1 ≤ M from less)
    rw [Nat.succ_mul] at this; omega
  have small {n : Nat} (less : n < M) : natAt b (k + n * (K / 8)) (K / 8) < 2 ^ K := by
    have := natAt_lt (here less)
    rwa [show 256 ^ (K / 8) = 2 ^ K by conv => rhs; rw [size, Nat.pow_mul]] at this
  have all : ((List.range M).map fun n => BitVec.ofNat K (natAt b (k + n * (K / 8)) (K / 8))).mapM (fun j => Spec.extend__ K N sx j) =
      some ((List.range M).map fun n => BitVec.ofNat N (extendNat K N sx (natAt b (k + n * (K / 8)) (K / 8)))) := by
    rw [List.mapM_map]
    refine mapM_some _ _ _ fun n m => ?_
    have less := List.mem_range.mp m
    show Spec.extend__ K N sx _ = _
    rw [extend_nat pos longer, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (small less)]
  constructor
  · rintro ⟨js, len, each, ext⟩
    have same : js = (List.range M).map fun n => BitVec.ofNat K (natAt b (k + n * (K / 8)) (K / 8)) := by
      apply List.ext_getElem (by simp [len])
      intro n l _
      rw [List.getElem_map, List.getElem_range]
      exact (bytes_there size (here (by omega))).mp (each _ n (by rw [List.mem_zipIdx_iff_getElem?]; exact List.getElem?_eq_getElem l))
    rw [same, all] at ext
    exact (Option.some.inj ext).symm
  · rintro rfl
    refine ⟨_, by simp, fun j n m => ?_, all⟩
    have m : ((List.range M).map fun n => BitVec.ofNat K (natAt b (k + n * (K / 8)) (K / 8)))[n]? = some j := List.mem_zipIdx_iff_getElem?.mp m
    rw [List.getElem?_map, Option.map_eq_some_iff] at m
    obtain ⟨n', e, rfl⟩ := m
    obtain ⟨less, e⟩ := List.getElem?_eq_some_iff.mp e
    rw [List.length_range] at less
    rw [List.getElem_range] at e
    subst e
    exact (bytes_there size (here less)).mpr rfl

/-- Where the lane `n` begins, as the source writes it. -/
theorem lane_place {k n K : Nat} (whole : 8 ∣ K) : Rat.toNat? ((k : Rat) + ((n * K : Nat) : Rat) / 8) = some (k + n * (K / 8)) := by
  obtain ⟨q, rfl⟩ := whole
  have e : ((n * (8 * q) : Nat) : Rat) / 8 = ((n * q : Nat) : Rat) := by
    rw [show n * (8 * q) = n * q * 8 by rw [Nat.mul_comm 8 q, Nat.mul_assoc], Rat.natCast_mul]; exact Rat.mul_div_cancel (by decide : ((8 : Nat) : Rat) ≠ 0)
  rw [e, Nat.mul_div_cancel_left q (by decide), ← Rat.natCast_add]
  generalize k + n * q = m
  simp [Rat.toNat?, Rat.toInt?, Int.toNat?]

/-- What the source asks of a load that extends: half a vector of numbers, and more than one. -/
theorem half_vector {sz : Sz} {M : Dim} {sx : Sx} (h : VLoadOp.SHAPE_X_ok .V128 sz M sx) : sz.i * M.i = 64 ∧ 1 < M.i := by
  obtain ⟨a, b⟩ := h
  have := (ratio (a := 128) (b := 2) (by decide) (m := sz.i * M.i)).mp a
  exact ⟨by omega, b⟩

/-- A rule about each of several lanes says that the memory is there. -/
theorem first_memory {α : Type} {js : List α} (some_ : 1 < js.length) {m? : Option MemInst} {p : MemInst → α → Nat → Prop} (each : ∀ j k, (j, k) ∈ js.zipIdx → ∃ m, m ∈ m? ∧ p m j k) : ∃ m, m? = some m := by
  cases js with
  | nil => simp at some_
  | cons j js => obtain ⟨m, hm, _⟩ := each j 0 (by simp); exact ⟨m, hm⟩

/-- What the rule says of each lane: all the bytes are there, and these are its own. -/
theorem shape_iff {K M k : Nat} (whole : 8 ∣ K) (half : K * M = 64) (many : 1 < M) {m? : Option MemInst} {m : MemInst} (g : m? = some m) {js : List (iN K)} (len : js.length = M) :
    (∀ (j : iN K) (n : Nat), (j, n) ∈ js.zipIdx → ∃ m, m ∈ m? ∧ ∃ i, i ∈ Rat.toNat? ((k : Rat) + ((n * K : Nat) : Rat) / 8) ∧ 8 ∣ K ∧ i + K / 8 ≤ m.BYTES.length ∧ Spec.ibytes_ K j = some ((m.BYTES.drop i).take (K / 8))) ↔
      k + K * M / 8 ≤ m.BYTES.length ∧ ∀ (j : iN K) (n : Nat), (j, n) ∈ js.zipIdx → Spec.ibytes_ K j = some ((m.BYTES.drop (k + n * (K / 8))).take (K / 8)) := by
  have total : K * M / 8 = M * (K / 8) := by
    obtain ⟨q, rfl⟩ := whole
    rw [Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide), Nat.mul_div_cancel_left _ (by decide), Nat.mul_comm]
  subst g
  constructor
  · intro each
    have one {j : iN K} {n : Nat} (h : (j, n) ∈ js.zipIdx) : k + n * (K / 8) + K / 8 ≤ m.BYTES.length ∧ Spec.ibytes_ K j = some ((m.BYTES.drop (k + n * (K / 8))).take (K / 8)) := by
      obtain ⟨m', hm, i, hi, _, a, b⟩ := each j n h
      cases hm
      rw [lane_place whole] at hi; cases hi; exact ⟨a, b⟩
    refine ⟨?_, fun j n h => (one h).2⟩
    have last : (js[M - 1]'(by omega), M - 1) ∈ js.zipIdx := List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem _)
    have := (one last).1
    have e : M * (K / 8) = (M - 1) * (K / 8) + K / 8 := by rw [← Nat.succ_mul]; congr 1; omega
    omega
  · rintro ⟨fits, all⟩ j n h
    have less : n < M := by have := List.mem_zipIdx_iff_getElem?.mp h; have := (List.getElem?_eq_some_iff.mp this).1; simp only at this; omega
    have : (n + 1) * (K / 8) ≤ M * (K / 8) := Nat.mul_le_mul_right _ less
    rw [Nat.succ_mul] at this
    exact ⟨m, rfl, _, lane_place whole, whole, by omega, all j n h⟩

/-- The vector that a load with extension gives. -/
theorem shape_lanes {b : ByteArray} {K k : Nat} {M : Dim} {sx : Sx} {jnn : Jnn} (whole : 8 ∣ K) (pos : 1 ≤ K) (size : Spec.jsizenn jnn = K * 2) (half : K * M.i = 64) (ok : Shape.X_ok jnn.toLaneType M) (fits : k + K * M.i / 8 ≤ b.size) {v : V128} :
    (∃ (js : List (iN K)) (is : List (iN (Spec.jsizenn jnn))), js.length = M.i ∧ (∀ (j : iN K) (n : Nat), (j, n) ∈ js.zipIdx → Spec.ibytes_ K j = some (((bytesIn b).drop (k + n * (K / 8))).take (K / 8))) ∧
        js.mapM (fun j => Spec.extend__ K (Spec.jsizenn jnn) sx j) = some is ∧ Spec.inv_lanes_ (.X jnn.toLaneType M ok) (cast (Lane__of_Jnn_2 jnn) is) = some v) ↔
      v = BitVec.ofNat 128 (sideBySide (2 * K) ((List.range M.i).map fun n => extendNat K (2 * K) sx (natAt b (k + n * (K / 8)) (K / 8)))) := by
  have total : K * M.i / 8 = M.i * (K / 8) := by
    obtain ⟨q, rfl⟩ := whole
    rw [Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide), Nat.mul_div_cancel_left _ (by decide), Nat.mul_comm]
  have wide : Spec.lsize jnn.toLaneType = 2 * K := by rw [Nat.mul_comm]; exact size
  have small {n : Nat} (less : n < M.i) : extendNat K (2 * K) sx (natAt b (k + n * (K / 8)) (K / 8)) < 2 ^ (2 * K) := by
    have here : k + n * (K / 8) + K / 8 ≤ b.size := by
      have := Nat.mul_le_mul_right (K / 8) (show n + 1 ≤ M.i from less)
      rw [Nat.succ_mul] at this; omega
    have := natAt_lt here
    rw [bytes_bits whole] at this
    have more := Nat.pow_le_pow_right (n := 2) (by decide) (show K ≤ 2 * K by omega)
    have half : 2 ^ K = 2 ^ (K - 1) + 2 ^ (K - 1) := by
      have := Nat.pow_succ 2 (K - 1); rw [show (K - 1).succ = K by omega] at this; omega
    cases sx with
    | U => exact Nat.lt_of_lt_of_le this more
    | S => simp only [extendNat]; split <;> omega
  have lanes {is : List (iN (Spec.jsizenn jnn))} := packed_lanes (b := b) (k := k) (M := M.i) sx whole pos (show K ≤ Spec.jsizenn jnn by omega) (by omega) (is := is)
  have numbers : (((List.range M.i).map fun n => BitVec.ofNat (Spec.jsizenn jnn) (extendNat K (Spec.jsizenn jnn) sx (natAt b (k + n * (K / 8)) (K / 8)))).map BitVec.toNat) =
      (List.range M.i).map fun n => extendNat K (2 * K) sx (natAt b (k + n * (K / 8)) (K / 8)) := by
    rw [List.map_map]
    refine List.map_congr_left fun n m => ?_
    simp only [Function.comp, BitVec.toNat_ofNat, show Spec.jsizenn jnn = 2 * K from wide]
    exact Nat.mod_eq_of_lt (small (List.mem_range.mp m))
  have vector : Spec.inv_lanes_ (.X jnn.toLaneType M ok) (cast (Lane__of_Jnn_2 jnn) ((List.range M.i).map fun n => BitVec.ofNat (Spec.jsizenn jnn) (extendNat K (Spec.jsizenn jnn) sx (natAt b (k + n * (K / 8)) (K / 8))))) = some v ↔
      v = BitVec.ofNat 128 (sideBySide (2 * K) ((List.range M.i).map fun n => extendNat K (2 * K) sx (natAt b (k + n * (K / 8)) (K / 8)))) := by
    have := lanes_numbers ok ((laneNats_cast jnn _ (Lane__of_Jnn_2 jnn)).trans numbers) (by simp) (v := v)
    rw [wide] at this
    exact this
  refine Iff.trans ?_ vector
  constructor
  · rintro ⟨js, is, len, each, ext, inv⟩
    cases lanes.mp ⟨js, len, each, ext⟩
    exact inv
  · intro inv
    obtain ⟨js, len, each, ext⟩ := lanes.mpr rfl
    exact ⟨js, _, len, each, ext, inv⟩

/-- Lanes twice as wide as these numbers, of which a vector has more than one. -/
theorem wider_lanes {sz : Sz} {M : Nat} (half : sz.i * M = 64) (many : 1 < M) : ∃ jnn : Jnn, Spec.jsizenn jnn = sz.i * 2 := by
  obtain ⟨i, ((rfl | rfl) | rfl) | rfl⟩ := sz
  · exact ⟨.I16, rfl⟩
  · exact ⟨.I32, rfl⟩
  · exact ⟨.I64, rfl⟩
  · simp only at half; omega

theorem right_vload {vt : VecType} {op : Option (VLoadOp vt)} {x : Idx} {ao : MemArg} (alone : Alone c.store) : Right H P.choices c (.VLOAD vt op x ao) (memory P (.VLOAD vt op x ao) c) := by
  refine right_load alone (x := x) (ao := ao) (n := vloadBytes op) (fun m k => some (.VCONST .V128 (vloaded m.bytes k op))) (fun none_ => ?_) (fun at_ k vs a m h e => ?_) (fun vs z' o r => ?_)
    (fun at_ k a m e over => ?_) fun at_ k a m e fits v g => ?_
  · no_load none_
  · unfold memory
    rw [h]
    simp only [mem?_eq, e, Option.map_some, Option.bind_eq_bind, Option.bind_some, nat?_addr, (memory?_some e).2]
  · cases r with
    | vload_num_oob g over =>
      refine ⟨_, _, _, rfl, rfl, g, fun a m e => .inl ⟨?_, rfl⟩⟩
      obtain rfl := is_memory alone e g
      have := (above_iff (n := 128) (by decide)).mp over
      rwa [spec_size] at this
    | vload_num_val g _ fits bytes =>
      refine ⟨_, _, _, rfl, rfl, g, fun a m e => .inr ?_⟩
      obtain rfl := is_memory alone e g
      rw [spec_size] at fits
      refine ⟨fits, _, rfl, ?_⟩
      rw [(bytes_there (N := 128) (n := 16) rfl fits).mp bytes]; rfl
    | vload_pack_oob h' ok' g over =>
      refine ⟨_, _, _, rfl, rfl, g, fun a m e => .inl ⟨?_, rfl⟩⟩
      obtain rfl := is_memory alone e g
      have half := half_vector ok'
      have := (above_iff (n := _ * _) (by rw [half.1]; decide)).mp over
      rwa [spec_size] at this
    | vload_pack_val h' ok' ok'' len each ext inv size =>
      have half := half_vector ok'
      obtain ⟨m', g⟩ := first_memory (by rw [len]; exact half.2) each
      refine ⟨_, _, _, rfl, rfl, g, fun a m e => .inr ?_⟩
      obtain rfl := is_memory alone e g
      obtain ⟨fits, all⟩ := (shape_iff (sz_whole ⟨_, h'⟩) half.1 half.2 g len).mp each
      rw [spec_size] at fits
      refine ⟨fits, _, rfl, ?_⟩
      rw [(shape_lanes (sz_whole ⟨_, h'⟩) (sz_pos ⟨_, h'⟩) size half.1 ok'' fits).mp ⟨_, _, len, all, ext, inv⟩]; rfl
    | vload_splat_oob h' g over =>
      refine ⟨_, _, _, rfl, rfl, g, fun a m e => .inl ⟨?_, rfl⟩⟩
      obtain rfl := is_memory alone e g
      have := (above_iff (sz_whole ⟨_, h'⟩)).mp over
      rwa [spec_size] at this
    | vload_splat_val h' ok' g _ fits bytes size pos many lane inv =>
      refine ⟨_, _, _, rfl, rfl, g, fun a m e => .inr ?_⟩
      obtain rfl := is_memory alone e g
      rw [spec_size] at fits
      refine ⟨fits, _, rfl, ?_⟩
      subst size
      have number := uN.mk?_eq_some.mp lane
      have small := natAt_lt fits
      have whole := sz_whole ⟨_, h'⟩
      have same := (bytes_there (by have := whole; simp only at this; omega) fits).mp bytes
      rw [bytes_bits whole] at small
      rw [same, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small] at number
      rw [(splat_cast ok' number).mp inv]; rfl
    | vload_zero_oob h' _ g over =>
      refine ⟨_, _, _, rfl, rfl, g, fun a m e => .inl ⟨?_, rfl⟩⟩
      obtain rfl := is_memory alone e g
      have := (above_iff (sz_whole ⟨_, h'⟩)).mp over
      rwa [spec_size] at this
    | vload_zero_val h' _ g _ fits bytes ext =>
      refine ⟨_, _, _, rfl, rfl, g, fun a m e => .inr ?_⟩
      obtain rfl := is_memory alone e g
      rw [spec_size] at fits
      refine ⟨fits, _, rfl, ?_⟩
      rw [(packed_bytes .U (sz_whole ⟨_, h'⟩) (sz_pos ⟨_, h'⟩) (sz_most ⟨_, h'⟩) fits).mpr ⟨_, bytes, ext⟩]; rfl
  · cases op with
    | none => exact .vload_num_oob (same_memory alone e) ((above_iff (n := 128) (by decide)).mpr (by rw [spec_size]; exact over))
    | some op => cases op with
      | SHAPE_X sz M sx ok =>
        have half := half_vector ok
        exact .vload_pack_oob sz.h ok (same_memory alone e) ((above_iff (n := sz.i * M.i) (by rw [half.1]; decide)).mpr (by rw [spec_size]; exact over))
      | SPLAT sz => exact .vload_splat_oob sz.h (same_memory alone e) ((above_iff (sz_whole sz)).mpr (by rw [spec_size]; exact over))
      | ZERO sz ok => exact .vload_zero_oob sz.h ok (same_memory alone e) ((above_iff (sz_whole sz)).mpr (by rw [spec_size]; exact over))
  · cases g
    cases op with
    | none => exact .vload_num_val (same_memory alone e) (by decide) (by rw [spec_size]; exact fits) ((bytes_there (N := 128) (n := 16) rfl fits).mpr rfl)
    | some op => cases op with
      | SHAPE_X sz M sx ok =>
        have half := half_vector ok
        obtain ⟨jnn, size⟩ := wider_lanes half.1 half.2
        have ok' : Shape.X_ok jnn.toLaneType M := by
          show Spec.lsize jnn.toLaneType * M.i = 128
          have size : Spec.lsize jnn.toLaneType = sz.i * 2 := size
          rw [size, Nat.mul_right_comm, half.1]
        obtain ⟨js, is, len, all, ext, inv⟩ := (shape_lanes (sz_whole sz) (sz_pos sz) size half.1 ok' fits).mpr rfl
        exact .vload_pack_val sz.h ok ok' len ((shape_iff (sz_whole sz) half.1 half.2 (same_memory alone e) len).mpr ⟨by rw [spec_size]; exact fits, all⟩) ext inv size
      | SPLAT sz =>
        obtain ⟨jnn, size⟩ := lanes_of_size sz
        obtain ⟨i, h'⟩ := sz
        simp only at size
        subst size
        have whole : 8 ∣ Spec.jsize jnn := sz_whole ⟨_, h'⟩
        have fits : place k + ao.OFFSET.toNat + Spec.jsize jnn / 8 ≤ m.bytes.size := fits
        have small := natAt_lt fits
        rw [bytes_bits whole] at small
        have many : 128 / Spec.jsize jnn * Spec.jsize jnn = 128 := by cases jnn <;> rfl
        let M : Dim := ⟨128 / Spec.jsize jnn, by cases jnn <;> decide⟩
        have ok : Shape.X_ok jnn.toLaneType M := shape_of_size many
        refine .vload_splat_val h' ok (same_memory alone e) whole (by rw [spec_size]; exact fits) ((bytes_there (by omega) fits).mpr rfl) rfl (Nat.ne_of_gt (sz_pos ⟨_, h'⟩))
          ((ratio (a := 128) (Nat.ne_of_gt (sz_pos ⟨_, h'⟩))).mpr many) (uN.mk?_eq_some.mpr rfl) ((splat_cast ok ?_).mpr rfl)
        exact (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt small)
      | ZERO sz ok =>
        obtain ⟨i, e₁, e₂⟩ := (packed_bytes (N := 128) .U (sz_whole sz) (sz_pos sz) (sz_most sz) fits).mp rfl
        exact .vload_zero_val sz.h ok (same_memory alone e) (sz_whole sz) (by rw [spec_size]; exact fits) e₁ e₂

end Wasm.Machine
