import Wasm.Steps.Memories

/-!
# Instructions that write a memory

(spec 016 FR16)
-/

namespace Wasm.Machine

open Steps Types

variable {H : Host} {P : Profile} {c : Config}

/-- The machine with `n` bytes written, as the source says it. -/
theorem with_mem_put (alone : Alone c.store) {x : Idx} {a : Nat} {m : Memory} (e : c.memory? x = some (a, m)) {k n v : Nat} {bs : List Byte} (fits : k + n ≤ m.bytes.size) (same : bs = spelled n v) (vs : List Val) :
    Spec.with_mem c.state x k n bs = some ((c.put vs).withMem a fun bytes => putNat bytes k n v).state := by
  rw [with_mem_eq alone, e]
  simp only [Option.bind_some, ite_eq_left fits, Option.some.injEq]
  have : (c.put vs).memory? x = some (a, m) := e
  rw [state_withMem this]
  simp only [bytes_putNat fits, same]; rfl

theorem with_mem_over (alone : Alone c.store) {x : Idx} {a : Nat} {m : Memory} (e : c.memory? x = some (a, m)) {k n : Nat} {bs : List Byte} (over : ¬ k + n ≤ m.bytes.size) : Spec.with_mem c.state x k n bs = none := by
  rw [with_mem_eq alone, e]
  simp only [Option.bind_some, ite_eq_right over]

theorem with_mem_none (alone : Alone c.store) {x : Idx} (e : c.memory? x = none) {k n : Nat} {bs : List Byte} : Spec.with_mem c.state x k n bs = none := by
  rw [with_mem_eq alone, e]; rfl

/-- What a write changes of the configuration: the store, and the values on the stack. -/
theorem withMem_rest (a : Nat) (f : ByteArray → ByteArray) (vs : List Val) : ((c.put vs).withMem a f).frame.vals = vs ∧ ((c.put vs).withMem a f).frame.code = c.frame.code ∧ ((c.put vs).withMem a f).frame.arity = c.frame.arity ∧
    ((c.put vs).withMem a f).frame.blocks = c.frame.blocks ∧ ((c.put vs).withMem a f).callers = c.callers := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **A store.** On top of the stack is the value, whose bytes are those of the number `v`, and below it the address. -/
theorem right_store {i : Instr} {x : Idx} {ao : MemArg} (alone : Alone c.store) {n : Nat} (bytes : Val → Option Nat) {answer : Option Next}
    (none_ : (∀ (w : Val) (at_ : AddrType) (k : Num_ at_.toNumType) (ws : List Val), c.frame.vals = w :: .CONST at_.toNumType k :: ws → bytes w = none) ∨ c.memory? x = none → answer = none)
    (some_ : ∀ (w : Val) (v : Nat) (at_ : AddrType) (k : Num_ at_.toNumType) (vs : List Val) (a : Nat) (m : Memory), c.frame.vals = w :: .CONST at_.toNumType k :: vs → bytes w = some v → c.memory? x = some (a, m) →
      answer = if place k + ao.OFFSET.toNat + n > m.bytes.size then c.trap .memoryBounds else some (.step ((c.put vs).withMem a fun bytes => putNat bytes (place k + ao.OFFSET.toNat) n v)))
    (only : ∀ vs z' o, Redex H P.choices c.state vs i z' o → ∃ (at_ : AddrType) (k : Num_ at_.toNumType) (w : Val) (v : Nat), vs = [.CONST at_.toNumType k, w] ∧ bytes w = some v ∧
      ((∃ m, Spec.mem c.state x = some m ∧ place k + ao.OFFSET.toNat + n > m.BYTES.length ∧ z' = c.state ∧ o = [.TRAP]) ∨ ∃ bs, bs = spelled n v ∧ Spec.with_mem c.state x (place k + ao.OFFSET.toNat) n bs = some z' ∧ o = []))
    (trap_ : ∀ (at_ : AddrType) (k : Num_ at_.toNumType) (w : Val) (v : Nat) a m, bytes w = some v → c.memory? x = some (a, m) → place k + ao.OFFSET.toNat + n > m.bytes.size → Redex H P.choices c.state [.CONST at_.toNumType k, w] i c.state [.TRAP])
    (each : ∀ (at_ : AddrType) (k : Num_ at_.toNumType) (w : Val) (v : Nat) z', bytes w = some v → Spec.with_mem c.state x (place k + ao.OFFSET.toNat) n (spelled n v) = some z' → Redex H P.choices c.state [.CONST at_.toNumType k, w] i z' []) :
    Right H P.choices c i answer := by
  by_cases shape : ∃ (w : Val) (v : Nat) (at_ : AddrType) (k : Num_ at_.toNumType) (vs : List Val), c.frame.vals = w :: .CONST at_.toNumType k :: vs ∧ bytes w = some v
  · obtain ⟨w, v, at_, k, vs, h, hb⟩ := shape
    cases m : c.memory? x with
    | none =>
      rw [none_ (.inr m)]
      refine right_none fun ws vs' z' o e r => ?_
      obtain ⟨_, _, _, _, _, _, ⟨_, g, _⟩ | ⟨_, _, g, _⟩⟩ := only _ _ _ r
      · have := mem_eq alone x; rw [m] at this; cases this.symm.trans g
      · rw [with_mem_none alone m] at g; cases g
    | some p =>
      obtain ⟨a, m'⟩ := p
      rw [some_ w v at_ k vs a m' h hb m]
      refine right_write (vs := [.CONST at_.toNumType k, w]) (below := vs) h (withMem_rest a _ vs) (fun ws' vs' z' o e r => ?_) (trap_ _ _ _ _ a m' hb m) fun fits => each _ _ _ _ _ hb (with_mem_put alone m fits rfl vs)
      obtain ⟨at', k', w', v', rfl, hb', out⟩ := only _ _ _ r
      rw [h] at e
      generalize hv : Val.CONST at_.toNumType k = u at e
      cases e
      cases hb.symm.trans hb'
      rw [(addr_inj hv).2]
      refine ⟨rfl, ?_⟩
      rcases out with ⟨m'', g, over, rfl, rfl⟩ | ⟨bs, rfl, g, rfl⟩
      · obtain rfl := is_memory alone m g
        rw [spec_size] at over
        exact .inl ⟨over, rfl, rfl⟩
      · by_cases fits : place k' + ao.OFFSET.toNat + n ≤ m'.bytes.size
        · rw [with_mem_put alone m fits rfl ws'] at g
          exact .inr ⟨fits, (Option.some.inj g).symm, rfl⟩
        · rw [with_mem_over alone m fits] at g; cases g
  · rw [none_ (.inl fun w at_ k ws h => by
      cases hb : bytes w with
      | none => rfl
      | some v => exact (shape ⟨w, v, at_, k, ws, h, hb⟩).elim)]
    refine right_none fun ws vs z' o e r => ?_
    obtain ⟨at_, k, w, v, rfl, hb, _⟩ := only _ _ _ r
    exact shape ⟨w, v, at_, k, ws, e, hb⟩

theorem spelt_foldr : ∀ bs : List Byte, bs.foldr (fun b n => b.toNat + 256 * n) 0 = spelt bs
  | [] => rfl
  | b :: bs => by rw [List.foldr_cons, spelt_foldr bs]; rfl

section
attribute [local irreducible] Spec.ibytes_ Spec.fbytes_

/-- The bytes of a number are those that spell its bits. -/
theorem bytes_of_bits {nt : NumType} {n : Num_ nt} {bs : List Byte} (h : Spec.nbytes_ nt n = some bs) : ∃ v, bitsOf nt n = some v ∧ bs = spelled (Spec.size nt / 8) v := by
  have int {N k : Nat} (size : N = 8 * k) {i : iN N} {bs : List Byte} (h : Spec.ibytes_ N i = some bs) : bs = spelled k i.toNat := by
    obtain ⟨l, s⟩ := ibytes_spelt.mp h
    have : bs.length = k := by omega
    rw [← s, ← this, spelled_spelt]
  cases nt with
  | I32 => exact ⟨_, rfl, int (k := 4) rfl h⟩
  | I64 => exact ⟨_, rfl, int (k := 8) rfl h⟩
  | F32 =>
    have h : Spec.fbytes_ 32 n = some bs := h
    obtain ⟨_, e, l⟩ := (Numbers.coded_float Numbers.width_32 (k := 4) rfl).length n
    cases e.symm.trans h
    exact ⟨spelt bs, by simp only [bitsOf, h, Option.map_some, spelt_foldr], by show bs = spelled 4 _; rw [← l, spelled_spelt]⟩
  | F64 =>
    have h : Spec.fbytes_ 64 n = some bs := h
    obtain ⟨_, e, l⟩ := (Numbers.coded_float Numbers.width_64 (k := 8) rfl).length n
    cases e.symm.trans h
    exact ⟨spelt bs, by simp only [bitsOf, h, Option.map_some, spelt_foldr], by show bs = spelled 8 _; rw [← l, spelled_spelt]⟩

/-- And every number has them. -/
theorem nbytes_some {nt : NumType} (n : Num_ nt) : ∃ bs, Spec.nbytes_ nt n = some bs := by
  cases nt with
  | I32 => obtain ⟨bs, h, _⟩ := Numbers.ibytes_isSome (N := 32) (by decide) n; exact ⟨bs, h⟩
  | I64 => obtain ⟨bs, h, _⟩ := Numbers.ibytes_isSome (N := 64) (by decide) n; exact ⟨bs, h⟩
  | F32 => obtain ⟨bs, h, _⟩ := (Numbers.coded_float Numbers.width_32 (k := 4) rfl).length n; exact ⟨bs, h⟩
  | F64 => obtain ⟨bs, h, _⟩ := (Numbers.coded_float Numbers.width_64 (k := 8) rfl).length n; exact ⟨bs, h⟩

/-- The lowest bits of an integer, as bytes. -/
theorem wrapped_bytes {N n : Nat} (whole : 8 ∣ n) {i : iN N} {bs : List Byte} : Spec.ibytes_ n (Spec.wrap__ N n i) = some bs ↔ bs = spelled (n / 8) i.toNat := by
  have size : n = 8 * (n / 8) := by omega
  rw [ibytes_spelt]
  have e : (Spec.wrap__ N n i).toNat = i.toNat % 2 ^ n := by simp [Spec.wrap__]
  rw [e, ← bytes_bits whole]
  constructor
  · rintro ⟨l, s⟩
    exact spelt_inj (by rw [length_spelled]; omega) (by rw [s, spelt_spelled])
  · rintro rfl
    exact ⟨by rw [length_spelled]; exact size.symm, spelt_spelled _ _⟩
end

theorem store_bits {inn : Inn} {op : StoreOp.Inn inn} : storeBits inn.toNumType (some (cast (StoreOp_of_Inn inn) op)) = op.sz.i := by cases inn <;> rfl

theorem store_op {nt : NumType} (op : StoreOp nt) : ∃ (inn : Inn) (op' : StoreOp.Inn inn), nt = inn.toNumType ∧ HEq op (cast (StoreOp_of_Inn inn) op') := by
  cases nt with
  | I32 => exact ⟨.I32, op, rfl, HEq.rfl⟩
  | I64 => exact ⟨.I64, op, rfl, HEq.rfl⟩
  | F32 => exact nomatch op
  | F64 => exact nomatch op

theorem bitsOf_inn {inn : Inn} {n : Num_ inn.toNumType} : bitsOf inn.toNumType n = some (cast (Num__of_Inn_2 inn) n).toNat := by cases inn <;> rfl

/-- spec 016 FR16: `store`, of every type and width. -/
theorem right_store_any {nt : NumType} {op : Option (StoreOp nt)} {x : Idx} {ao : MemArg} (alone : Alone c.store) : Right H P.choices c (.STORE nt op x ao) (memory P (.STORE nt op x ao) c) := by
  have whole_bits {nt : NumType} : storeBits nt none = Spec.size nt := by cases nt <;> rfl
  refine right_store alone (x := x) (ao := ao) (n := storeBits nt op / 8) (fun w => (num? nt w).bind (bitsOf nt)) (fun none_ => ?_) (fun w v at_ k vs a m h hb e => ?_) (fun vs z' o r => ?_)
    (fun at_ k w v a m hb e over => ?_) fun at_ k w v z' hb e => ?_
  · unfold memory
    rcases vals : c.frame.vals with _ | ⟨w, _ | ⟨v, vs⟩⟩
    · rfl
    · rfl
    · simp only [Option.bind_eq_bind]
      rcases none_ with no | m
      · rw [vals] at no
        cases topAddr (v :: vs) with
        | none_ no' => simp only [nat?_none no', Option.bind_none]; cases c.mem? x <;> rfl
        | addr at_ k vs =>
          have : (num? nt w).bind (bitsOf nt) = none := no w at_ k vs rfl
          simp only [this, nat?_addr, Option.bind_some, Option.bind_none]; cases c.mem? x <;> rfl
      · simp only [mem?_eq, m, Option.map_none, Option.bind_none]
  · unfold memory
    rw [h]
    simp only [mem?_eq, e, Option.map_some, Option.bind_eq_bind, Option.bind_some, nat?_addr]
    have hb : (num? nt w).bind (bitsOf nt) = some v := hb
    rw [hb]; rfl
  · cases r with
    | store_num_oob g over =>
      obtain ⟨_, hv⟩ := nbytes_some ‹Num_ nt›
      obtain ⟨v, hb, _⟩ := bytes_of_bits hv
      exact ⟨_, _, _, v, rfl, by rw [num?_const]; exact hb, .inl ⟨_, g, by rw [whole_bits]; exact (above_iff (size_whole nt)).mp over, rfl, rfl⟩⟩
    | store_num_val b _ g =>
      obtain ⟨v, hb, same⟩ := bytes_of_bits b
      exact ⟨_, _, _, v, rfl, by rw [num?_const]; exact hb, .inr ⟨_, rfl, by rw [whole_bits, ← same]; exact g, rfl⟩⟩
    | store_pack_oob h' ok' g over =>
      exact ⟨_, _, _, _, rfl, by rw [num?_const]; exact bitsOf_inn, .inl ⟨_, g, by rw [store_bits]; exact (above_iff (sz_whole ⟨_, h'⟩)).mp over, rfl, rfl⟩⟩
    | store_pack_val h' ok' b _ g =>
      exact ⟨_, _, _, _, rfl, by rw [num?_const]; exact bitsOf_inn, .inr ⟨_, rfl, by rw [store_bits, ← (wrapped_bytes (sz_whole ⟨_, h'⟩)).mp b]; exact g, rfl⟩⟩
  · obtain ⟨n, hn, bits⟩ := Option.bind_eq_some_iff.mp hb
    obtain rfl := num?_some hn
    cases op with
    | none =>
      rw [whole_bits] at over
      exact .store_num_oob (same_memory alone e) ((above_iff (size_whole nt)).mpr (by rw [spec_size]; exact over))
    | some op =>
      obtain ⟨inn, ⟨sz, ok⟩, rfl, same⟩ := store_op op
      cases same
      rw [store_bits] at over
      exact .store_pack_oob sz.h ok (same_memory alone e) ((above_iff (sz_whole sz)).mpr (by rw [spec_size]; exact over))
  · obtain ⟨n, hn, bits⟩ := Option.bind_eq_some_iff.mp hb
    obtain rfl := num?_some hn
    cases op with
    | none =>
      rw [whole_bits] at e
      obtain ⟨bs, hbs⟩ := nbytes_some n
      obtain ⟨v', hb', same⟩ := bytes_of_bits hbs
      cases bits.symm.trans hb'
      rw [← same] at e
      exact .store_num_val hbs (size_whole nt) e
    | some op =>
      obtain ⟨inn, ⟨sz, ok⟩, rfl, same⟩ := store_op op
      cases same
      rw [store_bits] at e
      cases bitsOf_inn.symm.trans bits
      exact .store_pack_val sz.h ok ((wrapped_bytes (sz_whole sz)).mpr rfl) (sz_whole sz) e

/-- spec 016 FR16: `v128.store`. -/
theorem right_vstore {vt : VecType} {x : Idx} {ao : MemArg} (alone : Alone c.store) : Right H P.choices c (.VSTORE vt x ao) (memory P (.VSTORE vt x ao) c) := by
  have all {v : V128} {bs : List Byte} : Spec.vbytes_ .V128 v = some bs ↔ bs = spelled 16 v.toNat := by
    have := wrapped_bytes (N := 128) (n := 128) (by decide) (i := v) (bs := bs)
    rwa [show Spec.wrap__ 128 128 v = v from (by simp [Spec.wrap__])] at this
  refine right_store alone (x := x) (ao := ao) (n := 16) (fun w => match w with | .VCONST _ v => some v.toNat | _ => none) (fun none_ => ?_) (fun w v at_ k vs a m h hb e => ?_) (fun vs z' o r => ?_)
    (fun at_ k w v a m hb e over => ?_) fun at_ k w v z' hb e => ?_
  · unfold memory
    rcases vals : c.frame.vals with _ | ⟨w, _ | ⟨v, vs⟩⟩
    · rfl
    · cases w <;> rfl
    · cases w with
      | VCONST vt' w =>
        simp only [Option.bind_eq_bind]
        rcases none_ with no | m
        · rw [vals] at no
          cases topAddr (v :: vs) with
          | none_ no' => simp only [nat?_none no', Option.bind_none]; cases c.mem? x <;> rfl
          | addr at_ k vs => cases no _ at_ k vs rfl
        · simp only [mem?_eq, m, Option.map_none, Option.bind_none]
      | _ => rfl
  · unfold memory
    rw [h]
    cases w with
    | VCONST vt' w =>
      cases hb
      simp only [mem?_eq, e, Option.map_some, Option.bind_eq_bind, Option.bind_some, nat?_addr]
    | _ => cases hb
  · cases r with
    | vstore_oob g over => exact ⟨_, _, _, _, rfl, rfl, .inl ⟨_, g, (above_iff (n := 128) (by decide)).mp over, rfl, rfl⟩⟩
    | vstore_val b _ g => cases all.mp b; exact ⟨_, _, _, _, rfl, rfl, .inr ⟨_, rfl, g, rfl⟩⟩
  · cases w with
    | VCONST vt' w => exact .vstore_oob (same_memory alone e) ((above_iff (n := 128) (by decide)).mpr (by rw [spec_size]; exact over))
    | _ => cases hb
  · cases w with
    | VCONST vt' w => cases hb; exact .vstore_val (all.mpr rfl) (by decide) e
    | _ => cases hb

/-! ## One lane -/

/-- The shape whose lanes have `n` bits, and how many it has. -/
theorem shape_for (sz : Sz) : ∃ (jnn : Jnn) (M : Dim), sz.i = Spec.jsize jnn ∧ M.i = 128 / sz.i ∧ Shape.X_ok jnn.toLaneType M := by
  obtain ⟨i, ((rfl | rfl) | rfl) | rfl⟩ := sz
  · exact ⟨.I8, ⟨16, by decide⟩, rfl, rfl, rfl⟩
  · exact ⟨.I16, ⟨8, by decide⟩, rfl, rfl, rfl⟩
  · exact ⟨.I32, ⟨4, by decide⟩, rfl, rfl, rfl⟩
  · exact ⟨.I64, ⟨2, by decide⟩, rfl, rfl, rfl⟩

/-- So many lanes as the rules ask for. -/
theorem many_lanes {sz : Sz} {M : Dim} (h : ((M.i : Nat) : Rat) = ((128 : Nat) : Rat) / (sz.i : Rat)) : M.i = 128 / sz.i := by
  have := (ratio (Nat.ne_of_gt (sz_pos sz))).mp h
  rw [← this, Nat.mul_div_cancel _ (sz_pos sz)]

/-- The lane that a store writes, as bytes. -/
theorem lane_bytes_iff {sz : Sz} {jnn : Jnn} {M : Dim} (size : sz.i = Spec.jsize jnn) (ok : Shape.X_ok jnn.toLaneType M) {v : V128} {ls : List (Lane_ jnn.toLaneType)} (h : Spec.lanes_ (.X jnn.toLaneType M ok) v = some ls) {j : Nat} {l : Lane_ jnn.toLaneType}
    (e : ls[j]? = some l) {bs : List Byte} : (∃ n : uN sz.i, uN.mk? sz.i (cast (Lane__of_Jnn jnn) l).toNat = some n ∧ Spec.ibytes_ sz.i n = some bs) ↔ bs = spelled (sz.i / 8) (laneOf sz.i v j) := by
  have whole := sz_whole sz
  have lane : (cast (Lane__of_Jnn jnn) l).toNat = laneOf sz.i v j := by rw [← number_lane, size]; exact lane_at jnn ok h e
  rw [lane]
  have small : laneOf sz.i v j < 2 ^ sz.i := Nat.mod_lt _ (Nat.two_pow_pos _)
  constructor
  · rintro ⟨n, hn, hb⟩
    obtain ⟨l, s⟩ := ibytes_spelt.mp hb
    rw [uN.mk?_eq_some.mp hn] at s
    rw [← s, show sz.i / 8 = bs.length by omega, spelled_spelt]
  · rintro rfl
    refine ⟨BitVec.ofNat _ (laneOf sz.i v j), uN.mk?_eq_some.mpr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]), ibytes_spelt.mpr ⟨by rw [length_spelled]; omega, ?_⟩⟩
    rw [spelt_spelled, bytes_bits whole, BitVec.toNat_ofNat]

/-- **An access with a vector** on top of the stack and the address below it, which gives a value. -/
theorem right_lane {i : Instr} {x : Idx} {ao : MemArg} (alone : Alone c.store) {n : Nat} (out : V128 → Memory → Nat → Option Val) {answer : Option Next}
    (none_ : (∀ (vt : VecType) (w : Vec_ vt) (at_ : AddrType) (k : Num_ at_.toNumType) (ws : List Val), c.frame.vals ≠ .VCONST vt w :: .CONST at_.toNumType k :: ws) ∨ c.memory? x = none → answer = none)
    (some_ : ∀ (w : V128) (at_ : AddrType) (k : Num_ at_.toNumType) (vs : List Val) (a : Nat) (m : Memory), c.frame.vals = .VCONST .V128 w :: .CONST at_.toNumType k :: vs → c.memory? x = some (a, m) →
      answer = if place k + ao.OFFSET.toNat + n > m.bytes.size then c.trap .memoryBounds else (out w m (place k + ao.OFFSET.toNat)).map fun v => .step (c.put (v :: vs)))
    (only : ∀ vs z' o, Redex H P.choices c.state vs i z' o → ∃ (at_ : AddrType) (k : Num_ at_.toNumType) (w : V128) (m : MemInst), vs = [.CONST at_.toNumType k, .VCONST .V128 w] ∧ z' = c.state ∧ Spec.mem c.state x = some m ∧
      ∀ a m', c.memory? x = some (a, m') → (place k + ao.OFFSET.toNat + n > m'.bytes.size ∧ o = [.TRAP] ∨ place k + ao.OFFSET.toNat + n ≤ m'.bytes.size ∧ ∃ v, out w m' (place k + ao.OFFSET.toNat) = some v ∧ o = [v.toInstr]))
    (trap_ : ∀ (at_ : AddrType) (k : Num_ at_.toNumType) (w : V128) a m, c.memory? x = some (a, m) → place k + ao.OFFSET.toNat + n > m.bytes.size → Redex H P.choices c.state [.CONST at_.toNumType k, .VCONST .V128 w] i c.state [.TRAP])
    (each : ∀ (at_ : AddrType) (k : Num_ at_.toNumType) (w : V128) a m, c.memory? x = some (a, m) → place k + ao.OFFSET.toNat + n ≤ m.bytes.size → ∀ v, out w m (place k + ao.OFFSET.toNat) = some v →
      Redex H P.choices c.state [.CONST at_.toNumType k, .VCONST .V128 w] i c.state [v.toInstr]) :
    Right H P.choices c i answer := by
  by_cases shape : ∃ (w : V128) (at_ : AddrType) (k : Num_ at_.toNumType) (vs : List Val), c.frame.vals = .VCONST .V128 w :: .CONST at_.toNumType k :: vs
  · obtain ⟨w, at_, k, vs, h⟩ := shape
    cases m : c.memory? x with
    | none =>
      rw [none_ (.inr m)]
      refine right_none fun ws vs' z' o e r => ?_
      obtain ⟨_, _, _, _, _, _, g, _⟩ := only _ _ _ r
      have := mem_eq alone x; rw [m] at this; cases this.symm.trans g
    | some p =>
      obtain ⟨a, m'⟩ := p
      rw [some_ w at_ k vs a m' h m]
      refine right_read (vs := [.CONST at_.toNumType k, .VCONST .V128 w]) (below := vs) h _ (fun ws' vs' z' o e r => ?_) (trap_ _ _ _ a m' m) (each _ _ _ a m' m)
      obtain ⟨at', k', w', m'', rfl, rfl, g, all⟩ := only _ _ _ r
      rw [h] at e
      generalize hv : Val.CONST at_.toNumType k = u at e
      cases e
      rw [(addr_inj hv).2]
      exact ⟨rfl, rfl, all a m' m⟩
  · rw [none_ (.inl fun vt w at_ k ws h => shape ⟨w, at_, k, ws, h⟩)]
    refine right_none fun ws vs z' o e r => ?_
    obtain ⟨at_, k, w, _, rfl, _⟩ := only _ _ _ r
    exact shape ⟨w, at_, k, ws, e⟩

/-- Without a vector and an address on the stack, or without the memory, the machine has no answer for the access to a lane. -/
macro "no_lane " h:ident : tactic => `(tactic| (
  unfold memory
  rcases vals : Config.frame _ |>.vals with _ | ⟨w, _ | ⟨v, vs⟩⟩
  · rfl
  · cases w <;> rfl
  · cases w with
    | VCONST vt' w =>
      simp only [Option.bind_eq_bind]
      rcases $h:ident with no | m
      · rw [vals] at no
        cases topAddr (v :: vs) with
        | none_ no' => simp only [nat?_none no', Option.bind_none]; cases Config.mem? _ _ <;> rfl
        | addr at_ k vs => exact (no _ _ at_ k vs rfl).elim
      · simp only [mem?_eq, m, Option.map_none, Option.bind_none]
    | _ => rfl))

/-- spec 016 FR16: `v128.storeN_lane`. -/
theorem right_vstore_lane {vt : VecType} {sz : Sz} {x : Idx} {ao : MemArg} {j : LaneIdx} (alone : Alone c.store) : Right H P.choices c (.VSTORE_LANE vt sz x ao j) (memory P (.VSTORE_LANE vt sz x ao j) c) := by
  by_cases there : j.toNat < 128 / sz.i
  · refine right_store alone (x := x) (ao := ao) (n := sz.i / 8) (fun w => match w with | .VCONST _ v => some (laneOf sz.i v j.toNat) | _ => none) (fun none_ => ?_) (fun w v at_ k vs a m h hb e => ?_) (fun vs z' o r => ?_)
      (fun at_ k w v a m hb e over => ?_) fun at_ k w v z' hb e => ?_
    · have none_ : (∀ (vt : VecType) (w : Vec_ vt) (at_ : AddrType) (k : Num_ at_.toNumType) (ws : List Val), c.frame.vals ≠ .VCONST vt w :: .CONST at_.toNumType k :: ws) ∨ c.memory? x = none :=
        none_.imp (fun no vt w at_ k ws h => by cases no _ at_ k ws h) id
      no_lane none_
    · unfold memory
      rw [h]
      cases w with
      | VCONST vt' w =>
        cases hb
        simp only [mem?_eq, e, Option.map_some, Option.bind_eq_bind, Option.bind_some, nat?_addr, ge_iff_le, Nat.not_le_of_lt there, ite_false]
      | _ => cases hb
    · cases r with
      | vstore_lane_oob h' g over => exact ⟨_, _, _, _, rfl, rfl, .inl ⟨_, g, (above_iff (sz_whole ⟨_, h'⟩)).mp over, rfl, rfl⟩⟩
      | vstore_lane_val h' ok size _ many lanes lane number bytes _ g => 
        cases (lane_bytes_iff (sz := ⟨_, h'⟩) size ok lanes lane).mp ⟨_, number, bytes⟩
        exact ⟨_, _, _, _, rfl, rfl, .inr ⟨_, rfl, g, rfl⟩⟩
    · cases w with
      | VCONST vt' w => exact .vstore_lane_oob sz.h (same_memory alone e) ((above_iff (sz_whole sz)).mpr (by rw [spec_size]; exact over))
      | _ => cases hb
    · cases w with
      | VCONST vt' w =>
        cases hb
        obtain ⟨jnn, M, size, many, ok⟩ := shape_for sz
        obtain ⟨ls, lanes, len⟩ := Numbers.lanes_isSome (.X jnn.toLaneType M ok) w
        have less : j.toNat < ls.length := by rw [len]; show _ < M.i; rw [many]; exact there
        obtain ⟨n, number, bytes⟩ := (lane_bytes_iff size ok lanes (List.getElem?_eq_getElem less)).mpr rfl
        exact .vstore_lane_val sz.h ok size (Nat.ne_of_gt (sz_pos sz)) ((ratio (a := 128) (Nat.ne_of_gt (sz_pos sz))).mpr (by rw [many]; exact Nat.div_mul_cancel (by obtain ⟨_, ((rfl | rfl) | rfl) | rfl⟩ := sz <;> decide))) lanes
          (List.getElem?_eq_getElem less) number bytes (sz_whole sz) e
      | _ => cases hb
  · refine right_lane alone (x := x) (ao := ao) (n := sz.i / 8) (fun _ _ _ => none) (fun none_ => ?_) (fun w at_ k vs a m h e => ?_) (fun vs z' o r => ?_) (fun at_ k w a m e over => ?_) fun at_ k w a m e fits v got => ?_
    · no_lane none_
    · unfold memory
      rw [h]
      simp only [mem?_eq, e, Option.map_some, Option.bind_eq_bind, Option.bind_some, nat?_addr, ge_iff_le, Nat.le_of_not_lt there, ite_true]; rfl
    · cases r with
      | vstore_lane_oob h' g over =>
        refine ⟨_, _, _, _, rfl, rfl, g, fun a m e => .inl ⟨?_, rfl⟩⟩
        obtain rfl := is_memory alone e g
        have := (above_iff (sz_whole ⟨_, h'⟩)).mp over
        rwa [spec_size] at this
      | vstore_lane_val h' ok size _ many lanes lane number bytes _ g =>
        obtain ⟨_, lanes', len⟩ := Numbers.lanes_isSome (.X _ _ ok) _
        cases lanes.symm.trans lanes'
        have less := (List.getElem?_eq_some_iff.mp lane).1
        have := many_lanes (sz := ⟨_, h'⟩) many
        rw [len] at less
        exact (there (Nat.lt_of_lt_of_eq less this)).elim
    · exact .vstore_lane_oob sz.h (same_memory alone e) ((above_iff (sz_whole sz)).mpr (by rw [spec_size]; exact over))
    · cases got

/-- A vector with another lane. -/
theorem lane_set {sz : Sz} {jnn : Jnn} {M : Dim} (size : sz.i = Spec.jsize jnn) (ok : Shape.X_ok jnn.toLaneType M) {v w : V128} {ls : List (Lane_ jnn.toLaneType)} (h : Spec.lanes_ (.X jnn.toLaneType M ok) v = some ls) {j n : Nat} (less : j < ls.length)
    {l : Lane_ jnn.toLaneType} (number : laneNat _ l = n) : Spec.inv_lanes_ (.X jnn.toLaneType M ok) (ls.set j l) = some w ↔ w = BitVec.ofNat 128 (v.toNat - laneOf sz.i v j * 2 ^ (j * sz.i) + n * 2 ^ (j * sz.i)) := by
  obtain ⟨len, whole⟩ := (inv_lanes_iff jnn ok).mp (Numbers.lanes_iff.mp h)
  have lane := lane_at jnn ok h (List.getElem?_eq_getElem less)
  have change := sideBySide_set (b := Spec.lsize jnn.toLaneType) (m := n) (show (ls.map (laneNat _))[j]? = some (laneNat _ ls[j]) by simp [less])
  have same : (ls.set j l).map (laneNat _) = (ls.map (laneNat _)).set j n := by rw [List.map_set, number]
  have e : sideBySide (Spec.lsize jnn.toLaneType) ((ls.map (laneNat _)).set j n) = v.toNat - laneOf sz.i v j * 2 ^ (j * sz.i) + n * 2 ^ (j * sz.i) := by
    rw [lane] at change
    have size : Spec.lsize jnn.toLaneType = sz.i := size.symm
    rw [size] at change whole ⊢
    have part : laneOf sz.i v j * 2 ^ (j * sz.i) ≤ v.toNat :=
      Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mod_le _ _)) (Nat.div_mul_le_self _ _)
    omega
  refine (lanes_numbers ok same (by simpa using len)).trans ?_
  rw [e]

/-- spec 016 FR16: `v128.loadN_lane`. -/
theorem right_vload_lane {vt : VecType} {sz : Sz} {x : Idx} {ao : MemArg} {j : LaneIdx} (alone : Alone c.store) : Right H P.choices c (.VLOAD_LANE vt sz x ao j) (memory P (.VLOAD_LANE vt sz x ao j) c) := by
  have whole := sz_whole sz
  refine right_lane alone (x := x) (ao := ao) (n := sz.i / 8) (fun w m k => if j.toNat ≥ 128 / sz.i then none else
      some (.VCONST .V128 (BitVec.ofNat 128 (w.toNat - laneOf sz.i w j.toNat * 2 ^ (j.toNat * sz.i) + natAt m.bytes k (sz.i / 8) * 2 ^ (j.toNat * sz.i)))))
    (fun none_ => ?_) (fun w at_ k vs a m h e => ?_) (fun vs z' o r => ?_) (fun at_ k w a m e over => ?_) fun at_ k w a m e fits v got => ?_
  · no_lane none_
  · unfold memory
    rw [h]
    simp only [mem?_eq, e, Option.map_some, Option.bind_eq_bind, Option.bind_some, nat?_addr, (memory?_some e).2]
    split
    · rfl
    · split <;> rfl
  · cases r with
    | vload_lane_oob h' g over =>
      refine ⟨_, _, _, _, rfl, rfl, g, fun a m e => .inl ⟨?_, rfl⟩⟩
      obtain rfl := is_memory alone e g
      have := (above_iff (sz_whole ⟨_, h'⟩)).mp over
      rwa [spec_size] at this
    | vload_lane_val h' ok g _ fits bytes size _ many lanes less number inv =>
      refine ⟨_, _, _, _, rfl, rfl, g, fun a m e => .inr ?_⟩
      obtain rfl := is_memory alone e g
      rw [spec_size] at fits
      obtain ⟨_, lanes', len⟩ := Numbers.lanes_isSome (.X _ _ ok) _
      cases lanes.symm.trans lanes'
      have there := Nat.lt_of_lt_of_eq (by rw [len] at less; exact less) (many_lanes (sz := ⟨_, h'⟩) many)
      refine ⟨fits, _, ite_eq_right (Nat.not_le_of_lt there), ?_⟩
      have small := natAt_lt fits
      rw [bytes_bits (sz_whole ⟨_, h'⟩)] at small
      have read := (bytes_there (n := _ / 8) (by have := sz_whole ⟨_, h'⟩; simp only at this; omega) fits).mp bytes
      have number := uN.mk?_eq_some.mp number
      rw [read, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small] at number
      have := (lane_set (sz := ⟨_, h'⟩) size ok lanes less ((laneNat_cast _ _ _).trans number)).mp inv
      rw [this]; rfl
  · exact .vload_lane_oob sz.h (same_memory alone e) ((above_iff (sz_whole sz)).mpr (by rw [spec_size]; exact over))
  · split at got
    · cases got
    · next there =>
      cases got
      obtain ⟨jnn, M, size, many, ok⟩ := shape_for sz
      obtain ⟨ls, lanes, len⟩ := Numbers.lanes_isSome (.X jnn.toLaneType M ok) w
      have less : j.toNat < ls.length := by rw [len]; show _ < M.i; rw [many]; omega
      have small := natAt_lt fits
      rw [bytes_bits whole] at small
      have width : Spec.lsize jnn.toLaneType = sz.i := size.symm
      let l : uN (Spec.lsize jnn.toLaneType) := BitVec.ofNat _ (natAt m.bytes (place k + ao.OFFSET.toNat) (sz.i / 8))
      have number : l.toNat = natAt m.bytes (place k + ao.OFFSET.toNat) (sz.i / 8) := by show (BitVec.ofNat _ _).toNat = _; rw [BitVec.toNat_ofNat, width, Nat.mod_eq_of_lt small]
      refine .vload_lane_val (k := BitVec.ofNat _ (natAt m.bytes (place k + ao.OFFSET.toNat) (sz.i / 8))) sz.h ok (c_2 := l) (same_memory alone e) whole (by rw [spec_size]; exact fits) ((bytes_there (by omega) fits).mpr rfl) size (Nat.ne_of_gt (sz_pos sz))
        ((ratio (a := 128) (Nat.ne_of_gt (sz_pos sz))).mpr (by rw [many]; exact Nat.div_mul_cancel (by obtain ⟨_, ((rfl | rfl) | rfl) | rfl⟩ := sz <;> decide))) lanes less
        (uN.mk?_eq_some.mpr (by rw [number, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small])) ((lane_set size ok lanes less ((laneNat_cast _ _ _).trans number)).mpr rfl)

end Wasm.Machine
