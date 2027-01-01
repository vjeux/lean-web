import Wasm.Steps.Throws
import Wasm.Steps.Stores

/-!
# Atomic instructions on memories that nobody shares, and what is left

(spec 016 FR16)
-/

namespace Wasm.Machine

open Steps Types

variable {H : Host} {P : Profile} {c : Config}

/-! ## Values in the code -/

/-- A value in the code is on the stack already, and no step is between both. -/
theorem does_value {P : Choices} (v : Val) : Reaches H P (c.taking v.toInstr) (some (.step (c.put (v :: c.frame.vals)))) := by
  show Must H P _ _
  exact (congrArg (fun D => Must H P D (c.put (v :: c.frame.vals)).spec) (value_next (c := c) c.frame.vals v c.frame.code)).mpr .here

/-! ## `local.tee` -/

theorem plain_local_tee {x : Idx} : Plain (.LOCAL_TEE x) := ⟨rfl, by simp, fun b m => by cases b <;> simp [Around.wrap]⟩
theorem plain_local_set {x : Idx} : Plain (.LOCAL_SET x) := ⟨rfl, by simp, fun b m => by cases b <;> simp [Around.wrap]⟩

/-- spec 016 FR16: `local.tee`, which the rules say by `local.set`. -/
theorem does_local_tee {x : Idx} : Does H P.choices (c.taking (.LOCAL_TEE x)) (exec P (.LOCAL_TEE x) c) := by
  cases e : c.frame.vals with
  | nil =>
    have step : exec P (.LOCAL_TEE x) c = none := by obtain ⟨s, ⟨ar, lo, ho, bl, va, co⟩, ca, de⟩ := c; cases e; rfl
    rw [step]
    refine does_nothing plain_local_tee fun ws vs z' o e' r => ?_
    rw [e] at e'; cases r; simp at e'
  | cons v vs =>
    have second := (right_local_set (H := H) (P := P) (c := c.with_ (v :: v :: vs) c.frame.code) (x := x)).does plain_local_set
    have step : exec P (.LOCAL_SET x) (c.with_ (v :: v :: vs) c.frame.code) = exec P (.LOCAL_TEE x) c := by obtain ⟨s, ⟨ar, lo, ho, bl, va, co⟩, ca, de⟩ := c; cases e; rfl
    have later : Later (exec P (.LOCAL_TEE x) c) := by
      rw [← step]
      show Later (if _ then _ else _)
      split <;> trivial
    refine does_one plain_local_tee (ws := vs) (vs := [v]) (z' := c.state) (o := [v.toInstr, v.toInstr, .LOCAL_SET x]) e (.local_tee _) (fun ws' vs' z' o e' r => ?_) ?_ later
    · rw [e] at e'
      cases r
      cases e'; exact ⟨rfl, rfl, rfl⟩
    · rw [step] at second
      exact Does.reaches <| (congrArg (fun C => Does H P.choices C (exec P (.LOCAL_TEE x) c)) (next_instr (c := c) (vals := v :: v :: vs) (rs := [v, v]) (below := vs) (is := []) (code := c.frame.code) rfl)).mp second

/-! ## Two numbers as one -/

theorem right_two {i : Instr} {nt : NumType} {vs below : List Val} (e : c.frame.vals = vs.reverse ++ below) (r? : Option (Num_ nt × Num_ nt))
    (only : ∀ ws' vs' z' o, c.frame.vals = vs'.reverse ++ ws' → Redex H P.choices c.state vs' i z' o → ws' = below ∧ z' = c.state ∧ ∃ r, r? = some r ∧ o = [.CONST nt r.1, .CONST nt r.2])
    (each : ∀ r, r? = some r → Redex H P.choices c.state vs i c.state [.CONST nt r.1, .CONST nt r.2]) : Right H P.choices c i (r?.map fun r => .step (c.put (.CONST nt r.2 :: .CONST nt r.1 :: below))) := by
  cases r? with
  | none => exact right_none fun ws vs z' o e' r => by obtain ⟨-, -, v, h, -⟩ := only _ _ _ _ e' r; cases h
  | some r =>
    refine right_one (rs := [.CONST nt r.1, .CONST nt r.2]) e (each r rfl) (fun ws' vs' z' o e' r' => ?_) rfl rfl
    obtain ⟨rfl, rfl, v', h, rfl⟩ := only _ _ _ _ e' r'
    cases h; exact ⟨rfl, rfl, rfl⟩

/-- Four numbers of a type on top of a stack. -/
theorem num?_iff {nt : NumType} {v : Val} {n : Num_ nt} : num? nt v = some n ↔ v = .CONST nt n := ⟨num?_some, fun h => by rw [h, num?_const]⟩

theorem right_extwideop {nt : NumType} {op : ExtWideop_ nt} : Right H P.choices c (.EXTWIDEOP nt op) (exec P (.EXTWIDEOP nt op) c) := by
  have step : exec P (.EXTWIDEOP nt op) c = match c.frame.vals with
      | v_2 :: v_1 :: vs => (num? nt v_1).bind fun n_1 => (num? nt v_2).bind fun n_2 => (Spec.extwideop__ nt op n_1 n_2).map fun r => .step (c.put (.CONST nt r.2 :: .CONST nt r.1 :: vs))
      | _ => none := by
    obtain ⟨s, ⟨ar, lo, ho, bl, va, co⟩, ca, de⟩ := c
    rcases va with _ | ⟨v_2, _ | ⟨v_1, vs⟩⟩
    · rfl
    · rfl
    · show (num? nt v_1).bind _ = (num? nt v_1).bind _
      cases num? nt v_1 with
      | none => rfl
      | some n_1 =>
        show (num? nt v_2).bind _ = (num? nt v_2).bind _
        cases num? nt v_2 with
        | none => rfl
        | some n_2 => show (Spec.extwideop__ nt op n_1 n_2).bind _ = (Spec.extwideop__ nt op n_1 n_2).map _; cases Spec.extwideop__ nt op n_1 n_2 <;> rfl
  rw [step]
  generalize h : c.frame.vals = vals
  cases topNums nt vals with
  | none_ no why =>
    have : (match vals with
      | v_2 :: v_1 :: vs => (num? nt v_1).bind fun n_1 => (num? nt v_2).bind fun n_2 => (Spec.extwideop__ nt op n_1 n_2).map fun r => Next.step (c.put (.CONST nt r.2 :: .CONST nt r.1 :: vs))
      | _ => none) = none := by
      rcases vals with _ | ⟨v_2, _ | ⟨v_1, vs⟩⟩
      · rfl
      · rfl
      · rcases why v_2 v_1 vs rfl with e | e
        · simp only [e, Option.bind_none]
        · simp only [e, Option.bind_none]; cases num? nt v_1 <;> rfl
    rw [this]
    refine right_none fun ws vs' z' o e' r => ?_
    rw [h] at e'
    cases r; exact no _ _ _ e'
  | nums n_2 n_1 vs =>
    simp only [num?_const, Option.bind_some]
    refine right_two (vs := [.CONST nt n_1, .CONST nt n_2]) (below := vs) (by simpa using h) (Spec.extwideop__ nt op n_1 n_2) (fun ws' vs' z' o e' r => ?_) fun r e => .extwideop _ e
    rw [h] at e'
    cases r with | extwideop _ e => cases e'; exact ⟨rfl, rfl, _, e, rfl⟩

theorem right_wideop {nt : NumType} {op : Wideop_ nt} : Right H P.choices c (.WIDEOP nt op) (exec P (.WIDEOP nt op) c) := by
  let answer : List Val → Option Next := fun vals => match vals with
    | v_4 :: v_3 :: v_2 :: v_1 :: vs => (num? nt v_1).bind fun n_1 => (num? nt v_2).bind fun n_2 => (num? nt v_3).bind fun n_3 => (num? nt v_4).bind fun n_4 =>
      (Spec.wideop__ nt op n_1 n_2 n_3 n_4).map fun r => .step (c.put (.CONST nt r.2 :: .CONST nt r.1 :: vs))
    | _ => none
  have step : exec P (.WIDEOP nt op) c = answer c.frame.vals := by
    obtain ⟨s, ⟨ar, lo, ho, bl, va, co⟩, ca, de⟩ := c
    rcases va with _ | ⟨v_4, _ | ⟨v_3, _ | ⟨v_2, _ | ⟨v_1, vs⟩⟩⟩⟩
    · rfl
    · rfl
    · rfl
    · rfl
    · show (num? nt v_1).bind _ = (num? nt v_1).bind _
      cases num? nt v_1 with
      | none => rfl
      | some n_1 =>
        show (num? nt v_2).bind _ = (num? nt v_2).bind _
        cases num? nt v_2 with
        | none => rfl
        | some n_2 =>
          show (num? nt v_3).bind _ = (num? nt v_3).bind _
          cases num? nt v_3 with
          | none => rfl
          | some n_3 =>
            show (num? nt v_4).bind _ = (num? nt v_4).bind _
            cases num? nt v_4 with
            | none => rfl
            | some n_4 => show (Spec.wideop__ nt op n_1 n_2 n_3 n_4).bind _ = (Spec.wideop__ nt op n_1 n_2 n_3 n_4).map _; cases Spec.wideop__ nt op n_1 n_2 n_3 n_4 <;> rfl
  rw [step]
  generalize h : c.frame.vals = vals
  by_cases shape : ∃ n_1 n_2 n_3 n_4 vs, vals = .CONST nt n_4 :: .CONST nt n_3 :: .CONST nt n_2 :: .CONST nt n_1 :: vs
  · obtain ⟨n_1, n_2, n_3, n_4, vs, rfl⟩ := shape
    simp only [answer, num?_const, Option.bind_some]
    refine right_two (vs := [.CONST nt n_1, .CONST nt n_2, .CONST nt n_3, .CONST nt n_4]) (below := vs) (by simpa using h) (Spec.wideop__ nt op n_1 n_2 n_3 n_4) (fun ws' vs' z' o e' r => ?_) fun r e => .wideop _ e
    rw [h] at e'
    cases r with | wideop _ e => cases e'; exact ⟨rfl, rfl, _, e, rfl⟩
  · have : answer vals = none := by
      rcases vals with _ | ⟨v_4, _ | ⟨v_3, _ | ⟨v_2, _ | ⟨v_1, vs⟩⟩⟩⟩
      · rfl
      · rfl
      · rfl
      · rfl
      · simp only [answer]
        cases e₁ : num? nt v_1 with
        | none => rfl
        | some n_1 => cases e₂ : num? nt v_2 with
          | none => rfl
          | some n_2 => cases e₃ : num? nt v_3 with
            | none => rfl
            | some n_3 => cases e₄ : num? nt v_4 with
              | none => rfl
              | some n_4 => exact (shape ⟨n_1, n_2, n_3, n_4, vs, by rw [num?_some e₁, num?_some e₂, num?_some e₃, num?_some e₄]⟩).elim
    rw [this]
    refine right_none fun ws vs' z' o e' r => ?_
    rw [h] at e'
    cases r; exact shape ⟨_, _, _, _, _, e'⟩

/-! ## Atomic accesses -/

/-- The widths that an access can have. -/
def Width (n : Nat) : Prop := n = 8 ∨ n = 16 ∨ n = 32 ∨ n = 64

theorem Width.whole {n : Nat} (w : Width n) : 8 ∣ n := by rcases w with rfl | rfl | rfl | rfl <;> decide
theorem width_inn (inn : Inn) : Width (Spec.size inn.toNumType) := by cases inn <;> simp [Width, AddrType.toNumType, Spec.size]

theorem aligned_iff {i n : Nat} (w : Width n) : Spec.aligned i n = true ↔ i % (n / 8) = 0 := by
  unfold Spec.aligned
  rcases w with rfl | rfl | rfl | rfl <;> split <;> simp <;> omega

/-- The bits that an atomic instruction with these integers reads and writes. -/
theorem atomic_bits {inn : Inn} (op : Option (StoreOp inn.toNumType)) : Spec.atomicsize inn.toNumType op = some (storeBits inn.toNumType op) ∧ Width (storeBits inn.toNumType op) := by
  cases op with
  | none => exact ⟨by cases inn <;> rfl, by cases inn <;> simp [Width, storeBits, AddrType.toNumType, Spec.size]⟩
  | some op => cases inn <;> (obtain ⟨⟨i, h⟩, ok⟩ := op; refine ⟨rfl, ?_⟩; show Width i; rcases h with ((h | h) | h) | h <;> simp [Width, h])

theorem inn?_iff {nt : NumType} {inn : Inn} : inn? nt = some inn ↔ nt = inn.toNumType := by cases nt <;> cases inn <;> simp [inn?, AddrType.toNumType]

theorem inn?_of (inn : Inn) : inn? inn.toNumType = some inn := inn?_iff.mpr rfl

theorem natOf_iff {inn : Inn} {v : Val} {n : Nat} : natOf inn.toNumType v = some n ↔ ∃ i : Num_ inn.toNumType, v = .CONST inn.toNumType i ∧ n = (cast (Num__of_Inn_2 inn) i).toNat := by
  constructor
  · intro h
    cases v with
    | CONST nt i => cases nt <;> cases inn <;> first | (cases h; exact ⟨i, rfl, rfl⟩) | cases h
    | _ => cases h
  · rintro ⟨i, rfl, rfl⟩; cases inn <;> rfl

theorem natOf_float {nt : NumType} (h : inn? nt = none) (v : Val) : natOf nt v = none := by
  cases nt with
  | I32 => cases h
  | I64 => cases h
  | F32 | F64 => cases v with
    | CONST nt i => cases nt <;> rfl
    | _ => rfl

/-- **An atomic access.** On the stack are its operands and below them the address. The rules ask whether the address fits the width, and then whether the bytes are there. -/
theorem right_access {i : Instr} {x : Idx} {ao : MemArg} {bits : Nat} (alone : Alone c.store) {α : Type} (operands : List Val → Option α) (count : Nat) {answer : List Val → Option Next}
    (then_ : List Val → α → MemAddr → Nat → Option Next) (at_ : α → Memory → Nat → Option (Option Val × Option Nat))
    (short : ∀ vals, vals.length < count + 1 → answer vals = none)
    (long : ∀ ops v vs, ops.length = count → answer (ops ++ v :: vs) = access c x ao bits (operands ops) v (then_ vs))
    (same : ∀ vs w a m i, c.store.mems[a]? = some m → then_ vs w a i = (at_ w m i).map fun r =>
      .step (match r.2 with | some n => (c.put (r.1.toList ++ vs)).withMem a fun bytes => putNat bytes i (bits / 8) n | none => c.put (r.1.toList ++ vs)))
    (unaligned : ∀ ops w (t : AddrType) (k : Num_ t.toNumType), ops.length = count → operands ops = some w → (place k + ao.OFFSET.toNat) % (bits / 8) ≠ 0 → Redex H P.choices c.state (.CONST t.toNumType k :: ops.reverse) i c.state [.TRAP])
    (outside : ∀ ops w (t : AddrType) (k : Num_ t.toNumType) a m, ops.length = count → operands ops = some w → c.memory? x = some (a, m) → place k + ao.OFFSET.toNat + bits / 8 > m.bytes.size → Redex H P.choices c.state (.CONST t.toNumType k :: ops.reverse) i c.state [.TRAP])
    (inside : ∀ ops w (t : AddrType) (k : Num_ t.toNumType) a m r z', ops.length = count → operands ops = some w → (place k + ao.OFFSET.toNat) % (bits / 8) = 0 → c.memory? x = some (a, m) → place k + ao.OFFSET.toNat + bits / 8 ≤ m.bytes.size →
      at_ w m (place k + ao.OFFSET.toNat) = some r → (match r.2 with | some n => Spec.with_mem c.state x (place k + ao.OFFSET.toNat) (bits / 8) (spelled (bits / 8) n) = some z' | none => z' = c.state) →
      Redex H P.choices c.state (.CONST t.toNumType k :: ops.reverse) i z' (valueCode r.1.toList))
    (only : ∀ vs z' o, Redex H P.choices c.state vs i z' o → ∃ ops w, ∃ (t : AddrType) (k : Num_ t.toNumType), vs = .CONST t.toNumType k :: ops.reverse ∧ ops.length = count ∧ operands ops = some w ∧
      (z' = c.state ∧ o = [.TRAP] ∧ ((place k + ao.OFFSET.toNat) % (bits / 8) ≠ 0 ∨ ∃ m, Spec.mem c.state x = some m ∧ place k + ao.OFFSET.toNat + bits / 8 > m.BYTES.length) ∨
       (place k + ao.OFFSET.toNat) % (bits / 8) = 0 ∧ ∃ r, o = valueCode r.1.toList ∧ (∀ a m, c.memory? x = some (a, m) → at_ w m (place k + ao.OFFSET.toNat) = some r) ∧
        ((∃ n, r.2 = some n ∧ Spec.with_mem c.state x (place k + ao.OFFSET.toNat) (bits / 8) (spelled (bits / 8) n) = some z') ∨ r.2 = none ∧ z' = c.state ∧ ∃ m, Spec.mem c.state x = some m ∧ place k + ao.OFFSET.toNat + bits / 8 ≤ m.BYTES.length))) :
    Right H P.choices c i (answer c.frame.vals) := by
  -- What a rule takes is what is on top of the stack.
  have match_ {ops ops' : List Val} {v v' : Val} {vs ws : List Val} (l : ops.length = count) (l' : ops'.length = count) (e : ops ++ v :: vs = (v' :: ops'.reverse).reverse ++ ws) : ops' = ops ∧ v' = v ∧ ws = vs := by
    have e : ops ++ v :: vs = ops' ++ v' :: ws := by simpa using e
    obtain ⟨e₁, e₂⟩ := List.append_inj e (l.trans l'.symm)
    obtain ⟨e₂, e₃⟩ := List.cons.inj e₂
    exact ⟨e₁.symm, e₂.symm, e₃.symm⟩
  generalize h : c.frame.vals = vals
  by_cases less : vals.length < count + 1
  · rw [short vals less]
    refine right_none fun ws vs z' o e r => ?_
    obtain ⟨ops, _, _, _, rfl, l, _⟩ := only _ _ _ r
    have := congrArg List.length (h.symm.trans e)
    simp only [List.length_append, List.length_reverse, List.length_cons, l] at this
    omega
  obtain ⟨ops, v, vs, rfl, l⟩ : ∃ ops v vs, vals = ops ++ v :: vs ∧ ops.length = count := by
    refine ⟨vals.take count, vals[count]'(by omega), vals.drop (count + 1), ?_, by rw [List.length_take]; omega⟩
    rw [List.getElem_cons_drop, List.take_append_drop]
  rw [long ops v vs l]
  unfold access
  cases op : operands ops with
  | none =>
    refine right_none fun ws vs' z' o e r => ?_
    obtain ⟨ops', _, _, _, rfl, l', op', _⟩ := only _ _ _ r
    obtain ⟨rfl, _, _⟩ := match_ l l' (h.symm.trans e)
    cases op.symm.trans op'
  | some w =>
    simp only [Option.bind_eq_bind, Option.bind_some]
    unfold atomicPlace
    cases top : topAddr (v :: vs) with
    | none_ no =>
      rw [nat?_none no]
      refine right_none fun ws vs' z' o e r => ?_
      obtain ⟨ops', _, t, k, rfl, l', _⟩ := only _ _ _ r
      obtain ⟨_, rfl, rfl⟩ := match_ l l' (h.symm.trans e)
      exact no t k _ rfl
    | addr t k vs =>
      simp only [nat?_addr, Option.bind_eq_bind, Option.bind_some]
      -- What a rule for these values says.
      have only' {ws vs' : List Val} {z' : State} {o : List Instr} (e : c.frame.vals = vs'.reverse ++ ws) (r : Redex H P.choices c.state vs' i z' o) : ws = vs ∧
          (z' = c.state ∧ o = [.TRAP] ∧ ((place k + ao.OFFSET.toNat) % (bits / 8) ≠ 0 ∨ ∃ m, Spec.mem c.state x = some m ∧ place k + ao.OFFSET.toNat + bits / 8 > m.BYTES.length) ∨
           (place k + ao.OFFSET.toNat) % (bits / 8) = 0 ∧ ∃ r, o = valueCode r.1.toList ∧ (∀ a m, c.memory? x = some (a, m) → at_ w m (place k + ao.OFFSET.toNat) = some r) ∧
            ((∃ n, r.2 = some n ∧ Spec.with_mem c.state x (place k + ao.OFFSET.toNat) (bits / 8) (spelled (bits / 8) n) = some z') ∨ r.2 = none ∧ z' = c.state ∧ ∃ m, Spec.mem c.state x = some m ∧ place k + ao.OFFSET.toNat + bits / 8 ≤ m.BYTES.length)) := by
        obtain ⟨ops', w', t', k', rfl, l', op', out⟩ := only _ _ _ r
        obtain ⟨rfl, hv, rfl⟩ := match_ l l' (h.symm.trans e)
        cases op.symm.trans op'
        rw [(addr_inj hv).2] at out
        exact ⟨rfl, out⟩
      generalize at_place : place k + ao.OFFSET.toNat = j at only'
      have here : c.frame.vals = (Val.CONST t.toNumType k :: ops.reverse).reverse ++ vs := by rw [h]; simp
      by_cases fits : j % (bits / 8) = 0
      · rw [ite_eq_right (by simpa using fits)]
        cases m : c.memory? x with
        | none =>
          have none_ : Spec.mem c.state x = none := by rw [mem_eq alone, m]; rfl
          rw [mem?_eq, m]
          refine right_none fun ws vs' z' o e r => ?_
          obtain ⟨_, ⟨_, _, no | ⟨m', g, _⟩⟩ | ⟨_, r, _, _, ⟨n, _, g⟩ | ⟨_, _, m', g, _⟩⟩⟩ := only' e r
          · exact no fits
          · rw [none_] at g; cases g
          · rw [with_mem_none alone m] at g; cases g
          · rw [none_] at g; cases g
        | some q =>
          obtain ⟨a, m'⟩ := q
          rw [mem?_eq, m]
          simp only [Option.map_some, Option.bind_some]
          by_cases over : j + bits / 8 > m'.bytes.size
          · rw [ite_eq_left over]
            refine right_trap here (outside ops w t k a m' l op m (by rw [at_place]; exact over)) (fun ws vs' z' o e r => ?_) rfl
            obtain ⟨_, ⟨rfl, rfl, _⟩ | ⟨_, r, _, _, ⟨n, _, g⟩ | ⟨_, _, m'', g, less⟩⟩⟩ := only' e r
            · exact ⟨rfl, rfl⟩
            · rw [with_mem_over alone m (by omega)] at g; cases g
            · obtain rfl := is_memory alone m g; rw [spec_size] at less; omega
          · rw [ite_eq_right over]
            simp only
            rw [same vs w a m' j (memory?_some m).2]
            have trap_ {m'' : MemInst} (g : Spec.mem c.state x = some m'') (more : j + bits / 8 > m''.BYTES.length) : False := by
              obtain rfl := is_memory alone m g; rw [spec_size] at more; exact over more
            cases r? : at_ w m' j with
            | none =>
              refine right_none fun ws vs' z' o e r => ?_
              obtain ⟨_, ⟨_, _, no | ⟨m'', g, more⟩⟩ | ⟨_, r, _, all, _⟩⟩ := only' e r
              · exact no fits
              · exact trap_ g more
              · cases r?.symm.trans (all a m' m)
            | some r =>
              simp only [Option.map_some]
              obtain ⟨v?, n?⟩ := r
              cases n? with
              | none =>
                refine right_one (rs := v?.toList) here (inside ops w t k a m' (v?, none) c.state l op (by rw [at_place]; exact fits) m (by rw [at_place]; omega) (by rw [at_place]; exact r?) rfl) (fun ws vs' z' o e r => ?_) rfl (by cases v? <;> rfl)
                obtain ⟨rfl, ⟨_, _, no | ⟨m'', g, more⟩⟩ | ⟨_, r, rfl, all, ⟨n, e', _⟩ | ⟨_, rfl, _⟩⟩⟩ := only' e r
                · exact (no fits).elim
                · exact (trap_ g more).elim
                · cases r?.symm.trans (all a m' m); cases e'
                · cases r?.symm.trans (all a m' m); exact ⟨rfl, rfl, rfl⟩
              | some n =>
                have put := with_mem_put alone m (k := j) (n := bits / 8) (v := n) (by omega) rfl (v?.toList ++ vs)
                have rule := inside ops w t k a m' (v?, some n) _ l op (by rw [at_place]; exact fits) m (by rw [at_place]; omega) (by rw [at_place]; exact r?) (by rw [at_place]; exact put)
                refine ⟨fun ws vs' z' o e r => ?_, fun _ _ _ => ⟨vs, _, _, _, here, rule⟩, fun cs e => by cases e⟩
                obtain ⟨rfl, ⟨_, _, no | ⟨m'', g, more⟩⟩ | ⟨_, r, rfl, all, ⟨n', e', g⟩ | ⟨e', _⟩⟩⟩ := only' e r
                · exact (no fits).elim
                · exact (trap_ g more).elim
                · cases r?.symm.trans (all a m' m)
                  cases e'
                  cases put.symm.trans g
                  exact ⟨_, rfl, rfl, ⟨v?.toList, [], by rw [List.append_nil], by cases v? <;> rfl, rfl⟩, rfl, rfl, rfl⟩
                · cases r?.symm.trans (all a m' m); cases e'
      · rw [ite_eq_left (by simpa using fits)]
        refine right_trap here (unaligned ops w t k l op (by rw [at_place]; exact fits)) (fun ws vs' z' o e r => ?_) rfl
        obtain ⟨_, ⟨rfl, rfl, _⟩ | ⟨yes, _⟩⟩ := only' e r
        · exact ⟨rfl, rfl⟩
        · exact (fits yes).elim

section
attribute [local irreducible] natAt Spec.ibytes_

/-- The bits that are read, with zeros in front of them. -/
theorem read_bits {inn : Inn} {n : Nat} (w : Width n) (le : n ≤ Spec.size inn.toNumType) {b : ByteArray} {k : Nat} (h : k + n / 8 ≤ b.size) {v : iN (Spec.size inn.toNumType)} :
    v = BitVec.ofNat _ (natAt b k (n / 8)) ↔ ∃ i : iN n, Spec.ibytes_ n i = some (((bytesIn b).drop k).take (n / 8)) ∧ Spec.extend__ n (Spec.size inn.toNumType) .U i = some v :=
  packed_bytes .U w.whole (by rcases w with rfl | rfl | rfl | rfl <;> decide) le h

theorem load_const {inn : Inn} (v : iN (Spec.size inn.toNumType)) : (Val.CONST inn.toNumType (cast (Num__of_Inn inn) v)).toInstr = .CONST inn.toNumType (cast (Num__of_Inn inn) v) := rfl

theorem bits_le {inn : Inn} (op : Option (StoreOp inn.toNumType)) : storeBits inn.toNumType op ≤ Spec.size inn.toNumType := by
  cases op with
  | none => cases inn <;> exact Nat.le_refl _
  | some op =>
    cases inn with
    | I32 => obtain ⟨⟨i, h⟩, ok⟩ := op; show i ≤ 32; have : i < 32 := ok; omega
    | I64 => obtain ⟨⟨i, h⟩, ok⟩ := op; show i ≤ 64; have : i < 64 := ok; omega

theorem natOf_inn {nt : NumType} {v : Val} {n : Nat} (h : natOf nt v = some n) : ∃ (inn : Inn) (_ : nt = inn.toNumType) (i : Num_ inn.toNumType), v = .CONST inn.toNumType i ∧ n = (cast (Num__of_Inn_2 inn) i).toNat := by
  cases e : inn? nt with
  | none => rw [natOf_float e] at h; cases h
  | some inn =>
    obtain rfl := inn?_iff.mp e
    obtain ⟨i, e₁, e₂⟩ := natOf_iff.mp h
    exact ⟨inn, rfl, i, e₁, e₂⟩

theorem natOf_const {inn : Inn} (i : Num_ inn.toNumType) : natOf inn.toNumType (.CONST inn.toNumType i) = some (cast (Num__of_Inn_2 inn) i).toNat := natOf_iff.mpr ⟨i, rfl, rfl⟩

theorem toNumType_inj {inn inn' : Inn} (h : inn.toNumType = inn'.toNumType) : inn = inn' := by cases inn <;> cases inn' <;> first | rfl | cases h

theorem nil_of {ops : List Val} (l : ops.length = 0) : ops = [] := List.eq_nil_of_length_eq_zero l
theorem one_of {ops : List Val} (l : ops.length = 1) : ∃ w, ops = [w] := by rcases ops with _ | ⟨w, _ | ⟨_, _⟩⟩ <;> simp at l; exact ⟨w, rfl⟩
theorem two_of {ops : List Val} (l : ops.length = 2) : ∃ w e, ops = [w, e] := by rcases ops with _ | ⟨w, _ | ⟨e, _ | ⟨_, _⟩⟩⟩ <;> simp at l; exact ⟨w, e, rfl⟩

/-- spec 016 FR16: `atomic.load`. -/
theorem right_atomic_load {nt : NumType} {op : Option (StoreOp nt)} {x : Idx} {ao : MemArg} (alone : Alone c.store) : Right H P.choices c (.ATOMIC_LOAD nt op x ao) (atomics (.ATOMIC_LOAD nt op x ao) c) := by
  have step : atomics (.ATOMIC_LOAD nt op x ao) c = match c.frame.vals with
      | v :: vs => access c x ao (storeBits nt op) (inn? nt) v fun inn a i => (c.store.mems[a]?).bind fun m => some (.step (c.put (integer inn (natAt m.bytes i (storeBits nt op / 8)) :: vs)))
      | [] => none := by unfold atomics; cases c.frame.vals <;> rfl
  rw [step]
  refine right_access (x := x) (ao := ao) (bits := storeBits nt op) alone (fun _ => inn? nt) 0 (fun vs inn a i => (c.store.mems[a]?).bind fun m => some (.step (c.put (integer inn (natAt m.bytes i (storeBits nt op / 8)) :: vs))))
    (fun inn m i => some (some (integer inn (natAt m.bytes i (storeBits nt op / 8))), none)) (answer := fun vals => match vals with
      | v :: vs => access c x ao (storeBits nt op) (inn? nt) v fun inn a i => (c.store.mems[a]?).bind fun m => some (.step (c.put (integer inn (natAt m.bytes i (storeBits nt op / 8)) :: vs)))
      | [] => none) (fun vals l => ?_) (fun ops v vs l => ?_) (fun vs w a m i e => ?_)
    (fun ops inn t k l is no => ?_) (fun ops inn t k a m l is e over => ?_) (fun ops inn t k a m r z' l is fits e less r' rest => ?_) fun vs z' o r => ?_
  · cases vals with
    | nil => rfl
    | cons v vs => simp at l
  · obtain rfl := nil_of l; rfl
  · rw [e]; rfl
  · obtain rfl := nil_of l
    obtain rfl := inn?_iff.mp is
    obtain ⟨size, width⟩ := atomic_bits op
    exact .atomic_unaligned_load _ size (fun h => no ((aligned_iff width).mp h))
  · obtain rfl := nil_of l
    obtain rfl := inn?_iff.mp is
    obtain ⟨size, width⟩ := atomic_bits op
    exact .atomic_load_oob size rfl (same_memory alone e) ((above_iff width.whole).mpr (by rw [spec_size]; exact over))
  · obtain rfl := nil_of l
    obtain rfl := inn?_iff.mp is
    obtain ⟨size, width⟩ := atomic_bits op
    cases r'
    obtain rfl : z' = c.state := rest
    obtain ⟨i, b, ext⟩ := (read_bits width (bits_le op) less (v := BitVec.ofNat _ (natAt m.bytes (place k + ao.OFFSET.toNat) (storeBits inn.toNumType op / 8)))).mp rfl
    exact .atomic_load_val size rfl ((aligned_iff width).mpr fits) (same_memory alone e) width.whole (by rw [spec_size]; exact less) b ext
  · cases r with
    | atomic_unaligned_load _ s no =>
      obtain ⟨size, width⟩ := atomic_bits ‹Option _›
      cases size.symm.trans s
      exact ⟨[], _, _, _, rfl, rfl, inn?_of _, .inl ⟨rfl, rfl, .inl fun h => no ((aligned_iff width).mpr h)⟩⟩
    | atomic_load_oob s n g over =>
      obtain ⟨size, width⟩ := atomic_bits ‹Option _›
      cases size.symm.trans s; cases n
      exact ⟨[], _, _, _, rfl, rfl, inn?_of _, .inl ⟨rfl, rfl, .inr ⟨_, g, (above_iff width.whole).mp over⟩⟩⟩
    | @atomic_load_val _ _ _ inn _ _ _ _ _ _ _ v s n fits g _ less b ext =>
      obtain ⟨size, width⟩ := atomic_bits ‹Option _›
      cases size.symm.trans s; cases n
      have less' := less
      refine ⟨[], _, _, _, rfl, rfl, inn?_of _, .inr ⟨(aligned_iff width).mp fits, (some (.CONST inn.toNumType (cast (Num__of_Inn inn) v)), none), rfl, fun a m e => ?_, .inr ⟨rfl, rfl, _, g, less⟩⟩⟩
      obtain rfl := is_memory alone e g
      rw [spec_size] at less'
      rw [(read_bits width (bits_le _) less').mpr ⟨_, b, ext⟩]; rfl

/-- spec 016 FR16: `atomic.store`. -/
theorem right_atomic_store {nt : NumType} {op : Option (StoreOp nt)} {x : Idx} {ao : MemArg} (alone : Alone c.store) : Right H P.choices c (.ATOMIC_STORE nt op x ao) (atomics (.ATOMIC_STORE nt op x ao) c) := by
  have step : atomics (.ATOMIC_STORE nt op x ao) c = match c.frame.vals with
      | w :: v :: vs => access c x ao (storeBits nt op) (natOf nt w) v fun new a i => some (.step ((c.put vs).withMem a fun bytes => putNat bytes i (storeBits nt op / 8) new))
      | _ => none := by unfold atomics; rcases c.frame.vals with _ | ⟨_, _ | _⟩ <;> rfl
  rw [step]
  refine right_access (x := x) (ao := ao) (bits := storeBits nt op) alone (fun ops => match ops with | [w] => natOf nt w | _ => none) 1 (fun vs new a i => some (.step ((c.put vs).withMem a fun bytes => putNat bytes i (storeBits nt op / 8) new)))
    (fun new _ _ => some (none, some new)) (answer := fun vals => match vals with
      | w :: v :: vs => access c x ao (storeBits nt op) (natOf nt w) v fun new a i => some (.step ((c.put vs).withMem a fun bytes => putNat bytes i (storeBits nt op / 8) new))
      | _ => none) (fun vals l => ?_) (fun ops v vs l => ?_) (fun vs w a m i e => rfl)
    (fun ops n t k l is no => ?_) (fun ops n t k a m l is e over => ?_) (fun ops n t k a m r z' l is fits e less r' rest => ?_) fun vs z' o r => ?_
  · rcases vals with _ | ⟨_, _ | ⟨_, _⟩⟩
    · rfl
    · rfl
    · exact absurd l (by simp)
  · obtain ⟨w, rfl⟩ := one_of l; rfl
  · obtain ⟨w, rfl⟩ := one_of l
    obtain ⟨inn, rfl, i, rfl, rfl⟩ := natOf_inn is
    obtain ⟨size, width⟩ := atomic_bits op
    exact .atomic_unaligned_store _ size (fun h => no ((aligned_iff width).mp h))
  · obtain ⟨w, rfl⟩ := one_of l
    obtain ⟨inn, rfl, i, rfl, rfl⟩ := natOf_inn is
    obtain ⟨size, width⟩ := atomic_bits op
    exact .atomic_store_oob size rfl (same_memory alone e) ((above_iff width.whole).mpr (by rw [spec_size]; exact over))
  · obtain ⟨w, rfl⟩ := one_of l
    obtain ⟨inn, rfl, i, rfl, rfl⟩ := natOf_inn is
    obtain ⟨size, width⟩ := atomic_bits op
    cases r'
    exact .atomic_store_val size rfl ((aligned_iff width).mpr fits) ((wrapped_bytes width.whole).mpr rfl) width.whole rest
  · cases r with
    | atomic_unaligned_store _ s no =>
      obtain ⟨size, width⟩ := atomic_bits ‹Option _›
      cases size.symm.trans s
      exact ⟨[_], _, _, _, rfl, rfl, natOf_const _, .inl ⟨rfl, rfl, .inl fun h => no ((aligned_iff width).mpr h)⟩⟩
    | atomic_store_oob s n g over =>
      obtain ⟨size, width⟩ := atomic_bits ‹Option _›
      cases size.symm.trans s; cases n
      exact ⟨[_], _, _, _, rfl, rfl, natOf_const _, .inl ⟨rfl, rfl, .inr ⟨_, g, (above_iff width.whole).mp over⟩⟩⟩
    | atomic_store_val s n fits b _ g =>
      obtain ⟨size, width⟩ := atomic_bits ‹Option _›
      cases size.symm.trans s; cases n
      obtain rfl := (wrapped_bytes width.whole).mp b
      exact ⟨[_], _, _, _, rfl, rfl, natOf_const _, .inr ⟨(aligned_iff width).mp fits, (none, some _), rfl, fun a m e => rfl, .inl ⟨_, rfl, g⟩⟩⟩

/-- What a read-modify-write puts there, and the value that it found. -/
def modified (f : Atop) (bits : Nat) (w : Inn × Nat) (m : Memory) (i : Nat) : Option (Option Val × Option Nat) :=
  (Spec.atop_ (Spec.size w.1.toNumType) f (BitVec.ofNat _ (natAt m.bytes i (bits / 8))) (BitVec.ofNat _ w.2)).map fun new => (some (integer w.1 (natAt m.bytes i (bits / 8))), some new.toNat)

theorem int_nat {inn : Inn} (i : Num_ inn.toNumType) : (BitVec.ofNat _ (cast (Num__of_Inn_2 inn) i).toNat : iN (Spec.size inn.toNumType)) = cast (Num__of_Inn_2 inn) i := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem cast_back {inn : Inn} (v : iN (Spec.size inn.toNumType)) : cast (Num__of_Inn_2 inn) (cast (Num__of_Inn inn) v) = v := by cases inn <;> rfl

theorem pair_of {nt : NumType} {w : Val} {q : Inn × Nat} (h : (do some (← inn? nt, ← natOf nt w) : Option (Inn × Nat)) = some q) : ∃ (inn : Inn) (_ : nt = inn.toNumType) (i : Num_ inn.toNumType), w = .CONST inn.toNumType i ∧ q = (inn, (cast (Num__of_Inn_2 inn) i).toNat) := by
  obtain ⟨inn, e, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨n, e', h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  obtain rfl := inn?_iff.mp e
  obtain ⟨i, rfl, rfl⟩ := natOf_iff.mp e'
  exact ⟨inn, rfl, i, rfl, rfl⟩

theorem pair_const {inn : Inn} (i : Num_ inn.toNumType) : (do some (← inn? inn.toNumType, ← natOf inn.toNumType (.CONST inn.toNumType i)) : Option (Inn × Nat)) = some (inn, (cast (Num__of_Inn_2 inn) i).toNat) := by
  rw [inn?_of, natOf_const]; rfl

/-- spec 016 FR16: `atomic.rmw`, with each of its operators. -/
theorem right_atomic_rmw {nt : NumType} {op : Option (StoreOp nt)} {f : Atop} {x : Idx} {ao : MemArg} (alone : Alone c.store) : Right H P.choices c (.ATOMIC_RMW nt op f x ao) (atomics (.ATOMIC_RMW nt op f x ao) c) := by
  let then_ : List Val → Inn × Nat → MemAddr → Nat → Option Next := fun vs q a i => (c.store.mems[a]?).bind fun m => (Spec.atop_ (Spec.size q.1.toNumType) f (BitVec.ofNat _ (natAt m.bytes i (storeBits nt op / 8))) (BitVec.ofNat _ q.2)).bind fun new =>
    some (.step ((c.put (integer q.1 (natAt m.bytes i (storeBits nt op / 8)) :: vs)).withMem a fun bytes => putNat bytes i (storeBits nt op / 8) new.toNat))
  have step : atomics (.ATOMIC_RMW nt op f x ao) c = match c.frame.vals with
      | w :: v :: vs => access c x ao (storeBits nt op) (do some (← inn? nt, ← natOf nt w)) v (then_ vs)
      | _ => none := by unfold atomics; rcases c.frame.vals with _ | ⟨_, _ | _⟩ <;> rfl
  rw [step]
  refine right_access (x := x) (ao := ao) (bits := storeBits nt op) alone (fun ops => match ops with | [w] => (do some (← inn? nt, ← natOf nt w)) | _ => none) 1 then_ (modified f (storeBits nt op)) (answer := fun vals => match vals with
      | w :: v :: vs => access c x ao (storeBits nt op) (do some (← inn? nt, ← natOf nt w)) v (then_ vs)
      | _ => none) (fun vals l => ?_) (fun ops v vs l => ?_) (fun vs w a m i e => ?_)
    (fun ops n t k l is no => ?_) (fun ops n t k a m l is e over => ?_) (fun ops n t k a m r z' l is fits e less r' rest => ?_) fun vs z' o r => ?_
  · rcases vals with _ | ⟨_, _ | ⟨_, _⟩⟩
    · rfl
    · rfl
    · exact absurd l (by simp)
  · obtain ⟨w, rfl⟩ := one_of l; rfl
  · simp only [then_, e, Option.bind_some, modified, Option.map_map]
    cases Spec.atop_ (Spec.size w.1.toNumType) f (BitVec.ofNat _ (natAt m.bytes i (storeBits nt op / 8))) (BitVec.ofNat _ w.2) <;> rfl
  · obtain ⟨w, rfl⟩ := one_of l
    obtain ⟨inn, rfl, i, rfl, rfl⟩ := pair_of is
    obtain ⟨size, width⟩ := atomic_bits op
    exact .atomic_unaligned_rmw _ size (fun h => no ((aligned_iff width).mp h))
  · obtain ⟨w, rfl⟩ := one_of l
    obtain ⟨inn, rfl, i, rfl, rfl⟩ := pair_of is
    obtain ⟨size, width⟩ := atomic_bits op
    exact .atomic_rmw_oob size rfl (same_memory alone e) ((above_iff width.whole).mpr (by rw [spec_size]; exact over))
  · obtain ⟨w, rfl⟩ := one_of l
    obtain ⟨inn, rfl, i, rfl, rfl⟩ := pair_of is
    obtain ⟨size, width⟩ := atomic_bits op
    unfold modified at r'
    obtain ⟨new, done, rfl⟩ := Option.map_eq_some_iff.mp r'
    obtain ⟨old, b, ext⟩ := (read_bits width (bits_le op) less (v := BitVec.ofNat _ (natAt m.bytes (place k + ao.OFFSET.toNat) (storeBits inn.toNumType op / 8)))).mp rfl
    rw [int_nat] at done
    exact .atomic_rmw_val size rfl ((aligned_iff width).mpr fits) (same_memory alone e) width.whole (by rw [spec_size]; exact less) b ext rfl (by rw [cast_back]; exact done) ((wrapped_bytes width.whole).mpr rfl) rest
  · cases r with
    | atomic_unaligned_rmw _ s no =>
      obtain ⟨size, width⟩ := atomic_bits ‹Option _›
      cases size.symm.trans s
      exact ⟨[_], _, _, _, rfl, rfl, pair_const _, .inl ⟨rfl, rfl, .inl fun h => no ((aligned_iff width).mpr h)⟩⟩
    | atomic_rmw_oob s n g over =>
      obtain ⟨size, width⟩ := atomic_bits ‹Option _›
      cases size.symm.trans s; cases n
      exact ⟨[_], _, _, _, rfl, rfl, pair_const _, .inl ⟨rfl, rfl, .inr ⟨_, g, (above_iff width.whole).mp over⟩⟩⟩
    | @atomic_rmw_val _ _ _ inn i _ _ _ _ _ _ _ _ _ _ v new _ s n fits g _ less b ext same done b' put =>
      obtain ⟨size, width⟩ := atomic_bits ‹Option _›
      cases size.symm.trans s; cases n
      subst same
      have less' := less
      obtain rfl := (wrapped_bytes width.whole).mp b'
      refine ⟨[_], _, _, _, rfl, rfl, pair_const _, .inr ⟨(aligned_iff width).mp fits, (some (.CONST inn.toNumType (cast (Num__of_Inn inn) v)), some new.toNat), rfl, fun a m e => ?_, .inl ⟨_, rfl, put⟩⟩⟩
      obtain rfl := is_memory alone e g
      rw [spec_size] at less'
      obtain rfl := (read_bits width (bits_le _) less').mpr ⟨_, b, ext⟩
      unfold modified
      rw [cast_back] at done
      rw [int_nat, done]; rfl

/-- What a compare-exchange finds, and what it puts there: nothing, where it found something else. -/
def exchanged (bits : Nat) (w : Inn × Nat × Nat) (m : Memory) (i : Nat) : Option (Option Val × Option Nat) :=
  some (some (integer w.1 (natAt m.bytes i (bits / 8))), if natAt m.bytes i (bits / 8) = w.2.1 % 2 ^ bits then some w.2.2 else none)

theorem triple_of {nt : NumType} {e w : Val} {q : Inn × Nat × Nat} (h : (do some (← inn? nt, ← natOf nt e, ← natOf nt w) : Option (Inn × Nat × Nat)) = some q) :
    ∃ (inn : Inn) (_ : nt = inn.toNumType) (i j : Num_ inn.toNumType), e = .CONST inn.toNumType i ∧ w = .CONST inn.toNumType j ∧ q = (inn, (cast (Num__of_Inn_2 inn) i).toNat, (cast (Num__of_Inn_2 inn) j).toNat) := by
  obtain ⟨inn, e₁, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨n, e₂, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨m, e₃, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  obtain rfl := inn?_iff.mp e₁
  obtain ⟨i, rfl, rfl⟩ := natOf_iff.mp e₂
  obtain ⟨j, rfl, rfl⟩ := natOf_iff.mp e₃
  exact ⟨inn, rfl, i, j, rfl, rfl, rfl⟩

theorem triple_const {inn : Inn} (i j : Num_ inn.toNumType) : (do some (← inn? inn.toNumType, ← natOf inn.toNumType (.CONST inn.toNumType i), ← natOf inn.toNumType (.CONST inn.toNumType j)) : Option (Inn × Nat × Nat)) =
    some (inn, (cast (Num__of_Inn_2 inn) i).toNat, (cast (Num__of_Inn_2 inn) j).toNat) := by rw [inn?_of, natOf_const, natOf_const]; rfl

/-- The bits that are there are the lowest ones of the number that is expected. -/
theorem found_iff {n N : Nat} (w : Width n) {b : ByteArray} {k : Nat} (h : k + n / 8 ≤ b.size) {i : iN n} (spell : Spec.ibytes_ n i = some (((bytesIn b).drop k).take (n / 8))) (v : iN N) : natAt b k (n / 8) = v.toNat % 2 ^ n ↔ i = Spec.wrap__ N n v := by
  have size : n = 8 * (n / 8) := by have := w.whole; omega
  obtain rfl := (bytes_there size h).mp spell
  have small := natAt_lt h
  rw [show 256 ^ (n / 8) = 2 ^ n by conv => rhs; rw [size, Nat.pow_mul]] at small
  have e : (Spec.wrap__ N n v).toNat = v.toNat % 2 ^ n := by simp [Spec.wrap__]
  rw [← e]
  constructor
  · intro h'; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]; exact h'
  · intro h'; rw [← h', BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]

/-- spec 016 FR16: `atomic.cmpxchg`, which compares only the bits that it reads. -/
theorem right_atomic_cmpxchg {nt : NumType} {op : Option (StoreOp nt)} {x : Idx} {ao : MemArg} (alone : Alone c.store) : Right H P.choices c (.ATOMIC_CMPXCHG nt op x ao) (atomics (.ATOMIC_CMPXCHG nt op x ao) c) := by
  let then_ : List Val → Inn × Nat × Nat → MemAddr → Nat → Option Next := fun vs q a i => (c.store.mems[a]?).bind fun m =>
    some (.step (if natAt m.bytes i (storeBits nt op / 8) = q.2.1 % 2 ^ storeBits nt op then (c.put (integer q.1 (natAt m.bytes i (storeBits nt op / 8)) :: vs)).withMem a fun bytes => putNat bytes i (storeBits nt op / 8) q.2.2
      else c.put (integer q.1 (natAt m.bytes i (storeBits nt op / 8)) :: vs)))
  have step : atomics (.ATOMIC_CMPXCHG nt op x ao) c = match c.frame.vals with
      | w :: e :: v :: vs => access c x ao (storeBits nt op) (do some (← inn? nt, ← natOf nt e, ← natOf nt w)) v (then_ vs)
      | _ => none := by unfold atomics; rcases c.frame.vals with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> rfl
  rw [step]
  refine right_access (x := x) (ao := ao) (bits := storeBits nt op) alone (fun ops => match ops with | [w, e] => (do some (← inn? nt, ← natOf nt e, ← natOf nt w)) | _ => none) 2 then_ (exchanged (storeBits nt op)) (answer := fun vals => match vals with
      | w :: e :: v :: vs => access c x ao (storeBits nt op) (do some (← inn? nt, ← natOf nt e, ← natOf nt w)) v (then_ vs)
      | _ => none) (fun vals l => ?_) (fun ops v vs l => ?_) (fun vs w a m i e => ?_)
    (fun ops n t k l is no => ?_) (fun ops n t k a m l is e over => ?_) (fun ops n t k a m r z' l is fits e less r' rest => ?_) fun vs z' o r => ?_
  · rcases vals with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩
    · rfl
    · rfl
    · rfl
    · exact absurd l (by simp)
  · obtain ⟨w, e, rfl⟩ := two_of l; rfl
  · simp only [then_, e, Option.bind_some, exchanged, Option.map_some]
    split <;> rfl
  · obtain ⟨w, e, rfl⟩ := two_of l
    obtain ⟨inn, rfl, i, j, rfl, rfl, rfl⟩ := triple_of is
    obtain ⟨size, width⟩ := atomic_bits op
    exact .atomic_unaligned_cmpxchg _ size (fun h => no ((aligned_iff width).mp h))
  · obtain ⟨w, e', rfl⟩ := two_of l
    obtain ⟨inn, rfl, i, j, rfl, rfl, rfl⟩ := triple_of is
    obtain ⟨size, width⟩ := atomic_bits op
    exact .atomic_cmpxchg_oob size rfl (same_memory alone e) ((above_iff width.whole).mpr (by rw [spec_size]; exact over))
  · obtain ⟨w, e', rfl⟩ := two_of l
    obtain ⟨inn, rfl, i, j, rfl, rfl, rfl⟩ := triple_of is
    obtain ⟨size, width⟩ := atomic_bits op
    cases r'
    obtain ⟨old, b, ext⟩ := (read_bits width (bits_le op) less (v := BitVec.ofNat _ (natAt m.bytes (place k + ao.OFFSET.toNat) (storeBits inn.toNumType op / 8)))).mp rfl
    have found := found_iff width less b (cast (Num__of_Inn_2 inn) i)
    by_cases same : natAt m.bytes (place k + ao.OFFSET.toNat) (storeBits inn.toNumType op / 8) = (cast (Num__of_Inn_2 inn) i).toNat % 2 ^ storeBits inn.toNumType op
    · rw [ite_eq_left same] at rest
      exact .atomic_cmpxchg_same size rfl ((aligned_iff width).mpr fits) (same_memory alone e) width.whole (by rw [spec_size]; exact less) b (found.mp same) ((wrapped_bytes width.whole).mpr rfl) rest ext
    · rw [ite_eq_right same] at rest
      obtain rfl : z' = c.state := rest
      exact .atomic_cmpxchg_other size rfl ((aligned_iff width).mpr fits) (same_memory alone e) width.whole (by rw [spec_size]; exact less) b (fun h => same (found.mpr h)) ext
  · cases r with
    | atomic_unaligned_cmpxchg _ s no =>
      obtain ⟨size, width⟩ := atomic_bits ‹Option _›
      cases size.symm.trans s
      exact ⟨[_, _], _, _, _, rfl, rfl, triple_const _ _, .inl ⟨rfl, rfl, .inl fun h => no ((aligned_iff width).mpr h)⟩⟩
    | atomic_cmpxchg_oob s n g over =>
      obtain ⟨size, width⟩ := atomic_bits ‹Option _›
      cases size.symm.trans s; cases n
      exact ⟨[_, _], _, _, _, rfl, rfl, triple_const _ _, .inl ⟨rfl, rfl, .inr ⟨_, g, (above_iff width.whole).mp over⟩⟩⟩
    | @atomic_cmpxchg_same _ _ _ inn i j _ _ _ _ _ _ _ _ _ v s n fits g _ less b found b' put ext =>
      obtain ⟨size, width⟩ := atomic_bits ‹Option _›
      cases size.symm.trans s; cases n
      have less' := less
      obtain rfl := (wrapped_bytes width.whole).mp b'
      refine ⟨[_, _], _, _, _, rfl, rfl, triple_const _ _, .inr ⟨(aligned_iff width).mp fits, (some (.CONST inn.toNumType (cast (Num__of_Inn inn) v)), some _), rfl, fun a m e => ?_, .inl ⟨_, rfl, put⟩⟩⟩
      obtain rfl := is_memory alone e g
      rw [spec_size] at less'
      have same := (found_iff width less' b (cast (Num__of_Inn_2 inn) i)).mpr found
      obtain rfl := (read_bits width (bits_le _) less').mpr ⟨_, b, ext⟩
      unfold exchanged
      simp only
      rw [ite_eq_left same]; rfl
    | @atomic_cmpxchg_other _ _ _ inn i j _ _ _ _ _ _ _ v s n fits g _ less b other ext =>
      obtain ⟨size, width⟩ := atomic_bits ‹Option _›
      cases size.symm.trans s; cases n
      have less' := less
      refine ⟨[_, _], _, _, _, rfl, rfl, triple_const _ _, .inr ⟨(aligned_iff width).mp fits, (some (.CONST inn.toNumType (cast (Num__of_Inn inn) v)), none), rfl, fun a m e => ?_, .inr ⟨rfl, rfl, _, g, less⟩⟩⟩
      obtain rfl := is_memory alone e g
      rw [spec_size] at less'
      have same : ¬ natAt m.bytes _ _ = _ := fun h => other ((found_iff width less' b (cast (Num__of_Inn_2 inn) i)).mp h)
      obtain rfl := (read_bits width (bits_le _) less').mpr ⟨_, b, ext⟩
      unfold exchanged
      simp only
      rw [ite_eq_right same]; rfl

end

theorem natOf_32 {v : Val} {n : Nat} (h : natOf .I32 v = some n) : ∃ k : Num_ .I32, v = .CONST .I32 k ∧ n = k.toNat := natOf_iff (inn := .I32).mp h
theorem natOf_64 {v : Val} {n : Nat} (h : natOf .I64 v = some n) : ∃ k : Num_ .I64, v = .CONST .I64 k ∧ n = k.toNat := natOf_iff (inn := .I64).mp h

theorem not_shared (alone : Alone c.store) {a : Nat} {m : Memory} (e : c.store.mems[a]? = some m) : isShared c a = false := by unfold isShared; rw [e, Option.map_some, alone a m e]; rfl

/-- spec 016 FR16: `memory.atomic.notify`, where nobody else can wait. -/
theorem right_memory_notify {x : Idx} {ao : MemArg} (alone : Alone c.store) : Right H P.choices c (.MEMORY_NOTIFY x ao) (atomics (.MEMORY_NOTIFY x ao) c) := by
  let then_ : List Val → Nat → MemAddr → Nat → Option Next := fun vs most a i => some (if isShared c a then .notify a i most (c.put vs) else .step (c.put (i32 0 :: vs)))
  have step : atomics (.MEMORY_NOTIFY x ao) c = match c.frame.vals with
      | k :: v :: vs => access c x ao 32 (natOf .I32 k) v (then_ vs)
      | _ => none := by unfold atomics; rcases c.frame.vals with _ | ⟨_, _ | _⟩ <;> rfl
  rw [step]
  have width : Width 32 := .inr (.inr (.inl rfl))
  refine right_access (x := x) (ao := ao) (bits := 32) alone (fun ops => match ops with | [k] => natOf .I32 k | _ => none) 1 then_ (fun _ _ _ => some (some (i32 0), none)) (answer := fun vals => match vals with
      | k :: v :: vs => access c x ao 32 (natOf .I32 k) v (then_ vs)
      | _ => none) (fun vals l => ?_) (fun ops v vs l => ?_) (fun vs w a m i e => ?_)
    (fun ops n t k l is no => ?_) (fun ops n t k a m l is e over => ?_) (fun ops n t k a m r z' l is fits e less r' rest => ?_) fun vs z' o r => ?_
  · rcases vals with _ | ⟨_, _ | ⟨_, _⟩⟩
    · rfl
    · rfl
    · exact absurd l (by simp)
  · obtain ⟨w, rfl⟩ := one_of l; rfl
  · simp only [then_, not_shared alone e]; rfl
  · obtain ⟨w, rfl⟩ := one_of l
    obtain ⟨n, rfl, rfl⟩ := natOf_32 is
    exact .atomic_unaligned_notify _ (fun h => no ((aligned_iff width).mp h))
  · obtain ⟨w, rfl⟩ := one_of l
    obtain ⟨n, rfl, rfl⟩ := natOf_32 is
    exact .memory_notify_oob (same_memory alone e) (by rw [spec_size]; exact over)
  · obtain ⟨w, rfl⟩ := one_of l
    obtain ⟨n, rfl, rfl⟩ := natOf_32 is
    cases r'
    obtain rfl : z' = c.state := rest
    exact .memory_notify_none ((aligned_iff width).mpr fits) (same_memory alone e) (by rw [spec_size]; exact less)
  · cases r with
    | atomic_unaligned_notify _ no => exact ⟨[_], _, _, _, rfl, rfl, rfl, .inl ⟨rfl, rfl, .inl fun h => no ((aligned_iff width).mpr h)⟩⟩
    | memory_notify_oob g over => exact ⟨[_], _, _, _, rfl, rfl, rfl, .inl ⟨rfl, rfl, .inr ⟨_, g, over⟩⟩⟩
    | memory_notify_none fits g less => exact ⟨[_], _, _, _, rfl, rfl, rfl, .inr ⟨(aligned_iff width).mp fits, (some (i32 0), none), rfl, fun _ _ _ => rfl, .inr ⟨rfl, rfl, _, g, less⟩⟩⟩

/-- spec 016 FR16: `memory.atomic.wait32` and `memory.atomic.wait64`, which trap for a memory that is not shared. -/
theorem right_memory_wait {nt : NumType} {x : Idx} {ao : MemArg} (alone : Alone c.store) : Right H P.choices c (.MEMORY_WAIT nt x ao) (atomics (.MEMORY_WAIT nt x ao) c) := by
  let answer : List Val → Option Next := fun vals => match vals with
    | t :: e :: v :: vs => (natOf .I64 t).bind fun time => (natOf nt e).bind fun expected => (atomicPlace c x ao v (Spec.size nt)).bind fun place => match place with
      | .error .unaligned => c.trap .unaligned
      | place => (c.mem? x).bind fun m => if ¬isShared c m.1 then c.trap .unshared else match place with
        | .error why => c.trap why
        | .ok (_, i) => some (.wait m.1 i (Spec.size nt) expected (if time < 2 ^ 63 then some time else none) (c.put vs))
    | _ => none
  have step : atomics (.MEMORY_WAIT nt x ao) c = answer c.frame.vals := by unfold atomics; rcases c.frame.vals with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> rfl
  rw [step]
  generalize h : c.frame.vals = vals
  -- Which values the rules are for, and when.
  have only {ws vs : List Val} {z' : State} {o : List Instr} (e : c.frame.vals = vs.reverse ++ ws) (r : Redex H P.choices c.state vs (.MEMORY_WAIT nt x ao) z' o) : z' = c.state ∧ o = [.TRAP] ∧
      ∃ (inn : Inn) (_ : nt = inn.toNumType) (t : AddrType) (k : Num_ t.toNumType) (n : Num_ inn.toNumType) (time : Num_ .I64), vals = .CONST .I64 time :: .CONST inn.toNumType n :: .CONST t.toNumType k :: ws ∧
        ((place k + ao.OFFSET.toNat) % (Spec.size nt / 8) ≠ 0 ∨ ∃ m, Spec.mem c.state x = some m) := by
    rw [h] at e
    cases r with
    | atomic_unaligned_wait _ no => exact ⟨rfl, rfl, _, rfl, _, _, _, _, by simpa using e, .inl fun h => no ((aligned_iff (width_inn _)).mpr h)⟩
    | memory_wait_unshared g => exact ⟨rfl, rfl, _, rfl, _, _, _, _, by simpa using e, .inr ⟨_, g⟩⟩
  by_cases shape : ∃ (inn : Inn) (_ : nt = inn.toNumType) (t : AddrType) (k : Num_ t.toNumType) (n : Num_ inn.toNumType) (time : Num_ .I64) (vs : List Val), vals = .CONST .I64 time :: .CONST inn.toNumType n :: .CONST t.toNumType k :: vs
  · obtain ⟨inn, rfl, t, k, n, time, vs, rfl⟩ := shape
    have here : c.frame.vals = [Val.CONST t.toNumType k, .CONST inn.toNumType n, .CONST .I64 time].reverse ++ vs := by rw [h]; rfl
    have width := width_inn inn
    simp only [answer, natOf_const, show natOf .I64 (.CONST .I64 time) = some time.toNat from rfl, Option.bind_some]
    unfold atomicPlace
    simp only [nat?_addr, Option.bind_eq_bind, Option.bind_some]
    by_cases fits : (place k + ao.OFFSET.toNat) % (Spec.size inn.toNumType / 8) = 0
    · rw [ite_eq_right (by simpa using fits)]
      cases m : c.memory? x with
      | none =>
        rw [mem?_eq, m]
        refine right_none fun ws vs' z' o e r => ?_
        obtain ⟨_, _, inn', same, t', k', n', time', e', no | ⟨m', g⟩⟩ := only e r
        · cases toNumType_inj same
          generalize hv : Val.CONST t.toNumType k = v at e'
          cases e'
          rw [← (addr_inj hv).2] at no; exact no fits
        · rw [mem_eq alone, m] at g; cases g
      | some q =>
        obtain ⟨a, m'⟩ := q
        rw [mem?_eq, m]
        simp only [Option.map_some, Option.bind_some, not_shared alone (memory?_some m).2]
        have trap_ := right_trap (H := H) (P := P) (c := c) (i := .MEMORY_WAIT inn.toNumType x ao) (why := .unshared) here (.memory_wait_unshared (same_memory alone m)) (fun ws vs' z' o e r => by obtain ⟨rfl, rfl, _⟩ := only e r; exact ⟨rfl, rfl⟩) rfl
        by_cases over : place k + ao.OFFSET.toNat + Spec.size inn.toNumType / 8 > m'.bytes.size
        · rw [ite_eq_left over]; exact trap_
        · rw [ite_eq_right over]; exact trap_
    · rw [ite_eq_left (by simpa using fits)]
      exact right_trap (why := .unaligned) here (.atomic_unaligned_wait _ (fun h => fits ((aligned_iff width).mp h))) (fun ws vs' z' o e r => by obtain ⟨rfl, rfl, _⟩ := only e r; exact ⟨rfl, rfl⟩) rfl
  · have : answer vals = none := by
      rcases vals with _ | ⟨t, _ | ⟨e, _ | ⟨v, vs⟩⟩⟩
      · rfl
      · rfl
      · rfl
      · simp only [answer]
        cases e₁ : natOf .I64 t with
        | none => rfl
        | some time =>
          cases e₂ : natOf nt e with
          | none => rfl
          | some expected =>
            simp only [Option.bind_some]
            unfold atomicPlace
            cases top : topAddr (v :: vs) with
            | none_ no => rw [nat?_none no]; rfl
            | addr t k vs =>
              obtain ⟨time, rfl, _⟩ := natOf_64 e₁
              obtain ⟨inn, rfl, n, rfl, _⟩ := natOf_inn e₂
              exact (shape ⟨inn, rfl, t, k, n, time, vs, rfl⟩).elim
    rw [this]
    refine right_none fun ws vs' z' o e r => ?_
    obtain ⟨_, _, inn, same, t, k, n, time, e', _⟩ := only e r
    exact shape ⟨inn, same, t, k, n, time, ws, e'⟩

end Wasm.Machine
