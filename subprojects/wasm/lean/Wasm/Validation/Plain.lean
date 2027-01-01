import Wasm.Validation.Operands

/-!
# Instructions with fixed types

Most instructions take and give types that don't depend on the stack (`plain`). What the rules derive of one is what `plain` gives: operands that match those of the algorithm, and results that are matched by its results
(`plain_complete`). And what `plain` gives is derived (`plain_sound`; spec 016 FR16).
-/

namespace Wasm.Validation

open Types

variable {C : Wasm.Context} {cs : List DefType} {K : Context}

theorem pure_ok {α : Type} {a b : α} : (pure a : V α) = .ok b ↔ b = a := by simp [pure, Except.pure, eq_comm]

theorem do_ok {α β : Type} {x : V α} {f : α → V β} {b : β} : (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := bind_ok

theorem throw_ok {α : Type} {e : Invalid} {b : α} : (throw e : V α) = .ok b ↔ False := by simp [throw, throwThe, MonadExceptOf.throw]

theorem if_ok {α : Type} {p : Prop} [Decidable p] {a b : α} {e : Invalid} : (if p then pure a else throw e : V α) = .ok b ↔ p ∧ b = a := by
  split
  · rename_i h; rw [pure_ok]; exact ⟨fun e => ⟨h, e⟩, And.right⟩
  · rename_i h; rw [throw_ok]; exact ⟨False.elim, fun e => h e.1⟩

/-- What is shown of `plain` for one instruction, both ways: the rule's types are good ones, and `plain` gives the closures of them. -/
def Plain (C : Wasm.Context) (cs : List DefType) (K : Context) (i : Instr) : Prop := ∀ ts' us', plain K i = .ok (ts', us') ↔
  ∃ ts us, Spec.Instr_ok C i ⟨ts, [], us⟩ ∧ (∀ t ∈ ts, Good C t) ∧ (∀ t ∈ us, Good C t) ∧ ts' = ts.map (close cs) ∧ us' = us.map (close cs)

theorem plain_call (s : Stands C cs K) {x : FuncIdx} {ts' us' : List ValType} : plain K (.CALL x) = .ok (ts', us') ↔
    ∃ d ts us, C.FUNCS[x.toNat]? = some d ∧ Parts C cs d ts us ∧ ts' = ts.map (close cs) ∧ us' = us.map (close cs) := by
  show (look "function" K.funcs x >>= fun (_, ts, us) => pure (ts, us)) = _ ↔ _
  rw [do_ok]
  constructor
  · rintro ⟨⟨d', a, b⟩, e, h⟩
    obtain ⟨d, ts, us, t, _, p, _, rfl, rfl⟩ := s.func.mp e
    cases pure_ok.mp h
    exact ⟨d, ts, us, t, p, rfl, rfl⟩
  · rintro ⟨d, ts, us, t, p, rfl, rfl⟩
    obtain ⟨g, _⟩ := s.funcs _ d t
    exact ⟨_, s.func.mpr ⟨d, ts, us, t, g, p, rfl, rfl, rfl⟩, rfl⟩

theorem plain_call_ref (s : Stands C cs K) {x : TypeIdx} {ts' us' : List ValType} : plain K (.CALL_REF (.IDX x)) = .ok (ts', us') ↔
    ∃ d ts us, C.TYPES[x.toNat]? = some d ∧ Parts C cs d ts us ∧ ts' = (ts ++ [ValType.REF (some .NULL) (.IDX x)]).map (close cs) ∧ us' = us.map (close cs) := by
  show (functype K x >>= fun (ts, us) => refTo K x (some .NULL) >>= fun t => pure (ts ++ [t], us)) = _ ↔ _
  simp only [do_ok]
  constructor
  · rintro ⟨⟨a, b⟩, e, t, e', h⟩
    obtain ⟨d, ts, us, here, p, rfl, rfl⟩ := (functype_ok s).mp e
    obtain ⟨_, rfl⟩ := (refTo_ok s).mp e'
    cases pure_ok.mp h
    exact ⟨d, ts, us, here, p, by simp, rfl⟩
  · rintro ⟨d, ts, us, here, p, rfl, rfl⟩
    exact ⟨_, (functype_ok s).mpr ⟨d, ts, us, here, p, rfl, rfl⟩, _, (refTo_ok s).mpr ⟨⟨d, here⟩, rfl⟩, by rw [pure_ok]; simp⟩

theorem ref_sub_iff (r : Ready C cs) {n n' : Option Null} {a b : HeapType} (ha : GoodHeap C a) (hb : GoodHeap C b) :
    matchesRef (.REF n (a.subst (closing cs))) (.REF n' (b.subst (closing cs))) = true ↔ Spec.Reftype_sub C (.REF n a) (.REF n' b) := ref_iff r.valid.comparable r.closed ha.2 hb.2

theorem plain_call_indirect (s : Stands C cs K) {x : TableIdx} {y : TypeIdx} {ts' us' : List ValType} : plain K (.CALL_INDIRECT x (.IDX y)) = .ok (ts', us') ↔
    ∃ at_ lim rt d ts us, C.TABLES[x.toNat]? = some ⟨at_, lim, rt⟩ ∧ Spec.Reftype_sub C rt (.REF (some .NULL) .FUNC) ∧ C.TYPES[y.toNat]? = some d ∧ Parts C cs d ts us ∧
      ts' = (ts ++ [at_.toValType]).map (close cs) ∧ us' = us.map (close cs) := by
  show (look "table" K.tables x >>= fun tt => functype K y >>= fun (ts, us) => if matchesRef tt.reftype (.REF (some .NULL) .FUNC) then pure (ts ++ [tt.addrtype.toValType], us) else throw _) = _ ↔ _
  simp only [do_ok]
  have func : GoodHeap C .FUNC := goodHeap_abs rfl
  constructor
  · rintro ⟨tt, e, ⟨a, b⟩, e', h⟩
    obtain ⟨at_, lim, n, ht, here, g, rfl⟩ := s.table.mp e
    obtain ⟨d, ts, us, t, p, rfl, rfl⟩ := (functype_ok s).mp e'
    obtain ⟨m, h⟩ := if_ok.mp h
    cases h
    exact ⟨at_, lim, _, d, ts, us, here, (ref_sub_iff s.ready g func).mp m, t, p, by simp, rfl⟩
  · rintro ⟨at_, lim, ⟨n, ht⟩, d, ts, us, here, m, t, p, rfl, rfl⟩
    have g := s.goodTables _ (List.mem_of_getElem? here)
    exact ⟨_, s.table.mpr ⟨at_, lim, n, ht, here, g, rfl⟩, _, (functype_ok s).mpr ⟨d, ts, us, t, p, rfl, rfl⟩, if_ok.mpr ⟨(ref_sub_iff s.ready g func).mpr m, by simp⟩⟩

theorem good_append {as bs : List ValType} (h : ∀ t ∈ as, Good C t) (k : ∀ t ∈ bs, Good C t) : ∀ t ∈ as ++ bs, Good C t := fun t m => (List.mem_append.mp m).elim (h t) (k t)

theorem good_two {a b : ValType} (h : Good C a) (k : Good C b) : ∀ t ∈ [a, b], Good C t := by
  intro t m; rcases List.mem_cons.mp m with rfl | m
  · exact h
  · rw [List.mem_singleton.mp m]; exact k

theorem good_one {a : ValType} (h : Good C a) : ∀ t ∈ [a], Good C t := by intro t m; rw [List.mem_singleton.mp m]; exact h

theorem good_none : ∀ t ∈ ([] : List ValType), Good C t := fun _ m => by cases m

theorem good_cons {a : ValType} {ts : List ValType} (h : Good C a) (k : ∀ t ∈ ts, Good C t) : ∀ t ∈ a :: ts, Good C t := by
  intro t m; rcases List.mem_cons.mp m with rfl | m
  · exact h
  · exact k t m

/-- The rule of an instruction whose types are only numbers and vectors, and whose condition is in the instruction. -/
theorem plain_fixed {i : Instr} {ts us : List ValType} (h : plain K i = .ok (ts, us)) (ok : Spec.Instr_ok C i ⟨ts, [], us⟩) (gt : ∀ t ∈ ts, Good C t) (gu : ∀ t ∈ us, Good C t) (ct : ts.map (close cs) = ts) (cu : us.map (close cs) = us)
    (only : ∀ ts₁ us₁, Spec.Instr_ok C i ⟨ts₁, [], us₁⟩ → ts₁ = ts ∧ us₁ = us) : Plain C cs K i := by
  intro ts' us'
  rw [h]
  constructor
  · intro e; cases e; exact ⟨ts, us, ok, gt, gu, ct.symm, cu.symm⟩
  · rintro ⟨ts₁, us₁, o, _, _, rfl, rfl⟩
    obtain ⟨rfl, rfl⟩ := only _ _ o
    rw [ct, cu]

/-! ## Numbers and vectors -/

local macro "fixed" : tactic => `(tactic| exact plain_fixed rfl (by constructor) (by simp [ValType.Every, good_num, good_addr]) (by simp [ValType.Every, good_num, good_addr]) (by simp) (by simp)
  (fun _ _ h => by cases h; exact ⟨rfl, rfl⟩))

theorem plain_nop : Plain C cs K .NOP := by fixed
theorem plain_fence : Plain C cs K .ATOMIC_FENCE := by fixed
theorem plain_const (nt : NumType) (c : Num_ nt) : Plain C cs K (.CONST nt c) := by fixed
theorem plain_unop (nt : NumType) (op : UnOp nt) : Plain C cs K (.UNOP nt op) := by fixed
theorem plain_binop (nt : NumType) (op : BinOp nt) : Plain C cs K (.BINOP nt op) := by fixed
theorem plain_testop (nt : NumType) (op : TestOp nt) : Plain C cs K (.TESTOP nt op) := by fixed
theorem plain_relop (nt : NumType) (op : RelOp nt) : Plain C cs K (.RELOP nt op) := by fixed
theorem plain_cvtop (a b : NumType) (op : CvtOp b a) : Plain C cs K (.CVTOP a b op) := by fixed
theorem plain_wideop (nt : NumType) (op : Wideop_ nt) : Plain C cs K (.WIDEOP nt op) := by fixed
theorem plain_extwideop (nt : NumType) (op : ExtWideop_ nt) : Plain C cs K (.EXTWIDEOP nt op) := by fixed
theorem plain_ref_i31 : Plain C cs K .REF_I31 := by
  exact plain_fixed rfl .ref_i31 (good_one trivial) (good_one (good_abs rfl)) rfl rfl fun _ _ h => by cases h; exact ⟨rfl, rfl⟩
theorem plain_i31_get (sx : Sx) : Plain C cs K (.I31_GET sx) := by
  exact plain_fixed rfl .i31_get (good_one (good_abs rfl)) (good_one trivial) rfl rfl fun _ _ h => by cases h; exact ⟨rfl, rfl⟩
theorem plain_ref_eq : Plain C cs K .REF_EQ := by
  exact plain_fixed rfl .ref_eq (good_two (good_abs rfl) (good_abs rfl)) (good_one trivial) rfl rfl fun _ _ h => by cases h; exact ⟨rfl, rfl⟩
theorem plain_array_len : Plain C cs K .ARRAY_LEN := by
  exact plain_fixed rfl .array_len (good_one (good_abs rfl)) (good_one trivial) rfl rfl fun _ _ h => by cases h; exact ⟨rfl, rfl⟩

theorem plain_vconst (vt : VecType) (c : Vec_ vt) : Plain C cs K (.VCONST vt c) := by cases vt; fixed
theorem plain_vvunop (vt : VecType) (op : VVUnOp) : Plain C cs K (.VVUNOP vt op) := by cases vt; fixed
theorem plain_vvbinop (vt : VecType) (op : VVBinOp) : Plain C cs K (.VVBINOP vt op) := by cases vt; fixed
theorem plain_vvternop (vt : VecType) (op : VVTernOp) : Plain C cs K (.VVTERNOP vt op) := by cases vt; fixed
theorem plain_vvtestop (vt : VecType) (op : VVTestOp) : Plain C cs K (.VVTESTOP vt op) := by cases vt; fixed
theorem plain_vunop (sh : Shape) (op : VUnOp sh) : Plain C cs K (.VUNOP sh op) := by fixed
theorem plain_vbinop (sh : Shape) (op : VBinOp sh) : Plain C cs K (.VBINOP sh op) := by fixed
theorem plain_vternop (sh : Shape) (op : VTernOp sh) : Plain C cs K (.VTERNOP sh op) := by fixed
theorem plain_vtestop (sh : Shape) (op : VTestOp sh) : Plain C cs K (.VTESTOP sh op) := by fixed
theorem plain_vrelop (sh : Shape) (op : VRelOp sh) : Plain C cs K (.VRELOP sh op) := by fixed
theorem plain_vshiftop (sh : IShape) (op : VShiftOp sh) : Plain C cs K (.VSHIFTOP sh op) := by fixed
theorem plain_vbitmask (sh : IShape) : Plain C cs K (.VBITMASK sh) := by fixed
theorem plain_vswizzlop (sh : BShape) (op : VSwizzleOp sh) : Plain C cs K (.VSWIZZLOP sh op) := by fixed
theorem plain_vextunop (a b : IShape) (op : VExtUnOp b a) : Plain C cs K (.VEXTUNOP a b op) := by fixed
theorem plain_vextbinop (a b : IShape) (op : VExtBinOp b a) : Plain C cs K (.VEXTBINOP a b op) := by fixed
theorem plain_vextternop (a b : IShape) (op : VExtTernOp b a) : Plain C cs K (.VEXTTERNOP a b op) := by fixed
theorem plain_vnarrow (a b : IShape) (sx : Sx) (h : Instr.VNARROW_ok a b sx) : Plain C cs K (.VNARROW a b sx h) := by fixed
theorem plain_vcvtop (a b : Shape) (op : VCvtOp b a) : Plain C cs K (.VCVTOP a b op) := by fixed
theorem plain_vsplat (sh : Shape) : Plain C cs K (.VSPLAT sh) := by fixed

theorem plain_extract (sh : Shape) (sx? : Option Sx) (i : LaneIdx) (h : Instr.VEXTRACT_LANE_ok sh sx? i) : Plain C cs K (.VEXTRACT_LANE sh sx? i h) := by
  intro ts' us'
  show (lane i.toNat (Spec.dim sh).i >>= fun _ => pure (_, _)) = _ ↔ _
  rw [do_ok]
  constructor
  · rintro ⟨_, l, e⟩
    cases pure_ok.mp e
    exact ⟨_, _, .vextract_lane h (lane_ok.mp l), good_one trivial, good_one (good_num _), rfl, by simp⟩
  · rintro ⟨_, _, o, _, _, rfl, rfl⟩
    cases o with | vextract_lane _ l => exact ⟨_, lane_ok.mpr l, by simp [pure, Except.pure]⟩

theorem plain_replace (sh : Shape) (i : LaneIdx) : Plain C cs K (.VREPLACE_LANE sh i) := by
  intro ts' us'
  show (lane i.toNat (Spec.dim sh).i >>= fun _ => pure (_, _)) = _ ↔ _
  rw [do_ok]
  constructor
  · rintro ⟨_, l, e⟩
    cases pure_ok.mp e
    exact ⟨_, _, .vreplace_lane (lane_ok.mp l), good_two trivial (good_num _), good_one trivial, by simp, rfl⟩
  · rintro ⟨_, _, o, _, _, rfl, rfl⟩
    cases o with | vreplace_lane l => exact ⟨_, lane_ok.mpr l, by simp [pure, Except.pure]⟩

theorem forM_ok {α : Type} {f : α → V Unit} : {xs : List α} → xs.forM f = .ok () ↔ ∀ x ∈ xs, f x = .ok ()
  | [] => by simp [pure, Except.pure]
  | x :: xs => by
    rw [show (x :: xs).forM f = (f x >>= fun _ => xs.forM f) from rfl, do_ok, List.forall_mem_cons]
    exact ⟨fun ⟨_, h, k⟩ => ⟨h, forM_ok.mp k⟩, fun ⟨h, k⟩ => ⟨_, h, forM_ok.mpr k⟩⟩

theorem plain_shuffle (sh : BShape) (is : List LaneIdx) (h : Instr.VSHUFFLE_ok sh is) : Plain C cs K (.VSHUFFLE sh is h) := by
  intro ts' us'
  show ((is.forM fun i => lane i.toNat (2 * (Spec.dim sh.shape).i)) >>= fun _ => pure (_, _)) = _ ↔ _
  rw [do_ok]
  constructor
  · rintro ⟨_, l, e⟩
    cases pure_ok.mp e
    exact ⟨_, _, .vshuffle h fun i m => lane_ok.mp (forM_ok.mp l i m), good_two trivial trivial, good_one trivial, rfl, rfl⟩
  · rintro ⟨_, _, o, _, _, rfl, rfl⟩
    cases o with | vshuffle _ l => exact ⟨_, forM_ok.mpr fun i m => lane_ok.mpr (l i m), rfl⟩

/-! ## Memories -/

theorem plain_memory_size (s : Stands C cs K) (x : MemIdx) : Plain C cs K (.MEMORY_SIZE x) := by
  intro ts' us'
  show (look "memory" K.mems x >>= fun mt => pure ([], [mt.addrtype.toValType])) = _ ↔ _
  rw [do_ok]
  constructor
  · rintro ⟨⟨a, l, h⟩, e, p⟩; cases pure_ok.mp p; exact ⟨_, _, .memory_size (s.mem.mp e), good_none, good_one (good_addr a), rfl, by simp⟩
  · rintro ⟨_, _, o, _, _, rfl, rfl⟩; cases o with | memory_size e => exact ⟨_, s.mem.mpr e, by simp [pure, Except.pure]⟩

theorem plain_memory_grow (s : Stands C cs K) (x : MemIdx) : Plain C cs K (.MEMORY_GROW x) := by
  intro ts' us'
  show (look "memory" K.mems x >>= fun mt => pure ([mt.addrtype.toValType], [mt.addrtype.toValType])) = _ ↔ _
  rw [do_ok]
  constructor
  · rintro ⟨⟨a, l, h⟩, e, p⟩; cases pure_ok.mp p; exact ⟨_, _, .memory_grow (s.mem.mp e), good_one (good_addr a), good_one (good_addr a), by simp, by simp⟩
  · rintro ⟨_, _, o, _, _, rfl, rfl⟩; cases o with | memory_grow e => exact ⟨_, s.mem.mpr e, by simp [pure, Except.pure]⟩

theorem plain_memory_fill (s : Stands C cs K) (x : MemIdx) : Plain C cs K (.MEMORY_FILL x) := by
  intro ts' us'
  show (look "memory" K.mems x >>= fun mt => pure ([mt.addrtype.toValType, .I32, mt.addrtype.toValType], [])) = _ ↔ _
  rw [do_ok]
  constructor
  · rintro ⟨⟨a, l, h⟩, e, p⟩; cases pure_ok.mp p; exact ⟨_, _, .memory_fill (s.mem.mp e), good_cons (good_addr a) (good_two trivial (good_addr a)), good_none, by simp, rfl⟩
  · rintro ⟨_, _, o, _, _, rfl, rfl⟩; cases o with | memory_fill e => exact ⟨_, s.mem.mpr e, by simp [pure, Except.pure]⟩

theorem plain_memory_copy (s : Stands C cs K) (x y : MemIdx) : Plain C cs K (.MEMORY_COPY x y) := by
  intro ts' us'
  show (look "memory" K.mems x >>= fun m₁ => look "memory" K.mems y >>= fun m₂ => pure ([m₁.addrtype.toValType, m₂.addrtype.toValType, (Spec.minat m₁.addrtype m₂.addrtype).toValType], [])) = _ ↔ _
  simp only [do_ok]
  constructor
  · rintro ⟨⟨a, l, h⟩, e, ⟨b, l', h'⟩, e', p⟩; cases pure_ok.mp p
    exact ⟨_, _, .memory_copy (s.mem.mp e) (s.mem.mp e'), good_cons (good_addr a) (good_two (good_addr b) (good_addr _)), good_none, by simp, rfl⟩
  · rintro ⟨_, _, o, _, _, rfl, rfl⟩; cases o with | memory_copy e e' => exact ⟨_, s.mem.mpr e, _, s.mem.mpr e', by simp [pure, Except.pure]⟩

theorem data_unit (s : Stands C cs K) {y : DataIdx} {u : Unit} : data K y = .ok u ↔ C.DATAS[y.toNat]? = some .OK := s.data

theorem plain_memory_init (s : Stands C cs K) (x : MemIdx) (y : DataIdx) : Plain C cs K (.MEMORY_INIT x y) := by
  intro ts' us'
  show (look "memory" K.mems x >>= fun mt => data K y >>= fun _ => pure ([mt.addrtype.toValType, .I32, .I32], [])) = _ ↔ _
  simp only [do_ok]
  constructor
  · rintro ⟨⟨a, l, h⟩, e, _, e', p⟩; cases pure_ok.mp p
    exact ⟨_, _, .memory_init (s.mem.mp e) ((data_unit s).mp e'), good_cons (good_addr a) (good_two trivial trivial), good_none, by simp, rfl⟩
  · rintro ⟨_, _, o, _, _, rfl, rfl⟩; cases o with | memory_init e e' => exact ⟨_, s.mem.mpr e, (), (data_unit s).mpr e', by simp [pure, Except.pure]⟩

theorem plain_data_drop (s : Stands C cs K) (y : DataIdx) : Plain C cs K (.DATA_DROP y) := by
  intro ts' us'
  show (data K y >>= fun _ => pure ([], [])) = _ ↔ _
  rw [do_ok]
  constructor
  · rintro ⟨_, e', p⟩; cases pure_ok.mp p; exact ⟨_, _, .data_drop ((data_unit s).mp e'), good_none, good_none, rfl, rfl⟩
  · rintro ⟨_, _, o, _, _, rfl, rfl⟩; cases o with | data_drop e' => exact ⟨(), (data_unit s).mpr e', rfl⟩

/-! ### Loads and stores -/

/-- A load has the whole type, or a packed one of integers; so each form of the instruction has its rule. -/
theorem load_rule {nt : NumType} {op : Option (LoadOp nt)} {x : MemIdx} {ao : MemArg} {at_ : AddrType} {lim : Limits} {sh : Option Share} (m : C.MEMS[x.toNat]? = some (.PAGE at_ lim sh)) (ok : Spec.Memarg_ok ao at_ (loadBits nt op)) :
    Spec.Instr_ok C (.LOAD nt op x ao) ⟨[at_.toValType], [], [nt.toValType]⟩ := by
  cases op with
  | none => exact .load_num m ok
  | some op => cases nt with
    | I32 => obtain ⟨⟨N, h⟩, sx, h'⟩ := op; exact .load_pack (inn := .I32) h h' m ok
    | I64 => obtain ⟨⟨N, h⟩, sx, h'⟩ := op; exact .load_pack (inn := .I64) h h' m ok
    | F32 => exact nomatch op
    | F64 => exact nomatch op

theorem store_rule {nt : NumType} {op : Option (StoreOp nt)} {x : MemIdx} {ao : MemArg} {at_ : AddrType} {lim : Limits} {sh : Option Share} (m : C.MEMS[x.toNat]? = some (.PAGE at_ lim sh)) (ok : Spec.Memarg_ok ao at_ (storeBits nt op)) :
    Spec.Instr_ok C (.STORE nt op x ao) ⟨[at_.toValType, nt.toValType], [], []⟩ := by
  cases op with
  | none => exact .store_num m ok
  | some op => cases nt with
    | I32 => obtain ⟨⟨N, h⟩, h'⟩ := op; exact .store_pack (inn := .I32) h h' m ok
    | I64 => obtain ⟨⟨N, h⟩, h'⟩ := op; exact .store_pack (inn := .I64) h h' m ok
    | F32 => exact nomatch op
    | F64 => exact nomatch op

theorem load_only {nt : NumType} {op : Option (LoadOp nt)} {x : MemIdx} {ao : MemArg} {ts us : List ValType} {xs : List LocalIdx} (h : Spec.Instr_ok C (.LOAD nt op x ao) ⟨ts, xs, us⟩) :
    ∃ at_ lim sh, C.MEMS[x.toNat]? = some (.PAGE at_ lim sh) ∧ Spec.Memarg_ok ao at_ (loadBits nt op) ∧ ts = [at_.toValType] ∧ us = [nt.toValType] := by
  generalize e : Instr.LOAD nt op x ao = i at h
  generalize e' : InstrType.mk ts xs us = it at h
  cases h with
  | load_num m ok => cases e; cases e'; exact ⟨_, _, _, m, ok, rfl, rfl⟩
  | @load_pack _ inn N sx _ _ at_ lim sh h h' m ok => cases inn <;> (cases e; cases e'; exact ⟨_, _, _, m, ok, rfl, rfl⟩)
  | _ => cases e

theorem store_only {nt : NumType} {op : Option (StoreOp nt)} {x : MemIdx} {ao : MemArg} {ts us : List ValType} {xs : List LocalIdx} (h : Spec.Instr_ok C (.STORE nt op x ao) ⟨ts, xs, us⟩) :
    ∃ at_ lim sh, C.MEMS[x.toNat]? = some (.PAGE at_ lim sh) ∧ Spec.Memarg_ok ao at_ (storeBits nt op) ∧ ts = [at_.toValType, nt.toValType] ∧ us = [] := by
  generalize e : Instr.STORE nt op x ao = i at h
  generalize e' : InstrType.mk ts xs us = it at h
  cases h with
  | store_num m ok => cases e; cases e'; exact ⟨_, _, _, m, ok, rfl, rfl⟩
  | @store_pack _ inn N _ _ at_ lim sh h h' m ok => cases inn <;> (cases e; cases e'; exact ⟨_, _, _, m, ok, rfl, rfl⟩)
  | _ => cases e

theorem plain_load (s : Stands C cs K) (nt : NumType) (op : Option (LoadOp nt)) (x : MemIdx) (ao : MemArg) : Plain C cs K (.LOAD nt op x ao) := by
  intro ts' us'
  show (access K x ao (loadBits nt op) >>= fun t => pure ([t], [nt.toValType])) = _ ↔ _
  rw [do_ok]
  constructor
  · rintro ⟨_, e, p⟩; obtain ⟨at_, lim, sh, m, ok, rfl⟩ := (access_ok s).mp e; cases pure_ok.mp p
    exact ⟨_, _, load_rule m ok, good_one (good_addr _), good_one (good_num _), by simp, by simp⟩
  · rintro ⟨_, _, o, _, _, rfl, rfl⟩; obtain ⟨at_, lim, sh, m, ok, rfl, rfl⟩ := load_only o
    exact ⟨_, (access_ok s).mpr ⟨at_, lim, sh, m, ok, rfl⟩, by simp [pure, Except.pure]⟩

theorem plain_store (s : Stands C cs K) (nt : NumType) (op : Option (StoreOp nt)) (x : MemIdx) (ao : MemArg) : Plain C cs K (.STORE nt op x ao) := by
  intro ts' us'
  show (access K x ao (storeBits nt op) >>= fun t => pure ([t, nt.toValType], [])) = _ ↔ _
  rw [do_ok]
  constructor
  · rintro ⟨_, e, p⟩; obtain ⟨at_, lim, sh, m, ok, rfl⟩ := (access_ok s).mp e; cases pure_ok.mp p
    exact ⟨_, _, store_rule m ok, good_two (good_addr _) (good_num _), good_none, by simp, rfl⟩
  · rintro ⟨_, _, o, _, _, rfl, rfl⟩; obtain ⟨at_, lim, sh, m, ok, rfl, rfl⟩ := store_only o
    exact ⟨_, (access_ok s).mpr ⟨at_, lim, sh, m, ok, rfl⟩, by simp [pure, Except.pure]⟩

theorem plain_vload (s : Stands C cs K) (vt : VecType) (op : Option (VLoadOp vt)) (x : MemIdx) (ao : MemArg) : Plain C cs K (.VLOAD vt op x ao) := by
  intro ts' us'
  cases vt
  show (access K x ao (vloadBits op) >>= fun t => pure ([t], [ValType.V128])) = _ ↔ _
  rw [do_ok]
  constructor
  · rintro ⟨_, e, p⟩; obtain ⟨at_, lim, sh, m, ok, rfl⟩ := (access_ok s).mp e; cases pure_ok.mp p
    refine ⟨_, _, ?_, good_one (good_addr at_), good_one (good_vec .V128), by simp, rfl⟩
    cases op with
    | none => exact .vload_num m ok
    | some op => cases op with
      | SHAPE_X sz M sx h => obtain ⟨N, h₀⟩ := sz; exact .vload_pack h₀ h m ok
      | SPLAT sz => obtain ⟨N, h₀⟩ := sz; exact .vload_splat h₀ m ok
      | ZERO sz h => obtain ⟨N, h₀⟩ := sz; exact .vload_zero h₀ h m ok
  · rintro ⟨ts, us, o, _, _, rfl, rfl⟩
    have : ∃ at_ lim sh, C.MEMS[x.toNat]? = some (.PAGE at_ lim sh) ∧ Spec.Memarg_ok ao at_ (vloadBits op) ∧ ts = [at_.toValType] ∧ us = [ValType.V128] := by
      cases o with
      | vload_num m ok | vload_pack _ _ m ok | vload_splat _ m ok | vload_zero _ _ m ok => exact ⟨_, _, _, m, ok, rfl, rfl⟩
    obtain ⟨at_, lim, sh, m, ok, rfl, rfl⟩ := this
    exact ⟨_, (access_ok s).mpr ⟨at_, lim, sh, m, ok, rfl⟩, by simp [pure, Except.pure]⟩

theorem plain_vstore (s : Stands C cs K) (vt : VecType) (x : MemIdx) (ao : MemArg) : Plain C cs K (.VSTORE vt x ao) := by
  intro ts' us'
  cases vt
  show (access K x ao 128 >>= fun t => pure ([t, .V128], [])) = _ ↔ _
  rw [do_ok]
  constructor
  · rintro ⟨_, e, p⟩; obtain ⟨at_, lim, sh, m, ok, rfl⟩ := (access_ok s).mp e; cases pure_ok.mp p
    exact ⟨_, _, .vstore m ok, good_two (good_addr at_) (good_vec .V128), good_none, by simp, rfl⟩
  · rintro ⟨_, _, o, _, _, rfl, rfl⟩
    cases o with | vstore m ok => exact ⟨_, (access_ok s).mpr ⟨_, _, _, m, ok, rfl⟩, by simp [pure, Except.pure]⟩

theorem plain_vload_lane (s : Stands C cs K) (vt : VecType) (sz : Sz) (x : MemIdx) (ao : MemArg) (i : LaneIdx) : Plain C cs K (.VLOAD_LANE vt sz x ao i) := by
  intro ts' us'
  cases vt
  obtain ⟨d, n, _⟩ := sz_cases sz
  show (access K x ao sz.i >>= fun t => lane i.toNat (128 / sz.i) >>= fun _ => pure ([t, ValType.V128], [ValType.V128])) = _ ↔ _
  simp only [do_ok]
  constructor
  · rintro ⟨_, e, _, l, p⟩; obtain ⟨at_, lim, sh, m, ok, rfl⟩ := (access_ok s).mp e; cases pure_ok.mp p
    obtain ⟨N, h⟩ := sz
    exact ⟨_, _, .vload_lane h m ok n ((lt_lanes d n).mpr (lane_ok.mp l)), good_two (good_addr at_) (good_vec .V128), good_one (good_vec .V128), by simp, rfl⟩
  · rintro ⟨_, _, o, _, _, rfl, rfl⟩
    cases o with | vload_lane _ m ok _ l => exact ⟨_, (access_ok s).mpr ⟨_, _, _, m, ok, rfl⟩, (), lane_ok.mpr ((lt_lanes d n).mp l), by simp [pure, Except.pure]⟩

theorem plain_vstore_lane (s : Stands C cs K) (vt : VecType) (sz : Sz) (x : MemIdx) (ao : MemArg) (i : LaneIdx) : Plain C cs K (.VSTORE_LANE vt sz x ao i) := by
  intro ts' us'
  cases vt
  obtain ⟨d, n, _⟩ := sz_cases sz
  show (access K x ao sz.i >>= fun t => lane i.toNat (128 / sz.i) >>= fun _ => pure ([t, .V128], [])) = _ ↔ _
  simp only [do_ok]
  constructor
  · rintro ⟨_, e, _, l, p⟩; obtain ⟨at_, lim, sh, m, ok, rfl⟩ := (access_ok s).mp e; cases pure_ok.mp p
    obtain ⟨N, h⟩ := sz
    exact ⟨_, _, .vstore_lane h m ok n ((lt_lanes d n).mpr (lane_ok.mp l)), good_two (good_addr at_) (good_vec .V128), good_none, by simp, rfl⟩
  · rintro ⟨_, _, o, _, _, rfl, rfl⟩
    cases o with | vstore_lane _ m ok _ l => exact ⟨_, (access_ok s).mpr ⟨_, _, _, m, ok, rfl⟩, (), lane_ok.mpr ((lt_lanes d n).mp l), by simp [pure, Except.pure]⟩

/-! ### Atomic accesses -/

theorem size_inn (inn : Inn) : Spec.sizenn inn.toNumType = Spec.size inn.toNumType := rfl

theorem inn_val (inn : Inn) : inn.toValType = inn.toNumType.toValType := by cases inn <;> rfl

/-- How the rules for atomic accesses are made: one for a whole integer, and one for a part of it. -/
theorem atomic_forms {P : (nt : NumType) → Option (StoreOp nt) → Prop} {N : Nat} {inn : Inn} (op : Option (StoreOp inn.toNumType)) (bits : storeBits inn.toNumType op = N) (whole : N = Spec.sizenn inn.toNumType → P inn.toNumType none)
    (part : ∀ (K : Nat) (h : Sz.mk_ok K) (h' : StoreOp.Inn.mk_ok inn (Sz.mk K h)), N = K → P inn.toNumType (some (cast (StoreOp_of_Inn inn) (StoreOp.Inn.mk (Sz.mk K h) h')))) : P inn.toNumType op := by
  cases op with
  | none => exact whole bits.symm
  | some op => cases inn with
    | I32 => obtain ⟨⟨K, h⟩, h'⟩ := op; exact part K h h' bits.symm
    | I64 => obtain ⟨⟨K, h⟩, h'⟩ := op; exact part K h h' bits.symm

theorem part_bits (inn : Inn) (K : Nat) (h : Sz.mk_ok K) (h' : StoreOp.Inn.mk_ok inn (Sz.mk K h)) : storeBits inn.toNumType (some (cast (StoreOp_of_Inn inn) (StoreOp.Inn.mk (Sz.mk K h) h'))) = K := by cases inn <;> rfl

theorem plain_atomic_load (s : Stands C cs K) (nt : NumType) (op : Option (StoreOp nt)) (x : MemIdx) (ao : MemArg) : Plain C cs K (.ATOMIC_LOAD nt op x ao) := by
  intro ts' us'
  show (atomic K x ao nt (storeBits nt op) >>= fun t => pure ([t], [nt.toValType])) = _ ↔ _
  rw [do_ok]
  constructor
  · rintro ⟨_, e, p⟩; obtain ⟨⟨inn, rfl⟩, at_, lim, sh, m, ok, rfl⟩ := (atomic_ok s (storeBits_cases _ _)).mp e; cases pure_ok.mp p
    refine ⟨[at_.toValType], [inn.toValType], ?_, good_one (good_addr _), good_one (inn_val inn ▸ good_num _), by simp, by simp [inn_val]⟩
    exact atomic_forms (P := fun nt op => Spec.Instr_ok C (.ATOMIC_LOAD nt op x ao) ⟨[at_.toValType], [], [inn.toValType]⟩) op rfl (fun e => .atomic_load_num m (e ▸ ok)) fun N h h' e => .atomic_load_pack h h' m (e ▸ ok)
  · rintro ⟨_, _, o, _, _, rfl, rfl⟩
    cases o with
    | @atomic_load_num _ inn _ _ at_ _ _ m ok => exact ⟨_, (atomic_ok s (size_cases _)).mpr ⟨⟨inn, rfl⟩, _, _, _, m, ok, rfl⟩, by simp [pure, Except.pure, inn_val]⟩
    | @atomic_load_pack _ inn N _ _ at_ _ _ h h' m ok =>
      exact ⟨_, (atomic_ok s (storeBits_cases _ _)).mpr ⟨⟨inn, rfl⟩, _, _, _, m, by rw [part_bits]; exact ok, rfl⟩, by simp [pure, Except.pure, inn_val]⟩

theorem plain_atomic_store (s : Stands C cs K) (nt : NumType) (op : Option (StoreOp nt)) (x : MemIdx) (ao : MemArg) : Plain C cs K (.ATOMIC_STORE nt op x ao) := by
  intro ts' us'
  show (atomic K x ao nt (storeBits nt op) >>= fun t => pure ([t, nt.toValType], [])) = _ ↔ _
  rw [do_ok]
  constructor
  · rintro ⟨_, e, p⟩; obtain ⟨⟨inn, rfl⟩, at_, lim, sh, m, ok, rfl⟩ := (atomic_ok s (storeBits_cases _ _)).mp e; cases pure_ok.mp p
    refine ⟨[at_.toValType, inn.toValType], [], ?_, good_two (good_addr _) (inn_val inn ▸ good_num _), good_none, by simp [inn_val], rfl⟩
    exact atomic_forms (P := fun nt op => Spec.Instr_ok C (.ATOMIC_STORE nt op x ao) ⟨[at_.toValType, inn.toValType], [], []⟩) op rfl (fun e => .atomic_store_num m (e ▸ ok)) fun N h h' e => .atomic_store_pack h h' m (e ▸ ok)
  · rintro ⟨_, _, o, _, _, rfl, rfl⟩
    cases o with
    | @atomic_store_num _ inn _ _ at_ _ _ m ok => exact ⟨_, (atomic_ok s (size_cases _)).mpr ⟨⟨inn, rfl⟩, _, _, _, m, ok, rfl⟩, by simp [pure, Except.pure, inn_val]⟩
    | @atomic_store_pack _ inn N _ _ at_ _ _ h h' m ok =>
      exact ⟨_, (atomic_ok s (storeBits_cases _ _)).mpr ⟨⟨inn, rfl⟩, _, _, _, m, by rw [part_bits]; exact ok, rfl⟩, by simp [pure, Except.pure, inn_val]⟩

theorem plain_atomic_rmw (s : Stands C cs K) (nt : NumType) (op : Option (StoreOp nt)) (a : Atop) (x : MemIdx) (ao : MemArg) : Plain C cs K (.ATOMIC_RMW nt op a x ao) := by
  intro ts' us'
  show (atomic K x ao nt (storeBits nt op) >>= fun t => pure ([t, nt.toValType], [nt.toValType])) = _ ↔ _
  rw [do_ok]
  constructor
  · rintro ⟨_, e, p⟩; obtain ⟨⟨inn, rfl⟩, at_, lim, sh, m, ok, rfl⟩ := (atomic_ok s (storeBits_cases _ _)).mp e; cases pure_ok.mp p
    refine ⟨[at_.toValType, inn.toValType], [inn.toValType], ?_, good_two (good_addr _) (inn_val inn ▸ good_num _), good_one (inn_val inn ▸ good_num _), by simp [inn_val], by simp [inn_val]⟩
    exact atomic_forms (P := fun nt op => Spec.Instr_ok C (.ATOMIC_RMW nt op a x ao) ⟨[at_.toValType, inn.toValType], [], [inn.toValType]⟩) op rfl (fun e => .atomic_rmw_num m (e ▸ ok)) fun N h h' e => .atomic_rmw_pack h h' m (e ▸ ok)
  · rintro ⟨_, _, o, _, _, rfl, rfl⟩
    cases o with
    | @atomic_rmw_num _ inn _ _ _ at_ _ _ m ok => exact ⟨_, (atomic_ok s (size_cases _)).mpr ⟨⟨inn, rfl⟩, _, _, _, m, ok, rfl⟩, by simp [pure, Except.pure, inn_val]⟩
    | @atomic_rmw_pack _ inn N _ _ _ at_ _ _ h h' m ok =>
      exact ⟨_, (atomic_ok s (storeBits_cases _ _)).mpr ⟨⟨inn, rfl⟩, _, _, _, m, by rw [part_bits]; exact ok, rfl⟩, by simp [pure, Except.pure, inn_val]⟩

theorem plain_atomic_cmpxchg (s : Stands C cs K) (nt : NumType) (op : Option (StoreOp nt)) (x : MemIdx) (ao : MemArg) : Plain C cs K (.ATOMIC_CMPXCHG nt op x ao) := by
  intro ts' us'
  show (atomic K x ao nt (storeBits nt op) >>= fun t => pure ([t, nt.toValType, nt.toValType], [nt.toValType])) = _ ↔ _
  rw [do_ok]
  constructor
  · rintro ⟨_, e, p⟩; obtain ⟨⟨inn, rfl⟩, at_, lim, sh, m, ok, rfl⟩ := (atomic_ok s (storeBits_cases _ _)).mp e; cases pure_ok.mp p
    refine ⟨[at_.toValType, inn.toValType, inn.toValType], [inn.toValType], ?_, good_cons (good_addr _) (good_two (inn_val inn ▸ good_num _) (inn_val inn ▸ good_num _)), good_one (inn_val inn ▸ good_num _), by simp [inn_val], by simp [inn_val]⟩
    exact atomic_forms (P := fun nt op => Spec.Instr_ok C (.ATOMIC_CMPXCHG nt op x ao) ⟨[at_.toValType, inn.toValType, inn.toValType], [], [inn.toValType]⟩) op rfl (fun e => .atomic_cmpxchg_num m (e ▸ ok)) fun N h h' e => .atomic_cmpxchg_pack h h' m (e ▸ ok)
  · rintro ⟨_, _, o, _, _, rfl, rfl⟩
    cases o with
    | @atomic_cmpxchg_num _ inn _ _ at_ _ _ m ok => exact ⟨_, (atomic_ok s (size_cases _)).mpr ⟨⟨inn, rfl⟩, _, _, _, m, ok, rfl⟩, by simp [pure, Except.pure, inn_val]⟩
    | @atomic_cmpxchg_pack _ inn N _ _ at_ _ _ h h' m ok =>
      exact ⟨_, (atomic_ok s (storeBits_cases _ _)).mpr ⟨⟨inn, rfl⟩, _, _, _, m, by rw [part_bits]; exact ok, rfl⟩, by simp [pure, Except.pure, inn_val]⟩

theorem plain_memory_notify (s : Stands C cs K) (x : MemIdx) (ao : MemArg) : Plain C cs K (.MEMORY_NOTIFY x ao) := by
  intro ts' us'
  show (atomic K x ao .I32 32 >>= fun t => pure ([t, .I32], [ValType.I32])) = _ ↔ _
  rw [do_ok]
  constructor
  · rintro ⟨_, e, p⟩; obtain ⟨_, at_, lim, sh, m, ok, rfl⟩ := (atomic_ok s (by decide)).mp e; cases pure_ok.mp p
    exact ⟨_, _, .memory_notify m ok, good_two (good_addr _) trivial, good_one trivial, by simp, rfl⟩
  · rintro ⟨_, _, o, _, _, rfl, rfl⟩
    cases o with | memory_notify m ok => exact ⟨_, (atomic_ok s (by decide)).mpr ⟨⟨.I32, rfl⟩, _, _, _, m, ok, rfl⟩, by simp [pure, Except.pure]⟩

theorem plain_memory_wait (s : Stands C cs K) (nt : NumType) (x : MemIdx) (ao : MemArg) : Plain C cs K (.MEMORY_WAIT nt x ao) := by
  intro ts' us'
  show (atomic K x ao nt (Spec.size nt) >>= fun t => pure ([t, nt.toValType, .I64], [ValType.I32])) = _ ↔ _
  rw [do_ok]
  constructor
  · rintro ⟨_, e, p⟩; obtain ⟨⟨inn, rfl⟩, at_, lim, sh, m, ok, rfl⟩ := (atomic_ok s (size_cases _)).mp e; cases pure_ok.mp p
    exact ⟨_, _, .memory_wait m ok, good_cons (good_addr _) (good_two (inn_val inn ▸ good_num _) trivial), good_one trivial, by simp [inn_val], rfl⟩
  · rintro ⟨_, _, o, _, _, rfl, rfl⟩
    cases o with | @memory_wait _ inn _ _ _ _ _ m ok => exact ⟨_, (atomic_ok s (size_cases _)).mpr ⟨⟨inn, rfl⟩, _, _, _, m, ok, rfl⟩, by simp [pure, Except.pure, inn_val]⟩

end Wasm.Validation
