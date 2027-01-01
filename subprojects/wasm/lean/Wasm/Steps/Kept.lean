import Wasm.Steps.Step

/-!
# What every step keeps

`step_spec` asks something of a configuration. It is so for every step that the machine takes from one where it is so (spec 016 FR16).
-/

namespace Wasm.Machine

open Steps Types Validation

variable {P : Profile} {c : Config}

/-! ## Instructions without a fence -/

mutual
/-- No `atomic.fence` is in the instruction: its rule is one for threads only. -/
def NoFence : Instr → Prop
  | .ATOMIC_FENCE => False
  | .BLOCK _ is | .LOOP _ is | .TRY_TABLE _ _ is | .TRY_DELEGATE _ is _ => NoFences is
  | .IF_ELSE _ is is' => NoFences is ∧ NoFences is'
  | .TRY _ is cs => NoFences is ∧ NoFenceClauses cs
  | _ => True
termination_by structural i => i
def NoFences : List Instr → Prop
  | [] => True
  | i :: is => NoFence i ∧ NoFences is
termination_by structural is => is
def NoFenceClauses : List Clause → Prop
  | [] => True
  | c :: cs => NoFenceClause c ∧ NoFenceClauses cs
termination_by structural cs => cs
def NoFenceClause : Clause → Prop
  | .CATCH _ is | .CATCH_ALL is => NoFences is
termination_by structural c => c
end

theorem noFences_iff : {is : List Instr} → NoFences is ↔ ∀ i ∈ is, NoFence i
  | [] => by simp [NoFences]
  | i :: is => by simp [NoFences, noFences_iff (is := is)]

/-! ## The invariant -/

/-- An instruction in the code of a function as it runs. -/
def Runs (i : Instr) : Prop := InCode i ∧ NoFence i

/-- All of these may stand in the code. -/
abbrev Code (is : List Instr) : Prop := ∀ i ∈ is, Runs i

theorem code_written {is : List Instr} (w : AllWritten is) (n : NoFences is) : Code is := fun i m => ⟨.written (allWritten_iff.mp w i m), noFences_iff.mp n i m⟩

theorem runs_value (v : Val) : Runs v.toInstr := ⟨.value v, by cases v <;> trivial⟩

theorem runs_written {i : Instr} (w : Written i) (n : NoFence i) : Runs i := ⟨.written w, n⟩

theorem runs_invoked (dt : DefType) : Runs (.CALL_REF dt.toTypeUse) := ⟨.invoked dt, trivial⟩

theorem code_nil : Code [] := fun _ m => by cases m
theorem code_append {is js : List Instr} (h : Code is) (h' : Code js) : Code (is ++ js) := fun i m => (List.mem_append.mp m).elim (h i) (h' i)
theorem code_cons {i : Instr} {is : List Instr} (h : Runs i) (h' : Code is) : Code (i :: is) := fun j m => (List.mem_cons.mp m).elim (fun e => e ▸ h) (h' j)

/-- The clauses of a legacy `try`. -/
def ClausesRun (cs : List Clause) : Prop := ClausesWritten cs ∧ NoFenceClauses cs

structure BlockKept (b : Block) : Prop where
  good : b.Good
  again : Code b.again
  rest : Code b.rest
  clauses : ∀ cs, b.handler = .legacy cs → ClausesRun cs

structure FrameKept (f : Frame) : Prop where
  home : TypesOf f.home
  blocks : ∀ b ∈ f.blocks, BlockKept b
  code : Code f.code

/-- A heap type in the type of a global: a closed one. While a module is instantiated, its own globals are in the store with their types as they are written, where an index can stand, until the instance gets others with closed types. -/
def Named (a : HeapType) : Prop := ClosedHeap a ∨ ∃ x, a = .IDX x

/-- What an import is compared with has closed types. -/
structure ExternsIn (s : Store) : Prop where
  tags : ∀ (a : Nat) (d : DefType), s.tags[a]? = some d → ClosedHeap d.toHeapType
  globals : ∀ (a : Nat) (g : GlobalInst), s.globals[a]? = some g → g.TYPE.valtype.Every Named
  tables : ∀ (a : Nat) (t : Table), s.tables[a]? = some t → ClosedHeap t.type.reftype.heaptype

structure StoreKept (s : Store) : Prop where
  functions : FunctionsIn s
  types : TypesIn s
  alone : Alone s
  externs : ExternsIn s
  instances : ∀ (a : Nat) (i : Instance), s.instances[a]? = some i → TypesOf i
  /-- The types of a function's parameters are closed, as its own is: arguments from outside are compared with them. -/
  params : ∀ (a : Nat) (f : Function) (as bs : List ValType), s.funcs[a]? = some f → expand f.type = some (.FUNC as bs) → ∀ t ∈ as, t.Every ClosedHeap
  bodies : ∀ (a : Nat) (f : Function) (x : TypeIdx) (ls : List Local) (body : List Instr), s.funcs[a]? = some f → f.code = .FUNC x ls body → Code body

/-- What `step_spec` asks of a configuration, and of all that can come next. -/
structure Kept (c : Config) : Prop where
  store : StoreKept c.store
  frame : FrameKept c.frame
  callers : ∀ f ∈ c.callers, FrameKept f
  deep : c.depth = c.callers.length

theorem Kept.sound (k : Kept c) : Sound c := ⟨k.store.functions, k.store.types, k.store.alone, k.frame.home, fun b m => (k.frame.blocks b m).good, k.deep⟩

/-- All configurations that an answer names are as they were before, and so is a store where the run ends. Only a limit of the profile ends one early. -/
def Keeps (P : Profile) : Option Next → Prop
  | some (.step c) => Kept c
  | some (.ask cs) => ∀ c, cs.Has c → Kept c
  | some (.host _ _ c) | some (.wait _ _ _ _ _ c) | some (.notify _ _ _ c) => Kept c
  | some (.done s o) => StoreKept s ∧ ∀ d most, o = .exhausted d most → P.allowed d = some most
  | _ => True

theorem keeps_bind {α : Type} {o : Option α} {f : α → Option Next} (h : ∀ a, o = some a → Keeps P (f a)) : Keeps P (o.bind f) := by
  cases o with
  | none => trivial
  | some a => exact h a rfl

/-- Only the values on the stack are others. -/
theorem Kept.put (k : Kept c) (vs : List Val) : Kept (c.put vs) := ⟨k.store, ⟨k.frame.home, k.frame.blocks, k.frame.code⟩, k.callers, k.deep⟩

theorem Kept.trap (k : Kept c) (why : Trap) : Keeps P (c.trap why) := ⟨k.store, by simp⟩

theorem Kept.go (k : Kept c) (vs : List Val) {is : List Instr} (h : Code is) : Kept (c.go vs is) :=
  ⟨k.store, ⟨k.frame.home, k.frame.blocks, fun i m => (List.mem_append.mp m).elim (h i) (k.frame.code i)⟩, k.callers, k.deep⟩

/-- Only the store is another. -/
theorem Kept.withStore (k : Kept c) {s : Store} (h : StoreKept s) : Kept { c with store := s } := ⟨h, k.frame, k.callers, k.deep⟩

/-! ## Operators -/

theorem keeps_compute (k : Kept c) (i : Instr) : Keeps P (compute P i c) := by
  rw [compute_eq]
  refine keeps_bind fun p _ => ?_
  cases p.1 with
  | error why => exact ⟨k.store, by simp⟩
  | ok r =>
    simp only
    split
    · cases r.get 0 with
      | none => trivial
      | some v => exact k.put _
    · intro c' has
      obtain ⟨v, _, rfl⟩ := Results.has_map.mp has
      exact k.put _

/-! ## The store with something else in it -/

/-- What the theorems ask of a store is about its functions, the types of what it has and whether a memory is shared, so a store with the same functions and instances, and types as good, is as good. -/
theorem StoreKept.change {s s' : Store} (k : StoreKept s) (funcs : s'.funcs = s.funcs) (instances : s'.instances = s.instances)
    (structs : ∀ (a : Nat) (i : Struct), s'.structs[a]? = some i → ClosedHeap i.type.toHeapType ∧ ∃ fts, expand i.type = some (.STRUCT fts))
    (arrays : ∀ (a : Nat) (i : Arr), s'.arrays[a]? = some i → ClosedHeap i.type.toHeapType ∧ ∃ ft, expand i.type = some (.ARRAY ft))
    (mems : ∀ (a : Nat) (m : Memory), s'.mems[a]? = some m → m.type.share? = none) (externs : ExternsIn s') : StoreKept s' := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, structs, arrays⟩, mems, externs, ?_, ?_, ?_⟩
  · rw [funcs]; exact k.functions.shape
  · rw [funcs, instances]; exact k.functions.home
  · rw [funcs]; exact k.types.funcs
  · rw [instances]; exact k.instances
  · rw [funcs]; exact k.params
  · rw [funcs]; exact k.bodies

/-- Nothing of it is looked at in segments and exceptions. -/
theorem StoreKept.rest {s : Store} (k : StoreKept s) (datas : Array ByteArray) (elems : Array Elem) (exns : Array Exn) :
    StoreKept { s with datas := datas, elems := elems, exns := exns } := k.change rfl rfl k.types.structs k.types.arrays k.alone ⟨k.externs.tags, k.externs.globals, k.externs.tables⟩

theorem get_modify {α : Type} {xs : Array α} {a b : Nat} {f : α → α} {y : α} (h : (xs.modify a f)[b]? = some y) : ∃ x, xs[b]? = some x ∧ (y = x ∨ y = f x) := by
  rw [Array.getElem?_modify] at h
  split at h
  · obtain ⟨x, e, rfl⟩ := Option.map_eq_some_iff.mp h; exact ⟨x, e, .inr rfl⟩
  · exact ⟨y, h, .inl rfl⟩

theorem Kept.withMem (k : Kept c) (a : Nat) (f : ByteArray → ByteArray) : Kept (c.withMem a f) := by
  obtain ⟨⟨tags, globals, mems, tables, funcs, datas, elems, structs, arrays, exns, instances⟩, frame, callers, depth⟩ := c
  refine ⟨k.store.change rfl rfl k.store.types.structs k.store.types.arrays (fun b m h => ?_) ⟨k.store.externs.tags, k.store.externs.globals, k.store.externs.tables⟩, k.frame, k.callers, k.deep⟩
  obtain ⟨m', e, same⟩ := get_modify (xs := mems) h
  have := k.store.alone b m' e
  rcases same with rfl | rfl <;> exact this

/-- Of the table `a`, only what it has is another, or its limits. -/
theorem Kept.changeTable (k : Kept c) (a : Nat) (f : Table → Table) (h : ∀ t, c.store.tables[a]? = some t → (f t).type.reftype = t.type.reftype) : Kept (c.mapTables (·.modify a f)) := by
  obtain ⟨⟨tags, globals, mems, tables, funcs, datas, elems, structs, arrays, exns, instances⟩, frame, callers, depth⟩ := c
  refine ⟨k.store.change rfl rfl k.store.types.structs k.store.types.arrays k.store.alone ⟨k.store.externs.tags, k.store.externs.globals, fun b t h' => ?_⟩, k.frame, k.callers, k.deep⟩
  have h' : (tables.modify a f)[b]? = some t := h'
  rw [Array.getElem?_modify] at h'
  split at h'
  · next same =>
    subst same
    obtain ⟨t', e, rfl⟩ := Option.map_eq_some_iff.mp h'
    rw [h t' e]; exact k.store.externs.tables _ t' e
  · exact k.store.externs.tables b t h'

theorem Kept.withTable (k : Kept c) (a : Nat) (f : Array Ref → Array Ref) : Kept (c.withTable a f) := k.changeTable a _ fun _ _ => rfl

/-- The value of a global is another. -/
theorem Kept.withGlobal (k : Kept c) (a : Nat) (v : Val) : Kept (c.mapGlobals (·.modify a fun ⟨type, _⟩ => ⟨type, v⟩)) := by
  obtain ⟨⟨tags, globals, mems, tables, funcs, datas, elems, structs, arrays, exns, instances⟩, frame, callers, depth⟩ := c
  refine ⟨k.store.change rfl rfl k.store.types.structs k.store.types.arrays k.store.alone ⟨k.store.externs.tags, fun b g h => ?_, k.store.externs.tables⟩, k.frame, k.callers, k.deep⟩
  obtain ⟨g', e, same⟩ := get_modify (xs := globals) h
  have := k.store.externs.globals b g' e
  rcases same with rfl | rfl <;> exact this

/-! ## Memories and tables -/

theorem code_of {is : List Instr} (h : ∀ i ∈ is, (∃ v : Val, i = v.toInstr) ∨ (Written i ∧ NoFence i)) : Code is := fun i m => by
  rcases h i m with ⟨v, rfl⟩ | ⟨w, n⟩
  · exact runs_value v
  · exact ⟨.written w, n⟩

/-- Values, and instructions without blocks and types. -/
macro "simple_code" : tactic => `(tactic| repeat first | exact code_nil | refine code_cons (runs_value _) ?_ | refine code_cons (runs_written trivial trivial) ?_)

theorem keeps_growth (k : Kept c) {at_ : AddrType} {old : Nat} {fits : Bool} {vs : List Val} {grown : Config → Config} (h : Kept (grown c)) : Keeps P (growth at_ old fits c vs grown) := by
  unfold growth
  simp only
  split
  · intro c' has
    obtain ⟨j, _, e⟩ := has
    simp only [Option.some.injEq] at e
    subst e
    split
    · exact h.put _
    · exact k.put _
  · exact k.put _

/-- Into what an answer is asked from, one layer. -/
macro "into" : tactic => `(tactic| first
  | exact trivial
  | exact Kept.trap (by assumption) _
  | exact Kept.put (by assumption) _
  | exact Kept.withMem (Kept.put (by assumption) _) _ _
  | exact Kept.withTable (Kept.put (by assumption) _) _ _
  | exact Kept.go (by assumption) _ (by simple_code)
  | (refine keeps_bind fun _ _ => ?_)
  | split
  | dsimp only)

theorem keeps_fillOne (k : Kept c) (x : Idx) (vals : List Val) : Keeps P (fillOne c x vals) := by unfold fillOne; repeat into
theorem keeps_copyOne (k : Kept c) (x_1 x_2 : Idx) (vals : List Val) : Keeps P (copyOne c x_1 x_2 vals) := by unfold copyOne; repeat into
theorem keeps_initOne (k : Kept c) (x y : Idx) (vals : List Val) : Keeps P (initOne c x y vals) := by unfold initOne; repeat into
theorem keeps_fillTableOne (k : Kept c) (x : Idx) (vals : List Val) : Keeps P (fillTableOne c x vals) := by unfold fillTableOne; repeat into
theorem keeps_copyTableOne (k : Kept c) (x_1 x_2 : Idx) (vals : List Val) : Keeps P (copyTableOne c x_1 x_2 vals) := by unfold copyTableOne; repeat into
theorem keeps_initTableOne (k : Kept c) (x y : Idx) (vals : List Val) : Keeps P (initTableOne c x y vals) := by unfold initTableOne; repeat into

/-- Of the memory `a`, only what it is shared as is looked at. -/
theorem Kept.grownMem (k : Kept c) (a : Nat) (m : Memory) (e : c.store.mems[a]? = some m) (f : Memory → Memory) (h : ∀ m', (f m').type.share? = m.type.share?) : Kept (c.mapMems (·.modify a f)) := by
  obtain ⟨⟨tags, globals, mems, tables, funcs, datas, elems, structs, arrays, exns, instances⟩, frame, callers, depth⟩ := c
  refine ⟨k.store.change rfl rfl k.store.types.structs k.store.types.arrays (fun b m' h' => ?_) ⟨k.store.externs.tags, k.store.externs.globals, k.store.externs.tables⟩, k.frame, k.callers, k.deep⟩
  obtain ⟨m'', e', same⟩ := get_modify (xs := mems) h'
  rcases same with rfl | rfl
  · exact k.store.alone b _ e'
  · rw [h]; exact k.store.alone a m e

theorem Kept.mapStore (k : Kept c) (datas : Array ByteArray) (elems : Array Elem) : Kept { c with store := { c.store with datas := datas, elems := elems } } :=
  k.withStore (k.store.rest _ _ _)

theorem keeps_memory (k : Kept c) (i : Instr) : Keeps P (memory P i c) := by
  cases i with
  | MEMORY_GROW x =>
    unfold memory
    split <;> first | trivial | skip
    rename_i e _
    cases e
    refine keeps_bind fun ⟨at', n⟩ _ => ?_
    simp only
    split
    · exact k.put _
    · refine keeps_bind fun m e => ?_
      obtain ⟨⟨at_, lim, share?⟩, bytes⟩ := m
      exact keeps_growth k (k.grownMem _ _ e _ fun _ => rfl)
  | MEMORY_FILL x =>
    have : memory P (.MEMORY_FILL x) c = match fillAll c x c.frame.vals with
      | some (a, i, b, n, vs) => some (.step ((c.put vs).withMem a fun bytes => n.fold (init := bytes) fun k _ bytes => putByte bytes (i + k) b))
      | none => fillOne c x c.frame.vals := by unfold memory; cases c.frame.vals <;> rfl
    rw [this]
    split
    · exact (k.put _).withMem _ _
    · exact keeps_fillOne k _ _
  | MEMORY_COPY x_1 x_2 =>
    have : memory P (.MEMORY_COPY x_1 x_2) c = match copyAll c x_1 x_2 c.frame.vals with
      | some (a_1, a_2, i_1, i_2, n, vs) => (c.store.mems[a_2]?).bind fun m => some (.step ((c.put vs).withMem a_1 fun bytes => (m.bytes.extract i_2 (i_2 + n)).copySlice 0 bytes i_1 n))
      | none => copyOne c x_1 x_2 c.frame.vals := by unfold memory; cases c.frame.vals <;> rfl
    rw [this]
    split
    · exact keeps_bind fun _ _ => (k.put _).withMem _ _
    · exact keeps_copyOne k _ _ _
  | MEMORY_INIT x y =>
    have : memory P (.MEMORY_INIT x y) c = match initAll c x y c.frame.vals with
      | some (a, b, i, j, n, vs) => (c.store.datas[b]?).bind fun d => some (.step ((c.put vs).withMem a fun bytes => (d.extract j (j + n)).copySlice 0 bytes i n))
      | none => initOne c x y c.frame.vals := by unfold memory; cases c.frame.vals <;> rfl
    rw [this]
    split
    · exact keeps_bind fun _ _ => (k.put _).withMem _ _
    · exact keeps_initOne k _ _ _
  | DATA_DROP y =>
    have : memory P (.DATA_DROP y) c = (c.frame.home.datas[y.toNat]?).bind fun a => if a < c.store.datas.size then some (.step { c with store := { c.store with datas := c.store.datas.set! a ByteArray.empty } }) else none := by
      unfold memory; cases c.frame.vals <;> rfl
    rw [this]
    refine keeps_bind fun a _ => ?_
    split
    · exact k.mapStore _ _
    · trivial
  | _ => unfold memory; split <;> first | trivial | (repeat into)

theorem keeps_tables (k : Kept c) (i : Instr) : Keeps P (tables P i c) := by
  cases i with
  | TABLE_GROW x =>
    unfold tables
    split <;> first | trivial | skip
    rename_i e _
    cases e
    refine keeps_bind fun r _ => keeps_bind fun ⟨at', n⟩ _ => ?_
    simp only
    split
    · exact k.put _
    · refine keeps_bind fun m e => ?_
      obtain ⟨⟨at_, lim, rt⟩, refs⟩ := m
      exact keeps_growth k (k.changeTable _ _ fun t' e' => by cases e.symm.trans e'; rfl)
  | TABLE_FILL x =>
    have : tables P (.TABLE_FILL x) c = match fillTable c x c.frame.vals with
      | some (a, i, r, n, vs) => some (.step ((c.put vs).withTable a fun refs => n.fold (init := refs) fun k _ refs => refs.set! (i + k) r))
      | none => fillTableOne c x c.frame.vals := by unfold tables; cases c.frame.vals <;> rfl
    rw [this]
    split
    · exact (k.put _).withTable _ _
    · exact keeps_fillTableOne k _ _
  | TABLE_COPY x_1 x_2 =>
    have : tables P (.TABLE_COPY x_1 x_2) c = match copyTable c x_1 x_2 c.frame.vals with
      | some (a_1, a_2, i_1, i_2, n, vs) => (c.store.tables[a_2]?).bind fun t => some (.step ((c.put vs).withTable a_1 (putEach · i_1 (t.refs.extract i_2 (i_2 + n)))))
      | none => copyTableOne c x_1 x_2 c.frame.vals := by unfold tables; cases c.frame.vals <;> rfl
    rw [this]
    split
    · exact keeps_bind fun _ _ => (k.put _).withTable _ _
    · exact keeps_copyTableOne k _ _ _
  | TABLE_INIT x y =>
    have : tables P (.TABLE_INIT x y) c = match initTable c x y c.frame.vals with
      | some (a, b, i, j, n, vs) => (c.store.elems[b]?).bind fun e => some (.step ((c.put vs).withTable a (putEach · i (e.refs.extract j (j + n)))))
      | none => initTableOne c x y c.frame.vals := by unfold tables; cases c.frame.vals <;> rfl
    rw [this]
    split
    · exact keeps_bind fun _ _ => (k.put _).withTable _ _
    · exact keeps_initTableOne k _ _ _
  | ELEM_DROP y =>
    have : tables P (.ELEM_DROP y) c = (c.frame.home.elems[y.toNat]?).bind fun a => (c.store.elems[a]?).bind fun e => some (.step { c with store := { c.store with elems := c.store.elems.set! a ⟨e.type, #[]⟩ } }) := by
      unfold tables; cases c.frame.vals <;> rfl
    rw [this]
    exact keeps_bind fun a _ => keeps_bind fun e _ => k.mapStore _ _
  | _ => unfold tables; split <;> first | trivial | (repeat into)

theorem keeps_atomics (k : Kept c) (i : Instr) : Keeps P (atomics i c) := by
  have access_ {α : Type} {x : Idx} {ao : MemArg} {bits : Nat} {operands : Option α} {v : Val} {at_ : α → MemAddr → Nat → Option Next} (h : ∀ w a i, Keeps P (at_ w a i)) : Keeps P (access c x ao bits operands v at_) := by
    unfold access
    refine keeps_bind fun w _ => keeps_bind fun place _ => ?_
    split
    · exact k.trap _
    · exact h _ _ _
  unfold atomics
  split
  case h_5 =>
    refine access_ fun most a i => ?_
    split
    · exact k.put _
    · exact k.put _
  case h_6 =>
    refine keeps_bind fun time _ => keeps_bind fun expected _ => keeps_bind fun place _ => ?_
    split
    · exact k.trap _
    · refine keeps_bind fun m _ => ?_
      dsimp only
      split
      · exact k.trap _
      · split
        · exact k.trap _
        · exact k.put _
  all_goals first
    | trivial
    | exact k
    | (refine access_ fun w a i => ?_; repeat into)

/-! ## Structures and arrays -/

theorem Kept.newStruct (k : Kept c) {x : Idx} (fields : Array FieldVal) (vs : List Val) (shape : ∃ fts, c.fields? x = some fts) : Keeps P (c.newStruct x fields vs) := by
  unfold Config.newStruct
  refine keeps_bind fun dt e => ?_
  obtain ⟨⟨tags, globals, mems, tables, funcs, datas, elems, structs, arrays, exns, instances⟩, frame, callers, depth⟩ := c
  refine Kept.put (c := Config.mapStructs ⟨⟨tags, globals, mems, tables, funcs, datas, elems, structs, arrays, exns, instances⟩, frame, callers, depth⟩ (·.push ⟨dt, fields⟩)) ⟨k.store.change rfl rfl (fun a i h => ?_) k.store.types.arrays k.store.alone ⟨k.store.externs.tags, k.store.externs.globals, k.store.externs.tables⟩, k.frame, k.callers, k.deep⟩ _
  have h : (structs.push ⟨dt, fields⟩)[a]? = some i := h
  rw [Array.getElem?_push] at h
  split at h
  · cases h
    obtain ⟨fts, shape⟩ := shape
    unfold Config.fields? at shape
    split at shape
    · next fts' s =>
      have := k.frame.home.shapes x.toNat
      rw [s, e] at this
      exact ⟨k.frame.home.closed _ _ e, _, this.symm⟩
    · cases shape
  · exact k.store.types.structs a i h

theorem Kept.newArray (k : Kept c) {x : Idx} (fields : Array FieldVal) (vs : List Val) (shape : ∃ zt, c.element? x = some zt) : Keeps P (c.newArray x fields vs) := by
  unfold Config.newArray
  refine keeps_bind fun dt e => ?_
  obtain ⟨⟨tags, globals, mems, tables, funcs, datas, elems, structs, arrays, exns, instances⟩, frame, callers, depth⟩ := c
  refine Kept.put (c := Config.mapArrays ⟨⟨tags, globals, mems, tables, funcs, datas, elems, structs, arrays, exns, instances⟩, frame, callers, depth⟩ (·.push ⟨dt, fields⟩)) ⟨k.store.change rfl rfl k.store.types.structs (fun a i h => ?_) k.store.alone ⟨k.store.externs.tags, k.store.externs.globals, k.store.externs.tables⟩, k.frame, k.callers, k.deep⟩ _
  have h : (arrays.push ⟨dt, fields⟩)[a]? = some i := h
  rw [Array.getElem?_push] at h
  split at h
  · cases h
    obtain ⟨zt, shape⟩ := shape
    unfold Config.element? at shape
    split at shape
    · next m zt' s =>
      have := k.frame.home.shapes x.toNat
      rw [s, e] at this
      exact ⟨k.frame.home.closed _ _ e, _, this.symm⟩
    · cases shape
  · exact k.store.types.arrays a i h

theorem Kept.changeStruct (k : Kept c) (a : Nat) (f : Struct → Struct) (h : ∀ s, (f s).type = s.type) : Kept (c.mapStructs (·.modify a f)) := by
  obtain ⟨⟨tags, globals, mems, tables, funcs, datas, elems, structs, arrays, exns, instances⟩, frame, callers, depth⟩ := c
  refine ⟨k.store.change rfl rfl (fun b i h' => ?_) k.store.types.arrays k.store.alone ⟨k.store.externs.tags, k.store.externs.globals, k.store.externs.tables⟩, k.frame, k.callers, k.deep⟩
  obtain ⟨s, e, same⟩ := get_modify (xs := structs) h'
  have := k.store.types.structs b s e
  rcases same with rfl | rfl
  · exact this
  · rw [h]; exact this

theorem Kept.changeArray (k : Kept c) (a : Nat) (f : Arr → Arr) (h : ∀ s, (f s).type = s.type) : Kept (c.mapArrays (·.modify a f)) := by
  obtain ⟨⟨tags, globals, mems, tables, funcs, datas, elems, structs, arrays, exns, instances⟩, frame, callers, depth⟩ := c
  refine ⟨k.store.change rfl rfl k.store.types.structs (fun b i h' => ?_) k.store.alone ⟨k.store.externs.tags, k.store.externs.globals, k.store.externs.tables⟩, k.frame, k.callers, k.deep⟩
  obtain ⟨s, e, same⟩ := get_modify (xs := arrays) h'
  have := k.store.types.arrays b s e
  rcases same with rfl | rfl
  · exact this
  · rw [h]; exact this

theorem Kept.withField (k : Kept c) (a i : Nat) (f : FieldVal) : Kept (c.withField a i f) := k.changeArray a _ fun _ => rfl
theorem Kept.withFields (k : Kept c) (a i : Nat) (part : Array FieldVal) : Kept (c.withFields a i part) := k.changeArray a _ fun _ => rfl

theorem keeps_structNew (k : Kept c) (x : Idx) (vals : List Val) : Keeps P (structNew c x vals) := by
  unfold structNew
  exact keeps_bind fun fts e => keeps_bind fun _ _ => keeps_bind fun _ _ => k.newStruct _ _ ⟨fts, e⟩

theorem keeps_structNewDefault (k : Kept c) (x : Idx) (vals : List Val) : Keeps P (structNewDefault c x vals) := by
  unfold structNewDefault
  exact keeps_bind fun fts e => keeps_bind fun _ _ => k.newStruct _ _ ⟨fts, e⟩

theorem keeps_structGet (k : Kept c) (sx? : Option Sx) (x : Idx) (i : Nat) (vals : List Val) : Keeps P (structGet c sx? x i vals) := by unfold structGet; repeat into

theorem keeps_structSet (k : Kept c) (x : Idx) (i : Nat) (vals : List Val) : Keeps P (structSet c x i vals) := by
  unfold structSet
  repeat first | into | exact (k.put _).changeStruct _ _ fun _ => rfl

theorem keeps_arrayNewFixed (k : Kept c) (x : Idx) (n : Nat) (vals : List Val) : Keeps P (arrayNewFixed c x n vals) := by
  unfold arrayNewFixed
  exact keeps_bind fun _ _ => keeps_bind fun zt e => keeps_bind fun _ _ => k.newArray _ _ ⟨zt, e⟩

theorem keeps_arrayNew (k : Kept c) (x : Idx) (vals : List Val) : Keeps P (arrayNew c x vals) := by
  unfold arrayNew
  split
  · exact keeps_bind fun _ _ => keeps_bind fun zt e => keeps_bind fun _ _ => k.newArray _ _ ⟨zt, e⟩
  · trivial

theorem keeps_arrayNewDefault (k : Kept c) (x : Idx) (vals : List Val) : Keeps P (arrayNewDefault c x vals) := by
  unfold arrayNewDefault
  split
  · exact keeps_bind fun _ _ => keeps_bind fun zt e => keeps_bind fun _ _ => k.newArray _ _ ⟨zt, e⟩
  · trivial

theorem keeps_arrayNewData (k : Kept c) (x y : Idx) (vals : List Val) : Keeps P (arrayNewData c x y vals) := by
  unfold arrayNewData
  split
  · refine keeps_bind fun _ _ => keeps_bind fun _ _ => keeps_bind fun _ _ => keeps_bind fun _ _ => keeps_bind fun zt e => keeps_bind fun _ _ => ?_
    dsimp only
    split
    · exact k.trap _
    · exact keeps_bind fun _ _ => k.newArray _ _ ⟨zt, e⟩
  · trivial

theorem keeps_arrayNewElem (k : Kept c) (x y : Idx) (vals : List Val) : Keeps P (arrayNewElem c x y vals) := by
  unfold arrayNewElem
  split
  · refine keeps_bind fun _ _ => keeps_bind fun _ _ => keeps_bind fun _ _ => keeps_bind fun _ _ => ?_
    dsimp only
    split
    · exact k.trap _
    · refine keeps_bind fun zt e => ?_
      split
      · trivial
      · exact k.newArray _ _ ⟨zt, e⟩
  · trivial

theorem keeps_arrayGet (k : Kept c) (sx? : Option Sx) (x : Idx) (vals : List Val) : Keeps P (arrayGet c sx? x vals) := by unfold arrayGet; repeat into
theorem keeps_arraySet (k : Kept c) (x : Idx) (vals : List Val) : Keeps P (arraySet c x vals) := by unfold arraySet; repeat first | into | exact (k.put _).withField _ _ _
theorem keeps_arrayLen (k : Kept c) (vals : List Val) : Keeps P (arrayLen c vals) := by unfold arrayLen; repeat into
theorem keeps_fillFieldsOne (k : Kept c) (x : Idx) (vals : List Val) : Keeps P (fillFieldsOne c x vals) := by unfold fillFieldsOne; repeat into
theorem keeps_copyFieldsOne (k : Kept c) (x_1 x_2 : Idx) (vals : List Val) : Keeps P (copyFieldsOne c x_1 x_2 vals) := by unfold copyFieldsOne; repeat into
theorem keeps_initElemOne (k : Kept c) (x y : Idx) (vals : List Val) : Keeps P (initElemOne c x y vals) := by unfold initElemOne; repeat into
theorem keeps_initDataOne (k : Kept c) (x y : Idx) (vals : List Val) : Keeps P (initDataOne c x y vals) := by unfold initDataOne; repeat into
theorem keeps_writeFields (k : Kept c) (all : Nat × Nat × Array FieldVal × List Val) : Keeps P (writeFields c all) := (k.put _).withFields _ _ _

theorem keeps_heap (k : Kept c) (i : Instr) : Keeps P (heap i c) := by
  cases i with
  | STRUCT_NEW x => exact keeps_structNew k x _
  | STRUCT_NEW_DEFAULT x => exact keeps_structNewDefault k x _
  | STRUCT_GET sx? x i => exact keeps_structGet k sx? x _ _
  | STRUCT_SET x i => exact keeps_structSet k x _ _
  | ARRAY_NEW x => exact keeps_arrayNew k x _
  | ARRAY_NEW_DEFAULT x => exact keeps_arrayNewDefault k x _
  | ARRAY_NEW_FIXED x n => exact keeps_arrayNewFixed k x _ _
  | ARRAY_NEW_DATA x y => exact keeps_arrayNewData k x y _
  | ARRAY_NEW_ELEM x y => exact keeps_arrayNewElem k x y _
  | ARRAY_GET sx? x => exact keeps_arrayGet k sx? x _
  | ARRAY_SET x => exact keeps_arraySet k x _
  | ARRAY_LEN => exact keeps_arrayLen k _
  | ARRAY_FILL x =>
    show Keeps P (match fillFields c x c.frame.vals with | some (a, i, f, n, vs) => writeFields c (a, i, Array.replicate n f, vs) | none => fillFieldsOne c x c.frame.vals)
    split
    · exact keeps_writeFields k _
    · exact keeps_fillFieldsOne k _ _
  | ARRAY_COPY x_1 x_2 =>
    show Keeps P (match copyFields c x_1 x_2 c.frame.vals with | some all => writeFields c all | none => copyFieldsOne c x_1 x_2 c.frame.vals)
    split
    · exact keeps_writeFields k _
    · exact keeps_copyFieldsOne k _ _ _
  | ARRAY_INIT_DATA x y =>
    show Keeps P (match initData c x y c.frame.vals with | some all => writeFields c all | none => initDataOne c x y c.frame.vals)
    split
    · exact keeps_writeFields k _
    · exact keeps_initDataOne k _ _ _
  | ARRAY_INIT_ELEM x y =>
    show Keeps P (match initElem c x y c.frame.vals with | some all => writeFields c all | none => initElemOne c x y c.frame.vals)
    split
    · exact keeps_writeFields k _
    · exact keeps_initElemOne k _ _ _
  | _ => unfold heap; dsimp only; repeat first | contradiction | into | exact k

/-! ## Blocks, branches and calls -/

theorem keeps_enter (k : Kept c) {m n : Nat} {again body : List Instr} {handler : Handler} (b : BlockKept ⟨n, again, [], [], handler⟩) (h : Code body) : Keeps P (enter c m n again body handler) := by
  show Keeps P ((split m c.frame.vals).bind fun q => some (.step { c with frame := { c.frame with blocks := ⟨n, again, q.2, c.frame.code, handler⟩ :: c.frame.blocks, vals := q.1, code := body } }))
  refine keeps_bind fun q _ => ⟨k.store, ⟨k.frame.home, fun b' m' => ?_, h⟩, k.callers, k.deep⟩
  rcases List.mem_cons.mp m' with rfl | m'
  · exact ⟨⟨b.good.table, b.good.closed⟩, b.again, k.frame.code, b.clauses⟩
  · exact k.frame.blocks b' m'

/-- In fewer blocks, with the instructions behind them. -/
theorem Kept.out (k : Kept c) {blocks : List Block} (sub : ∀ b ∈ blocks, BlockKept b) (vals : List Val) {code : List Instr} (h : Code code) : Kept { c with frame := { c.frame with blocks := blocks, vals := vals, code := code } } :=
  ⟨k.store, ⟨k.frame.home, sub, h⟩, k.callers, k.deep⟩

/-- Back in the function that called, with its instructions or with others. -/
theorem Kept.back (k : Kept c) {g : Frame} {gs : List Frame} (e : c.callers = g :: gs) (vals : List Val) : Kept { c with frame := { g with vals := vals }, callers := gs, depth := c.depth - 1 } := by
  have kg := k.callers g (by rw [e]; exact List.mem_cons_self)
  refine ⟨k.store, ⟨kg.home, kg.blocks, kg.code⟩, fun f m => k.callers f (by rw [e]; exact List.mem_cons_of_mem _ m), ?_⟩
  show c.depth - 1 = gs.length
  rw [k.deep, e]; rfl

theorem keeps_leave (k : Kept c) (vals : List Val) : Keeps P (leave c vals) := by
  unfold leave
  split
  · trivial
  · next g gs e => exact k.back e _

theorem keeps_goTo (k : Kept c) (l : Nat) : Keeps P (goTo c l) := by
  unfold goTo
  dsimp only
  split
  · next b bs e =>
    have sub : ∀ b' ∈ b :: bs, BlockKept b' := fun b' m => k.frame.blocks b' (List.mem_of_mem_drop (e ▸ m))
    have kb := sub b List.mem_cons_self
    refine keeps_bind fun q _ => ?_
    exact k.out (fun b' m => sub b' (List.mem_cons_of_mem _ m)) _ (code_append kb.again kb.rest)
  · split
    · exact keeps_bind fun q _ => keeps_leave k _
    · trivial

theorem keeps_branch (k : Kept c) (l : Nat) : Keeps P (branch P c l) := by
  unfold branch
  split
  · next d most h => exact ⟨k.store, fun d' most' e => by cases e; exact (allowed_some (by decide) h).1⟩
  · exact keeps_goTo k l

theorem keeps_call (k : Kept c) (a : FuncAddr) (vals : List Val) (tail : Bool) : Keeps P (call P c a vals tail) := by
  unfold call
  refine keeps_bind fun f e => ?_
  -- What happens with the arguments, wherever they come from.
  have given_ (q : List Val × List Val) : Keeps P (match f.code with
      | .HOSTFUNC name => if tail then (match c.callers with | [] => none | g :: callers => some (.host name q.1.reverse { c with frame := g, callers := callers, depth := c.depth - 1 })) else some (.host name q.1.reverse (c.put q.2))
      | .FUNC _ ls body => (c.store.instances[f.home]?).bind fun home => (ls.mapM fun l => Spec.default_ l.valtype).bind fun more =>
          if tail then if c.callers.isEmpty then none else some (.step { c with frame := { arity := f.results, locals := q.1.reverse.toArray.map some ++ more.toArray, home := home, code := body } })
          else match P.frames.filter (· < c.depth + 1) with
            | some most => some (.done c.store (.exhausted .frames most))
            | none => some (.step { c with frame := { arity := f.results, locals := q.1.reverse.toArray.map some ++ more.toArray, home := home, code := body }, callers := { c.frame with vals := q.2 } :: c.callers, depth := c.depth + 1 })) := by
    split
    · split
      · split
        · trivial
        · next g gs cs => exact k.back (vals := g.vals) cs
      · exact k.put _
    · next x ls body code =>
      refine keeps_bind fun home there => keeps_bind fun more _ => ?_
      have frame : FrameKept { arity := f.results, locals := q.1.reverse.toArray.map some ++ more.toArray, home := home, code := body } := ⟨k.store.instances _ _ there, fun _ m => (by cases m), k.store.bodies a f x ls body e code⟩
      split
      · split
        · trivial
        · exact ⟨k.store, frame, k.callers, k.deep⟩
      · split
        · next most e => exact ⟨k.store, fun d most' e' => by cases e'; exact (Option.filter_eq_some_iff.mp e).1⟩
        · refine ⟨k.store, frame, fun g m => ?_, ?_⟩
          · rcases List.mem_cons.mp m with rfl | m
            · exact ⟨k.frame.home, k.frame.blocks, k.frame.code⟩
            · exact k.callers g m
          · show c.depth + 1 = c.callers.length + 1
            rw [k.deep]
  cases tail with
  | true => exact keeps_bind fun q _ => given_ q
  | false => exact keeps_bind fun q _ => given_ q

theorem keeps_tailCall (k : Kept c) (vals : List Val) : Keeps P (tailCall P c vals) := by
  unfold tailCall
  split
  · split
    · trivial
    · exact k.trap _
  · exact keeps_call k _ _ _
  · trivial

/-! ## Exceptions -/

theorem code_throw (a : ExnAddr) : Code [.REF_EXN_ADDR a, .THROW_REF] := code_cons (runs_value (.REF_EXN_ADDR a)) (code_cons (runs_written trivial trivial) code_nil)

theorem keeps_on (k : Kept c) (a : ExnAddr) {blocks : List Block} (sub : ∀ b ∈ blocks, BlockKept b) : Keeps P (throwing.on c a blocks) := k.out sub _ (code_throw a)

theorem keeps_caught (k : Kept c) (a : ExnAddr) (cs : List Catch) {b : Block} (kb : BlockKept b) {blocks : List Block} (sub : ∀ b ∈ blocks, BlockKept b) : Keeps P (throwing.caughtBy c a cs b blocks) := by
  unfold throwing.caughtBy
  split
  · exact keeps_goTo (k.out sub _ kb.rest) _
  · exact keeps_on k a sub

theorem keeps_out (k : Kept c) (a : ExnAddr) : Keeps P (throwing.out c a) := by
  unfold throwing.out
  split
  · trivial
  · next g gs e =>
    have back := k.back e []
    exact ⟨back.store, ⟨back.frame.home, back.frame.blocks, code_throw a⟩, back.callers, back.deep⟩

/-- The clause that takes an exception is one of the block. -/
theorem legacyFor_runs {tags : Array TagAddr} {e : Option Exn} : ∀ {cs : List Clause} {vals : List Val} {body : List Instr}, ClausesRun cs → legacyFor tags e cs = some (vals, body) → Code body
  | [], _, _, _, h => by cases h
  | .CATCH x is :: cs, vals, body, run, h => by
    obtain ⟨⟨w, ws⟩, n, ns⟩ := run
    unfold legacyFor at h
    split at h
    · cases h; exact code_written w n
    · exact legacyFor_runs ⟨ws, ns⟩ h
  | .CATCH_ALL is :: cs, vals, body, run, h => by
    obtain ⟨⟨w, _⟩, n, _⟩ := run
    cases h; exact code_written w n

theorem keeps_throwing (k : Kept c) (a : ExnAddr) : Keeps P (throwing c a) := by
  unfold throwing
  dsimp only
  split
  · next b blocks e =>
    have kb : BlockKept b := k.frame.blocks b (by rw [e]; exact List.mem_cons_self)
    have sub : ∀ b' ∈ blocks, BlockKept b' := fun b' m => k.frame.blocks b' (by rw [e]; exact List.mem_cons_of_mem _ m)
    split
    · exact keeps_on k a sub
    · exact keeps_on k a sub
    · exact keeps_caught k a _ kb sub
    · next cs h =>
      split
      · next vals body took =>
        refine k.out (fun b' m => ?_) _ (legacyFor_runs (kb.clauses cs h) took)
        rcases List.mem_cons.mp m with rfl | m
        · exact ⟨⟨fun _ e => (by cases e), kb.good.closed⟩, kb.again, kb.rest, fun _ e => (by cases e)⟩
        · exact sub b' m
      · exact keeps_on k a sub
    · next l h =>
      split
      · exact keeps_on k a sub
      · split
        · next b' blocks' d =>
          have sub' : ∀ b'' ∈ b' :: blocks', BlockKept b'' := fun b'' m => sub b'' (List.mem_of_mem_drop (d ▸ m))
          split
          · exact keeps_caught k a _ (sub' b' List.mem_cons_self) fun b'' m => sub' b'' (List.mem_cons_of_mem _ m)
          · exact keeps_on k a fun b'' m => sub' b'' (List.mem_cons_of_mem _ m)
        · split
          · exact keeps_out k a
          · trivial
  · split
    · exact ⟨k.store, by simp⟩
    · exact keeps_out k a

/-! ## Every instruction -/

/-- No instruction of a module is a block that is open. -/
theorem written_closed {i : Instr} (w : Written i) (a : Around) (m : List Instr) : i ≠ a.wrap m := by rintro rfl; cases a <;> exact w

theorem block_plain {n : Nat} {again : List Instr} {handler : Handler} (good : ∀ cs, handler = .table cs → again = []) (h : Code again) (closed : ∀ (a : Around) (m : List Instr), again ≠ [a.wrap m]) (clauses : ∀ cs, handler = .legacy cs → ClausesRun cs) :
    BlockKept ⟨n, again, [], [], handler⟩ := ⟨⟨good, closed⟩, h, code_nil, clauses⟩

/-- An instruction that has its rules in another function. -/
theorem keeps_family (k : Kept c) (i : Instr) (h : exec P i c = match family i with | .memory => memory P i c | .table => tables P i c | .heap => heap i c | .atomic => atomics i c | .other => compute P i c) : Keeps P (exec P i c) := by
  rw [h]
  split
  · exact keeps_memory k i
  · exact keeps_tables k i
  · exact keeps_heap k i
  · exact keeps_atomics k i
  · exact keeps_compute k i

theorem keeps_call_ref (k : Kept c) (tu : TypeUse) : Keeps P (exec P (.CALL_REF tu) c) := by
  unfold exec
  dsimp only
  split <;> first | contradiction | trivial | skip
  · exact k.trap _
  · exact keeps_call k _ _ _

theorem keeps_exec (k : Kept c) {i : Instr} (r : Runs i) : Keeps P (exec P i c) := by
  obtain ⟨inside, no⟩ := r
  cases inside with
  | value v => cases v <;> exact k.put _
  | invoked dt => exact keeps_call_ref k _
  | written w =>
    cases i with
    | NOP => exact k
    | UNREACHABLE => exact k.trap _
    | BLOCK bt body => unfold exec; dsimp only; exact keeps_bind fun q _ => keeps_enter k (block_plain (by simp) code_nil (by simp) (by simp)) (code_written w.2 no)
    | LOOP bt body => unfold exec; dsimp only; exact keeps_bind fun q _ => keeps_enter k (block_plain (by simp) (code_cons (runs_written w no) code_nil) (fun a m e => written_closed w a m (List.cons.inj e).1) (by simp)) (code_written w.2 no)
    | IF_ELSE bt one two =>
      unfold exec
      dsimp only
      split <;> first | contradiction | trivial | skip
      rename_i e _
      cases e
      refine keeps_bind fun q _ => keeps_enter (k.put _) (block_plain (by simp) code_nil (by simp) (by simp)) ?_
      split
      · exact code_written w.2.1 no.1
      · exact code_written w.2.2 no.2
    | TRY_TABLE bt cs body => unfold exec; dsimp only; exact keeps_bind fun q _ => keeps_enter k (block_plain (fun _ _ => rfl) code_nil (by simp) (by simp)) (code_written w.2 no)
    | TRY bt body cs => unfold exec; dsimp only; exact keeps_bind fun q _ => keeps_enter k (block_plain (by simp) code_nil (by simp) fun cs' e => by cases e; exact ⟨w.2.2, no.2⟩) (code_written w.2.1 no.1)
    | TRY_DELEGATE bt body l => unfold exec; dsimp only; exact keeps_bind fun q _ => keeps_enter k (block_plain (by simp) code_nil (by simp) (by simp)) (code_written w.2 no)
    | BR l => exact keeps_branch k _
    | BR_IF l =>
      unfold exec
      dsimp only
      split <;> first | contradiction | trivial | skip
      split
      · exact keeps_branch (k.put _) _
      · exact k.put _
    | BR_TABLE ls l =>
      unfold exec
      dsimp only
      split <;> first | contradiction | trivial | skip
      exact keeps_branch (k.put _) _
    | BR_ON_NULL l =>
      unfold exec
      dsimp only
      split <;> first | contradiction | trivial | skip
      split
      · exact keeps_branch (k.put _) _
      · exact k
    | BR_ON_NON_NULL l =>
      unfold exec
      dsimp only
      split <;> first | contradiction | trivial | skip
      split
      · exact k.put _
      · exact keeps_branch k _
    | BR_ON_CAST l a b =>
      unfold exec
      dsimp only
      split <;> first | contradiction | trivial | skip
      refine keeps_bind fun r _ => ?_
      split
      · exact keeps_branch k _
      · exact k
    | BR_ON_CAST_FAIL l a b =>
      unfold exec
      dsimp only
      split <;> first | contradiction | trivial | skip
      refine keeps_bind fun r _ => ?_
      split
      · exact k
      · exact keeps_branch k _
    | RETURN => exact keeps_bind fun q _ => keeps_leave k _
    | CALL x => exact keeps_bind fun a _ => keeps_call k _ _ _
    | RETURN_CALL x => exact keeps_bind fun a _ => keeps_call k _ _ _
    | CALL_REF tu =>
      exact keeps_call_ref k tu
    | RETURN_CALL_REF tu =>
      have empty : Kept { c with frame := { c.frame with blocks := [] } } := ⟨k.store, ⟨k.frame.home, fun _ m => (by cases m), k.frame.code⟩, k.callers, k.deep⟩
      unfold exec
      dsimp only
      split <;> first | contradiction | trivial | skip
      · exact keeps_tailCall empty _
      · exact keeps_tailCall k _
    | CALL_INDIRECT x tu =>
      unfold exec
      dsimp only
      split <;> first | contradiction | trivial | skip
      refine keeps_bind fun r _ => ?_
      split
      · exact keeps_call k _ _ _
      · exact k.trap _
    | RETURN_CALL_INDIRECT x tu =>
      unfold exec
      dsimp only
      split <;> first | contradiction | trivial | skip
      refine keeps_bind fun r _ => ?_
      split
      · exact keeps_call k _ _ _
      · split
        · trivial
        · exact k.trap _
      · exact k.trap _
    | THROW x =>
      refine keeps_bind fun q _ => keeps_bind fun r _ => keeps_throwing ?_ _
      exact k.withStore (k.store.rest _ _ _)
    | THROW_REF =>
      unfold exec
      dsimp only
      split <;> first | contradiction | trivial | skip
      · exact k.trap _
      · exact keeps_throwing k _
    | RETHROW l =>
      refine keeps_bind fun b _ => ?_
      split
      · exact keeps_throwing k _
      · trivial
    | LOCAL_GET x => exact keeps_bind fun v _ => keeps_bind fun w _ => k.put _
    | LOCAL_SET x =>
      unfold exec
      dsimp only
      split <;> first | contradiction | trivial | skip
      split
      · exact ⟨k.store, ⟨k.frame.home, k.frame.blocks, k.frame.code⟩, k.callers, k.deep⟩
      · trivial
    | LOCAL_TEE x =>
      unfold exec
      dsimp only
      split <;> first | contradiction | trivial | skip
      split
      · exact ⟨k.store, ⟨k.frame.home, k.frame.blocks, k.frame.code⟩, k.callers, k.deep⟩
      · trivial
    | GLOBAL_GET x => exact keeps_bind fun v _ => keeps_bind fun w _ => k.put _
    | GLOBAL_SET x =>
      unfold exec
      dsimp only
      split <;> first | contradiction | trivial | skip
      refine keeps_bind fun a _ => ?_
      split
      · exact (k.put _).withGlobal _ _
      · trivial
    | ATOMIC_FENCE => exact no.elim
    | DROP | SELECT =>
      unfold exec
      dsimp only
      split <;> first | contradiction | trivial | exact k.put _
    | WIDEOP | EXTWIDEOP =>
      unfold exec
      dsimp only
      split <;> first | contradiction | trivial | skip
      repeat into
    | CONST nt n => exact k.put _
    | VCONST vt n => exact k.put _
    | REF_I31_NUM | REF_NULL_ADDR | REF_STRUCT_ADDR | REF_ARRAY_ADDR | REF_FUNC_ADDR | REF_EXN_ADDR | REF_HOST_ADDR | REF_EXTERN => exact w.elim
    | LABEL | FRAME | HANDLER | LEGACY | DELEGATE | CAUGHT | DELEGATING | WAITX | PERFORM | HOSTE | TRAP => exact w.elim
    | _ => exact keeps_family k _ rfl

/-- What the next instruction does keeps what `step_spec` asks for. -/
theorem advance_keeps (k : Kept c) : Keeps P (some (advance P c)) := by
  unfold advance
  dsimp only
  split
  · next i is code =>
    have kept : Kept { c with frame := { c.frame with code := is } } := ⟨k.store, ⟨k.frame.home, k.frame.blocks, fun j m => k.frame.code j (by rw [code]; exact List.mem_cons_of_mem _ m)⟩, k.callers, k.deep⟩
    have := keeps_exec (P := P) kept (k.frame.code i (by rw [code]; exact List.mem_cons_self))
    split
    · next n e => rw [e] at this; exact this
    · trivial
  · next code =>
    split
    · next b bs e =>
      have kb := k.frame.blocks b (by rw [e]; exact List.mem_cons_self)
      exact ⟨k.store, ⟨k.frame.home, fun b' m => k.frame.blocks b' (by rw [e]; exact List.mem_cons_of_mem _ m), kb.rest⟩, k.callers, k.deep⟩
    · split
      · exact ⟨k.store, by simp⟩
      · split
        · have := keeps_leave (P := P) k c.frame.vals
          cases e : leave c c.frame.vals with
          | none => trivial
          | some n => rw [e] at this; exact this
        · trivial

/-- spec 016 FR16: **every step keeps what `step_spec` asks for**, whatever the machine answers. -/
theorem next_keeps (k : Kept c) : Keeps P (some (next P c)) := by
  unfold next
  cases h : P.over c with
  | some over => exact ⟨k.store, fun d most e => by cases e; exact (over_some h).1⟩
  | none => exact advance_keeps k

/-- The configuration is one that `step_spec` is about, with what comes next. -/
theorem Kept.next_runs (k : Kept c) : ∀ i is, c.frame.code = i :: is → InCode i ∧ i ≠ .ATOMIC_FENCE := fun i is e => by
  obtain ⟨inside, no⟩ := k.frame.code i (by rw [e]; exact List.mem_cons_self)
  exact ⟨inside, fun f => by subst f; exact no⟩

end Wasm.Machine
