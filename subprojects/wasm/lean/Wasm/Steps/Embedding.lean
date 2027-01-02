import Wasm.Embed
import Wasm.Embedding
import Wasm.MatchesClosed
import Wasm.Steps.Homes
import Wasm.Steps.Within
import Wasm.Text.Spec
import Wasm.Validation.Read

/-!
# The embedding interface that runs is the document's

Each operation of `Wasm.Embedding`, on the machine's store, against the one of `Wasm.Embed` with the same name, which is what the document's appendix says (`appendix/embedding.rst`), on the source's store that it stands for
(spec 016 FR15). Every operation that a host has leaves a store about which the theorems still hold (`StoreKept`), so a host that only uses these never has to know of it.
-/

namespace Wasm.Embedding

open Machine Steps Types

variable {P : Profile} {s : Machine.Store}

/-! ## Lists and arrays -/

theorem get_map {α β : Type} (as : Array α) (f : α → β) (a : Nat) : (as.toList.map f)[a]? = (as[a]?).map f := by rw [List.getElem?_map, Array.getElem?_toList]

theorem get_self {α : Type} (as : Array α) (a : Nat) : as.toList[a]? = as[a]? := Array.getElem?_toList

/-! ## What is read -/

theorem store_init_is : store_init.spec = Embed.store_init := rfl

/-- spec 016 FR15: a text is read as the module that the document makes of it, and every other text is refused. -/
theorem module_parse_is {source : String} {f : Features} {m : Module} : module_parse source f = some m ↔ Embed.module_parse source.toList m f := by
  rw [Embed.module_parse, ← Text.parse_spec]
  unfold module_parse
  cases Text.parse source f <;> simp [Except.toOption]

theorem instance_export_is (s : Machine.Store) (i : Nat) (name : Name) : instance_export s i name = (s.instances[i]?).bind fun home => Embed.instance_export home.spec name := by
  unfold instance_export Embed.instance_export
  cases s.instances[i]? with
  | none => rfl
  | some home =>
    show ((home.exports.find? _).map _) = _
    rfl

theorem func_type_is (a : FuncAddr) : func_type s a = Embed.func_type s.spec a := by
  unfold func_type Embed.func_type
  show _ = ((s.funcs.toList.map _)[a]?).map _
  rw [get_map, Option.map_map]; rfl

theorem table_type_is (a : TableAddr) : table_type s a = Embed.table_type s.spec a := by
  unfold table_type Embed.table_type
  show _ = ((s.tables.toList.map _)[a]?).map _
  rw [get_map, Option.map_map]; rfl

theorem table_read_is (a : TableAddr) (i : U64) : table_read s a i.toNat = Embed.table_read s.spec a i := by
  unfold table_read Embed.table_read
  show _ = ((s.tables.toList.map _)[a]?).bind _
  rw [get_map]
  cases s.tables[a]? with
  | none => rfl
  | some t => exact (get_self t.refs i.toNat).symm

theorem mem_type_is (a : MemAddr) : mem_type s a = Embed.mem_type s.spec a := by
  unfold mem_type Embed.mem_type
  show _ = ((s.mems.toList.map _)[a]?).map _
  rw [get_map, Option.map_map]; rfl

theorem tag_type_is (a : TagAddr) : (tag_type s a).map DefType.toTypeUse = Embed.tag_type s.spec a := by
  unfold tag_type Embed.tag_type
  show _ = ((s.tags.toList.map _)[a]?).map _
  rw [get_map, Option.map_map]; rfl

theorem exn_tag_is (a : ExnAddr) : exn_tag s a = Embed.exn_tag s.spec a := by
  unfold exn_tag Embed.exn_tag
  show _ = ((s.exns.toList.map _)[a]?).map _
  rw [get_map, Option.map_map]; rfl

theorem exn_read_is (a : ExnAddr) : exn_read s a = Embed.exn_read s.spec a := by
  unfold exn_read Embed.exn_read
  show _ = ((s.exns.toList.map _)[a]?).map _
  rw [get_map, Option.map_map]; rfl

theorem global_type_is (a : GlobalAddr) : global_type s a = Embed.global_type s.spec a := by
  unfold global_type Embed.global_type
  show _ = (s.globals.toList[a]?).map _
  rw [get_self]

theorem global_read_is (a : GlobalAddr) : global_read s a = Embed.global_read s.spec a := by
  unfold global_read Embed.global_read
  show _ = (s.globals.toList[a]?).map _
  rw [get_self]

/-- The size of a table is the one of the document, which has one only where a number of 64 bits can say it. -/
theorem table_size_is (a : TableAddr) : (table_size s a).bind (uN.mk? 64) = Embed.table_size s.spec a := by
  unfold table_size Embed.table_size
  show _ = ((s.tables.toList.map _)[a]?).bind _
  rw [get_map]
  cases s.tables[a]? with
  | none => rfl
  | some t => show uN.mk? 64 t.refs.size = uN.mk? 64 t.refs.toList.length; rw [Array.length_toList]

theorem mem_size_is (a : MemAddr) : (mem_size s a).bind (uN.mk? 64) = Embed.mem_size s.spec a := by
  unfold mem_size Embed.mem_size
  show _ = ((s.mems.toList.map _)[a]?).bind _
  rw [get_map]
  cases s.mems[a]? with
  | none => rfl
  | some m => show uN.mk? 64 (m.bytes.size / 65536) = uN.mk? 64 (m.bytes.data.toList.length / (64 * Spec.Ki)); rw [show m.bytes.data.toList.length = m.bytes.size from length_bytesIn _]; rfl

theorem mem_read_is (a : MemAddr) (i : U64) : mem_read s a i.toNat = Embed.mem_read s.spec a i := by
  unfold mem_read Embed.mem_read
  show _ = ((s.mems.toList.map _)[a]?).bind _
  rw [get_map]
  cases s.mems[a]? with
  | none => rfl
  | some m => exact (get_self m.bytes.data i.toNat).symm

/-- All bytes at once are the range of all of them. -/
theorem mem_bytes_is {a : MemAddr} {bytes : ByteArray} (h : mem_bytes s a = some bytes) : Embed.mem_read_range s.spec a 0 bytes.size = some bytes.data.toList := by
  unfold mem_bytes at h
  obtain ⟨m, e, rfl⟩ := Option.map_eq_some_iff.mp h
  unfold Embed.mem_read_range
  show ((s.mems.toList.map _)[a]?).bind _ = _
  rw [get_map, e]
  have size : (bytesIn m.bytes).length = m.bytes.size := length_bytesIn _
  show (if 0 + m.bytes.size ≤ (bytesIn m.bytes).length then some (((bytesIn m.bytes).drop 0).take m.bytes.size) else none) = _
  rw [ite_eq_left (by omega), List.drop_zero, ← size, List.take_length]

/-! ## What is written -/

theorem set_get {α : Type} (as : Array α) (f : α → α) (a : Nat) {x : α} (e : as[a]? = some x) : (as.modify a f).toList = as.toList.set a (f x) := by
  obtain ⟨less, rfl⟩ := Array.getElem?_eq_some_iff.mp e
  exact modify_toList less

theorem table_write_is (a : TableAddr) (i : U64) (r : Ref) : (table_write s a i.toNat r).map Machine.Store.spec = Embed.table_write s.spec a i r := by
  unfold table_write Embed.table_write
  show _ = ((s.tables.toList.map _)[a]?).bind _
  rw [get_map]
  cases e : s.tables[a]? with
  | none => rfl
  | some t =>
    show Option.map _ (if i.toNat < t.refs.size then _ else _) = if i.toNat < t.refs.toList.length then _ else _
    rw [Array.length_toList]
    by_cases less : i.toNat < t.refs.size
    · rw [ite_eq_left less, ite_eq_left less]
      refine congrArg some ?_
      simp only [Machine.Store.spec, set_get _ _ _ e, List.map_set]
      refine congrArg (fun l => (⟨_, _, _, l, _, _, _, _, _, _⟩ : Wasm.Store)) (congrArg (List.set _ a) ?_)
      show (⟨t.type, (t.refs.set! i.toNat r).toList⟩ : TableInst) = ⟨t.type, t.refs.toList.set i.toNat r⟩
      rw [Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds]
    · rw [ite_eq_right less, ite_eq_right less]; rfl

theorem global_write_is (a : GlobalAddr) (v : Val) : (global_write s a v).map Machine.Store.spec = Embed.global_write s.spec a v := by
  unfold global_write Embed.global_write
  show _ = (s.globals.toList[a]?).bind _
  rw [get_self]
  cases e : s.globals[a]? with
  | none => rfl
  | some g =>
    show Option.map _ (if g.TYPE.mut?.isSome then _ else _) = if g.TYPE.mut?.isSome then _ else _
    by_cases h : g.TYPE.mut?.isSome = true
    · rw [ite_eq_left h, ite_eq_left h]
      refine congrArg some ?_
      simp only [Machine.Store.spec, set_get _ _ _ e]
    · rw [ite_eq_right h, ite_eq_right h]; rfl

theorem mem_write_is (a : MemAddr) (i : U64) (b : Byte) : (mem_write s a i.toNat b).map Machine.Store.spec = Embed.mem_write s.spec a i b := by
  unfold mem_write Embed.mem_write
  show _ = ((s.mems.toList.map _)[a]?).bind _
  rw [get_map]
  cases e : s.mems[a]? with
  | none => rfl
  | some m =>
    show Option.map _ (if i.toNat < m.bytes.size then _ else _) = if i.toNat < (bytesIn m.bytes).length then _ else _
    rw [length_bytesIn]
    by_cases less : i.toNat < m.bytes.size
    · rw [ite_eq_left less, ite_eq_left less]
      refine congrArg some ?_
      simp only [Machine.Store.spec, set_get _ _ _ e, List.map_set, Machine.Memory.spec, Array.toList_setIfInBounds]
    · rw [ite_eq_right less, ite_eq_right less]; rfl

/-- As many bytes as a memory has, in the place of its own, are a range that is written. -/
theorem mem_replace_is {s' : Machine.Store} {a : MemAddr} {bytes : ByteArray} (h : mem_replace s a bytes = some s') : Embed.mem_write_range s.spec a 0 bytes.data.toList = some s'.spec := by
  unfold mem_replace at h
  obtain ⟨m, e, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · next same =>
    cases h
    unfold Embed.mem_write_range
    show ((s.mems.toList.map _)[a]?).bind _ = _
    rw [get_map, e]
    have size : (bytesIn m.bytes).length = m.bytes.size := length_bytesIn _
    have size' : bytes.data.toList.length = bytes.size := length_bytesIn _
    show (if 0 + bytes.data.toList.length ≤ (bytesIn m.bytes).length then some { s.spec with MEMS := s.spec.MEMS.set a ⟨m.type, (bytesIn m.bytes).take 0 ++ bytes.data.toList ++ (bytesIn m.bytes).drop (0 + bytes.data.toList.length)⟩ } else none) = _
    rw [ite_eq_left (by omega), List.take_zero, List.nil_append, List.drop_eq_nil_iff.mpr (by omega), List.append_nil]
    simp only [Machine.Store.spec, set_get _ _ _ e, List.map_set]; rfl
  · cases h

/-! ## Growth -/

theorem over_most (n : Nat) (m? : Option U64) : ¬exceeds n (m?.map (·.toNat)) = true ↔ ∀ j ∈ m?, n ≤ j.toNat := by cases m? <;> simp [exceeds]

theorem table_grow_is (room : P.entries = none) (a : TableAddr) (n : U64) (r : Ref) : (table_grow P s a n.toNat r).map Machine.Store.spec = Embed.table_grow s.spec a n r := by
  unfold table_grow Embed.table_grow
  show _ = ((s.tables.toList.map _)[a]?).bind _
  rw [get_map]
  cases e : s.tables[a]? with
  | none => rfl
  | some t =>
    show _ = (Spec.growtable t.spec n.toNat r).bind _
    obtain ⟨⟨at_, lim, rt⟩, refs⟩ := t
    show Option.map _ (if refs.size + n.toNat < 2 ^ Spec.size at_.toNumType ∧ ¬exceeds (refs.size + n.toNat) (lim.u64?.map (·.toNat)) = true ∧ ¬exceeds (refs.size + n.toNat) P.entries = true then _ else _) = _
    have can : (refs.size + n.toNat < 2 ^ Spec.size at_.toNumType ∧ ¬exceeds (refs.size + n.toNat) (lim.u64?.map (·.toNat)) = true ∧ ¬exceeds (refs.size + n.toNat) P.entries = true) ↔
        refs.size + n.toNat < reach at_ ∧ ∀ j ∈ lim.u64?, refs.size + n.toNat ≤ j.toNat := by
      rw [room, over_most]; exact ⟨fun ⟨h, k, _⟩ => ⟨h, k⟩, fun ⟨h, k⟩ => ⟨h, k, not_over _⟩⟩
    cases g : Spec.growtable (Machine.Table.spec ⟨⟨at_, lim, rt⟩, refs⟩) n.toNat r with
    | none =>
      rw [ite_eq_right fun h => ?_]
      · rfl
      · have h := can.mp h
        have := growtable_eq (t := ⟨⟨at_, lim, rt⟩, refs⟩) (n := n.toNat) (r := r) |>.mpr ⟨h.1, h.2, rfl⟩
        rw [g] at this; cases this
    | some ti =>
      obtain ⟨h₁, h₂, rfl⟩ := growtable_eq.mp g
      rw [ite_eq_left (can.mpr ⟨h₁, h₂⟩)]
      refine congrArg some ?_
      simp only [Machine.Store.spec, set_get _ _ _ e, List.map_set]; rfl

/-- `$growmem` has no answer for a memory whose bytes are no whole number of pages. -/
theorem growmem_whole {m : Machine.Memory} (alone : m.type.share? = none) {n : Nat} {mi : MemInst} (h : Spec.growmem m.spec n = some mi) : m.bytes.size % 65536 = 0 := by
  have kilo : 64 * Spec.Ki = 65536 := rfl
  have h : (if m.type.share? = none ∧ 64 * Spec.Ki ≠ 0 then (Rat.toNat? (((m.spec.BYTES.length : Nat) : Rat) / ((64 * Spec.Ki : Nat) : Rat) + (n : Rat))).bind fun n_1 => (uN.mk? 64 n_1).bind fun c =>
    if (∀ j ∈ m.type.limits.u64?, c.toNat ≤ j.toNat) ∧ 16 ≤ Spec.size m.type.addrtype.toNumType ∧ c.toNat ≤ 2 ^ (Spec.size m.type.addrtype.toNumType - 16) then
      some (⟨.PAGE m.type.addrtype ⟨c, m.type.limits.u64?⟩ none, m.spec.BYTES ++ List.replicate (n * (64 * Spec.Ki)) (UInt8.ofNat 0)⟩ : MemInst) else none else none) = some mi := h
  rw [ite_eq_left ⟨alone, by rw [kilo]; decide⟩, spec_size, kilo] at h
  obtain ⟨k, e, _⟩ := Option.bind_eq_some_iff.mp h
  have e : ((m.bytes.size : Nat) : Rat) / ((65536 : Nat) : Rat) + (n : Rat) = (k : Rat) := ((Integers.equal_to_a_natural_number k).2 _).mp e
  have e := congrArg (· * ((65536 : Nat) : Rat)) e
  simp only [Rat.add_mul] at e
  rw [Rat.div_mul_cancel (fun h => absurd (Rat.natCast_eq_zero_iff.mp h) (by decide)), ← Rat.natCast_mul, ← Rat.natCast_mul, ← Rat.natCast_add] at e
  have e : m.bytes.size + n * 65536 = k * 65536 := Rat.natCast_inj.mp e
  omega

theorem mem_grow_is (room : P.pages = none) (alone : Alone s) (a : MemAddr) (n : U64) : (mem_grow P s a n.toNat).map Machine.Store.spec = Embed.mem_grow s.spec a n := by
  unfold mem_grow Embed.mem_grow
  show _ = ((s.mems.toList.map _)[a]?).bind _
  rw [get_map]
  cases e : s.mems[a]? with
  | none => rfl
  | some m =>
  have none_ := alone a m e
  obtain ⟨⟨at_, lim, share?⟩, bytes⟩ := m
  cases (show share? = none from none_)
  show Option.map _ (if bytes.size % 65536 = 0 ∧ bytes.size / 65536 + n.toNat ≤ 2 ^ (Spec.size at_.toNumType - 16) ∧ ¬exceeds (bytes.size / 65536 + n.toNat) (lim.u64?.map (·.toNat)) = true ∧ ¬exceeds (bytes.size / 65536 + n.toNat) P.pages = true then _ else _) =
    (Spec.growmem (Machine.Memory.spec ⟨⟨at_, lim, none⟩, bytes⟩) n.toNat).bind _
  by_cases whole : bytes.size % 65536 = 0
  case neg =>
    rw [ite_eq_right fun h => whole h.1]
    cases g : Spec.growmem (Machine.Memory.spec ⟨⟨at_, lim, none⟩, bytes⟩) n.toNat with
    | none => rfl
    | some mi => exact (whole (growmem_whole (m := ⟨⟨at_, lim, none⟩, bytes⟩) rfl g)).elim
  have can : (bytes.size % 65536 = 0 ∧ bytes.size / 65536 + n.toNat ≤ 2 ^ (Spec.size at_.toNumType - 16) ∧ ¬exceeds (bytes.size / 65536 + n.toNat) (lim.u64?.map (·.toNat)) = true ∧ ¬exceeds (bytes.size / 65536 + n.toNat) P.pages = true) ↔
      bytes.size / 65536 + n.toNat ≤ 2 ^ (Spec.size at_.toNumType - 16) ∧ ∀ j ∈ lim.u64?, bytes.size / 65536 + n.toNat ≤ j.toNat := by
    rw [room, over_most]; exact ⟨fun ⟨_, h, k, _⟩ => ⟨h, k⟩, fun ⟨h, k⟩ => ⟨whole, h, k, not_over _⟩⟩
  cases g : Spec.growmem (Machine.Memory.spec ⟨⟨at_, lim, none⟩, bytes⟩) n.toNat with
  | none =>
    rw [ite_eq_right fun h => ?_]
    · rfl
    · have h := can.mp h
      have := growmem_eq (m := ⟨⟨at_, lim, none⟩, bytes⟩) rfl whole (n := n.toNat) |>.mpr ⟨h.1, h.2, rfl⟩
      rw [g] at this; cases this
  | some mi =>
    obtain ⟨h₁, h₂, rfl⟩ := (growmem_eq rfl whole).mp g
    rw [ite_eq_left (can.mpr ⟨h₁, h₂⟩)]
    refine congrArg some ?_
    simp only [Machine.Store.spec, set_get _ _ _ e, List.map_set]; rfl

/-! ## Allocation -/

theorem push_map {α β : Type} (as : Array α) (f : α → β) (x : α) : (as.push x).toList.map f = as.toList.map f ++ [f x] := by rw [Array.toList_push, List.map_append]; rfl

theorem size_map {α β : Type} (as : Array α) (f : α → β) : (as.toList.map f).length = as.size := by rw [List.length_map, Array.length_toList]

/-- The machine keeps how many parameters and results a function has, so it takes only the type of one, which the document asks for. -/
theorem func_alloc_is {dt : DefType} {ts us : List ValType} (type : Spec.Expand dt (.FUNC ts us)) (host : String) : (func_alloc s dt host).map (fun p => (p.1.spec, p.2)) = some (Embed.func_alloc s.spec dt ⟨host⟩) := by
  have e : expand dt = some (.FUNC ts us) := expand_iff.mp type
  unfold func_alloc
  rw [e]
  have := push_map s.funcs (Function.spec s.instances) ⟨dt, ts.length, us.length, 0, .HOSTFUNC host⟩
  have size := size_map s.funcs (Function.spec s.instances)
  simp only [Option.map_some, Machine.Store.spec, Embed.func_alloc, Spec.allocfunc, this, size]; rfl

theorem table_alloc_is (room : P.entries = none) (tt : TableType) (r : Ref) : (table_alloc P s tt r).map (fun p => (p.1.spec, p.2)) = some (Embed.table_alloc s.spec tt r) := by
  obtain ⟨at_, ⟨n, m?⟩, rt⟩ := tt
  unfold table_alloc
  simp only [room]
  rw [ite_eq_right (not_over _)]
  have := push_map s.tables Machine.Table.spec ⟨⟨at_, ⟨n, m?⟩, rt⟩, Array.replicate n.toNat r⟩
  have size := size_map s.tables Machine.Table.spec
  simp only [Option.map_some, Machine.Store.spec, Embed.table_alloc, Spec.alloctable, this, size, Machine.Table.spec, Array.toList_replicate]

theorem mem_alloc_is (room : P.pages = none) {mt : MemType} (alone : mt.share? = none) : (mem_alloc P s mt).map (fun p => (p.1.spec, p.2)) = some (Embed.mem_alloc s.spec mt) := by
  obtain ⟨at_, ⟨n, m?⟩, share?⟩ := mt
  cases (show share? = none from alone)
  unfold mem_alloc
  simp only [room]
  rw [ite_eq_right (not_over _)]
  have := push_map s.mems Machine.Memory.spec ⟨⟨at_, ⟨n, m?⟩, none⟩, zeros (n.toNat * pageSize)⟩
  have size := size_map s.mems Machine.Memory.spec
  have bytes : (zeros (n.toNat * pageSize)).data.toList = List.replicate (n.toNat * (64 * Spec.Ki)) 0 := bytes_zeros _
  simp only [Option.map_some, Machine.Store.spec, Embed.mem_alloc, Spec.allocmem, this, size, Machine.Memory.spec, bytes]; rfl

theorem tag_alloc_is (dt : DefType) : ((tag_alloc s dt).1.spec, (tag_alloc s dt).2) = Embed.tag_alloc s.spec dt.toTypeUse := by
  have := push_map s.tags (fun d => (⟨d.toTypeUse⟩ : TagInst)) dt
  have size := size_map s.tags (fun d => (⟨d.toTypeUse⟩ : TagInst))
  simp only [tag_alloc, Machine.Store.spec, Embed.tag_alloc, Spec.alloctag, this, size]

theorem exn_alloc_is (a : TagAddr) (vals : List Val) : ((exn_alloc s a vals).1.spec, (exn_alloc s a vals).2) = Embed.exn_alloc s.spec a vals := by
  have := push_map s.exns Machine.Exn.spec ⟨a, vals⟩
  have size := size_map s.exns Machine.Exn.spec
  simp only [exn_alloc, Machine.Store.spec, Embed.exn_alloc, this, size]; rfl

theorem global_alloc_is (gt : GlobalType) (v : Val) : ((global_alloc s gt v).1.spec, (global_alloc s gt v).2) = Embed.global_alloc s.spec gt v := by
  simp only [global_alloc, Machine.Store.spec, Embed.global_alloc, Spec.allocglobal, Array.toList_push, Array.length_toList]

/-! ## Values -/

/-- The type that a reference gets is one that the rules give it, and each other one is above it. -/
theorem ref_type_is (t : TypesIn s) {r : Ref} {rt : RefType} : ref_type s r = some rt → Embed.ref_type s.spec r rt ∧ ∀ rt', Embed.ref_type s.spec r rt' → Spec.Reftype_sub Embed.empty rt rt' := fun h => by
  refine ⟨typeOf_ok t h, fun rt' ok => ?_⟩
  obtain ⟨_, e, _, sub⟩ := typeOf_least t ok
  cases h.symm.trans e; exact sub

/-- And every reference that is valid gets one. -/
theorem ref_type_some (t : TypesIn s) {r : Ref} {rt : RefType} (ok : Embed.ref_type s.spec r rt) : ∃ rt', ref_type s r = some rt' := by
  obtain ⟨rt', e, _⟩ := typeOf_least t ok; exact ⟨rt', e⟩

theorem val_default_is (t : ValType) : val_default t = Embed.val_default t := rfl

/-! ## Instances and calls -/

/-- What the host's functions do to a store of the machine: they leave one that is as good, with the instances that were there at their places. -/
structure ActsWell (H : Host) : Prop where
  good : GoodHost H
  keeps : HostKeeps H

/-- How an operation of the document ends that the machine has run to this end. -/
def ended : Outcome → Except Embed.Failure (List Val)
  | .values vs => .ok vs
  | .exception a => .error (.exception a)
  | _ => .error .error

variable {H : Host}

theorem results_apart {vs ws : List Val} (h : valueCode vs = valueCode ws) : vs = ws := by
  have := congrArg (fun l => (front l).1) h
  simpa only [front_values] using this

theorem values_no_trap : ∀ vs : List Val, valueCode vs ≠ [.TRAP]
  | [], h => by cases h
  | v :: vs, h => by cases v <;> cases h

theorem values_no_throw : ∀ (vs : List Val) {a : ExnAddr}, valueCode vs ≠ Steps.thrown a
  | [], _, h => by cases h
  | [v], _, h => by cases v <;> cases h
  | v :: v' :: vs, _, h => by cases v <;> cases v' <;> cases h

/-- The module of the outermost frame, where nothing calls it, stays at the end of every run. -/
theorem outermost {c : Machine.Config} (alone : c.callers = []) : c.spec.state.frame.MODULE = c.frame.home.spec := by
  unfold Config.spec Config.at_ inCallers
  rw [alone]; rfl

/-- spec 016 FR15: **`module_instantiate`.** An embedder that has the machine make the instance, and run what it goes on with to its end, gets an answer of the document's operation, in the same store; and each of its answers comes so. Where the
machine has no instance, the store is as it was. -/
theorem module_instantiate_is (u : Unlimited P) (acts : ActsWell H) (k : StoreKept s) {m : Module} (w : Validation.AsRead m) (a : OneThread m) (ok : ∃ mt, Spec.Module_ok m mt) (imports : List ExternAddr) (S : Wasm.Store)
    (r : Except Embed.Failure ModuleInst) : Embed.module_instantiate H P.choices s.spec m imports S r ↔
      (∃ i c s' o home, module_instantiate P s m imports = .ok (i, c) ∧ Comes H P c s' o ∧ s'.instances[i]? = some home ∧ S = s'.spec ∧ r = if o = .values [] then .ok home.spec else .error .error) ∨
        (∃ why, module_instantiate P s m imports = .error why) ∧ S = s.spec ∧ r = .error .error := by
  have made {i : Nat} {c : Machine.Config} : module_instantiate P s m imports = .ok (i, c) ↔ instantiate P s m imports = .ok (i, c) := by
    unfold module_instantiate; cases instantiate P s m imports <;> simp [Except.mapError]
  have spec := instantiate_spec (H := H) u k w a ok imports
  -- What a run from an instance comes to.
  have ends {i : Nat} {c : Machine.Config} (e : instantiate P s m imports = .ok (i, c)) {S : Wasm.Store} {f : Wasm.Frame} {l : List Instr} (steps : Spec.Steps H P.choices c.spec ⟨⟨S, f⟩, l⟩) (result : IsResult l) :
      ∃ s' o home, Comes H P c s' o ∧ s'.instances[i]? = some home ∧ S = s'.spec ∧ l = o.code ∧ f.MODULE = home.spec := by
    obtain ⟨alone, there⟩ := instance_there e
    obtain ⟨s', o, run, same, code⟩ := (run_spec u acts.good (instantiate_kept u k w a ok e) S result).mpr ⟨f, steps⟩
    exact ⟨s', o, _, run, comes_keeps acts.keeps run there, same, code, (steps_module steps).trans (outermost alone)⟩
  constructor
  · intro h
    cases h with
    | @succeeds C S f h steps =>
      obtain ⟨i, c, e, rfl⟩ := (spec C).mp h
      obtain ⟨s', o, home, run, there, same, code, mod⟩ := ends e steps (.inl ⟨[], rfl⟩)
      refine .inl ⟨i, c, s', o, home, made.mpr e, run, there, same, ?_⟩
      have : o = .values [] := by
        cases o with
        | values vs => rw [results_apart (show valueCode [] = valueCode vs from code)]
        | trap | exception => cases code
        | exhausted d most => exact ((run_sound u run (instantiate_kept u k w a ok e)).1 d most rfl).elim
      rw [ite_eq_left this, mod]
    | @fails C S f r h steps no =>
      obtain ⟨i, c, e, rfl⟩ := (spec C).mp h
      have result : IsResult (Spec.lift_result r) := by
        cases r with
        | VALS vs => exact .inl ⟨vs, rfl⟩
        | REF_EXN_ADDR_THROW_REF a => exact .inr (.inr ⟨a, rfl⟩)
        | TRAP => exact .inr (.inl rfl)
      obtain ⟨s', o, home, run, there, same, code, _⟩ := ends e steps result
      refine .inl ⟨i, c, s', o, home, made.mpr e, run, there, same, ?_⟩
      rw [ite_eq_right fun h => ?_]
      subst h
      have code : Spec.lift_result r = [] := code
      cases r with
      | VALS vs => cases vs with
        | nil => exact no rfl
        | cons => cases code
      | REF_EXN_ADDR_THROW_REF | TRAP => cases code
    | undefined none_ =>
      refine .inr ⟨?_, rfl, rfl⟩
      cases e : module_instantiate P s m imports with
      | error why => exact ⟨why, rfl⟩
      | ok p => exact (none_ _ ((spec _).mpr ⟨p.1, p.2, made.mp e, rfl⟩)).elim
  · rintro (⟨i, c, s', o, home, e, run, there, rfl, rfl⟩ | ⟨⟨why, e⟩, rfl, rfl⟩)
    · have e := made.mp e
      have kept := instantiate_kept u k w a ok e
      obtain ⟨alone, here⟩ := instance_there e
      have same : home = c.frame.home := Option.some.inj (there.symm.trans (comes_keeps acts.keeps run here))
      obtain ⟨no, f, steps⟩ := run_sound u run kept
      have begins := (spec _).mpr ⟨i, c, e, rfl⟩
      by_cases h : o = .values []
      · subst h
        rw [ite_eq_left rfl, same, ← outermost alone, ← steps_module steps]
        exact .succeeds begins steps
      · rw [ite_eq_right h]
        cases o with
        | values vs => exact .fails (r := .VALS vs) begins steps fun e => h (by cases e; rfl)
        | trap => exact .fails (r := .TRAP) begins steps (by simp)
        | exception a => exact .fails (r := .REF_EXN_ADDR_THROW_REF a) begins steps (by simp)
        | exhausted d most => exact (no d most rfl).elim
    · refine .undefined fun C h => ?_
      obtain ⟨i, c, e', _⟩ := (spec C).mp h
      rw [made.mpr e'] at e; cases e

/-- spec 016 FR15: **`func_invoke`.** The same of a call: its values, its exception or an error, and the store. -/
theorem func_invoke_is (u : Unlimited P) (acts : ActsWell H) (k : StoreKept s) (a : FuncAddr) (args : List Val) (S : Wasm.Store) (r : Except Embed.Failure (List Val)) : Embed.func_invoke H P.choices s.spec a args S r ↔
      (∃ c s' o, func_invoke s a args = some c ∧ Comes H P c s' o ∧ S = s'.spec ∧ r = ended o) ∨ func_invoke s a args = none ∧ S = s.spec ∧ r = .error .error := by
  have spec := invoke_spec (args := args) (a := a) k
  have ends {c : Machine.Config} (e : invoke s a args = some c) {S : Wasm.Store} {f : Wasm.Frame} {l : List Instr} (steps : Spec.Steps H P.choices c.spec ⟨⟨S, f⟩, l⟩) (result : IsResult l) : ∃ s' o, Comes H P c s' o ∧ S = s'.spec ∧ l = o.code :=
    (run_spec u acts.good (invoke_kept k e) S result).mpr ⟨f, steps⟩
  constructor
  · intro h
    cases h with
    | @returns C S f vs h steps =>
      obtain ⟨c, e, rfl⟩ := (spec C).mp h
      obtain ⟨s', o, run, same, code⟩ := ends e steps (.inl ⟨vs, rfl⟩)
      refine .inl ⟨c, s', o, e, run, same, ?_⟩
      cases o with
      | values ws => rw [results_apart (show valueCode vs = valueCode ws from code)]; rfl
      | trap why => exact (values_no_trap vs code).elim
      | exception a => exact (values_no_throw vs code).elim
      | exhausted d most => exact ((run_sound u run (invoke_kept k e)).1 d most rfl).elim
    | @throws C S f x h steps =>
      obtain ⟨c, e, rfl⟩ := (spec C).mp h
      obtain ⟨s', o, run, same, code⟩ := ends e steps (.inr (.inr ⟨x, rfl⟩))
      refine .inl ⟨c, s', o, e, run, same, ?_⟩
      cases o with
      | values ws => exact (values_no_throw ws code.symm).elim
      | trap why => cases code
      | exception a => cases code; rfl
      | exhausted d most => cases code
    | @traps C S f h steps =>
      obtain ⟨c, e, rfl⟩ := (spec C).mp h
      obtain ⟨s', o, run, same, code⟩ := ends e steps (.inr (.inl rfl))
      refine .inl ⟨c, s', o, e, run, same, ?_⟩
      cases o with
      | values ws => exact (values_no_trap ws code.symm).elim
      | trap why => rfl
      | exception a => cases code
      | exhausted d most => cases code
    | undefined none_ =>
      refine .inr ⟨?_, rfl, rfl⟩
      cases e : func_invoke s a args with
      | none => rfl
      | some c => exact (none_ _ ((spec _).mpr ⟨c, e, rfl⟩)).elim
  · rintro (⟨c, s', o, e, run, rfl, rfl⟩ | ⟨e, rfl, rfl⟩)
    · obtain ⟨no, f, steps⟩ := run_sound u run (invoke_kept k e)
      have begins := (spec _).mpr ⟨c, e, rfl⟩
      cases o with
      | values vs => exact .returns begins steps
      | trap why => exact .traps begins steps
      | exception x => exact .throws begins steps
      | exhausted d most => exact (no d most rfl).elim
    · refine .undefined fun C h => ?_
      obtain ⟨c, e', _⟩ := (spec C).mp h
      rw [show invoke s a args = none from e] at e'; cases e'

/-! ## The function that runs up to the host -/

/-- What `run` says of a run from `c` on: where it says an end, a run comes to it, and where it stands still for the host, every run that goes on from there is one from `c` on. -/
def Says (H : Host) (P : Profile) (c : Config) : Paused → Prop
  | .ends s o => Comes H P c s o
  | .grown _ d => ∀ s o, Comes H P d s o → Comes H P c s o
  | .calls name args d => ∀ (s' : Store) (r : Result) (d' : Config) (s : Store) (o : Outcome), H.hostcall (.HOSTFUNC name) d.store.spec args (.RES s'.spec r) → StoreKept s' → Answers { d with store := s' } r d' → Comes H P d' s o → Comes H P c s o
  | _ => True

theorem Says.before {c d : Config} {p : Paused} (h : Says H P d p) (first : ∀ s o, Comes H P d s o → Comes H P c s o) : Says H P c p := match p, h with
  | .ends s o, h => first s o h
  | .grown _ _, h => fun s o r => first s o (h s o r)
  | .calls _ _ _, h => fun s' r d' s o called good answers rest => first s o (h s' r d' s o called good answers rest)
  | .waits .., _ | .notifies .., _ | .stuck _, _ | .tooLong, _ => trivial

/-- spec 016 FR15: **`run` of the embedding** goes on as the machine does, always with the first result of several. -/
theorem run_says : ∀ (n : Nat) (c : Config), Says H P c (run P n c)
  | 0, _ => trivial
  | n + 1, c => by
    have on {d : Config} (first : ∀ s o, Comes H P d s o → Comes H P c s o) : Says H P c (match growing c with | some x => .grown x d | none => run P n d) := by
      cases growing c with
      | some x => exact first
      | none => exact (run_says n d).before first
    unfold run
    dsimp only
    cases e : next P c with
    | step d => exact on fun s o r => .step e r
    | ask cs =>
      dsimp only
      by_cases less : 0 < cs.count
      · rw [ite_eq_left less]
        cases got : cs.get 0 with
        | none => exact trivial
        | some d => exact on fun s o r => .ask e ⟨0, less, got⟩ r
      · rw [ite_eq_right less]; exact trivial
    | host name args d => exact fun s' r d' s o called good answers rest => .host e called good answers rest
    | done s o => exact .done e
    | wait | notify | stuck => exact trivial

/-! ## Under limits -/

/-- spec 016 FR13, FR15: **with any limits** what `module_instantiate` and a run from there come to is an answer of the document's operation, in the same store; or the run ends at a limit that it names, which is one of this profile. -/
theorem module_instantiate_within (acts : ActsWell H) (k : StoreKept s) {m : Module} (w : Validation.AsRead m) (a : OneThread m) (ok : ∃ mt, Spec.Module_ok m mt) {imports : List ExternAddr} {i : Nat} {c : Config} {s' : Store} {o : Outcome}
    (e : module_instantiate P s m imports = .ok (i, c)) (run : Comes H P c s' o) : (∃ home, s'.instances[i]? = some home ∧ Embed.module_instantiate H P.choices s.spec m imports s'.spec (if o = .values [] then .ok home.spec else .error .error)) ∨
      ∃ d most, o = .exhausted d most ∧ P.allowed d = some most := by
  have made : instantiate P s m imports = .ok (i, c) := by
    unfold module_instantiate at e; cases h : instantiate P s m imports <;> rw [h] at e <;> cases e; rfl
  have u := Profile.unlimited_is P
  obtain ⟨globals, tables, elems⟩ := codes_of w a ok
  have whole : instantiate P.unlimited s m imports = .ok (i, c) := instantiate_within (P := P) u rfl globals tables elems made
  have kept := instantiate_kept u k w a ok whole
  obtain ⟨alone, here⟩ := instance_there made
  have there := comes_keeps acts.keeps run here
  rcases Limit.runs_end_at_a_limit kept run with ⟨no, f, steps⟩ | ⟨d, most, h, allowed, _⟩
  · refine .inl ⟨_, there, ?_⟩
    have begins := (instantiate_spec (H := H) u k w a ok imports _).mpr ⟨i, c, whole, rfl⟩
    by_cases h : o = .values []
    · subst h
      rw [ite_eq_left rfl, ← outermost alone, ← steps_module steps]
      exact .succeeds begins steps
    · rw [ite_eq_right h]
      cases o with
      | values vs => exact .fails (r := .VALS vs) begins steps fun e => h (by cases e; rfl)
      | trap => exact .fails (r := .TRAP) begins steps (by simp)
      | exception a => exact .fails (r := .REF_EXN_ADDR_THROW_REF a) begins steps (by simp)
      | exhausted d most => exact (no d most rfl).elim
  · exact .inr ⟨d, most, h, allowed⟩

/-- spec 016 FR13, FR15: and so it is of `func_invoke`. -/
theorem func_invoke_within (k : StoreKept s) {a : FuncAddr} {args : List Val} {c : Config} {s' : Store} {o : Outcome} (e : func_invoke s a args = some c) (run : Comes H P c s' o) :
    Embed.func_invoke H P.choices s.spec a args s'.spec (ended o) ∨ ∃ d most, o = .exhausted d most ∧ P.allowed d = some most := by
  rcases Limit.runs_end_at_a_limit (invoke_kept k e) run with ⟨no, f, steps⟩ | ⟨d, most, h, allowed, _⟩
  · have begins := (invoke_spec k _).mpr ⟨c, e, rfl⟩
    cases o with
    | values vs => exact .inl (.returns begins steps)
    | trap why => exact .inl (.traps begins steps)
    | exception x => exact .inl (.throws begins steps)
    | exhausted d most => exact (no d most rfl).elim
  · exact .inr ⟨d, most, h, allowed⟩

/-! ## What an operation leaves

The theorems about the machine ask that types in the store are closed, that functions have as many parameters as their types, and that no memory is shared. So it is of the empty store, and every operation keeps it so, if an embedder gives it
types that the preconditions of the document allow. -/

/-- A defined type that is valid where nothing is defined, as the preconditions of the document ask it of an embedder. -/
theorem valid_closed {d : DefType} (ok : Spec.Deftype_ok Embed.empty d) (short : ∃ n ≤ Types.longest, Types.EndsWithin Embed.empty n d.toHeapType) : ClosedHeap d.toHeapType := by
  have heap : Spec.Heaptype_ok Embed.empty d.toHeapType := .typeuse (.deftype ok)
  exact ⟨heap_alone _, heap, Types.chained_of_ok (Types.chainedContext ready_empty.valid) heap, fun i e => (by obtain ⟨rt, j⟩ := d; cases e), short⟩

/-- spec 016 FR15: the theorems of this module are about the empty store, and about all that the operations make of it. -/
theorem store_init_kept : StoreKept store_init := by
  have none_ {α : Type} {a : Nat} {x : α} {C : Prop} (h : (#[] : Array α)[a]? = some x) : C := by simp at h
  exact ⟨⟨fun _ _ h => none_ h, fun _ _ _ _ _ h => none_ h⟩, ⟨fun _ _ h => none_ h, fun _ _ h => none_ h, fun _ _ h => none_ h⟩, fun _ _ h => none_ h, ⟨fun _ _ h => none_ h, fun _ _ h => none_ h, fun _ _ h => none_ h⟩,
    fun _ _ h => none_ h, fun _ _ _ _ h => none_ h, fun _ _ _ _ _ h => none_ h⟩

theorem get_push {α : Type} {xs : Array α} {x y : α} {a : Nat} (h : (xs.push x)[a]? = some y) : xs[a]? = some y ∨ y = x := by
  rw [Array.getElem?_push] at h
  split at h
  · cases h; exact .inr rfl
  · exact .inl h

theorem func_alloc_kept (k : StoreKept s) {dt : DefType} (closed : ClosedHeap dt.toHeapType) {ts us : List ValType} (type : Spec.Expand dt (.FUNC ts us)) (params : ∀ t ∈ ts, t.Every ClosedHeap) {host : String} {s' : Store} {a : FuncAddr}
    (h : func_alloc s dt host = some (s', a)) : StoreKept s' := by
  have e : expand dt = some (.FUNC ts us) := expand_iff.mp type
  unfold func_alloc at h
  rw [e] at h
  cases h
  refine ⟨⟨fun b f h => ?_, fun b f x ls body h code => ?_⟩, ⟨fun b f h => ?_, k.types.structs, k.types.arrays⟩, k.alone, ⟨k.externs.tags, k.externs.globals, k.externs.tables⟩, k.instances, fun b f as bs h ex => ?_, fun b f x ls body h code => ?_⟩
  · rcases get_push h with h | rfl
    · exact k.functions.shape b f h
    · exact ⟨ts, us, e, rfl, rfl⟩
  · rcases get_push h with h | rfl
    · exact k.functions.home b f x ls body h code
    · cases code
  · rcases get_push h with h | rfl
    · exact k.types.funcs b f h
    · exact ⟨closed, ts, us, e⟩
  · rcases get_push h with h | rfl
    · exact k.params b f as bs h ex
    · cases e.symm.trans ex; exact params
  · rcases get_push h with h | rfl
    · exact k.bodies b f x ls body h code
    · cases code

theorem table_alloc_kept (k : StoreKept s) {tt : TableType} (closed : ClosedHeap tt.reftype.heaptype) {r : Ref} {s' : Store} {a : TableAddr} (h : table_alloc P s tt r = some (s', a)) : StoreKept s' := by
  unfold table_alloc at h
  simp only at h
  split at h
  · cases h
  · cases h
    refine k.change rfl rfl k.types.structs k.types.arrays k.alone ⟨k.externs.tags, k.externs.globals, fun b t h => ?_⟩
    rcases get_push h with h | rfl
    · exact k.externs.tables b t h
    · exact closed

theorem mem_alloc_kept (k : StoreKept s) {mt : MemType} (alone : mt.share? = none) {s' : Store} {a : MemAddr} (h : mem_alloc P s mt = some (s', a)) : StoreKept s' := by
  unfold mem_alloc at h
  simp only at h
  split at h
  · cases h
  · cases h
    refine k.change rfl rfl k.types.structs k.types.arrays (fun b m h => ?_) ⟨k.externs.tags, k.externs.globals, k.externs.tables⟩
    rcases get_push h with h | rfl
    · exact k.alone b m h
    · exact alone

theorem tag_alloc_kept (k : StoreKept s) {dt : DefType} (closed : ClosedHeap dt.toHeapType) : StoreKept (tag_alloc s dt).1 := by
  refine k.change rfl rfl k.types.structs k.types.arrays k.alone ⟨fun b d h => ?_, k.externs.globals, k.externs.tables⟩
  rcases get_push h with h | rfl
  · exact k.externs.tags b d h
  · exact closed

theorem global_alloc_kept (k : StoreKept s) {gt : GlobalType} (closed : gt.valtype.Every ClosedHeap) (v : Val) : StoreKept (global_alloc s gt v).1 := k.pushGlobal _ (closed.imp fun _ c => .inl c)

theorem exn_alloc_kept (k : StoreKept s) (a : TagAddr) (vals : List Val) : StoreKept (exn_alloc s a vals).1 := k.rest s.datas s.elems _

theorem table_write_kept (k : StoreKept s) {a : TableAddr} {i : Nat} {r : Ref} {s' : Store} (h : table_write s a i r = some s') : StoreKept s' := by
  unfold table_write at h
  obtain ⟨t, _, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · cases h
    refine k.change rfl rfl k.types.structs k.types.arrays k.alone ⟨k.externs.tags, k.externs.globals, fun b t h => ?_⟩
    obtain ⟨t', e, same⟩ := get_modify h
    have := k.externs.tables b t' e
    rcases same with rfl | rfl <;> exact this
  · cases h

theorem table_grow_kept (k : StoreKept s) {a : TableAddr} {n : Nat} {r : Ref} {s' : Store} (h : table_grow P s a n r = some s') : StoreKept s' := by
  unfold table_grow at h
  obtain ⟨⟨⟨at_, lim, rt⟩, refs⟩, e, h⟩ := Option.bind_eq_some_iff.mp h
  simp only at h
  split at h
  · cases h
    refine k.change rfl rfl k.types.structs k.types.arrays k.alone ⟨k.externs.tags, k.externs.globals, fun b t h => ?_⟩
    rw [Array.getElem?_modify] at h
    split at h
    · obtain ⟨t', _, rfl⟩ := Option.map_eq_some_iff.mp h
      have closed : ClosedHeap rt.heaptype := k.externs.tables a _ e
      exact closed
    · exact k.externs.tables b t h
  · cases h

theorem mem_grow_kept (k : StoreKept s) {a : MemAddr} {n : Nat} {s' : Store} (h : mem_grow P s a n = some s') : StoreKept s' := by
  unfold mem_grow at h
  obtain ⟨⟨⟨at_, lim, share?⟩, bytes⟩, e, h⟩ := Option.bind_eq_some_iff.mp h
  simp only at h
  split at h
  · cases h
    refine k.change rfl rfl k.types.structs k.types.arrays (fun b m h => ?_) ⟨k.externs.tags, k.externs.globals, k.externs.tables⟩
    rw [Array.getElem?_modify] at h
    split at h
    · obtain ⟨t', _, rfl⟩ := Option.map_eq_some_iff.mp h
      have alone : share? = none := k.alone a _ e
      exact alone
    · exact k.alone b m h
  · cases h

theorem mem_replace_kept (k : StoreKept s) {a : MemAddr} {bytes : ByteArray} {s' : Store} (h : mem_replace s a bytes = some s') : StoreKept s' := by
  unfold mem_replace at h
  obtain ⟨m, _, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · cases h
    refine k.change rfl rfl k.types.structs k.types.arrays (fun b m h => ?_) ⟨k.externs.tags, k.externs.globals, k.externs.tables⟩
    obtain ⟨m', e, same⟩ := get_modify h
    have := k.alone b m' e
    rcases same with rfl | rfl <;> exact this
  · cases h

theorem global_write_kept (k : StoreKept s) {a : GlobalAddr} {v : Val} {s' : Store} (h : global_write s a v = some s') : StoreKept s' := by
  unfold global_write at h
  obtain ⟨g, _, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · cases h
    refine k.change rfl rfl k.types.structs k.types.arrays k.alone ⟨k.externs.tags, fun b g h => ?_, k.externs.tables⟩
    obtain ⟨g', e, same⟩ := get_modify h
    have := k.externs.globals b g' e
    rcases same with rfl | rfl <;> exact this
  · cases h

theorem array_write_kept (k : StoreKept s) {a : ArrayAddr} {i : Nat} {f : FieldVal} {s' : Store} (h : array_write s a i f = some s') : StoreKept s' := by
  unfold array_write at h
  obtain ⟨m, _, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · cases h
    refine k.change rfl rfl k.types.structs (fun b m h => ?_) k.alone ⟨k.externs.tags, k.externs.globals, k.externs.tables⟩
    obtain ⟨m', e, same⟩ := get_modify h
    have := k.types.arrays b m' e
    rcases same with rfl | rfl <;> exact this
  · cases h

/-- A module that gets an instance, and a call, go on from a store that is as good; and so is every store at an end of the run (`comes_kept`). -/
theorem module_instantiate_kept (k : StoreKept s) {m : Module} (w : Validation.AsRead m) (a : OneThread m) (ok : ∃ mt, Spec.Module_ok m mt) {imports : List ExternAddr} {i : Nat} {c : Config} (h : module_instantiate P s m imports = .ok (i, c)) :
    Kept c := by
  have made : instantiate P s m imports = .ok (i, c) := by
    unfold module_instantiate at h; cases e : instantiate P s m imports <;> rw [e] at h <;> cases h; rfl
  obtain ⟨globals, tables, elems⟩ := codes_of w a ok
  have whole : instantiate P.unlimited s m imports = .ok (i, c) := instantiate_within (P := P) P.unlimited_is rfl globals tables elems made
  exact instantiate_kept P.unlimited_is k w a ok whole

/-! ## All of them

What a program gets from `Wasm.Embedding`, operation by operation, is what the document says of the one with that name, on the store that the machine's one stands for. `P` is the profile of the machine. Where its memories and tables have less
room it answers that there is none for a new one, or doesn't let one grow; and what comes of its other limits is in `module_instantiate_within` and `func_invoke_within`. -/

/-- Modules. What is validated is a module that was read, from its bytes or from a text. -/
def ModulesAre (P : Profile) (s : Store) : Prop :=
  (∀ (source : String) (f : Features) (m : Module), module_parse source f = some m ↔ Embed.module_parse source.toList m f) ∧
  (∀ (bytes : ByteArray) (f : Features), module_decode bytes f = Embed.module_decode bytes f) ∧
  (∀ (bytes : ByteArray) (f g : Features) (m : Module), module_decode bytes f = some m → ((module_validate m g).isSome = true ↔ Embed.module_validate m g)) ∧
  (∀ (bytes : ByteArray) (f g : Features) (m : Module) (mt : ModuleType), module_decode bytes f = some m → module_validate m g = some mt → ∀ out, Embed.module_imports m out ↔ out = module_imports m mt) ∧
  (∀ (bytes : ByteArray) (f g : Features) (m : Module) (mt : ModuleType), module_decode bytes f = some m → module_validate m g = some mt → ∀ out, Embed.module_exports m out ↔ out = module_exports m mt) ∧
  -- What a valid module's instance and its run come to, with a host `H`.
  (Unlimited P → ∀ (H : Host), ActsWell H → ∀ (m : Module), Validation.AsRead m → OneThread m → (∃ mt, Spec.Module_ok m mt) → ∀ (imports : List ExternAddr) (S : Wasm.Store) (r : Except Embed.Failure ModuleInst),
    (Embed.module_instantiate H P.choices s.spec m imports S r ↔
      (∃ i c s' o home, module_instantiate P s m imports = .ok (i, c) ∧ Comes H P c s' o ∧ s'.instances[i]? = some home ∧ S = s'.spec ∧ r = if o = .values [] then .ok home.spec else .error .error) ∨
        (∃ why, module_instantiate P s m imports = .error why) ∧ S = s.spec ∧ r = .error .error)) ∧
  ∀ (i : Nat) (name : Name), instance_export s i name = (s.instances[i]?).bind fun home => Embed.instance_export home.spec name

/-- Functions. A new one asks for the type of a function, as the document does. -/
def FunctionsAre (P : Profile) (s : Store) : Prop :=
  (∀ (dt : DefType) (ts us : List ValType), Spec.Expand dt (.FUNC ts us) → ∀ host : String, (func_alloc s dt host).map (fun p => (p.1.spec, p.2)) = some (Embed.func_alloc s.spec dt ⟨host⟩)) ∧
  (∀ a, func_type s a = Embed.func_type s.spec a) ∧
  (Unlimited P → ∀ (H : Host), ActsWell H → ∀ (a : FuncAddr) (args : List Val) (S : Wasm.Store) (r : Except Embed.Failure (List Val)), (Embed.func_invoke H P.choices s.spec a args S r ↔
    (∃ c s' o, func_invoke s a args = some c ∧ Comes H P c s' o ∧ S = s'.spec ∧ r = ended o) ∨ func_invoke s a args = none ∧ S = s.spec ∧ r = .error .error))

def TablesAre (P : Profile) (s : Store) : Prop :=
  (P.entries = none → ∀ tt r, (table_alloc P s tt r).map (fun p => (p.1.spec, p.2)) = some (Embed.table_alloc s.spec tt r)) ∧
  (∀ a, table_type s a = Embed.table_type s.spec a) ∧
  (∀ a (i : U64), table_read s a i.toNat = Embed.table_read s.spec a i) ∧
  (∀ a (i : U64) r, (table_write s a i.toNat r).map Machine.Store.spec = Embed.table_write s.spec a i r) ∧
  (∀ a, (table_size s a).bind (uN.mk? 64) = Embed.table_size s.spec a) ∧
  (P.entries = none → ∀ a (n : U64) r, (table_grow P s a n.toNat r).map Machine.Store.spec = Embed.table_grow s.spec a n r)

/-- Memories. A shared one is another thing (spec 016 FR7). `mem_bytes` and `mem_replace` are ranges, from the first byte to the last. -/
def MemoriesAre (P : Profile) (s : Store) : Prop :=
  (P.pages = none → ∀ mt : MemType, mt.share? = none → (mem_alloc P s mt).map (fun p => (p.1.spec, p.2)) = some (Embed.mem_alloc s.spec mt)) ∧
  (∀ a, mem_type s a = Embed.mem_type s.spec a) ∧
  (∀ a (i : U64), mem_read s a i.toNat = Embed.mem_read s.spec a i) ∧
  (∀ a (i : U64) b, (mem_write s a i.toNat b).map Machine.Store.spec = Embed.mem_write s.spec a i b) ∧
  (∀ a bytes, mem_bytes s a = some bytes → Embed.mem_read_range s.spec a 0 bytes.size = some bytes.data.toList) ∧
  (∀ a bytes s', mem_replace s a bytes = some s' → Embed.mem_write_range s.spec a 0 bytes.data.toList = some s'.spec) ∧
  (∀ a, (mem_size s a).bind (uN.mk? 64) = Embed.mem_size s.spec a) ∧
  (P.pages = none → ∀ a (n : U64), (mem_grow P s a n.toNat).map Machine.Store.spec = Embed.mem_grow s.spec a n)

/-- Tags, exceptions and globals. -/
def OthersAre (s : Store) : Prop :=
  (∀ dt : DefType, ((tag_alloc s dt).1.spec, (tag_alloc s dt).2) = Embed.tag_alloc s.spec dt.toTypeUse) ∧
  (∀ a, (tag_type s a).map DefType.toTypeUse = Embed.tag_type s.spec a) ∧
  (∀ a vals, ((exn_alloc s a vals).1.spec, (exn_alloc s a vals).2) = Embed.exn_alloc s.spec a vals) ∧
  (∀ a, exn_tag s a = Embed.exn_tag s.spec a) ∧
  (∀ a, exn_read s a = Embed.exn_read s.spec a) ∧
  (∀ gt v, ((global_alloc s gt v).1.spec, (global_alloc s gt v).2) = Embed.global_alloc s.spec gt v) ∧
  (∀ a, global_type s a = Embed.global_type s.spec a) ∧
  (∀ a, global_read s a = Embed.global_read s.spec a) ∧
  ∀ a v, (global_write s a v).map Machine.Store.spec = Embed.global_write s.spec a v

/-- Values and matching. A reference with a type gets the least one, and its types are the valid ones from that one on. -/
def ValuesAre (s : Store) : Prop :=
  (∀ r rt, Embed.ref_type s.spec r rt ↔ ∃ least, ref_type s r = some least ∧ Spec.Reftype_ok Embed.empty rt ∧ Spec.Reftype_sub Embed.empty least rt) ∧
  (∀ t, val_default t = Embed.val_default t) ∧
  (∀ a b : ValType, Types.FitVal Embed.empty a → Types.FitVal Embed.empty b → (match_valtype a b = true ↔ Embed.match_valtype a b)) ∧
  ∀ a b : ExternType, Types.FitExtern Embed.empty a → Types.FitExtern Embed.empty b → (match_externtype a b = true ↔ Embed.match_externtype a b)

/-- All of the interface, from the empty store on. -/
def IsTheDocuments (P : Profile) (s : Store) : Prop := store_init.spec = Embed.store_init ∧ ModulesAre P s ∧ FunctionsAre P s ∧ TablesAre P s ∧ MemoriesAre P s ∧ OthersAre s ∧ ValuesAre s

theorem decoded {bytes : ByteArray} {f : Features} {m : Module} (h : module_decode bytes f = some m) : Binary.decode bytes {} f = .ok m := by
  unfold module_decode at h; cases e : Binary.decode bytes {} f <;> rw [e] at h <;> cases h; rfl

theorem validated {m : Module} {g : Features} {mt : ModuleType} : module_validate m g = some mt ↔ validate m g = .ok mt := by
  unfold module_validate; cases validate m g <;> simp [Except.toOption]

theorem modules_are (k : StoreKept s) : ModulesAre P s := by
  refine ⟨fun _ _ _ => module_parse_is, fun _ _ => rfl, fun bytes f g m read => ?_, fun bytes f g m mt read valid out => ?_, fun bytes f g m mt read valid out => ?_, fun u _ acts _ w a ok imports S r => module_instantiate_is u acts k w a ok imports S r, instance_export_is s⟩ <;>
    have spec {mt : ModuleType} := validate_spec (g := g) (mt := mt) (decoded read)
  · constructor
    · intro h
      obtain ⟨mt, h⟩ := Option.isSome_iff_exists.mp h
      obtain ⟨ok, allowed, beside⟩ := spec.mp (validated.mp h)
      exact ⟨⟨mt, ok⟩, allowed, beside⟩
    · rintro ⟨⟨mt, ok⟩, allowed, beside⟩
      rw [validated.mpr (spec.mpr ⟨ok, allowed, beside⟩)]; rfl
  all_goals
    have ok := spec.mp (validated.mp valid)
    obtain ⟨xts, xts'⟩ := mt
    constructor
    · rintro ⟨ys, ys', h, rfl⟩
      cases (spec.mpr ⟨h, ok.2⟩).symm.trans (validated.mp valid); rfl
    · rintro rfl; exact ⟨xts, xts', ok.1, rfl⟩

theorem values_are (k : StoreKept s) : ValuesAre s := by
  refine ⟨fun r rt => ?_, fun _ => rfl, fun _ _ => match_valtype_iff, fun _ _ => match_externtype_iff⟩
  constructor
  · intro ok
    obtain ⟨valid, least, e, _, sub⟩ := typeOf_all k.types ok
    exact ⟨least, e, valid, sub⟩
  · rintro ⟨least, e, valid, sub⟩; exact .sub (typeOf_ok k.types e) valid sub

/-- spec 016 FR15: **the embedding interface that runs is the document's**, each operation under its name, on every store that operations of it and runs come to. -/
theorem is_the_documents (k : StoreKept s) : IsTheDocuments P s :=
  ⟨rfl, modules_are k, ⟨fun _ _ _ type host => func_alloc_is type host, func_type_is, fun u _ acts a args S r => func_invoke_is u acts k a args S r⟩,
    ⟨table_alloc_is, table_type_is, table_read_is, table_write_is, table_size_is, table_grow_is⟩,
    ⟨fun room _ alone => mem_alloc_is room alone, mem_type_is, mem_read_is, mem_write_is, fun _ _ => mem_bytes_is, fun _ _ _ => mem_replace_is, mem_size_is, fun room => mem_grow_is room k.alone⟩,
    ⟨tag_alloc_is, tag_type_is, exn_alloc_is, exn_tag_is, exn_read_is, global_alloc_is, global_type_is, global_read_is, global_write_is⟩, values_are k⟩

end Wasm.Embedding
