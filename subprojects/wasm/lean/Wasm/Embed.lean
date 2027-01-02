import Wasm.Binary.Modules
import Wasm.Gen.SoundnessConfigurations
import Wasm.Text.Implicit

/-!
# The embedding interface

The operations of the document's appendix (`appendix/embedding.rst`), each under its name (spec 016 FR15). Where the text returns `error`, the
result is none. An operation that asks whether a derivation exists, or runs the machine, is a relation here: `R x y` says that `y` may be its answer. The decoder,
the parser, the validator and the machine are the functions for these, each with the theorem that it gives such an answer; the decoder's is here.
-/

namespace Wasm.Embed

/-- `exception ::= EXCEPTION exnaddr` and `error ::= ERROR`: how an operation can end otherwise than with its result. -/
inductive Failure where
  | exception (a : ExnAddr)
  | error
deriving DecidableEq

/-- The empty context, under which the types of an embedder are valid. -/
def empty : Context := ⟨[], [], [], [], [], [], [], [], [], [], none, [], [], []⟩

/-! ## Store -/

/-- "Return the empty store." -/
def store_init : Store := ⟨[], [], [], [], [], [], [], [], [], []⟩

/-! ## Modules -/

/-- "If there exists a derivation for the byte sequence `byte*` as a `Bmodule` according to the binary grammar for modules, yielding a module `m`, then return `m`. Else, return `ERROR`." With proposals on, the derivation is by the grammar that has their parts. -/
def module_decode (bytes : ByteArray) (f : Features := {}) : Option Module := (Binary.decode bytes {} f).toOption

/-- "If there exists a derivation for the source `char*` as a `Tmodule` according to the text grammar for modules, yielding a module `m`, then return `m`." -/
def module_parse (source : List Char) (m : Module) (f : Features := {}) : Prop := Text.IsText source m f

/-- "If `module` is valid, then return nothing. Else, return `ERROR`." With legacy instructions for exceptions, a module is only valid without what release 3.0 has for them. -/
def module_validate (m : Module) (f : Features := {}) : Prop := (∃ mt, Spec.Module_ok m mt) ∧ f.Allow m ∧ m.legacyBeside = none

/-- "Try instantiating `module` in `store` with external addresses `externaddr*` as imports": the new store, with the instance or `ERROR`. Instantiation that is not
defined, because the module is not valid or an import does not match, is an error in the same store. -/
inductive module_instantiate (H : Host) (P : Choices) (s : Store) (m : Module) (imports : List ExternAddr) : Store → Except Failure ModuleInst → Prop where
  | succeeds {c : Config} {s' : Store} {f : Frame} : Spec.instantiate H P s m imports c → Spec.Steps H P c ⟨⟨s', f⟩, []⟩ → module_instantiate H P s m imports s' (.ok f.MODULE)
  | fails {c : Config} {s' : Store} {f : Frame} {r : Result} : Spec.instantiate H P s m imports c → Spec.Steps H P c ⟨⟨s', f⟩, Spec.lift_result r⟩ → r ≠ .VALS [] →
      module_instantiate H P s m imports s' (.error .error)
  | undefined : (∀ c, ¬Spec.instantiate H P s m imports c) → module_instantiate H P s m imports s (.error .error)

/-- "Let `result_i` be the triple `(nm_i1, nm_i2, externtype_i)`", where the types are those with which the module is valid. -/
def module_imports (m : Module) (out : List (Name × Name × ExternType)) : Prop :=
  ∃ xts xts', Spec.Module_ok m ⟨xts, xts'⟩ ∧ out = (List.zip m.imports xts).map fun (i, xt) => (i.name, i.name_2, xt)

/-- "Let `result_i` be the pair `(nm_i, externtype'_i)`." -/
def module_exports (m : Module) (out : List (Name × ExternType)) : Prop :=
  ∃ xts xts', Spec.Module_ok m ⟨xts, xts'⟩ ∧ out = (List.zip m.exports xts').map fun (e, xt) => (e.name, xt)

/-- "If there exists an `exportinst_i` in `moduleinst.EXPORTS` such that name `exportinst_i.NAME` equals `name`, then: Return the external address `exportinst_i.ADDR`." -/
def instance_export (m : ModuleInst) (name : Name) : Option ExternAddr := (m.EXPORTS.find? fun e => e.NAME = name).map (·.ADDR)

/-! ## Functions -/

/-- "Let `funcaddr` be the result of allocating a host function in `store` with defined type `deftype`, host function code `hostfunc` and an empty module instance." -/
def func_alloc (s : Store) (dt : DefType) (code : HostFunc) : Store × FuncAddr := Spec.allocfunc s dt (.HOSTFUNC code.a) ⟨[], [], [], [], [], [], [], [], []⟩

/-- `S.FUNCS[a].TYPE` -/
def func_type (s : Store) (a : FuncAddr) : Option DefType := s.FUNCS[a]?.map (·.TYPE)

/-- "Try invoking the function `funcaddr` in `store` with values `val*` as arguments": the new store, with values, an exception or `ERROR`. Invocation that is not defined is an error,
too: "Invocation may fail with an error if the arguments do not fit the function type" (`exec/modules.rst`). -/
inductive func_invoke (H : Host) (P : Choices) (s : Store) (a : FuncAddr) (args : List Val) : Store → Except Failure (List Val) → Prop where
  | returns {c : Config} {s' : Store} {f : Frame} {vs : List Val} : Spec.invoke s a args c → Spec.Steps H P c ⟨⟨s', f⟩, vs.map Val.toInstr⟩ → func_invoke H P s a args s' (.ok vs)
  | throws {c : Config} {s' : Store} {f : Frame} {a' : ExnAddr} : Spec.invoke s a args c → Spec.Steps H P c ⟨⟨s', f⟩, [.REF_EXN_ADDR a', .THROW_REF]⟩ →
      func_invoke H P s a args s' (.error (.exception a'))
  | traps {c : Config} {s' : Store} {f : Frame} : Spec.invoke s a args c → Spec.Steps H P c ⟨⟨s', f⟩, [.TRAP]⟩ → func_invoke H P s a args s' (.error .error)
  | undefined : (∀ c, ¬Spec.invoke s a args c) → func_invoke H P s a args s (.error .error)

/-! ## Tables -/

def table_alloc (s : Store) (tt : TableType) (r : Ref) : Store × TableAddr := Spec.alloctable s tt r

/-- `S.TABLES[a].TYPE` -/
def table_type (s : Store) (a : TableAddr) : Option TableType := s.TABLES[a]?.map (·.TYPE)

/-- "If `i` is larger than or equal to the length of `ti.REFS`, then return `ERROR`. Else, return the reference value `ti.REFS[i]`." -/
def table_read (s : Store) (a : TableAddr) (i : U64) : Option Ref := do (← s.TABLES[a]?).REFS[i.toNat]?

/-- "If `i` is larger than or equal to the length of `ti.REFS`, then return `ERROR`. Replace `ti.REFS[i]` with the reference value." -/
def table_write (s : Store) (a : TableAddr) (i : U64) (r : Ref) : Option Store := do
  let ti ← s.TABLES[a]?
  if i.toNat < ti.REFS.length then some { s with TABLES := s.TABLES.set a { ti with REFS := ti.REFS.set i.toNat r } } else none

/-- "Return the length of `store.TABLES[tableaddr].REFS`." -/
def table_size (s : Store) (a : TableAddr) : Option U64 := do uN.mk? 64 (← s.TABLES[a]?).REFS.length

/-- "Try growing the table instance by `n` elements with initialization value `ref`." -/
def table_grow (s : Store) (a : TableAddr) (n : U64) (r : Ref) : Option Store := do
  let ti ← Spec.growtable (← s.TABLES[a]?) n.toNat r
  some { s with TABLES := s.TABLES.set a ti }

/-! ## Memories -/

def mem_alloc (s : Store) (mt : MemType) : Store × MemAddr := Spec.allocmem s mt

/-- `S.MEMS[a].TYPE` -/
def mem_type (s : Store) (a : MemAddr) : Option MemType := s.MEMS[a]?.map (·.TYPE)

/-- "If `i` is larger than or equal to the length of `mi.BYTES`, then return `ERROR`. Else, return the byte `mi.BYTES[i]`." -/
def mem_read (s : Store) (a : MemAddr) (i : U64) : Option Byte := do (← s.MEMS[a]?).BYTES[i.toNat]?

/-- "If `i` is larger than or equal to the length of `mi.BYTES`, then return `ERROR`. Replace `mi.BYTES[i]` with `byte`." -/
def mem_write (s : Store) (a : MemAddr) (i : U64) (b : Byte) : Option Store := do
  let mi ← s.MEMS[a]?
  if i.toNat < mi.BYTES.length then some { s with MEMS := s.MEMS.set a { mi with BYTES := mi.BYTES.set i.toNat b } } else none

/-- `n` bytes from `i` on at once. A buffer of JavaScript is the memory itself, so its owner reads and writes ranges (spec 016 FR15). -/
def mem_read_range (s : Store) (a : MemAddr) (i : U64) (n : Nat) : Option (List Byte) := do
  let mi ← s.MEMS[a]?
  if i.toNat + n ≤ mi.BYTES.length then some ((mi.BYTES.drop i.toNat).take n) else none

/-- Bytes from `i` on, in the place of as many that are there. -/
def mem_write_range (s : Store) (a : MemAddr) (i : U64) (bs : List Byte) : Option Store := do
  let mi ← s.MEMS[a]?
  if i.toNat + bs.length ≤ mi.BYTES.length then
    some { s with MEMS := s.MEMS.set a { mi with BYTES := mi.BYTES.take i.toNat ++ bs ++ mi.BYTES.drop (i.toNat + bs.length) } }
  else none

/-- "Return the length of `store.MEMS[memaddr].BYTES` divided by the page size." -/
def mem_size (s : Store) (a : MemAddr) : Option U64 := do uN.mk? 64 ((← s.MEMS[a]?).BYTES.length / (64 * Spec.Ki))

/-- "Try growing the memory instance by `n` pages." -/
def mem_grow (s : Store) (a : MemAddr) (n : U64) : Option Store := do
  let mi ← Spec.growmem (← s.MEMS[a]?) n.toNat
  some { s with MEMS := s.MEMS.set a mi }

/-! ## Tags and exceptions -/

def tag_alloc (s : Store) (jt : TagType) : Store × TagAddr := Spec.alloctag s jt

/-- `S.TAGS[a].TYPE` -/
def tag_type (s : Store) (a : TagAddr) : Option TagType := s.TAGS[a]?.map (·.TYPE)

/-- `(S ⊕ {EXNS exninst}, |S.EXNS|)` with `exninst = {TAG tagaddr, FIELDS val*}` -/
def exn_alloc (s : Store) (a : TagAddr) (vals : List Val) : Store × ExnAddr := ({ s with EXNS := s.EXNS ++ [⟨a, vals⟩] }, s.EXNS.length)

/-- "Return the tag address `exninst.TAG`." -/
def exn_tag (s : Store) (a : ExnAddr) : Option TagAddr := s.EXNS[a]?.map (·.TAG)

/-- "Return the values `exninst.FIELDS`." -/
def exn_read (s : Store) (a : ExnAddr) : Option (List Val) := s.EXNS[a]?.map (·.FIELDS)

/-! ## Globals -/

def global_alloc (s : Store) (gt : GlobalType) (v : Val) : Store × GlobalAddr := Spec.allocglobal s gt v

/-- `S.GLOBALS[a].TYPE` -/
def global_type (s : Store) (a : GlobalAddr) : Option GlobalType := s.GLOBALS[a]?.map (·.TYPE)

/-- "Return the value `gi.VALUE`." -/
def global_read (s : Store) (a : GlobalAddr) : Option Val := s.GLOBALS[a]?.map (·.VALUE)

/-- "If `mut` is empty, then return `ERROR`. Replace `gi.VALUE` with the value." -/
def global_write (s : Store) (a : GlobalAddr) (v : Val) : Option Store := do
  let gi ← s.GLOBALS[a]?
  if gi.TYPE.mut?.isSome then some { s with GLOBALS := s.GLOBALS.set a { gi with VALUE := v } } else none

/-! ## Values and matching -/

/-- "Return the reference type `t` with which `ref` is valid." By subsumption a reference has several, and this is each of them. -/
def ref_type (s : Store) (r : Ref) (t : RefType) : Prop := Spec.Ref_ok s r t

/-- "If `default_t` is not defined, then return `ERROR`. Else, return the value." -/
def val_default (t : ValType) : Option Val := (Spec.default_ t).join

/-- "If `valtype_1` matches `valtype_2`, then return `TRUE`." -/
def match_valtype (t_1 t_2 : ValType) : Prop := Spec.Valtype_sub empty t_1 t_2

/-- "If `externtype_1` matches `externtype_2`, then return `TRUE`." -/
def match_externtype (xt_1 xt_2 : ExternType) : Prop := Spec.Externtype_sub empty xt_1 xt_2

/-! ## What the operations promise -/

/-- spec 016 FR4, FR15: decoding gives a module exactly if there is a derivation with the proposals that are on, and an error else. -/
theorem module_decode_iff {bytes : ByteArray} {f : Features} {m : Module} : module_decode bytes f = some m ↔ Binary.Derives f bytes.data.toList m := by
  have := Binary.decode_within (a := bytes) (limits := {}) (f := f) (m := m)
  rw [and_iff_left (show Binary.Limits.Allow {} m from nofun)] at this
  rw [← this, module_decode]
  cases Binary.decode bytes {} f <;> simp [Except.toOption]

/-- spec 016 FR15: what is written into a memory is read there, and every other byte is as it was. -/
theorem mem_read_write {s s' : Store} {a a' : MemAddr} {i j : U64} {b : Byte} (h : mem_write s a i b = some s') :
    mem_read s' a' j = if a' = a ∧ j = i then some b else mem_read s a' j := by
  simp only [mem_write, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨mi, found, h⟩ := h
  obtain ⟨there, rfl⟩ := List.getElem?_eq_some_iff.mp found
  split at h
  · next inside =>
    cases h
    simp only [mem_read, List.getElem?_set]
    by_cases e : a = a'
    · subst e
      by_cases e' : j = i
      · subst e'; simp [there, inside]
      · have : i.toNat ≠ j.toNat := fun h => e' (BitVec.eq_of_toNat_eq h).symm
        simp [there, e', this]
    · simp [e, Ne.symm e]
  · cases h

/-- spec 016 FR15: writing asks for a place inside of the memory, and nothing else. -/
theorem mem_write_iff (s : Store) (a : MemAddr) (i : U64) (b : Byte) : (mem_write s a i b).isSome = (mem_read s a i).isSome := by
  unfold mem_write mem_read
  cases s.MEMS[a]? with
  | none => rfl
  | some mi => by_cases h : i.toNat < mi.BYTES.length <;> simp [h]

/-- spec 016 FR15: reading a range is reading each of its bytes. -/
theorem mem_read_range_each {s : Store} {a : MemAddr} {i j : U64} {n k : Nat} {bs : List Byte} (h : mem_read_range s a i n = some bs) (at_ : j.toNat = i.toNat + k)
    (inside : k < n) : bs.length = n ∧ mem_read s a j = bs[k]? := by
  simp only [mem_read_range, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨mi, found, h⟩ := h
  split at h
  · next room =>
    cases h
    refine ⟨by simp; omega, ?_⟩
    simp [mem_read, found, at_, inside, List.getElem?_drop]
  · cases h

/-- spec 016 FR15: writing a range is writing each of its bytes, and no other one of any memory. -/
theorem mem_write_range_each {s s' : Store} {a a' : MemAddr} {i j : U64} {bs : List Byte} (h : mem_write_range s a i bs = some s') :
    mem_read s' a' j = if a' = a ∧ i.toNat ≤ j.toNat ∧ j.toNat < i.toNat + bs.length then bs[j.toNat - i.toNat]? else mem_read s a' j := by
  simp only [mem_write_range, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨mi, found, h⟩ := h
  obtain ⟨there, rfl⟩ := List.getElem?_eq_some_iff.mp found
  split at h
  · next room =>
    cases h
    by_cases e : a' = a
    case neg => simp [mem_read, e, Ne.symm e]
    subst e
    have long : (s.MEMS[a'].BYTES.take i.toNat).length = i.toNat := by simp; omega
    simp only [mem_read, List.getElem?_set, there, ite_true, Option.bind_eq_bind, Option.bind_some, List.getElem?_eq_getElem]
    by_cases before : j.toNat < i.toNat
    · rw [ite_eq_right (by omega), List.append_assoc, List.getElem?_append_left (by omega), List.getElem?_take, ite_eq_left before]
    · by_cases after : j.toNat < i.toNat + bs.length
      · rw [ite_eq_left ⟨trivial, by omega, after⟩, List.append_assoc, List.getElem?_append_right (by omega), long, List.getElem?_append_left (by omega)]
      · rw [ite_eq_right (by omega), List.getElem?_append_right (by simp; omega), List.length_append, long, List.getElem?_drop]
        congr 1; omega
  · cases h

/-- spec 016 FR15: the same for tables. -/
theorem table_read_write {s s' : Store} {a a' : TableAddr} {i j : U64} {r : Ref} (h : table_write s a i r = some s') :
    table_read s' a' j = if a' = a ∧ j = i then some r else table_read s a' j := by
  simp only [table_write, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨ti, found, h⟩ := h
  obtain ⟨there, rfl⟩ := List.getElem?_eq_some_iff.mp found
  split at h
  · next inside =>
    cases h
    simp only [table_read, List.getElem?_set]
    by_cases e : a = a'
    · subst e
      by_cases e' : j = i
      · subst e'; simp [there, inside]
      · have : i.toNat ≠ j.toNat := fun h => e' (BitVec.eq_of_toNat_eq h).symm
        simp [there, e', this]
    · simp [e, Ne.symm e]
  · cases h

/-- spec 016 FR15: a global that is written gives that value, and only a mutable one can be written. -/
theorem global_read_write {s s' : Store} {a : GlobalAddr} {v : Val} (h : global_write s a v = some s') :
    global_read s' a = some v ∧ ∃ gt, global_type s a = some gt ∧ gt.mut?.isSome ∧ global_type s' a = some gt := by
  simp only [global_write, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨gi, found, h⟩ := h
  obtain ⟨there, rfl⟩ := List.getElem?_eq_some_iff.mp found
  split at h
  · next mut_ =>
    cases h
    refine ⟨by simp [global_read, there], _, by simp [global_type, there], mut_, by simp [global_type, there]⟩
  · cases h

/-- spec 016 FR15: what is allocated has the type and the contents that it was given, at an address that was not taken. -/
theorem allocated (s : Store) (dt : DefType) (hf : HostFunc) (gt : GlobalType) (v : Val) (jt : TagType) (ta : TagAddr) (vals : List Val) :
    (func_type (func_alloc s dt hf).1 (func_alloc s dt hf).2 = some dt ∧ func_type s (func_alloc s dt hf).2 = none) ∧
      (global_type (global_alloc s gt v).1 (global_alloc s gt v).2 = some gt ∧ global_read (global_alloc s gt v).1 (global_alloc s gt v).2 = some v) ∧
      tag_type (tag_alloc s jt).1 (tag_alloc s jt).2 = some jt ∧
      exn_tag (exn_alloc s ta vals).1 (exn_alloc s ta vals).2 = some ta ∧ exn_read (exn_alloc s ta vals).1 (exn_alloc s ta vals).2 = some vals := by
  simp [func_type, func_alloc, Spec.allocfunc, global_type, global_read, global_alloc, Spec.allocglobal, tag_type, tag_alloc, Spec.alloctag, exn_tag, exn_read, exn_alloc]

/-- spec 016 FR15: what is allocated has an address that nothing of its kind had. -/
theorem allocated_is_new (s : Store) (dt : DefType) (hf : HostFunc) (tt : TableType) (r : Ref) (mt : MemType) (jt : TagType) (ta : TagAddr) (vals : List Val) (gt : GlobalType) (v : Val) :
    func_type s (func_alloc s dt hf).2 = none ∧ table_type s (table_alloc s tt r).2 = none ∧ mem_type s (mem_alloc s mt).2 = none ∧ tag_type s (tag_alloc s jt).2 = none ∧
      exn_tag s (exn_alloc s ta vals).2 = none ∧ global_type s (global_alloc s gt v).2 = none := by
  obtain ⟨_, ⟨_, _⟩, _⟩ := tt
  obtain ⟨_, ⟨_, _⟩, share?⟩ := mt
  rcases share? with _ | ⟨⟨⟩⟩ <;>
  simp [func_type, func_alloc, Spec.allocfunc, table_type, table_alloc, Spec.alloctable, mem_type, mem_alloc, Spec.allocmem, tag_type, tag_alloc, Spec.alloctag, exn_tag, exn_alloc, global_type, global_alloc,
    Spec.allocglobal]

/-- spec 016 FR15: a new table and a new memory have the type that they were given. -/
theorem allocated_storage (s : Store) (tt : TableType) (r : Ref) (mt : MemType) :
    table_type (table_alloc s tt r).1 (table_alloc s tt r).2 = some tt ∧ mem_type (mem_alloc s mt).1 (mem_alloc s mt).2 = some mt := by
  constructor
  · obtain ⟨_, ⟨_, _⟩, _⟩ := tt; simp [table_type, table_alloc, Spec.alloctable]
  · obtain ⟨_, ⟨_, _⟩, share?⟩ := mt; rcases share? with _ | ⟨⟨⟩⟩ <;> simp [mem_type, mem_alloc, Spec.allocmem]

end Wasm.Embed
