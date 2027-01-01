import Wasm.Steps.Arrays

/-!
# Several steps of the rules for one of the machine

An operation on many places is one instruction that the rules take apart, place by place. What the machine does at once is where these steps come to (spec 016 FR16).
-/

namespace Wasm.Machine

open Steps Types

variable {H : Host} {P : Profile} {c : Config}

/-- What the machine answers where the rules only read, and give these instructions. -/
inductive Says (c : Config) (below : List Val) : Option (List Instr) → Option Next → Prop where
  | none_ : Says c below none none
  | trap (why : Trap) : Says c below (some [.TRAP]) (some (.done c.store (.trap why)))
  | go (rs : List Val) (is : List Instr) : Says c below (some (valueCode rs ++ is)) (some (.step (c.go (rs.reverse ++ below) is)))

theorem right_says {i : Instr} {answer : Option Next} {vs below : List Val} {o : Option (List Instr)} (e : c.frame.vals = vs.reverse ++ below)
    (only : ∀ ws' vs' z' o', c.frame.vals = vs'.reverse ++ ws' → Redex H P.choices c.state vs' i z' o' → ws' = below ∧ z' = c.state ∧ o = some o')
    (has : ∀ o', o = some o' → Redex H P.choices c.state vs i c.state o') (s : Says c below o answer) : Right H P.choices c i answer := by
  cases s with
  | none_ => exact right_none fun ws vs' z' o' e' r => by cases (only _ _ _ _ e' r).2.2
  | trap why =>
    exact right_trap e (has _ rfl) (fun ws' vs' z' o' e' r => by obtain ⟨_, rfl, h⟩ := only _ _ _ _ e' r; exact ⟨rfl, (Option.some.inj h).symm⟩) rfl
  | go rs is =>
    refine ⟨fun ws' vs' z' o' e' r => ?_, fun _ _ _ => ⟨below, vs, _, _, e, has _ rfl⟩, fun cs h => by cases h⟩
    obtain ⟨rfl, rfl, h⟩ := only _ _ _ _ e' r
    cases h
    exact ⟨_, rfl, same_go rfl rfl⟩

/-! ## The machine's configurations on the way -/

/-- With other values and other instructions in the function that runs. -/
def Config.with_ (c : Config) (vs : List Val) (is : List Instr) : Config := { c with frame := { c.frame with vals := vs, code := is } }

/-- A value that stands in the code is on the stack already: nothing has to happen. -/
theorem value_next (vs : List Val) (v : Val) (is : List Instr) : (c.with_ vs (v.toInstr :: is)).spec = (c.with_ (v :: vs) is).spec := by
  simp [Config.spec, Config.at_, Config.with_, Frame.here, Frame.spec, Wasm.Machine.Frame.spec]

theorem instr_next (vs : List Val) (i : Instr) (is : List Instr) : (c.with_ vs (i :: is)).spec = (c.with_ vs is).taking i := rfl

theorem spec_eq {c d : Config} (s : c.state = d.state) (v : c.frame.vals = d.frame.vals) (co : c.frame.code = d.frame.code) (ar : c.frame.arity = d.frame.arity) (bl : c.frame.blocks = d.frame.blocks) (ca : c.callers = d.callers) : c.spec = d.spec := by
  have a : c.store.spec = d.store.spec := congrArg State.store s
  have b : c.frame.spec = d.frame.spec := congrArg State.frame s
  simp [Config.spec, Config.at_, Frame.here, a, b, v, co, ar, bl, ca]

/-- A step of the machine for an instruction that comes next, and the rest of the way. -/
theorem Right.on {P : Choices} {i : Instr} {answer : Option Next} {c' : Config} (r : Right H P c i answer) (p : Plain i) (e : answer = some (.step c')) {D : Wasm.Config} (h : Must H P c'.spec D) : Must H P (c.taking i) D := by
  subst e; exact ((r.does p).trans h).must

/-- An operation that is done at once: the instruction is gone, and the code behind it is as it was. -/
theorem does_all {P : Choices} {i : Instr} {c' : Config} (none_ : value? i = none) (h : Must H P (c.taking i) c'.spec) (rest : c'.frame.code = c.frame.code ∧ c'.frame.arity = c.frame.arity ∧ c'.frame.blocks = c.frame.blocks ∧ c'.callers = c.callers) : Does H P (c.taking i) (some (.step c')) := by
  refine h.gets ?_
  obtain ⟨co, ar, bl, ca⟩ := rest
  unfold Config.taking Config.spec Config.at_ Frame.here
  rw [co, ar, bl, ca]
  exact taken_ne none_

/-! ## A part of a list -/

/-- A list with `new` at the places from `i` on. -/
def splice {α : Type} (old : List α) (i : Nat) (new : List α) : List α := old.take i ++ new ++ old.drop (i + new.length)

theorem splice_nil {α : Type} (old : List α) (i : Nat) : splice old i [] = old := by simp [splice]

theorem length_splice {α : Type} {old new : List α} {i : Nat} (h : i + new.length ≤ old.length) : (splice old i new).length = old.length := by
  simp only [splice, List.length_append, List.length_take, List.length_drop]; omega

theorem getElem?_splice {α : Type} {old new : List α} {i : Nat} (h : i + new.length ≤ old.length) (j : Nat) : (splice old i new)[j]? = if i ≤ j ∧ j < i + new.length then new[j - i]? else old[j]? := by
  unfold splice
  have l : (old.take i).length = i := by rw [List.length_take]; omega
  by_cases a : j < i
  · rw [List.append_assoc, List.getElem?_append_left (by omega), List.getElem?_take, ite_eq_left a, ite_eq_right (by omega)]
  · by_cases b : j < i + new.length
    · rw [List.append_assoc, List.getElem?_append_right (by omega), l, List.getElem?_append_left (by omega), ite_eq_left ⟨by omega, b⟩]
    · rw [List.getElem?_append_right (by rw [List.length_append]; omega), List.length_append, l, List.getElem?_drop, ite_eq_right (by omega)]
      congr 1; omega

/-- One more at the end of the part. -/
theorem set_splice {α : Type} {old new : List α} {i : Nat} {a : α} (h : i + new.length < old.length) : (splice old i new).set (i + new.length) a = splice old i (new ++ [a]) := by
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_set, getElem?_splice (Nat.le_of_lt h), getElem?_splice (new := new ++ [a]) (by rw [List.length_append]; exact h), length_splice (Nat.le_of_lt h)]
  simp only [List.length_append, List.length_singleton]
  by_cases e : i + new.length = j
  · subst e
    rw [ite_eq_left rfl, ite_eq_left h, ite_eq_left ⟨by omega, by omega⟩, Nat.add_sub_cancel_left, List.getElem?_append_right (by omega), Nat.sub_self]; rfl
  · rw [ite_eq_right e]
    by_cases b : i ≤ j ∧ j < i + new.length
    · rw [ite_eq_left b, ite_eq_left ⟨b.1, by omega⟩, List.getElem?_append_left (by omega)]
    · rw [ite_eq_right b, ite_eq_right (by omega)]

/-- One more in front of the part. -/
theorem set_splice_front {α : Type} {old new : List α} {i : Nat} {a : α} (h : i + 1 + new.length ≤ old.length) : (splice old (i + 1) new).set i a = splice old i (a :: new) := by
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_set, getElem?_splice h, getElem?_splice (new := a :: new) (by rw [List.length_cons]; omega), length_splice h]
  simp only [List.length_cons]
  by_cases e : i = j
  · subst e
    rw [ite_eq_left rfl, ite_eq_left (by omega), ite_eq_left ⟨by omega, by omega⟩, Nat.sub_self]; rfl
  · rw [ite_eq_right e]
    by_cases b : i + 1 ≤ j ∧ j < i + 1 + new.length
    · rw [ite_eq_left b, ite_eq_left ⟨by omega, by omega⟩, show j - i = (j - (i + 1)) + 1 by omega, List.getElem?_cons_succ]
    · rw [ite_eq_right b, ite_eq_right (by omega)]

/-- What the machine writes: each of these at its place. -/
theorem putEach_eq {α : Type} {into part : Array α} {i : Nat} (h : i + part.size ≤ into.size) : (putEach into i part).toList = splice into.toList i part.toList := by
  have go : ∀ (part new : List α) (into' : Array α), into'.toList = splice into.toList i new → i + new.length + part.length ≤ into.size →
      (part.foldl (fun (p : Array α × Nat) a => (p.1.set! p.2 a, p.2 + 1)) (into', i + new.length)).1.toList = splice into.toList i (new ++ part) := by
    intro part
    induction part with
    | nil => intro new into' e _; simpa using e
    | cons a part ih =>
      intro new into' e fits
      rw [List.length_cons] at fits
      rw [List.foldl_cons]
      have := ih (new ++ [a]) (into'.set! (i + new.length) a) (by
        rw [Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds, e, set_splice (by have := into.length_toList; omega)]) (by rw [List.length_append, List.length_singleton]; omega)
      rw [List.length_append, List.length_singleton, ← Nat.add_assoc] at this
      simpa using this
  have := go part.toList [] into (splice_nil _ _).symm (by simpa using h)
  unfold putEach
  rw [← Array.foldl_toList]
  simpa using this

/-- Another part behind this one. -/
theorem splice_splice {α : Type} (old one new : List α) {i : Nat} (h : i + one.length + new.length ≤ old.length) : splice (splice old i one) (i + one.length) new = splice old i (one ++ new) := by
  have h₁ : i + one.length ≤ old.length := by omega
  apply List.ext_getElem?
  intro j
  rw [getElem?_splice (by rw [length_splice h₁]; exact h), getElem?_splice h₁, getElem?_splice (new := one ++ new) (by rw [List.length_append]; omega), List.length_append]
  by_cases a : i ≤ j ∧ j < i + one.length
  · rw [ite_eq_right (by omega), ite_eq_left a, ite_eq_left (by omega), List.getElem?_append_left (by omega)]
  · by_cases b : i + one.length ≤ j ∧ j < i + one.length + new.length
    · rw [ite_eq_left b, ite_eq_left (by omega), List.getElem?_append_right (by omega)]; congr 1; omega
    · rw [ite_eq_right b, ite_eq_right a, ite_eq_right (by omega)]

/-- Another part in front of this one. -/
theorem splice_before {α : Type} (old one new : List α) {i : Nat} (h : i + new.length + one.length ≤ old.length) : splice (splice old (i + new.length) one) i new = splice old i (new ++ one) := by
  have l : (old.take (i + new.length)).length = i + new.length := by rw [List.length_take]; omega
  unfold splice
  rw [List.append_assoc (old.take _), List.take_append_of_le_length (by omega), List.take_take, show min i (i + new.length) = i by omega, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, l, Nat.sub_self, List.drop_zero,
    List.length_append, ← List.append_assoc, ← List.append_assoc, Nat.add_assoc]

/-- A part that another one does not touch. -/
theorem part_splice {α : Type} {old one : List α} {i j n : Nat} (h : i + one.length ≤ old.length) (apart : i + one.length ≤ j ∨ j + n ≤ i) : ((splice old i one).drop j).take n = (old.drop j).take n := by
  apply List.ext_getElem?
  intro k
  rw [List.getElem?_take, List.getElem?_take]
  by_cases less : k < n
  · rw [ite_eq_left less, ite_eq_left less, List.getElem?_drop, List.getElem?_drop, getElem?_splice h, ite_eq_right (by omega)]
  · rw [ite_eq_right less, ite_eq_right less]

theorem part_cons {α : Type} {l : List α} {j n : Nat} {a : α} (h : l[j]? = some a) : (l.drop j).take (n + 1) = a :: (l.drop (j + 1)).take n := by
  obtain ⟨less, rfl⟩ := List.getElem?_eq_some_iff.mp h
  rw [List.drop_eq_getElem_cons less, List.take_succ_cons]

theorem part_snoc {α : Type} {l : List α} {j n : Nat} {a : α} (h : l[j + n]? = some a) : (l.drop j).take (n + 1) = (l.drop j).take n ++ [a] := by
  rw [List.take_add_one, List.getElem?_drop, h]; rfl

/-! ## Bytes -/

theorem bytes_put (b : ByteArray) (i v : Nat) (h : i < b.size) : bytesIn (putNat b i 1 v) = splice (bytesIn b) i [UInt8.ofNat v] := by
  rw [bytes_putNat (by omega)]; simp [splice, spelled]

theorem bytes_copySlice (part b : ByteArray) {i n : Nat} (h : part.size = n) : bytesIn (part.copySlice 0 b i n) = splice (bytesIn b) i (bytesIn part) := by
  subst h
  have size : part.data.size = part.size := rfl
  show (b.data.extract 0 i ++ part.data.extract 0 (0 + part.size) ++ b.data.extract (i + min part.size (part.data.size - 0)) b.data.size).toList = _
  rw [size, Nat.sub_zero, Nat.min_self, Nat.zero_add, ← size, Array.extract_size]
  simp only [splice, bytesIn, Array.toList_append, Array.toList_extract, List.extract_eq_take_drop, List.drop_zero, Nat.sub_zero, Array.length_toList, size]
  congr 1
  rw [List.take_of_length_le (by rw [List.length_drop, Array.length_toList]; exact Nat.le_refl _)]

theorem bytes_fold (b : ByteArray) (i : Nat) (v : Byte) : ∀ n, i + n ≤ b.size → bytesIn (n.fold (init := b) fun k _ bytes => putByte bytes (i + k) v) = splice (bytesIn b) i (List.replicate n v)
  | 0, _ => by simp [splice_nil]
  | n + 1, h => by
    have ih := bytes_fold b i v n (by omega)
    have size : (n.fold (init := b) fun k _ bytes => putByte bytes (i + k) v).size = b.size := by
      rw [← length_bytesIn, ih, length_splice (by rw [List.length_replicate, length_bytesIn]; omega), length_bytesIn]
    have one {b' : ByteArray} {k : Nat} (less : k < b'.size) : bytesIn (putByte b' k v) = splice (bytesIn b') k [v] := by rw [bytes_putByte less]; simp [splice]
    rw [Nat.fold_succ, one (by rw [size]; omega), ih]
    have := splice_splice (bytesIn b) (List.replicate n v) [v] (i := i) (by rw [List.length_replicate, length_bytesIn, List.length_singleton]; omega)
    rw [List.length_replicate] at this
    rw [this, List.replicate_succ']

end Wasm.Machine
