import Wasm.Validation.Contexts

/-!
# Sequences of instructions

What has to be shown of each instruction (`Complete`, `Sound`), and that it then holds for sequences of them. The rules for sequences can split one anywhere, put types below and take a larger type; the algorithm goes
from one instruction to the next. An instruction can set locals, which the ones behind it may read (spec 016 FR16).
-/

namespace Wasm.Validation

open Types

variable {cs : List DefType}

/-! ## Instructions as a module has them -/

/-- A block's type as a module has it. -/
def BlockWritten : BlockType → Prop
  | .RESULT t? => ∀ t ∈ t?, t.Every WrittenHeap
  | .IDX _ => True

mutual
/-- An instruction as a module has it: its heap types are abstract or indices, and none is `BOT`; its type uses are indices. Addresses, and the instructions that only a run has, are in no module. -/
def Written : Instr → Prop
  | .BLOCK bt is | .LOOP bt is | .TRY_TABLE bt _ is | .TRY_DELEGATE bt is _ => BlockWritten bt ∧ AllWritten is
  | .IF_ELSE bt is is' => BlockWritten bt ∧ AllWritten is ∧ AllWritten is'
  | .TRY bt is cs => BlockWritten bt ∧ AllWritten is ∧ ClausesWritten cs
  | .SELECT (some ts) => ∀ t ∈ ts, t.Every WrittenHeap
  | .BR_ON_CAST _ a b | .BR_ON_CAST_FAIL _ a b => WrittenHeap a.heaptype ∧ WrittenHeap b.heaptype
  | .CALL_REF tu | .RETURN_CALL_REF tu | .CALL_INDIRECT _ tu | .RETURN_CALL_INDIRECT _ tu => ∃ x, tu = .IDX x
  | .REF_NULL ht => WrittenHeap ht
  | .REF_TEST rt | .REF_CAST rt => WrittenHeap rt.heaptype
  | .REF_I31_NUM _ | .REF_NULL_ADDR | .REF_STRUCT_ADDR _ | .REF_ARRAY_ADDR _ | .REF_FUNC_ADDR _ | .REF_EXN_ADDR _ | .REF_HOST_ADDR _ | .REF_EXTERN _ => False
  | .LABEL .. | .FRAME .. | .HANDLER .. | .LEGACY .. | .DELEGATE .. | .CAUGHT .. | .DELEGATING _ | .WAITX .. | .PERFORM _ | .HOSTE _ | .TRAP => False
  | _ => True
termination_by structural i => i
def AllWritten : List Instr → Prop
  | [] => True
  | i :: is => Written i ∧ AllWritten is
termination_by structural is => is
def ClausesWritten : List Clause → Prop
  | [] => True
  | c :: cs => ClauseWritten c ∧ ClausesWritten cs
termination_by structural cs => cs
def ClauseWritten : Clause → Prop
  | .CATCH _ is | .CATCH_ALL is => AllWritten is
termination_by structural c => c
end

theorem allWritten_iff : {is : List Instr} → AllWritten is ↔ ∀ i ∈ is, Written i
  | [] => by simp [AllWritten]
  | i :: is => by simp [AllWritten, allWritten_iff (is := is)]

/-! ## Locals that are set -/

/-- The locals when these have got a value. -/
def mark (xs : List LocalIdx) (ls : List LocalType) : List LocalType := ls.mapIdx fun i lt => if i ∈ xs.map (·.toNat) then ⟨.SET, lt.valtype⟩ else lt

/-- The context behind an instruction that sets these locals. -/
abbrev after (C : Wasm.Context) (xs : List LocalIdx) : Wasm.Context := { C with LOCALS := mark xs C.LOCALS }

theorem mark_get (xs : List LocalIdx) (ls : List LocalType) (i : Nat) : (mark xs ls)[i]? = ls[i]?.map fun lt => if i ∈ xs.map (·.toNat) then ⟨.SET, lt.valtype⟩ else lt := by simp [mark]

theorem mark_length (xs : List LocalIdx) (ls : List LocalType) : (mark xs ls).length = ls.length := by simp [mark]

theorem mark_nil (ls : List LocalType) : mark [] ls = ls := by apply List.ext_getElem?; intro i; rw [mark_get]; cases ls[i]? <;> simp

theorem mark_append (xs ys : List LocalIdx) (ls : List LocalType) : mark (xs ++ ys) ls = mark ys (mark xs ls) := by
  apply List.ext_getElem?
  intro i
  simp only [mark_get, Option.map_map]
  cases ls[i]? with
  | none => rfl
  | some lt =>
    simp only [Option.map_some, Function.comp, List.map_append, List.mem_append]
    by_cases a : i ∈ xs.map (·.toNat) <;> by_cases b : i ∈ ys.map (·.toNat) <;> simp [a, b]

theorem mark_types (xs : List LocalIdx) (ls : List LocalType) : (mark xs ls).map (·.valtype) = ls.map (·.valtype) := by
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_map, mark_get, Option.map_map]
  congr 1
  funext lt
  simp only [Function.comp]
  split <;> rfl

theorem after_nil (C : Wasm.Context) : after C [] = C := by simp only [after, mark_nil]

theorem after_after (C : Wasm.Context) (xs ys : List LocalIdx) : after (after C xs) ys = after C (xs ++ ys) := by simp only [after, mark_append]

theorem after_same (C : Wasm.Context) (xs : List LocalIdx) : SameTypes (after C xs) C := ⟨rfl, rfl⟩

theorem Stands.after {C : Wasm.Context} {K : Context} (s : Stands C cs K) (xs : List LocalIdx) : Stands (after C xs) cs K := s.locals_ (mark_types xs C.LOCALS)

/-- `with_locals` of the rule for sequences, when every local is there. -/
theorem with_locals_mark : (xs : List LocalIdx) → (C : Wasm.Context) → (ts : List ValType) → xs.length = ts.length → (∀ x t, (x, t) ∈ xs.zip ts → (C.LOCALS[x.toNat]?).map (·.valtype) = some t) →
    Spec.with_locals C xs (ts.map fun t => .mk .SET t) = some (Validation.after C xs)
  | [], C, [], _, _ => by rw [after_nil]; rfl
  | [], _, _ :: _, l, _ => by cases l
  | _ :: _, _, [], l, _ => by cases l
  | x :: xs, C, t :: ts, l, h => by
    have here := h x t (by simp)
    obtain ⟨lt, e, rfl⟩ := Option.map_eq_some_iff.mp here
    have bound := (List.getElem?_eq_some_iff.mp e).1
    have set : C.LOCALS.set x.toNat ⟨.SET, lt.valtype⟩ = mark [x] C.LOCALS := by
      apply List.ext_getElem?
      intro i
      rw [List.getElem?_set, mark_get]
      by_cases j : x.toNat = i
      · subst j; rw [e]; simp [bound]
      · rw [ite_eq_right j]
        cases C.LOCALS[i]? with
        | none => rfl
        | some lt' => have j' : ¬i = x.toNat := fun h => j h.symm; simp [j']
    show (if x.toNat < C.LOCALS.length then Spec.with_locals { C with LOCALS := C.LOCALS.set x.toNat ⟨.SET, lt.valtype⟩ } xs (ts.map fun t => .mk .SET t) else none) = _
    rw [ite_eq_left bound, set, show x :: xs = [x] ++ xs from rfl, ← after_after]
    refine with_locals_mark xs (Validation.after C [x]) ts (by simpa using l) fun y u m => ?_
    rw [show (Validation.after C [x]).LOCALS[y.toNat]? = _ from mark_get _ _ _, Option.map_map]
    have := h y u (by simp [m])
    rw [← this]
    congr 1
    funext lt'
    simp only [Function.comp]
    split <;> rfl

/-- The stack has every value that the rules say is there, for completeness. -/
def Sets (C : Wasm.Context) (st : Stack) : Prop := st.inits.size = C.LOCALS.length ∧ ∀ (x : Nat) (t : ValType), C.LOCALS[x]? = some ⟨.SET, t⟩ → st.inits[x]? = some true

/-- And it has no others, for soundness. -/
def Only (C : Wasm.Context) (st : Stack) : Prop := ∀ x : Nat, st.inits[x]? = some true → ∃ t, C.LOCALS[x]? = some ⟨.SET, t⟩

/-! ## What is shown of each instruction -/

/-- What the rules derive of an instruction the algorithm accepts, whatever is below on the stack. -/
def Complete (cs : List DefType) (i : Instr) : Prop := ∀ {C : Wasm.Context} {K : Context}, Stands C cs K → Written i → ∀ {st : Stack}, st.Closed C cs → Sets C st → ∀ {pre ts us : List ValType} {xs : List LocalIdx},
  Spec.Instr_ok C i ⟨ts, xs, us⟩ → Has C st (pre ++ ts) → OkAll C us ∧ ∃ st₁, instr K i st = .ok st₁ ∧ st₁.Closed C cs ∧ Has C st₁ (pre ++ us) ∧ Sets (after C xs) st₁

/-- And what it accepts has a derivation, for every result that is on the stack then. -/
def Sound (cs : List DefType) (i : Instr) : Prop := ∀ {C : Wasm.Context} {K : Context}, Stands C cs K → Written i → ∀ {st st₁ : Stack}, st.Closed C cs → Only C st → instr K i st = .ok st₁ →
  st₁.Closed C cs ∧ ∃ xs, (∀ x ∈ xs, x.toNat < C.LOCALS.length) ∧ Only (after C xs) st₁ ∧ ∀ out, Gives C st₁ out → ∃ in_, Gives C st in_ ∧ Spec.Instrs_ok C [i] ⟨in_, xs, out⟩

/-! ## Derived rules for sequences -/

section
variable {C : Wasm.Context}

theorem instrtype_ok {ts us : List ValType} {xs : List LocalIdx} (ht : OkAll C ts) (hu : OkAll C us) (hx : ∀ x ∈ xs, x.toNat < C.LOCALS.length) : Spec.Instrtype_ok C ⟨ts, xs, us⟩ := by
  refine .mk (lcts := xs.map fun x => (C.LOCALS[x.toNat]?).getD ⟨.SET, .I32⟩) (okAll_iff.mpr ht) (okAll_iff.mpr hu) (by simp) fun lct x m => ?_
  rw [show xs.map (fun x => (C.LOCALS[x.toNat]?).getD ⟨.SET, .I32⟩) = xs.map (fun x => (C.LOCALS[x.toNat]?).getD ⟨.SET, .I32⟩) from rfl] at m
  obtain ⟨i, e⟩ := List.getElem?_of_mem m
  rw [List.getElem?_zip_eq_some, List.getElem?_map] at e
  obtain ⟨e₁, e₂⟩ := e
  rw [e₂] at e₁
  obtain ⟨lt, here⟩ : ∃ lt, C.LOCALS[x.toNat]? = some lt := ⟨_, List.getElem?_eq_getElem (hx x (List.mem_of_getElem? e₂))⟩
  simp only [Option.map_some, here, Option.getD_some, Option.some.injEq] at e₁
  rw [here, e₁]

/-- Larger results and smaller operands. -/
theorem instrs_sub {is : List Instr} {ts us ts' us' : List ValType} {xs : List LocalIdx} (h : Spec.Instrs_ok C is ⟨ts, xs, us⟩) (hx : ∀ x ∈ xs, x.toNat < C.LOCALS.length) (ht : OkAll C ts') (hu : OkAll C us')
    (s : Spec.Resulttype_sub C ts' ts) (s' : Spec.Resulttype_sub C us us') : Spec.Instrs_ok C is ⟨ts', xs, us'⟩ := by
  refine .sub h (.mk (xs := Spec.setminus_ xs xs) (ts := (Spec.setminus_ xs xs).map fun _ => .BOT) s s' rfl (by simp) ?_) (instrtype_ok ht hu hx)
  have none_ : ∀ (ys zs : List LocalIdx), (∀ y ∈ ys, y ∈ zs) → Spec.setminus_ ys zs = [] := by
    have one : ∀ (y : LocalIdx) (zs : List LocalIdx), y ∈ zs → Spec.setminus1_ y zs = [] := by
      intro y zs
      induction zs with
      | nil => intro m; cases m
      | cons z zs ih =>
        intro m
        unfold Spec.setminus1_
        split
        · rfl
        · rename_i n; exact ih ((List.mem_cons.mp m).resolve_left n)
    intro ys zs
    induction ys with
    | nil => intro _; rfl
    | cons y ys ih => intro h; unfold Spec.setminus_; rw [one y zs (h y (by simp)), ih fun z m => h z (by simp [m])]; rfl
  rw [none_ xs xs fun _ m => m]
  intro t x m; simp at m

/-- An instruction behind others: the locals that they set are there. -/
theorem instrs_seq {is is' : List Instr} {ts us vs : List ValType} {xs ys : List LocalIdx} (h : Spec.Instrs_ok C is ⟨ts, xs, us⟩) (hx : ∀ x ∈ xs, x.toNat < C.LOCALS.length)
    (h' : Spec.Instrs_ok (after C xs) is' ⟨us, ys, vs⟩) : Spec.Instrs_ok C (is ++ is') ⟨ts, xs ++ ys, vs⟩ := by
  have at_ (x : LocalIdx) (m : x ∈ xs) : ∃ lt, C.LOCALS[x.toNat]? = some lt := ⟨_, List.getElem?_eq_getElem (hx x m)⟩
  refine .seq (inits := xs.map fun x => ((C.LOCALS[x.toNat]?).getD ⟨.SET, .I32⟩).init) (ts := xs.map fun x => ((C.LOCALS[x.toNat]?).getD ⟨.SET, .I32⟩).valtype) h (by simp) (by simp) (fun i t x m => ?_)
    (with_locals_mark xs C _ (by simp) fun x t m => ?_) h'
  · obtain ⟨k, e⟩ := List.getElem?_of_mem m
    rw [List.getElem?_zip_eq_some, List.getElem?_zip_eq_some, List.getElem?_map, List.getElem?_map] at e
    obtain ⟨e₁, e₂, e₃⟩ := e
    obtain ⟨lt, here⟩ := at_ x (List.mem_of_getElem? e₃)
    simp only [e₃, Option.map_some, here, Option.getD_some, Option.some.injEq] at e₁ e₂
    rw [here, ← e₁, ← e₂]
  · obtain ⟨k, e⟩ := List.getElem?_of_mem m
    rw [List.getElem?_zip_eq_some, List.getElem?_map] at e
    obtain ⟨e₁, e₂⟩ := e
    obtain ⟨lt, here⟩ := at_ x (List.mem_of_getElem? e₁)
    simp only [e₁, Option.map_some, here, Option.getD_some, Option.some.injEq] at e₂ ⊢
    exact e₂

/-- One instruction, with types below and other types around. -/
theorem instr_framed {i : Instr} {pre ts us ts' us' : List ValType} {xs : List LocalIdx} (h : Spec.Instr_ok C i ⟨ts, xs, us⟩) (hx : ∀ x ∈ xs, x.toNat < C.LOCALS.length) (okp : OkAll C pre)
    (ht : OkAll C ts') (hu : OkAll C us') (s : Spec.Resulttype_sub C ts' ts) (s' : Spec.Resulttype_sub C us us') : Spec.Instrs_ok C [i] ⟨pre ++ ts', xs, pre ++ us'⟩ :=
  .frame (instrs_sub (.instr h) hx ht hu s s') (okAll_iff.mpr okp)

end

/-! ## Sequences -/

theorem instrs_append (K : Context) : (is is' : List Instr) → (st : Stack) → instrs K (is ++ is') st = (instrs K is st).bind (instrs K is')
  | [], _, _ => rfl
  | i :: is, is', st => by
    show (instr K i st).bind (fun st => instrs K (is ++ is') st) = ((instr K i st).bind fun st => instrs K is st).bind (instrs K is')
    cases instr K i st with
    | error _ => rfl
    | ok st₁ => exact instrs_append K is is' st₁

theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β} : x.bind f = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by cases x <;> simp [Except.bind]

theorem mem_setminus {y : LocalIdx} : {ys zs : List LocalIdx} → y ∈ ys → y ∉ zs → y ∈ Spec.setminus_ ys zs := by
  have one : ∀ (y : LocalIdx) (zs : List LocalIdx), y ∉ zs → Spec.setminus1_ y zs = [y] := by
    intro y zs
    induction zs with
    | nil => intro _; rfl
    | cons z zs ih =>
      intro n
      unfold Spec.setminus1_
      split
      · rename_i e; exact absurd (e ▸ List.mem_cons_self) n
      · exact ih fun m => n (List.mem_cons_of_mem _ m)
  intro ys zs m n
  induction ys with
  | nil => cases m
  | cons x ys ih =>
    unfold Spec.setminus_
    rcases List.mem_cons.mp m with rfl | m
    · rw [one y zs n]; simp
    · exact List.mem_append_right _ (ih m)

/-- A stack has the values for every set of locals that has less of them. -/
theorem Sets.less {C C' : Wasm.Context} {st : Stack} (h : Sets C st) (len : C'.LOCALS.length = C.LOCALS.length) (less : ∀ (x : Nat) (t : ValType), C'.LOCALS[x]? = some ⟨.SET, t⟩ → C.LOCALS[x]? = some ⟨.SET, t⟩) : Sets C' st :=
  ⟨by rw [h.1, len], fun x t e => h.2 x t (less x t e)⟩

/-- spec 016 FR16: where the algorithm accepts what the rules derive of each instruction, it does so for a sequence of them. -/
theorem instrs_complete {is : List Instr} (each : ∀ i ∈ is, Complete cs i) {C : Wasm.Context} {it : InstrType} (h : Spec.Instrs_ok C is it) :
    ∀ {K : Context}, Stands C cs K → (∀ i ∈ is, Written i) → ∀ {st : Stack}, st.Closed C cs → Sets C st → ∀ {pre : List ValType}, Has C st (pre ++ it.resulttype) →
      OkAll C it.resulttype_2 ∧ ∃ st₁, instrs K is st = .ok st₁ ∧ st₁.Closed C cs ∧ Has C st₁ (pre ++ it.resulttype_2) ∧ Sets (after C it.localidxs) st₁ := by
  revert each
  apply Spec.Instrs_ok.rec (motive_1 := fun _ _ _ _ => True) (motive_3 := fun _ _ _ _ => True)
    (motive_2 := fun C is it _ => (∀ i ∈ is, Complete cs i) → ∀ {K : Context}, Stands C cs K → (∀ i ∈ is, Written i) → ∀ {st : Stack}, st.Closed C cs → Sets C st → ∀ {pre : List ValType}, Has C st (pre ++ it.resulttype) →
      OkAll C it.resulttype_2 ∧ ∃ st₁, instrs K is st = .ok st₁ ∧ st₁.Closed C cs ∧ Has C st₁ (pre ++ it.resulttype_2) ∧ Sets (after C it.localidxs) st₁) (t := h)
  case empty => intro C _ K s _ st c n pre has; exact ⟨okAll_nil, st, rfl, c, has, by rw [after_nil]; exact n⟩
  case instr =>
    intro C i ts xs us h _ each K s w st c n pre has
    obtain ⟨ok, st₁, e, rest⟩ := each i (by simp) s (w i (by simp)) c n h has
    exact ⟨ok, st₁, by show (instr K i st).bind (instrs K []) = _; rw [e]; rfl, rest⟩
  case seq =>
    intro C is is' ts xs ys vs us inits ls C₁ _ len len' at_ with_ _ ih ih' each K s w st c n pre has
    obtain ⟨_, st₁, e, c₁, has₁, n₁⟩ := ih (fun i m => each i (by simp [m])) s (fun i m => w i (by simp [m])) c n has
    have e₁ : C₁ = after C xs := by
      refine Option.some.inj (with_.symm.trans (with_locals_mark xs C ls (len'.symm.trans len) fun x t m => ?_))
      obtain ⟨k, e⟩ := List.getElem?_of_mem m
      rw [List.getElem?_zip_eq_some] at e
      have b : k < inits.length := by rw [len]; exact (List.getElem?_eq_some_iff.mp e.2).1
      have := at_ inits[k] t x (List.mem_of_getElem? (i := k) (by rw [List.getElem?_zip_eq_some, List.getElem?_zip_eq_some]; exact ⟨List.getElem?_eq_getElem b, e.2, e.1⟩))
      rw [this]; rfl
    subst e₁
    have same := after_same C xs
    obtain ⟨ok, st₂, e', c₂, has₂, n₂⟩ := ih' (fun i m => each i (by simp [m])) (s.after xs) (fun i m => w i (by simp [m])) (c₁.congr same) n₁ (has₁.congr same)
    exact ⟨okAll_congr same.back ok, st₂, by rw [instrs_append, e]; exact e', c₂.congr same.back, has₂.congr same.back, by rw [← after_after]; exact n₂⟩
  case sub =>
    intro C is it' it _ sub ok ih each K s w st c n pre has
    cases sub with
    | @mk ts xs us ts' ys us' zs ls a b ez len at_ =>
      cases ok with
      | mk okt oku _ _ =>
        obtain ⟨oks, st₁, e, c₁, has₁, n₁⟩ := ih each s w c n (has.sub (okAll_iff.mp okt) a)
        refine ⟨okAll_iff.mp oku, st₁, e, c₁, has₁.sub oks b, n₁.less (by simp [mark_length]) fun x t e => ?_⟩
        simp only [mark_get, Option.map_eq_some_iff] at e ⊢
        obtain ⟨lt, here, e⟩ := e
        refine ⟨lt, here, ?_⟩
        by_cases m : x ∈ xs.map (·.toNat)
        · rw [ite_eq_left m]
          split at e
          · exact e
          · rw [e]
        · rw [ite_eq_right m]
          split at e
          · rename_i m'
            obtain ⟨y, my, rfl⟩ := List.mem_map.mp m'
            have mz : y ∈ zs := ez ▸ mem_setminus my fun h => m (List.mem_map_of_mem (f := fun x : LocalIdx => x.toNat) h)
            obtain ⟨k, ek⟩ := List.getElem?_of_mem mz
            have bk : k < ls.length := by rw [len]; exact (List.getElem?_eq_some_iff.mp ek).1
            have := at_ ls[k] y (List.mem_of_getElem? (i := k) (by rw [List.getElem?_zip_eq_some]; exact ⟨List.getElem?_eq_getElem bk, ek⟩))
            rw [here] at this
            cases this; cases e; rfl
          · exact e
  case frame =>
    intro C is ls ts xs us _ ok ih each K s w st c n pre has
    obtain ⟨oku, st₁, e, c₁, has₁, n₁⟩ := ih each s w c n (pre := pre ++ ls) (by simpa using has)
    exact ⟨okAll_append.mpr ⟨okAll_iff.mp ok, oku⟩, st₁, e, c₁, by simpa using has₁, n₁⟩
  all_goals intros; trivial

/-- spec 016 FR16: and where what it accepts of each instruction has a derivation, so has what it accepts of a sequence. -/
theorem instrs_sound : {is : List Instr} → (∀ i ∈ is, Sound cs i) → ∀ {C : Wasm.Context} {K : Context}, Stands C cs K → (∀ i ∈ is, Written i) → ∀ {st st₁ : Stack}, st.Closed C cs → Only C st → instrs K is st = .ok st₁ →
    st₁.Closed C cs ∧ ∃ xs, (∀ x ∈ xs, x.toNat < C.LOCALS.length) ∧ Only (after C xs) st₁ ∧ ∀ out, Gives C st₁ out → ∃ in_, Gives C st in_ ∧ Spec.Instrs_ok C is ⟨in_, xs, out⟩
  | [], _, C, K, _, _, st, st₁, c, n, e => by
    cases e
    refine ⟨c, [], by simp, by rw [after_nil]; exact n, fun out g => ⟨out, g, ?_⟩⟩
    have := Spec.Instrs_ok.frame (C := C) .empty (okAll_iff.mpr (g.ok c))
    simpa using this
  | i :: is, each, C, K, s, w, st, st₂, c, n, e => by
    obtain ⟨st₁, e₁, e₂⟩ := bind_ok.mp (show (instr K i st).bind (instrs K is) = .ok st₂ from e)
    obtain ⟨c₁, xs, vx, n₁, all₁⟩ := each i (by simp) s (w i (by simp)) c n e₁
    have same := after_same C xs
    obtain ⟨c₂, ys, vy, n₂, all₂⟩ := instrs_sound (fun i m => each i (by simp [m])) (s.after xs) (fun i m => w i (by simp [m])) (c₁.congr same) n₁ e₂
    refine ⟨c₂.congr same.back, xs ++ ys, fun x m => ?_, by rw [← after_after]; exact n₂, fun out g => ?_⟩
    · rcases List.mem_append.mp m with m | m
      · exact vx x m
      · simpa [mark_length] using vy x m
    · obtain ⟨mid, gm, d₂⟩ := all₂ out (g.congr same)
      obtain ⟨in_, gi, d₁⟩ := all₁ mid (gm.congr same.back)
      exact ⟨in_, gi, instrs_seq d₁ vx d₂⟩

end Wasm.Validation
