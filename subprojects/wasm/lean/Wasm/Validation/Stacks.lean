import Wasm.Validation.Closed
import Wasm.Validation.Instructions

/-!
# What the stack of the algorithm says

The rules give an instruction a type, and the algorithm has a stack. `Has` says that a stack has operands for these types, which the algorithm needs to go on (completeness). `Gives` says that these types are on the
stack, which a derivation is made for (soundness). Behind a branch there can be any types below those that are known (spec 016 FR16).
-/

namespace Wasm.Validation

open Types

variable {C : Wasm.Context} {cs : List DefType}

/-! ## Lists of types -/

/-- Each of these types is valid. -/
abbrev OkAll (C : Wasm.Context) (ts : List ValType) : Prop := ∀ t ∈ ts, Spec.Valtype_ok C t

abbrev ClosedAll (C : Wasm.Context) (cs : List DefType) (ts : List ValType) : Prop := ∀ t ∈ ts, ClosedVal C cs t

theorem ClosedAll.ok {ts : List ValType} (h : ClosedAll C cs ts) : OkAll C ts := fun t m => (h t m).ok

theorem okAll_iff {ts : List ValType} : Spec.Resulttype_ok C ts ↔ OkAll C ts := ⟨fun h => by cases h with | mk h => exact h, .mk⟩

theorem okAll_nil : OkAll C [] := fun _ m => by cases m

theorem closedAll_nil : ClosedAll C cs [] := fun _ m => by cases m

theorem okAll_append {as bs : List ValType} : OkAll C (as ++ bs) ↔ OkAll C as ∧ OkAll C bs := by simp only [OkAll, List.mem_append, or_imp, forall_and]

theorem closedAll_append {as bs : List ValType} : ClosedAll C cs (as ++ bs) ↔ ClosedAll C cs as ∧ ClosedAll C cs bs := by simp only [ClosedAll, List.mem_append, or_imp, forall_and]

theorem subs_nil : Spec.Resulttype_sub C [] [] := .mk rfl (by simp)

theorem subs_cons {a b : ValType} {as bs : List ValType} : Spec.Resulttype_sub C (a :: as) (b :: bs) ↔ Spec.Valtype_sub C a b ∧ Spec.Resulttype_sub C as bs := by
  simp only [results_parts, List.length_cons, Nat.add_right_cancel_iff, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq]
  exact ⟨fun ⟨l, h⟩ => ⟨h a b (.inl ⟨rfl, rfl⟩), l, fun x y m => h x y (.inr m)⟩, fun ⟨s, l, h⟩ => ⟨l, fun x y m => by
    rcases m with ⟨rfl, rfl⟩ | m
    · exact s
    · exact h x y m⟩⟩

theorem subs_length {as bs : List ValType} (h : Spec.Resulttype_sub C as bs) : as.length = bs.length := (results_parts.mp h).1

theorem subs_refl : (ts : List ValType) → Spec.Resulttype_sub C ts ts
  | [] => subs_nil
  | _ :: ts => subs_cons.mpr ⟨val_refl, subs_refl ts⟩

theorem subs_trans : {as bs ds : List ValType} → OkAll C bs → Spec.Resulttype_sub C as bs → Spec.Resulttype_sub C bs ds → Spec.Resulttype_sub C as ds
  | [], [], [], _, _, _ => subs_nil
  | [], [], _ :: _, _, _, k => by cases subs_length k
  | [], _ :: _, _, _, h, _ => by cases subs_length h
  | _ :: _, [], _, _, h, _ => by cases subs_length h
  | _ :: _, _ :: _, [], _, _, k => by cases subs_length k
  | _ :: _, _ :: _, _ :: _, ok, h, k =>
    have ⟨h, hs⟩ := subs_cons.mp h
    have ⟨k, ks⟩ := subs_cons.mp k
    subs_cons.mpr ⟨val_trans (ok _ (by simp)) h k, subs_trans (fun t m => ok t (by simp [m])) hs ks⟩

theorem subs_append : {as bs cs ds : List ValType} → Spec.Resulttype_sub C as cs → Spec.Resulttype_sub C bs ds → Spec.Resulttype_sub C (as ++ bs) (cs ++ ds)
  | [], _, [], _, _, k => k
  | [], _, _ :: _, _, h, _ => by cases subs_length h
  | _ :: _, _, [], _, h, _ => by cases subs_length h
  | _ :: _, _, _ :: _, _, h, k => have ⟨h, hs⟩ := subs_cons.mp h; subs_cons.mpr ⟨h, subs_append hs k⟩

/-- Below two lists behind each other are two lists behind each other. -/
theorem subs_split_right : {as cs ds : List ValType} → Spec.Resulttype_sub C as (cs ++ ds) → ∃ a b, as = a ++ b ∧ Spec.Resulttype_sub C a cs ∧ Spec.Resulttype_sub C b ds
  | as, [], _, h => ⟨[], as, rfl, subs_nil, h⟩
  | [], _ :: _, _, h => by cases subs_length h
  | x :: as, _ :: cs, _, h => by
    obtain ⟨first, rest⟩ := subs_cons.mp h
    obtain ⟨a, b, rfl, ha, hb⟩ := subs_split_right rest
    exact ⟨x :: a, b, rfl, subs_cons.mpr ⟨first, ha⟩, hb⟩

theorem subs_split_left : {as bs cs : List ValType} → Spec.Resulttype_sub C (as ++ bs) cs → ∃ c d, cs = c ++ d ∧ Spec.Resulttype_sub C as c ∧ Spec.Resulttype_sub C bs d
  | [], _, cs, h => ⟨[], cs, rfl, subs_nil, h⟩
  | _ :: _, _, [], h => by cases subs_length h
  | _ :: as, _, x :: cs, h => by
    obtain ⟨first, rest⟩ := subs_cons.mp h
    obtain ⟨c, d, rfl, hc, hd⟩ := subs_split_left rest
    exact ⟨x :: c, d, rfl, subs_cons.mpr ⟨first, hc⟩, hd⟩

theorem subs_one {a b : ValType} : Spec.Resulttype_sub C [a] [b] ↔ Spec.Valtype_sub C a b := by rw [subs_cons]; exact ⟨(·.1), (⟨·, subs_nil⟩)⟩

/-! ## The stack -/

/-- The types on the stack, the last one behind the others. -/
abbrev Stack.types (st : Stack) : List ValType := st.vals.reverse

/-- Each type on the stack is closed. -/
abbrev Stack.Closed (C : Wasm.Context) (cs : List DefType) (st : Stack) : Prop := ClosedAll C cs st.types

/-- The stack has operands for these types. -/
def Has (C : Wasm.Context) (st : Stack) (ts : List ValType) : Prop := ∃ lo hi, ts = lo ++ hi ∧ Spec.Resulttype_sub C st.types hi ∧ (lo = [] ∨ st.unreachable = true)

/-- These types are on the stack, behind a branch with any valid ones below. -/
def Gives (C : Wasm.Context) (st : Stack) (ts : List ValType) : Prop := ∃ lo, ts = lo ++ st.types ∧ OkAll C lo ∧ (lo = [] ∨ st.unreachable = true)

theorem Gives.ok {st : Stack} (c : st.Closed C cs) {ts : List ValType} (h : Gives C st ts) : OkAll C ts := by
  obtain ⟨lo, rfl, ok, _⟩ := h
  exact okAll_append.mpr ⟨ok, c.ok⟩

theorem has_of_types (st : Stack) : Has C st st.types := ⟨[], _, rfl, subs_refl _, .inl rfl⟩

theorem gives_types (st : Stack) : Gives C st st.types := ⟨[], rfl, okAll_nil, .inl rfl⟩

/-- Larger types on top: those between have to be valid. -/
theorem Has.sub {st : Stack} {pre ts us : List ValType} (h : Has C st (pre ++ ts)) (ok : OkAll C ts) (s : Spec.Resulttype_sub C ts us) : Has C st (pre ++ us) := by
  obtain ⟨lo, hi, e, sub, un⟩ := h
  rcases List.append_eq_append_iff.mp e with ⟨x, e₁, e₂⟩ | ⟨x, e₁, e₂⟩
  · subst e₁ e₂
    obtain ⟨c, d, rfl, s₁, s₂⟩ := subs_split_left s
    refine ⟨pre ++ c, d, by simp, subs_trans (okAll_append.mp ok).2 sub s₂, un.imp (fun e => ?_) id⟩
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp e
    simpa using List.length_eq_zero_iff.mp (subs_length s₁).symm
  · subst e₁ e₂
    obtain ⟨a, b, e, s₁, s₂⟩ := subs_split_right sub
    exact ⟨lo, x ++ us, by simp, by rw [e]; exact subs_append s₁ (subs_trans ok s₂ s), un⟩

/-- How a stack is divided: the last types, and those below. -/
theorem take_split {vals r t : List ValType} {n : Nat} (h : vals.reverse = r ++ t) (l : t.length = n ∨ r = [] ∧ t.length ≤ n) : (vals.take n).reverse = t ∧ (vals.drop n).reverse = r := by
  have e : vals = t.reverse ++ r.reverse := by rw [← List.reverse_append, ← h, List.reverse_reverse]
  subst e
  rcases l with rfl | ⟨rfl, l⟩
  · rw [List.take_left' (by simp), List.drop_left' (by simp)]; simp
  · simp [List.take_of_length_le, List.drop_of_length_le, l]

/-- spec 016 FR16: what the rules let an instruction take the algorithm takes. -/
theorem take_complete (r : Ready C cs) {st : Stack} (c : st.Closed C cs) {pre ts' ts : List ValType} (h : Has C st (pre ++ ts')) (okt : OkAll C ts') (s : Spec.Resulttype_sub C ts' ts) (ct : ClosedAll C cs ts) :
    ∃ st₁, st.take ts = .ok st₁ ∧ st₁.Closed C cs ∧ Has C st₁ pre ∧ st₁.inits = st.inits := by
  obtain ⟨lo, hi, e, sub, un⟩ := h
  have done (rest t q₁ q₂ : List ValType) (parts : st.vals.reverse = rest ++ t) (e : ts = q₁ ++ q₂) (m : Spec.Resulttype_sub C t q₂) (empty : q₁ = [] ∨ rest = [] ∧ st.unreachable = true)
      (has : Has C { st with vals := rest.reverse } pre) : ∃ st₁, st.take ts = .ok st₁ ∧ st₁.Closed C cs ∧ Has C st₁ pre ∧ st₁.inits = st.inits := by
    subst e
    have lm := subs_length m
    have l : t.length = (q₁ ++ q₂).length ∨ rest = [] ∧ t.length ≤ (q₁ ++ q₂).length := by
      rcases empty with rfl | ⟨e, _⟩
      · exact .inl (by simpa using lm)
      · exact .inr ⟨e, by simp; omega⟩
    obtain ⟨e₁, e₂⟩ := take_split parts l
    have cl : ClosedAll C cs rest ∧ ClosedAll C cs t := closedAll_append.mp (by rw [← parts]; exact c)
    have back : st.vals.drop (q₁ ++ q₂).length = rest.reverse := by rw [← e₂, List.reverse_reverse]
    have gone : (q₁ ++ q₂).length - t.length = q₁.length := by simp; omega
    refine ⟨{ st with vals := rest.reverse }, ?_, by simpa [Stack.Closed, Stack.types] using cl.1, has, rfl⟩
    have yes : (q₁.length = 0 ∨ st.unreachable = true) ∧ matchesAll t ((q₁ ++ q₂).drop q₁.length) = true := by
      refine ⟨empty.imp (fun e => by simp [e]) (·.2), ?_⟩
      rw [List.drop_left]; exact (matchesAll_iff r cl.2 (closedAll_append.mp ct).2).mpr m
    simp only [Stack.take, e₁, gone, back]
    exact ite_eq_left yes
  rcases List.append_eq_append_iff.mp e with ⟨x, e₁, e₂⟩ | ⟨x, e₁, e₂⟩
  · -- the operands reach below what is known
    subst e₁ e₂
    obtain ⟨q₁, q₂, rfl, s₁, s₂⟩ := subs_split_left s
    refine done [] st.types q₁ q₂ rfl rfl (subs_trans (okAll_append.mp okt).2 sub s₂) ?_ ⟨pre, [], by simp, by simpa [Stack.types] using subs_nil, ?_⟩
    · exact un.imp (fun e => by have := subs_length s₁; rw [(List.append_eq_nil_iff.mp e).2] at this; exact List.length_eq_zero_iff.mp this.symm) fun u => ⟨rfl, u⟩
    · exact un.imp (fun e => (List.append_eq_nil_iff.mp e).1) id
  · subst e₁ e₂
    obtain ⟨a, b, e, s₁, s₂⟩ := subs_split_right sub
    exact done a b [] ts e rfl (subs_trans okt s₂ s) (.inl rfl) ⟨lo, x, rfl, by simpa [Stack.types] using s₁, un⟩

/-- The types on top of a stack, as many as are asked for. Behind a branch `BOT` stands for those that nobody knows. -/
def Stack.operands (st : Stack) (n : Nat) : List ValType := List.replicate (n - (st.vals.take n).reverse.length) .BOT ++ (st.vals.take n).reverse

theorem subs_bots : (ts : List ValType) → Spec.Resulttype_sub C (List.replicate ts.length .BOT) ts
  | [] => subs_nil
  | _ :: ts => subs_cons.mpr ⟨.bot, subs_bots ts⟩

/-- spec 016 FR16: what the algorithm takes the rules let an instruction take. -/
theorem take_sound (r : Ready C cs) {st st₁ : Stack} (c : st.Closed C cs) {ts : List ValType} (ct : ClosedAll C cs ts) (h : st.take ts = .ok st₁) :
    st₁.Closed C cs ∧ st₁.inits = st.inits ∧ st₁.unreachable = st.unreachable ∧ Spec.Resulttype_sub C (st.operands ts.length) ts ∧ ∀ us, Gives C st₁ us → Gives C st (us ++ st.operands ts.length) := by
  unfold Stack.take at h
  simp only [] at h
  split at h
  · rename_i yes
    cases h
    have parts : st.types = (st.vals.drop ts.length).reverse ++ (st.vals.take ts.length).reverse := by rw [← List.reverse_append, List.take_append_drop]
    have cl := closedAll_append.mp (show ClosedAll C cs (_ ++ _) by rw [← parts]; exact c)
    obtain ⟨room, m⟩ := yes
    have sub := (matchesAll_iff r cl.2 fun t m => ct t (List.mem_of_mem_drop m)).mp m
    refine ⟨cl.1, rfl, rfl, ?_, fun us ⟨lo, e, ok, un⟩ => ?_⟩
    · conv => rhs; rw [← List.take_append_drop (ts.length - (st.vals.take ts.length).reverse.length) ts]
      refine subs_append ?_ sub
      have := subs_bots (C := C) (ts.take (ts.length - (st.vals.take ts.length).reverse.length))
      rwa [List.length_take, Nat.min_eq_left (Nat.sub_le _ _)] at this
    · subst e
      have known (e : ts.length - (st.vals.take ts.length).reverse.length = 0) : Gives C st ((lo ++ (st.vals.drop ts.length).reverse) ++ st.operands ts.length) :=
        ⟨lo, by rw [Stack.operands, e, parts]; simp, ok, un⟩
      rcases room with e | u
      · exact known e
      · by_cases l : ts.length ≤ st.vals.length
        · exact known (by simp; omega)
        · have : st.vals.drop ts.length = [] := List.drop_eq_nil_iff.mpr (by omega)
          refine ⟨lo ++ List.replicate (ts.length - (st.vals.take ts.length).reverse.length) .BOT, ?_, okAll_append.mpr ⟨ok, fun t m => by rw [(List.mem_replicate.mp m).2]; exact .bot⟩, .inr u⟩
          rw [parts]; simp [Stack.operands, Stack.types, this]
  · cases h

theorem give_types (st : Stack) (us : List ValType) : (st.give us).types = st.types ++ us := by simp [Stack.give, Stack.types, List.reverseAux_eq]

theorem give_closed {st : Stack} (c : st.Closed C cs) {us : List ValType} (h : ClosedAll C cs us) : (st.give us).Closed C cs := by
  show ClosedAll C cs (st.give us).types
  rw [give_types]; exact closedAll_append.mpr ⟨c, h⟩

theorem give_complete {st : Stack} {pre us us' : List ValType} (h : Has C st pre) (s : Spec.Resulttype_sub C us us') : Has C (st.give us) (pre ++ us') := by
  obtain ⟨lo, hi, rfl, sub, un⟩ := h
  exact ⟨lo, hi ++ us', by simp, by rw [give_types]; exact subs_append sub s, un⟩

theorem give_sound {st : Stack} {us ts : List ValType} (h : Gives C (st.give us) ts) : ∃ pre, ts = pre ++ us ∧ Gives C st pre := by
  obtain ⟨lo, rfl, ok, un⟩ := h
  exact ⟨lo ++ st.types, by rw [give_types]; simp, lo, rfl, ok, un⟩

theorem cut_closed (st : Stack) : st.cut.Closed C cs := closedAll_nil

theorem cut_complete (st : Stack) (ts : List ValType) : Has C st.cut ts := ⟨ts, [], by simp, by simpa [Stack.cut, Stack.types] using subs_nil, .inr rfl⟩

theorem cut_sound {st : Stack} {ts : List ValType} (h : Gives C st.cut ts) : OkAll C ts := by
  obtain ⟨lo, rfl, ok, _⟩ := h
  simpa [Stack.cut, Stack.types] using ok

/-- The type on top: behind a branch it may be one that nobody knows. -/
theorem top_complete {st : Stack} (c : st.Closed C cs) {pre : List ValType} {t : ValType} (h : Has C st (pre ++ [t])) :
    ∃ a st₁, st.top = .ok (a, st₁) ∧ ClosedVal C cs a ∧ Spec.Valtype_sub C a t ∧ st₁.Closed C cs ∧ Has C st₁ pre ∧ st₁.inits = st.inits := by
  obtain ⟨lo, hi, e, sub, un⟩ := h
  unfold Stack.top
  cases v : st.vals with
  | nil =>
    have : hi = [] := by have := subs_length sub; simp [Stack.types, v] at this; exact List.length_eq_zero_iff.mp this.symm
    subst this
    have u : st.unreachable = true := un.resolve_left fun e' => by subst e'; simp at e
    refine ⟨.BOT, st, by simp [u], trivial, .bot, c, ⟨pre, [], by simp, by simpa [Stack.types, v] using subs_nil, .inr u⟩, rfl⟩
  | cons a rest =>
    have t' : st.types = rest.reverse ++ [a] := by simp [Stack.types, v]
    rw [t'] at sub
    obtain ⟨h₁, h₂, rfl, s, s'⟩ := subs_split_left sub
    obtain ⟨b, rfl⟩ : ∃ b, h₂ = [b] := List.length_eq_one_iff.mp (subs_length s').symm
    rw [← List.append_assoc] at e
    obtain ⟨rfl, last⟩ := List.append_inj' e rfl
    cases last
    have cl := closedAll_append.mp (show ClosedAll C cs (_ ++ _) by rw [← t']; exact c)
    exact ⟨a, { st with vals := rest }, rfl, cl.2 a (by simp), subs_one.mp s', cl.1, ⟨lo, h₁, rfl, s, un⟩, rfl⟩

theorem top_sound {st st₁ : Stack} (c : st.Closed C cs) {a : ValType} (h : st.top = .ok (a, st₁)) :
    ClosedVal C cs a ∧ st₁.Closed C cs ∧ st₁.inits = st.inits ∧ ∀ us, Gives C st₁ us → Gives C st (us ++ [a]) := by
  unfold Stack.top at h
  split at h
  · rename_i x rest v
    cases h
    have t' : st.types = rest.reverse ++ [a] := by simp [Stack.types, v]
    have cl := closedAll_append.mp (show ClosedAll C cs (_ ++ _) by rw [← t']; exact c)
    exact ⟨cl.2 a (by simp), cl.1, rfl, fun us ⟨lo, e, ok, un⟩ => ⟨lo, by rw [e, t']; simp [Stack.types], ok, un⟩⟩
  · rename_i v
    split at h
    · rename_i u
      cases h
      refine ⟨trivial, c, rfl, fun us ⟨lo, e, ok, un⟩ => ⟨lo ++ [.BOT], ?_, okAll_append.mpr ⟨ok, fun t m => by rw [List.mem_singleton.mp m]; exact .bot⟩, .inr u⟩⟩
      simp [e, Stack.types, v]
    · cases h

/-- The reference on top, when one is needed: a type that nobody knows is taken for the least reference. -/
theorem topRef_complete {st : Stack} (c : st.Closed C cs) {pre : List ValType} {n : Option Null} {ht : HeapType} (h : Has C st (pre ++ [.REF n ht])) :
    ∃ m k st₁, st.topRef = .ok (.REF m k, st₁) ∧ Validation.Closed C cs k ∧ Spec.Heaptype_sub C k ht ∧ (m = none ∨ n ≠ none) ∧ st₁.Closed C cs ∧ Has C st₁ pre ∧ st₁.inits = st.inits ∧
      ∀ m' k', (m = none ∨ m' ≠ none) → Spec.Heaptype_sub C k k' → Spec.Heaptype_ok C k → ∃ a, st.top = .ok (a, st₁) ∧ Spec.Valtype_sub C a (.REF m' k') := by
  obtain ⟨a, st₁, e, ca, sub, c₁, h₁, i₁⟩ := top_complete c h
  unfold Stack.topRef
  rcases val_cases.mp sub with rfl | ⟨rfl, no⟩ | ⟨m, k, n', ht', rfl, e', nn, s⟩
  · exact ⟨none, .BOT, st₁, by simp only [e, bind, Except.bind]; rfl, closed_abstract rfl, .bot, .inl rfl, c₁, h₁, i₁, fun _ _ _ _ _ => ⟨.BOT, e, .bot⟩⟩
  · exact absurd rfl (no n ht)
  · cases e'
    exact ⟨m, k, st₁, by simp only [e, bind, Except.bind]; rfl, ca, s, nn, c₁, h₁, i₁, fun m' k' nn' s' _ => ⟨_, e, val_cases.mpr (.inr (.inr ⟨m, k, m', k', rfl, rfl, nn', s'⟩))⟩⟩

theorem topRef_sound {st st₁ : Stack} (c : st.Closed C cs) {m : Option Null} {k : HeapType} (h : st.topRef = .ok (.REF m k, st₁)) :
    Validation.Closed C cs k ∧ st₁.Closed C cs ∧ st₁.inits = st.inits ∧ ∃ a, (∀ us, Gives C st₁ us → Gives C st (us ++ [a])) ∧ ∀ n, (m = none ∨ n ≠ none) → Spec.Valtype_sub C a (.REF n k) := by
  unfold Stack.topRef at h
  cases e : st.top with
  | error _ => rw [e] at h; cases h
  | ok p =>
    obtain ⟨a, st₂⟩ := p
    obtain ⟨ca, c₁, i₁, all⟩ := top_sound c e
    rw [e] at h
    cases a with
    | REF n ht => cases h; exact ⟨ca, c₁, i₁, _, all, fun n' nn => val_cases.mpr (.inr (.inr ⟨_, _, _, _, rfl, rfl, nn, .refl⟩))⟩
    | BOT => cases h; exact ⟨closed_abstract rfl, c₁, i₁, _, all, fun _ _ => .bot⟩
    | _ => cases h

/-- What is taken from the top can stand there again, as anything above it. -/
theorem has_top {st st₁ : Stack} {a t : ValType} {pre : List ValType} (h : st.top = .ok (a, st₁)) (has : Has C st₁ pre) (sub : Spec.Valtype_sub C a t) : Has C st (pre ++ [t]) := by
  obtain ⟨lo, hi, rfl, s, un⟩ := has
  unfold Stack.top at h
  split at h
  · rename_i x rest v
    cases h
    exact ⟨lo, hi ++ [t], by simp, by rw [show st.types = rest.reverse ++ [a] by simp [Stack.types, v]]; exact subs_append s (subs_one.mpr sub), un⟩
  · rename_i v
    split at h
    · rename_i u
      cases h
      have : hi = [] := by have := subs_length s; simp [Stack.types, v] at this; exact List.length_eq_zero_iff.mp this.symm
      subst this
      exact ⟨lo ++ [t], [], by simp, by simpa [Stack.types, v] using subs_nil, .inr u⟩
    · cases h

/-- spec 016 FR16: a block that the rules let end with these types ends with them, and nothing else is there. -/
theorem finish_complete (r : Ready C cs) {st : Stack} (c : st.Closed C cs) {ts' ts : List ValType} (h : Has C st ts') (okt : OkAll C ts') (s : Spec.Resulttype_sub C ts' ts) (ct : ClosedAll C cs ts) : st.finish ts = .ok () := by
  obtain ⟨st₁, e, _, ⟨lo, hi, e', sub, _⟩, _⟩ := take_complete (pre := []) r c (by simpa using h) okt s ct
  obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp e'.symm
  have : st₁.vals = [] := by have := subs_length sub; simpa [Stack.types] using this
  simp [Stack.finish, e, this, bind, Except.bind, pure, Except.pure]

theorem finish_sound (r : Ready C cs) {st : Stack} (c : st.Closed C cs) {ts : List ValType} (ct : ClosedAll C cs ts) (h : st.finish ts = .ok ()) : ∃ ts', Gives C st ts' ∧ Spec.Resulttype_sub C ts' ts := by
  unfold Stack.finish at h
  cases e : st.take ts with
  | error _ => rw [e] at h; cases h
  | ok st₁ =>
    rw [e] at h
    by_cases n : st₁.vals = []
    · obtain ⟨_, _, _, s, all⟩ := take_sound r c ct e
      exact ⟨_, by simpa using all [] ⟨[], by simp [Stack.types, n], okAll_nil, .inl rfl⟩, s⟩
    · simp [bind, Except.bind, List.isEmpty_iff, n] at h

end Wasm.Validation
