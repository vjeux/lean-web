import Ecma.Machine.Addresses.Plain

/-!
# Expressions and conditions go no further than what they have

`eval_gives` and `test_keeps` (spec 013 FR5).
-/

namespace Ecma.Machine.Addresses.Reach

open Ecma Ecma.Machine Ecma.Notation

variable {M : Model} {G : Reach M} {σ τ υ : M.Store} {E : Env M} {L : Locals M}

/-- What is done on the way goes no further, whatever comes of it. -/
def Keeps (G : Reach M) {X : Type} (σ : M.Store) : Res M X → Prop
  | .ok _ τ | .fail _ τ => G.Goes σ τ

@[grind =] theorem keeps_ok {X : Type} {x : X} : G.Keeps σ (.ok x τ) = G.Goes σ τ := rfl
@[grind =] theorem keeps_fail {X : Type} {why : Fault} : G.Keeps σ (.fail why τ : Res M X) = G.Goes σ τ := rfl

theorem Keeps.before {X : Type} {r : Res M X} (h : G.Keeps τ r) (hl : G.Later σ τ) : G.Keeps σ r := by
  cases r with
  | ok x υ => exact ⟨h.1, hl.trans h.2⟩
  | fail => exact ⟨h.1, hl.trans h.2⟩

theorem Gives.keeps {X : Type} [Holds X] {r : Res M X} (h : G.Gives σ r) : G.Keeps σ r := by
  cases r with
  | ok x υ => exact ⟨h.1, h.2.1⟩
  | fail => exact h

/-! ## Locals -/

/-- What the locals have can be got to. -/
abbrev Here (G : Reach M) (σ : M.Store) (L : Locals M) : Prop := G.In σ L.toList

theorem local_in {i : Nat} (h : G.Here σ L) : G.In σ (local? L i) := fun t ht => h t (mem_local ht)
grind_pattern local_in => G.In σ L.toList, local? L i

theorem setNth_in {v : Value M} (hv : G.In σ v) : ∀ {vs : List (Value M)} {i : Nat}, G.In σ vs → G.In σ (setNth v vs i)
  | [], _, h => by unfold setNth; exact h
  | w :: ws, 0, h => by rw [in_cons] at h; unfold setNth; rw [in_cons]; exact ⟨hv, h.2⟩
  | w :: ws, i + 1, h => by rw [in_cons] at h; unfold setNth; rw [in_cons]; exact ⟨h.1, setNth_in hv h.2⟩

theorem setLocal_in {i : Nat} {v : Value M} (h : G.Here σ L) (hv : G.In σ v) : G.In σ (setLocal L i v).toList := setNth_in hv h
grind_pattern setLocal_in => G.In σ L.toList, setLocal L i v

theorem capture_in (h : G.Here σ L) : ∀ {is : List Nat}, G.In σ (capture L is)
  | [] => by rw [capture, in_nil]; trivial
  | i :: is => by rw [capture, in_cons]; exact ⟨local_in h, capture_in h⟩
grind_pattern capture_in => G.In σ L.toList, capture L is

theorem readLocal_gives {v : Value M} (hσ : G.Good σ) (hv : G.In σ v) : G.Gives σ (readLocal v σ) := by unfold readLocal; gives

theorem readLiteral_gives {l : Notation.Lit} (hσ : G.Good σ) (hE : G.Around σ E) : G.Gives σ (readLiteral (Machine.Prim.literal E σ l) σ) := by
  unfold readLiteral; gives

/-! ## Results of results -/

section
variable {r : Res M (Value M)} {s : Res M (List (Value M))}

theorem makeList_gives (h : G.Gives σ s) : G.Gives σ (makeList s) := by
  cases s with
  | ok vs τ => exact (newList_gives h.1 h.2.2).before h.2.1
  | fail => trivial

theorem completionField_gives {f t : Name} {v w : Value M} (hσ : G.Good σ) (hv : G.In σ v) (hw : G.In σ w) : G.Gives σ (completionField f t v w σ) := by
  unfold completionField; gives

theorem internalMethodOf_in {o : Ref} {m : Name} (hσ : G.Good σ) (ho : G.Has σ o) (hm : G.V.hides m = false) : G.In σ (internalMethodOf E σ o m) := by unfold internalMethodOf; gives
grind_pattern internalMethodOf_in => G.Good σ, internalMethodOf E σ o m

theorem getField_gives {f : Name} (h : G.Gives σ r) (hf : G.V.hides f = false) : G.Gives σ (getField E f r) := by
  cases r with
  | ok v τ =>
    obtain ⟨hτ, hl, hv⟩ := h
    refine Gives.before ?_ hl
    unfold getField
    cases v <;> simp only <;> first
      | trivial
      | (rw [in_record] at hv; exact fieldOf_gives hτ hv hf)
      | (rw [in_sym] at hv; exact fieldOf_gives hτ hv hf)
      | (rw [in_completion] at hv; exact completionField_gives hτ hv.1 hv.2)
      | gives
  | fail => trivial

theorem find_in {f : Name} {v : Value M} : ∀ {fs : List (Name × Value M)}, G.In σ fs → find? f fs = some v → G.In σ v
  | [], _, h => by cases h
  | (g, w) :: fs, hf, h => by
    rw [in_cons, in_field] at hf
    unfold find? at h
    split at h
    · cases h; exact hf.1
    · exact find_in hf.2 h

theorem makeCompletion_gives {fs : List (Name × Value M)} (hσ : G.Good σ) (hf : G.In σ fs) : G.Gives σ (makeCompletion fs σ) := by
  unfold makeCompletion
  split
  · exact ⟨hσ, .refl σ⟩
  · next hv hw => exact ⟨hσ, .refl σ, by rw [in_completion]; exact ⟨find_in hf hv, find_in hf hw⟩⟩
  · exact ⟨hσ, .refl σ⟩

theorem zip_in {vs : List (Value M)} : ∀ {fs : List Name}, G.In σ vs → G.In σ (fs.zip vs) := by
  induction vs with
  | nil => intro fs _; rw [List.zip_nil_right, in_nil]; trivial
  | cons v vs ih =>
    intro fs h
    cases fs with
    | nil => rw [List.zip_nil_left, in_nil]; trivial
    | cons f fs => rw [in_cons] at h; rw [List.zip_cons_cons, in_cons]; exact ⟨h.1, ih h.2⟩

theorem makeRecord_gives {schema : Name} {fields : List Name} (h : G.Gives σ s) (hi : fields.contains n%"Intrinsics" = false) : G.Gives σ (makeRecord schema fields s) := by
  cases s with
  | ok vs τ =>
    obtain ⟨hτ, hl, hv⟩ := h
    refine Gives.before ?_ hl
    unfold makeRecord
    simp only
    split
    · exact makeCompletion_gives hτ (zip_in hv)
    · have := alloc_goes (G := G) (k := schema) (fs := fields.zip vs) hτ (zip_in hv) fun p hp he => by
        obtain ⟨f, v⟩ := p
        have := List.contains_iff_mem.2 (List.of_mem_zip hp).1
        rw [show f = _ from he, hi] at this; cases this
      exact ⟨this.1.1, this.1.2, by rw [in_record]; exact this.2⟩
  | fail => trivial

theorem getElement_gives {i : M.Store → Res M (Value M)} (h : G.Gives σ r) (hi : ∀ τ, G.Good τ → G.Later σ τ → G.Gives τ (i τ)) : G.Gives σ (getElement i r) := by
  cases r with
  | ok v τ =>
    obtain ⟨hτ, hl, hv⟩ := h
    have hi := hi τ hτ hl
    refine Gives.before ?_ hl
    unfold getElement
    simp only
    split
    · next r hr =>
      have hr : G.Has τ r := by
        cases v <;> first | (cases hr; done) | (cases hr; first | (rw [in_listRef] at hv; exact hv) | (rw [in_record] at hv; exact hv))
      revert hi
      cases i τ with
      | ok w υ =>
        intro hi
        refine Gives.before ?_ hi.2.1
        have hr := hi.2.1.has hr
        have := hi.1
        unfold elementAt; gives
      | fail => intro _; trivial
    · exact ⟨hτ, .refl τ⟩
  | fail => trivial

theorem asQuantity_in {v : Value M} (h : G.In σ v) : G.In σ (asQuantity v) := by unfold asQuantity; gives

theorem operands_in {p : Notation.Prim} {vs : List (Value M)} (h : G.In σ vs) : G.In σ (operands p vs) := by
  unfold operands
  split
  · rw [in_map]; exact fun v hv => asQuantity_in (in_list.1 h v hv)
  · exact h

theorem runPrim_gives {p : Notation.Prim} (hE : G.Around σ E) (h : G.Gives σ s) (hp : readsAny p = false) (hn : ∀ vs τ, s = .ok vs τ → Names G.V.hides p vs) : G.Gives σ (runPrim p E s) := by
  cases s with
  | ok vs τ => exact (run_gives h.1 (h.2.1.around hE) h.2.2 p hp (hn vs τ rfl)).before h.2.1
  | fail => trivial

theorem runPrimByValue_gives {p : Notation.Prim} (hE : G.Around σ E) (h : G.Gives σ s) (hp : readsAny p = false) (hn : takesName p = false) : G.Gives σ (runPrimByValue p E s) := by
  cases s with
  | ok vs τ => exact (run_gives h.1 (h.2.1.around hE) (operands_in h.2.2) p hp (names_of hn)).before h.2.1
  | fail => trivial

/-! ## What a step names -/

theorem evalArgs_first {σ τ : M.Store} {e : Exp} {es : List Exp} {vs : List (Value M)} (h : evalArgs E L (e :: es) σ = .ok vs τ) : ∃ v ws υ, vs = v :: ws ∧ evalArgs E L es υ = .ok ws τ := by
  unfold evalArgs at h
  split at h
  · next heq => cases heq
  · next heq =>
    cases heq
    unfold prependTo at h
    split at h
    · next ws υ hw => cases h; exact ⟨_, ws, _, rfl, hw⟩
    · cases h
  · next heq =>
    cases heq
    unfold andThen at h
    split at h
    · next v υ _ =>
      unfold prependTo at h
      split at h
      · next ws υ' hw => cases h; exact ⟨v, ws, υ, rfl, hw⟩
      · cases h
    · cases h

/-- A name that stands in a step is the operand that the primitive gets. -/
theorem evalArgs_name {σ τ : M.Store} {ok : Name → Bool} {e : Exp} {es : List Exp} {vs : List (Value M)} (he : isNamed ok e = true) (h : evalArgs E L (e :: es) σ = .ok vs τ) :
    ∃ g, vs.head? = some (.enum g) ∧ ok g = true := by
  unfold isNamed at he
  split at he
  · next g =>
    refine ⟨g, ?_, he⟩
    unfold evalArgs eval at h
    simp only [Machine.Prim.literal, readLiteral, andThen, prependTo] at h
    split at h
    · cases h; rfl
    · cases h
  · next g =>
    refine ⟨g, ?_, he⟩
    unfold evalArgs eval at h
    simp only [Machine.Prim.literal, readLiteral, andThen, prependTo] at h
    split at h
    · cases h; rfl
    · cases h
  · cases he

theorem names_plain {σ τ : M.Store} {p : Notation.Prim} {es : List Exp} {vs : List (Value M)} {hides : Name → Bool} (hp : namesWell hides p es = true) (h : evalArgs E L es σ = .ok vs τ) :
    readsAny p = false ∧ Names hides p vs := by
  unfold namesWell at hp
  split at hp
  · split at hp
    · obtain ⟨v, ws, υ, rfl, h'⟩ := evalArgs_first h
      obtain ⟨g, hg, hne⟩ := evalArgs_name hp h'
      refine ⟨rfl, fun _ r f e => ?_, nofun⟩
      cases e; cases hg; simpa using hne
    · cases hp
  · split at hp
    · obtain ⟨v, ws, υ, rfl, h'⟩ := evalArgs_first h
      obtain ⟨g, hg, hne⟩ := evalArgs_name hp h'
      refine ⟨rfl, nofun, fun _ x w e => ?_⟩
      cases e; cases hg; rw [Nat.beq_refl] at hne; cases hne
    · cases hp
  · next h₁ h₂ => exact ⟨by simpa using hp, fun e => absurd e h₁, fun e => absurd e h₂⟩

theorem elementsOf_gives (h : G.Gives σ r) : G.Gives σ (elementsOf r) := by
  cases r with
  | ok v τ => obtain ⟨hτ, hl, hv⟩ := h; refine Gives.before ?_ hl; unfold elementsOf; gives
  | fail => trivial

theorem childNodesOf_gives (h : G.Gives σ s) : G.Gives σ (childNodesOf s) := by
  cases s with
  | ok vs τ => obtain ⟨hτ, hl, hv⟩ := h; refine Gives.before ?_ hl; unfold childNodesOf; gives
  | fail => trivial

@[grind =] theorem in_normal {v : Value M} : G.In σ (Val.normal v) = G.In σ v := by rw [Val.normal, in_completion, in_enum, and_true]

theorem toCompletion_gives (h : G.Gives σ r) : G.Gives σ (toCompletion r) := by
  cases r with
  | ok v τ => obtain ⟨hτ, hl, hv⟩ := h; refine Gives.before ?_ hl; unfold toCompletion; gives
  | fail => trivial

theorem kidArgs_in {t : Ref} {ks : List ParseNode} (ht : G.Has σ t) : ∀ {is : List Nat}, G.In σ (kidArgs (M := M) t ks is)
  | [] => by rw [kidArgs, in_nil]; trivial
  | i :: is => by
    rw [kidArgs, in_cons]
    exact ⟨by split <;> grind, kidArgs_in ht⟩

theorem parseText_gives {s : M.Str} {goal : Name} (hσ : G.Good σ) : G.Gives σ (parseText E s goal σ) := by
  unfold parseText
  split
  · next root _ =>
    have h₁ := alloc_goes (G := G) (k := n%"Source Text") (fs := [(n%"Text", .text s)]) hσ (by rw [in_cons, in_nil, in_field, in_text]; exact ⟨trivial, trivial⟩)
    have h₂ := setField_goes (G := G) (f := n%"Root") (v := .node (M.alloc σ n%"Source Text" [(n%"Text", .text s)]).1 root) h₁.1.1 h₁.2 (by rw [in_node]; exact h₁.2)
    exact ⟨h₂.1, h₁.1.2.trans h₂.2, by rw [in_node]; exact h₂.2.has h₁.2⟩
  · exact ⟨hσ, .refl σ, by rw [in_enum]; trivial⟩
  · exact ⟨hσ, .refl σ⟩
  · exact ⟨hσ, .refl σ⟩

theorem parseValues_gives (h : G.Gives σ s) : G.Gives σ (parseValues E s) := by
  cases s with
  | ok vs τ =>
    obtain ⟨hτ, hl, _⟩ := h
    refine Gives.before ?_ hl
    have (s : M.Str) (goal : Name) : G.Gives τ (parseText E s goal τ) := parseText_gives hτ
    unfold parseValues; gives
  | fail => trivial

theorem closuresFor_in {t : Ref} {n : ParseNode} (ht : G.Has σ t) : ∀ {rs : List Rule}, G.In σ (closuresFor (M := M) t n rs)
  | [] => by rw [closuresFor, in_nil]; trivial
  | r :: rs => by
    unfold closuresFor
    split
    · rw [in_cons, in_closure, in_cons, in_node]; exact ⟨⟨ht, kidArgs_in ht⟩, closuresFor_in ht⟩
    · exact closuresFor_in ht

theorem earlyErrors_in {P : Machine.Program} {t : Ref} (ht : G.Has σ t) : ∀ {ns : List ParseNode}, G.In σ (earlyErrorClosures (M := M) P t ns)
  | [] => by rw [earlyErrorClosures, in_nil]; trivial
  | n :: ns => by
    unfold earlyErrorClosures
    split
    · rw [in_append]; exact ⟨closuresFor_in ht, earlyErrors_in ht⟩
    · exact earlyErrors_in ht

theorem earlyErrorsOf_gives {P : Machine.Program} (h : G.Gives σ r) : G.Gives σ (earlyErrorsOf P r) := by
  cases r with
  | ok v τ =>
    obtain ⟨hτ, hl, hv⟩ := h
    refine Gives.before ?_ hl
    unfold earlyErrorsOf
    cases v <;> first | exact ⟨hτ, .refl τ⟩ | (rw [in_node] at hv; exact ⟨hτ, .refl τ, by rw [in_rest]; exact earlyErrors_in hv⟩)
  | fail => trivial

theorem prependTo_gives {v : Value M} (h : G.Gives σ s) (hv : G.In σ v) : G.Gives σ (prependTo v s) := by
  cases s with
  | ok vs τ => exact ⟨h.1, h.2.1, by rw [in_cons]; exact ⟨h.2.1.in hv, h.2.2⟩⟩
  | fail => trivial
grind_pattern prependTo_gives => G.Gives σ (prependTo v s)

theorem andThen_gives {rest : M.Store → Res M (List (Value M))} (h : G.Gives σ r) (hr : ∀ τ, G.Good τ → G.Later σ τ → G.Gives τ (rest τ)) : G.Gives σ (andThen rest r) := by
  cases r with
  | ok v τ => exact (prependTo_gives (hr τ h.1 h.2.1) h.2.2).before h.2.1
  | fail => trivial


theorem nothing_gives (hσ : G.Good σ) : G.Gives σ (.ok ([] : List (Value M)) σ) := ⟨hσ, .refl σ, by rw [in_nil]; trivial⟩

/-! ## What is only compared -/

theorem andThen_keeps {rest : M.Store → Res M (List (Value M))} (h : G.Keeps σ r) (hr : ∀ τ, G.Goes σ τ → G.Keeps τ (rest τ)) : G.Keeps σ (andThen rest r) := by
  cases r with
  | ok v τ =>
    have h' := hr τ h
    unfold andThen prependTo
    simp only
    revert h'
    cases rest τ <;> exact fun h' => ⟨h'.1, h.2.trans h'.2⟩
  | fail => exact h

theorem nothing_keeps (hσ : G.Good σ) : G.Keeps σ (.ok ([] : List (Value M)) σ) := ⟨hσ, .refl σ⟩

theorem compareTwoValues_gives {how : Sameness} (h : G.Keeps σ s) : G.Gives σ (compareTwoValues how s) := by
  cases s with
  | ok vs τ => obtain ⟨hτ, hl⟩ := h; refine Gives.before ?_ hl; unfold compareTwoValues; gives
  | fail => exact h

/-- To look at a field changes nothing. -/
theorem getField_keeps {f : Name} (h : G.Keeps σ r) : G.Keeps σ (getField E f r) := by
  cases r with
  | fail => exact h
  | ok v τ =>
    refine Keeps.before ?_ h.2
    have here : G.Goes τ τ := ⟨h.1, .refl τ⟩
    have field {o : Ref} : G.Keeps τ (Machine.Prim.fieldOf τ o f) := by unfold Machine.Prim.fieldOf; split <;> exact here
    cases v with
    | record o => exact field
    | sym o => exact field
    | obj o =>
      unfold getField
      simp only
      split <;> exact here
    | completion t v w =>
      show G.Keeps τ (completionField f t v w τ)
      unfold completionField
      (repeat' split) <;> exact here
    | _ => exact here

/-- To look at a field of what is in a local changes nothing. -/
theorem fieldOfLocal_keeps {e : Exp} (he : isFieldOfLocal e = true) (hσ : G.Good σ) : G.Keeps σ (eval E L e σ) := by
  unfold isFieldOfLocal at he
  split at he
  · rw [eval, eval]
    refine getField_keeps ?_
    unfold readLocal
    split <;> exact ⟨hσ, .refl σ⟩
  · cases he

end

/-! ## Expressions -/

/-- The two parts of a check. -/
theorem both {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by rwa [Bool.and_eq_true] at h

theorem ne_of_beq {f g : Name} (h : (!Nat.beq f g) = true) : f ≠ g := fun e => by rw [e, Nat.beq_refl] at h; cases h

mutual

/-- spec 013 FR5: the value of an expression comes from the locals. -/
theorem eval_gives : ∀ (e : Exp) {σ : M.Store}, e.isPlain G.V.hides = true → G.Around σ E → G.Here σ L → G.Good σ → G.Gives σ (eval E L e σ)
  | .var i, σ, _, _, hL, hσ => by unfold eval; exact readLocal_gives hσ (local_in hL)
  | .lit l, σ, _, hE, _, hσ => by unfold eval; exact readLiteral_gives hσ hE
  | .list items, σ, hp, hE, hL, hσ => by unfold Exp.isPlain at hp; unfold eval; exact makeList_gives (evalAll_gives items hp hE hL hσ)
  | .record schema fields values, σ, hp, hE, hL, hσ => by
    unfold Exp.isPlain at hp; unfold eval
    exact makeRecord_gives (evalAll_gives values (both hp).2 hE hL hσ) (by simpa using (both hp).1)
  | .field e f, σ, hp, hE, hL, hσ => by unfold Exp.isPlain at hp; unfold eval; exact getField_gives (eval_gives e (both hp).2 hE hL hσ) (by simpa using (both hp).1)
  | .index e i, σ, hp, hE, hL, hσ => by
    unfold Exp.isPlain at hp; unfold eval
    exact getElement_gives (eval_gives e (both hp).1 hE hL hσ) fun τ hτ hl => eval_gives i (both hp).2 (hl.around hE) (hl.in hL) hτ
  | .prim p args, σ, hp, hE, hL, hσ => by
    unfold Exp.isPlain at hp; unfold eval
    refine runPrim_gives hE (evalArgs_gives args (both hp).2 hE hL hσ) ?_ fun vs τ h => (names_plain (both hp).1 h).2
    have := (both hp).1
    unfold namesWell at this
    split at this
    · rfl
    · rfl
    · simpa using this
  | .closure a captures, σ, _, _, hL, hσ => by unfold eval; exact ⟨hσ, .refl σ, by rw [in_closure]; exact capture_in hL⟩
  | .elements e, σ, hp, hE, hL, hσ => by unfold Exp.isPlain at hp; unfold eval; exact elementsOf_gives (eval_gives e hp hE hL hσ)
  | .childNodes args, σ, hp, hE, hL, hσ => by unfold Exp.isPlain at hp; unfold eval; exact childNodesOf_gives (evalArgs_gives args hp hE hL hσ)
  | .asCompletion e, σ, hp, hE, hL, hσ => by unfold Exp.isPlain at hp; unfold eval; exact toCompletion_gives (eval_gives e hp hE hL hσ)
  | .parse e g, σ, hp, hE, hL, hσ => by
    unfold Exp.isPlain at hp; unfold eval
    exact parseValues_gives (andThen_gives (eval_gives e (both hp).1 hE hL hσ) fun τ hτ hl => andThen_gives (eval_gives g (both hp).2 (hl.around hE) (hl.in hL) hτ) fun υ hυ _ => nothing_gives hυ)
  | .earlyErrors e, σ, hp, hE, hL, hσ => by unfold Exp.isPlain at hp; unfold eval; exact earlyErrorsOf_gives (eval_gives e hp hE hL hσ)
  | .byValue p args, σ, hp, hE, hL, hσ => by
    unfold Exp.isPlain at hp; unfold eval
    have h := both hp; have h₁ := both h.1
    exact runPrimByValue_gives hE (evalArgs_gives args h.2 hE hL hσ) (by simpa using h₁.2) (by simpa using h₁.1)
  | .same how a b, σ, hp, hE, hL, hσ => by
    unfold Exp.isPlain at hp; unfold eval
    have h := both hp
    have seen {e : Exp} {τ : M.Store} (he : (isFieldOfLocal e || e.isPlain G.V.hides) = true) (hτ : G.Good τ) (hv : e.isPlain G.V.hides = true → G.Gives τ (eval E L e τ)) : G.Keeps τ (eval E L e τ) := by
      rw [Bool.or_eq_true] at he
      exact he.elim (fieldOfLocal_keeps · hτ) fun h => (hv h).keeps
    exact compareTwoValues_gives (andThen_keeps (seen h.1 hσ fun hp => eval_gives a hp hE hL hσ) fun τ hg =>
      andThen_keeps (seen h.2 hg.1 fun hp => eval_gives b hp (hg.2.around hE) (hg.2.in hL) hg.1) fun υ hg => nothing_keeps hg.1)

theorem evalAll_gives : ∀ (es : List Exp) {σ : M.Store}, allPlain G.V.hides es = true → G.Around σ E → G.Here σ L → G.Good σ → G.Gives σ (evalAll E L es σ)
  | [], σ, _, _, _, hσ => by unfold evalAll; exact nothing_gives hσ
  | e :: es, σ, hp, hE, hL, hσ => by
    unfold allPlain at hp; unfold evalAll
    exact andThen_gives (eval_gives e (both hp).1 hE hL hσ) fun τ hτ hl => evalAll_gives es (both hp).2 (hl.around hE) (hl.in hL) hτ

theorem evalArgs_gives : ∀ (es : List Exp) {σ : M.Store}, allPlain G.V.hides es = true → G.Around σ E → G.Here σ L → G.Good σ → G.Gives σ (evalArgs E L es σ)
  | [], σ, _, _, _, hσ => by unfold evalArgs; exact nothing_gives hσ
  | e :: es, σ, hp, hE, hL, hσ => by
    unfold allPlain at hp
    have rest := fun τ hτ (hl : G.Later σ τ) => evalArgs_gives es (both hp).2 (hl.around hE) (hl.in hL) hτ
    have first := eval_gives e (both hp).1 hE hL hσ
    unfold evalArgs
    split
    · next heq => cases heq
    · next heq => cases heq; exact prependTo_gives (rest _ hσ (.refl _)) (local_in hL)
    · next heq => cases heq; exact andThen_gives first rest

end

/-! ## Conditions -/

section
variable {X : Type} {r : Res M (Value M)} {s : Res M (List (Value M))} {b : Res M Bool}

theorem ofExcept_keeps {x : Except Fault Bool} (hσ : G.Good σ) : G.Keeps σ (Res.ofExcept σ x) := by
  unfold Res.ofExcept
  split
  · exact ⟨hσ, .refl σ⟩
  · exact ⟨hσ, .refl σ⟩

theorem about_keeps {f : Value M → M.Store → Except Fault Bool} (h : G.Gives σ r) : G.Keeps σ (about f r) := by
  cases r with
  | ok v τ => exact (ofExcept_keeps h.1).before h.2.1
  | fail => exact h

/-- What is asked of values is a truth value, so they need not be followed. -/
theorem aboutAll_keeps {f : List (Value M) → M.Store → Except Fault Bool} (h : G.Keeps σ s) : G.Keeps σ (aboutAll f s) := by
  cases s with
  | ok v τ => exact (ofExcept_keeps h.1).before h.2
  | fail => exact h

theorem negate_keeps (h : G.Keeps σ b) : G.Keeps σ (negate b) := by cases b <;> exact h

theorem ifTrue_keeps {c : M.Store → Res M Bool} (h : G.Keeps σ b) (hc : ∀ τ, G.Goes σ τ → G.Keeps τ (c τ)) : G.Keeps σ (ifTrue c b) := by
  cases b with
  | ok v τ =>
    cases v with
    | true => exact (hc τ h).before h.2
    | false => exact h
  | fail => exact h

theorem ifFalse_keeps {c : M.Store → Res M Bool} (h : G.Keeps σ b) (hc : ∀ τ, G.Goes σ τ → G.Keeps τ (c τ)) : G.Keeps σ (ifFalse c b) := by
  cases b with
  | ok v τ =>
    cases v with
    | true => exact h
    | false => exact (hc τ h).before h.2
  | fail => exact h

/-- Two values that are compared. -/
theorem seen_keeps {a b : Exp} (ha : isSeen G.V.hides a = true) (hb : isSeen G.V.hides b = true) (hE : G.Around σ E) (hL : G.Here σ L) (hσ : G.Good σ) : G.Keeps σ (evalAll E L [a, b] σ) := by
  have seen {e : Exp} {τ : M.Store} (he : isSeen G.V.hides e = true) (hE : G.Around τ E) (hL : G.Here τ L) (hτ : G.Good τ) : G.Keeps τ (eval E L e τ) := by
    unfold isSeen at he
    rw [Bool.or_eq_true] at he
    exact he.elim (fieldOfLocal_keeps · hτ) fun h => (eval_gives e h hE hL hτ).keeps
  rw [evalAll]
  refine andThen_keeps (seen ha hE hL hσ) fun τ hg => ?_
  rw [evalAll]
  refine andThen_keeps (seen hb (hg.2.around hE) (hg.2.in hL) hg.1) fun υ hg => ?_
  rw [evalAll]; exact nothing_keeps hg.1

end

mutual

/-- A condition changes nothing that it can't get to. -/
theorem test_keeps : ∀ (c : Test) {σ : M.Store}, c.isPlain G.V.hides = true → G.Around σ E → G.Here σ L → G.Good σ → G.Keeps σ (test E L c σ)
  | .is a b, σ, hp, hE, hL, hσ => by unfold Test.isPlain at hp; unfold test; exact aboutAll_keeps (seen_keeps (both hp).1 (both hp).2 hE hL hσ)
  | .compare _ a b, σ, hp, hE, hL, hσ | .compareByValue _ a b, σ, hp, hE, hL, hσ | .containsByValue a b, σ, hp, hE, hL, hσ | .contains a b, σ, hp, hE, hL, hσ => by
    unfold Test.isPlain at hp; unfold test
    exact aboutAll_keeps (evalAll_gives [a, b] (by unfold allPlain allPlain allPlain; rw [(both hp).1, (both hp).2]; rfl) hE hL hσ).keeps
  | .isOneOf a bs, σ, hp, hE, hL, hσ | .isByValue a bs, σ, hp, hE, hL, hσ => by
    unfold Test.isPlain at hp; unfold test
    exact aboutAll_keeps (evalAll_gives (a :: bs) (by unfold allPlain; exact hp) hE hL hσ).keeps
  | .isA a _, σ, hp, hE, hL, hσ | .hasField a _, σ, hp, hE, hL, hσ | .hasSlot a _, σ, hp, hE, hL, hσ | .hasInternalMethod a _, σ, hp, hE, hL, hσ
  | .isInstanceOf a _, σ, hp, hE, hL, hσ | .isAByValue a _, σ, hp, hE, hL, hσ => by unfold Test.isPlain at hp; unfold test; exact about_keeps (eval_gives a hp hE hL hσ)
  | .isPresent a, σ, hp, hE, hL, hσ => by
    unfold Test.isPlain at hp; unfold test
    exact aboutAll_keeps (evalArgs_gives [a] (by unfold allPlain allPlain; rw [hp]; rfl) hE hL hσ).keeps
  | .not c, σ, hp, hE, hL, hσ => by unfold Test.isPlain at hp; unfold test; exact negate_keeps (test_keeps c hp hE hL hσ)
  | .and cs, σ, hp, hE, hL, hσ => by unfold Test.isPlain at hp; unfold test; exact testAll_keeps cs hp hE hL hσ
  | .or cs, σ, hp, hE, hL, hσ => by unfold Test.isPlain at hp; unfold test; exact testAny_keeps cs hp hE hL hσ
  | .implies c d, σ, hp, hE, hL, hσ => by
    unfold Test.isPlain at hp; unfold test
    exact ifFalse_keeps (ifTrue_keeps (test_keeps c (both hp).1 hE hL hσ) fun τ hg => test_keeps d (both hp).2 (hg.2.around hE) (hg.2.in hL) hg.1) fun τ hg => ⟨hg.1, .refl τ⟩
  | .pred p es, σ, hp, hE, hL, hσ => by unfold Test.isPlain at hp; unfold test; exact aboutAll_keeps (evalAll_gives es hp hE hL hσ).keeps

theorem testAll_keeps : ∀ (cs : List Test) {σ : M.Store}, allPlainTests G.V.hides cs = true → G.Around σ E → G.Here σ L → G.Good σ → G.Keeps σ (testAll E L cs σ)
  | [], σ, _, _, _, hσ => by unfold testAll; exact ⟨hσ, .refl σ⟩
  | c :: cs, σ, hp, hE, hL, hσ => by
    unfold allPlainTests at hp; unfold testAll
    exact ifTrue_keeps (test_keeps c (both hp).1 hE hL hσ) fun τ hg => testAll_keeps cs (both hp).2 (hg.2.around hE) (hg.2.in hL) hg.1

theorem testAny_keeps : ∀ (cs : List Test) {σ : M.Store}, allPlainTests G.V.hides cs = true → G.Around σ E → G.Here σ L → G.Good σ → G.Keeps σ (testAny E L cs σ)
  | [], σ, _, _, _, hσ => by unfold testAny; exact ⟨hσ, .refl σ⟩
  | c :: cs, σ, hp, hE, hL, hσ => by
    unfold allPlainTests at hp; unfold testAny
    exact ifFalse_keeps (test_keeps c (both hp).1 hE hL hσ) fun τ hg => testAny_keeps cs (both hp).2 (hg.2.around hE) (hg.2.in hL) hg.1

end

/-! ## Searches -/

/-- What a search finds goes no further. -/
def Finds (G : Reach M) (σ : M.Store) : Res M (Option (Value M)) → Prop
  | .ok x τ => G.Goes σ τ ∧ ∀ v, x = some v → G.In τ v
  | .fail _ τ => G.Goes σ τ

/-- The same of a search that says where it was. -/
def Comes {X : Type} (G : Reach M) (σ : M.Store) : Res M (X × Locals M) → Prop
  | .ok x τ => G.Goes σ τ ∧ G.Here τ x.2
  | .fail _ τ => G.Goes σ τ

theorem Finds.before {r : Res M (Option (Value M))} (h : G.Finds τ r) (hl : G.Later σ τ) : G.Finds σ r := by
  cases r with
  | ok x υ => exact ⟨⟨h.1.1, hl.trans h.1.2⟩, h.2⟩
  | fail => exact ⟨h.1, hl.trans h.2⟩

theorem Comes.before {X : Type} {r : Res M (X × Locals M)} (h : G.Comes τ r) (hl : G.Later σ τ) : G.Comes σ r := by
  cases r with
  | ok x υ => exact ⟨⟨h.1.1, hl.trans h.1.2⟩, h.2⟩
  | fail => exact ⟨h.1, hl.trans h.2⟩

theorem integers_in {d : Bool} : ∀ {n : Nat} {a : Int}, G.In σ (Val.integers d a n : List (Value M))
  | 0, _ => by rw [Val.integers, in_nil]; trivial
  | n + 1, a => by rw [Val.integers, in_cons, in_math]; exact ⟨trivial, integers_in⟩

theorem allElements_gives {r : Res M (Value M)} (h : G.Gives σ r) : G.Gives σ (allElements r) := by
  cases r with
  | ok v τ =>
    obtain ⟨hτ, hl, hv⟩ := h
    refine Gives.before ?_ hl
    unfold allElements
    cases v <;> first | exact ⟨hτ, .refl τ⟩ | (rw [in_rest] at hv; exact ⟨hτ, .refl τ, hv⟩) | skip
    simp only
    split
    · exact ⟨hτ, .refl τ, integers_in⟩
    · exact ⟨hτ, .refl τ⟩
  | fail => trivial

section
variable {c : Test} {x : Nat} (hc : c.isPlain G.V.hides = true)
include hc

theorem seek_finds {wanted : Bool} : ∀ {vs : List (Value M)} {L : Locals M} {σ : M.Store}, G.Around σ E → G.Here σ L → G.Good σ → G.In σ vs → G.Finds σ (seek E c x wanted vs L σ)
  | [], L, σ, _, _, hσ, _ => ⟨⟨hσ, .refl σ⟩, nofun⟩
  | v :: vs, L, σ, hE, hL, hσ, hv => by
    rw [in_cons] at hv
    have hL := setLocal_in (i := x) hL hv.1
    have h := test_keeps (E := E) c hc hE hL hσ
    unfold seek
    simp only
    revert h
    cases test E (setLocal L x v) c σ with
    | ok b τ =>
      intro h
      have rest := (seek_finds (wanted := wanted) (h.2.around hE) (h.2.in hL) h.1 (h.2.in hv.2)).before h.2
      simp only
      split
      · exact ⟨h, fun w hw => by cases hw; exact h.2.in hv.1⟩
      · exact ⟨h, fun w hw => by cases hw; exact h.2.in hv.1⟩
      · exact rest
    | fail => intro _; trivial

theorem seekOne_finds : ∀ {vs : List (Value M)} {found : Option (Value M)} {L : Locals M} {σ : M.Store}, G.Around σ E → G.Here σ L → G.Good σ → G.In σ vs → (∀ v, found = some v → G.In σ v) →
    G.Finds σ (seekOne E c x vs found L σ)
  | [], found, L, σ, _, _, hσ, _, hf => ⟨⟨hσ, .refl σ⟩, hf⟩
  | v :: vs, found, L, σ, hE, hL, hσ, hv, hf => by
    rw [in_cons] at hv
    have hL := setLocal_in (i := x) hL hv.1
    have h := test_keeps (E := E) c hc hE hL hσ
    unfold seekOne
    simp only
    revert h
    cases test E (setLocal L x v) c σ with
    | ok b τ =>
      intro h
      have rest := fun found hf => (seekOne_finds (found := found) (h.2.around hE) (h.2.in hL) h.1 (h.2.in hv.2) hf).before h.2
      cases b with
      | true =>
        simp only
        split
        · exact ⟨h, nofun⟩
        · exact rest _ fun w hw => by cases hw; exact h.2.in hv.1
      | false => exact rest _ fun w hw => h.2.in (hf w hw)
    | fail => intro _; trivial

theorem lookFor_finds {what : Search} {xs : Exp} (hx : xs.isPlain G.V.hides = true) (hE : G.Around σ E) (hL : G.Here σ L) (hσ : G.Good σ) : G.Finds σ (lookFor E L what x xs c σ) := by
  have h := allElements_gives (eval_gives (.elements xs) hx hE hL hσ)
  unfold lookFor
  revert h
  cases allElements (eval E L (.elements xs) σ) with
  | ok vs τ =>
    intro h
    refine Finds.before ?_ h.2.1
    have hE := h.2.1.around hE
    have hL := h.2.1.in hL
    unfold find
    simp only
    split
    · exact seek_finds hc hE hL h.1 h.2.2
    · exact seek_finds hc hE hL h.1 h.2.2
    · exact seek_finds hc hE hL h.1 h.2.2
    · exact seekOne_finds hc hE hL h.1 h.2.2 nofun
  | fail => intro _; trivial

theorem seekFirst_comes : ∀ {vs : List (Value M)} {L : Locals M} {σ : M.Store}, G.Around σ E → G.Here σ L → G.Good σ → G.In σ vs → G.Comes σ (seekFirst E c x vs L σ)
  | [], L, σ, _, hL, hσ, _ => ⟨⟨hσ, .refl σ⟩, hL⟩
  | v :: vs, L, σ, hE, hL, hσ, hv => by
    rw [in_cons] at hv
    have hL := setLocal_in (i := x) hL hv.1
    have h := test_keeps (E := E) c hc hE hL hσ
    unfold seekFirst
    simp only
    revert h
    cases test E (setLocal L x v) c σ with
    | ok b τ =>
      intro h
      cases b with
      | true => exact ⟨h, h.2.in hL⟩
      | false => exact (seekFirst_comes (h.2.around hE) (h.2.in hL) h.1 (h.2.in hv.2)).before h.2
    | fail => intro _; trivial

theorem lookForFirst_comes {rest : Nat} {xs : Exp} (hx : xs.isPlain G.V.hides = true) (hE : G.Around σ E) (hL : G.Here σ L) (hσ : G.Good σ) : G.Comes σ (lookForFirst E L x rest xs c σ) := by
  have h := eval_gives (.elements xs) hx hE hL hσ
  unfold lookForFirst
  revert h
  cases eval E L (.elements xs) σ with
  | ok v τ =>
    intro h
    refine Comes.before ?_ h.2.1
    have hE := h.2.1.around hE
    have hL := h.2.1.in hL
    unfold goToFirst
    simp only
    split
    · next vs left hi =>
      have ⟨hvs, hleft⟩ : G.In τ vs ∧ G.In τ left := by
        have hv := h.2.2
        cases v <;> first | (cases hi; done) | (cases hi; first | (rw [in_rest] at hv; exact ⟨hv, by rw [in_rest, in_nil]; trivial⟩) | exact ⟨integers_in, by rw [in_interval]; trivial⟩)
      have hs := seekFirst_comes (c := c) (x := x) hc hE hL h.1 hvs
      revert hs
      cases seekFirst E c x vs L τ with
      | ok y υ => intro hs; exact ⟨hs.1, setLocal_in hs.2 (hs.1.2.in hleft)⟩
      | fail => intro _; trivial
    · exact ⟨h.1, .refl τ⟩
  | fail => intro _; trivial

omit hc in
theorem visit_in {v w rest : Value M} (hv : G.In σ v) (h : v.visit = some (some (w, rest))) : G.In σ w ∧ G.In σ rest := by
  unfold Val.visit at h
  split at h
  · cases h; rw [in_rest, in_cons] at hv; rw [in_rest]; exact hv
  · cases h
  · cases h; rw [in_math, in_interval]; exact ⟨trivial, trivial⟩
  · cases h
  · cases h

theorem seekNext_comes {r : Nat} : ∀ {most : Nat} {L : Locals M} {σ : M.Store}, G.Around σ E → G.Here σ L → G.Good σ → G.Comes σ (seekNext E c x r most L σ)
  | 0, L, σ, _, hL, hσ => ⟨⟨hσ, .refl σ⟩, hL⟩
  | most + 1, L, σ, hE, hL, hσ => by
    unfold seekNext
    split
    · next v rest hv =>
      have hv := visit_in (local_in hL) hv
      have hL := setLocal_in (i := x) (setLocal_in (i := r) hL hv.2) hv.1
      have h := test_keeps (E := E) c hc hE hL hσ
      simp only
      revert h
      cases test E (setLocal (setLocal L r rest) x v) c σ with
      | ok b τ =>
        intro h
        cases b with
        | true => exact ⟨h, h.2.in hL⟩
        | false => exact (seekNext_comes (h.2.around hE) (h.2.in hL) h.1).before h.2
      | fail => intro _; trivial
    · exact ⟨⟨hσ, .refl σ⟩, hL⟩
    · exact ⟨hσ, .refl σ⟩

end

end Ecma.Machine.Addresses.Reach
