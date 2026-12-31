import EcmaEngine.DateProgram
import EcmaEngine.VariableCorrect

/-!
# The variables of a loop's next turn

`for (let i = 0; …; …)` has variables of its own in each turn: CreatePerIterationEnvironment (§14.7.4.4) makes a new Environment Record, gives it the variables of the one before with their values,
and goes on with it. `startTurn` makes the same store as these steps, address for address, whether an Environment Record has a list of resources (the texts after ES2026) or not.
-/

namespace EcmaEngine.ShortcutCorrect.Turns

open Ecma Ecma.Machine KernelTest
open EcmaEngine.ListCorrect (MakesList makesList_of)
open EcmaEngine.ShortcutCorrect.Dates (eval_field test_is eval_var eval_prim evalArgs_one args_var test_not)
open EcmaEngine.ShortcutCorrect.Variables (HasVariables test_binding get_binding kind_of kinds methods)

variable {M : Model} {H : HostOps M} {P : Machine.Program} {σ σ' σ'' : M.Store} {cx : List Ref} {ag : Ref} {K : List (Frame M.toSorts) → Prop}

/-- A program has the steps of ES2026 for the next turn of a loop, and makes a declarative Environment Record as ES2026 does or as the texts after it. -/
structure HasTurns (P : Machine.Program) : Prop where
  steps : ∀ a ∈ turning, P.def? a = (Es2026.def? a).map Def.plain
  environments : P.def? n%"NewDeclarativeEnvironment" = (Es2026.def? n%"NewDeclarativeEnvironment").map Def.plain ∨
    P.def? n%"NewDeclarativeEnvironment" = (Later.def? n%"NewDeclarativeEnvironment").map Def.plain
  variables : HasVariables P

theorem HasTurns.fetch (has : HasTurns P) {a : AlgId} (ha : a ∈ turning) (pc : Nat) : Machine.fetch P a pc = Machine.fetch Es2026 a pc := fetch_same (has.steps a ha) pc

/-! ## The store -/

theorem kept_there {r : Ref} (hk : Keeps σ σ') (h : M.contents σ r ≠ .none M.toSorts) : M.contents σ' r ≠ .none M.toSorts := by rw [hk r h]; exact h

theorem kind_there {r : Ref} {k : Name} (h : M.kind σ r = some k) : M.kind σ r ≠ none := by rw [h]; exact nofun

theorem contents_there {r : Ref} {k : Name} (h : M.kind σ r = some k) : M.contents σ r ≠ .none M.toSorts := fun e => by
  rw [show M.kind σ r = none from congrArg Contents.kind e] at h; cases h

/-- What a write at a new address leaves as it was. -/
theorem kept_binding (h : Keeps σ σ') {r : Ref} (new : M.contents σ r = .none M.toSorts) (hr : M.kind σ' r ≠ none) (n : M.Str) (b : Binding M.toSorts) : Keeps σ (M.setBinding σ' r n b) := fun x hx => by
  rw [M.laws.setBinding_eq σ' r n b hr x, ite_eq_right (by rintro rfl; exact hx new)]; exact h x hx

theorem kept_field (h : Keeps σ σ') {r : Ref} (new : M.contents σ r = .none M.toSorts) (hr : M.kind σ' r ≠ none) (f : Name) (v : Value M) : Keeps σ (M.setField σ' r f v) := fun x hx => by
  rw [M.laws.setField_eq σ' r f v hr x, ite_eq_right (by rintro rfl; exact hx new)]; exact h x hx

theorem kind_setBinding {r : Ref} (hr : M.kind σ r ≠ none) (n : M.Str) (b : Binding M.toSorts) : M.kind (M.setBinding σ r n b) r = M.kind σ r := by
  show (M.contents _ r).kind = _
  rw [M.laws.setBinding_eq σ r n b hr r, ite_eq_left rfl]; rfl

theorem binding_setBinding {r : Ref} (hr : M.kind σ r ≠ none) (n m : M.Str) (b : Binding M.toSorts) :
    M.binding (M.setBinding σ r n b) r m = if M.strIs m n then some b else M.binding σ r m := by
  show (M.contents _ r).binding m = _
  rw [M.laws.setBinding_eq σ r n b hr r, ite_eq_left rfl]

theorem strIs_self (n : M.Str) : M.strIs n n = true := (M.laws.strIs_iff n n).2 rfl

/-! ## A new Environment Record (§9.1.2.2) -/

/-- What is known of a new Environment Record: nothing was at its address, it has no variables, and everything else is as it was. -/
structure IsNew (σ : M.Store) (r : Ref) (σ' : M.Store) : Prop where
  new : M.contents σ r = .none M.toSorts
  kind : M.kind σ' r = some n%"Declarative Environment Record"
  bindings : ∀ n, M.binding σ' r n = none
  keeps : Keeps σ σ'

theorem newEnvironment_is (b : Bool) (σ : M.Store) (outer : Value M) : IsNew σ (newEnvironment b σ outer).1 (newEnvironment b σ outer).2 := by
  let r := (M.alloc σ n%"Declarative Environment Record" []).1
  let σ₁ := (M.alloc σ n%"Declarative Environment Record" []).2
  let σ₂ := M.setField σ₁ r n%"OuterEnv" outer
  have new : M.contents σ r = .none M.toSorts := M.laws.alloc_new ..
  have made : M.contents σ₁ r = { Contents.none M.toSorts with kind := some n%"Declarative Environment Record" } := (M.laws.alloc_contents σ n%"Declarative Environment Record" [] _).trans (ite_eq_left rfl)
  have kind₁ : M.kind σ₁ r = some n%"Declarative Environment Record" := congrArg Contents.kind made
  have k₁ : Keeps σ σ₁ := fun x hx => (M.laws.alloc_contents σ n%"Declarative Environment Record" [] x).trans (ite_eq_right (by rintro rfl; exact hx new))
  have at₂ : M.contents σ₂ r = _ := (M.laws.setField_eq σ₁ r n%"OuterEnv" outer (kind_there kind₁) r).trans (ite_eq_left rfl)
  have kind₂ : M.kind σ₂ r = some n%"Declarative Environment Record" := (congrArg Contents.kind at₂).trans kind₁
  have none₂ : ∀ n, M.binding σ₂ r n = none := fun n => (congrArg (fun c => Contents.binding c n) at₂).trans (congrArg (fun c => Contents.binding c n) made)
  have k₂ : Keeps σ σ₂ := kept_field k₁ new (kind_there kind₁) _ _
  cases b with
  | false => exact ⟨new, kind₂, none₂, k₂⟩
  | true =>
    let l := (M.alloc σ₂ n%"List" []).1
    let σ₃ := M.setElems (M.alloc σ₂ n%"List" []).2 l []
    have list : MakesList σ₂ σ₃ l [] := makesList_of (M.laws.setElems_eq _ _ [])
    have k₃ : Keeps σ₂ σ₃ := .list list
    have same := k₃ r (contents_there kind₂)
    have kind₃ : M.kind σ₃ r = some n%"Declarative Environment Record" := (congrArg Contents.kind same).trans kind₂
    have at₄ : M.contents (M.setField σ₃ r n%"DisposableResourceStack" (.list l)) r = _ := (M.laws.setField_eq σ₃ r n%"DisposableResourceStack" (.list l) (kind_there kind₃) r).trans (ite_eq_left rfl)
    exact ⟨new, (congrArg Contents.kind at₄).trans kind₃, fun n => (congrArg (fun c => Contents.binding c n) at₄).trans ((congrArg (fun c => Contents.binding c n) same).trans (none₂ n)),
      kept_field (k₂.trans k₃) new (kind_there kind₃) _ _⟩

section
variable (has : HasTurns P)
include has

/-- NewDeclarativeEnvironment makes the store that `newEnvironment` has, in ES2026 and with the texts after it. -/
theorem new_environment {outer : Ref} : EndsIn P H cx ag σ n%"NewDeclarativeEnvironment" [.record outer] fun v σ' =>
    v = .record (newEnvironment (hasResources P) σ (.record outer)).1 ∧ σ' = (newEnvironment (hasResources P) σ (.record outer)).2 := by
  rcases has.environments with h | h
  · have none : hasResources P = false := by unfold hasResources; rw [h]; rfl
    have at_ : ∀ pc, Machine.fetch P n%"NewDeclarativeEnvironment" pc = Machine.fetch Es2026 n%"NewDeclarativeEnvironment" pc := fetch_same h
    rw [none]
    exact ⟨_, h, rfl, rfl, .eval (at_ 0) (fun E _ => rfl) (.put (at_ 1) (fun E _ => rfl) (.ret (at_ 2) (fun E _ => rfl) ⟨rfl, rfl⟩))⟩
  · have some_ : hasResources P = true := by unfold hasResources; rw [h]; rfl
    have at_ : ∀ pc, Machine.fetch P n%"NewDeclarativeEnvironment" pc = Machine.fetch Later n%"NewDeclarativeEnvironment" pc := fetch_same h
    rw [some_]
    exact ⟨_, h, rfl, rfl, .eval (at_ 0) (fun E _ => rfl) (.put (at_ 1) (fun E _ => rfl) (.put (at_ 2) (fun E _ => rfl) (.ret (at_ 3) (fun E _ => rfl) ⟨rfl, rfl⟩)))⟩

/-! ## A variable (§9.1.1.1.2, §9.1.1.1.4) -/

theorem create_binding {r : Ref} {n : M.Str} (hb : M.binding σ r n = none) : EndsIn P H cx ag σ n%"Declarative Environment Record.CreateMutableBinding" [.record r, .str n, .bool false] fun v σ' =>
    v = .normal (.enum n%"unused") ∧ σ' = M.setBinding σ r n (.uninitialized true false false) := by
  have at_ := has.fetch (a := n%"Declarative Environment Record.CreateMutableBinding") (by decide)
  refine ⟨_, has.steps n%"Declarative Environment Record.CreateMutableBinding" (by decide), rfl, rfl, .assert (at_ 0) (fun E _ => test_not (b := false) ?_)
    (.act (at_ 1) (vs := [.record r, .str n, .bool false]) (fun E _ => rfl) (fun E _ => rfl) (.ret (at_ 2) (fun E _ => rfl) ⟨rfl, rfl⟩))⟩
  show Res.ok (M.binding σ r n).isSome σ = _
  rw [hb]; rfl

theorem initialize_binding {r : Ref} {n : M.Str} {m s d : Bool} {v : LanguageValue M.toSorts} (hr : M.kind σ r ≠ none) (hb : M.binding σ r n = some (.uninitialized m s d)) :
    EndsIn P H cx ag σ n%"Declarative Environment Record.InitializeBinding" [.record r, .str n, v.val] fun w σ' => w = .normal (.enum n%"unused") ∧ σ' = M.setBinding σ r n (.direct v m s d) := by
  have at_ := has.fetch (a := n%"Declarative Environment Record.InitializeBinding") (by decide)
  refine ⟨_, has.steps n%"Declarative Environment Record.InitializeBinding" (by decide), rfl, rfl,
    .assert (at_ 0) (fun E _ => test_binding (f := fun | .uninitialized .. => true | _ => false) (fun _ => rfl) rfl rfl hb)
      (.act (at_ 1) (vs := [.record r, .str n, v.val]) (σ' := M.setBinding σ r n (.direct v m s d)) (fun E _ => rfl) (fun E _ => ?_)
        (.act (at_ 2) (vs := [.record r, .str n]) (σ' := M.setBinding σ r n (.direct v m s d)) (fun E _ => rfl) (fun E _ => ?_) (.ret (at_ 3) (fun E _ => rfl) ⟨rfl, rfl⟩)))⟩
  · show (match v.val.language?, M.binding σ r n with
      | some v, some (.direct _ m s d) | some v, some (.uninitialized m s d) => Acted.ok (M.setBinding σ r n (.direct v m s d)) cx
      | none, _ => _
      | _, _ => _) = _
    rw [hb, Val.language?_eq_some.2 rfl]
  · show (match M.binding (M.setBinding σ r n (.direct v m s d)) r n with | some (.uninitialized ..) => _ | some _ => Acted.ok (M.setBinding σ r n (.direct v m s d)) cx | none => _) = _
    rw [binding_setBinding hr, strIs_self]; rfl

/-! ## All of them (§14.7.4.4) -/

omit has in
theorem isNew_says {n : M.Str} : ∀ {bs : List (M.Str × LanguageValue M.toSorts)}, isNew n bs = true → ∀ p ∈ bs, M.strIs p.1 n = false
  | [], _, _, h => absurd h List.not_mem_nil
  | (m, v) :: bs, hn, p, h => by
    unfold isNew at hn
    split at hn
    · cases hn
    · next hm =>
      rcases List.mem_cons.1 h with rfl | h
      · exact hm
      · exact isNew_says hn p h

/-- The loop, and the step behind it: `r` is the new Environment Record, `last` the one before. -/
theorem copied {context r last : Ref} {others : List Ref} {σ₀ : M.Store} (hd : isDeclarative σ₀ last = true) (new : M.contents σ₀ r = .none M.toSorts) :
    ∀ (ns : List (Value M)) (bs : List (M.Str × LanguageValue M.toSorts)) (τ : M.Store) (L : Locals M), valuesIn σ₀ last ns = some bs → areNew bs = true →
      (∀ p ∈ bs, M.binding τ r p.1 = none) → Keeps σ₀ τ → M.kind τ r = some n%"Declarative Environment Record" → L.size = 8 → local? L 1 = .record last → local? L 3 = .record r → local? L 6 = .rest ns →
      Ends P H (context :: others) ag K τ n%"CreatePerIterationEnvironment" 6 L fun v σ' =>
        v = .normal (.enum n%"unused") ∧ σ' = M.setField (makeVariables r bs τ) context n%"LexicalEnvironment" (.record r) := by
  intro ns
  have at_ := has.fetch (a := n%"CreatePerIterationEnvironment") (by decide)
  obtain ⟨k, hk', hr⟩ := kind_of hd
  have there := contents_there hr
  induction ns with
  | nil =>
    intro bs τ L hv fresh free hk kind hs h1 h3 h6
    cases hv
    refine .past (at_ 6) (by rw [h6]; rfl) (.act (at_ 14) (vs := [.record context, .enum n%"LexicalEnvironment", .record r]) (σ' := M.setField τ context n%"LexicalEnvironment" (.record r)) (fun E hE => ?_)
      (fun E _ => rfl) (.ret (at_ 15) (fun E _ => rfl) ⟨rfl, rfl⟩))
    refine evalArgs_one (v := .record context) (σ' := τ) ?_ (evalArgs_one (σ' := τ) rfl ?_)
    · show Prim.runningContext E [] τ = _
      unfold Prim.runningContext; rw [hE.context]; rfl
    · show prependTo (local? L 3) (.ok [] τ) = _; rw [h3]; rfl
  | cons x ns ih =>
    intro bs τ L hv fresh free hk kind hs h1 h3 h6
    unfold valuesIn at hv
    split at hv
    · next e => cases e
    · next n ns' e =>
      cases e
      split at hv
      · next v m st d rest hb hrest =>
        cases hv
        unfold areNew at fresh
        split at fresh
        case h_2 => cases fresh
        next hnew =>
        have hr' : M.kind τ r ≠ none := kind_there kind
        have L4 : local? (setLocal (setLocal L 6 (.rest ns)) 4 (.str n)) 4 = .str n := by locals
        have L3 : local? (setLocal (setLocal L 6 (.rest ns)) 4 (.str n)) 3 = .record r := by locals
        have L1 : local? (setLocal (setLocal L 6 (.rest ns)) 4 (.str n)) 1 = .record last := by locals
        have methodOf {m : Name × AlgId} (hm : m ∈ methods) : schemaMethod P m.1 8 n%"Declarative Environment Record" = some m.2 := has.variables.methods _ (by decide) m hm
        refine .next (at_ 6) (v := .str n) (w := .rest ns) (by rw [h6]; rfl) (.method (at_ 7) (vs := [.str n, .bool false]) (fun E _ => ?_) kind (methodOf (m := (n%"CreateMutableBinding", _)) (by decide))
          (create_binding has (free (n, v) List.mem_cons_self)) fun w τ₁ ⟨e, k₁⟩ => ?_)
        · exact args_var L3 (args_var L4 rfl)
        subst e
        have kind₁ : M.kind τ₁ r = some n%"Declarative Environment Record" := by rw [k₁, kind_setBinding hr']; exact kind
        have keeps₁ : Keeps σ₀ τ₁ := by rw [k₁]; exact kept_binding hk new hr' _ _
        have there₁ : M.binding τ₁ last n = some (.direct v m st d) := (congrArg (fun c => Contents.binding c n) (keeps₁ last there)).trans hb
        refine .must (v := .enum n%"unused") (at_ 8) (by locals) (.method (at_ 9) (vs := [.str n, .bool true]) (fun E _ => ?_) ((congrArg Contents.kind (keeps₁ last there)).trans hr)
          (has.variables.methods k hk' (n%"GetBindingValue", _) (by decide)) (get_binding has.variables there₁) fun w τ₂ ⟨e, k₂⟩ => ?_)
        · exact args_var (by locals) (args_var (by locals) rfl)
        subst e; replace k₂ := k₂.symm; subst k₂
        refine .unwrap (v := v.val) (at_ 10) (by locals) (.method (at_ 11) (vs := [.str n, v.val]) (fun E _ => ?_) kind₁ (methodOf (m := (n%"InitializeBinding", _)) (by decide))
          (initialize_binding has (v := v) (m := true) (s := false) (d := false) (kind_there kind₁) ?_) fun w τ₃ ⟨e, k₃⟩ => ?_)
        · exact args_var (by locals) (args_var (by locals) (args_var (by locals) rfl))
        · rw [k₁, binding_setBinding hr', strIs_self]; rfl
        subst e
        refine .must (v := .enum n%"unused") (at_ 12) (by locals) (.loop (at_ 13) ?_)
        have same : makeVariables r ((n, v) :: rest) τ = makeVariables r rest τ₃ := by rw [k₃, k₁]; rfl
        rw [same]
        have hr₁ : M.kind τ₁ r ≠ none := kind_there kind₁
        refine ih rest τ₃ _ hrest fresh (fun p hp => ?_) ?_ ?_ (by simp only [size_setLocal, hs]) (by locals) (by locals) (by locals)
        · have ne := isNew_says hnew p hp
          rw [k₃, binding_setBinding hr₁, k₁, binding_setBinding hr', ne]
          exact free p (List.mem_cons_of_mem _ hp)
        · rw [k₃]; exact kept_binding keeps₁ new hr₁ _ _
        · rw [k₃, kind_setBinding hr₁]; exact kind₁
      · cases hv
    · cases hv

omit has in
/-- What `nextTurn` has found. -/
theorem nextTurn_is {context names outer : Ref} {bs : List (M.Str × LanguageValue M.toSorts)} (h : nextTurn σ context names = some (bs, outer)) :
    ∃ last, M.field σ context n%"LexicalEnvironment" = .record last ∧ isDeclarative σ last = true ∧ valuesIn σ last (M.elems σ names) = some bs ∧ M.field σ last n%"OuterEnv" = .record outer ∧
      areNew bs = true := by
  unfold nextTurn at h
  split at h
  case h_2 => cases h
  next last hl =>
  split at h
  case h_2 => cases h
  next hd =>
  rw [Bool.and_eq_true] at hd
  split at h
  case h_2 => cases h
  next bs' outer' hv ho =>
  split at h
  · next hn => cases h; exact ⟨last, hl, hd.1, hv, ho, hn⟩
  · cases h

/-- CreatePerIterationEnvironment, when the loop has variables. -/
theorem next_turn {context names outer : Ref} {others : List Ref} {bs : List (M.Str × LanguageValue M.toSorts)} (hn : M.elems σ names ≠ []) (h : nextTurn σ context names = some (bs, outer)) :
    EndsIn P H (context :: others) ag σ n%"CreatePerIterationEnvironment" [.list names] fun v σ' => v = .normal (.enum n%"unused") ∧ σ' = startTurn P σ context outer bs := by
  have at_ := has.fetch (a := n%"CreatePerIterationEnvironment") (by decide)
  obtain ⟨last, hl, hd, hv, ho, fresh⟩ := nextTurn_is h
  have size : Nat.beq (M.length σ names) 0 = false := by
    rw [M.laws.length_eq]
    cases he : M.elems σ names with
    | nil => exact absurd he hn
    | cons => rfl
  refine ⟨_, has.steps n%"CreatePerIterationEnvironment" (by decide), rfl, rfl, .yes (at_ 0) (fun E _ => test_not (b := false) ?_) ?_⟩
  · show Res.ok (Nat.beq (M.length σ names) 0) σ = _; rw [size]
  refine .eval (at_ 1) (v := .record last) (σ' := σ) (fun E hE => ?_) (.eval (at_ 2) (v := .record outer) (σ' := σ) (fun E _ => eval_field rfl ho nofun) ?_)
  · refine (eval_prim (vs := [.record context, .enum n%"LexicalEnvironment"]) (evalArgs_one (σ' := σ) ?_ (evalArgs_one (σ' := σ) rfl rfl))).trans ?_
    · show Prim.runningContext E [] σ = _
      unfold Prim.runningContext; rw [hE.context]; rfl
    · show Prim.fieldOf σ context n%"LexicalEnvironment" = _
      unfold Prim.fieldOf; rw [hl]
  refine .assert (at_ 3) (fun E _ => test_not (b := false) (test_is (v := .record outer) (w := .null) rfl rfl)) (.gives (at_ 4) (vs := [.record outer]) (fun E _ => rfl) (new_environment has)
    fun v σ₁ ⟨e, k⟩ => ?_)
  subst e
  have made := newEnvironment_is (hasResources P) σ (.record outer)
  rw [← k] at made
  have there : M.elems σ₁ names = M.elems σ names := congrArg Contents.elems (made.keeps names fun e => hn (congrArg Contents.elems e))
  refine .eval (at_ 5) (v := .rest (M.elems σ names)) (σ' := σ₁) (fun E _ => ?_) ?_
  · show Res.ok (Val.rest (M.elems σ₁ names)) σ₁ = _; rw [there]
  refine (copied has hd made.new (M.elems σ names) bs σ₁ _ hv fresh (fun p _ => made.bindings p.1) made.keeps made.kind rfl rfl rfl rfl).imp fun v σ' ⟨e, k'⟩ => ⟨e, ?_⟩
  rw [k', k]; rfl

/-- The same, when it has none: nothing happens. -/
theorem no_variables {names : Ref} (hn : M.elems σ names = []) : EndsIn P H cx ag σ n%"CreatePerIterationEnvironment" [.list names] fun v σ' => v = .normal (.enum n%"unused") ∧ σ' = σ := by
  have at_ := has.fetch (a := n%"CreatePerIterationEnvironment") (by decide)
  refine ⟨_, has.steps n%"CreatePerIterationEnvironment" (by decide), rfl, rfl, .no (at_ 0) (fun E _ => test_not (b := true) ?_) (.ret (at_ 15) (fun E _ => rfl) ⟨rfl, rfl⟩)⟩
  show Res.ok (Nat.beq (M.length σ names) 0) σ = _
  rw [M.laws.length_eq, hn]; rfl

/-- spec 011 FR4, spec 002 FR3 (§14.7.4.4): where the function has the next turn of a loop, the steps return the same and leave the very same store. -/
theorem turns_are_the_steps {P' : Machine.Program} (hR : hasResources P' = hasResources P) {vs : List (Value M)} {v : Value M} (ha : Shortcut.copyVariables.answer P' cx ag vs σ = (some v, σ')) :
    StepsGive P H cx ag σ n%"CreatePerIterationEnvironment" vs v σ' := by
  unfold Shortcut.answer at ha
  simp only at ha
  split at ha
  case h_2 => cases ha
  next names context others =>
  split at ha
  · next he =>
    cases ha
    refine EndsIn.steps ((no_variables has he).imp fun w σ₁ ⟨e, k⟩ => ?_)
    subst e; subst k; exact .exactly
  · next he =>
    split at ha
    case h_2 => cases ha
    next bs outer hb =>
    cases ha
    refine EndsIn.steps ((next_turn has (by rw [he]; exact nofun) hb).imp fun w σ₁ ⟨e, k⟩ => ?_)
    subst e; subst k
    unfold startTurn; rw [hR]; exact .exactly
end

end EcmaEngine.ShortcutCorrect.Turns
