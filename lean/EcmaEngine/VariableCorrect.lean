import EcmaEngine.DateSteps
import EcmaEngine.Ends
import EcmaEngine.NameCorrect
import EcmaEngine.TailCorrect

/-!
# Variables: what the steps do when a declarative Environment Record has the name

`Ecma.Machine.environmentOf` goes from one Environment Record to the next one around it, and `variableOf` takes a Reference Record apart. Here the steps of
GetIdentifierReference (§9.1.2.1), GetValue and PutValue (§6.2.5.5, §6.2.5.6) are run, as ES2026 has them, and do the same.
-/

namespace EcmaEngine.ShortcutCorrect.Variables

open Ecma Ecma.Machine KernelTest
open EcmaEngine.ShortcutCorrect.Dates (eval_field test_is eval_var evalAll_cons eval_record test_not)

variable {M : Model} {H : HostOps M} {P : Machine.Program} {σ σ' σ'' : M.Store} {cx : List Ref} {ag : Ref} {K : List (Frame M.toSorts) → Prop}

/-! ## The program -/

/-- The kinds of Environment Records that a shortcut looks into. -/
def kinds : List Name := [n%"Declarative Environment Record", n%"Function Environment Record"]

/-- The methods that are called of them, and the algorithm that each is. -/
def methods : List (Name × AlgId) := [(n%"HasBinding", n%"Declarative Environment Record.HasBinding"),
  (n%"GetBindingValue", n%"Declarative Environment Record.GetBindingValue"), (n%"SetMutableBinding", n%"Declarative Environment Record.SetMutableBinding"),
  (n%"CreateMutableBinding", n%"Declarative Environment Record.CreateMutableBinding"), (n%"InitializeBinding", n%"Declarative Environment Record.InitializeBinding")]

/-- Whether the schema `k` is `schema` or a subclass of it, in a program (`isSubschema`). -/
def isBelow (P : Machine.Program) (schema : Name) : (fuel : Nat) → (k : Name) → Bool
  | 0, _ => false
  | fuel + 1, k => match Nat.beq k schema with
    | true => true
    | false => match P.schemas.find? k with
      | some { parent := some p, .. } => isBelow P schema fuel p
      | _ => false

theorem isSubschema_eq (E : Env M) (schema : Name) : ∀ (n : Nat) (k : Name), isSubschema E schema n k = isBelow E.prog schema n k
  | 0, _ => rfl
  | n + 1, k => by
    unfold isSubschema isBelow
    cases Nat.beq k schema with
    | true => rfl
    | false =>
      cases E.prog.schemas.find? k with
      | none => rfl
      | some s => obtain ⟨_, _ | p, _⟩ := s
                  · rfl
                  · exact isSubschema_eq E schema n p

/-- A program without shortcuts has the same schemas. -/
theorem schemaMethod_plain (P : Machine.Program) (m : Name) : ∀ (n : Nat) (k : Name), schemaMethod P.plain m n k = schemaMethod P m n k
  | 0, _ => rfl
  | n + 1, k => by
    unfold schemaMethod
    rw [show P.plain.schemas = P.schemas from rfl]
    cases P.schemas.find? k with
    | none => rfl
    | some s =>
      simp only
      cases find? m s.methods with
      | some a => rfl
      | none =>
        cases s.parent with
        | none => rfl
        | some p => exact schemaMethod_plain P m n p

theorem isBelow_plain (P : Machine.Program) (schema : Name) : ∀ (n : Nat) (k : Name), isBelow P.plain schema n k = isBelow P schema n k
  | 0, _ => rfl
  | n + 1, k => by
    unfold isBelow
    rw [show P.plain.schemas = P.schemas from rfl]
    cases Nat.beq k schema with
    | true => rfl
    | false =>
      cases P.schemas.find? k with
      | none => rfl
      | some s => obtain ⟨_, _ | p, _⟩ := s
                  · rfl
                  · exact isBelow_plain P schema n p

/-- A program has the steps of ES2026 for variables, and these methods for the Environment Records. -/
structure HasVariables (P : Machine.Program) : Prop where
  steps : ∀ a ∈ referring, P.def? a = (Es2026.def? a).map Def.plain
  methods : ∀ k ∈ kinds, ∀ m ∈ methods, schemaMethod P m.1 8 k = some m.2
  above : ∀ k ∈ kinds, isBelow P n%"Environment Record" 8 k = true

theorem HasVariables.fetch (has : HasVariables P) {a : AlgId} (ha : a ∈ referring) (pc : Nat) : Machine.fetch P a pc = Machine.fetch Es2026 a pc := fetch_same (has.steps a ha) pc

/-! ## The records -/

/-- An Environment Record with the methods of declarative ones. -/
theorem kind_of {r : Ref} (h : isDeclarative σ r = true) : ∃ k ∈ kinds, M.kind σ r = some k := by
  unfold isDeclarative at h
  split at h
  · next k hk =>
    rw [Bool.or_eq_true, Nat.beq_eq, Nat.beq_eq] at h
    exact ⟨k, by rcases h with rfl | rfl <;> decide, hk⟩
  · cases h

theorem isThere {r : Ref} (h : isDeclarative σ r = true) : M.contents σ r ≠ .none M.toSorts := fun e => by
  obtain ⟨k, _, hk⟩ := kind_of h
  rw [show M.kind σ r = none from congrArg Contents.kind e] at hk
  cases hk

/-- What `variableOf` has found: a Reference Record about a binding of an Environment Record. -/
structure IsVariable (σ : M.Store) (ref env : Ref) (n : M.Str) (strict : Bool) (b : Binding M.toSorts) : Prop where
  kind : M.kind σ ref = some n%"Reference Record"
  base : M.field σ ref n%"Base" = .record env
  name : M.field σ ref n%"ReferencedName" = .str n
  strict : M.field σ ref n%"Strict" = .bool strict
  declarative : isDeclarative σ env = true
  bound : M.binding σ env n = some b

theorem variableOf_is {ref env : Ref} {n : M.Str} {b : Binding M.toSorts} (h : variableOf σ ref = some (env, n, b)) : ∃ strict, IsVariable σ ref env n strict b := by
  unfold variableOf at h
  split at h
  · next k env' n' s hk hb hn hs =>
    split at h
    · next hc hv =>
      cases h
      rw [Bool.and_eq_true, Nat.beq_eq] at hc
      obtain ⟨rfl, hd⟩ := hc
      exact ⟨s, hk, hb, hn, hs, hd, hv⟩
    · cases h
  · cases h

/-- "`e` is a …", of a Record -/
theorem test_record {E : Env M} {L : Locals M} {e : Exp} {r : Ref} {schema : Name} {b : Bool} (he : eval E L e σ = .ok (.record r) σ)
    (hb : isRecordOf E σ schema (.record r) = b) : test E L (.isA e (.record schema)) σ = .ok b σ := by
  show isAOf E (.record schema) (eval E L e σ) = _
  rw [he]
  show Res.ok (isRecordOf E σ schema (.record r)) σ = _
  rw [hb]

theorem isRecordOf_eq {E : Env M} {r : Ref} {k schema : Name} (h : M.kind σ r = some k) (hs : Nat.beq schema n%"Record" = false) :
    isRecordOf E σ schema (.record r) = isSubschema E schema 8 k := by
  simp only [isRecordOf, h, hs]

theorem isReference {E : Env M} {r : Ref} (h : M.kind σ r = some n%"Reference Record") : isRecordOf E σ n%"Reference Record" (.record r) = true := by
  rw [isRecordOf_eq h rfl]; rfl

theorem isEnvironment (has : HasVariables P) {E : Env M} (hE : E.prog = P) {r : Ref} (h : isDeclarative σ r = true) :
    isRecordOf E σ n%"Environment Record" (.record r) = true := by
  obtain ⟨k, hk, hr⟩ := kind_of h
  rw [isRecordOf_eq hr rfl, isSubschema_eq, hE]; exact has.above k hk

/-! ## Asking what a Reference Record is about -/

section
variable (has : HasVariables P)
include has

/-- A reference to a variable is not unresolvable (§6.2.5.2). -/
theorem is_resolvable {ref env : Ref} (hb : M.field σ ref n%"Base" = .record env) :
    EndsIn P H cx ag σ n%"IsUnresolvableReference" [.record ref] fun v σ' => v = .bool false ∧ σ' = σ := by
  have at_ := has.fetch (a := n%"IsUnresolvableReference") (by decide)
  refine ⟨_, has.steps n%"IsUnresolvableReference" (by decide), rfl, rfl, .no (at_ 0) (fun E _ => ?_) (.ret (at_ 2) (fun _ _ => rfl) ⟨rfl, rfl⟩)⟩
  exact test_is (v := .record env) (w := .enum n%"unresolvable") (eval_field rfl hb nofun) rfl

/-- Nor is it one to a property (§6.2.5.1). -/
theorem is_no_property {ref env : Ref} (hb : M.field σ ref n%"Base" = .record env) (hd : isDeclarative σ env = true) :
    EndsIn P H cx ag σ n%"IsPropertyReference" [.record ref] fun v σ' => v = .bool false ∧ σ' = σ := by
  have at_ := has.fetch (a := n%"IsPropertyReference") (by decide)
  refine ⟨_, has.steps n%"IsPropertyReference" (by decide), rfl, rfl, .no (at_ 0) (fun E _ => ?_) (.yes (at_ 2) (fun E hE => ?_) (.ret (at_ 3) (fun _ _ => rfl) ⟨rfl, rfl⟩))⟩
  · exact test_is (v := .record env) (w := .enum n%"unresolvable") (eval_field rfl hb nofun) rfl
  · exact test_record (eval_field rfl hb nofun) (isEnvironment has hE.prog hd)

/-! ## The methods of a declarative Environment Record (§9.1.1.1) -/

theorem has_binding {env : Ref} {n : M.Str} : EndsIn P H cx ag σ n%"Declarative Environment Record.HasBinding" [.record env, .str n] fun v σ' =>
    v = .normal (.bool (M.binding σ env n).isSome) ∧ σ' = σ := by
  have at_ := has.fetch (a := n%"Declarative Environment Record.HasBinding") (by decide)
  refine ⟨_, has.steps n%"Declarative Environment Record.HasBinding" (by decide), rfl, rfl, .branch (at_ 0) (fun E _ => rfl) (fun h => ?_) fun h => ?_⟩
  · exact .ret (at_ 1) (fun _ _ => rfl) ⟨by rw [h], rfl⟩
  · exact .ret (at_ 2) (fun _ _ => rfl) ⟨by rw [h], rfl⟩

theorem get_binding {env : Ref} {n : M.Str} {s m st d : Bool} {v : LanguageValue M.toSorts} (hb : M.binding σ env n = some (.direct v m st d)) :
    EndsIn P H cx ag σ n%"Declarative Environment Record.GetBindingValue" [.record env, .str n, .bool s] fun w σ' => w = .normal v.val ∧ σ' = σ := by
  have at_ := has.fetch (a := n%"Declarative Environment Record.GetBindingValue") (by decide)
  refine ⟨_, has.steps n%"Declarative Environment Record.GetBindingValue" (by decide), rfl, rfl,
    .assert (at_ 0) (fun E _ => ?_) (.no (at_ 1) (fun E _ => ?_) (.ret (at_ 3) (fun E _ => ?_) ⟨rfl, rfl⟩))⟩
  · show Res.ok (M.binding σ env n).isSome σ = _
    rw [hb]; rfl
  · show Res.ofExcept σ (match M.binding σ env n with | some b => Except.ok _ | none => _) = _
    rw [hb]; rfl
  · show toCompletion (match M.binding σ env n with | some (.uninitialized ..) => _ | some (.direct v _ _ _) => Prim.pure v.val σ | _ => _) = _
    rw [hb]
    show toCompletion (.ok v.val σ) = _
    have := v.isLanguageValue
    cases hv : v.val <;> first | rfl | (rw [hv] at this; cases this)

omit has in
/-- What the steps say of a binding that is there: `f` of it. -/
theorem test_binding {E : Env M} {L : Locals M} {env : Ref} {n : M.Str} {b : Binding M.toSorts} {p : Notation.Pred} {f : Binding M.toSorts → Bool} {x y : Nat}
    (hp : ∀ args, predicate E σ p args = bindingIs f args σ) (hx : local? L x = .record env) (hy : local? L y = .str n) (hb : M.binding σ env n = some b) :
    test E L (.pred p [.var x, .var y]) σ = .ok (f b) σ := by
  show aboutAll (fun vs σ => predicate E σ p vs) (andThen (evalAll E L [.var y]) (readLocal (local? L x) σ)) = _
  rw [hx]
  show aboutAll (fun vs σ => predicate E σ p vs) (prependTo (.record env) (andThen (.ok []) (readLocal (local? L y) σ))) = _
  rw [hy]
  show Res.ofExcept σ (predicate E σ p [.record env, .str n]) = _
  rw [hp]
  show Res.ofExcept σ (match M.binding σ env n with | some b => Except.ok (f b) | none => _) = _
  rw [hb]; rfl

/-- A variable that is mutable gets the value (§9.1.1.1.5). -/
theorem set_binding {env : Ref} {n : M.Str} {s st d : Bool} {v w : LanguageValue M.toSorts} (hb : M.binding σ env n = some (.direct v true st d)) :
    EndsIn P H cx ag σ n%"Declarative Environment Record.SetMutableBinding" [.record env, .str n, w.val, .bool s] fun r σ' =>
      r = .normal (.enum n%"unused") ∧ σ' = M.setBinding σ env n (.direct w true st d) := by
  have at_ := has.fetch (a := n%"Declarative Environment Record.SetMutableBinding") (by decide)
  refine ⟨_, has.steps n%"Declarative Environment Record.SetMutableBinding" (by decide), rfl, rfl, .no (at_ 0) (fun E _ => ?_) ?_⟩
  · refine test_not (b := true) ?_
    show Res.ok (M.binding σ env n).isSome σ = _
    rw [hb]; rfl
  have written {L : Locals M} (h0 : local? L 0 = .record env) (h1 : local? L 1 = .str n) (h2 : local? L 2 = w.val) :
      Ends P H cx ag anywhere σ n%"Declarative Environment Record.SetMutableBinding" 10 L fun r σ' =>
        r = .normal (.enum n%"unused") ∧ σ' = M.setBinding σ env n (.direct w true st d) := by
    refine .no (at_ 10) (fun E _ => test_binding (f := fun | .uninitialized .. => true | _ => false) (fun _ => rfl) h0 h1 hb) ?_
    refine .yes (at_ 13) (fun E _ => test_binding (f := fun | .direct _ m _ _ | .uninitialized m _ _ => m | _ => false) (fun _ => rfl) h0 h1 hb) ?_
    refine .act (at_ 14) (vs := [.record env, .str n, w.val]) (σ' := M.setBinding σ env n (.direct w true st d)) (fun E _ => ?_) (fun E _ => ?_)
      (.jump (at_ 15) (.ret (at_ 19) (fun _ _ => rfl) ⟨rfl, rfl⟩))
    · show prependTo (local? L 0) (prependTo (local? L 1) (prependTo (local? L 2) (.ok [] σ))) = _
      rw [h0, h1, h2]; rfl
    · show (match w.val.language?, M.binding σ env n with
        | some v, some (.direct _ m s d) | some v, some (.uninitialized m s d) => Acted.ok (M.setBinding σ env n (.direct v m s d)) cx
        | none, _ => _
        | _, _ => _) = _
      rw [hb, Val.language?_eq_some.2 rfl]
  refine .branch (at_ 8) (fun E _ => test_binding (f := fun | .direct _ _ s _ | .uninitialized _ s _ => s | .indirect .. => true) (fun _ => rfl) rfl rfl hb) (fun _ => ?_) fun _ => ?_
  · exact .eval (at_ 9) (v := .bool true) (fun _ _ => rfl) (written rfl rfl rfl)
  · exact written rfl rfl rfl

/-! ## The three operations -/

/-- GetValue of a value of the language (§6.2.5.5, step 1). -/
theorem value_of_value {v : Value M} (hv : v.isLanguageValue = true) : EndsIn P H cx ag σ n%"GetValue" [v] fun w σ' => w = .normal v ∧ σ' = σ := by
  have at_ := has.fetch (a := n%"GetValue") (by decide)
  have read : ∀ E : Env M, eval E (initialLocals [v] 7) (.var 0) σ = .ok v σ := fun E => eval_var (L := initialLocals [v] 7) rfl (by rintro rfl; cases hv)
  refine ⟨_, has.steps n%"GetValue" (by decide), rfl, rfl, .yes (at_ 0) (fun E _ => ?_) (.ret (at_ 1) (fun E _ => ?_) ⟨rfl, rfl⟩)⟩
  · refine test_not (b := false) ?_
    show isAOf E (.record n%"Reference Record") (eval E (initialLocals [v] 7) (.var 0) σ) = _
    rw [read]
    show Res.ok (isRecordOf E σ n%"Reference Record" v) σ = _
    cases v <;> first | rfl | cases hv
  · show toCompletion (eval E (initialLocals [v] 7) (.var 0) σ) = _
    rw [read]
    cases v <;> first | rfl | cases hv

/-- GetValue of a reference to a variable that has a value. -/
theorem value_of_variable {ref env : Ref} {n : M.Str} {s m st d : Bool} {v : LanguageValue M.toSorts} (h : IsVariable σ ref env n s (.direct v m st d)) :
    EndsIn P H cx ag σ n%"GetValue" [.record ref] fun w σ' => w = .normal v.val ∧ σ' = σ := by
  have at_ := has.fetch (a := n%"GetValue") (by decide)
  refine ⟨_, has.steps n%"GetValue" (by decide), rfl, rfl, .no (at_ 0) (fun E _ => test_not (b := true) (test_record rfl (isReference h.kind))) ?_⟩
  refine .gives (at_ 2) (fun _ _ => rfl) (is_resolvable has h.base) fun w σ₁ ⟨e, k⟩ => ?_
  subst e; subst k
  refine .no (at_ 3) (fun E _ => rfl) (.gives (at_ 5) (fun _ _ => rfl) (is_no_property has h.base h.declarative) fun w σ₁ ⟨e, k⟩ => ?_)
  subst e; subst k
  refine .no (at_ 6) (fun E _ => rfl) (.eval (at_ 23) (v := .record env) (fun E _ => eval_field rfl h.base nofun) ?_)
  refine .assert (at_ 24) (fun E hE => test_record rfl (isEnvironment has hE.prog h.declarative)) ?_
  obtain ⟨k, hk, hr⟩ := kind_of h.declarative
  refine .method (at_ 25) (vs := [.str n, .bool s]) (fun E _ => ?_) hr (has.methods k hk (n%"GetBindingValue", _) (by decide)) (get_binding has h.bound) fun w σ₁ ⟨e, k⟩ => ?_
  · exact Dates.evalArgs_one rfl (Dates.evalArgs_one (eval_field rfl h.name nofun) (Dates.evalArgs_one (eval_field rfl h.strict nofun) rfl))
  subst e; subst k
  refine .unwrap (at_ 26) rfl (.ret (at_ 27) (fun E _ => ?_) ⟨rfl, rfl⟩)
  show toCompletion (readLocal v.val σ₁) = _
  have := v.isLanguageValue
  cases hv : v.val <;> first | rfl | (rw [hv] at this; cases this)

/-- PutValue of a reference to a variable that is mutable. -/
theorem put_in_variable {ref env : Ref} {n : M.Str} {s st d : Bool} {v w : LanguageValue M.toSorts} (h : IsVariable σ ref env n s (.direct v true st d)) :
    EndsIn P H cx ag σ n%"PutValue" [.record ref, w.val] fun r σ' => r = .normal (.enum n%"unused") ∧ σ' = M.setBinding σ env n (.direct w true st d) := by
  have at_ := has.fetch (a := n%"PutValue") (by decide)
  refine ⟨_, has.steps n%"PutValue" (by decide), rfl, rfl, .no (at_ 0) (fun E _ => test_not (b := true) (test_record rfl (isReference h.kind))) ?_⟩
  refine .gives (at_ 2) (fun _ _ => rfl) (is_resolvable has h.base) fun w' σ₁ ⟨e, k⟩ => ?_
  subst e; subst k
  refine .no (at_ 3) (fun E _ => rfl) (.gives (at_ 10) (fun _ _ => rfl) (is_no_property has h.base h.declarative) fun w' σ₁ ⟨e, k⟩ => ?_)
  subst e; subst k
  refine .no (at_ 11) (fun E _ => rfl) (.eval (at_ 30) (v := .record env) (fun E _ => eval_field rfl h.base nofun) ?_)
  refine .assert (at_ 31) (fun E hE => test_record rfl (isEnvironment has hE.prog h.declarative)) ?_
  obtain ⟨k, hk, hr⟩ := kind_of h.declarative
  refine .method (at_ 32) (vs := [.str n, w.val, .bool s]) (fun E _ => ?_) hr (has.methods k hk (n%"SetMutableBinding", _) (by decide)) (set_binding has h.bound) fun w' σ₁ ⟨e, k⟩ => ?_
  · refine Dates.evalArgs_one rfl (Dates.evalArgs_one (eval_field rfl h.name nofun) ?_)
    show prependTo w.val _ = _
    rw [Dates.evalArgs_one (eval_field rfl h.strict nofun) rfl]; rfl
  subst e; subst k
  exact .unwrap (at_ 33) rfl (.ret (at_ 34) (fun E _ => rfl) ⟨rfl, rfl⟩)

omit has in
theorem not_absent (n : M.Str) : ∀ fuel : Nat, environmentOf σ n fuel .absent = none
  | 0 => rfl
  | _ + 1 => rfl

/-- GetIdentifierReference: the first Environment Record that has the name is in a new Reference Record (§9.1.2.1). -/
theorem reference_to {n : M.Str} {s : Bool} : ∀ {fuel : Nat} {env : Value M} {r : Ref}, environmentOf σ n fuel env = some r →
    EndsIn P H cx ag σ n%"GetIdentifierReference" [env, .str n, .bool s] fun v σ' =>
      v = .normal (.record (M.alloc σ n%"Reference Record" (referenceTo r n s)).1) ∧ σ' = (M.alloc σ n%"Reference Record" (referenceTo r n s)).2
  | 0, _, _, h => by unfold environmentOf at h; cases h
  | fuel + 1, env, r, h => by
    have at_ := has.fetch (a := n%"GetIdentifierReference") (by decide)
    unfold environmentOf at h
    split at h
    case h_1 e => cases e
    case h_3 => cases h
    next f' env _ =>
    split at h
    case h_2 => cases h
    next hd =>
    obtain ⟨k, hk, hr⟩ := kind_of hd
    refine ⟨_, has.steps n%"GetIdentifierReference" (by decide), rfl, rfl, .no (at_ 0) (fun E _ => rfl) ?_⟩
    refine .method (at_ 2) (vs := [.str n]) (fun E _ => rfl) hr (has.methods k hk (n%"HasBinding", _) (by decide)) (has_binding has) fun w σ₁ ⟨e, k⟩ => ?_
    subst e; replace k := k.symm; subst k
    refine .unwrap (at_ 3) rfl ?_
    split at h
    · next b hb =>
      cases h
      rw [hb]
      refine .yes (at_ 4) (fun E _ => rfl) (.ret (at_ 5) (fun E _ => ?_) ⟨rfl, rfl⟩)
      rfl
    · next hb =>
      rw [hb]
      refine .no (at_ 4) (fun E _ => rfl) ?_
      have outer : M.field σ env n%"OuterEnv" ≠ .absent := fun e => by rw [e, not_absent] at h; cases h
      refine .eval (at_ 6) (v := M.field σ env n%"OuterEnv") (fun E _ => eval_field rfl rfl outer) ?_
      refine .gives (at_ 7) (vs := [M.field σ env n%"OuterEnv", .str n, .bool s]) (fun E _ => rfl) (reference_to h) fun w σ₂ ⟨e, k⟩ => ?_
      subst e; subst k
      exact .unwrap (at_ 8) rfl (.ret (at_ 9) (fun E _ => rfl) ⟨rfl, rfl⟩)

/-! ## Evaluation of an |IdentifierReference| (§13.1.3) -/

omit has in
/-- What is found in the store is found after more is in it, too. -/
theorem environmentOf_keeps (hk : Keeps σ σ') {n : M.Str} : ∀ {fuel : Nat} {env : Value M} {r : Ref}, environmentOf σ n fuel env = some r → environmentOf σ' n fuel env = some r
  | 0, _, _, h => by unfold environmentOf at h; cases h
  | fuel + 1, env, r, h => by
    unfold environmentOf at h ⊢
    split at h
    case h_1 e => cases e
    case h_3 => cases h
    next f' env _ =>
    split at h
    case h_2 => cases h
    next hd =>
    have same := hk env (isThere hd)
    have hd' : isDeclarative σ' env = true := by unfold isDeclarative at hd ⊢; rw [show M.kind σ' env = M.kind σ env from congrArg Contents.kind same]; exact hd
    have hb : M.binding σ' env n = M.binding σ env n := congrFun (congrArg Contents.binding same) n
    rw [hd', hb]
    split at h
    · next b hv => cases h; rfl
    · next hv =>
      have hf : M.field σ' env n%"OuterEnv" = M.field σ env n%"OuterEnv" := by
        rw [M.laws.fields_eq, M.laws.fields_eq, show M.fields σ' env = M.fields σ env from congrArg Contents.fields same]
      rw [hf]; exact environmentOf_keeps hk h

omit has in
theorem environmentOf_there {n : M.Str} : ∀ {fuel : Nat} {env : Value M} {r : Ref}, environmentOf σ n fuel env = some r →
    isDeclarative σ r = true ∧ ∃ r', env = .record r' ∧ isDeclarative σ r' = true
  | 0, _, _, h => by unfold environmentOf at h; cases h
  | fuel + 1, env, r, h => by
    unfold environmentOf at h
    split at h
    case h_1 e => cases e
    case h_3 => cases h
    next f' env _ =>
    split at h
    case h_2 => cases h
    next hd =>
    split at h
    · cases h; exact ⟨hd, _, rfl, hd⟩
    · exact ⟨(environmentOf_there h).1, _, rfl, hd⟩

/-- The Parse Node being evaluated is `n`, for what is below an activation (`Prim.evaluatedNode`). -/
def Evaluates (P : Machine.Program) (t : Ref) (n : ParseNode) (fs : List (Frame M.toSorts)) : Prop := Prim.nodeOfFrames P fs = some (.node t n)

omit has in
/-- An activation of a syntax-directed operation evaluates the node in its local. -/
theorem evaluates_of {a : AlgId} {q : Proc} {slot pc dst : Nat} {L : Locals M} {t : Ref} {n : ParseNode} {fs : List (Frame M.toSorts)} (hd : P.def? a = some (.proc q))
    (hs : q.node = some slot) (hn : L.toList.getD slot .absent = .node t n) : Evaluates P t n (.alg a pc L dst :: fs) := by
  unfold Evaluates Prim.nodeOfFrames
  simp only [hd, hs, hn]

omit has in
/-- §11.2.2: IsStrict. -/
theorem is_strict (tails : HasTails P) (t : Ref) (n : ParseNode) : EndsIn P H cx ag σ n%"IsStrict" [.node t n] fun w σ' => w = .bool n.strict ∧ σ' = σ := by
  have at_ := fetch_same (tails n%"IsStrict" (by decide))
  refine ⟨_, tails n%"IsStrict" (by decide), rfl, rfl, .branch (at_ 0) (fun E _ => rfl) (fun h => ?_) fun h => ?_⟩
  · exact .ret (at_ 1) (fun _ _ => rfl) ⟨by rw [h], rfl⟩
  · exact .ret (at_ 2) (fun _ _ => rfl) ⟨by rw [h], rfl⟩

/-- ResolveBinding of a name (§9.4.2): from the LexicalEnvironment of the running execution context on, and strict when the node that is evaluated is. -/
theorem resolved (tails : HasTails P) {n : M.Str} {t c r : Ref} {node : ParseNode} {rest : List Ref} (hc : cx = c :: rest)
    (h : environmentOf σ n deepest (M.field σ c n%"LexicalEnvironment") = some r) :
    ∃ q, P.def? n%"ResolveBinding" = some (.proc q) ∧ q.shortcut = none ∧ q.params = [.required, .optional] ∧
      Ends P H cx ag (Evaluates P t node) σ q.id 0 (initialLocals [.str n, .absent] q.size) fun v σ' =>
        v = .normal (.record (M.alloc σ n%"Reference Record" (referenceTo r n node.strict)).1) ∧ σ' = (M.alloc σ n%"Reference Record" (referenceTo r n node.strict)).2 := by
  have at_ := has.fetch (a := n%"ResolveBinding") (by decide)
  obtain ⟨_, env, he, hd⟩ := environmentOf_there h
  refine ⟨_, has.steps n%"ResolveBinding" (by decide), rfl, rfl, .yes (at_ 0) (fun E _ => rfl) (.eval (at_ 1) (v := .record env) (σ' := σ) (fun E hE => ?_) ?_)⟩
  · show runPrim .component E (andThen (fun σ => .ok [.enum n%"LexicalEnvironment"] σ) (Prim.runningContext E [] σ)) = _
    unfold Prim.runningContext
    rw [hE.context, hc]
    show Prim.fieldOf σ c n%"LexicalEnvironment" = _
    unfold Prim.fieldOf
    rw [he]
  refine .assert (at_ 2) (fun E hE => test_record rfl (isEnvironment has hE.prog hd)) ?_
  refine .gives (at_ 3) (vs := [.node t node]) (fun E hE => ?_) (is_strict tails t node) fun w σ₁ ⟨e, k⟩ => ?_
  · show andThen (.ok []) (Prim.evaluatedNode E [] σ) = _
    unfold Prim.evaluatedNode
    simp only
    rw [hE.prog, show Prim.nodeOfFrames P E.callers = _ from hE.callers]; rfl
  subst e; replace k := k.symm; subst k
  refine .gives (at_ 4) (vs := [.record env, .str n, .bool node.strict]) (fun E _ => rfl) (reference_to has (he ▸ h)) fun w σ₁ ⟨e, k⟩ => ?_
  subst e; subst k
  exact .unwrap (at_ 5) rfl (.ret (at_ 6) (fun E _ => rfl) ⟨rfl, rfl⟩)

/-- Evaluation of an |IdentifierReference|: a new Reference Record to the variable. The steps make Lists on the way, for the name, so the Record can have another address. -/
theorem identifier_evaluates (names : HasNames P) (tails : HasTails P) {n : M.Str} {t t' c r : Ref} {node i : ParseNode} {rest : List Ref} (hc : cx = c :: rest)
    (hn : nameOfIdentifier σ t i = some n) (h : environmentOf σ n deepest (M.field σ c n%"LexicalEnvironment") = some r) :
    EndsIn P H cx ag σ n%"Evaluation@IdentifierReference.1" [.node t' node, .node t i] fun v σ' => Keeps σ σ' ∧ ∃ σ₁, Keeps σ σ₁ ∧
      v = .normal (.record (M.alloc σ₁ n%"Reference Record" (referenceTo r n node.strict)).1) ∧ σ' = (M.alloc σ₁ n%"Reference Record" (referenceTo r n node.strict)).2 := by
  have at_ := has.fetch (a := n%"Evaluation@IdentifierReference.1") (by decide)
  obtain ⟨_, env, he, _⟩ := environmentOf_there h
  refine ⟨_, has.steps n%"Evaluation@IdentifierReference.1" (by decide), rfl, rfl, .sdo (at_ 0) rfl (identifier_gives names hn) fun w σ₁ keeps e => ?_⟩
  subst e
  have found := environmentOf_keeps keeps h
  rw [← keeps.field he nofun] at he
  have he' : M.field σ₁ c n%"LexicalEnvironment" = M.field σ c n%"LexicalEnvironment" := he.symm
  obtain ⟨q, hq, hs, hp, inner⟩ := resolved (H := H) (σ := σ₁) (t := t') (node := node) has tails hc (he' ▸ found)
  refine .call (at_ 1) (vs := [.str n]) (vs' := [.str n, .absent]) (fun E _ => rfl) hq hs (by rw [hp]; rfl) (fun dst fs _ => ?_) inner fun w σ₂ ⟨e, k⟩ => ?_
  · exact evaluates_of (has.steps n%"Evaluation@IdentifierReference.1" (by decide)) (slot := 0) rfl rfl
  subst e; subst k
  exact .unwrap (at_ 2) rfl (.ret (at_ 3) (fun E _ => rfl) ⟨keeps.trans (Keeps.alloc _ _ _), σ₁, keeps, rfl, rfl⟩)

/-! ## What the functions answer -/

omit has in
theorem alloc_keeps_none {k : Name} {fs : List (Name × Value M)} {s : Ref} (hs : s ≠ (M.alloc σ k fs).1) : M.contents (M.alloc σ k fs).2 s = M.contents σ s :=
  (M.laws.alloc_contents σ k fs s).trans (ite_eq_right hs)

omit has in
/-- Two new Reference Records to the same variable say the same, wherever they are. -/
theorem references_say_the_same {σ₁ : M.Store} {vs : List (Value M)} (hk : Keeps σ σ₁) {r : Ref} (hr : isDeclarative σ r = true) (n : M.Str) (s : Bool) :
    SaySame σ vs (.normal (.record (M.alloc σ n%"Reference Record" (referenceTo r n s)).1)) (M.alloc σ n%"Reference Record" (referenceTo r n s)).2
      (.normal (.record (M.alloc σ₁ n%"Reference Record" (referenceTo r n s)).1)) (M.alloc σ₁ n%"Reference Record" (referenceTo r n s)).2 := by
  refine .normal (.record (k := n%"Reference Record") (fs := referenceTo r n s) (M.laws.alloc_new ..) ?_ ((M.laws.alloc_contents ..).trans (ite_eq_left rfl))
    ((M.laws.alloc_contents ..).trans (ite_eq_left rfl)) (fun p hp x hx => ?_) (fun x hx => alloc_keeps_none hx) (hk.trans (Keeps.alloc _ _ _)))
  · exact Classical.byContradiction fun h => h ((hk _ h).symm.trans (M.laws.alloc_new σ₁ _ _))
  · unfold referenceTo at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · rw [show x = r from List.mem_singleton.1 hx]; exact .there (isThere hr)
    · exact absurd hx (List.not_mem_nil (a := x))
    · exact absurd hx (List.not_mem_nil (a := x))
    · exact absurd hx (List.not_mem_nil (a := x))

omit has in
theorem newReference_is {n : M.Str} {s : Bool} {env v : Value M} (h : newReference σ env n s = (some v, σ')) : ∃ r, environmentOf σ n deepest env = some r ∧
    v = .normal (.record (M.alloc σ n%"Reference Record" (referenceTo r n s)).1) ∧ σ' = (M.alloc σ n%"Reference Record" (referenceTo r n s)).2 := by
  unfold newReference at h
  split at h
  · next r hr => cases h; exact ⟨r, hr, rfl, rfl⟩
  · cases h

/-- spec 011 FR4, spec 002 FR3 (§13.1.3, §9.4.2, §9.1.2.1): where the function for evaluating an identifier has an answer, the steps return the same reference. -/
theorem evaluations_are_the_steps (names : HasNames P) (tails : HasTails P) {P' : Machine.Program} {vs : List (Value M)} {v : Value M}
    (ha : Shortcut.evaluateIdentifier.answer P' cx ag vs σ = (some v, σ')) : StepsGive P H cx ag σ n%"Evaluation@IdentifierReference.1" vs v σ' := by
  unfold Shortcut.answer at ha
  simp only at ha
  split at ha
  · next t' node t i c rest =>
    split at ha
    · next n hn =>
      obtain ⟨r, hr, rfl, rfl⟩ := newReference_is ha
      refine EndsIn.steps ((identifier_evaluates has names tails rfl hn hr).imp fun w σ₂ ⟨_, σ₁, hk, e, e'⟩ => ?_)
      subst e; subst e'
      exact references_say_the_same hk (environmentOf_there hr).1 n _
    · cases ha
  · cases ha

/-- spec 011 FR4, spec 002 FR3 (§9.1.2.1): the same for the reference to a name that somebody else asks for, such as a `for` loop. -/
theorem references_are_the_steps {P' : Machine.Program} {vs : List (Value M)} {v : Value M} (ha : Shortcut.identifierReference.answer P' cx ag vs σ = (some v, σ')) :
    StepsGive P H cx ag σ n%"GetIdentifierReference" vs v σ' := by
  unfold Shortcut.answer at ha
  simp only at ha
  split at ha
  · next env n s =>
    obtain ⟨r, hr, rfl, rfl⟩ := newReference_is ha
    refine EndsIn.steps ((reference_to has hr).imp fun w σ₁ ⟨e, e'⟩ => ?_)
    subst e; subst e'
    exact references_say_the_same (.refl σ) (environmentOf_there hr).1 n s
  · cases ha

/-- spec 011 FR4, spec 002 FR3 (§6.2.5.5, §9.1.1.1.6): where the function for reading a variable has an answer, the steps return the same value. -/
theorem values_are_the_steps {P' : Machine.Program} {vs : List (Value M)} {v : Value M} (ha : Shortcut.getValue.answer P' cx ag vs σ = (some v, σ')) :
    StepsGive P H cx ag σ n%"GetValue" vs v σ' := by
  unfold Shortcut.answer at ha
  simp only at ha
  split at ha
  · split at ha
    · next hv =>
      cases ha
      obtain ⟨s, h⟩ := variableOf_is hv
      refine EndsIn.steps ((value_of_variable has h).imp fun w σ₁ ⟨e, e'⟩ => ?_)
      subst e; subst e'
      exact .normal (.unchanged (fun x hx => .from_ (.binding h.bound hx)) (.refl _))
    · cases ha
  · split at ha
    · next hv =>
      cases ha
      refine EndsIn.steps ((value_of_value has hv).imp fun w σ₁ ⟨e, e'⟩ => ?_)
      subst e; subst e'
      exact .normal (.unchanged (fun x hx => .argument (List.mem_singleton_self _) hx) (.refl _))
    · cases ha
  · cases ha

/-- spec 011 FR4, spec 002 FR3 (§6.2.5.6, §9.1.1.1.5): when a variable is written, the steps return, and every place that was in the store is as they leave it. -/
theorem variables_are_written {ref env : Ref} {n : M.Str} {x : LanguageValue M.toSorts} {st d : Bool} (hv : variableOf σ ref = some (env, n, .direct x true st d)) (w : LanguageValue M.toSorts) :
    StepsGive P H cx ag σ n%"PutValue" [.record ref, w.val] (.normal (.enum n%"unused")) (M.setBinding σ env n (.direct w true st d)) := by
      obtain ⟨s, h⟩ := variableOf_is hv
      refine EndsIn.steps ((put_in_variable has h).imp fun w σ₁ ⟨e, e'⟩ => ?_)
      subst e; subst e'
      obtain ⟨k, _, hr⟩ := kind_of h.declarative
      refine .normal (.changed (r := env) (by show M.kind σ env ≠ none; rw [hr]; exact nofun) (M.laws.setBinding_eq _ _ _ _ (by rw [hr]; exact nofun)) (fun x hx => absurd hx List.not_mem_nil) (fun x hx => ?_)
        fun _ _ => rfl)
      cases hx with
      | binding hb hx =>
        simp only at hb
        split at hb
        · obtain rfl := Option.some.inj hb; exact .argument (List.mem_cons_of_mem _ (List.mem_singleton_self _)) hx
        · exact .from_ (.binding hb hx)
      | field hf hx => exact .from_ (.field hf hx)
      | elem he hx => exact .from_ (.elem he hx)
      | prop hp hx => exact .from_ (.prop hp hx)
      | key hp hx => exact .from_ (.key hp hx)
      | frame hf hx => exact .from_ (.frame hf hx)

end
end EcmaEngine.ShortcutCorrect.Variables
