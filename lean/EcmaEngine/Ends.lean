import EcmaEngine.Returns

/-!
# What an activation returns, when it changes the store or looks at what called it

`Returns` is for steps that leave all that is in the store as it was, wherever they are called from. The rules here are for `Ends`: what is known of the store afterwards is in
the statement, and `K` says what is known of the activations below. An expression can read these ("the Parse Node being evaluated") and the execution context stack.
-/

namespace EcmaEngine.ShortcutCorrect

open Ecma Ecma.Machine

variable {M : Model} {H : HostOps M} {P : Machine.Program} {σ σ' σ'' : M.Store} {cx : List Ref} {ag : Ref} {K K' : List (Frame M.toSorts) → Prop}
variable {a : AlgId} {pc : Nat} {p : Notation.StepPath} {L : Locals M} {Q Q₁ : Value M → M.Store → Prop}

/-- Steps that stay in this activation. -/
theorem Ends.goes {k pc₁ : Nat} {L₁ : Locals M}
    (hg : ∀ dst a' pc' L' dst' below, K (.alg a' pc' L' dst' :: below) →
      GoesTo P H cx ag k (.alg a pc L dst :: .alg a' pc' L' dst' :: below) σ (.alg a pc₁ L₁ dst :: .alg a' pc' L' dst' :: below) σ')
    (next : Ends P H cx ag K σ' a pc₁ L₁ Q) : Ends P H cx ag K σ a pc L Q := fun dst a' pc' L' dst' below hK => by
  obtain ⟨j, w, σ₁, hj, hq⟩ := next dst a' pc' L' dst' below hK
  exact ⟨k + j, w, σ₁, (hg dst a' pc' L' dst' below hK).trans hj, hq⟩

theorem Ends.ret {e : Exp} {v : Value M} (hf : fetch P a pc = some ⟨p, .ret e⟩) (he : ∀ E, In P cx ag K E → Machine.eval E L e σ = .ok v σ') (hq : Q v σ') :
    Ends P H cx ag K σ a pc L Q := fun _ _ _ _ _ _ hK => ⟨1, v, σ', goes_ret hf (he _ ⟨rfl, rfl, rfl, hK⟩), hq⟩

theorem Ends.eval {d : Nat} {e : Exp} {v : Value M} (hf : fetch P a pc = some ⟨p, .eval d e⟩) (he : ∀ E, In P cx ag K E → Machine.eval E L e σ = .ok v σ')
    (next : Ends P H cx ag K σ' a (pc + 1) (setLocal L d v) Q) : Ends P H cx ag K σ a pc L Q :=
  .goes (fun _ _ _ _ _ _ hK => goes_eval hf (he _ ⟨rfl, rfl, rfl, hK⟩)) next

theorem Ends.yes {t : Test} {skip : Nat} (hf : fetch P a pc = some ⟨p, .branch t skip⟩) (ht : ∀ E, In P cx ag K E → test E L t σ = .ok true σ)
    (next : Ends P H cx ag K σ a (pc + 1) L Q) : Ends P H cx ag K σ a pc L Q := .goes (fun _ _ _ _ _ _ hK => goes_yes hf (ht _ ⟨rfl, rfl, rfl, hK⟩)) next

theorem Ends.no {t : Test} {skip : Nat} (hf : fetch P a pc = some ⟨p, .branch t skip⟩) (ht : ∀ E, In P cx ag K E → test E L t σ = .ok false σ)
    (next : Ends P H cx ag K σ a (pc + 1 + skip) L Q) : Ends P H cx ag K σ a pc L Q := .goes (fun _ _ _ _ _ _ hK => goes_no hf (ht _ ⟨rfl, rfl, rfl, hK⟩)) next

theorem Ends.assert {t : Test} (hf : fetch P a pc = some ⟨p, .assert t⟩) (ht : ∀ E, In P cx ag K E → test E L t σ = .ok true σ)
    (next : Ends P H cx ag K σ a (pc + 1) L Q) : Ends P H cx ag K σ a pc L Q := .goes (fun _ _ _ _ _ _ hK => goes_assert hf (ht _ ⟨rfl, rfl, rfl, hK⟩)) next

theorem Ends.jump {skip : Nat} (hf : fetch P a pc = some ⟨p, .jump skip⟩) (next : Ends P H cx ag K σ a (pc + 1 + skip) L Q) : Ends P H cx ag K σ a pc L Q :=
  .goes (fun _ _ _ _ _ _ _ => goes_jump hf) next

theorem Ends.loop {back : Nat} (hf : fetch P a pc = some ⟨p, .loop back⟩) (next : Ends P H cx ag K σ a (pc - back) L Q) : Ends P H cx ag K σ a pc L Q :=
  .goes (fun _ _ _ _ _ _ _ => goes_loop hf) next

/-- One more turn of a "For each" loop, and the end of it -/
theorem Ends.next {x r skip : Nat} {v w : Value M} (hf : fetch P a pc = some ⟨p, .next x r skip⟩) (hr : (local? L r).visit = some (some (v, w)))
    (next : Ends P H cx ag K σ a (pc + 1) (setLocal (setLocal L r w) x v) Q) : Ends P H cx ag K σ a pc L Q := .goes (fun _ _ _ _ _ _ _ => goes_next hf hr) next

theorem Ends.past {x r skip : Nat} (hf : fetch P a pc = some ⟨p, .next x r skip⟩) (hr : (local? L r).visit = some none)
    (next : Ends P H cx ag K σ a (pc + 1 + skip) L Q) : Ends P H cx ag K σ a pc L Q := .goes (fun _ _ _ _ _ _ _ => goes_past hf hr) next

/-- `?` of a normal completion in a local -/
theorem Ends.unwrap {d x : Nat} {v : Value M} (hf : fetch P a pc = some ⟨p, .returnIfAbrupt d (.var x)⟩) (hx : local? L x = .normal v)
    (next : Ends P H cx ag K σ a (pc + 1) (setLocal L d v) Q) : Ends P H cx ag K σ a pc L Q :=
  .goes (fun _ _ _ _ _ _ _ => goes_unwrap hf (by show readLocal (local? L x) σ = _; rw [hx]; rfl)) next

/-- `!` of a normal completion in a local -/
theorem Ends.must {d x : Nat} {v : Value M} (hf : fetch P a pc = some ⟨p, .mustBeNormal d (.var x)⟩) (hx : local? L x = .normal v)
    (next : Ends P H cx ag K σ a (pc + 1) (setLocal L d v) Q) : Ends P H cx ag K σ a pc L Q :=
  .goes (fun _ _ _ _ _ _ _ => goes_must hf (by show readLocal (local? L x) σ = _; rw [hx]; rfl)) next

/-- `r.[[f]]` gets a value, for a Record. -/
theorem Ends.put {e e' : Exp} {f : Name} {r : Ref} {v : Value M} (hf : fetch P a pc = some ⟨p, .setField e f e'⟩)
    (he : ∀ E, In P cx ag K E → evalAll E L [e, e'] σ = .ok [.record r, v] σ') (next : Ends P H cx ag K (M.setField σ' r f v) a (pc + 1) L Q) : Ends P H cx ag K σ a pc L Q :=
  .goes (fun _ _ _ _ _ _ hK => goes_put hf (he _ ⟨rfl, rfl, rfl, hK⟩)) next

/-- `o.[[f]]` gets a value, for an object that has this internal slot. -/
theorem Ends.slot {e e' : Exp} {f : Name} {o : Ref} {v : Value M} (hf : fetch P a pc = some ⟨p, .setField e f e'⟩)
    (he : ∀ E, In P cx ag K E → evalAll E L [e, e'] σ = .ok [.obj o, v] σ') (is : isThere (M.field σ' o f) = true)
    (next : Ends P H cx ag K (M.setField σ' o f v) a (pc + 1) L Q) : Ends P H cx ag K σ a pc L Q :=
  .goes (fun _ _ _ _ _ _ hK => goes_slot hf (he _ ⟨rfl, rfl, rfl, hK⟩) is) next

/-- A step that changes the store, and not the execution context stack. -/
theorem Ends.act {act : Notation.Action} {args : List Exp} {vs : List (Value M)} (hf : fetch P a pc = some ⟨p, .act act args⟩)
    (he : ∀ E, In P cx ag K E → evalArgs E L args σ = .ok vs σ) (ha : ∀ E, In P cx ag K E → Act.run act E vs σ cx = .ok σ' cx)
    (next : Ends P H cx ag K σ' a (pc + 1) L Q) : Ends P H cx ag K σ a pc L Q :=
  .goes (fun _ _ _ _ _ _ hK => goes_act hf (he _ ⟨rfl, rfl, rfl, hK⟩) (ha _ ⟨rfl, rfl, rfl, hK⟩)) next

/-- A call of any kind, when it is known what it runs, and `K'` what is below that. -/
theorem Ends.calls {d : Nat} {f : Callee} {args : List Exp} {vs vs' vs'' : List (Value M)} {b : AlgId} {q : Proc} (hf : fetch P a pc = some ⟨p, .call d f args⟩)
    (ha : ∀ E, In P cx ag K E → evalArgs E L args σ = .ok vs σ) (hm : tooMuch σ cx f vs = none) (hr : ∀ E, In P cx ag K E → resolve E σ f vs = .ok ⟨b, vs', false⟩)
    (hd : P.def? b = some (.proc q)) (hs : q.shortcut = none) (hb : bindArgs false q.params vs' σ = .ok vs'' σ)
    (hK : ∀ dst fs, K fs → K' (.alg a (pc + 1) L dst :: fs)) (inner : Ends P H cx ag K' σ q.id 0 (initialLocals vs'' q.size) Q₁)
    (next : ∀ v σ', Q₁ v σ' → Ends P H cx ag K σ' a (pc + 1) (setLocal L d v) Q) : Ends P H cx ag K σ a pc L Q := fun dst a' pc' L' dst' below h => by
  obtain ⟨j, v, σ₁, hj, hq₁⟩ := inner d a (pc + 1) L dst (.alg a' pc' L' dst' :: below) (hK dst _ h)
  obtain ⟨k, w, σ₂, hk, hq⟩ := next v σ₁ hq₁ dst a' pc' L' dst' below h
  exact ⟨1 + j + k, w, σ₂, ((goes_to hf (ha _ ⟨rfl, rfl, rfl, h⟩) hm (hr _ ⟨rfl, rfl, rfl, h⟩) hd hb (known_plain hs ..)).trans hj).trans hk, hq⟩

/-- A call of an algorithm by its name. -/
theorem Ends.call {d : Nat} {f : AlgId} {args : List Exp} {vs vs' : List (Value M)} {q : Proc} (hf : fetch P a pc = some ⟨p, .call d (.alg f) args⟩)
    (ha : ∀ E, In P cx ag K E → evalArgs E L args σ = .ok vs σ) (hd : P.def? f = some (.proc q)) (hs : q.shortcut = none) (hb : bindArgs false q.params vs σ = .ok vs' σ)
    (hK : ∀ dst fs, K fs → K' (.alg a (pc + 1) L dst :: fs)) (inner : Ends P H cx ag K' σ q.id 0 (initialLocals vs' q.size) Q₁)
    (next : ∀ v σ', Q₁ v σ' → Ends P H cx ag K σ' a (pc + 1) (setLocal L d v) Q) : Ends P H cx ag K σ a pc L Q :=
  .calls hf ha rfl (fun _ _ => rfl) hd hs hb hK inner next

/-- A condition, with what it is. -/
theorem Ends.branch {t : Test} {skip : Nat} {b : Bool} (hf : fetch P a pc = some ⟨p, .branch t skip⟩) (ht : ∀ E, In P cx ag K E → test E L t σ = .ok b σ)
    (yes : b = true → Ends P H cx ag K σ a (pc + 1) L Q) (no : b = false → Ends P H cx ag K σ a (pc + 1 + skip) L Q) : Ends P H cx ag K σ a pc L Q := by
  cases b with
  | true => exact .yes hf ht (yes rfl)
  | false => exact .no hf ht (no rfl)

/-- What a call of the algorithm `a` with these values of its parameters ends with, wherever it comes from: it has steps, and takes the arguments as they are. -/
def EndsIn (P : Machine.Program) (H : HostOps M) (cx : List Ref) (ag : Ref) (σ : M.Store) (a : AlgId) (vs : List (Value M)) (Q : Value M → M.Store → Prop) : Prop :=
  ∃ q, P.def? a = some (.proc q) ∧ q.shortcut = none ∧ bindArgs false q.params vs σ = .ok vs σ ∧ Ends P H cx ag anywhere σ q.id 0 (initialLocals vs q.size) Q

theorem EndsIn.imp {vs : List (Value M)} (h : EndsIn P H cx ag σ a vs Q₁) (hq : ∀ v σ', Q₁ v σ' → Q v σ') : EndsIn P H cx ag σ a vs Q := by
  obtain ⟨q, hd, hs, hb, h⟩ := h
  exact ⟨q, hd, hs, hb, h.imp hq⟩

/-- A call says the same as an answer: that is what `StepsGive` asks for. -/
theorem EndsIn.steps {vs : List (Value M)} {v : Value M} (h : EndsIn P H cx ag σ a vs (SaySame σ vs v σ')) : StepsGive P H cx ag σ a vs v σ' := by
  obtain ⟨q, hd, hs, _, h⟩ := h
  exact ⟨q, hd, hs, h⟩

theorem Ends.gives {d : Nat} {f : AlgId} {args : List Exp} {vs : List (Value M)} (hf : fetch P a pc = some ⟨p, .call d (.alg f) args⟩)
    (ha : ∀ E, In P cx ag K E → evalArgs E L args σ = .ok vs σ) (inner : EndsIn P H cx ag σ f vs Q₁)
    (next : ∀ v σ', Q₁ v σ' → Ends P H cx ag K σ' a (pc + 1) (setLocal L d v) Q) : Ends P H cx ag K σ a pc L Q := by
  obtain ⟨q, hd, hs, hb, inner⟩ := inner
  exact .call hf ha hd hs hb (fun _ _ _ => trivial) inner next

/-- A call of an algorithm by its name, where an argument makes something: its steps begin with the store after that. An optional parameter at the end can be left out. -/
theorem Ends.makes {d : Nat} {f : AlgId} {args : List Exp} {vs vs' : List (Value M)} {σ₁ : M.Store} (hf : fetch P a pc = some ⟨p, .call d (.alg f) args⟩)
    (ha : ∀ E, In P cx ag K E → evalArgs E L args σ = .ok vs σ₁) (hb : ∀ q, P.def? f = some (.proc q) → bindArgs false q.params vs σ₁ = .ok vs' σ₁)
    (inner : EndsIn P H cx ag σ₁ f vs' Q₁) (next : ∀ v σ', Q₁ v σ' → Ends P H cx ag K σ' a (pc + 1) (setLocal L d v) Q) : Ends P H cx ag K σ a pc L Q := fun dst a' pc' L' dst' below h => by
  obtain ⟨q, hd, hs, _, inner⟩ := inner
  obtain ⟨j, v, σ₂, hj, hq₁⟩ := inner d a (pc + 1) L dst (.alg a' pc' L' dst' :: below) trivial
  obtain ⟨k, w, σ₃, hk, hq⟩ := next v σ₂ hq₁ dst a' pc' L' dst' below h
  exact ⟨1 + j + k, w, σ₃, ((goes_to hf (ha _ ⟨rfl, rfl, rfl, h⟩) rfl rfl hd (hb q hd) (known_plain hs ..)).trans hj).trans hk, hq⟩

/-- A call of a method of a Record: that of its schema, or of one above it. -/
theorem Ends.method {d : Nat} {m k : Name} {b : AlgId} {args : List Exp} {r : Ref} {vs : List (Value M)} (hf : fetch P a pc = some ⟨p, .call d (.method m) args⟩)
    (ha : ∀ E, In P cx ag K E → evalArgs E L args σ = .ok (.record r :: vs) σ) (hk : M.kind σ r = some k) (hm : schemaMethod P m 8 k = some b)
    (inner : EndsIn P H cx ag σ b (.record r :: vs) Q₁) (next : ∀ v σ', Q₁ v σ' → Ends P H cx ag K σ' a (pc + 1) (setLocal L d v) Q) (hn : isOnlyNamed b = false := by decide)
    (hi : isOfItsObject b = false := by decide) : Ends P H cx ag K σ a pc L Q := by
  obtain ⟨q, hd, hs, hb, inner⟩ := inner
  refine .calls hf ha rfl (fun E hE => ?_) hd hs hb (fun _ _ _ => trivial) inner next
  show (match M.kind σ r with
    | some k => match schemaMethod E.prog m 8 k with
      | some a => notOfItsObject (⟨a, .record r :: vs, false⟩ : Target M)
      | none => _
    | none => _) = _
  rw [hk, hE.prog]
  simp only [hm]
  exact notOfItsObject_eq hn hi

/-- A call of an internal method of an object that no function call is: the one that is known to be behind it. -/
theorem Ends.internal {d : Nat} {m : Name} {b : AlgId} {args : List Exp} {o : Ref} {vs : List (Value M)} (hf : fetch P a pc = some ⟨p, .call d (.internalMethod m) args⟩)
    (ha : ∀ E, In P cx ag K E → evalArgs E L args σ = .ok (.obj o :: vs) σ) (hm : tooMuch σ cx (.internalMethod m) (.obj o :: vs) = none)
    (hr : ∀ E, E.prog = P → internalMethodOf E σ o m = .alg b) (inner : EndsIn P H cx ag σ b (.obj o :: vs) Q₁)
    (next : ∀ v σ', Q₁ v σ' → Ends P H cx ag K σ' a (pc + 1) (setLocal L d v) Q) (hn : isOnlyNamed b = false := by decide)
    (hi : isFoundAs m b = true := by first | rfl | decide) : Ends P H cx ag K σ a pc L Q := by
  obtain ⟨q, hd, hs, hb, inner⟩ := inner
  refine .calls hf ha hm (fun E hE => ?_) hd hs hb (fun _ _ _ => trivial) inner next
  show (match internalMethodOf E σ o m with | .alg a => ofItsObject m (⟨a, .obj o :: vs, false⟩ : Target M) | .closure .. => _ | _ => _) = _
  rw [hr E hE.prog]
  exact ofItsObject_eq hn hi

/-- The same, where an argument makes something. -/
theorem Ends.internalMakes {d : Nat} {m : Name} {b : AlgId} {args : List Exp} {o : Ref} {vs : List (Value M)} {σ₁ : M.Store} (hf : fetch P a pc = some ⟨p, .call d (.internalMethod m) args⟩)
    (ha : ∀ E, In P cx ag K E → evalArgs E L args σ = .ok (.obj o :: vs) σ₁) (hm : tooMuch σ₁ cx (.internalMethod m) (.obj o :: vs) = none)
    (hr : ∀ E, E.prog = P → internalMethodOf E σ₁ o m = .alg b) (inner : EndsIn P H cx ag σ₁ b (.obj o :: vs) Q₁)
    (next : ∀ v σ', Q₁ v σ' → Ends P H cx ag K σ' a (pc + 1) (setLocal L d v) Q) (hn : isOnlyNamed b = false := by decide)
    (hi : isFoundAs m b = true := by first | rfl | decide) : Ends P H cx ag K σ a pc L Q := fun dst a' pc' L' dst' below h => by
  obtain ⟨q, hd, hs, hb, inner⟩ := inner
  obtain ⟨j, v, σ₂, hj, hq₁⟩ := inner d a (pc + 1) L dst (.alg a' pc' L' dst' :: below) trivial
  obtain ⟨k, w, σ₃, hk, hq⟩ := next v σ₂ hq₁ dst a' pc' L' dst' below h
  have found : resolve ⟨P, .alg a' pc' L' dst' :: below, cx, ag⟩ σ₁ (.internalMethod m) (.obj o :: vs) = .ok ⟨b, .obj o :: vs, false⟩ := by
    show (match internalMethodOf _ σ₁ o m with | .alg a => ofItsObject m (⟨a, .obj o :: vs, false⟩ : Target M) | .closure .. => _ | _ => _) = _
    rw [hr _ rfl]
    exact ofItsObject_eq hn hi
  exact ⟨1 + j + k, w, σ₃, ((goes_to hf (ha _ ⟨rfl, rfl, rfl, h⟩) hm found hd hb (known_plain hs ..)).trans hj).trans hk, hq⟩

/-- A syntax-directed operation with arguments, which leaves all that is in the store as it is. -/
theorem Ends.ask {d : Nat} {op : Name} {args : List Exp} {t : Ref} {n : ParseNode} {more : List (Value M)} (hf : fetch P a pc = some ⟨p, .call d (.sdo op) args⟩)
    (ha : ∀ E, In P cx ag K E → evalArgs E L args σ = .ok (.node t n :: more) σ) (inner : DoesWith P H σ op t n more Q₁)
    (next : ∀ v σ', Keeps σ σ' → Q₁ v σ' → Ends P H cx ag K σ' a (pc + 1) (setLocal L d v) Q) : Ends P H cx ag K σ a pc L Q :=
  fun dst a' pc' L' dst' below h => by
    obtain ⟨he, table, r, n', q, vs, ht, hr, hd, hb, hs, inner⟩ := inner
    obtain ⟨j, v, σ₁, hj, hk₁, hq₁⟩ := inner cx ag d a (pc + 1) L dst (.alg a' pc' L' dst' :: below)
    obtain ⟨k, w, σ₂, hk, hq⟩ := next v σ₁ hk₁ hq₁ dst a' pc' L' dst' below h
    exact ⟨1 + j + k, w, σ₂, ((goes_sdo hf (ha _ ⟨rfl, rfl, rfl, h⟩) ht hr he hd hb (known_plain hs ..)).trans hj).trans hk, hq⟩

/-- The same without arguments. -/
theorem Ends.sdo {d x : Nat} {op : Name} {t : Ref} {n : ParseNode} (hf : fetch P a pc = some ⟨p, .call d (.sdo op) [.var x]⟩) (hn : local? L x = .node t n)
    (inner : Does P H σ op t n Q₁) (next : ∀ v σ', Keeps σ σ' → Q₁ v σ' → Ends P H cx ag K σ' a (pc + 1) (setLocal L d v) Q) : Ends P H cx ag K σ a pc L Q :=
  .ask hf (fun E _ => by show prependTo (local? L x) (.ok [] σ) = _; rw [hn]; rfl) inner next

end EcmaEngine.ShortcutCorrect
