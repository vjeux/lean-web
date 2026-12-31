import Ecma.Machine.Walk

/-!
# What one instruction does to the activations

`GoesTo P H cx ag k fs σ fs' σ'` says that from the frames `fs` and the store `σ` a run comes to the frames `fs'` and the store `σ'` in `k` steps and
changes nothing else, when `cx` is the execution context stack and `ag` the agent. Here it is said of each kind of instruction, for proofs that go
through a piece of code instruction by instruction.
-/

namespace Ecma.Machine

variable {M : Model} {H : HostOps M} {P : Program} {σ σ' σ'' : M.Store} {cx : List Ref} {ag : Ref}

/-- From `fs` and `σ` a run comes to `fs'` and `σ'` in `k` steps, whatever the host's state, the number of steps and the choices are. -/
def GoesTo (P : Program) (H : HostOps M) (cx : List Ref) (ag : Ref) (k : Nat) (fs : List (Frame M.toSorts)) (σ : M.Store)
    (fs' : List (Frame M.toSorts)) (σ' : M.Store) : Prop :=
  ∀ h m n cs, run (k + n) P H ⟨fs, cx, ag, σ, h, m⟩ cs = run n P H ⟨fs', cx, ag, σ', h, m + k⟩ cs

theorem GoesTo.refl (fs : List (Frame M.toSorts)) : GoesTo P H cx ag 0 fs σ fs σ := fun h m n cs => by rw [Nat.zero_add, Nat.add_zero]

theorem GoesTo.trans {j k : Nat} {fs fs' fs'' : List (Frame M.toSorts)} (h₁ : GoesTo P H cx ag j fs σ fs' σ')
    (h₂ : GoesTo P H cx ag k fs' σ' fs'' σ'') : GoesTo P H cx ag (j + k) fs σ fs'' σ'' := fun h m n cs => by
  rw [Nat.add_assoc, h₁ h m, h₂ h (m + j), Nat.add_assoc]

/-- One step that goes on with other frames and another store only. -/
theorem GoesTo.one {fs fs' : List (Frame M.toSorts)}
    (hs : ∀ h m, step P H ⟨fs, cx, ag, σ, h, m⟩ = .next ⟨fs', cx, ag, σ', h, m + 1⟩) : GoesTo P H cx ag 1 fs σ fs' σ' := fun h m n cs => by
  rw [Nat.add_comm 1 n]
  simp only [run, hs]

variable {a : AlgId} {pc : Nat} {p : Notation.StepPath} {L : Locals M} {dst : Nat} {below : List (Frame M.toSorts)}

/-- The step at an instruction that is known. -/
theorem step_at {i : Instr} (hf : fetch P a pc = some ⟨p, i⟩) (h : H.State) (m : Nat) :
    step P H ⟨.alg a pc L dst :: below, cx, ag, σ, h, m⟩ =
      seenByProgram P (m + 1) (exec a pc L dst below cx ag (m + 1) p H h ⟨P, below, cx, ag⟩ σ i) := by
  show runLine P H a pc L dst below cx ag σ h m (fetch P a pc) = _
  rw [hf]; rfl

theorem goes_eval {d : Nat} {e : Exp} {v : Value M} (hf : fetch P a pc = some ⟨p, .eval d e⟩) (he : eval ⟨P, below, cx, ag⟩ L e σ = .ok v σ') :
    GoesTo P H cx ag 1 (.alg a pc L dst :: below) σ (.alg a (pc + 1) (setLocal L d v) dst :: below) σ' :=
  .one fun h m => by rw [step_at hf]; simp only [exec, he]; rfl

theorem goes_yes {t : Test} {skip : Nat} (hf : fetch P a pc = some ⟨p, .branch t skip⟩) (ht : test ⟨P, below, cx, ag⟩ L t σ = .ok true σ') :
    GoesTo P H cx ag 1 (.alg a pc L dst :: below) σ (.alg a (pc + 1) L dst :: below) σ' :=
  .one fun h m => by rw [step_at hf]; simp only [exec, ht]; rfl

theorem goes_no {t : Test} {skip : Nat} (hf : fetch P a pc = some ⟨p, .branch t skip⟩) (ht : test ⟨P, below, cx, ag⟩ L t σ = .ok false σ') :
    GoesTo P H cx ag 1 (.alg a pc L dst :: below) σ (.alg a (pc + 1 + skip) L dst :: below) σ' :=
  .one fun h m => by rw [step_at hf]; simp only [exec, ht]; rfl

theorem goes_loop {back : Nat} (hf : fetch P a pc = some ⟨p, .loop back⟩) :
    GoesTo P H cx ag 1 (.alg a pc L dst :: below) σ (.alg a (pc - back) L dst :: below) σ :=
  .one fun h m => by rw [step_at hf]; rfl

theorem goes_next {x r skip : Nat} {v w : Value M} (hf : fetch P a pc = some ⟨p, .next x r skip⟩) (hr : (local? L r).visit = some (some (v, w))) :
    GoesTo P H cx ag 1 (.alg a pc L dst :: below) σ (.alg a (pc + 1) (setLocal (setLocal L r w) x v) dst :: below) σ :=
  .one fun h m => by rw [step_at hf]; simp only [exec, nextOf, hr]; rfl

theorem goes_past {x r skip : Nat} (hf : fetch P a pc = some ⟨p, .next x r skip⟩) (hr : (local? L r).visit = some none) :
    GoesTo P H cx ag 1 (.alg a pc L dst :: below) σ (.alg a (pc + 1 + skip) L dst :: below) σ :=
  .one fun h m => by rw [step_at hf]; simp only [exec, nextOf, hr]; rfl

theorem goes_such {x r skip : Nat} {t : Test} {o : Sought} {L' : Locals M} (hf : fetch P a pc = some ⟨p, .nextSuch x r t skip⟩)
    (hs : seekNext ⟨P, below, cx, ag⟩ t x r mostInAStep L σ = .ok (o, L') σ') :
    GoesTo P H cx ag 1 (.alg a pc L dst :: below) σ
      (.alg a (match o with | .found => pc + 1 | .nothing => pc + 1 + skip | .more => pc) L' dst :: below) σ' :=
  .one fun h m => by rw [step_at hf]; simp only [exec, hs]; cases o <;> rfl

theorem goes_first {x r skip : Nat} {xs : Exp} {t : Test} {found : Bool} {L' : Locals M} (hf : fetch P a pc = some ⟨p, .first x r xs t skip⟩)
    (hs : lookForFirst ⟨P, below, cx, ag⟩ L x r xs t σ = .ok (found, L') σ') :
    GoesTo P H cx ag 1 (.alg a pc L dst :: below) σ (.alg a (match found with | true => pc + 1 | false => pc + 1 + skip) L' dst :: below) σ' :=
  .one fun h m => by rw [step_at hf]; simp only [exec, hs]; cases found <;> rfl

theorem goes_jump {skip : Nat} (hf : fetch P a pc = some ⟨p, .jump skip⟩) :
    GoesTo P H cx ag 1 (.alg a pc L dst :: below) σ (.alg a (pc + 1 + skip) L dst :: below) σ :=
  .one fun h m => by rw [step_at hf]; rfl

theorem goes_search {what : Search} {d x : Nat} {xs : Exp} {t : Test} {found : Option (Value M)} {v : Value M}
    (hf : fetch P a pc = some ⟨p, .search what d x xs t⟩) (hs : lookFor ⟨P, below, cx, ag⟩ L what x xs t σ = .ok found σ')
    (hv : what.answer found = some v) :
    GoesTo P H cx ag 1 (.alg a pc L dst :: below) σ (.alg a (pc + 1) (setLocal (setFound L x found) d v) dst :: below) σ' :=
  .one fun h m => by rw [step_at hf]; simp only [exec, searched, hs, hv]; rfl

theorem goes_assert {t : Test} (hf : fetch P a pc = some ⟨p, .assert t⟩) (ht : test ⟨P, below, cx, ag⟩ L t σ = .ok true σ') :
    GoesTo P H cx ag 1 (.alg a pc L dst :: below) σ (.alg a (pc + 1) L dst :: below) σ' :=
  .one fun h m => by rw [step_at hf]; simp only [exec, ht]; rfl

theorem goes_ret {e : Exp} {v : Value M} {a' : AlgId} {pc' : Nat} {L' : Locals M} {dst' : Nat} (hf : fetch P a pc = some ⟨p, .ret e⟩)
    (he : eval ⟨P, .alg a' pc' L' dst' :: below, cx, ag⟩ L e σ = .ok v σ') :
    GoesTo P H cx ag 1 (.alg a pc L dst :: .alg a' pc' L' dst' :: below) σ (.alg a' pc' (setLocal L' dst v) dst' :: below) σ' :=
  .one fun h m => by rw [step_at hf]; simp only [exec, he]; rfl

theorem goes_call {d : Nat} {f : AlgId} {args : List Exp} {vs vs' : List (Value M)} {q : Proc} {σ₃ : M.Store}
    (hf : fetch P a pc = some ⟨p, .call d (.alg f) args⟩) (ha : evalArgs ⟨P, below, cx, ag⟩ L args σ = .ok vs σ') (hd : P.def? f = some (.proc q))
    (hb : bindArgs false q.params vs σ' = .ok vs' σ'') (hk : q.known P cx ag vs' σ'' = (none, σ₃)) :
    GoesTo P H cx ag 1 (.alg a pc L dst :: below) σ (.alg q.id 0 (initialLocals vs' q.size) d :: .alg a (pc + 1) L dst :: below) σ₃ :=
  .one fun h m => by
    rw [step_at hf]
    simp only [exec, ha]
    show seenByProgram P (m + 1) (match P.def? f with
      | some (.proc q) => asked a pc L dst below cx ag h (m + 1) p P q d (bindArgs false q.params vs σ')
      | some .host => _
      | none => _) = _
    rw [hd]
    show seenByProgram P (m + 1) (asked a pc L dst below cx ag h (m + 1) p P q d (bindArgs false q.params vs σ')) = _
    rw [hb]
    simp only [asked, hk]
    rfl

/-- A call of an algorithm that has no shortcut. -/
theorem known_plain {q : Proc} (h : q.shortcut = none) (P : Program) (cx : List Ref) (ag : Ref) (vs : List (Value M)) (σ : M.Store) : q.known P cx ag vs σ = (none, σ) := by
  unfold Proc.known; rw [h]

/-- A call of any kind, when it is known what it runs. -/
theorem goes_to {d : Nat} {f : Callee} {args : List Exp} {vs vs' : List (Value M)} {t : Target M} {q : Proc} {σ₃ : M.Store} (hf : fetch P a pc = some ⟨p, .call d f args⟩)
    (ha : evalArgs ⟨P, below, cx, ag⟩ L args σ = .ok vs σ') (hm : tooMuch σ' cx f vs = none) (ht : resolve ⟨P, below, cx, ag⟩ σ' f vs = .ok t)
    (hd : P.def? t.alg = some (.proc q)) (hb : bindArgs t.lenient q.params t.args σ' = .ok vs' σ'') (hk : q.known P cx ag vs' σ'' = (none, σ₃)) :
    GoesTo P H cx ag 1 (.alg a pc L dst :: below) σ (.alg q.id 0 (initialLocals vs' q.size) d :: .alg a (pc + 1) L dst :: below) σ₃ :=
  .one fun h m => by
    rw [step_at hf]
    simp only [exec, ha]
    unfold callWith
    simp only [hm, ht]
    unfold enter
    simp only [hd, hb, asked, hk]
    rfl

/-- `?` (§5.2.4.3) of a normal completion. -/
theorem goes_unwrap {d : Nat} {e : Exp} {v w : Value M} (hf : fetch P a pc = some ⟨p, .returnIfAbrupt d e⟩)
    (he : eval ⟨P, below, cx, ag⟩ L e σ = .ok (.completion n%"normal" v w) σ') :
    GoesTo P H cx ag 1 (.alg a pc L dst :: below) σ (.alg a (pc + 1) (setLocal L d v) dst :: below) σ' :=
  .one fun h m => by rw [step_at hf]; simp only [exec, he]; rfl

/-- `r.[[f]]` gets a value, for a Record. -/
theorem goes_put {e e' : Exp} {f : Name} {r : Ref} {v : Value M} (hf : fetch P a pc = some ⟨p, .setField e f e'⟩)
    (he : evalAll ⟨P, below, cx, ag⟩ L [e, e'] σ = .ok [.record r, v] σ') :
    GoesTo P H cx ag 1 (.alg a pc L dst :: below) σ (.alg a (pc + 1) L dst :: below) (M.setField σ' r f v) :=
  .one fun h m => by rw [step_at hf]; simp only [exec, he]; rfl

/-- `o.[[f]]` gets a value, for an object that has this internal slot (§6.1.7.2). -/
theorem goes_slot {e e' : Exp} {f : Name} {o : Ref} {v : Value M} (hf : fetch P a pc = some ⟨p, .setField e f e'⟩)
    (he : evalAll ⟨P, below, cx, ag⟩ L [e, e'] σ = .ok [.obj o, v] σ') (is : isThere (M.field σ' o f) = true) :
    GoesTo P H cx ag 1 (.alg a pc L dst :: below) σ (.alg a (pc + 1) L dst :: below) (M.setField σ' o f v) :=
  .one fun h m => by
    rw [step_at hf]
    simp only [exec, he]
    unfold putInField
    simp only [is]
    rfl

/-- `!` (§5.2.4.3) of a normal completion. -/
theorem goes_must {d : Nat} {e : Exp} {v w : Value M} (hf : fetch P a pc = some ⟨p, .mustBeNormal d e⟩)
    (he : eval ⟨P, below, cx, ag⟩ L e σ = .ok (.completion n%"normal" v w) σ') :
    GoesTo P H cx ag 1 (.alg a pc L dst :: below) σ (.alg a (pc + 1) (setLocal L d v) dst :: below) σ' :=
  .one fun h m => by rw [step_at hf]; simp only [exec, he]; rfl

/-- What a call of a syntax-directed operation runs: the rule for the node, with the children that it refers to. -/
theorem goes_sdo {d : Nat} {op : Name} {args : List Exp} {vs vs' : List (Value M)} {tree : Ref} {n : ParseNode} {table : SdoTable} {r : Rule}
    {n' : ParseNode} {q : Proc} {σ₃ : M.Store} (hf : fetch P a pc = some ⟨p, .call d (.sdo op) args⟩)
    (ha : evalArgs ⟨P, below, cx, ag⟩ L args σ = .ok (.node tree n :: vs) σ') (ht : P.sdos.find? op = some table)
    (hr : findRule table n = some (r, n')) (he : Nat.beq op n%"Evaluation" = false) (hd : P.def? r.proc = some (.proc q))
    (hb : bindArgs false q.params (.node tree n' :: kidArgs tree n'.kids r.kids ++ vs) σ' = .ok vs' σ'') (hk : q.known P cx ag vs' σ'' = (none, σ₃)) :
    GoesTo P H cx ag 1 (.alg a pc L dst :: below) σ (.alg q.id 0 (initialLocals vs' q.size) d :: .alg a (pc + 1) L dst :: below) σ₃ :=
  .one fun h m => by
    rw [step_at hf]
    simp only [exec, ha]
    have hres : resolve ⟨P, below, cx, ag⟩ σ' (.sdo op) (.node tree n :: vs) =
        .ok ⟨r.proc, .node tree n' :: kidArgs tree n'.kids r.kids ++ vs, false⟩ := by
      show (match P.sdos.find? op with
        | some table => match findRule table n with
          | some (r, n) => Except.ok (ruleTarget σ' op tree vs r n)
          | none => _
        | none => _) = _
      rw [ht]
      simp only [hr]
      unfold ruleTarget
      rw [he]
    show seenByProgram P (m + 1) (enter a pc L dst below cx ag (m + 1) p P H h d σ σ' (resolve ⟨P, below, cx, ag⟩ σ' (.sdo op) (.node tree n :: vs))) = _
    rw [hres]
    show seenByProgram P (m + 1) (match P.def? r.proc with
      | some (.proc q) => asked a pc L dst below cx ag h (m + 1) p P q d (bindArgs false q.params _ σ')
      | some .host => _
      | none => _) = _
    rw [hd]
    show seenByProgram P (m + 1) (asked a pc L dst below cx ag h (m + 1) p P q d (bindArgs false q.params _ σ')) = _
    rw [hb]
    simp only [asked, hk]
    rfl

/-! ## Steps that change the execution context stack -/

/-- `GoesTo` when the execution context stack may be another one afterwards. -/
def Comes (P : Program) (H : HostOps M) (ag : Ref) (k : Nat) (cx : List Ref) (fs : List (Frame M.toSorts)) (σ : M.Store) (cx' : List Ref)
    (fs' : List (Frame M.toSorts)) (σ' : M.Store) : Prop :=
  ∀ h m n cs, run (k + n) P H ⟨fs, cx, ag, σ, h, m⟩ cs = run n P H ⟨fs', cx', ag, σ', h, m + k⟩ cs

theorem GoesTo.comes {k : Nat} {fs fs' : List (Frame M.toSorts)} (h : GoesTo P H cx ag k fs σ fs' σ') : Comes P H ag k cx fs σ cx fs' σ' := h

theorem Comes.trans {j k : Nat} {cx' cx'' : List Ref} {fs fs' fs'' : List (Frame M.toSorts)} (h₁ : Comes P H ag j cx fs σ cx' fs' σ')
    (h₂ : Comes P H ag k cx' fs' σ' cx'' fs'' σ'') : Comes P H ag (j + k) cx fs σ cx'' fs'' σ'' := fun h m n cs => by
  rw [Nat.add_assoc, h₁ h m, h₂ h (m + j), Nat.add_assoc]

theorem goes_act {act : Notation.Action} {args : List Exp} {vs : List (Value M)} {cx' : List Ref} (hf : fetch P a pc = some ⟨p, .act act args⟩)
    (he : evalArgs ⟨P, below, cx, ag⟩ L args σ = .ok vs σ') (ha : Act.run act ⟨P, below, cx, ag⟩ vs σ' cx = .ok σ'' cx') :
    Comes P H ag 1 cx (.alg a pc L dst :: below) σ cx' (.alg a (pc + 1) L dst :: below) σ'' := fun h m n cs => by
  rw [Nat.add_comm 1 n]
  have hs : step P H ⟨.alg a pc L dst :: below, cx, ag, σ, h, m⟩ = .next ⟨.alg a (pc + 1) L dst :: below, cx', ag, σ'', h, m + 1⟩ := by
    rw [step_at hf]; simp only [exec, he, actOn, ha, acted, goOn]; rfl
  simp only [run, hs]

end Ecma.Machine
