import Ecma.Machine.Eval

/-!
# What an expression reads

`Exp.reads r e` says whether an expression reads the local `r`, and `Test.reads` the same of a condition. What doesn't read it gives the same with any
value in it (`eval_same`, `test_same`), so code can leave out what only that local would have.
-/

namespace Ecma.Machine

open Notation

mutual
/-- Whether an expression reads the local `r`. -/
def Exp.reads (r : Nat) : Exp → Bool
  | .var i => Nat.beq i r
  | .lit _ => false
  | .list es | .record _ _ es | .prim _ es | .childNodes es | .byValue _ es => Exp.anyReads r es
  | .field e _ | .elements e | .asCompletion e | .earlyErrors e => e.reads r
  | .index a b | .parse a b | .same _ a b => a.reads r || b.reads r
  | .closure _ is => is.any (Nat.beq r)
/-- Whether one of some expressions does. -/
def Exp.anyReads (r : Nat) : List Exp → Bool
  | [] => false
  | e :: es => e.reads r || Exp.anyReads r es
end

mutual
/-- Whether a condition reads the local `r`. -/
def Test.reads (r : Nat) : Test → Bool
  | .is a b | .compare _ a b | .contains a b | .compareByValue _ a b | .containsByValue a b => a.reads r || b.reads r
  | .isOneOf a bs | .isByValue a bs => a.reads r || Exp.anyReads r bs
  | .isA e _ | .isPresent e | .hasField e _ | .hasSlot e _ | .hasInternalMethod e _ | .isInstanceOf e _ | .isAByValue e _ => e.reads r
  | .pred _ es => Exp.anyReads r es
  | .not c => c.reads r
  | .and cs | .or cs => Test.anyReads r cs
/-- Whether one of some conditions does. -/
def Test.anyReads (r : Nat) : List Test → Bool
  | [] => false
  | c :: cs => c.reads r || Test.anyReads r cs
end

variable {M : Model} {E : Env M} {r : Nat}

/-- The same locals, but for `r`. -/
def SameBut (r : Nat) (L L' : Locals M) : Prop := L.size = L'.size ∧ ∀ i, i ≠ r → local? L i = local? L' i

theorem SameBut.set {L L' : Locals M} (h : SameBut r L L') (i : Nat) (v : Value M) : SameBut r (setLocal L i v) (setLocal L' i v) := by
  refine ⟨by rw [size_setLocal, size_setLocal, h.1], fun j hj => ?_⟩
  by_cases hi : i = j
  · subst hi
    by_cases hs : i < L.size
    · rw [local?_same v hs, local?_same v (h.1 ▸ hs)]
    · have out (K : Locals M) (hK : ¬i < K.size) : local? (setLocal K i v) i = .absent := by
        rw [local?_eq, setLocal_eq]
        simp only [localAt, setLocalAt, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
        simp [hK]
      rw [out L hs, out L' (h.1 ▸ hs)]
  · rw [local?_apart v hi, local?_apart v hi]; exact h.2 j hj

/-- Other locals with the same but one. -/
theorem SameBut.of_set (L : Locals M) (r : Nat) (v w : Value M) : SameBut r (setLocal L r v) (setLocal L r w) :=
  ⟨by rw [size_setLocal, size_setLocal], fun i hi => by rw [local?_apart v (Ne.symm hi), local?_apart w (Ne.symm hi)]⟩

section
variable {L L' : Locals M}

theorem capture_same (h : SameBut r L L') : ∀ {is : List Nat}, is.any (Nat.beq r) = false → capture L is = capture L' is
  | [], _ => rfl
  | i :: is, hr => by
    rw [List.any_cons, Bool.or_eq_false_iff] at hr
    show local? L i :: capture L is = local? L' i :: capture L' is
    rw [h.2 i (by rintro rfl; rw [Nat.beq_refl] at hr; cases hr.1), capture_same h hr.2]

mutual
/-- spec 002 FR3: an expression that doesn't read a local gives the same with any value in it. -/
theorem eval_same (h : SameBut r L L') : ∀ (e : Exp) (σ : M.Store), e.reads r = false → eval E L e σ = eval E L' e σ
  | .var i, σ, hr => by
    show readLocal (local? L i) σ = readLocal (local? L' i) σ
    rw [h.2 i (by rintro rfl; unfold Exp.reads at hr; rw [Nat.beq_refl] at hr; cases hr)]
  | .lit _, _, _ => rfl
  | .list es, σ, hr => congrArg makeList (evalAll_same h es σ hr)
  | .record s fs es, σ, hr => congrArg (makeRecord s fs) (evalAll_same h es σ hr)
  | .field e f, σ, hr => congrArg (getField E f) (eval_same h e σ hr)
  | .index a b, σ, hr => by
    unfold Exp.reads at hr; rw [Bool.or_eq_false_iff] at hr
    show getElement (eval E L b) (eval E L a σ) = getElement (eval E L' b) (eval E L' a σ)
    rw [eval_same h a σ hr.1, funext fun σ => eval_same h b σ hr.2]
  | .prim p es, σ, hr => congrArg (runPrim p E) (evalArgs_same h es σ hr)
  | .closure a is, σ, hr => by
    show Res.ok (Val.closure a (capture L is)) σ = Res.ok (Val.closure a (capture L' is)) σ
    rw [capture_same h hr]
  | .elements e, σ, hr => congrArg elementsOf (eval_same h e σ hr)
  | .childNodes es, σ, hr => congrArg childNodesOf (evalArgs_same h es σ hr)
  | .asCompletion e, σ, hr => congrArg toCompletion (eval_same h e σ hr)
  | .parse a b, σ, hr => by
    unfold Exp.reads at hr; rw [Bool.or_eq_false_iff] at hr
    show parseValues E (andThen (fun σ => andThen (.ok []) (eval E L b σ)) (eval E L a σ)) =
      parseValues E (andThen (fun σ => andThen (.ok []) (eval E L' b σ)) (eval E L' a σ))
    rw [eval_same h a σ hr.1, funext fun σ => congrArg (andThen (.ok [])) (eval_same h b σ hr.2)]
  | .earlyErrors e, σ, hr => congrArg (earlyErrorsOf E.prog) (eval_same h e σ hr)
  | .byValue p es, σ, hr => congrArg (runPrimByValue p E) (evalArgs_same h es σ hr)
  | .same how a b, σ, hr => by
    unfold Exp.reads at hr; rw [Bool.or_eq_false_iff] at hr
    show compareTwoValues how (andThen (fun σ => andThen (.ok []) (eval E L b σ)) (eval E L a σ)) =
      compareTwoValues how (andThen (fun σ => andThen (.ok []) (eval E L' b σ)) (eval E L' a σ))
    rw [eval_same h a σ hr.1, funext fun σ => congrArg (andThen (.ok [])) (eval_same h b σ hr.2)]
theorem evalAll_same (h : SameBut r L L') : ∀ (es : List Exp) (σ : M.Store), Exp.anyReads r es = false → evalAll E L es σ = evalAll E L' es σ
  | [], _, _ => rfl
  | e :: es, σ, hr => by
    unfold Exp.anyReads at hr; rw [Bool.or_eq_false_iff] at hr
    show andThen (evalAll E L es) (eval E L e σ) = andThen (evalAll E L' es) (eval E L' e σ)
    rw [eval_same h e σ hr.1, funext fun σ => evalAll_same h es σ hr.2]
theorem evalArgs_same (h : SameBut r L L') : ∀ (es : List Exp) (σ : M.Store), Exp.anyReads r es = false → evalArgs E L es σ = evalArgs E L' es σ
  | [], _, _ => rfl
  | e :: es, σ, hr => by
    unfold Exp.anyReads at hr; rw [Bool.or_eq_false_iff] at hr
    have ih := evalArgs_same h es σ hr.2
    cases e with
    | var i =>
      show prependTo (local? L i) (evalArgs E L es σ) = prependTo (local? L' i) (evalArgs E L' es σ)
      rw [h.2 i (by rintro rfl; have := hr.1; unfold Exp.reads at this; rw [Nat.beq_refl] at this; cases this), ih]
    | _ =>
      have he := eval_same h _ σ hr.1
      show andThen (evalArgs E L es) (eval E L _ σ) = andThen (evalArgs E L' es) (eval E L' _ σ)
      rw [he, funext fun σ => evalArgs_same h es σ hr.2]
end

mutual
/-- spec 002 FR3: the same of a condition. -/
theorem test_same (h : SameBut r L L') : ∀ (c : Test) (σ : M.Store), c.reads r = false → test E L c σ = test E L' c σ
  | .is a b, σ, hr => congrArg (aboutAll areSame) (evalAll_same h [a, b] σ (by simpa [Exp.anyReads, Test.reads] using hr))
  | .isOneOf a bs, σ, hr => congrArg (aboutAll firstIsAmong) (evalAll_same h (a :: bs) σ hr)
  | .isA e t, σ, hr => congrArg (isAOf E t) (eval_same h e σ hr)
  | .compare op a b, σ, hr => congrArg (aboutAll (compareTwo op)) (evalAll_same h [a, b] σ (by simpa [Exp.anyReads, Test.reads] using hr))
  | .not c, σ, hr => congrArg negate (test_same h c σ hr)
  | .and cs, σ, hr => testAll_same h cs σ hr
  | .or cs, σ, hr => testAny_same h cs σ hr
  | .isPresent e, σ, hr => congrArg (aboutAll onePresent) (evalArgs_same h [e] σ (by simpa [Exp.anyReads, Test.reads] using hr))
  | .hasField e f, σ, hr => congrArg (about _) (eval_same h e σ hr)
  | .hasSlot e f, σ, hr => congrArg (about _) (eval_same h e σ hr)
  | .hasInternalMethod e m, σ, hr => congrArg (about _) (eval_same h e σ hr)
  | .contains a b, σ, hr => congrArg containsOf (evalAll_same h [a, b] σ (by simpa [Exp.anyReads, Test.reads] using hr))
  | .isInstanceOf e alts, σ, hr => congrArg (about _) (eval_same h e σ hr)
  | .pred p es, σ, hr => congrArg (aboutAll _) (evalAll_same h es σ hr)
  | .isByValue a bs, σ, hr => congrArg (aboutAll _) (evalAll_same h (a :: bs) σ hr)
  | .isAByValue e t, σ, hr => congrArg (about _) (eval_same h e σ hr)
  | .compareByValue op a b, σ, hr => congrArg (aboutAll _) (evalAll_same h [a, b] σ (by simpa [Exp.anyReads, Test.reads] using hr))
  | .containsByValue a b, σ, hr => congrArg (aboutAll _) (evalAll_same h [a, b] σ (by simpa [Exp.anyReads, Test.reads] using hr))
theorem testAll_same (h : SameBut r L L') : ∀ (cs : List Test) (σ : M.Store), Test.anyReads r cs = false → testAll E L cs σ = testAll E L' cs σ
  | [], _, _ => rfl
  | c :: cs, σ, hr => by
    unfold Test.anyReads at hr; rw [Bool.or_eq_false_iff] at hr
    show ifTrue (testAll E L cs) (test E L c σ) = ifTrue (testAll E L' cs) (test E L' c σ)
    rw [test_same h c σ hr.1, funext fun σ => testAll_same h cs σ hr.2]
theorem testAny_same (h : SameBut r L L') : ∀ (cs : List Test) (σ : M.Store), Test.anyReads r cs = false → testAny E L cs σ = testAny E L' cs σ
  | [], _, _ => rfl
  | c :: cs, σ, hr => by
    unfold Test.anyReads at hr; rw [Bool.or_eq_false_iff] at hr
    show ifFalse (testAny E L cs) (test E L c σ) = ifFalse (testAny E L' cs) (test E L' c σ)
    rw [test_same h c σ hr.1, funext fun σ => testAny_same h cs σ hr.2]
end

end

/-! Searches don't read it either when what they ask doesn't. -/

theorem seek_same {c : Test} (hc : c.reads r = false) (x : Nat) (wanted : Bool) : ∀ (vs : List (Value M)) {L L' : Locals M}, SameBut r L L' →
    ∀ σ : M.Store, seek E c x wanted vs L σ = seek E c x wanted vs L' σ
  | [], _, _, _, _ => rfl
  | v :: vs, L, L', h, σ => by
    have h := h.set x v
    unfold seek
    simp only [test_same h c σ hc]
    split
    · split
      · rfl
      · rfl
      · exact seek_same hc x wanted vs h _
    · rfl

theorem seekOne_same {c : Test} (hc : c.reads r = false) (x : Nat) : ∀ (vs : List (Value M)) (found : Option (Value M)) {L L' : Locals M},
    SameBut r L L' → ∀ σ : M.Store, seekOne E c x vs found L σ = seekOne E c x vs found L' σ
  | [], _, _, _, _, _ => rfl
  | v :: vs, found, L, L', h, σ => by
    have h := h.set x v
    unfold seekOne
    simp only [test_same h c σ hc]
    split
    · split
      · rfl
      · exact seekOne_same hc x vs _ h _
    · exact seekOne_same hc x vs _ h _
    · rfl

theorem lookFor_same {L L' : Locals M} (h : SameBut r L L') (what : Search) (x : Nat) {xs : Exp} {c : Test} (hx : xs.reads r = false)
    (hc : c.reads r = false) (σ : M.Store) : lookFor E L what x xs c σ = lookFor E L' what x xs c σ := by
  unfold lookFor
  rw [eval_same h (.elements xs) σ hx]
  unfold find
  split
  · split
    · exact seek_same hc x true _ h _
    · exact seek_same hc x true _ h _
    · exact seek_same hc x false _ h _
    · exact seekOne_same hc x _ _ h _
  · rfl

end Ecma.Machine
