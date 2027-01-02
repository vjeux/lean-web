import EcmaEngine.Kept

/-!
# The calls of a run (§6.1.7.3)

A call of an internal method begins with the step that performs it, and ends with the step that gives its value to the activation that performed it. Everything in between runs on top of that one: the
method itself, the traps and getters that it calls, and what these do. A call that is left by an error further down, or that never ends, has no end here.

`Setting.called`: the value that comes back, and the store then, are what is known of the algorithm that was called. This goes along the run with the activations that wait for the call as the ones
that are followed (`Sound`): while they wait there is something on top of them, so it can only end with its value.
-/

namespace EcmaEngine.Invariants

open Ecma Ecma.Machine EcmaEngine.ShortcutCorrect EcmaEngine.Additions KernelTest

variable {M : Model} {H : HostOps M} {P : Machine.Program} {S : Specs M} {B : Followed M} {b σ : M.Store}

/-- What is followed is at the bottom of all activations. -/
theorem Stack.long {n : Nat} (hB : ∀ Q d fs, B Q d fs → n ≤ fs.length) {Q : Value M → M.Store → Prop} {d : Nat} {fs : List (Frame M.toSorts)} (h : Stack P H S B σ Q d fs) : n ≤ fs.length := by
  induction h with
  | known h => exact hB _ _ _ h
  | alg _ _ _ ih => exact Nat.le_succ_of_le ih
  | resumed _ ih => exact Nat.le_succ_of_le ih

/-- So there are more of them while the call goes on. -/
theorem Runs.long {n : Nat} (hB : ∀ Q d fs, B Q d fs → n ≤ fs.length) {fs : List (Frame M.toSorts)} (h : Runs P H S B b σ fs) : n < fs.length := by
  cases h with
  | alg _ _ below => exact Nat.lt_succ_of_le (below.long hB)
  | part _ _ _ _ below => exact Nat.lt_succ_of_lt (Nat.lt_succ_of_le (below.long hB))

/-- The configurations of a run, one step after the other. -/
def IsRun (P : Machine.Program) (H : HostOps M) (at_ : Nat → Config M H) (last : Nat) : Prop := ∀ i, i < last → ∃ x, Step P H (at_ i) x (at_ (i + 1))

/-- A call that the step after the configuration `i` performs, and that the step before the configuration `j` ends with the value `v`. The activation that performs it is at the instruction
"_d_ = f(args)", and the values `vs` of these arguments are found in a store that has nothing but what it had and what they made. -/
structure Call (P : Machine.Program) (at_ : Nat → Config M H) (f : Callee) (vs : List (Value M)) (v : Value M) (i j : Nat) : Prop where
  before : i < j
  performs : ∃ a pc L dst rest p d args σ₁, (at_ i).frames = .alg a pc L dst :: rest ∧ Machine.fetch P a pc = some ⟨p, .call d f args⟩ ∧ d < L.size ∧
    Machine.evalArgs (env P (at_ i) rest) L args (at_ i).store = .ok vs σ₁ ∧
    -- whatever runs until the end is on top of the activation that waits
    (∀ k, i < k → k < j → rest.length + 1 < (at_ k).frames.length) ∧ (at_ j).frames = .alg a (pc + 1) (setLocal L d v) dst :: rest

/-- Control has just come to the innermost activation: no algorithm is in the middle of what it does to an object. -/
def Settled (P : Machine.Program) (at_ : Nat → Config M H) (k : Nat) : Prop := Sound P H (specs P) nobody (at_ k).store (at_ k)

section
variable (s : Setting M P H) {at_ : Nat → Config M H} {last : Nat} {vs : List (Value M)} {v : Value M} {i j : Nat}
include s

/-- Where the innermost activation got control: every configuration of a run has such a store, and it is a later one than those before. -/
theorem Setting.along (hr : IsRun P H at_ last) (h₀ : Sound P H (specs P) nobody b (at_ 0)) : ∀ i, i ≤ last → ∃ b', Sound P H (specs P) nobody b' (at_ i) ∧ Stays P b b'
  | 0, _ => ⟨b, h₀, .refl b⟩
  | i + 1, hi => by
    obtain ⟨b₁, h₁, hl₁⟩ := Setting.along hr h₀ i (Nat.le_of_succ_le hi)
    obtain ⟨x, hx⟩ := hr i hi
    obtain ⟨b₂, h₂, hl₂⟩ := s.runs h₁ (.step hx .refl)
    exact ⟨b₂, h₂, hl₁.trans hl₂⟩

/-- Every object keeps from there on what the invariants rest on. -/
theorem Setting.stays {k m : Nat} (hr : IsRun P H at_ last) (h : Settled P at_ k) (hkm : k ≤ m) (hm : m ≤ last) : Stays P (at_ k).store (at_ m).store := by
  obtain ⟨b', h', hl⟩ := s.along (at_ := fun n => at_ (k + n)) (last := last - k) (b := (at_ k).store) (fun n hn => hr (k + n) (by omega)) h (m - k) (Nat.sub_le_sub_right hm k)
  have h' : Sound P H (specs P) nobody b' (at_ (k + (m - k))) := h'
  rw [Nat.add_sub_cancel' hkm] at h'
  exact hl.trans (s.now h')

omit s in
/-- A step of a call puts one activation on top, or leaves no more than there are. -/
theorem step_calls (ha : Answers M) {c c' : Config M H} {x : Option H.Choice} {a : AlgId} {pc d dst : Nat} {L : Locals M} {fs : List (Frame M.toSorts)} {p : Notation.StepPath} {f : Callee} {args : List Exp}
    (hs : Step P H c x c') (hf : c.frames = .alg a pc L dst :: fs) (hi : Machine.fetch P a pc = some ⟨p, .call d f args⟩) :
    c'.frames.length ≤ fs.length + 1 ∨ ∃ g L₁, c'.frames = .alg g 0 L₁ d :: .alg a (pc + 1) L dst :: fs := by
  have same {e : Instr} {p' : Notation.StepPath} {alg pc₁ L₁ dst₁ fs₁} (i : Runs1 P c alg pc₁ L₁ dst₁ fs₁ p' e) : alg = a ∧ pc₁ = pc ∧ L₁ = L ∧ dst₁ = dst ∧ fs₁ = fs ∧ e = .call d f args := by
    have he := hf.symm.trans i.frames
    injection he with he hfs
    injection he with h₁ h₂ h₃ h₄
    subst h₁ h₂ h₃ h₄ hfs
    have hi' := i.fetch
    rw [hi] at hi'
    injection hi' with hi'; injection hi' with _ hi'
    exact ⟨rfl, rfl, rfl, rfl, rfl, hi'.symm⟩
  cases hs with
  | call i => obtain ⟨rfl, rfl, rfl, rfl, rfl, e⟩ := same i; cases e; exact .inr ⟨_, _, rfl⟩
  | hostCall i => obtain ⟨rfl, rfl, rfl, rfl, rfl, e⟩ := same i; cases e; exact .inr ⟨_, _, rfl⟩
  | limit i hx hl hd =>
    obtain ⟨_, _, _, _, rfl, _⟩ := same i
    obtain ⟨_, hfr⟩ := exec_limit ha hx
    refine .inl (Nat.le_succ_of_le ?_)
    unfold limitError at hl
    rw [hfr] at hl
    simp only at hl
    split at hl
    · next hth =>
      split at hl
      · cases hl; exact Nat.le_trans (deliver_length hd) (Nat.le_of_lt_succ (thrower_length hth))
      · cases hl
    · cases hl
  | resume i | resumeStart i | suspend i | ret i | propagate i => cases (same i).2.2.2.2.2
  | known i | callTooMuch i | host i | hostChoice i | eval i | setFieldRecord i | setFieldObject i | setElem i | act i | unwrap i | mustBeNormal i | jump i | loop i | branchYes i | branchNo i | nextElement i
  | noElement i | nextSuch i | noneSuch i | noneYet i | first i | notFirst i | search i | assert i => obtain ⟨_, _, _, _, rfl, _⟩ := same i; exact .inl (Nat.le_refl _)

omit s in
theorem setLocal_inj {L : Locals M} {d : Nat} {v w : Value M} (hd : d < L.size) (h : setLocal L d v = setLocal L d w) : v = w := by
  have := congrArg (fun L => local? L d) h
  simpa only [local?_same _ hd] using this

omit s in
/-- A call that gives its value in the step that performs it: a host answers it, or it is an error at a limit. -/
theorem over_at_once (ha : Answers M) (hp : HasNoShortcuts P) {c c' : Config M H} {x : Option H.Choice} {a : AlgId} {pc d dst : Nat} {L : Locals M} {fs : List (Frame M.toSorts)} {p : Notation.StepPath} {f : Callee}
    {args : List Exp} {σ₁ : M.Store} (hs : Step P H c x c') (hf : c.frames = .alg a pc L dst :: fs) (hi : Machine.fetch P a pc = some ⟨p, .call d f args⟩) (he : evalArgs (env P c fs) L args c.store = .ok vs σ₁)
    (hd : d < L.size) (hf' : c'.frames = .alg a (pc + 1) (setLocal L d v) dst :: fs) : (∃ t, resolve (env P c fs) σ₁ f vs = .ok t ∧ P.def? t.alg = some .host) ∨ IsLimit v := by
  have same {e : Instr} {p' : Notation.StepPath} {alg pc₁ L₁ dst₁ fs₁} (i : Runs1 P c alg pc₁ L₁ dst₁ fs₁ p' e) : alg = a ∧ pc₁ = pc ∧ L₁ = L ∧ dst₁ = dst ∧ fs₁ = fs ∧ e = .call d f args := by
    have he := hf.symm.trans i.frames
    injection he with he hfs
    injection he with h₁ h₂ h₃ h₄
    subst h₁ h₂ h₃ h₄ hfs
    have hi' := i.fetch
    rw [hi] at hi'
    injection hi' with hi'; injection hi' with _ hi'
    exact ⟨rfl, rfl, rfl, rfl, rfl, hi'.symm⟩
  -- the value that the local gets
  have got {w : Value M} (h : (Frame.alg a (pc + 1) (setLocal L d w) dst :: fs : List (Frame M.toSorts)) = .alg a (pc + 1) (setLocal L d v) dst :: fs) : w = v := by
    injection h with h _
    injection h with _ _ h _
    exact setLocal_inj hd h
  have longer {g : AlgId} {L₁ : Locals M} {d₁ : Nat} (h : (.alg g 0 L₁ d₁ :: .alg a (pc + 1) L dst :: fs : List (Frame M.toSorts)) = .alg a (pc + 1) (setLocal L d v) dst :: fs) : False := by
    have := congrArg List.length h
    simp at this
  cases hs with
  | call i => obtain ⟨rfl, rfl, rfl, rfl, rfl, e⟩ := same i; cases e; exact (longer hf').elim
  | hostCall i => obtain ⟨rfl, rfl, rfl, rfl, rfl, e⟩ := same i; cases e; exact (longer hf').elim
  | known i _ _ _ hd _ hk => exact absurd ((known_plain (hp _ _ hd) ..).symm.trans hk) nofun
  | callTooMuch i => obtain ⟨rfl, rfl, rfl, rfl, rfl, e⟩ := same i; cases e; exact .inr ⟨_, _, (got hf').symm⟩
  | host i he' _ ht hh => obtain ⟨rfl, rfl, rfl, rfl, rfl, e⟩ := same i; cases e; rw [he] at he'; cases he'; exact .inl ⟨_, ht, hh⟩
  | hostChoice i he' _ ht hh => obtain ⟨rfl, rfl, rfl, rfl, rfl, e⟩ := same i; cases e; rw [he] at he'; cases he'; exact .inl ⟨_, ht, hh⟩
  | limit i hx hl hd' =>
    -- an error at a limit goes to an activation below this one
    obtain ⟨_, _, _, _, rfl, _⟩ := same i
    obtain ⟨_, hfr⟩ := exec_limit ha hx
    unfold limitError at hl
    rw [hfr] at hl
    simp only at hl
    split at hl
    · next hth =>
      split at hl
      · cases hl
        have h₁ := Nat.le_trans (deliver_length hd') (Nat.le_of_lt_succ (thrower_length hth))
        have h₂ := congrArg List.length hf'
        simp only [List.length_cons] at h₂
        omega
      · cases hl
    · cases hl
  | resume i | resumeStart i | suspend i | ret i | propagate i | eval i | setFieldRecord i | setFieldObject i | setElem i | act i | unwrap i | mustBeNormal i | jump i | loop i | branchYes i | branchNo i
  | nextElement i | noElement i | nextSuch i | noneSuch i | noneYet i | first i | notFirst i | search i | assert i => cases (same i).2.2.2.2.2

/-- The activations that wait for a call, with what is known of its value. -/
def waiting (Q : Value M → M.Store → Prop) (d : Nat) (fs : List (Frame M.toSorts)) : Followed M := fun Q' d' fs' => Q' = Q ∧ d' = d ∧ fs' = fs

/-- While a call goes on, what is known of it stays with the activations that wait; at its end they get a value of which that is so. -/
theorem Setting.walks {Q : Value M → M.Store → Prop} {d : Nat} {fs : List (Frame M.toSorts)} (hr : IsRun P H at_ last) (hj : j ≤ last) (hon : ∀ k, i < k → k < j → fs.length < (at_ k).frames.length)
    (hlen : (at_ j).frames.length = fs.length) (h : ∃ b, Sound P H (specs P) (waiting Q d fs) b (at_ (i + 1))) :
    ∀ k, i < k → k < j → ∃ b, Sound P H (specs P) (waiting Q d fs) b (at_ k) := by
  intro k
  induction k with
  | zero => intro hk; cases hk
  | succ k ih =>
    intro hk hkj
    by_cases e : k = i
    · subst e; exact h
    obtain ⟨b, hb⟩ := ih (by omega) (by omega)
    obtain ⟨x, hx⟩ := hr k (by omega)
    rcases hb.step s.answers s.plain s.host.spares s.checked.minds s.verified hx with ⟨b', h', _⟩ | ⟨v, ⟨Q', d', fs', ⟨_, _, rfl⟩, _, hd⟩, _⟩ | ⟨Q', d', fs', ⟨_, _, rfl⟩, hlt⟩
    · exact ⟨b', h'⟩
    · exact absurd (deliver_length hd) (Nat.not_le_of_lt (hon (k + 1) hk hkj))
    · exact absurd (hon (k + 1) hk hkj) (Nat.not_lt_of_lt hlt)

/-- What a call gives: what is known of the algorithm that it begins, or what a host answers, or an error at a limit. -/
theorem Setting.called {f : Callee} {c₀ : M.Store} (hr : IsRun P H at_ last) (h₀ : Sound P H (specs P) nobody c₀ (at_ 0)) (hj : j ≤ last) (hc : Call P at_ f vs v i j) (hf : f ≠ .alg n%"MakeBasicObject") :
    ∃ (E : Env M) (σ₁ : M.Store), E.prog = P ∧ Grows (at_ i).store σ₁ ∧
      ((∃ q L₁, CanBegin P H E σ₁ f vs q L₁ (at_ (i + 1)).store ∧ Gives P (specs P) q.id L₁ (at_ (i + 1)).store v (at_ j).store ∧ i + 1 < j ∧ Settled P at_ (i + 1) ∧ Settled P at_ j) ∨
        (∃ t, resolve E σ₁ f vs = .ok t ∧ P.def? t.alg = some .host) ∨ IsLimit v) := by
  obtain ⟨hij, a, pc, L, dst, rest, p, d, args, σ₁, hfr, hi, hd, he, hon, hend⟩ := hc
  obtain ⟨b₁, h₁, _⟩ := s.along hr h₀ i (by omega)
  obtain ⟨x, hx⟩ := hr i (by omega)
  have hg : Grows (at_ i).store σ₁ := grows_ok (evalArgs_adds s.answers _ _ _ _) he
  refine ⟨env P (at_ i) rest, σ₁, rfl, hg, ?_⟩
  by_cases hlast : j = i + 1
  · -- it is over at once
    subst hlast
    exact .inr (over_at_once s.answers s.plain hx hfr hi he hd hend)
  -- what it begins
  obtain ⟨g, L₁, hbeg⟩ : ∃ g L₁, (at_ (i + 1)).frames = .alg g 0 L₁ d :: .alg a (pc + 1) L dst :: rest := by
    rcases step_calls s.answers hx hfr hi with h | h
    · exact absurd h (Nat.not_le_of_lt (hon (i + 1) (by omega) (by omega)))
    · exact h
  obtain ⟨p', f', args', E, vs', σ₁', q, hi', rfl, he', rfl, hb⟩ := step_begins s.answers s.plain hx hfr hbeg
  rw [hi] at hi'; cases hi'
  rw [he] at he'; cases he'
  refine .inl ⟨q, L₁, hb, ?_⟩
  have hlong := hon (i + 1) (by omega) (by omega)
  -- the algorithm is no part of the one that calls it
  have hq : ¬(specs (M := M) P).quick q.id := by
    intro hq
    have hq : q.id = n%"MakeBasicObject" := hq
    obtain ⟨t, ws, ht, _, ⟨hdef, _⟩ | ⟨_, k, h, h', c, as, σ₃, ho, hdef, _⟩⟩ := hb
    · have hid := s.checked.ids _ _ hdef
      have hn := resolve_named ht (fun op table n r n' h₁ h₂ => (s.checked.rules op table n r n' h₁ h₂).1) (by rw [← hid, hq]; rfl)
      exact hf (by rw [hn, ← hid, hq])
    · have hid := s.checked.ids _ _ hdef
      have := (s.host.spares.call ho).2.1
      rw [← hid, hq] at this; cases this
  -- the activation that waits, and those below it, are followed from here
  obtain ⟨b₂, h₂, hs₂⟩ : ∃ b₂, Sound P H (specs P) nobody b₂ (at_ (i + 1)) ∧ True := (s.along hr h₀ (i + 1) (by omega)).imp fun _ h => ⟨h.1, trivial⟩
  have hfollow : ∃ b, Sound P H (specs P) (waiting (Gives P (specs P) q.id L₁ (at_ (i + 1)).store) d (.alg a (pc + 1) L dst :: rest)) b (at_ (i + 1)) := by
    have hr₂ := h₂.runs
    rw [hbeg] at hr₂
    have hpre : (specs (M := M) P).pre q.id L₁ (at_ (i + 1)).store := by
      obtain ⟨_, _, hfrom⟩ : ∃ L₀ σ₀, From P H (specs P) a L₀ σ₀ b₁ pc L (at_ i).store := by
        have := h₁.runs
        rw [hfr] at this
        cases this with
        | alg _ hfrom _ => exact ⟨_, _, hfrom⟩
        | part _ hfrom _ _ _ => exact ⟨_, _, hfrom⟩
      exact (s.verified a).calls hfrom hfr hx hbeg
    have hsit := h₂.alone.sits
    rw [hbeg] at hsit
    refine ⟨(at_ (i + 1)).store, ?_, fun r => ?_, h₂.alone, .refl _, fun _ => .refl _⟩
    · rw [hbeg]; exact .alg hq (.start hpre hsit.1) (.known ⟨rfl, rfl, rfl⟩)
    · exact (h₂.waits r).later (s.now h₂) (h₂.asleep r)
  have hlen : (at_ j).frames.length = (Frame.alg a (pc + 1) L dst :: rest).length := by rw [hend]; rfl
  obtain ⟨b₃, h₃⟩ := s.walks (fs := .alg a (pc + 1) L dst :: rest) hr hj (fun k h h' => hon k h h') hlen hfollow (j - 1) (by omega) (by omega)
  obtain ⟨y, hy⟩ := hr (j - 1) (by omega)
  rw [show j - 1 + 1 = j by omega] at hy
  -- control changes hands where the call begins, and where it ends
  have hsettled : Settled (H := H) P at_ (i + 1) := by
    rcases h₁.step s.answers s.plain s.host.spares s.checked.minds s.verified hx with ⟨b', h', _, ⟨hl, _⟩ | e | ⟨hl, _⟩⟩ | ⟨_, ⟨_, _, _, hn, _, hdn⟩, _⟩ | ⟨_, _, _, hn, hlt⟩
    · rw [hfr, hbeg] at hl; simp only [List.length_cons] at hl; omega
    · rw [e] at h'; exact h'
    · rw [hfr, hbeg] at hl; simp only [List.length_cons] at hl; omega
    · obtain rfl := hn; cases hdn
    · obtain rfl := hn; cases hlt
  have hlast_ := hon (j - 1) (by omega) (by omega)
  have hsettled' : Settled (H := H) P at_ j := by
    obtain ⟨b₄, h₄, _⟩ := s.along hr h₀ (j - 1) (by omega)
    rcases h₄.step s.answers s.plain s.host.spares s.checked.minds s.verified hy with ⟨b', h', _, ⟨hl, _⟩ | e | ⟨hl, _, q', pc', L', dst', fs', hq', hf'⟩⟩ | ⟨_, ⟨_, _, _, hn, _, hdn⟩, _⟩ | ⟨_, _, _, hn, hlt⟩
    · rw [hlen] at hl; simp only [List.length_cons] at hl; omega
    · rw [e] at h'; exact h'
    · -- what is a part of another algorithm gives control to no call that waits
      refine False.elim ?_
      have hr₃ := h₃.runs
      rw [hf'] at hr₃ hl
      rw [hlen] at hl
      simp only [List.length_cons] at hl
      cases hr₃ with
      | alg hn _ _ => exact hn hq'
      | part _ _ _ _ below =>
        have := below.long (n := (Frame.alg a (pc + 1) L dst :: rest).length) (by rintro _ _ _ ⟨_, _, rfl⟩; exact Nat.le_refl _)
        simp only [List.length_cons] at hl this; omega
    · obtain rfl := hn; cases hdn
    · obtain rfl := hn; cases hlt
  refine ⟨?_, by omega, hsettled, hsettled'⟩
  rcases h₃.step s.answers s.plain s.host.spares s.checked.minds s.verified hy with ⟨b', h', _⟩ | ⟨v', ⟨Q', d', fs', ⟨rfl, rfl, rfl⟩, hv, hd'⟩, _⟩ | ⟨Q', d', fs', ⟨_, _, rfl⟩, hlt⟩
  · have := h'.runs.long (n := (Frame.alg a (pc + 1) L dst :: rest).length) (by rintro _ _ _ ⟨_, _, rfl⟩; exact Nat.le_refl _)
    rw [hlen] at this; exact absurd this (Nat.lt_irrefl _)
  · rw [hend] at hd'
    injection hd' with hd'
    injection hd' with hd' _
    injection hd' with _ _ hd' _
    rw [setLocal_inj hd hd'] at hv; exact hv
  · rw [hlen] at hlt; exact absurd hlt (Nat.lt_irrefl _)

/-- What a call of an internal method gives when the object's method is the algorithm `g`: an error at a limit, or what is known of `g`. It is performed in a store that has what was there and what its
arguments made. -/
theorem Setting.called_method {m : Name} {g : AlgId} {q : Proc} {o : Ref} {c₀ : M.Store} (hr : IsRun P H at_ last) (h₀ : Sound P H (specs P) nobody c₀ (at_ 0)) (hj : j ≤ last)
    (hc : Call P at_ (.internalMethod m) (.obj o :: vs) v i j) (hm : ∀ (E : Env M) σ, E.prog = P → M.field σ o m = M.field (at_ i).store o m → internalMethodOf E σ o m = .alg g) (hg : g ∈ writing ++ keeping)
    (hq : Es2026.def? g = some (.proc q)) (hp : q.params.all (· == .required) = true) (hl : (.obj o :: vs : List (Value M)).length = q.params.length) (ho : IsObject (at_ i).store o) :
    IsLimit v ∨ Grows (at_ i).store (at_ (i + 1)).store ∧ says P g (.obj o :: vs) (at_ (i + 1)).store v (at_ j).store ∧ i + 1 < j ∧ Settled P at_ (i + 1) ∧ Settled P at_ j := by
  have hq' := s.has.def? hg hq
  obtain ⟨E, σ₁, hE, hgr, h⟩ := s.called hr h₀ hj hc nofun
  have hm₁ := hm E σ₁ hE (Properties.kept_field hgr.keeps ho.there m)
  -- what the call finds
  have found {t : Target M} (ht : resolve E σ₁ (.internalMethod m) (.obj o :: vs) = .ok t) : t = ⟨g, .obj o :: vs, false⟩ := by
    change (match internalMethodOf E σ₁ o m with
      | .alg a => ofItsObject m ⟨a, .obj o :: vs, false⟩
      | .closure a caps => notOfItsObject ⟨a, caps ++ Val.obj o :: vs, false⟩
      | _ => .error (.stuck m)) = _ at ht
    rw [hm₁] at ht
    exact (ofItsObject_ok ht).1
  rcases h with ⟨q₁, L₁, ⟨t, ws, ht, rfl, hb⟩, hg₁, hij, hs, hs'⟩ | ⟨t, ht, hd⟩ | hlim
  · obtain rfl := found ht
    rcases hb with ⟨hd, hbi⟩ | ⟨hd, _⟩
    · rw [hq'] at hd; cases hd
      obtain ⟨rfl, hσ⟩ := bind_required hp hl hbi
      have hid := s.checked.ids _ _ hq'
      rw [hid] at hg₁
      rcases hg₁ with ⟨hlim, _⟩ | hpost
      · exact .inl hlim
      · exact .inr ⟨hσ ▸ hgr, hpost.1.1 _ _ hq' hl rfl, hij, hs, hs'⟩
    · rw [hq'] at hd; cases hd
  · obtain rfl := found ht
    rw [hq'] at hd; cases hd
  · exact .inl hlim

end

end EcmaEngine.Invariants
