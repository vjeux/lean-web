import Shaders.Syntax.Parser

/-!
# A parser whose table is right finds every tree

`Shaders.Syntax.Parser` proves that what a table gives is a tree of the grammar, whatever the table says. This is the other direction, for a table that is right (`LRTableValid`, LR(1)): a parser over a list of tokens
(`listDriver`) finds each tree of the grammar, no other one has the same tokens, and `Driver.run`, which asks a scanner for the next token with its stack, goes the same way as long as the scanner gives these tokens
(`ScannerFeeds`). `goesOn` says of a token whether the run comes to a shift of it. Nothing of this is about one grammar; WGSL's table is checked in `Shaders.Wgsl.ParseTable`.
-/

namespace Shaders.Syntax

/-! ## 1. General LR(1) parser completeness, `goesOn`, and determinism -/

mutual
/-- Number of internal (production) nodes in a syntax tree. -/
def nodeCount {T P : Type} : Tree T P → Nat
  | .token _ _ _ => 0
  | .node _ parts => 1 + nodeCountAll parts

/-- Total number of internal nodes across a list of sibling trees. -/
def nodeCountAll {T P : Type} : List (Tree T P) → Nat
  | [] => 0
  | t :: ts => nodeCount t + nodeCountAll ts
end

/-- Number of `Driver.run` steps needed to parse a whole tree (shifts + reduces + accept). -/
def treeSteps {T P : Type} (t : Tree T P) : Nat := t.leaves.length + nodeCount t + 1

/-- Number of `Driver.run` steps needed to parse a list of sibling trees (shifts + reduces). -/
def treeStepsAll {T P : Type} (ts : List (Tree T P)) : Nat :=
  (Tree.leavesOfAll ts).length + nodeCountAll ts

/-- The lookahead token immediately following a prefix of already-remaining tokens. -/
private def nextLookahead {T : Type} : List (T × String × Nat) → Option T → Option T
  | [], endLa => endLa
  | (t, _, _) :: _, _ => some t

private theorem nextLookahead_append {T : Type} (a b : List (T × String × Nat)) (endLa : Option T) :
    nextLookahead (a ++ b) endLa = nextLookahead a (nextLookahead b endLa) := by
  cases a <;> rfl

/-- The first possible token of a symbol sequence followed by lookahead `la`. -/
inductive SymSeqFirst {T N : Type} (isNull : N → Bool) (first : N → T → Prop) :
    List (Symbol T N) → Option T → Option T → Prop where
  | nil (la : Option T) : SymSeqFirst isNull first [] la la
  | tok (t : T) (rest : List (Symbol T N)) (la : Option T) :
      SymSeqFirst isNull first (.token t :: rest) la (some t)
  | nt_first {B : N} {rest : List (Symbol T N)} {la : Option T} {t : T} :
      first B t → SymSeqFirst isNull first (.list B :: rest) la (some t)
  | nt_skip {B : N} {rest : List (Symbol T N)} {la la' : Option T} :
      isNull B = true → SymSeqFirst isNull first rest la la' →
      SymSeqFirst isNull first (.list B :: rest) la la'

/-- Soundness of `SymSeqFirst` with respect to grammar derivations. -/
private theorem symSeqFirst_of_derivesAll {T N P : Type} {g : Grammar T N P}
    {isNull : N → Bool} {first : N → T → Prop}
    (hnull : ∀ B t, Derives g (.list B) t → t.leaves = [] → isNull B = true)
    (hfirst : ∀ B t tok text place rest, Derives g (.list B) t →
      t.leaves = (tok, text, place) :: rest → first B tok)
    {syms : List (Symbol T N)} {ts : List (Tree T P)} (hd : DerivesAll g syms ts) (la : Option T) :
    SymSeqFirst isNull first syms la (nextLookahead (Tree.leavesOfAll ts) la) := by
  induction syms generalizing ts with
  | nil =>
    cases hd
    exact .nil la
  | cons s syms ih =>
    cases hd with
    | @cons _ t _ ts ht hts =>
      simp only [Tree.leavesOfAll, nextLookahead_append]
      cases ht with
      | token tok text place =>
        simp only [Tree.leaves, nextLookahead]
        exact .tok tok syms la
      | node p parts hparts =>
        cases hleaves : (Tree.node p parts).leaves with
        | nil =>
          simp only [nextLookahead]
          exact .nt_skip (hnull _ _ (.node p parts hparts) hleaves) (ih hts)
        | cons hd' tl' =>
          obtain ⟨tok, text, place⟩ := hd'
          simp only [nextLookahead]
          exact .nt_first (hfirst _ _ tok text place tl' (.node p parts hparts) hleaves)

/-- Soundness/completeness certificate for an LR(1) parsing table. -/
structure LRTableValid {T N P : Type} [DecidableEq T] [DecidableEq N]
    (g : Grammar T N P) (start : N)
    (action : Nat → Option T → Action P) (after : Nat → N → Option Nat)
    (isNull : N → Bool) (first : N → T → Prop) where
  items : Nat → P → Nat → Option T → Prop
  isNull_sound : ∀ B t, Derives g (.list B) t → t.leaves = [] → isNull B = true
  first_sound : ∀ B t tok text place rest, Derives g (.list B) t →
    t.leaves = (tok, text, place) :: rest → first B tok
  start_items : ∀ p, g.left p = start → items 0 p 0 none
  accept_ready : ∃ sAcc, after 0 start = some sAcc ∧ action sAcc none = .accept
  closure : ∀ s p k la B q la',
    items s p k la → (g.right p)[k]? = some (.list B) → g.left q = B →
    SymSeqFirst isNull first ((g.right p).drop (k + 1)) la la' → items s q 0 la'
  shift : ∀ s p k la t,
    items s p k la → (g.right p)[k]? = some (.token t) →
    ∃ s', action s (some t) = .shift s' ∧ items s' p (k + 1) la
  goto : ∀ s p k la B,
    items s p k la → (g.right p)[k]? = some (.list B) →
    ∃ s', after s B = some s' ∧ items s' p (k + 1) la
  reduce : ∀ s p k la,
    items s p k la → k = (g.right p).length → action s la = .reduce p

/-- A pure token-list driver for proving parser completeness independently of concrete lexing. -/
def listDriver {T N P : Type} [DecidableEq T] [DecidableEq N]
    (g : Grammar T N P) (start : N)
    (action : Nat → Option T → Action P) (after : Nat → N → Option Nat) :
    Driver T N P (List (T × String × Nat)) Unit where
  grammar := g
  start := start
  action := action
  after := after
  scan _ toks := match toks with
    | [] => .ok (none, [])
    | t :: ts => .ok (some t, ts)
  refused _ _ _ := ()
  broken := ()

/-- Popping symbols pushed in forward order onto `stack` recovers them in order. -/
private theorem take_push_eq {T N P : Type} [DecidableEq T] [DecidableEq N]
    (syms : List (Symbol T N)) (ts : List (Tree T P))
    (stack : Stack T N P) (acc : List (Tree T P)) :
    ∀ (slist : Stack T N P),
      slist.map (·.2.1) = syms.reverse →
      slist.map (·.2.2) = ts.reverse →
      take syms.reverse (slist ++ stack) acc = some (ts ++ acc, stack) := by
  suffices hrev : ∀ (rsyms : List (Symbol T N)) (rts : List (Tree T P)) (slist : Stack T N P)
      (acc : List (Tree T P)),
      slist.map (·.2.1) = rsyms →
      slist.map (·.2.2) = rts →
      take rsyms (slist ++ stack) acc = some (rts.reverse ++ acc, stack) by
    intro slist hs ht
    simpa using hrev syms.reverse ts.reverse slist acc hs ht
  intro rsyms
  induction rsyms with
  | nil =>
    intro rts slist acc hs ht
    cases slist with
    | nil =>
      cases rts with
      | nil => simp [take]
      | cons _ _ => simp at ht
    | cons _ _ => simp at hs
  | cons s rsyms ih =>
    intro rts slist acc hs ht
    cases slist with
    | nil => simp at hs
    | cons entry rest =>
      obtain ⟨st, own, tr⟩ := entry
      cases rts with
      | nil => simp at ht
      | cons tr' rts =>
        simp only [List.map_cons, List.cons.injEq] at hs ht
        obtain ⟨rfl, hrs⟩ := hs
        obtain ⟨rfl, hrt⟩ := ht
        simp only [List.cons_append, take, ite_true, List.reverse_cons, List.append_assoc]
        exact ih rts rest (tr :: acc) hrs hrt

private def streamHead {α : Type} (toks : List α) (endTok : Option α) : Option α :=
  match toks with
  | [] => endTok
  | t :: _ => some t

private def streamTail {α : Type} (toks : List α) (endTok : Option α) (endRest : List α) : List α :=
  match toks with
  | [] => endRest
  | _ :: ts => ts ++ match endTok with | none => endRest | some e => e :: endRest

private theorem streamHead_map {T : Type} {toks : List (T × String × Nat)} {endTok : Option (T × String × Nat)} :
    (streamHead toks endTok).map (·.1) = nextLookahead toks (endTok.map (·.1)) := by
  cases toks <;> rfl

private theorem streamHead_append {T : Type} {a b : List (T × String × Nat)} {endTok : Option (T × String × Nat)} :
    streamHead (a ++ b) endTok = streamHead a (streamHead b endTok) := by
  cases a <;> rfl

private theorem streamTail_append {T : Type} {a b : List (T × String × Nat)} {endTok : Option (T × String × Nat)}
    {endRest : List (T × String × Nat)} :
    streamTail (a ++ b) endTok endRest = streamTail a (streamHead b endTok) (streamTail b endTok endRest) := by
  cases a with
  | nil => rfl
  | cons x xs =>
    cases b with
    | nil => simp [streamTail, streamHead]
    | cons y ys => simp [streamTail, streamHead, List.append_assoc]

/-- CPS transition relation for `listDriver.run`. -/
private def ListReaches {T N P : Type} [DecidableEq T] [DecidableEq N]
    (g : Grammar T N P) (start : N)
    (action : Nat → Option T → Action P) (after : Nat → N → Option Nat)
    (steps : Nat) (stack : Stack T N P) (next : Option (T × String × Nat)) (rest : List (T × String × Nat))
    (stack' : Stack T N P) (next' : Option (T × String × Nat)) (rest' : List (T × String × Nat)) : Prop :=
  ∀ remFuel result,
    (listDriver g start action after).run remFuel stack' next' rest' = .ok result →
    (listDriver g start action after).run (steps + remFuel) stack next rest = .ok result

private theorem ListReaches.refl {T N P : Type} [DecidableEq T] [DecidableEq N]
    {g : Grammar T N P} {start : N}
    {action : Nat → Option T → Action P} {after : Nat → N → Option Nat}
    {stack : Stack T N P} {next : Option (T × String × Nat)} {rest : List (T × String × Nat)} :
    ListReaches g start action after 0 stack next rest stack next rest := by
  intro remFuel result h
  simpa using h

private theorem ListReaches.trans {T N P : Type} [DecidableEq T] [DecidableEq N]
    {g : Grammar T N P} {start : N}
    {action : Nat → Option T → Action P} {after : Nat → N → Option Nat}
    {n m : Nat}
    {s1 s2 s3 : Stack T N P} {nx1 nx2 nx3 : Option (T × String × Nat)}
    {r1 r2 r3 : List (T × String × Nat)}
    (h1 : ListReaches g start action after n s1 nx1 r1 s2 nx2 r2)
    (h2 : ListReaches g start action after m s2 nx2 r2 s3 nx3 r3) :
    ListReaches g start action after (n + m) s1 nx1 r1 s3 nx3 r3 := by
  intro remFuel result h
  have := h1 (m + remFuel) result (h2 remFuel result h)
  rw [Nat.add_assoc]
  exact this

/-- Single shift step for `listDriver.run`. -/
private theorem listReaches_shift {T N P : Type} [DecidableEq T] [DecidableEq N]
    {g : Grammar T N P} {start : N}
    {action : Nat → Option T → Action P} {after : Nat → N → Option Nat}
    {s' : Nat} {tok : T} {text : String} {place : Nat}
    {stack : Stack T N P} {endTok : Option (T × String × Nat)} {endRest : List (T × String × Nat)}
    (hsh : action (top stack) (some tok) = .shift s')
    (hend : endTok = none → endRest = []) :
    ListReaches g start action after 1
      stack (streamHead [(tok, text, place)] endTok) (streamTail [(tok, text, place)] endTok endRest)
      ((s', .token tok, .token tok text place) :: stack) endTok endRest := by
  intro remFuel result hrun
  rw [Nat.add_comm 1 remFuel]
  unfold Driver.run
  simp only [listDriver, streamHead, streamTail, Option.map_some, hsh, bind, Except.bind]
  cases endTok with
  | none =>
    have hr := hend rfl
    subst hr
    exact hrun
  | some e =>
    exact hrun

/-- Helper for `DerivesAll` case inside `lr_derives_complete`. -/
private theorem lr_derivesAll_step {T N P : Type} [DecidableEq T] [DecidableEq N]
    {g : Grammar T N P} {start : N}
    {action : Nat → Option T → Action P} {after : Nat → N → Option Nat}
    {isNull : N → Bool} {first : N → T → Prop}
    (V : LRTableValid g start action after isNull first)
    {n : Nat}
    (hsingle : ∀ {sym : Symbol T N} {t : Tree T P}, Derives g sym t → nodeCount t ≤ n →
      ∀ {stack : Stack T N P} {p : P} {k : Nat} {la : Option T}
        {endTok : Option (T × String × Nat)} {endRest : List (T × String × Nat)},
        V.items (top stack) p k la →
        (g.right p)[k]? = some sym →
        SymSeqFirst isNull first ((g.right p).drop (k + 1)) la (endTok.map (·.1)) →
        (endTok = none → endRest = []) →
        ∃ s',
          (match sym with
           | .token tok => action (top stack) (some tok) = .shift s'
           | .list B => after (top stack) B = some s') ∧
          V.items s' p (k + 1) la ∧
          ListReaches g start action after (t.leaves.length + nodeCount t)
            stack (streamHead t.leaves endTok) (streamTail t.leaves endTok endRest)
            ((s', sym, t) :: stack) endTok endRest)
    {syms : List (Symbol T N)} {ts : List (Tree T P)} (hd : DerivesAll g syms ts)
    (hsz : nodeCountAll ts ≤ n)
    {stack : Stack T N P} {p : P} {k : Nat} {la : Option T}
    {endTok : Option (T × String × Nat)} {endRest : List (T × String × Nat)}
    (hit : V.items (top stack) p k la)
    (hdrop : (g.right p).drop k = syms)
    (hend : endTok.map (·.1) = la)
    (hendNil : endTok = none → endRest = []) :
    ∃ pref,
      pref.map (·.2.1) = syms.reverse ∧
      pref.map (·.2.2) = ts.reverse ∧
      V.items (top (pref ++ stack)) p (k + syms.length) la ∧
      ListReaches g start action after (treeStepsAll ts)
        stack (streamHead (Tree.leavesOfAll ts) endTok) (streamTail (Tree.leavesOfAll ts) endTok endRest)
        (pref ++ stack) endTok endRest := by
  induction syms generalizing ts stack k with
  | nil =>
    cases hd
    refine ⟨[], rfl, rfl, by simpa using hit, ?_⟩
    simp only [treeStepsAll, Tree.leavesOfAll, nodeCountAll, List.length_nil, Nat.add_zero,
      streamHead, streamTail, List.nil_append]
    exact ListReaches.refl
  | cons s syms ih =>
    cases hd with
    | @cons _ t _ ts ht hts =>
      simp only [nodeCountAll] at hsz
      have hsym : (g.right p)[k]? = some s := by
        have := congrArg List.head? hdrop
        rw [List.head?_drop] at this
        simpa using this
      have hdrop' : (g.right p).drop (k + 1) = syms := by
        have := congrArg List.tail hdrop
        rw [List.tail_drop] at this
        simpa using this
      have hmid_first : SymSeqFirst isNull first ((g.right p).drop (k + 1)) la
          ((streamHead (Tree.leavesOfAll ts) endTok).map (·.1)) := by
        rw [hdrop', streamHead_map, hend]
        exact symSeqFirst_of_derivesAll V.isNull_sound V.first_sound hts la
      have hmid_nil : streamHead (Tree.leavesOfAll ts) endTok = none →
          streamTail (Tree.leavesOfAll ts) endTok endRest = [] := by
        cases hts_l : Tree.leavesOfAll ts with
        | nil => intro h; simp [streamHead, streamTail] at h ⊢; exact hendNil h
        | cons _ _ => intro h; simp [streamHead] at h
      obtain ⟨s1, _, hit1, hreach1⟩ := hsingle ht (by omega) hit hsym hmid_first hmid_nil
      obtain ⟨pref, hps, hpt, hit2, hreach2⟩ :=
        ih hts (by omega) (stack := (s1, s, t) :: stack) (k := k + 1) hit1 hdrop'
      refine ⟨pref ++ [(s1, s, t)], ?_, ?_, ?_, ?_⟩
      · simp [hps]
      · simp [hpt]
      · simpa [List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hit2
      · have htot : treeStepsAll (t :: ts) = (t.leaves.length + nodeCount t) + treeStepsAll ts := by
          simp [treeStepsAll, Tree.leavesOfAll, nodeCountAll]; omega
        rw [htot]
        simp only [Tree.leavesOfAll, streamHead_append, streamTail_append]
        simpa [List.append_assoc] using hreach1.trans hreach2

/-- Core completeness theorem for any valid LR(1) table. -/
private theorem lr_derives_complete {T N P : Type} [DecidableEq T] [DecidableEq N]
    {g : Grammar T N P} {start : N}
    {action : Nat → Option T → Action P} {after : Nat → N → Option Nat}
    {isNull : N → Bool} {first : N → T → Prop}
    (V : LRTableValid g start action after isNull first) :
    ∀ {n : Nat} {sym : Symbol T N} {t : Tree T P}, Derives g sym t → nodeCount t ≤ n →
      ∀ {stack : Stack T N P} {p : P} {k : Nat} {la : Option T}
        {endTok : Option (T × String × Nat)} {endRest : List (T × String × Nat)},
        V.items (top stack) p k la →
        (g.right p)[k]? = some sym →
        SymSeqFirst isNull first ((g.right p).drop (k + 1)) la (endTok.map (·.1)) →
        (endTok = none → endRest = []) →
        ∃ s',
          (match sym with
           | .token tok => action (top stack) (some tok) = .shift s'
           | .list B => after (top stack) B = some s') ∧
          V.items s' p (k + 1) la ∧
          ListReaches g start action after (t.leaves.length + nodeCount t)
            stack (streamHead t.leaves endTok) (streamTail t.leaves endTok endRest)
            ((s', sym, t) :: stack) endTok endRest := by
  intro n
  induction n with
  | zero =>
    intro sym t hd hsz stack p k la endTok endRest hit hsym hfirst hendNil
    cases hd with
    | token tok text place =>
      obtain ⟨s', hsh, hit'⟩ := V.shift (top stack) p k la tok hit hsym
      exact ⟨s', hsh, hit', listReaches_shift hsh hendNil⟩
    | node q parts hparts => simp [nodeCount] at hsz
  | succ n ih =>
    intro sym t hd hsz stack p k la endTok endRest hit hsym hfirst hendNil
    cases hd with
    | token tok text place =>
      obtain ⟨s', hsh, hit'⟩ := V.shift (top stack) p k la tok hit hsym
      exact ⟨s', hsh, hit', listReaches_shift hsh hendNil⟩
    | node q parts hparts =>
      simp only [nodeCount] at hsz
      have hq0 : V.items (top stack) q 0 (endTok.map (·.1)) :=
        V.closure (top stack) p k la (g.left q) q (endTok.map (·.1)) hit hsym rfl hfirst
      obtain ⟨pref, hps, hpt, htop, hreach1⟩ :=
        lr_derivesAll_step V (fun hd hle => ih hd hle) hparts (by omega) hq0 (by simp) rfl hendNil
      have hred : action (top (pref ++ stack)) (endTok.map (·.1)) = .reduce q :=
        V.reduce _ q (0 + (g.right q).length) (endTok.map (·.1)) htop (by omega)
      obtain ⟨s', hgoto, hit'⟩ := V.goto (top stack) p k la (g.left q) hit hsym
      have htake : take (g.right q).reverse (pref ++ stack) [] = some (parts, stack) := by
        simpa using take_push_eq (g.right q) parts stack [] pref hps hpt
      have hstep2 : ListReaches g start action after 1
          (pref ++ stack) endTok endRest
          ((s', .list (g.left q), .node q parts) :: stack) endTok endRest := by
        intro remFuel result hrun
        rw [Nat.add_comm 1 remFuel]
        unfold Driver.run
        simp only [listDriver, hred, htake, hgoto]
        exact hrun
      refine ⟨s', hgoto, hit', ?_⟩
      have htot : (Tree.node q parts).leaves.length + nodeCount (Tree.node q parts) =
          treeStepsAll parts + 1 := by
        simp [Tree.leaves, nodeCount, treeStepsAll]; omega
      rw [htot]
      exact hreach1.trans hstep2

/-- Top-level completeness of `listDriver.parse` for any valid LR(1) table. -/
theorem listDriver_parse_complete {T N P : Type} [DecidableEq T] [DecidableEq N]
    {g : Grammar T N P} {start : N}
    {action : Nat → Option T → Action P} {after : Nat → N → Option Nat}
    {isNull : N → Bool} {first : N → T → Prop}
    (V : LRTableValid g start action after isNull first)
    {tree : Tree T P} (hderives : Derives g (.list start) tree) :
    (listDriver g start action after).parse (treeSteps tree) tree.leaves = .ok tree := by
  have hrun : (listDriver g start action after).run (treeSteps tree) []
      (streamHead tree.leaves none) (streamTail tree.leaves none []) = .ok tree := by
    cases hderives with
    | node q parts hparts =>
      have hq0 : V.items (top ([] : Stack T N P)) q 0 none := V.start_items q rfl
      obtain ⟨pref, hps, hpt, htop, hreach1⟩ :=
        lr_derivesAll_step V (fun hd hle => lr_derives_complete V hd hle) hparts
          (Nat.le_refl _) hq0 (by simp) (endTok := none) rfl (fun _ => rfl)
      have hred : action (top (pref ++ [])) none = .reduce q :=
        V.reduce _ q (0 + (g.right q).length) none htop (by omega)
      have htake : take (g.right q).reverse (pref ++ []) [] = some (parts, []) := by
        simpa using take_push_eq (g.right q) parts [] [] pref hps hpt
      obtain ⟨sAcc, hgoto, hacc⟩ := V.accept_ready
      have hsteps : treeSteps (Tree.node q parts) = treeStepsAll parts + 2 := by
        simp [treeSteps, treeStepsAll, Tree.leaves, nodeCount]; omega
      rw [hsteps]
      apply hreach1 2 (Tree.node q parts)
      show (listDriver g (g.left q) action after).run 2 (pref ++ []) none [] = .ok (Tree.node q parts)
      unfold Driver.run
      change (match action (top (pref ++ [])) none, (none : Option (T × String × Nat)) with
        | .shift to, some (t, text, place) => do
          let (next, rest) ← (listDriver g (g.left q) action after).scan ((to, .token t, .token t text place) :: (pref ++ [])) []
          (listDriver g (g.left q) action after).run 1 ((to, .token t, .token t text place) :: (pref ++ [])) next rest
        | .reduce p, next => match take (g.right p).reverse (pref ++ []) [] with
          | some (parts, stack) => match after (top stack) (g.left p) with
            | some to => (listDriver g (g.left q) action after).run 1 ((to, .list (g.left p), .node p parts) :: stack) next []
            | none => .error ()
          | none => .error ()
        | .accept, none => match (pref ++ []) with
          | [(_, s, tree)] => if s = Symbol.list (g.left q) then .ok tree else .error ()
          | _ => .error ()
        | _, _ => .error ()) = .ok (Tree.node q parts)
      rw [hred]
      dsimp only
      rw [htake]
      dsimp only [top]
      rw [hgoto]
      dsimp only
      unfold Driver.run
      dsimp only [listDriver, top, Option.map_none]
      rw [hacc]
      simp
  cases hl : tree.leaves with
  | nil =>
    rw [hl] at hrun
    simpa [Driver.parse, listDriver, bind, Except.bind, streamHead, streamTail] using hrun
  | cons hd tl =>
    rw [hl] at hrun
    simpa [Driver.parse, listDriver, bind, Except.bind, streamHead, streamTail] using hrun

/-- Fuel monotonicity of `Driver.run`. -/
private theorem Driver.run_fuel_mono {T N P σ ε : Type} [DecidableEq T] [DecidableEq N]
    (d : Driver T N P σ ε) {fuel extra : Nat}
    {stack : Stack T N P} {next : Option (T × String × Nat)} {rest : σ} {tree : Tree T P}
    (h : d.run fuel stack next rest = .ok tree) :
    d.run (fuel + extra) stack next rest = .ok tree := by
  induction fuel generalizing stack next rest with
  | zero => simp [Driver.run] at h
  | succ fuel ih =>
    have heq : fuel + 1 + extra = (fuel + extra) + 1 := by omega
    rw [heq]
    unfold Driver.run at h ⊢
    split at h
    · simp only [bind, Except.bind] at h ⊢
      split at h
      · cases h
      · exact ih h
    · split at h
      · split at h
        · exact ih h
        · cases h
      · cases h
    · exact h
    · cases h

/-- Fuel monotonicity of `Driver.parse`. -/
theorem Driver.parse_fuel_mono {T N P σ ε : Type} [DecidableEq T] [DecidableEq N]
    (d : Driver T N P σ ε) {fuel fuel' : Nat}
    {text : σ} {tree : Tree T P} (h : d.parse fuel text = .ok tree) (hle : fuel ≤ fuel') :
    d.parse fuel' text = .ok tree := by
  simp only [Driver.parse, bind, Except.bind] at h ⊢
  split at h
  · cases h
  · have := Driver.run_fuel_mono d (extra := fuel' - fuel) h
    rwa [Nat.add_sub_cancel' hle] at this

/-- When `next = none`, `Driver.run` never invokes `d.scan`, so `listDriver.run` matches any `d`. -/
private theorem driver_run_none_of_listRun {T N P σ ε : Type} [DecidableEq T] [DecidableEq N]
    (d : Driver T N P σ ε) {fuel : Nat} {stack : Stack T N P} {rest : σ} {tree : Tree T P}
    (h : (listDriver d.grammar d.start d.action d.after).run fuel stack none [] = .ok tree) :
    d.run fuel stack none rest = .ok tree := by
  induction fuel generalizing stack with
  | zero => simp [Driver.run] at h
  | succ fuel ih =>
    unfold Driver.run at h ⊢
    simp only [listDriver, Option.map_none] at h ⊢
    cases hact : d.action (top stack) none with
    | shift _ => simp [hact] at h
    | reduce p =>
      simp only [hact] at h ⊢
      cases ht : take (d.grammar.right p).reverse stack [] with
      | none => simp [ht] at h
      | some v =>
        simp only [ht] at h ⊢
        cases ha : d.after (top v.2) (d.grammar.left p) with
        | none => simp [ha] at h
        | some to => simp only [ha] at h ⊢; exact ih h
    | accept =>
      simp only [hact] at h ⊢
      cases stack with
      | nil => simp at h
      | cons e es =>
        cases es with
        | cons _ _ => simp at h
        | nil =>
          simp only at h ⊢
          by_cases heq : e.2.1 = Symbol.list d.start
          · simp [heq] at h ⊢; exact h
          · simp [heq] at h
    | refuse => simp [hact] at h

/-- Determinism of `listDriver.run` across different fuel bounds. -/
theorem listRun_det {T N P : Type} [DecidableEq T] [DecidableEq N]
    {g : Grammar T N P} {start : N}
    {action : Nat → Option T → Action P} {after : Nat → N → Option Nat}
    {f₁ f₂ : Nat} {stack : Stack T N P} {next : Option (T × String × Nat)}
    {rest : List (T × String × Nat)} {t₁ t₂ : Tree T P}
    (h₁ : (listDriver g start action after).run f₁ stack next rest = .ok t₁)
    (h₂ : (listDriver g start action after).run f₂ stack next rest = .ok t₂) :
    t₁ = t₂ := by
  let d := listDriver g start action after
  change d.run f₁ stack next rest = .ok t₁ at h₁
  change d.run f₂ stack next rest = .ok t₂ at h₂
  induction f₁ generalizing f₂ stack next rest with
  | zero => simp [Driver.run] at h₁
  | succ f₁ ih =>
    cases f₂ with
    | zero => simp [Driver.run] at h₂
    | succ f₂ =>
      unfold Driver.run at h₁ h₂
      cases hact : d.action (top stack) (next.map (·.1)) with
      | shift to =>
        cases next with
        | none => rw [hact] at h₁; cases h₁
        | some u =>
          obtain ⟨tok, text, place⟩ := u
          rw [hact] at h₁ h₂
          cases rest with
          | nil => exact ih h₁ h₂
          | cons r rs => exact ih h₁ h₂
      | reduce p =>
        simp only [hact] at h₁ h₂
        cases ht : take (d.grammar.right p).reverse stack [] with
        | none => simp only [ht] at h₁; cases h₁
        | some v =>
          simp only [ht] at h₁ h₂
          cases ha : d.after (top v.2) (d.grammar.left p) with
          | none => simp only [ha] at h₁; cases h₁
          | some to => simp only [ha] at h₁ h₂; exact ih h₁ h₂
      | accept =>
        cases next with
        | some _ => rw [hact] at h₁; cases h₁
        | none =>
          rw [hact] at h₁ h₂
          cases stack with
          | nil => cases h₁
          | cons e es =>
            cases es with
            | cons _ _ => cases h₁
            | nil =>
              by_cases heq : e.2.1 = Symbol.list d.start
              · simp [heq] at h₁ h₂; exact h₁.symm.trans h₂
              · simp [heq] at h₁
      | refuse => rw [hact] at h₁; cases h₁

theorem goesOn_fuel_mono {T N P : Type} [DecidableEq T] [DecidableEq N]
    {action : Nat → Option T → Action P} {after : Nat → N → Option Nat} {g : Grammar T N P}
    {t : T} {f extra : Nat} {made : List Nat} {st : Stack T N P}
    (h : goesOn action after g t f made st = true) :
    goesOn action after g t (f + extra) made st = true := by
  induction f generalizing made st with
  | zero => simp [goesOn] at h
  | succ f ih =>
    have heq : f + 1 + extra = (f + extra) + 1 := by omega
    rw [heq]
    unfold goesOn at h ⊢
    cases hact : action (made.head?.getD (top st)) (some t) with
    | shift to => rfl
    | reduce p =>
      simp only [hact] at h ⊢
      cases ha : after ((made.drop (g.right p).length).head?.getD
          (top (st.drop ((g.right p).length - made.length)))) (g.left p) with
      | none => rw [ha] at h; cases h
      | some to => rw [ha] at h; exact ih h
    | accept => simp [hact] at h
    | refuse => simp [hact] at h

/-- One deterministic LALR(1) token step: perform zero or more `reduce` actions followed by one
`shift` action for lookahead token `(t, text, place)`. Because `action`, `take`, and `after` are
functions, at most one `stack'` satisfies `ShiftStep` for any `(stack, tok)`. -/
inductive ShiftStep {T N P : Type} [DecidableEq T] [DecidableEq N]
    (g : Grammar T N P) (action : Nat → Option T → Action P) (after : Nat → N → Option Nat) :
    Stack T N P → T × String × Nat → Stack T N P → Prop where
  | shift {stack : Stack T N P} {t : T} {text : String} {place to : Nat} :
      action (top stack) (some t) = .shift to →
      ShiftStep g action after stack (t, text, place) ((to, .token t, .token t text place) :: stack)
  | reduce {stack st stack' : Stack T N P} {tok : T × String × Nat} {p : P}
      {parts : List (Tree T P)} {to : Nat} :
      action (top stack) (some tok.1) = .reduce p →
      take (g.right p).reverse stack [] = some (parts, st) →
      after (top st) (g.left p) = some to →
      ShiftStep g action after ((to, .list (g.left p), .node p parts) :: st) tok stack' →
      ShiftStep g action after stack tok stack'

private theorem ShiftStep.det {T N P : Type} [DecidableEq T] [DecidableEq N]
    {g : Grammar T N P} {action : Nat → Option T → Action P} {after : Nat → N → Option Nat}
    {stack s₁ s₂ : Stack T N P} {tok : T × String × Nat}
    (h₁ : ShiftStep g action after stack tok s₁)
    (h₂ : ShiftStep g action after stack tok s₂) : s₁ = s₂ := by
  induction h₁ with
  | shift hsh =>
    cases h₂ with
    | shift hsh' => rw [hsh] at hsh'; cases hsh'; rfl
    | reduce hred => rw [hsh] at hred; cases hred
  | reduce hred htake hgoto _ ih =>
    cases h₂ with
    | shift hsh => rw [hred] at hsh; cases hsh
    | reduce hred' htake' hgoto' hnext' =>
      rw [hred] at hred'; cases hred'
      rw [htake] at htake'; cases htake'
      rw [hgoto] at hgoto'; cases hgoto'
      exact ih hnext'

/-- Recursive predicate stating that a concrete scanner `d.scan` yields `tokens` from `rest`
starting at the actual parser stack `stack`, advancing `stack` deterministically across
reductions and the shift of each token. -/
def ScannerFeeds {T N P σ ε : Type} [DecidableEq T] [DecidableEq N]
    (d : Driver T N P σ ε) :
    Stack T N P → List (T × String × Nat) → σ → Prop
  | stack, [], rest => ∃ rest', d.scan stack rest = .ok (none, rest')
  | stack, t :: ts, rest => ∃ rest' stack',
      d.scan stack rest = .ok (some t, rest') ∧
      ShiftStep d.grammar d.action d.after stack t stack' ∧
      ScannerFeeds d stack' ts rest'

/-- Simulation: `listDriver.run` accepting + `ScannerFeeds` implies `d.run` returns the exact same tree. -/
private theorem Driver.run_shift {T N P σ ε : Type} [DecidableEq T] [DecidableEq N]
    (d : Driver T N P σ ε) {f : Nat} {stack : Stack T N P} {t : T} {text : String} {place : Nat}
    {rest : σ} {to : Nat} (hact : d.action (top stack) (some t) = .shift to) :
    d.run (f + 1) stack (some (t, text, place)) rest =
      (do
        let (nx, rs) ← d.scan ((to, .token t, .token t text place) :: stack) rest
        d.run f ((to, .token t, .token t text place) :: stack) nx rs) := by
  rw [Driver.run]
  dsimp only [Option.map]
  rw [hact]

private theorem Driver.run_reduce {T N P σ ε : Type} [DecidableEq T] [DecidableEq N]
    (d : Driver T N P σ ε) {f : Nat} {stack : Stack T N P} {next : Option (T × String × Nat)}
    {rest : σ} {p : P} (hact : d.action (top stack) (next.map (·.1)) = .reduce p) :
    d.run (f + 1) stack next rest =
      match take (d.grammar.right p).reverse stack [] with
      | some (parts, st) => match d.after (top st) (d.grammar.left p) with
        | some to => d.run f ((to, .list (d.grammar.left p), .node p parts) :: st) next rest
        | none => .error d.broken
      | none => .error d.broken := by
  simp only [Driver.run, hact]
  cases take (d.grammar.right p).reverse stack [] <;> rfl

private theorem Driver.run_accept_none {T N P σ ε : Type} [DecidableEq T] [DecidableEq N]
    (d : Driver T N P σ ε) {f : Nat} {stack : Stack T N P} {rest : σ}
    (hact : d.action (top stack) none = .accept) :
    d.run (f + 1) stack none rest =
      match stack with
      | [(_, s, tr)] => if s = Symbol.list d.start then .ok tr else .error d.broken
      | _ => .error d.broken := by
  simp only [Driver.run, Option.map, hact]
  cases stack with
  | nil => rfl
  | cons e es => cases es <;> rfl

private theorem Driver.run_accept_some {T N P σ ε : Type} [DecidableEq T] [DecidableEq N]
    (d : Driver T N P σ ε) {f : Nat} {stack : Stack T N P} {u : T × String × Nat} {rest : σ}
    (hact : d.action (top stack) (some u.1) = .accept) :
    d.run (f + 1) stack (some u) rest = .error (d.refused (top stack) rest (some u)) := by
  simp only [Driver.run, Option.map, hact]

private theorem Driver.run_shift_none {T N P σ ε : Type} [DecidableEq T] [DecidableEq N]
    (d : Driver T N P σ ε) {f : Nat} {stack : Stack T N P} {rest : σ} {to : Nat}
    (hact : d.action (top stack) none = .shift to) :
    d.run (f + 1) stack none rest = .error (d.refused (top stack) rest none) := by
  simp only [Driver.run, Option.map, hact]

private theorem Driver.run_refuse {T N P σ ε : Type} [DecidableEq T] [DecidableEq N]
    (d : Driver T N P σ ε) {f : Nat} {stack : Stack T N P} {next : Option (T × String × Nat)} {rest : σ}
    (hact : d.action (top stack) (next.map (·.1)) = .refuse) :
    d.run (f + 1) stack next rest = .error (d.refused (top stack) rest next) := by
  cases next <;> simp only [Option.map] at hact <;> simp only [Driver.run, Option.map, hact]

/-- Simulation: `listDriver.run` accepting with lookahead `u` and `ShiftStep`/`ScannerFeeds`
implies `d.run` returns the exact same tree. -/
private theorem driver_run_of_listRun {T N P σ ε : Type} [DecidableEq T] [DecidableEq N]
    (d : Driver T N P σ ε) {fuel : Nat}
    {stack target : Stack T N P} {u : T × String × Nat}
    {tokens : List (T × String × Nat)} {rest : σ} {tree : Tree T P}
    (hlist : (listDriver d.grammar d.start d.action d.after).run fuel stack (some u) tokens = .ok tree)
    (hstep : ShiftStep d.grammar d.action d.after stack u target)
    (hfeed : ScannerFeeds d target tokens rest) :
    d.run fuel stack (some u) rest = .ok tree := by
  induction fuel generalizing stack target u tokens rest with
  | zero => simp [Driver.run] at hlist
  | succ fuel ih =>
    let ld := listDriver d.grammar d.start d.action d.after
    cases hact : d.action (top stack) (some u.1) with
    | shift to =>
      obtain ⟨t, text, place⟩ := u
      have htgt : target = (to, .token t, .token t text place) :: stack := by
        cases hstep with
        | shift hsh => rw [hact] at hsh; cases hsh; rfl
        | reduce hred => rw [hact] at hred; cases hred
      subst htgt
      have hl' : (do
          let (nx, rs) ← ld.scan ((to, .token t, .token t text place) :: stack) tokens
          ld.run fuel ((to, .token t, .token t text place) :: stack) nx rs) = .ok tree :=
        (Driver.run_shift ld hact).symm.trans hlist
      rw [Driver.run_shift d hact]
      cases tokens with
      | nil =>
        simp only [ld, listDriver, bind, Except.bind] at hl'
        obtain ⟨rest', hscan⟩ := hfeed
        simp only [bind, Except.bind, hscan]
        exact driver_run_none_of_listRun d hl'
      | cons v vs =>
        simp only [ld, listDriver, bind, Except.bind] at hl'
        obtain ⟨rest', target', hscan, hstep', hfeed'⟩ := hfeed
        simp only [bind, Except.bind, hscan]
        exact ih hl' hstep' hfeed'
    | reduce p =>
      rw [Driver.run_reduce ld (by exact hact)] at hlist
      rw [Driver.run_reduce d hact]
      dsimp only [ld, listDriver] at hlist
      cases ht : take (d.grammar.right p).reverse stack [] with
      | none => rw [ht] at hlist; cases hlist
      | some v =>
        obtain ⟨parts, st⟩ := v
        rw [ht] at hlist
        dsimp only at hlist ⊢
        cases ha : d.after (top st) (d.grammar.left p) with
        | none => rw [ha] at hlist; cases hlist
        | some to =>
          rw [ha] at hlist
          have hstep' : ShiftStep d.grammar d.action d.after
              ((to, .list (d.grammar.left p), .node p parts) :: st) u target := by
            cases hstep with
            | shift hsh => rw [hact] at hsh; cases hsh
            | reduce hred htake hgoto hnext =>
              rw [hact] at hred; cases hred
              rw [ht] at htake; cases htake
              rw [ha] at hgoto; cases hgoto
              exact hnext
          exact ih hlist hstep' hfeed
    | accept => rw [Driver.run_accept_some ld (by exact hact)] at hlist; cases hlist
    | refuse => rw [Driver.run_refuse ld (by exact hact)] at hlist; cases hlist

/-- Simulation at the `Driver.parse` level. -/
theorem driver_parse_of_listParse {T N P σ ε : Type} [DecidableEq T] [DecidableEq N]
    (d : Driver T N P σ ε) {fuel : Nat}
    {tokens : List (T × String × Nat)} {text : σ} {tree : Tree T P}
    (hlist : (listDriver d.grammar d.start d.action d.after).parse fuel tokens = .ok tree)
    (hfeed : ScannerFeeds d [] tokens text) :
    d.parse fuel text = .ok tree := by
  simp only [Driver.parse, bind, Except.bind] at hlist ⊢
  cases tokens with
  | nil =>
    simp only [listDriver] at hlist
    obtain ⟨rest', hscan⟩ := hfeed
    rw [hscan]
    exact driver_run_none_of_listRun d hlist
  | cons u us =>
    simp only [listDriver] at hlist
    obtain ⟨rest', target, hscan, hstep, hfeed'⟩ := hfeed
    rw [hscan]
    exact driver_run_of_listRun d hlist hstep hfeed'

/-- For `listDriver`, `next = none` ignores the trailing token list completely. -/
private theorem listRun_none_irrel {T N P : Type} [DecidableEq T] [DecidableEq N]
    {g : Grammar T N P} {start : N}
    {action : Nat → Option T → Action P} {after : Nat → N → Option Nat}
    {f : Nat} {stack : Stack T N P} {r₁ r₂ : List (T × String × Nat)} {tree : Tree T P}
    (h : (listDriver g start action after).run f stack none r₁ = .ok tree) :
    (listDriver g start action after).run f stack none r₂ = .ok tree := by
  induction f generalizing stack with
  | zero => simp [Driver.run] at h
  | succ f ih =>
    let ld := listDriver g start action after
    cases hact : ld.action (top stack) none with
    | shift to => rw [Driver.run_shift_none ld hact] at h; cases h
    | reduce p =>
      rw [Driver.run_reduce ld (by exact hact)] at h ⊢
      cases ht : take (ld.grammar.right p).reverse stack [] with
      | none => rw [ht] at h; cases h
      | some v =>
        obtain ⟨parts, st⟩ := v
        rw [ht] at h
        dsimp only at h ⊢
        cases ha : ld.after (top st) (ld.grammar.left p) with
        | none => rw [ha] at h; cases h
        | some to => rw [ha] at h; exact ih h
    | accept => rw [Driver.run_accept_none ld hact] at h ⊢; exact h
    | refuse => rw [Driver.run_refuse ld (by exact hact)] at h; cases h

/-- Every run of `d.parse` induces a run of `listDriver.parse` on `tree.leaves` (used for uniqueness). -/
theorem listParse_of_driver_parse {T N P σ ε : Type} [DecidableEq T] [DecidableEq N]
    (d : Driver T N P σ ε) {fuel : Nat} {text : σ} {tree : Tree T P}
    (h : d.parse fuel text = .ok tree) :
    (listDriver d.grammar d.start d.action d.after).parse fuel tree.leaves = .ok tree := by
  let ld := listDriver d.grammar d.start d.action d.after
  have go : ∀ (f : Nat) (stack : Stack T N P) (next : Option (T × String × Nat)) (rest : σ),
      d.run f stack next rest = .ok tree →
      ∃ tokens, ld.run f stack next tokens = .ok tree ∧
        tree.leaves = leavesOf stack ++ match next with | none => [] | some u => u :: tokens := by
    intro f
    induction f with
    | zero => intro _ _ _ h; simp [Driver.run] at h
    | succ f ih =>
      intro stack next rest h
      cases hact : d.action (top stack) (next.map (·.1)) with
      | shift to =>
        cases next with
        | none => rw [Driver.run_shift_none d hact] at h; cases h
        | some u =>
          obtain ⟨t, text, place⟩ := u
          rw [Driver.run_shift d hact] at h
          cases hsc : d.scan ((to, .token t, .token t text place) :: stack) rest with
          | error _ => simp only [bind, Except.bind, hsc] at h; cases h
          | ok res =>
            simp only [bind, Except.bind, hsc] at h
            obtain ⟨tokens, hlist, hleaves⟩ := ih _ res.1 res.2 h
            refine ⟨(match res.1 with | none => [] | some v => v :: tokens), ?_, ?_⟩
            · rw [Driver.run_shift ld (by exact hact)]
              cases hres1 : res.1 with
              | none =>
                rw [hres1] at hlist
                simp only [ld, listDriver, bind, Except.bind]
                exact listRun_none_irrel hlist
              | some v =>
                rw [hres1] at hlist
                simp only [ld, listDriver, bind, Except.bind]
                exact hlist
            · rw [hleaves, leavesOf_cons]
              simp [Tree.leaves, List.append_assoc]
      | reduce p =>
        rw [Driver.run_reduce d hact] at h
        cases ht : take (d.grammar.right p).reverse stack [] with
        | none => rw [ht] at h; cases h
        | some v =>
          obtain ⟨parts, st⟩ := v
          rw [ht] at h
          cases ha : d.after (top st) (d.grammar.left p) with
          | none => simp only [ha] at h; cases h
          | some to =>
            simp only [ha] at h
            obtain ⟨tokens, hlist, hleaves⟩ := ih _ _ _ h
            refine ⟨tokens, ?_, ?_⟩
            · rw [Driver.run_reduce ld (by exact hact)]
              have ht' : take (ld.grammar.right p).reverse stack [] = some (parts, st) := ht
              have ha' : ld.after (top st) (ld.grammar.left p) = some to := ha
              rw [ht']
              dsimp only
              rw [ha']
              exact hlist
            · have := take_leaves ht
              simp only [Tree.leavesOfAll, List.append_nil] at this
              rw [hleaves, leavesOf_cons, this, Tree.leaves]
      | accept =>
        cases next with
        | some u => rw [Driver.run_accept_some d hact] at h; cases h
        | none =>
          rw [Driver.run_accept_none d hact] at h
          refine ⟨[], ?_, ?_⟩
          · rw [Driver.run_accept_none ld (by exact hact)]
            cases stack with
            | nil => cases h
            | cons e es =>
              cases es with
              | cons _ _ => cases h
              | nil =>
                by_cases heq : e.2.1 = Symbol.list d.start
                · simp only [ld, listDriver, heq, ite_true] at h ⊢
                  exact congrArg Except.ok (Except.ok.inj h)
                · simp only [heq, ite_false] at h; cases h
          · cases stack with
            | nil => cases h
            | cons e es =>
              cases es with
              | cons _ _ => cases h
              | nil =>
                by_cases heq : e.2.1 = Symbol.list d.start
                · simp [heq] at h; cases h; simp [leavesOf, Tree.leavesOfAll]
                · simp [heq] at h
      | refuse => rw [Driver.run_refuse d hact] at h; cases h
  simp only [Driver.parse, bind, Except.bind] at h ⊢
  cases hsc : d.scan [] text with
  | error _ => rw [hsc] at h; cases h
  | ok res =>
    rw [hsc] at h
    obtain ⟨tokens, hlist, hleaves⟩ := go fuel [] res.1 res.2 h
    rw [hleaves]
    simp only [leavesOf, List.reverse_nil, List.map_nil, Tree.leavesOfAll, List.nil_append]
    cases hres1 : res.1 with
    | none =>
      rw [hres1] at hlist
      simp only [listDriver]
      exact listRun_none_irrel hlist
    | some v =>
      rw [hres1] at hlist
      simp only [listDriver]
      exact hlist

end Shaders.Syntax
