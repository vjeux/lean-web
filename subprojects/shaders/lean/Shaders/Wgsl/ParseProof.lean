import Shaders.Wgsl.Parse

/-!
# Completeness of the WGSL parser

Spec 067 FR1 / FR16 (`TODO theorem Shaders.Wgsl.parse_complete`).

This file proves:
1. General LALR(1)/LR(1) completeness and determinism for `Shaders.Syntax.Driver` via a
   zero-trust pure-token-stream reference parser (`listDriver`), plus the exact correspondence
   between `listDriver.run` reaching a shift and `Shaders.Syntax.goesOn` returning `true`.
2. Pure-kernel verification of all 524 states of `Shaders.Wgsl.Gen.states` against
   `Shaders.Wgsl.grammar` using 111-bit `Nat` lookahead masks stored in a balanced binary tree
   (no `native_decide`, no `sorry`, no `partial`, no `unsafe`, no `axiom`, no `maxHeartbeats`).
3. Linear derivation-tree size and fuel bounds for `Shaders.Wgsl.grammar`: every derivation tree
   of `translation_unit` executes at most `101 * leaves + 18 ≤ (chars.length + 1) * 1024` steps,
   discharging the concrete fuel bound in `treeOf`.
4. `removeComments_standard_ok`: under `Profile.standard`, comment removal never fails.
5. `Shaders.Wgsl.parse_complete` (plus `parse_complete_standard` and `parse_unique`): if a source
   text has no null code point, comment removal yields `chars`, `tree` derives `translation_unit`
   without disallowed `__` identifiers, and the scanner selects `tree.leaves` under maximal munch,
   template-list marks, non-reserved identifiers, and stack-relative `nextToken` along the
   deterministic LALR(1) stack (`ShiftStep`), then `Shaders.Wgsl.parse source profile = .ok tree`.
6. `Shaders.Wgsl.parse_complete_contextual_keyword`: concrete end-to-end instantiation of
   `parse_complete` on `fn f() { let size = 1; }`, where the contextual keyword `size` is used as
   an identifier (and behind `@` in state 100 lexes as `.size` rather than `.ident_pattern_token`).
-/

namespace Shaders.Wgsl

open Shaders.Syntax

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
private def listDriver {T N P : Type} [DecidableEq T] [DecidableEq N]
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
private theorem listDriver_parse_complete {T N P : Type} [DecidableEq T] [DecidableEq N]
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
private theorem Driver.parse_fuel_mono {T N P σ ε : Type} [DecidableEq T] [DecidableEq N]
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
private theorem listRun_det {T N P : Type} [DecidableEq T] [DecidableEq N]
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

private theorem goesOn_fuel_mono {T N P : Type} [DecidableEq T] [DecidableEq N]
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
private def ScannerFeeds {T N P σ ε : Type} [DecidableEq T] [DecidableEq N]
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
private theorem driver_parse_of_listParse {T N P σ ε : Type} [DecidableEq T] [DecidableEq N]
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
private theorem listParse_of_driver_parse {T N P σ ε : Type} [DecidableEq T] [DecidableEq N]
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

/-! ## 2. WGSL grammar metadata, comment removal, and table bridge lemmas -/

private def eofBit : Nat := 110

private def optTokenIdx : Option Token → Nat
  | none => eofBit
  | some t => t.ctorIdx

private theorem Token.ctorIdx_lt (t : Token) : t.ctorIdx < Token.all.length := by
  cases t <;> decide

private theorem Token.all_getElem_ctorIdx (t : Token) : Token.all[t.ctorIdx]? = some t := by
  cases t <;> rfl

private theorem Token.ctorIdx_inj {t u : Token} (h : t.ctorIdx = u.ctorIdx) : t = u := by
  have ht := Token.all_getElem_ctorIdx t
  have hu := Token.all_getElem_ctorIdx u
  rw [h] at ht
  rw [ht] at hu
  exact Option.some.inj hu

private def okPat : Pattern → Bool
  | .word s => match s.toList with | [] => false | _ :: _ => true
  | .like e => !e.canEnd

private theorem Token.pattern_not_empty (t : Token) : ¬ t.pattern.Matches [] := by
  have pat_check : Token.all.all (fun t => okPat t.pattern) = Bool.true := rfl
  have mem_all : ∀ t : Token, t ∈ Token.all := fun t => List.mem_of_getElem? (Token.all_getElem_ctorIdx t)
  have hcheck : okPat t.pattern = Bool.true := (List.all_eq_true.1 pat_check) t (mem_all t)
  have aux : ∀ p : Pattern, okPat p = Bool.true → ¬ p.Matches [] := by
    intro p hc h
    cases p with
    | word s =>
      simp only [Pattern.Matches] at h
      simp [okPat, h] at hc
    | like e =>
      have he := (Expression.canEnd_iff e).2 h
      simp [okPat, he] at hc
  exact aux t.pattern hcheck

/-- Under `Profile.standard`, comment removal never fails. -/
theorem removeComments_standard_ok (text : List Char) :
    ∃ chars, removeComments .standard text = .ok chars := by
  suffices h : ∀ (passed : Bool) (done rest : List Char),
      ∃ out, withoutComments .standard passed done rest = .ok out from h false [] text
  intro passed done rest
  fun_induction withoutComments .standard passed done rest <;>
    first
    | exact ⟨_, rfl⟩
    | assumption
    | (rename_i h; cases h)

/-- `Array.foldl` with `setIfInBounds` leaves untouched indices unchanged. -/
private theorem foldl_setIfInBounds_miss {α β : Type} (xs : List β) (arr : Array α)
    (f : β → Nat) (g : β → α) (i : Nat) (hmiss : ∀ x ∈ xs, f x ≠ i) :
    (xs.foldl (fun a x => a.setIfInBounds (f x) (g x)) arr)[i]? = arr[i]? := by
  induction xs generalizing arr with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih _ (fun y hy => hmiss y (.tail _ hy))]
    rw [Array.getElem?_setIfInBounds]
    simp [hmiss x (.head _)]

/-- `Array.foldl` with `setIfInBounds` writes `g x` when `f x = i` uniquely. -/
private theorem foldl_setIfInBounds_hit {α β : Type} (xs : List β) (arr : Array α)
    (f : β → Nat) (g : β → α) (i : Nat) (v : α) (hlt : i < arr.size)
    (hhit : ∃ x ∈ xs, f x = i ∧ g x = v)
    (huniq : ∀ y ∈ xs, f y = i → g y = v) :
    (xs.foldl (fun a x => a.setIfInBounds (f x) (g x)) arr)[i]? = some v := by
  induction xs generalizing arr with
  | nil => obtain ⟨_, hm, _⟩ := hhit; cases hm
  | cons x xs ih =>
    simp only [List.foldl_cons]
    by_cases htail : ∃ y ∈ xs, f y = i
    · obtain ⟨y, hy, hfy⟩ := htail
      exact ih _ (by simpa [Array.size_setIfInBounds] using hlt)
        ⟨y, hy, hfy, huniq y (.tail _ hy) hfy⟩
        (fun z hz => huniq z (.tail _ hz))
    · rw [foldl_setIfInBounds_miss _ _ _ _ _ (fun y hy hfy => htail ⟨y, hy, hfy⟩)]
      obtain ⟨y, hy, hfy, hgy⟩ := hhit
      cases hy with
      | tail _ hy => exact absurd ⟨y, hy, hfy⟩ htail
      | head =>
        rw [Array.getElem?_setIfInBounds]
        simp [hfy, hgy, hlt]

private theorem actionOf_eq_row {s : Nat} {st : State Token Nonterminal Production}
    (hs : Gen.states[s]? = some st) (la : Option Token) :
    actionOf s la = (actions.row st)[optTokenIdx la]?.getD .refuse := by
  unfold actionOf actions
  simp only [List.getElem?_toArray, List.getElem?_map, hs, Option.map_some, Option.bind_some]
  have hcnt : actions.count = eofBit := rfl
  rw [hcnt]
  cases la <;> simp [optTokenIdx]

private theorem afterOf_eq_lookup {s : Nat} {st : State Token Nonterminal Production}
    (hs : Gen.states[s]? = some st) (nt : Nonterminal) :
    afterOf s nt = st.after.lookup nt := by
  unfold afterOf afters
  simp [List.getElem?_toArray, List.getElem?_map, hs]

/-! ## 3. Bitmask helpers and balanced-tree LALR(1) certificate -/

private def maskSub (a b : Nat) : Bool := (a &&& b) == a

private theorem testBit_of_maskSub {a b i : Nat} (h : maskSub a b = true) (ha : a.testBit i = true) :
    b.testBit i = true := by
  simp only [maskSub, beq_iff_eq] at h
  have := congrArg (fun n => n.testBit i) h
  simp only [Nat.testBit_and, ha, Bool.true_and] at this
  exact this

private theorem testBit_or_left {a b i : Nat} (ha : a.testBit i = true) :
    (a ||| b).testBit i = true := by
  simp [Nat.testBit_or, ha]

private theorem testBit_or_right {a b i : Nat} (hb : b.testBit i = true) :
    (a ||| b).testBit i = true := by
  simp [Nat.testBit_or, hb]

private theorem testBit_shiftLeft_self (i : Nat) : (1 <<< i).testBit i = true := by
  simp [Nat.testBit_shiftLeft]

private theorem testBit_and_eq_zero_of_testBit {a b i : Nat}
    (h : (a &&& b) == 0) (ha : a.testBit i = true) : b.testBit i = false := by
  simp only [beq_iff_eq] at h
  have := congrArg (fun n => n.testBit i) h
  simp only [Nat.testBit_and, ha, Bool.true_and, Nat.zero_testBit] at this
  exact this

private theorem testBit_shiftLeft_eq {i j : Nat} (h : (1 <<< i).testBit j = true) : j = i := by
  rw [Nat.testBit_shiftLeft] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  cases hk : j - i with
  | zero => omega
  | succ k =>
    rw [hk, Nat.testBit_succ] at h
    simp at h

/-- Balanced binary tree indexed by least-significant bits (depth 10 holds states 0..523). -/
private inductive BTree (α : Type) where
  | empty
  | leaf (val : α)
  | node (left right : BTree α)

private def BTree.get {α : Type} : BTree α → Nat → Option α
  | .empty, _ => none
  | .leaf v, _ => some v
  | .node l r, i => if i % 2 = 0 then l.get (i / 2) else r.get (i / 2)


-- Masks
private def lm0 : Nat := 0x1000000007fffcb0000000002
private def lm1 : Nat := 0x7fffca0000000003
private def lm2 : Nat := 0x80000000000000040000000
private def lm3 : Nat := 0x1
private def lm4 : Nat := 0x1080000007fffcf0142000003
private def lm5 : Nat := 0x108000000181f4f0142000003
private def lm6 : Nat := 0xc0e50000000006040008000
private def lm7 : Nat := 0x80000000000000000008000
private def lm8 : Nat := 0x1000000000000010000000000
private def lm9 : Nat := 0x80000007fffca0040000002
private def lm10 : Nat := 0x1000000001800010000000000
private def lm11 : Nat := 0x1000000007fffc90000000000
private def lm12 : Nat := 0x10000000000
private def lm13 : Nat := 0xbfe50008000c0b8c0008001
private def lm14 : Nat := 0x800000000000
private def lm15 : Nat := 0x800000000000000
private def lm16 : Nat := 0x1000000000000000
private def lm17 : Nat := 0x2000000000000000
private def lm18 : Nat := 0x4000000000000000
private def lm19 : Nat := 0x1800000000000001
private def lm20 : Nat := 0x7fffc80000000001
private def lm21 : Nat := 0xf8800000fffc
private def lm22 : Nat := 0x7fffcb0000000003
private def lm23 : Nat := 0x1000000007fffca0002000002
private def lm24 : Nat := 0x1080000001fe0070142000003
private def lm25 : Nat := 0x1080000001fe74f0142000003
private def lm26 : Nat := 0x1080000007fffca0140000002
private def lm27 : Nat := 0x1080000007fffcd0142000001
private def lm28 : Nat := 0x80e50000000000040000000
private def lm29 : Nat := 0xbbe50008000c0b8c0008001
private def lm30 : Nat := 0xc0000000000006000000000
private def lm31 : Nat := 0x108000000181f4d0142000001
private def lm32 : Nat := 0x40000e0000000000007220000001
private def lm33 : Nat := 0x1000000001fe0010000000000
private def lm34 : Nat := 0x1080000001800050142000001
private def lm35 : Nat := 0x10000000001
private def lm36 : Nat := 0x80000001800000040000000
private def lm37 : Nat := 0x80000007fffc80040000000
private def lm38 : Nat := 0x1fe0000000000001
private def lm39 : Nat := 0x7fffcb0000000002
private def lm40 : Nat := 0x7fffce0000000002
private def lm41 : Nat := 0x1080000000000000140000000
private def lm42 : Nat := 0x1080000000000870142000003
private def lm43 : Nat := 0x1080000000fff4f0142000003
private def lm44 : Nat := 0x10800000017ff4f0142000003
private def lm45 : Nat := 0x1080000002000070142000003
private def lm46 : Nat := 0x1080000004000070142000003
private def lm47 : Nat := 0x1000000001fe4090000000000
private def lm48 : Nat := 0x1000000001fe7490000000000
private def lm49 : Nat := 0x1000000007fffcb8001000002
private def lm50 : Nat := 0x108000fff7fffcd0542000001
private def lm51 : Nat := 0x180000000000080000000
private def lm52 : Nat := 0x1000000000000000000000001
private def lm53 : Nat := 0x1000000000000000002000000
private def lm54 : Nat := 0x8000
private def lm55 : Nat := 0x80000000
private def lm56 : Nat := 0x1080000001fe0050142000001
private def lm57 : Nat := 0x1080000001fe74d0142000001
private def lm58 : Nat := 0x40000e000000000000723c000001
private def lm59 : Nat := 0xfff0000020400000002
private def lm60 : Nat := 0x108000fff7fffcf0542000003
private def lm61 : Nat := 0x400000001
private def lm62 : Nat := 0x80000000000000000000000
private def lm63 : Nat := 0x8000000000
private def lm64 : Nat := 0x1fe4080000000001
private def lm65 : Nat := 0x1fe7480000000001
private def lm66 : Nat := 0x7fffca8001000003
private def lm67 : Nat := 0x1000000000000000000000000
private def lm68 : Nat := 0xfff0000010400000000
private def lm69 : Nat := 0x1080000000000050142000001
private def lm70 : Nat := 0xfff0000030400000002
private def lm71 : Nat := 0xfff0000000400000000
private def lm72 : Nat := 0xbfe70008000c0b8c0008001
private def lm73 : Nat := 0x1000000000000000080000000
private def lm74 : Nat := 0x1800010000000001
private def lm75 : Nat := 0x7fffc90000000001
private def lm76 : Nat := 0x1000000001800000002000000
private def lm77 : Nat := 0x1000000007fffc80002000000
private def lm78 : Nat := 0x1080000001800000140000000
private def lm79 : Nat := 0x1080000007fffc80140000000
private def lm80 : Nat := 0x1000000007fffcb8000000002
private def lm81 : Nat := 0x80000001fe0000040000000
private def lm82 : Nat := 0x10800000018040d0142000001
private def lm83 : Nat := 0x10800000018074d0142000001
private def lm84 : Nat := 0x108000000181f4f8143000003
private def lm85 : Nat := 0xfff0000028401000002
private def lm86 : Nat := 0x1080000007fffcf8143000003
private def lm87 : Nat := 0x7fffca8000000003
private def lm88 : Nat := 0x80000001fe4080040000000
private def lm89 : Nat := 0x80000001fe7480040000000
private def lm90 : Nat := 0x80000007fffca8041000002
private def lm91 : Nat := 0x2000000
private def lm92 : Nat := 0x100000000
private def lm93 : Nat := 0x400000000
private def lm94 : Nat := 0x40000000000
private def lm95 : Nat := 0x1800010000000000
private def lm96 : Nat := 0x1800040000000000
private def lm97 : Nat := 0x7fffc90000000000
private def lm98 : Nat := 0x7fffcc0000000000
private def lm99 : Nat := 0x80000000000000140000000
private def lm100 : Nat := 0x1080000000000850142000001
private def lm101 : Nat := 0x1080000000800050142000001
private def lm102 : Nat := 0x1080000000fff4d0142000001
private def lm103 : Nat := 0x1080000001000050142000001
private def lm104 : Nat := 0x10800000017ff4d0142000001
private def lm105 : Nat := 0x1080000002000050142000001
private def lm106 : Nat := 0x1080000004000050142000001
private def lm107 : Nat := 0x500000000
private def lm108 : Nat := 0x1fe0010000000001
private def lm109 : Nat := 0xc0e50000000006040008001
private def lm110 : Nat := 0x1000000001fe0000002000000
private def lm111 : Nat := 0x108000000181f4f8142000003
private def lm112 : Nat := 0x1080000001fe0000140000000
private def lm113 : Nat := 0x30000000002
private def lm114 : Nat := 0x1080000007fffcf8142000003
private def lm115 : Nat := 0x1080000007fffcf85c2000003
private def lm116 : Nat := 0x500000001
private def lm117 : Nat := 0x1fe4090000000001
private def lm118 : Nat := 0x1fe7490000000001
private def lm119 : Nat := 0x7fffcb8001000003
private def lm120 : Nat := 0x8000c08000008000
private def lm121 : Nat := 0xfff0000020400000003
private def lm122 : Nat := 0xfff0000038401000002
private def lm123 : Nat := 0x20000000000000000000
private def lm124 : Nat := 0x80000007fffca8040000002
private def lm125 : Nat := 0x1000000001fe4080002000000
private def lm126 : Nat := 0x1000000001fe7480002000000
private def lm127 : Nat := 0x1000000007fffca8003000002
private def lm128 : Nat := 0x1080000001fe0078143000003
private def lm129 : Nat := 0x1080000001fe4080140000000
private def lm130 : Nat := 0x1080000001fe40d0142000001
private def lm131 : Nat := 0x1080000001fe7480140000000
private def lm132 : Nat := 0x1080000001fe74f8143000003
private def lm133 : Nat := 0x1080000007fffca8141000002
private def lm134 : Nat := 0x1080000007fffcf85c2008003
private def lm135 : Nat := 0x40000ffff0008000c0fae0008001
private def lm136 : Nat := 0x40000000
private def lm137 : Nat := 0xc08000008000
private def lm138 : Nat := 0x1fe0010000000000
private def lm139 : Nat := 0x1fe0040000000000
private def lm140 : Nat := 0x1000000000000000000000
private def lm141 : Nat := 0x20000000000000000000000
private def lm142 : Nat := 0x1000000000000010000000002
private def lm143 : Nat := 0x1080000000fe0050142000001
private def lm144 : Nat := 0x10800000017e0050142000001
private def lm145 : Nat := 0x10c0e5fff7fffcf6542008003
private def lm146 : Nat := 0x4000000000000000000000000000

private def isNullable : Nonterminal → Bool
  | .abbreviation_1 => true
  | .abbreviation_10 => true
  | .abbreviation_11 => true
  | .abbreviation_12 => true
  | .abbreviation_13 => true
  | .abbreviation_14 => true
  | .abbreviation_15 => true
  | .abbreviation_17 => true
  | .abbreviation_18 => true
  | .abbreviation_2 => true
  | .abbreviation_20 => true
  | .abbreviation_21 => true
  | .abbreviation_22 => true
  | .abbreviation_23 => true
  | .abbreviation_24 => true
  | .abbreviation_25 => true
  | .abbreviation_26 => true
  | .abbreviation_27 => true
  | .abbreviation_28 => true
  | .abbreviation_29 => true
  | .abbreviation_3 => true
  | .abbreviation_30 => true
  | .abbreviation_4 => true
  | .abbreviation_5 => true
  | .abbreviation_6 => true
  | .abbreviation_7 => true
  | .abbreviation_8 => true
  | .abbreviation_9 => true
  | .translation_unit => true
  | _ => false

private def nullMax : Nonterminal → Nat
  | .abbreviation_1 => 1
  | .abbreviation_10 => 1
  | .abbreviation_11 => 1
  | .abbreviation_12 => 1
  | .abbreviation_13 => 1
  | .abbreviation_14 => 1
  | .abbreviation_15 => 1
  | .abbreviation_17 => 1
  | .abbreviation_18 => 1
  | .abbreviation_2 => 1
  | .abbreviation_20 => 1
  | .abbreviation_21 => 1
  | .abbreviation_22 => 1
  | .abbreviation_23 => 1
  | .abbreviation_24 => 1
  | .abbreviation_25 => 1
  | .abbreviation_26 => 1
  | .abbreviation_27 => 1
  | .abbreviation_28 => 1
  | .abbreviation_29 => 1
  | .abbreviation_3 => 1
  | .abbreviation_30 => 1
  | .abbreviation_4 => 1
  | .abbreviation_5 => 1
  | .abbreviation_6 => 1
  | .abbreviation_7 => 1
  | .abbreviation_8 => 1
  | .abbreviation_9 => 1
  | .translation_unit => 3
  | _ => 0

private def ntCost : Nonterminal → Nat
  | .translation_unit => 6
  | .global_decl => 1
  | .diagnostic_rule_name => 3
  | .literal => 3
  | .bool_literal => 1
  | .int_literal => 2
  | .decimal_int_literal => 1
  | .hex_int_literal => 1
  | .float_literal => 2
  | .decimal_float_literal => 1
  | .hex_float_literal => 1
  | .ident => 2
  | .member_ident => 2
  | .ident_pattern_token => 1
  | .builtin_value_name => 2
  | .diagnostic_name_token => 2
  | .severity_control_name => 2
  | .enable_extension_name => 2
  | .language_extension_name => 2
  | .interpolate_sampling_name => 2
  | .swizzle_name => 1
  | .template_arg_comma_list => 17
  | .template_arg_expression => 14
  | .global_directive => 1
  | .enable_extension_list => 5
  | .language_extension_list => 5
  | .type_specifier => 5
  | .template_elaborated_ident => 4
  | .variable_or_value_statement => 1
  | .optionally_typed_ident => 4
  | .global_variable_decl => 3
  | .primary_expression => 5
  | .call_expression => 1
  | .expression_comma_list => 16
  | .unary_expression => 8
  | .singular_expression => 7
  | .lhs_expression => 5
  | .core_lhs_expression => 3
  | .multiplicative_expression => 9
  | .multiplicative_operator => 1
  | .additive_expression => 10
  | .additive_operator => 1
  | .shift_expression => 11
  | .relational_expression => 12
  | .short_circuit_and_expression => 13
  | .short_circuit_or_expression => 13
  | .binary_or_expression => 9
  | .binary_and_expression => 9
  | .binary_xor_expression => 9
  | .expression => 13
  | .compound_assignment_operator => 1
  | .if_statement => 4
  | .switch_clause => 1
  | .case_selectors => 17
  | .case_selector => 14
  | .for_init => 2
  | .for_update => 2
  | .break_statement => 1
  | .continue_statement => 1
  | .return_statement => 2
  | .func_call_statement => 1
  | .statement => 5
  | .variable_updating_statement => 1
  | .assert_statement => 1
  | .param_list => 3
  | .«attribute» => 1
  | .depth_mode_name => 2
  | .interpolate_type_name => 2
  | .abbreviation_1 => 3
  | .abbreviation_2 => 4
  | .abbreviation_3 => 2
  | .abbreviation_4 => 1
  | .abbreviation_5 => 2
  | .abbreviation_6 => 2
  | .abbreviation_7 => 2
  | .abbreviation_8 => 3
  | .abbreviation_9 => 1
  | .abbreviation_10 => 1
  | .abbreviation_11 => 1
  | .abbreviation_12 => 17
  | .abbreviation_13 => 2
  | .abbreviation_14 => 1
  | .abbreviation_15 => 7
  | .abbreviation_16 => 2
  | .abbreviation_17 => 2
  | .abbreviation_18 => 1
  | .abbreviation_19 => 2
  | .abbreviation_20 => 1
  | .abbreviation_21 => 2
  | .abbreviation_22 => 1
  | .abbreviation_23 => 3
  | .abbreviation_24 => 14
  | .abbreviation_25 => 3
  | .abbreviation_26 => 1
  | .abbreviation_27 => 4
  | .abbreviation_28 => 1
  | .abbreviation_29 => 2
  | .abbreviation_30 => 1
  | .abbreviation_31 => 2
  | _ => 0

private def firstMask : Nonterminal → Nat
  | .translation_unit => 0xe000000000000723c000001
  | .global_decl => 0xc0000000000007220000000
  | .diagnostic_rule_name => lm54
  | .literal => 0x7ffc
  | .bool_literal => 0xc
  | .int_literal => 0x70
  | .decimal_int_literal => 0x30
  | .hex_int_literal => 0x40
  | .float_literal => 0x7f80
  | .decimal_float_literal => 0xf80
  | .hex_float_literal => 0x7000
  | .ident => lm54
  | .member_ident => lm54
  | .ident_pattern_token => lm54
  | .builtin_value_name => lm54
  | .diagnostic_name_token => lm54
  | .severity_control_name => lm54
  | .enable_extension_name => lm54
  | .language_extension_name => lm54
  | .interpolate_sampling_name => lm54
  | .swizzle_name => 0xff0000
  | .template_list => 0x1000000
  | .template_arg_comma_list => lm21
  | .template_arg_expression => lm21
  | .global_directive => 0x1c000000
  | .enable_directive => 0x4000000
  | .enable_extension_list => lm54
  | .requires_directive => 0x8000000
  | .language_extension_list => lm54
  | .diagnostic_directive => 0x10000000
  | .struct_decl => 0x20000000
  | .struct_body_decl => lm136
  | .struct_member => lm7
  | .type_alias_decl => 0x200000000
  | .type_specifier => lm54
  | .template_elaborated_ident => lm54
  | .variable_or_value_statement => 0x3800000000
  | .variable_decl => 0x2000000000
  | .optionally_typed_ident => lm54
  | .global_variable_decl => 0x80000000000002000000000
  | .global_value_decl => 0x80000000000005000000000
  | .primary_expression => 0x800000fffc
  | .call_expression => lm54
  | .call_phrase => lm54
  | .paren_expression => lm63
  | .argument_expression_list => lm63
  | .expression_comma_list => lm21
  | .component_or_swizzle_specifier => 0x20000000002
  | .unary_expression => lm21
  | .singular_expression => 0x800000fffc
  | .lhs_expression => lm137
  | .core_lhs_expression => 0x8000008000
  | .multiplicative_expression => lm21
  | .multiplicative_operator => 0x3400000000000
  | .additive_expression => lm21
  | .additive_operator => 0x4080000000000
  | .shift_expression => lm21
  | .relational_expression => lm21
  | .short_circuit_and_expression => lm21
  | .short_circuit_or_expression => lm21
  | .binary_or_expression => lm21
  | .binary_and_expression => lm21
  | .binary_xor_expression => lm21
  | .bitwise_expression => lm21
  | .expression => lm21
  | .compound_statement => lm2
  | .assignment_statement => lm120
  | .compound_assignment_operator => 0x3ff0000000000000000
  | .increment_statement => lm137
  | .decrement_statement => lm137
  | .if_statement => 0x80010000000000000000000
  | .if_clause => 0x10000000000000000000
  | .else_if_clause => lm123
  | .else_clause => lm123
  | .switch_statement => 0x80040000000000000000000
  | .switch_body => lm2
  | .switch_clause => 0x180000000000000000000
  | .case_clause => 0x80000000000000000000
  | .default_alone_clause => 0x100000000000000000000
  | .case_selectors => 0x100000000f8800000fffc
  | .case_selector => 0x100000000f8800000fffc
  | .loop_statement => 0x80200000000000000000000
  | .for_statement => 0x80400000000000000000000
  | .for_header => 0x8000c0b800008001
  | .for_init => 0x8000c0b800008000
  | .for_update => lm120
  | .while_statement => 0x80800000000000000000000
  | .break_statement => lm140
  | .break_if_statement => lm140
  | .continue_statement => 0x2000000000000000000000
  | .continuing_statement => 0x4000000000000000000000
  | .continuing_compound_statement => lm2
  | .return_statement => 0x8000000000000000000000
  | .func_call_statement => lm54
  | .statement => 0xbbe50008000c0b840008001
  | .variable_updating_statement => lm120
  | .global_assert => lm141
  | .const_assert => lm141
  | .assert_statement => lm141
  | .function_decl => 0xc0000000000000000000000
  | .function_header => 0x40000000000000000000000
  | .param_list => lm7
  | .param => lm7
  | .«attribute» => lm62
  | .align_attr => lm62
  | .binding_attr => lm62
  | .blend_src_attr => lm62
  | .builtin_attr => lm62
  | .depth_mode_name => lm54
  | .const_attr => lm62
  | .diagnostic_attr => lm62
  | .diagnostic_control => lm63
  | .group_attr => lm62
  | .id_attr => lm62
  | .interpolate_attr => lm62
  | .interpolate_type_name => lm54
  | .invariant_attr => lm62
  | .location_attr => lm62
  | .must_use_attr => lm62
  | .size_attr => lm62
  | .subgroup_size_attr => lm62
  | .workgroup_size_attr => lm62
  | .vertex_attr => lm62
  | .fragment_attr => lm62
  | .compute_attr => lm62
  | .abbreviation_1 => 0x1c000000
  | .abbreviation_2 => 0xe0000000000007220000001
  | .abbreviation_3 => lm67
  | .abbreviation_4 => lm67
  | .abbreviation_5 => lm67
  | .abbreviation_6 => lm67
  | .abbreviation_7 => lm67
  | .abbreviation_8 => lm62
  | .abbreviation_9 => 0x1000000
  | .abbreviation_10 => lm92
  | .abbreviation_11 => lm93
  | .abbreviation_12 => lm21
  | .abbreviation_13 => lm67
  | .abbreviation_14 => 0x20000000002
  | .abbreviation_15 => 0xbbe50008000c0b840008001
  | .abbreviation_16 => 0x3ff0000000400000000
  | .abbreviation_17 => lm123
  | .abbreviation_18 => lm123
  | .abbreviation_19 => 0x180000000000000000000
  | .abbreviation_20 => lm92
  | .abbreviation_21 => lm67
  | .abbreviation_22 => 0x4000000000000000000000
  | .abbreviation_23 => 0x8000c0b800008000
  | .abbreviation_24 => lm21
  | .abbreviation_25 => lm120
  | .abbreviation_26 => lm140
  | .abbreviation_27 => lm7
  | .abbreviation_28 => 0x2000000000000000000000000000
  | .abbreviation_29 => lm67
  | .abbreviation_30 => lm63
  | .abbreviation_31 => 0xe0000000000007220000001
  | .abbreviation_32 => lm67
  | .abbreviation_33 => lm67
  | .abbreviation_34 => lm67
  | .abbreviation_35 => lm67
  | .abbreviation_36 => lm92
  | .abbreviation_37 => lm93
  | .abbreviation_38 => lm67
  | .abbreviation_39 => lm67
  | .abbreviation_40 => 0x2000000000000000000000000000
  | .abbreviation_41 => lm67

private def prodsOf : Nonterminal → List Production
  | .translation_unit => [.translation_unit]
  | .global_decl => [.global_decl_1, .global_decl_2, .global_decl_3, .global_decl_4, .global_decl_5]
  | .diagnostic_rule_name => [.diagnostic_rule_name_1, .diagnostic_rule_name_2]
  | .literal => [.literal_1, .literal_2, .literal_3]
  | .bool_literal => [.bool_literal_1, .bool_literal_2]
  | .int_literal => [.int_literal_1, .int_literal_2]
  | .decimal_int_literal => [.decimal_int_literal_1, .decimal_int_literal_2]
  | .hex_int_literal => [.hex_int_literal]
  | .float_literal => [.float_literal_1, .float_literal_2]
  | .decimal_float_literal => [.decimal_float_literal_1, .decimal_float_literal_2, .decimal_float_literal_3, .decimal_float_literal_4, .decimal_float_literal_5]
  | .hex_float_literal => [.hex_float_literal_1, .hex_float_literal_2, .hex_float_literal_3]
  | .ident => [.ident]
  | .member_ident => [.member_ident]
  | .ident_pattern_token => [.ident_pattern_token]
  | .builtin_value_name => [.builtin_value_name]
  | .diagnostic_name_token => [.diagnostic_name_token]
  | .severity_control_name => [.severity_control_name]
  | .enable_extension_name => [.enable_extension_name]
  | .language_extension_name => [.language_extension_name]
  | .interpolate_sampling_name => [.interpolate_sampling_name]
  | .swizzle_name => [.swizzle_name_1, .swizzle_name_2, .swizzle_name_3, .swizzle_name_4, .swizzle_name_5, .swizzle_name_6, .swizzle_name_7, .swizzle_name_8]
  | .template_list => [.template_list]
  | .template_arg_comma_list => [.template_arg_comma_list]
  | .template_arg_expression => [.template_arg_expression]
  | .global_directive => [.global_directive_1, .global_directive_2, .global_directive_3]
  | .enable_directive => [.enable_directive]
  | .enable_extension_list => [.enable_extension_list]
  | .requires_directive => [.requires_directive]
  | .language_extension_list => [.language_extension_list]
  | .diagnostic_directive => [.diagnostic_directive]
  | .struct_decl => [.struct_decl]
  | .struct_body_decl => [.struct_body_decl]
  | .struct_member => [.struct_member]
  | .type_alias_decl => [.type_alias_decl]
  | .type_specifier => [.type_specifier]
  | .template_elaborated_ident => [.template_elaborated_ident]
  | .variable_or_value_statement => [.variable_or_value_statement_1, .variable_or_value_statement_2, .variable_or_value_statement_3, .variable_or_value_statement_4]
  | .variable_decl => [.variable_decl]
  | .optionally_typed_ident => [.optionally_typed_ident]
  | .global_variable_decl => [.global_variable_decl]
  | .global_value_decl => [.global_value_decl_1, .global_value_decl_2]
  | .primary_expression => [.primary_expression_1, .primary_expression_2, .primary_expression_3, .primary_expression_4]
  | .call_expression => [.call_expression]
  | .call_phrase => [.call_phrase]
  | .paren_expression => [.paren_expression]
  | .argument_expression_list => [.argument_expression_list]
  | .expression_comma_list => [.expression_comma_list]
  | .component_or_swizzle_specifier => [.component_or_swizzle_specifier_1, .component_or_swizzle_specifier_2, .component_or_swizzle_specifier_3]
  | .unary_expression => [.unary_expression_1, .unary_expression_2, .unary_expression_3, .unary_expression_4, .unary_expression_5, .unary_expression_6]
  | .singular_expression => [.singular_expression]
  | .lhs_expression => [.lhs_expression_1, .lhs_expression_2, .lhs_expression_3]
  | .core_lhs_expression => [.core_lhs_expression_1, .core_lhs_expression_2, .core_lhs_expression_3]
  | .multiplicative_expression => [.multiplicative_expression_1, .multiplicative_expression_2]
  | .multiplicative_operator => [.multiplicative_operator_1, .multiplicative_operator_2, .multiplicative_operator_3]
  | .additive_expression => [.additive_expression_1, .additive_expression_2]
  | .additive_operator => [.additive_operator_1, .additive_operator_2]
  | .shift_expression => [.shift_expression_1, .shift_expression_2, .shift_expression_3]
  | .relational_expression => [.relational_expression_1, .relational_expression_2, .relational_expression_3, .relational_expression_4, .relational_expression_5, .relational_expression_6, .relational_expression_7]
  | .short_circuit_and_expression => [.short_circuit_and_expression_1, .short_circuit_and_expression_2]
  | .short_circuit_or_expression => [.short_circuit_or_expression_1, .short_circuit_or_expression_2]
  | .binary_or_expression => [.binary_or_expression_1, .binary_or_expression_2]
  | .binary_and_expression => [.binary_and_expression_1, .binary_and_expression_2]
  | .binary_xor_expression => [.binary_xor_expression_1, .binary_xor_expression_2]
  | .bitwise_expression => [.bitwise_expression_1, .bitwise_expression_2, .bitwise_expression_3]
  | .expression => [.expression_1, .expression_2, .expression_3, .expression_4]
  | .compound_statement => [.compound_statement]
  | .assignment_statement => [.assignment_statement_1, .assignment_statement_2]
  | .compound_assignment_operator => [.compound_assignment_operator_1, .compound_assignment_operator_2, .compound_assignment_operator_3, .compound_assignment_operator_4, .compound_assignment_operator_5, .compound_assignment_operator_6, .compound_assignment_operator_7, .compound_assignment_operator_8, .compound_assignment_operator_9, .compound_assignment_operator_10]
  | .increment_statement => [.increment_statement]
  | .decrement_statement => [.decrement_statement]
  | .if_statement => [.if_statement]
  | .if_clause => [.if_clause]
  | .else_if_clause => [.else_if_clause]
  | .else_clause => [.else_clause]
  | .switch_statement => [.switch_statement]
  | .switch_body => [.switch_body]
  | .switch_clause => [.switch_clause_1, .switch_clause_2]
  | .case_clause => [.case_clause]
  | .default_alone_clause => [.default_alone_clause]
  | .case_selectors => [.case_selectors]
  | .case_selector => [.case_selector_1, .case_selector_2]
  | .loop_statement => [.loop_statement]
  | .for_statement => [.for_statement]
  | .for_header => [.for_header]
  | .for_init => [.for_init_1, .for_init_2, .for_init_3]
  | .for_update => [.for_update_1, .for_update_2]
  | .while_statement => [.while_statement]
  | .break_statement => [.break_statement]
  | .break_if_statement => [.break_if_statement]
  | .continue_statement => [.continue_statement]
  | .continuing_statement => [.continuing_statement]
  | .continuing_compound_statement => [.continuing_compound_statement]
  | .return_statement => [.return_statement]
  | .func_call_statement => [.func_call_statement]
  | .statement => [.statement_1, .statement_2, .statement_3, .statement_4, .statement_5, .statement_6, .statement_7, .statement_8, .statement_9, .statement_10, .statement_11, .statement_12, .statement_13, .statement_14, .statement_15]
  | .variable_updating_statement => [.variable_updating_statement_1, .variable_updating_statement_2, .variable_updating_statement_3]
  | .global_assert => [.global_assert]
  | .const_assert => [.const_assert]
  | .assert_statement => [.assert_statement]
  | .function_decl => [.function_decl]
  | .function_header => [.function_header]
  | .param_list => [.param_list]
  | .param => [.param]
  | .«attribute» => [.attribute_1, .attribute_2, .attribute_3, .attribute_4, .attribute_5, .attribute_6, .attribute_7, .attribute_8, .attribute_9, .attribute_10, .attribute_11, .attribute_12, .attribute_13, .attribute_14, .attribute_15, .attribute_16, .attribute_17, .attribute_18, .attribute_19]
  | .align_attr => [.align_attr]
  | .binding_attr => [.binding_attr]
  | .blend_src_attr => [.blend_src_attr]
  | .builtin_attr => [.builtin_attr_1, .builtin_attr_2]
  | .depth_mode_name => [.depth_mode_name]
  | .const_attr => [.const_attr]
  | .diagnostic_attr => [.diagnostic_attr]
  | .diagnostic_control => [.diagnostic_control]
  | .group_attr => [.group_attr]
  | .id_attr => [.id_attr]
  | .interpolate_attr => [.interpolate_attr_1, .interpolate_attr_2]
  | .interpolate_type_name => [.interpolate_type_name]
  | .invariant_attr => [.invariant_attr]
  | .location_attr => [.location_attr]
  | .must_use_attr => [.must_use_attr]
  | .size_attr => [.size_attr]
  | .subgroup_size_attr => [.subgroup_size_attr]
  | .workgroup_size_attr => [.workgroup_size_attr_1, .workgroup_size_attr_2, .workgroup_size_attr_3]
  | .vertex_attr => [.vertex_attr]
  | .fragment_attr => [.fragment_attr]
  | .compute_attr => [.compute_attr]
  | .abbreviation_1 => [.abbreviation_1_1, .abbreviation_1_2]
  | .abbreviation_2 => [.abbreviation_2_1, .abbreviation_2_2]
  | .abbreviation_3 => [.abbreviation_3_1, .abbreviation_3_2]
  | .abbreviation_4 => [.abbreviation_4_1, .abbreviation_4_2]
  | .abbreviation_5 => [.abbreviation_5_1, .abbreviation_5_2]
  | .abbreviation_6 => [.abbreviation_6_1, .abbreviation_6_2]
  | .abbreviation_7 => [.abbreviation_7_1, .abbreviation_7_2]
  | .abbreviation_8 => [.abbreviation_8_1, .abbreviation_8_2]
  | .abbreviation_9 => [.abbreviation_9_1, .abbreviation_9_2]
  | .abbreviation_10 => [.abbreviation_10_1, .abbreviation_10_2]
  | .abbreviation_11 => [.abbreviation_11_1, .abbreviation_11_2]
  | .abbreviation_12 => [.abbreviation_12_1, .abbreviation_12_2]
  | .abbreviation_13 => [.abbreviation_13_1, .abbreviation_13_2]
  | .abbreviation_14 => [.abbreviation_14_1, .abbreviation_14_2]
  | .abbreviation_15 => [.abbreviation_15_1, .abbreviation_15_2]
  | .abbreviation_16 => [.abbreviation_16_1, .abbreviation_16_2]
  | .abbreviation_17 => [.abbreviation_17_1, .abbreviation_17_2]
  | .abbreviation_18 => [.abbreviation_18_1, .abbreviation_18_2]
  | .abbreviation_19 => [.abbreviation_19_1, .abbreviation_19_2]
  | .abbreviation_20 => [.abbreviation_20_1, .abbreviation_20_2]
  | .abbreviation_21 => [.abbreviation_21_1, .abbreviation_21_2]
  | .abbreviation_22 => [.abbreviation_22_1, .abbreviation_22_2]
  | .abbreviation_23 => [.abbreviation_23_1, .abbreviation_23_2]
  | .abbreviation_24 => [.abbreviation_24_1, .abbreviation_24_2]
  | .abbreviation_25 => [.abbreviation_25_1, .abbreviation_25_2]
  | .abbreviation_26 => [.abbreviation_26_1, .abbreviation_26_2]
  | .abbreviation_27 => [.abbreviation_27_1, .abbreviation_27_2]
  | .abbreviation_28 => [.abbreviation_28_1, .abbreviation_28_2]
  | .abbreviation_29 => [.abbreviation_29_1, .abbreviation_29_2]
  | .abbreviation_30 => [.abbreviation_30_1, .abbreviation_30_2]
  | .abbreviation_31 => [.abbreviation_31_1, .abbreviation_31_2, .abbreviation_31_3]
  | .abbreviation_32 => [.abbreviation_32]
  | .abbreviation_33 => [.abbreviation_33]
  | .abbreviation_34 => [.abbreviation_34]
  | .abbreviation_35 => [.abbreviation_35]
  | .abbreviation_36 => [.abbreviation_36]
  | .abbreviation_37 => [.abbreviation_37]
  | .abbreviation_38 => [.abbreviation_38]
  | .abbreviation_39 => [.abbreviation_39]
  | .abbreviation_40 => [.abbreviation_40]
  | .abbreviation_41 => [.abbreviation_41]

private def allProds : List Production := [
  .translation_unit, .global_decl_1, .global_decl_2, .global_decl_3, .global_decl_4, .global_decl_5, .diagnostic_rule_name_1, .diagnostic_rule_name_2,
  .literal_1, .literal_2, .literal_3, .bool_literal_1, .bool_literal_2, .int_literal_1, .int_literal_2, .decimal_int_literal_1,
  .decimal_int_literal_2, .hex_int_literal, .float_literal_1, .float_literal_2, .decimal_float_literal_1, .decimal_float_literal_2, .decimal_float_literal_3, .decimal_float_literal_4,
  .decimal_float_literal_5, .hex_float_literal_1, .hex_float_literal_2, .hex_float_literal_3, .ident, .member_ident, .ident_pattern_token, .builtin_value_name,
  .diagnostic_name_token, .severity_control_name, .enable_extension_name, .language_extension_name, .interpolate_sampling_name, .swizzle_name_1, .swizzle_name_2, .swizzle_name_3,
  .swizzle_name_4, .swizzle_name_5, .swizzle_name_6, .swizzle_name_7, .swizzle_name_8, .template_list, .template_arg_comma_list, .template_arg_expression,
  .global_directive_1, .global_directive_2, .global_directive_3, .enable_directive, .enable_extension_list, .requires_directive, .language_extension_list, .diagnostic_directive,
  .struct_decl, .struct_body_decl, .struct_member, .type_alias_decl, .type_specifier, .template_elaborated_ident, .variable_or_value_statement_1, .variable_or_value_statement_2,
  .variable_or_value_statement_3, .variable_or_value_statement_4, .variable_decl, .optionally_typed_ident, .global_variable_decl, .global_value_decl_1, .global_value_decl_2, .primary_expression_1,
  .primary_expression_2, .primary_expression_3, .primary_expression_4, .call_expression, .call_phrase, .paren_expression, .argument_expression_list, .expression_comma_list,
  .component_or_swizzle_specifier_1, .component_or_swizzle_specifier_2, .component_or_swizzle_specifier_3, .unary_expression_1, .unary_expression_2, .unary_expression_3, .unary_expression_4, .unary_expression_5,
  .unary_expression_6, .singular_expression, .lhs_expression_1, .lhs_expression_2, .lhs_expression_3, .core_lhs_expression_1, .core_lhs_expression_2, .core_lhs_expression_3,
  .multiplicative_expression_1, .multiplicative_expression_2, .multiplicative_operator_1, .multiplicative_operator_2, .multiplicative_operator_3, .additive_expression_1, .additive_expression_2, .additive_operator_1,
  .additive_operator_2, .shift_expression_1, .shift_expression_2, .shift_expression_3, .relational_expression_1, .relational_expression_2, .relational_expression_3, .relational_expression_4,
  .relational_expression_5, .relational_expression_6, .relational_expression_7, .short_circuit_and_expression_1, .short_circuit_and_expression_2, .short_circuit_or_expression_1, .short_circuit_or_expression_2, .binary_or_expression_1,
  .binary_or_expression_2, .binary_and_expression_1, .binary_and_expression_2, .binary_xor_expression_1, .binary_xor_expression_2, .bitwise_expression_1, .bitwise_expression_2, .bitwise_expression_3,
  .expression_1, .expression_2, .expression_3, .expression_4, .compound_statement, .assignment_statement_1, .assignment_statement_2, .compound_assignment_operator_1,
  .compound_assignment_operator_2, .compound_assignment_operator_3, .compound_assignment_operator_4, .compound_assignment_operator_5, .compound_assignment_operator_6, .compound_assignment_operator_7, .compound_assignment_operator_8, .compound_assignment_operator_9,
  .compound_assignment_operator_10, .increment_statement, .decrement_statement, .if_statement, .if_clause, .else_if_clause, .else_clause, .switch_statement,
  .switch_body, .switch_clause_1, .switch_clause_2, .case_clause, .default_alone_clause, .case_selectors, .case_selector_1, .case_selector_2,
  .loop_statement, .for_statement, .for_header, .for_init_1, .for_init_2, .for_init_3, .for_update_1, .for_update_2,
  .while_statement, .break_statement, .break_if_statement, .continue_statement, .continuing_statement, .continuing_compound_statement, .return_statement, .func_call_statement,
  .statement_1, .statement_2, .statement_3, .statement_4, .statement_5, .statement_6, .statement_7, .statement_8,
  .statement_9, .statement_10, .statement_11, .statement_12, .statement_13, .statement_14, .statement_15, .variable_updating_statement_1,
  .variable_updating_statement_2, .variable_updating_statement_3, .global_assert, .const_assert, .assert_statement, .function_decl, .function_header, .param_list,
  .param, .attribute_1, .attribute_2, .attribute_3, .attribute_4, .attribute_5, .attribute_6, .attribute_7,
  .attribute_8, .attribute_9, .attribute_10, .attribute_11, .attribute_12, .attribute_13, .attribute_14, .attribute_15,
  .attribute_16, .attribute_17, .attribute_18, .attribute_19, .align_attr, .binding_attr, .blend_src_attr, .builtin_attr_1,
  .builtin_attr_2, .depth_mode_name, .const_attr, .diagnostic_attr, .diagnostic_control, .group_attr, .id_attr, .interpolate_attr_1,
  .interpolate_attr_2, .interpolate_type_name, .invariant_attr, .location_attr, .must_use_attr, .size_attr, .subgroup_size_attr, .workgroup_size_attr_1,
  .workgroup_size_attr_2, .workgroup_size_attr_3, .vertex_attr, .fragment_attr, .compute_attr, .abbreviation_1_1, .abbreviation_1_2, .abbreviation_2_1,
  .abbreviation_2_2, .abbreviation_3_1, .abbreviation_3_2, .abbreviation_4_1, .abbreviation_4_2, .abbreviation_5_1, .abbreviation_5_2, .abbreviation_6_1,
  .abbreviation_6_2, .abbreviation_7_1, .abbreviation_7_2, .abbreviation_8_1, .abbreviation_8_2, .abbreviation_9_1, .abbreviation_9_2, .abbreviation_10_1,
  .abbreviation_10_2, .abbreviation_11_1, .abbreviation_11_2, .abbreviation_12_1, .abbreviation_12_2, .abbreviation_13_1, .abbreviation_13_2, .abbreviation_14_1,
  .abbreviation_14_2, .abbreviation_15_1, .abbreviation_15_2, .abbreviation_16_1, .abbreviation_16_2, .abbreviation_17_1, .abbreviation_17_2, .abbreviation_18_1,
  .abbreviation_18_2, .abbreviation_19_1, .abbreviation_19_2, .abbreviation_20_1, .abbreviation_20_2, .abbreviation_21_1, .abbreviation_21_2, .abbreviation_22_1,
  .abbreviation_22_2, .abbreviation_23_1, .abbreviation_23_2, .abbreviation_24_1, .abbreviation_24_2, .abbreviation_25_1, .abbreviation_25_2, .abbreviation_26_1,
  .abbreviation_26_2, .abbreviation_27_1, .abbreviation_27_2, .abbreviation_28_1, .abbreviation_28_2, .abbreviation_29_1, .abbreviation_29_2, .abbreviation_30_1,
  .abbreviation_30_2, .abbreviation_31_1, .abbreviation_31_2, .abbreviation_31_3, .abbreviation_32, .abbreviation_33, .abbreviation_34, .abbreviation_35,
  .abbreviation_36, .abbreviation_37, .abbreviation_38, .abbreviation_39, .abbreviation_40, .abbreviation_41
]

private def certSub0 : BTree (List (Production × Nat × Nat)) :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.translation_unit, 0, lm146), (.abbreviation_1_1, 0, lm58), (.abbreviation_1_2, 0, lm58)])
              (.leaf [(.literal_1, 0, lm26), (.literal_2, 0, lm26), (.literal_3, 0, lm26), (.bool_literal_1, 0, lm26), (.bool_literal_2, 0, lm26), (.int_literal_1, 0, lm26), (.int_literal_2, 0, lm26), (.decimal_int_literal_1, 0, lm26), (.decimal_int_literal_2, 0, lm26), (.hex_int_literal, 0, lm26), (.float_literal_1, 0, lm26), (.float_literal_2, 0, lm26), (.decimal_float_literal_1, 0, lm26), (.decimal_float_literal_2, 0, lm26), (.decimal_float_literal_3, 0, lm26), (.decimal_float_literal_4, 0, lm26), (.decimal_float_literal_5, 0, lm26), (.hex_float_literal_1, 0, lm26), (.hex_float_literal_2, 0, lm26), (.hex_float_literal_3, 0, lm26), (.ident, 0, lm133), (.ident_pattern_token, 0, lm133), (.template_elaborated_ident, 0, 0x1080000007fffca8140000002), (.primary_expression_1, 0, lm26), (.primary_expression_2, 0, lm26), (.primary_expression_3, 0, lm26), (.primary_expression_4, 0, lm26), (.call_expression, 0, lm26), (.call_phrase, 0, lm26), (.paren_expression, 0, lm26), (.unary_expression_1, 0, lm79), (.unary_expression_2, 0, lm79), (.unary_expression_3, 0, lm79), (.unary_expression_4, 0, lm79), (.unary_expression_5, 0, lm79), (.unary_expression_6, 0, lm79), (.singular_expression, 0, lm79), (.multiplicative_expression_1, 0, lm131), (.multiplicative_expression_2, 0, lm131), (.additive_expression_1, 0, lm129), (.additive_expression_2, 0, lm129), (.shift_expression_1, 0, lm112), (.shift_expression_2, 0, lm112), (.shift_expression_3, 0, lm112), (.relational_expression_1, 0, lm78), (.relational_expression_2, 0, lm78), (.relational_expression_3, 0, lm78), (.relational_expression_4, 0, lm78), (.relational_expression_5, 0, lm78), (.relational_expression_6, 0, lm78), (.relational_expression_7, 0, lm78), (.short_circuit_and_expression_1, 0, lm15), (.short_circuit_and_expression_2, 0, lm15), (.short_circuit_or_expression_1, 0, lm16), (.short_circuit_or_expression_2, 0, lm16), (.binary_or_expression_1, 0, lm17), (.binary_or_expression_2, 0, lm17), (.binary_and_expression_1, 0, lm14), (.binary_and_expression_2, 0, lm14), (.binary_xor_expression_1, 0, lm18), (.binary_xor_expression_2, 0, lm18), (.bitwise_expression_1, 0, lm41), (.bitwise_expression_2, 0, lm41), (.bitwise_expression_3, 0, lm41), (.expression_1, 0, lm41), (.expression_2, 0, lm41), (.expression_3, 0, lm41), (.expression_4, 0, lm41), (.case_selector_1, 0, lm41), (.case_selector_2, 0, lm41), (.abbreviation_4_2, 1, lm99), (.abbreviation_39, 1, lm41)]))
            (.node
              (.leaf [(.literal_1, 0, lm0), (.literal_2, 0, lm0), (.literal_3, 0, lm0), (.bool_literal_1, 0, lm0), (.bool_literal_2, 0, lm0), (.int_literal_1, 0, lm0), (.int_literal_2, 0, lm0), (.decimal_int_literal_1, 0, lm0), (.decimal_int_literal_2, 0, lm0), (.hex_int_literal, 0, lm0), (.float_literal_1, 0, lm0), (.float_literal_2, 0, lm0), (.decimal_float_literal_1, 0, lm0), (.decimal_float_literal_2, 0, lm0), (.decimal_float_literal_3, 0, lm0), (.decimal_float_literal_4, 0, lm0), (.decimal_float_literal_5, 0, lm0), (.hex_float_literal_1, 0, lm0), (.hex_float_literal_2, 0, lm0), (.hex_float_literal_3, 0, lm0), (.ident, 0, lm49), (.ident_pattern_token, 0, lm49), (.template_elaborated_ident, 0, lm80), (.primary_expression_1, 0, lm0), (.primary_expression_2, 0, lm0), (.primary_expression_3, 0, lm0), (.primary_expression_4, 0, lm0), (.call_expression, 0, lm0), (.call_phrase, 0, lm0), (.paren_expression, 0, lm0), (.unary_expression_1, 0, lm11), (.unary_expression_2, 0, lm11), (.unary_expression_3, 0, lm11), (.unary_expression_4, 0, lm11), (.unary_expression_5, 0, lm11), (.unary_expression_6, 0, lm11), (.singular_expression, 0, lm11), (.multiplicative_expression_1, 0, lm48), (.multiplicative_expression_2, 0, lm48), (.additive_expression_1, 0, lm47), (.additive_expression_2, 0, lm47), (.shift_expression_1, 0, lm33), (.shift_expression_2, 0, lm33), (.shift_expression_3, 0, lm33), (.relational_expression_1, 0, lm10), (.relational_expression_2, 0, lm10), (.relational_expression_3, 0, lm10), (.relational_expression_4, 0, lm10), (.relational_expression_5, 0, lm10), (.relational_expression_6, 0, lm10), (.relational_expression_7, 0, lm10), (.short_circuit_and_expression_1, 0, lm15), (.short_circuit_and_expression_2, 0, lm15), (.short_circuit_or_expression_1, 0, lm16), (.short_circuit_or_expression_2, 0, lm16), (.binary_or_expression_1, 0, lm17), (.binary_or_expression_2, 0, lm17), (.binary_and_expression_1, 0, lm14), (.binary_and_expression_2, 0, lm14), (.binary_xor_expression_1, 0, lm18), (.binary_xor_expression_2, 0, lm18), (.bitwise_expression_1, 0, lm8), (.bitwise_expression_2, 0, lm8), (.bitwise_expression_3, 0, lm8), (.expression_1, 0, lm8), (.expression_2, 0, lm8), (.expression_3, 0, lm8), (.expression_4, 0, lm8), (.location_attr, 3, lm6)])
              .empty))
          (.node
            (.node
              (.leaf [(.diagnostic_rule_name_1, 0, lm8), (.diagnostic_rule_name_2, 0, lm8), (.ident_pattern_token, 0, lm142), (.diagnostic_name_token, 0, lm142), (.diagnostic_control, 3, lm109)])
              .empty)
            (.node
              (.leaf [(.interpolate_attr_1, 6, lm6)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.literal_1, 0, lm4), (.literal_2, 0, lm4), (.literal_3, 0, lm4), (.bool_literal_1, 0, lm4), (.bool_literal_2, 0, lm4), (.int_literal_1, 0, lm4), (.int_literal_2, 0, lm4), (.decimal_int_literal_1, 0, lm4), (.decimal_int_literal_2, 0, lm4), (.hex_int_literal, 0, lm4), (.float_literal_1, 0, lm4), (.float_literal_2, 0, lm4), (.decimal_float_literal_1, 0, lm4), (.decimal_float_literal_2, 0, lm4), (.decimal_float_literal_3, 0, lm4), (.decimal_float_literal_4, 0, lm4), (.decimal_float_literal_5, 0, lm4), (.hex_float_literal_1, 0, lm4), (.hex_float_literal_2, 0, lm4), (.hex_float_literal_3, 0, lm4), (.ident, 0, lm86), (.ident_pattern_token, 0, lm86), (.template_elaborated_ident, 0, lm114), (.primary_expression_1, 0, lm4), (.primary_expression_2, 0, lm4), (.primary_expression_3, 0, lm4), (.primary_expression_4, 0, lm4), (.call_expression, 0, lm4), (.call_phrase, 0, lm4), (.paren_expression, 0, lm4), (.unary_expression_1, 0, lm27), (.unary_expression_2, 0, lm27), (.unary_expression_3, 0, lm27), (.unary_expression_4, 0, lm27), (.unary_expression_5, 0, lm27), (.unary_expression_5, 1, lm27), (.unary_expression_6, 0, lm27), (.singular_expression, 0, lm27)])
              .empty)
            (.node
              (.leaf [(.size_attr, 5, lm6)])
              .empty))
          (.node
            (.node
              (.leaf [(.argument_expression_list, 0, lm6), (.attribute_1, 2, lm6), (.abbreviation_30_1, 0, lm6), (.abbreviation_30_2, 0, lm6)])
              .empty)
            (.node
              (.leaf [(.abbreviation_40, 3, lm2)])
              .empty))))
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.global_decl_5, 1, lm32)])
              .empty)
            (.node
              (.leaf [(.interpolate_attr_1, 4, lm6), (.interpolate_attr_2, 4, lm6), (.abbreviation_4_1, 0, lm12), (.abbreviation_4_2, 0, lm12)])
              .empty))
          (.node
            (.node
              (.leaf [(.literal_1, 0, lm5), (.literal_2, 0, lm5), (.literal_3, 0, lm5), (.bool_literal_1, 0, lm5), (.bool_literal_2, 0, lm5), (.int_literal_1, 0, lm5), (.int_literal_2, 0, lm5), (.decimal_int_literal_1, 0, lm5), (.decimal_int_literal_2, 0, lm5), (.hex_int_literal, 0, lm5), (.float_literal_1, 0, lm5), (.float_literal_2, 0, lm5), (.decimal_float_literal_1, 0, lm5), (.decimal_float_literal_2, 0, lm5), (.decimal_float_literal_3, 0, lm5), (.decimal_float_literal_4, 0, lm5), (.decimal_float_literal_5, 0, lm5), (.hex_float_literal_1, 0, lm5), (.hex_float_literal_2, 0, lm5), (.hex_float_literal_3, 0, lm5), (.ident, 0, lm84), (.ident_pattern_token, 0, lm84), (.template_elaborated_ident, 0, lm111), (.primary_expression_1, 0, lm5), (.primary_expression_2, 0, lm5), (.primary_expression_3, 0, lm5), (.primary_expression_4, 0, lm5), (.call_expression, 0, lm5), (.call_phrase, 0, lm5), (.paren_expression, 0, lm5), (.unary_expression_1, 0, lm31), (.unary_expression_2, 0, lm31), (.unary_expression_3, 0, lm31), (.unary_expression_4, 0, lm31), (.unary_expression_5, 0, lm31), (.unary_expression_6, 0, lm31), (.singular_expression, 0, lm31), (.multiplicative_expression_1, 0, lm83), (.multiplicative_expression_2, 0, lm83), (.additive_expression_1, 0, lm82), (.additive_expression_2, 0, lm82), (.shift_expression_1, 0, lm34), (.shift_expression_2, 0, lm34), (.shift_expression_3, 0, lm34), (.relational_expression_2, 2, lm34)])
              .empty)
            (.node
              (.leaf [(.lhs_expression_1, 2, lm68)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.global_assert, 2, lm32)])
              .empty)
            (.node
              (.leaf [(.statement_7, 1, lm13)])
              .empty))
          (.node
            (.node
              (.leaf [(.component_or_swizzle_specifier_1, 0, lm50), (.component_or_swizzle_specifier_2, 0, lm50), (.component_or_swizzle_specifier_2, 2, lm50), (.component_or_swizzle_specifier_3, 0, lm50), (.abbreviation_14_1, 0, lm50), (.abbreviation_14_2, 0, lm50)])
              .empty)
            (.node
              (.leaf [(.abbreviation_19_1, 1, lm51)])
              .empty)))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.language_extension_list, 1, lm3), (.abbreviation_6_1, 0, lm52), (.abbreviation_6_2, 0, lm52)])
              .empty)
            (.node
              (.leaf [(.argument_expression_list, 3, lm145)])
              .empty))
          (.node
            (.node
              (.leaf [(.template_elaborated_ident, 2, lm115)])
              .empty)
            (.node
              (.leaf [(.literal_1, 0, lm1), (.literal_2, 0, lm1), (.literal_3, 0, lm1), (.bool_literal_1, 0, lm1), (.bool_literal_2, 0, lm1), (.int_literal_1, 0, lm1), (.int_literal_2, 0, lm1), (.decimal_int_literal_1, 0, lm1), (.decimal_int_literal_2, 0, lm1), (.hex_int_literal, 0, lm1), (.float_literal_1, 0, lm1), (.float_literal_2, 0, lm1), (.decimal_float_literal_1, 0, lm1), (.decimal_float_literal_2, 0, lm1), (.decimal_float_literal_3, 0, lm1), (.decimal_float_literal_4, 0, lm1), (.decimal_float_literal_5, 0, lm1), (.hex_float_literal_1, 0, lm1), (.hex_float_literal_2, 0, lm1), (.hex_float_literal_3, 0, lm1), (.ident, 0, lm66), (.ident_pattern_token, 0, lm66), (.template_elaborated_ident, 0, lm87), (.variable_or_value_statement_2, 2, lm3), (.primary_expression_1, 0, lm1), (.primary_expression_2, 0, lm1), (.primary_expression_3, 0, lm1), (.primary_expression_4, 0, lm1), (.call_expression, 0, lm1), (.call_phrase, 0, lm1), (.paren_expression, 0, lm1), (.unary_expression_1, 0, lm20), (.unary_expression_2, 0, lm20), (.unary_expression_3, 0, lm20), (.unary_expression_4, 0, lm20), (.unary_expression_5, 0, lm20), (.unary_expression_6, 0, lm20), (.singular_expression, 0, lm20), (.multiplicative_expression_1, 0, lm65), (.multiplicative_expression_2, 0, lm65), (.additive_expression_1, 0, lm64), (.additive_expression_2, 0, lm64), (.shift_expression_1, 0, lm38), (.shift_expression_2, 0, lm38), (.shift_expression_3, 0, lm38), (.relational_expression_1, 0, lm19), (.relational_expression_2, 0, lm19), (.relational_expression_3, 0, lm19), (.relational_expression_4, 0, lm19), (.relational_expression_5, 0, lm19), (.relational_expression_6, 0, lm19), (.relational_expression_7, 0, lm19), (.short_circuit_and_expression_1, 0, lm15), (.short_circuit_and_expression_2, 0, lm15), (.short_circuit_or_expression_1, 0, lm16), (.short_circuit_or_expression_2, 0, lm16), (.binary_or_expression_1, 0, lm17), (.binary_or_expression_2, 0, lm17), (.binary_and_expression_1, 0, lm14), (.binary_and_expression_2, 0, lm14), (.binary_xor_expression_1, 0, lm18), (.binary_xor_expression_2, 0, lm18), (.bitwise_expression_1, 0, lm3), (.bitwise_expression_2, 0, lm3), (.bitwise_expression_3, 0, lm3), (.expression_1, 0, lm3), (.expression_2, 0, lm3), (.expression_3, 0, lm3), (.expression_4, 0, lm3)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.multiplicative_expression_1, 1, lm57), (.shift_expression_2, 1, lm56), (.shift_expression_3, 1, lm56), (.binary_or_expression_1, 1, lm17), (.binary_and_expression_1, 1, lm14), (.binary_xor_expression_1, 1, lm18)])
              .empty)
            (.node
              (.leaf [(.template_list, 0, lm63), (.template_elaborated_ident, 1, lm63), (.core_lhs_expression_1, 1, lm70), (.abbreviation_9_1, 0, lm63), (.abbreviation_9_2, 0, lm63)])
              .empty))
          (.node
            (.node
              (.leaf [(.global_value_decl_1, 4, lm3)])
              .empty)
            (.node
              (.leaf [(.for_header, 1, lm12)])
              .empty))))
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.bool_literal_2, 1, lm4)])
              .empty)
            (.node
              (.leaf [(.expression_comma_list, 3, lm12)])
              .empty))
          (.node
            (.node
              (.leaf [(.align_attr, 2, lm6)])
              .empty)
            (.node
              (.leaf [(.builtin_attr_2, 7, lm6)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.attribute_10, 1, lm6)])
              .empty)
            (.node
              (.leaf [(.param_list, 3, lm12)])
              .empty))
          (.node
            (.node
              (.leaf [(.short_circuit_and_expression_2, 3, lm15), (.expression_3, 3, lm69)])
              .empty)
            (.node
              (.leaf [(.switch_body, 4, lm13)])
              .empty))))))

private def certSub1 : BTree (List (Production × Nat × Nat)) :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf [])
              (.leaf [(.case_selectors, 3, lm99)]))
            (.node
              (.leaf [(.literal_1, 0, lm0), (.literal_2, 0, lm0), (.literal_3, 0, lm0), (.bool_literal_1, 0, lm0), (.bool_literal_2, 0, lm0), (.int_literal_1, 0, lm0), (.int_literal_2, 0, lm0), (.decimal_int_literal_1, 0, lm0), (.decimal_int_literal_2, 0, lm0), (.hex_int_literal, 0, lm0), (.float_literal_1, 0, lm0), (.float_literal_2, 0, lm0), (.decimal_float_literal_1, 0, lm0), (.decimal_float_literal_2, 0, lm0), (.decimal_float_literal_3, 0, lm0), (.decimal_float_literal_4, 0, lm0), (.decimal_float_literal_5, 0, lm0), (.hex_float_literal_1, 0, lm0), (.hex_float_literal_2, 0, lm0), (.hex_float_literal_3, 0, lm0), (.ident, 0, lm49), (.ident_pattern_token, 0, lm49), (.template_elaborated_ident, 0, lm80), (.primary_expression_1, 0, lm0), (.primary_expression_2, 0, lm0), (.primary_expression_3, 0, lm0), (.primary_expression_4, 0, lm0), (.call_expression, 0, lm0), (.call_phrase, 0, lm0), (.paren_expression, 0, lm0), (.unary_expression_1, 0, lm11), (.unary_expression_2, 0, lm11), (.unary_expression_3, 0, lm11), (.unary_expression_4, 0, lm11), (.unary_expression_5, 0, lm11), (.unary_expression_6, 0, lm11), (.singular_expression, 0, lm11), (.multiplicative_expression_1, 0, lm48), (.multiplicative_expression_2, 0, lm48), (.additive_expression_1, 0, lm47), (.additive_expression_2, 0, lm47), (.shift_expression_1, 0, lm33), (.shift_expression_2, 0, lm33), (.shift_expression_3, 0, lm33), (.relational_expression_1, 0, lm10), (.relational_expression_2, 0, lm10), (.relational_expression_3, 0, lm10), (.relational_expression_4, 0, lm10), (.relational_expression_5, 0, lm10), (.relational_expression_6, 0, lm10), (.relational_expression_7, 0, lm10), (.short_circuit_and_expression_1, 0, lm15), (.short_circuit_and_expression_2, 0, lm15), (.short_circuit_or_expression_1, 0, lm16), (.short_circuit_or_expression_2, 0, lm16), (.binary_or_expression_1, 0, lm17), (.binary_or_expression_2, 0, lm17), (.binary_and_expression_1, 0, lm14), (.binary_and_expression_2, 0, lm14), (.binary_xor_expression_1, 0, lm18), (.binary_xor_expression_2, 0, lm18), (.bitwise_expression_1, 0, lm8), (.bitwise_expression_2, 0, lm8), (.bitwise_expression_3, 0, lm8), (.expression_1, 0, lm8), (.expression_2, 0, lm8), (.expression_3, 0, lm8), (.expression_4, 0, lm8), (.size_attr, 3, lm6)])
              .empty))
          (.node
            (.node
              (.leaf [(.struct_body_decl, 1, lm32), (.struct_member, 0, lm73), (.abbreviation_8_1, 0, lm7), (.abbreviation_8_2, 0, lm7)])
              .empty)
            (.node
              (.leaf [(.location_attr, 6, lm6)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.literal_1, 0, lm4), (.literal_2, 0, lm4), (.literal_3, 0, lm4), (.bool_literal_1, 0, lm4), (.bool_literal_2, 0, lm4), (.int_literal_1, 0, lm4), (.int_literal_2, 0, lm4), (.decimal_int_literal_1, 0, lm4), (.decimal_int_literal_2, 0, lm4), (.hex_int_literal, 0, lm4), (.float_literal_1, 0, lm4), (.float_literal_2, 0, lm4), (.decimal_float_literal_1, 0, lm4), (.decimal_float_literal_2, 0, lm4), (.decimal_float_literal_3, 0, lm4), (.decimal_float_literal_4, 0, lm4), (.decimal_float_literal_5, 0, lm4), (.hex_float_literal_1, 0, lm4), (.hex_float_literal_2, 0, lm4), (.hex_float_literal_3, 0, lm4), (.ident, 0, lm86), (.ident_pattern_token, 0, lm86), (.template_elaborated_ident, 0, lm114), (.primary_expression_1, 0, lm4), (.primary_expression_2, 0, lm4), (.primary_expression_3, 0, lm4), (.primary_expression_4, 0, lm4), (.call_expression, 0, lm4), (.call_phrase, 0, lm4), (.paren_expression, 0, lm4), (.unary_expression_1, 0, lm27), (.unary_expression_2, 0, lm27), (.unary_expression_3, 0, lm27), (.unary_expression_4, 0, lm27), (.unary_expression_5, 0, lm27), (.unary_expression_6, 0, lm27), (.unary_expression_6, 1, lm27), (.singular_expression, 0, lm27)])
              .empty)
            (.node
              (.leaf [(.subgroup_size_attr, 5, lm6)])
              .empty))
          (.node
            (.node
              (.leaf [(.literal_1, 0, lm1), (.literal_2, 0, lm1), (.literal_3, 0, lm1), (.bool_literal_1, 0, lm1), (.bool_literal_2, 0, lm1), (.int_literal_1, 0, lm1), (.int_literal_2, 0, lm1), (.decimal_int_literal_1, 0, lm1), (.decimal_int_literal_2, 0, lm1), (.hex_int_literal, 0, lm1), (.float_literal_1, 0, lm1), (.float_literal_2, 0, lm1), (.decimal_float_literal_1, 0, lm1), (.decimal_float_literal_2, 0, lm1), (.decimal_float_literal_3, 0, lm1), (.decimal_float_literal_4, 0, lm1), (.decimal_float_literal_5, 0, lm1), (.hex_float_literal_1, 0, lm1), (.hex_float_literal_2, 0, lm1), (.hex_float_literal_3, 0, lm1), (.ident, 0, lm66), (.ident_pattern_token, 0, lm66), (.template_elaborated_ident, 0, lm87), (.primary_expression_1, 0, lm1), (.primary_expression_2, 0, lm1), (.primary_expression_3, 0, lm1), (.primary_expression_4, 0, lm1), (.call_expression, 0, lm1), (.call_phrase, 0, lm1), (.paren_expression, 0, lm1), (.unary_expression_1, 0, lm20), (.unary_expression_2, 0, lm20), (.unary_expression_3, 0, lm20), (.unary_expression_4, 0, lm20), (.unary_expression_5, 0, lm20), (.unary_expression_6, 0, lm20), (.singular_expression, 0, lm20), (.multiplicative_expression_1, 0, lm65), (.multiplicative_expression_2, 0, lm65), (.additive_expression_1, 0, lm64), (.additive_expression_2, 0, lm64), (.shift_expression_1, 0, lm38), (.shift_expression_2, 0, lm38), (.shift_expression_3, 0, lm38), (.relational_expression_1, 0, lm19), (.relational_expression_2, 0, lm19), (.relational_expression_3, 0, lm19), (.relational_expression_4, 0, lm19), (.relational_expression_5, 0, lm19), (.relational_expression_6, 0, lm19), (.relational_expression_7, 0, lm19), (.short_circuit_and_expression_1, 0, lm15), (.short_circuit_and_expression_2, 0, lm15), (.short_circuit_or_expression_1, 0, lm16), (.short_circuit_or_expression_2, 0, lm16), (.binary_or_expression_1, 0, lm17), (.binary_or_expression_2, 0, lm17), (.binary_and_expression_1, 0, lm14), (.binary_and_expression_2, 0, lm14), (.binary_xor_expression_1, 0, lm18), (.binary_xor_expression_2, 0, lm18), (.bitwise_expression_1, 0, lm3), (.bitwise_expression_2, 0, lm3), (.bitwise_expression_3, 0, lm3), (.expression_1, 0, lm3), (.expression_2, 0, lm3), (.expression_3, 0, lm3), (.expression_4, 0, lm3), (.abbreviation_37, 1, lm3)])
              .empty)
            (.node
              (.leaf [(.builtin_attr_2, 8, lm6)])
              .empty))))
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.variable_decl, 0, lm61), (.global_variable_decl, 1, lm3), (.global_value_decl_2, 1, lm3), (.function_decl, 1, lm32), (.function_header, 0, lm2), (.attribute_1, 0, lm30), (.attribute_2, 0, lm30), (.attribute_3, 0, lm30), (.attribute_4, 0, lm30), (.attribute_5, 0, lm30), (.attribute_6, 0, lm30), (.attribute_7, 0, lm30), (.attribute_8, 0, lm30), (.attribute_9, 0, lm30), (.attribute_10, 0, lm30), (.attribute_11, 0, lm30), (.attribute_12, 0, lm30), (.attribute_13, 0, lm30), (.attribute_14, 0, lm30), (.attribute_15, 0, lm30), (.attribute_16, 0, lm30), (.attribute_17, 0, lm30), (.attribute_18, 0, lm30), (.attribute_19, 0, lm30), (.align_attr, 0, lm30), (.binding_attr, 0, lm30), (.blend_src_attr, 0, lm30), (.builtin_attr_1, 0, lm30), (.builtin_attr_2, 0, lm30), (.const_attr, 0, lm30), (.diagnostic_attr, 0, lm30), (.group_attr, 0, lm30), (.id_attr, 0, lm30), (.interpolate_attr_1, 0, lm30), (.interpolate_attr_2, 0, lm30), (.invariant_attr, 0, lm30), (.location_attr, 0, lm30), (.must_use_attr, 0, lm30), (.size_attr, 0, lm30), (.subgroup_size_attr, 0, lm30), (.workgroup_size_attr_1, 0, lm30), (.workgroup_size_attr_2, 0, lm30), (.workgroup_size_attr_3, 0, lm30), (.vertex_attr, 0, lm30), (.fragment_attr, 0, lm30), (.compute_attr, 0, lm30), (.abbreviation_8_2, 1, lm30)])
              .empty)
            (.node
              (.leaf [(.location_attr, 4, lm6), (.abbreviation_4_1, 0, lm12), (.abbreviation_4_2, 0, lm12)])
              .empty))
          (.node
            (.node
              (.leaf [(.literal_1, 0, lm5), (.literal_2, 0, lm5), (.literal_3, 0, lm5), (.bool_literal_1, 0, lm5), (.bool_literal_2, 0, lm5), (.int_literal_1, 0, lm5), (.int_literal_2, 0, lm5), (.decimal_int_literal_1, 0, lm5), (.decimal_int_literal_2, 0, lm5), (.hex_int_literal, 0, lm5), (.float_literal_1, 0, lm5), (.float_literal_2, 0, lm5), (.decimal_float_literal_1, 0, lm5), (.decimal_float_literal_2, 0, lm5), (.decimal_float_literal_3, 0, lm5), (.decimal_float_literal_4, 0, lm5), (.decimal_float_literal_5, 0, lm5), (.hex_float_literal_1, 0, lm5), (.hex_float_literal_2, 0, lm5), (.hex_float_literal_3, 0, lm5), (.ident, 0, lm84), (.ident_pattern_token, 0, lm84), (.template_elaborated_ident, 0, lm111), (.primary_expression_1, 0, lm5), (.primary_expression_2, 0, lm5), (.primary_expression_3, 0, lm5), (.primary_expression_4, 0, lm5), (.call_expression, 0, lm5), (.call_phrase, 0, lm5), (.paren_expression, 0, lm5), (.unary_expression_1, 0, lm31), (.unary_expression_2, 0, lm31), (.unary_expression_3, 0, lm31), (.unary_expression_4, 0, lm31), (.unary_expression_5, 0, lm31), (.unary_expression_6, 0, lm31), (.singular_expression, 0, lm31), (.multiplicative_expression_1, 0, lm83), (.multiplicative_expression_2, 0, lm83), (.additive_expression_1, 0, lm82), (.additive_expression_2, 0, lm82), (.shift_expression_1, 0, lm34), (.shift_expression_2, 0, lm34), (.shift_expression_3, 0, lm34), (.relational_expression_3, 2, lm34)])
              .empty)
            (.node
              (.leaf [(.statement_10, 2, lm13)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.template_list, 0, lm54), (.variable_decl, 1, lm61), (.abbreviation_9_1, 0, lm54), (.abbreviation_9_2, 0, lm54)])
              .empty)
            (.node
              (.leaf [(.statement_10, 1, lm13)])
              .empty))
          (.node
            (.node
              (.leaf [(.member_ident, 1, lm60)])
              .empty)
            (.node
              (.leaf [(.switch_clause_1, 1, lm51)])
              .empty)))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.requires_directive, 2, lm58)])
              .empty)
            (.node
              (.leaf [(.component_or_swizzle_specifier_2, 3, lm50)])
              .empty))
          (.node
            (.node
              (.leaf [(.literal_1, 0, lm0), (.literal_2, 0, lm0), (.literal_3, 0, lm0), (.bool_literal_1, 0, lm0), (.bool_literal_2, 0, lm0), (.int_literal_1, 0, lm0), (.int_literal_2, 0, lm0), (.decimal_int_literal_1, 0, lm0), (.decimal_int_literal_2, 0, lm0), (.hex_int_literal, 0, lm0), (.float_literal_1, 0, lm0), (.float_literal_2, 0, lm0), (.decimal_float_literal_1, 0, lm0), (.decimal_float_literal_2, 0, lm0), (.decimal_float_literal_3, 0, lm0), (.decimal_float_literal_4, 0, lm0), (.decimal_float_literal_5, 0, lm0), (.hex_float_literal_1, 0, lm0), (.hex_float_literal_2, 0, lm0), (.hex_float_literal_3, 0, lm0), (.ident, 0, lm49), (.ident_pattern_token, 0, lm49), (.template_elaborated_ident, 0, lm80), (.primary_expression_1, 0, lm0), (.primary_expression_2, 0, lm0), (.primary_expression_3, 0, lm0), (.primary_expression_4, 0, lm0), (.call_expression, 0, lm0), (.call_phrase, 0, lm0), (.paren_expression, 0, lm0), (.argument_expression_list, 1, lm145), (.expression_comma_list, 0, lm12), (.unary_expression_1, 0, lm11), (.unary_expression_2, 0, lm11), (.unary_expression_3, 0, lm11), (.unary_expression_4, 0, lm11), (.unary_expression_5, 0, lm11), (.unary_expression_6, 0, lm11), (.singular_expression, 0, lm11), (.multiplicative_expression_1, 0, lm48), (.multiplicative_expression_2, 0, lm48), (.additive_expression_1, 0, lm47), (.additive_expression_2, 0, lm47), (.shift_expression_1, 0, lm33), (.shift_expression_2, 0, lm33), (.shift_expression_3, 0, lm33), (.relational_expression_1, 0, lm10), (.relational_expression_2, 0, lm10), (.relational_expression_3, 0, lm10), (.relational_expression_4, 0, lm10), (.relational_expression_5, 0, lm10), (.relational_expression_6, 0, lm10), (.relational_expression_7, 0, lm10), (.short_circuit_and_expression_1, 0, lm15), (.short_circuit_and_expression_2, 0, lm15), (.short_circuit_or_expression_1, 0, lm16), (.short_circuit_or_expression_2, 0, lm16), (.binary_or_expression_1, 0, lm17), (.binary_or_expression_2, 0, lm17), (.binary_and_expression_1, 0, lm14), (.binary_and_expression_2, 0, lm14), (.binary_xor_expression_1, 0, lm18), (.binary_xor_expression_2, 0, lm18), (.bitwise_expression_1, 0, lm8), (.bitwise_expression_2, 0, lm8), (.bitwise_expression_3, 0, lm8), (.expression_1, 0, lm8), (.expression_2, 0, lm8), (.expression_3, 0, lm8), (.expression_4, 0, lm8), (.abbreviation_12_1, 0, lm12), (.abbreviation_12_2, 0, lm12)])
              .empty)
            (.node
              (.leaf [(.abbreviation_16_1, 1, lm21)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.unary_expression_1, 1, lm27)])
              .empty)
            (.node
              (.leaf [(.call_phrase, 1, 0xfff0000030400000003), (.argument_expression_list, 0, 0xfff0000030400000003)])
              .empty))
          (.node
            (.node
              (.leaf [(.paren_expression, 3, lm4)])
              .empty)
            (.node
              (.leaf [(.while_statement, 4, lm13)])
              .empty))))
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.decimal_int_literal_1, 1, lm4)])
              .empty)
            (.node
              (.leaf [(.abbreviation_13_2, 2, lm8)])
              .empty))
          (.node
            (.node
              (.leaf [(.binding_attr, 2, lm6)])
              .empty)
            (.node
              (.leaf [(.interpolate_attr_2, 7, lm6)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.attribute_11, 1, lm6)])
              .empty)
            (.node
              (.leaf [(.abbreviation_29_2, 2, lm8)])
              .empty))
          (.node
            (.node
              (.leaf [(.short_circuit_or_expression_2, 3, lm16), (.expression_2, 3, lm69)])
              .empty)
            (.node
              (.leaf [(.abbreviation_19_2, 2, lm51)])
              .empty))))))

private def certSub2 : BTree (List (Production × Nat × Nat)) :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.translation_unit, 1, lm146), (.global_directive_1, 0, lm58), (.global_directive_2, 0, lm58), (.global_directive_3, 0, lm58), (.enable_directive, 0, lm58), (.requires_directive, 0, lm58), (.diagnostic_directive, 0, lm58), (.abbreviation_1_2, 1, lm58), (.abbreviation_2_1, 0, lm32), (.abbreviation_2_2, 0, lm32)])
              (.leaf [(.abbreviation_21_2, 2, lm41)]))
            (.node
              (.leaf [(.literal_1, 0, lm0), (.literal_2, 0, lm0), (.literal_3, 0, lm0), (.bool_literal_1, 0, lm0), (.bool_literal_2, 0, lm0), (.int_literal_1, 0, lm0), (.int_literal_2, 0, lm0), (.decimal_int_literal_1, 0, lm0), (.decimal_int_literal_2, 0, lm0), (.hex_int_literal, 0, lm0), (.float_literal_1, 0, lm0), (.float_literal_2, 0, lm0), (.decimal_float_literal_1, 0, lm0), (.decimal_float_literal_2, 0, lm0), (.decimal_float_literal_3, 0, lm0), (.decimal_float_literal_4, 0, lm0), (.decimal_float_literal_5, 0, lm0), (.hex_float_literal_1, 0, lm0), (.hex_float_literal_2, 0, lm0), (.hex_float_literal_3, 0, lm0), (.ident, 0, lm49), (.ident_pattern_token, 0, lm49), (.template_elaborated_ident, 0, lm80), (.primary_expression_1, 0, lm0), (.primary_expression_2, 0, lm0), (.primary_expression_3, 0, lm0), (.primary_expression_4, 0, lm0), (.call_expression, 0, lm0), (.call_phrase, 0, lm0), (.paren_expression, 0, lm0), (.unary_expression_1, 0, lm11), (.unary_expression_2, 0, lm11), (.unary_expression_3, 0, lm11), (.unary_expression_4, 0, lm11), (.unary_expression_5, 0, lm11), (.unary_expression_6, 0, lm11), (.singular_expression, 0, lm11), (.multiplicative_expression_1, 0, lm48), (.multiplicative_expression_2, 0, lm48), (.additive_expression_1, 0, lm47), (.additive_expression_2, 0, lm47), (.shift_expression_1, 0, lm33), (.shift_expression_2, 0, lm33), (.shift_expression_3, 0, lm33), (.relational_expression_1, 0, lm10), (.relational_expression_2, 0, lm10), (.relational_expression_3, 0, lm10), (.relational_expression_4, 0, lm10), (.relational_expression_5, 0, lm10), (.relational_expression_6, 0, lm10), (.relational_expression_7, 0, lm10), (.short_circuit_and_expression_1, 0, lm15), (.short_circuit_and_expression_2, 0, lm15), (.short_circuit_or_expression_1, 0, lm16), (.short_circuit_or_expression_2, 0, lm16), (.binary_or_expression_1, 0, lm17), (.binary_or_expression_2, 0, lm17), (.binary_and_expression_1, 0, lm14), (.binary_and_expression_2, 0, lm14), (.binary_xor_expression_1, 0, lm18), (.binary_xor_expression_2, 0, lm18), (.bitwise_expression_1, 0, lm8), (.bitwise_expression_2, 0, lm8), (.bitwise_expression_3, 0, lm8), (.expression_1, 0, lm8), (.expression_2, 0, lm8), (.expression_3, 0, lm8), (.expression_4, 0, lm8), (.subgroup_size_attr, 3, lm6)])
              .empty))
          (.node
            (.node
              (.leaf [(.struct_decl, 3, lm32)])
              .empty)
            (.node
              (.leaf [(.size_attr, 6, lm6)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.primary_expression_3, 1, lm4)])
              .empty)
            (.node
              (.leaf [(.literal_1, 0, lm0), (.literal_2, 0, lm0), (.literal_3, 0, lm0), (.bool_literal_1, 0, lm0), (.bool_literal_2, 0, lm0), (.int_literal_1, 0, lm0), (.int_literal_2, 0, lm0), (.decimal_int_literal_1, 0, lm0), (.decimal_int_literal_2, 0, lm0), (.hex_int_literal, 0, lm0), (.float_literal_1, 0, lm0), (.float_literal_2, 0, lm0), (.decimal_float_literal_1, 0, lm0), (.decimal_float_literal_2, 0, lm0), (.decimal_float_literal_3, 0, lm0), (.decimal_float_literal_4, 0, lm0), (.decimal_float_literal_5, 0, lm0), (.hex_float_literal_1, 0, lm0), (.hex_float_literal_2, 0, lm0), (.hex_float_literal_3, 0, lm0), (.ident, 0, lm49), (.ident_pattern_token, 0, lm49), (.template_elaborated_ident, 0, lm80), (.primary_expression_1, 0, lm0), (.primary_expression_2, 0, lm0), (.primary_expression_3, 0, lm0), (.primary_expression_4, 0, lm0), (.call_expression, 0, lm0), (.call_phrase, 0, lm0), (.paren_expression, 0, lm0), (.unary_expression_1, 0, lm11), (.unary_expression_2, 0, lm11), (.unary_expression_3, 0, lm11), (.unary_expression_4, 0, lm11), (.unary_expression_5, 0, lm11), (.unary_expression_6, 0, lm11), (.singular_expression, 0, lm11), (.multiplicative_expression_1, 0, lm48), (.multiplicative_expression_2, 0, lm48), (.additive_expression_1, 0, lm47), (.additive_expression_2, 0, lm47), (.shift_expression_1, 0, lm33), (.shift_expression_2, 0, lm33), (.shift_expression_3, 0, lm33), (.relational_expression_1, 0, lm10), (.relational_expression_2, 0, lm10), (.relational_expression_3, 0, lm10), (.relational_expression_4, 0, lm10), (.relational_expression_5, 0, lm10), (.relational_expression_6, 0, lm10), (.relational_expression_7, 0, lm10), (.short_circuit_and_expression_1, 0, lm15), (.short_circuit_and_expression_2, 0, lm15), (.short_circuit_or_expression_1, 0, lm16), (.short_circuit_or_expression_2, 0, lm16), (.binary_or_expression_1, 0, lm17), (.binary_or_expression_2, 0, lm17), (.binary_and_expression_1, 0, lm14), (.binary_and_expression_2, 0, lm14), (.binary_xor_expression_1, 0, lm18), (.binary_xor_expression_2, 0, lm18), (.bitwise_expression_1, 0, lm8), (.bitwise_expression_2, 0, lm8), (.bitwise_expression_3, 0, lm8), (.expression_1, 0, lm8), (.expression_2, 0, lm8), (.expression_3, 0, lm8), (.expression_4, 0, lm8), (.workgroup_size_attr_2, 5, lm6), (.workgroup_size_attr_3, 5, lm6), (.abbreviation_4_2, 1, lm12)])
              .empty))
          (.node
            (.node
              (.leaf [(.global_variable_decl, 3, lm3)])
              .empty)
            (.node
              (.leaf [(.interpolate_attr_2, 8, lm6)])
              .empty))))
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.abbreviation_2_2, 2, lm32)])
              .empty)
            (.node
              (.leaf [(.size_attr, 4, lm6), (.abbreviation_4_1, 0, lm12), (.abbreviation_4_2, 0, lm12)])
              .empty))
          (.node
            (.node
              (.leaf [(.literal_1, 0, lm5), (.literal_2, 0, lm5), (.literal_3, 0, lm5), (.bool_literal_1, 0, lm5), (.bool_literal_2, 0, lm5), (.int_literal_1, 0, lm5), (.int_literal_2, 0, lm5), (.decimal_int_literal_1, 0, lm5), (.decimal_int_literal_2, 0, lm5), (.hex_int_literal, 0, lm5), (.float_literal_1, 0, lm5), (.float_literal_2, 0, lm5), (.decimal_float_literal_1, 0, lm5), (.decimal_float_literal_2, 0, lm5), (.decimal_float_literal_3, 0, lm5), (.decimal_float_literal_4, 0, lm5), (.decimal_float_literal_5, 0, lm5), (.hex_float_literal_1, 0, lm5), (.hex_float_literal_2, 0, lm5), (.hex_float_literal_3, 0, lm5), (.ident, 0, lm84), (.ident_pattern_token, 0, lm84), (.template_elaborated_ident, 0, lm111), (.primary_expression_1, 0, lm5), (.primary_expression_2, 0, lm5), (.primary_expression_3, 0, lm5), (.primary_expression_4, 0, lm5), (.call_expression, 0, lm5), (.call_phrase, 0, lm5), (.paren_expression, 0, lm5), (.unary_expression_1, 0, lm31), (.unary_expression_2, 0, lm31), (.unary_expression_3, 0, lm31), (.unary_expression_4, 0, lm31), (.unary_expression_5, 0, lm31), (.unary_expression_6, 0, lm31), (.singular_expression, 0, lm31), (.multiplicative_expression_1, 0, lm83), (.multiplicative_expression_2, 0, lm83), (.additive_expression_1, 0, lm82), (.additive_expression_2, 0, lm82), (.shift_expression_1, 0, lm34), (.shift_expression_2, 0, lm34), (.shift_expression_3, 0, lm34), (.relational_expression_4, 2, lm34)])
              .empty)
            (.node
              (.leaf [(.statement_11, 2, lm13)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.ident, 0, lm116), (.ident_pattern_token, 0, lm116), (.optionally_typed_ident, 0, lm61), (.global_value_decl_2, 2, lm3)])
              .empty)
            (.node
              (.leaf [(.statement_11, 1, lm13)])
              .empty))
          (.node
            (.node
              (.leaf [(.component_or_swizzle_specifier_1, 0, lm50), (.component_or_swizzle_specifier_2, 0, lm50), (.component_or_swizzle_specifier_3, 0, lm50), (.component_or_swizzle_specifier_3, 2, lm50), (.abbreviation_14_1, 0, lm50), (.abbreviation_14_2, 0, lm50)])
              .empty)
            (.node
              (.leaf [(.switch_clause_2, 1, lm51)])
              .empty)))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.ident_pattern_token, 0, lm67), (.severity_control_name, 0, lm67), (.diagnostic_control, 1, lm109)])
              .empty)
            (.node
              (.leaf [(.component_or_swizzle_specifier_3, 3, lm50)])
              .empty))
          (.node
            (.node
              (.leaf [(.call_phrase, 2, lm60)])
              .empty)
            (.node
              (.leaf [(.compound_assignment_operator_1, 1, lm21)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.multiplicative_expression_2, 1, lm57), (.multiplicative_operator_1, 0, lm21), (.multiplicative_operator_2, 0, lm21), (.multiplicative_operator_3, 0, lm21), (.additive_expression_1, 1, lm130)])
              .empty)
            (.node
              (.leaf [(.statement_9, 1, lm13)])
              .empty))
          (.node
            (.node
              (.leaf [(.template_list, 2, lm134)])
              .empty)
            (.node
              (.leaf [(.compound_statement, 0, lm13), (.else_if_clause, 1, lm72), (.else_clause, 1, lm13), (.abbreviation_8_1, 0, lm2), (.abbreviation_8_2, 0, lm2)])
              .empty))))
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.decimal_int_literal_2, 1, lm4)])
              .empty)
            (.node
              (.leaf [(.component_or_swizzle_specifier_1, 4, lm50)])
              .empty))
          (.node
            (.node
              (.leaf [(.blend_src_attr, 2, lm6)])
              .empty)
            (.node
              (.leaf [(.literal_1, 0, lm0), (.literal_2, 0, lm0), (.literal_3, 0, lm0), (.bool_literal_1, 0, lm0), (.bool_literal_2, 0, lm0), (.int_literal_1, 0, lm0), (.int_literal_2, 0, lm0), (.decimal_int_literal_1, 0, lm0), (.decimal_int_literal_2, 0, lm0), (.hex_int_literal, 0, lm0), (.float_literal_1, 0, lm0), (.float_literal_2, 0, lm0), (.decimal_float_literal_1, 0, lm0), (.decimal_float_literal_2, 0, lm0), (.decimal_float_literal_3, 0, lm0), (.decimal_float_literal_4, 0, lm0), (.decimal_float_literal_5, 0, lm0), (.hex_float_literal_1, 0, lm0), (.hex_float_literal_2, 0, lm0), (.hex_float_literal_3, 0, lm0), (.ident, 0, lm49), (.ident_pattern_token, 0, lm49), (.template_elaborated_ident, 0, lm80), (.primary_expression_1, 0, lm0), (.primary_expression_2, 0, lm0), (.primary_expression_3, 0, lm0), (.primary_expression_4, 0, lm0), (.call_expression, 0, lm0), (.call_phrase, 0, lm0), (.paren_expression, 0, lm0), (.unary_expression_1, 0, lm11), (.unary_expression_2, 0, lm11), (.unary_expression_3, 0, lm11), (.unary_expression_4, 0, lm11), (.unary_expression_5, 0, lm11), (.unary_expression_6, 0, lm11), (.singular_expression, 0, lm11), (.multiplicative_expression_1, 0, lm48), (.multiplicative_expression_2, 0, lm48), (.additive_expression_1, 0, lm47), (.additive_expression_2, 0, lm47), (.shift_expression_1, 0, lm33), (.shift_expression_2, 0, lm33), (.shift_expression_3, 0, lm33), (.relational_expression_1, 0, lm10), (.relational_expression_2, 0, lm10), (.relational_expression_3, 0, lm10), (.relational_expression_4, 0, lm10), (.relational_expression_5, 0, lm10), (.relational_expression_6, 0, lm10), (.relational_expression_7, 0, lm10), (.short_circuit_and_expression_1, 0, lm15), (.short_circuit_and_expression_2, 0, lm15), (.short_circuit_or_expression_1, 0, lm16), (.short_circuit_or_expression_2, 0, lm16), (.binary_or_expression_1, 0, lm17), (.binary_or_expression_2, 0, lm17), (.binary_and_expression_1, 0, lm14), (.binary_and_expression_2, 0, lm14), (.binary_xor_expression_1, 0, lm18), (.binary_xor_expression_2, 0, lm18), (.bitwise_expression_1, 0, lm8), (.bitwise_expression_2, 0, lm8), (.bitwise_expression_3, 0, lm8), (.expression_1, 0, lm8), (.expression_2, 0, lm8), (.expression_3, 0, lm8), (.expression_4, 0, lm8), (.workgroup_size_attr_3, 7, lm6), (.abbreviation_4_2, 1, lm12)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.attribute_12, 1, lm6)])
              .empty)
            (.node
              (.leaf [(.ident, 0, 0x1000000000000010001000000), (.ident_pattern_token, 0, 0x1000000000000010001000000), (.type_specifier, 0, lm8), (.template_elaborated_ident, 0, lm8), (.param, 3, lm8)])
              .empty))
          (.node
            (.node
              (.leaf [(.binary_or_expression_2, 3, lm17), (.bitwise_expression_2, 3, lm69)])
              .empty)
            (.node
              (.leaf [(.continuing_statement, 2, lm55)])
              .empty))))))

private def certSub3 : BTree (List (Production × Nat × Nat)) :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.ident_pattern_token, 0, lm52), (.enable_extension_name, 0, lm52), (.enable_directive, 1, lm58), (.enable_extension_list, 0, lm3)])
              (.leaf [(.ident, 0, lm85), (.ident_pattern_token, 0, lm85), (.template_elaborated_ident, 0, lm63), (.variable_or_value_statement_1, 0, lm3), (.variable_or_value_statement_2, 0, lm3), (.variable_or_value_statement_3, 0, lm3), (.variable_or_value_statement_4, 0, lm3), (.variable_decl, 0, lm61), (.call_expression, 0, lm59), (.call_phrase, 0, lm121), (.lhs_expression_1, 0, lm71), (.lhs_expression_2, 0, lm71), (.lhs_expression_3, 0, lm71), (.core_lhs_expression_1, 0, lm59), (.core_lhs_expression_2, 0, lm59), (.core_lhs_expression_3, 0, lm59), (.compound_statement, 0, lm29), (.assignment_statement_1, 0, lm3), (.assignment_statement_2, 0, lm3), (.increment_statement, 0, lm3), (.decrement_statement, 0, lm3), (.if_statement, 0, lm29), (.switch_statement, 0, lm29), (.loop_statement, 0, lm29), (.for_statement, 0, lm29), (.while_statement, 0, lm29), (.break_statement, 0, lm3), (.break_if_statement, 0, lm55), (.continue_statement, 0, lm3), (.continuing_compound_statement, 3, lm55), (.return_statement, 0, lm3), (.func_call_statement, 0, lm3), (.statement_1, 0, lm29), (.statement_2, 0, lm29), (.statement_3, 0, lm29), (.statement_4, 0, lm29), (.statement_5, 0, lm29), (.statement_6, 0, lm29), (.statement_7, 0, lm29), (.statement_8, 0, lm29), (.statement_9, 0, lm29), (.statement_10, 0, lm29), (.statement_11, 0, lm29), (.statement_12, 0, lm29), (.statement_13, 0, lm29), (.statement_14, 0, lm29), (.statement_15, 0, lm29), (.variable_updating_statement_1, 0, lm3), (.variable_updating_statement_2, 0, lm3), (.variable_updating_statement_3, 0, lm3), (.const_assert, 0, lm3), (.assert_statement, 0, lm3), (.abbreviation_8_1, 0, lm28), (.abbreviation_8_2, 0, lm28), (.abbreviation_15_2, 1, lm29), (.abbreviation_26_1, 0, lm55), (.abbreviation_26_2, 0, lm55)]))
            (.node
              (.leaf [(.literal_1, 0, lm0), (.literal_2, 0, lm0), (.literal_3, 0, lm0), (.bool_literal_1, 0, lm0), (.bool_literal_2, 0, lm0), (.int_literal_1, 0, lm0), (.int_literal_2, 0, lm0), (.decimal_int_literal_1, 0, lm0), (.decimal_int_literal_2, 0, lm0), (.hex_int_literal, 0, lm0), (.float_literal_1, 0, lm0), (.float_literal_2, 0, lm0), (.decimal_float_literal_1, 0, lm0), (.decimal_float_literal_2, 0, lm0), (.decimal_float_literal_3, 0, lm0), (.decimal_float_literal_4, 0, lm0), (.decimal_float_literal_5, 0, lm0), (.hex_float_literal_1, 0, lm0), (.hex_float_literal_2, 0, lm0), (.hex_float_literal_3, 0, lm0), (.ident, 0, lm49), (.ident_pattern_token, 0, lm49), (.template_elaborated_ident, 0, lm80), (.primary_expression_1, 0, lm0), (.primary_expression_2, 0, lm0), (.primary_expression_3, 0, lm0), (.primary_expression_4, 0, lm0), (.call_expression, 0, lm0), (.call_phrase, 0, lm0), (.paren_expression, 0, lm0), (.unary_expression_1, 0, lm11), (.unary_expression_2, 0, lm11), (.unary_expression_3, 0, lm11), (.unary_expression_4, 0, lm11), (.unary_expression_5, 0, lm11), (.unary_expression_6, 0, lm11), (.singular_expression, 0, lm11), (.multiplicative_expression_1, 0, lm48), (.multiplicative_expression_2, 0, lm48), (.additive_expression_1, 0, lm47), (.additive_expression_2, 0, lm47), (.shift_expression_1, 0, lm33), (.shift_expression_2, 0, lm33), (.shift_expression_3, 0, lm33), (.relational_expression_1, 0, lm10), (.relational_expression_2, 0, lm10), (.relational_expression_3, 0, lm10), (.relational_expression_4, 0, lm10), (.relational_expression_5, 0, lm10), (.relational_expression_6, 0, lm10), (.relational_expression_7, 0, lm10), (.short_circuit_and_expression_1, 0, lm15), (.short_circuit_and_expression_2, 0, lm15), (.short_circuit_or_expression_1, 0, lm16), (.short_circuit_or_expression_2, 0, lm16), (.binary_or_expression_1, 0, lm17), (.binary_or_expression_2, 0, lm17), (.binary_and_expression_1, 0, lm14), (.binary_and_expression_2, 0, lm14), (.binary_xor_expression_1, 0, lm18), (.binary_xor_expression_2, 0, lm18), (.bitwise_expression_1, 0, lm8), (.bitwise_expression_2, 0, lm8), (.bitwise_expression_3, 0, lm8), (.expression_1, 0, lm8), (.expression_2, 0, lm8), (.expression_3, 0, lm8), (.expression_4, 0, lm8), (.workgroup_size_attr_1, 3, lm6), (.workgroup_size_attr_2, 3, lm6), (.workgroup_size_attr_3, 3, lm6)])
              .empty))
          (.node
            (.node
              (.leaf [(.ident, 0, 0x1000001), (.ident_pattern_token, 0, 0x1000001), (.type_alias_decl, 3, lm3), (.type_specifier, 0, lm3), (.template_elaborated_ident, 0, lm3)])
              .empty)
            (.node
              (.leaf [(.subgroup_size_attr, 6, lm6)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.literal_3, 1, lm4)])
              .empty)
            (.node
              (.leaf [(.workgroup_size_attr_1, 5, lm6)])
              .empty))
          (.node
            (.node
              (.leaf [(.abbreviation_11_2, 1, lm3)])
              .empty)
            (.node
              (.leaf [(.workgroup_size_attr_3, 8, lm6), (.abbreviation_4_1, 0, lm12), (.abbreviation_4_2, 0, lm12)])
              .empty))))
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.enable_extension_list, 2, lm3), (.abbreviation_4_1, 0, lm3), (.abbreviation_4_2, 0, lm3), (.abbreviation_5_2, 1, lm52), (.abbreviation_33, 0, lm52)])
              .empty)
            (.node
              (.leaf [(.subgroup_size_attr, 4, lm6), (.abbreviation_4_1, 0, lm12), (.abbreviation_4_2, 0, lm12)])
              .empty))
          (.node
            (.node
              (.leaf [(.literal_1, 0, lm5), (.literal_2, 0, lm5), (.literal_3, 0, lm5), (.bool_literal_1, 0, lm5), (.bool_literal_2, 0, lm5), (.int_literal_1, 0, lm5), (.int_literal_2, 0, lm5), (.decimal_int_literal_1, 0, lm5), (.decimal_int_literal_2, 0, lm5), (.hex_int_literal, 0, lm5), (.float_literal_1, 0, lm5), (.float_literal_2, 0, lm5), (.decimal_float_literal_1, 0, lm5), (.decimal_float_literal_2, 0, lm5), (.decimal_float_literal_3, 0, lm5), (.decimal_float_literal_4, 0, lm5), (.decimal_float_literal_5, 0, lm5), (.hex_float_literal_1, 0, lm5), (.hex_float_literal_2, 0, lm5), (.hex_float_literal_3, 0, lm5), (.ident, 0, lm84), (.ident_pattern_token, 0, lm84), (.template_elaborated_ident, 0, lm111), (.primary_expression_1, 0, lm5), (.primary_expression_2, 0, lm5), (.primary_expression_3, 0, lm5), (.primary_expression_4, 0, lm5), (.call_expression, 0, lm5), (.call_phrase, 0, lm5), (.paren_expression, 0, lm5), (.unary_expression_1, 0, lm31), (.unary_expression_2, 0, lm31), (.unary_expression_3, 0, lm31), (.unary_expression_4, 0, lm31), (.unary_expression_5, 0, lm31), (.unary_expression_6, 0, lm31), (.singular_expression, 0, lm31), (.multiplicative_expression_1, 0, lm83), (.multiplicative_expression_2, 0, lm83), (.additive_expression_1, 0, lm82), (.additive_expression_2, 0, lm82), (.shift_expression_1, 0, lm34), (.shift_expression_2, 0, lm34), (.shift_expression_3, 0, lm34), (.relational_expression_5, 2, lm34)])
              .empty)
            (.node
              (.leaf [(.statement_2, 2, lm13)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.ident, 0, lm63), (.ident_pattern_token, 0, lm63), (.function_header, 1, lm2)])
              .empty)
            (.node
              (.leaf [(.statement_2, 1, lm13)])
              .empty))
          (.node
            (.node
              (.leaf [(.component_or_swizzle_specifier_1, 2, lm50)])
              .empty)
            (.node
              (.leaf [(.switch_body, 3, lm13), (.switch_clause_1, 0, lm51), (.switch_clause_2, 0, lm51), (.case_clause, 0, lm51), (.default_alone_clause, 0, lm51), (.abbreviation_19_2, 1, lm51)])
              .empty)))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.diagnostic_directive, 2, lm58)])
              .empty)
            (.node
              (.leaf [(.component_or_swizzle_specifier_1, 0, lm50), (.component_or_swizzle_specifier_1, 3, lm50), (.component_or_swizzle_specifier_2, 0, lm50), (.component_or_swizzle_specifier_3, 0, lm50), (.abbreviation_14_1, 0, lm50), (.abbreviation_14_2, 0, lm50)])
              .empty))
          (.node
            (.node
              (.leaf [(.member_ident, 0, lm60), (.ident_pattern_token, 0, lm60), (.swizzle_name_1, 0, lm60), (.swizzle_name_2, 0, lm60), (.swizzle_name_3, 0, lm60), (.swizzle_name_4, 0, lm60), (.swizzle_name_5, 0, lm60), (.swizzle_name_6, 0, lm60), (.swizzle_name_7, 0, lm60), (.swizzle_name_8, 0, lm60), (.component_or_swizzle_specifier_2, 1, lm50), (.component_or_swizzle_specifier_3, 1, lm50)])
              .empty)
            (.node
              (.leaf [(.compound_assignment_operator_2, 1, lm21)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.additive_expression_2, 1, lm130), (.additive_operator_1, 0, lm21), (.additive_operator_2, 0, lm21), (.shift_expression_1, 1, lm56)])
              .empty)
            (.node
              (.leaf [(.variable_or_value_statement_1, 1, lm3), (.variable_or_value_statement_2, 1, lm3)])
              .empty))
          (.node
            (.node
              (.leaf [(.template_arg_comma_list, 1, lm91), (.abbreviation_3_1, 0, lm53), (.abbreviation_3_2, 0, lm53)])
              .empty)
            (.node
              (.leaf [(.abbreviation_17_2, 2, lm72)])
              .empty))))
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.hex_int_literal, 1, lm4)])
              .empty)
            (.node
              (.leaf [(.param_list, 2, lm12), (.abbreviation_4_1, 0, lm12), (.abbreviation_4_2, 0, lm12), (.abbreviation_29_2, 1, lm8), (.abbreviation_41, 0, lm8)])
              .empty))
          (.node
            (.node
              (.leaf [(.builtin_attr_1, 2, lm6), (.builtin_attr_2, 2, lm6)])
              .empty)
            (.node
              (.leaf [(.workgroup_size_attr_2, 7, lm6)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.attribute_13, 1, lm6)])
              .empty)
            (.node
              (.leaf [(.abbreviation_8_1, 0, lm7), (.abbreviation_8_2, 0, lm7), (.abbreviation_40, 1, lm2)])
              .empty))
          (.node
            (.node
              (.leaf [(.binary_and_expression_2, 3, lm14), (.bitwise_expression_1, 3, lm69)])
              .empty)
            (.node
              (.leaf [(.continuing_compound_statement, 1, lm55), (.attribute_1, 0, lm2), (.attribute_2, 0, lm2), (.attribute_3, 0, lm2), (.attribute_4, 0, lm2), (.attribute_5, 0, lm2), (.attribute_6, 0, lm2), (.attribute_7, 0, lm2), (.attribute_8, 0, lm2), (.attribute_9, 0, lm2), (.attribute_10, 0, lm2), (.attribute_11, 0, lm2), (.attribute_12, 0, lm2), (.attribute_13, 0, lm2), (.attribute_14, 0, lm2), (.attribute_15, 0, lm2), (.attribute_16, 0, lm2), (.attribute_17, 0, lm2), (.attribute_18, 0, lm2), (.attribute_19, 0, lm2), (.align_attr, 0, lm2), (.binding_attr, 0, lm2), (.blend_src_attr, 0, lm2), (.builtin_attr_1, 0, lm2), (.builtin_attr_2, 0, lm2), (.const_attr, 0, lm2), (.diagnostic_attr, 0, lm2), (.group_attr, 0, lm2), (.id_attr, 0, lm2), (.interpolate_attr_1, 0, lm2), (.interpolate_attr_2, 0, lm2), (.invariant_attr, 0, lm2), (.location_attr, 0, lm2), (.must_use_attr, 0, lm2), (.size_attr, 0, lm2), (.subgroup_size_attr, 0, lm2), (.workgroup_size_attr_1, 0, lm2), (.workgroup_size_attr_2, 0, lm2), (.workgroup_size_attr_3, 0, lm2), (.vertex_attr, 0, lm2), (.fragment_attr, 0, lm2), (.compute_attr, 0, lm2), (.abbreviation_8_2, 1, lm2)])
              .empty))))))

private def certSub4 : BTree (List (Production × Nat × Nat)) :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.ident_pattern_token, 0, lm52), (.language_extension_name, 0, lm52), (.requires_directive, 1, lm58), (.language_extension_list, 0, lm3)])
              (.leaf [(.abbreviation_39, 2, lm41)]))
            (.node
              (.leaf [(.abbreviation_30_2, 1, lm6)])
              .empty))
          (.node
            (.node
              (.leaf [(.ident, 0, 0x401000001), (.ident_pattern_token, 0, 0x401000001), (.type_specifier, 0, lm61), (.template_elaborated_ident, 0, lm61), (.abbreviation_36, 1, lm61)])
              .empty)
            (.node
              (.leaf [(.workgroup_size_attr_2, 6, lm6), (.workgroup_size_attr_3, 6, lm6), (.abbreviation_4_1, 0, lm12), (.abbreviation_4_2, 0, lm12)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.literal_1, 1, lm4)])
              .empty)
            (.node
              (.leaf [(.statement_1, 1, lm13)])
              .empty))
          (.node
            (.node
              (.leaf [(.function_decl, 3, lm32)])
              .empty)
            (.node
              (.leaf [(.workgroup_size_attr_2, 8, lm6)])
              .empty))))
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.enable_directive, 3, lm58)])
              .empty)
            (.node
              (.leaf [(.workgroup_size_attr_1, 4, lm6), (.workgroup_size_attr_2, 4, lm6), (.workgroup_size_attr_3, 4, lm6), (.abbreviation_4_1, 0, lm12), (.abbreviation_4_2, 0, lm12)])
              .empty))
          (.node
            (.node
              (.leaf [(.literal_1, 0, lm5), (.literal_2, 0, lm5), (.literal_3, 0, lm5), (.bool_literal_1, 0, lm5), (.bool_literal_2, 0, lm5), (.int_literal_1, 0, lm5), (.int_literal_2, 0, lm5), (.decimal_int_literal_1, 0, lm5), (.decimal_int_literal_2, 0, lm5), (.hex_int_literal, 0, lm5), (.float_literal_1, 0, lm5), (.float_literal_2, 0, lm5), (.decimal_float_literal_1, 0, lm5), (.decimal_float_literal_2, 0, lm5), (.decimal_float_literal_3, 0, lm5), (.decimal_float_literal_4, 0, lm5), (.decimal_float_literal_5, 0, lm5), (.hex_float_literal_1, 0, lm5), (.hex_float_literal_2, 0, lm5), (.hex_float_literal_3, 0, lm5), (.ident, 0, lm84), (.ident_pattern_token, 0, lm84), (.template_elaborated_ident, 0, lm111), (.primary_expression_1, 0, lm5), (.primary_expression_2, 0, lm5), (.primary_expression_3, 0, lm5), (.primary_expression_4, 0, lm5), (.call_expression, 0, lm5), (.call_phrase, 0, lm5), (.paren_expression, 0, lm5), (.unary_expression_1, 0, lm31), (.unary_expression_2, 0, lm31), (.unary_expression_3, 0, lm31), (.unary_expression_4, 0, lm31), (.unary_expression_5, 0, lm31), (.unary_expression_6, 0, lm31), (.singular_expression, 0, lm31), (.multiplicative_expression_1, 0, lm83), (.multiplicative_expression_2, 0, lm83), (.additive_expression_1, 0, lm82), (.additive_expression_2, 0, lm82), (.shift_expression_1, 0, lm34), (.shift_expression_2, 0, lm34), (.shift_expression_3, 0, lm34), (.relational_expression_6, 2, lm34)])
              .empty)
            (.node
              (.leaf [(.statement_8, 2, lm13)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.ident_pattern_token, 0, 0xc0e5000000000e040008000), (.attribute_1, 1, lm6), (.align_attr, 1, lm6), (.binding_attr, 1, lm6), (.blend_src_attr, 1, lm6), (.builtin_attr_1, 1, lm6), (.builtin_attr_2, 1, lm6), (.const_attr, 1, lm6), (.diagnostic_attr, 1, lm6), (.group_attr, 1, lm6), (.id_attr, 1, lm6), (.interpolate_attr_1, 1, lm6), (.interpolate_attr_2, 1, lm6), (.invariant_attr, 1, lm6), (.location_attr, 1, lm6), (.must_use_attr, 1, lm6), (.size_attr, 1, lm6), (.subgroup_size_attr, 1, lm6), (.workgroup_size_attr_1, 1, lm6), (.workgroup_size_attr_2, 1, lm6), (.workgroup_size_attr_3, 1, lm6), (.vertex_attr, 1, lm6), (.fragment_attr, 1, lm6), (.compute_attr, 1, lm6)])
              .empty)
            (.node
              (.leaf [(.statement_8, 1, lm13)])
              .empty))
          (.node
            (.node
              (.leaf [(.shift_expression_2, 3, lm56)])
              .empty)
            (.node
              (.leaf [(.continuing_statement, 1, lm55), (.continuing_compound_statement, 0, lm55), (.abbreviation_8_1, 0, lm2), (.abbreviation_8_2, 0, lm2)])
              .empty)))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.abbreviation_31_3, 1, lm32)])
              .empty)
            (.node
              (.leaf [(.abbreviation_27_2, 1, lm12)])
              .empty))
          (.node
            (.node
              (.leaf [(.literal_1, 0, lm40), (.literal_2, 0, lm40), (.literal_3, 0, lm40), (.bool_literal_1, 0, lm40), (.bool_literal_2, 0, lm40), (.int_literal_1, 0, lm40), (.int_literal_2, 0, lm40), (.decimal_int_literal_1, 0, lm40), (.decimal_int_literal_2, 0, lm40), (.hex_int_literal, 0, lm40), (.float_literal_1, 0, lm40), (.float_literal_2, 0, lm40), (.decimal_float_literal_1, 0, lm40), (.decimal_float_literal_2, 0, lm40), (.decimal_float_literal_3, 0, lm40), (.decimal_float_literal_4, 0, lm40), (.decimal_float_literal_5, 0, lm40), (.hex_float_literal_1, 0, lm40), (.hex_float_literal_2, 0, lm40), (.hex_float_literal_3, 0, lm40), (.ident, 0, 0x7fffce8001000002), (.ident_pattern_token, 0, 0x7fffce8001000002), (.template_elaborated_ident, 0, 0x7fffce8000000002), (.primary_expression_1, 0, lm40), (.primary_expression_2, 0, lm40), (.primary_expression_3, 0, lm40), (.primary_expression_4, 0, lm40), (.call_expression, 0, lm40), (.call_phrase, 0, lm40), (.paren_expression, 0, lm40), (.component_or_swizzle_specifier_1, 1, lm50), (.unary_expression_1, 0, lm98), (.unary_expression_2, 0, lm98), (.unary_expression_3, 0, lm98), (.unary_expression_4, 0, lm98), (.unary_expression_5, 0, lm98), (.unary_expression_6, 0, lm98), (.singular_expression, 0, lm98), (.multiplicative_expression_1, 0, 0x1fe74c0000000000), (.multiplicative_expression_2, 0, 0x1fe74c0000000000), (.additive_expression_1, 0, 0x1fe40c0000000000), (.additive_expression_2, 0, 0x1fe40c0000000000), (.shift_expression_1, 0, lm139), (.shift_expression_2, 0, lm139), (.shift_expression_3, 0, lm139), (.relational_expression_1, 0, lm96), (.relational_expression_2, 0, lm96), (.relational_expression_3, 0, lm96), (.relational_expression_4, 0, lm96), (.relational_expression_5, 0, lm96), (.relational_expression_6, 0, lm96), (.relational_expression_7, 0, lm96), (.short_circuit_and_expression_1, 0, lm15), (.short_circuit_and_expression_2, 0, lm15), (.short_circuit_or_expression_1, 0, lm16), (.short_circuit_or_expression_2, 0, lm16), (.binary_or_expression_1, 0, lm17), (.binary_or_expression_2, 0, lm17), (.binary_and_expression_1, 0, lm14), (.binary_and_expression_2, 0, lm14), (.binary_xor_expression_1, 0, lm18), (.binary_xor_expression_2, 0, lm18), (.bitwise_expression_1, 0, lm94), (.bitwise_expression_2, 0, lm94), (.bitwise_expression_3, 0, lm94), (.expression_1, 0, lm94), (.expression_2, 0, lm94), (.expression_3, 0, lm94), (.expression_4, 0, lm94)])
              .empty)
            (.node
              (.leaf [(.compound_assignment_operator_3, 1, lm21)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.relational_expression_1, 1, lm34), (.relational_expression_2, 1, lm34), (.relational_expression_3, 1, lm34), (.relational_expression_4, 1, lm34), (.relational_expression_5, 1, lm34), (.relational_expression_6, 1, lm34), (.relational_expression_7, 1, lm34)])
              .empty)
            (.node
              (.leaf [(.core_lhs_expression_3, 1, lm70)])
              .empty))
          (.node
            (.node
              (.leaf [(.template_arg_expression, 1, lm53)])
              .empty)
            (.node
              (.leaf [(.abbreviation_18_2, 1, lm13)])
              .empty))))
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.decimal_float_literal_1, 1, lm4)])
              .empty)
            (.node
              (.leaf [(.param, 2, lm8)])
              .empty))
          (.node
            (.node
              (.leaf [(.group_attr, 2, lm6)])
              .empty)
            (.node
              (.leaf [(.literal_1, 0, lm1), (.literal_2, 0, lm1), (.literal_3, 0, lm1), (.bool_literal_1, 0, lm1), (.bool_literal_2, 0, lm1), (.int_literal_1, 0, lm1), (.int_literal_2, 0, lm1), (.decimal_int_literal_1, 0, lm1), (.decimal_int_literal_2, 0, lm1), (.hex_int_literal, 0, lm1), (.float_literal_1, 0, lm1), (.float_literal_2, 0, lm1), (.decimal_float_literal_1, 0, lm1), (.decimal_float_literal_2, 0, lm1), (.decimal_float_literal_3, 0, lm1), (.decimal_float_literal_4, 0, lm1), (.decimal_float_literal_5, 0, lm1), (.hex_float_literal_1, 0, lm1), (.hex_float_literal_2, 0, lm1), (.hex_float_literal_3, 0, lm1), (.ident, 0, lm66), (.ident_pattern_token, 0, lm66), (.template_elaborated_ident, 0, lm87), (.variable_or_value_statement_3, 3, lm3), (.primary_expression_1, 0, lm1), (.primary_expression_2, 0, lm1), (.primary_expression_3, 0, lm1), (.primary_expression_4, 0, lm1), (.call_expression, 0, lm1), (.call_phrase, 0, lm1), (.paren_expression, 0, lm1), (.unary_expression_1, 0, lm20), (.unary_expression_2, 0, lm20), (.unary_expression_3, 0, lm20), (.unary_expression_4, 0, lm20), (.unary_expression_5, 0, lm20), (.unary_expression_6, 0, lm20), (.singular_expression, 0, lm20), (.multiplicative_expression_1, 0, lm65), (.multiplicative_expression_2, 0, lm65), (.additive_expression_1, 0, lm64), (.additive_expression_2, 0, lm64), (.shift_expression_1, 0, lm38), (.shift_expression_2, 0, lm38), (.shift_expression_3, 0, lm38), (.relational_expression_1, 0, lm19), (.relational_expression_2, 0, lm19), (.relational_expression_3, 0, lm19), (.relational_expression_4, 0, lm19), (.relational_expression_5, 0, lm19), (.relational_expression_6, 0, lm19), (.relational_expression_7, 0, lm19), (.short_circuit_and_expression_1, 0, lm15), (.short_circuit_and_expression_2, 0, lm15), (.short_circuit_or_expression_1, 0, lm16), (.short_circuit_or_expression_2, 0, lm16), (.binary_or_expression_1, 0, lm17), (.binary_or_expression_2, 0, lm17), (.binary_and_expression_1, 0, lm14), (.binary_and_expression_2, 0, lm14), (.binary_xor_expression_1, 0, lm18), (.binary_xor_expression_2, 0, lm18), (.bitwise_expression_1, 0, lm3), (.bitwise_expression_2, 0, lm3), (.bitwise_expression_3, 0, lm3), (.expression_1, 0, lm3), (.expression_2, 0, lm3), (.expression_3, 0, lm3), (.expression_4, 0, lm3)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.attribute_14, 1, lm6)])
              .empty)
            (.node
              (.leaf [(.function_header, 6, lm2)])
              .empty))
          (.node
            (.node
              (.leaf [(.binary_xor_expression_2, 3, lm18), (.bitwise_expression_3, 3, lm69)])
              .empty)
            (.node
              (.leaf [(.loop_statement, 7, lm13)])
              .empty))))))

private def certSub5 : BTree (List (Production × Nat × Nat)) :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.diagnostic_directive, 1, lm58), (.diagnostic_control, 0, lm3)])
              (.leaf [(.break_statement, 1, lm3), (.break_if_statement, 1, lm55)]))
            (.node
              (.leaf [(.attribute_1, 3, lm6)])
              .empty))
          (.node
            (.node
              (.leaf [(.optionally_typed_ident, 2, lm61)])
              .empty)
            (.node
              (.leaf [(.workgroup_size_attr_1, 6, lm6)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.int_literal_1, 1, lm4)])
              .empty)
            (.node
              (.leaf [(.compound_statement, 4, lm135)])
              .empty))
          (.node
            (.node
              (.leaf [(.compound_statement, 1, lm135), (.attribute_1, 0, lm2), (.attribute_2, 0, lm2), (.attribute_3, 0, lm2), (.attribute_4, 0, lm2), (.attribute_5, 0, lm2), (.attribute_6, 0, lm2), (.attribute_7, 0, lm2), (.attribute_8, 0, lm2), (.attribute_9, 0, lm2), (.attribute_10, 0, lm2), (.attribute_11, 0, lm2), (.attribute_12, 0, lm2), (.attribute_13, 0, lm2), (.attribute_14, 0, lm2), (.attribute_15, 0, lm2), (.attribute_16, 0, lm2), (.attribute_17, 0, lm2), (.attribute_18, 0, lm2), (.attribute_19, 0, lm2), (.align_attr, 0, lm2), (.binding_attr, 0, lm2), (.blend_src_attr, 0, lm2), (.builtin_attr_1, 0, lm2), (.builtin_attr_2, 0, lm2), (.const_attr, 0, lm2), (.diagnostic_attr, 0, lm2), (.group_attr, 0, lm2), (.id_attr, 0, lm2), (.interpolate_attr_1, 0, lm2), (.interpolate_attr_2, 0, lm2), (.invariant_attr, 0, lm2), (.location_attr, 0, lm2), (.must_use_attr, 0, lm2), (.size_attr, 0, lm2), (.subgroup_size_attr, 0, lm2), (.workgroup_size_attr_1, 0, lm2), (.workgroup_size_attr_2, 0, lm2), (.workgroup_size_attr_3, 0, lm2), (.vertex_attr, 0, lm2), (.fragment_attr, 0, lm2), (.compute_attr, 0, lm2), (.abbreviation_8_2, 1, lm2)])
              .empty)
            (.node
              (.leaf [(.variable_or_value_statement_3, 4, lm3)])
              .empty))))
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.language_extension_list, 2, lm3), (.abbreviation_4_1, 0, lm3), (.abbreviation_4_2, 0, lm3), (.abbreviation_6_2, 1, lm52), (.abbreviation_34, 0, lm52)])
              .empty)
            (.node
              (.leaf [(.ident, 0, lm85), (.ident_pattern_token, 0, lm85), (.template_elaborated_ident, 0, lm63), (.variable_or_value_statement_1, 0, lm3), (.variable_or_value_statement_2, 0, lm3), (.variable_or_value_statement_3, 0, lm3), (.variable_or_value_statement_4, 0, lm3), (.variable_decl, 0, lm61), (.call_expression, 0, lm59), (.call_phrase, 0, lm121), (.lhs_expression_1, 0, lm71), (.lhs_expression_2, 0, lm71), (.lhs_expression_3, 0, lm71), (.core_lhs_expression_1, 0, lm59), (.core_lhs_expression_2, 0, lm59), (.core_lhs_expression_3, 0, lm59), (.compound_statement, 0, lm29), (.compound_statement, 3, lm135), (.assignment_statement_1, 0, lm3), (.assignment_statement_2, 0, lm3), (.increment_statement, 0, lm3), (.decrement_statement, 0, lm3), (.if_statement, 0, lm29), (.switch_statement, 0, lm29), (.loop_statement, 0, lm29), (.for_statement, 0, lm29), (.while_statement, 0, lm29), (.break_statement, 0, lm3), (.continue_statement, 0, lm3), (.return_statement, 0, lm3), (.func_call_statement, 0, lm3), (.statement_1, 0, lm29), (.statement_2, 0, lm29), (.statement_3, 0, lm29), (.statement_4, 0, lm29), (.statement_5, 0, lm29), (.statement_6, 0, lm29), (.statement_7, 0, lm29), (.statement_8, 0, lm29), (.statement_9, 0, lm29), (.statement_10, 0, lm29), (.statement_11, 0, lm29), (.statement_12, 0, lm29), (.statement_13, 0, lm29), (.statement_14, 0, lm29), (.statement_15, 0, lm29), (.variable_updating_statement_1, 0, lm3), (.variable_updating_statement_2, 0, lm3), (.variable_updating_statement_3, 0, lm3), (.const_assert, 0, lm3), (.assert_statement, 0, lm3), (.abbreviation_8_1, 0, lm28), (.abbreviation_8_2, 0, lm28), (.abbreviation_15_2, 1, lm29)])
              .empty))
          (.node
            (.node
              (.leaf [(.literal_1, 0, lm5), (.literal_2, 0, lm5), (.literal_3, 0, lm5), (.bool_literal_1, 0, lm5), (.bool_literal_2, 0, lm5), (.int_literal_1, 0, lm5), (.int_literal_2, 0, lm5), (.decimal_int_literal_1, 0, lm5), (.decimal_int_literal_2, 0, lm5), (.hex_int_literal, 0, lm5), (.float_literal_1, 0, lm5), (.float_literal_2, 0, lm5), (.decimal_float_literal_1, 0, lm5), (.decimal_float_literal_2, 0, lm5), (.decimal_float_literal_3, 0, lm5), (.decimal_float_literal_4, 0, lm5), (.decimal_float_literal_5, 0, lm5), (.hex_float_literal_1, 0, lm5), (.hex_float_literal_2, 0, lm5), (.hex_float_literal_3, 0, lm5), (.ident, 0, lm84), (.ident_pattern_token, 0, lm84), (.template_elaborated_ident, 0, lm111), (.primary_expression_1, 0, lm5), (.primary_expression_2, 0, lm5), (.primary_expression_3, 0, lm5), (.primary_expression_4, 0, lm5), (.call_expression, 0, lm5), (.call_phrase, 0, lm5), (.paren_expression, 0, lm5), (.unary_expression_1, 0, lm31), (.unary_expression_2, 0, lm31), (.unary_expression_3, 0, lm31), (.unary_expression_4, 0, lm31), (.unary_expression_5, 0, lm31), (.unary_expression_6, 0, lm31), (.singular_expression, 0, lm31), (.multiplicative_expression_1, 0, lm83), (.multiplicative_expression_2, 0, lm83), (.additive_expression_1, 0, lm82), (.additive_expression_2, 0, lm82), (.shift_expression_1, 0, lm34), (.shift_expression_2, 0, lm34), (.shift_expression_3, 0, lm34), (.relational_expression_7, 2, lm34)])
              .empty)
            (.node
              (.leaf [(.statement_13, 2, lm13)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.global_variable_decl, 2, lm3), (.abbreviation_11_1, 0, lm3), (.abbreviation_11_2, 0, lm3), (.abbreviation_37, 0, lm3)])
              .empty)
            (.node
              (.leaf [(.abbreviation_15_2, 2, lm13)])
              .empty))
          (.node
            (.node
              (.leaf [(.shift_expression_3, 3, lm56)])
              .empty)
            (.node
              (.leaf [(.abbreviation_22_2, 1, lm55)])
              .empty)))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.ident, 0, lm136), (.ident_pattern_token, 0, lm136), (.struct_decl, 1, lm32)])
              .empty)
            (.node
              (.leaf [(.param_list, 1, lm12), (.abbreviation_29_1, 0, lm8), (.abbreviation_29_2, 0, lm8)])
              .empty))
          (.node
            (.node
              (.leaf [(.abbreviation_14_2, 1, lm50)])
              .empty)
            (.node
              (.leaf [(.compound_assignment_operator_4, 1, lm21)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.short_circuit_and_expression_1, 1, lm15), (.short_circuit_or_expression_1, 1, lm16), (.expression_1, 1, lm69)])
              .empty)
            (.node
              (.leaf [(.call_expression, 1, lm59), (.func_call_statement, 1, lm35)])
              .empty))
          (.node
            (.node
              (.leaf [(.abbreviation_12_2, 1, lm12)])
              .empty)
            (.node
              (.leaf [(.if_statement, 4, lm13)])
              .empty))))
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.decimal_float_literal_2, 1, lm4)])
              .empty)
            (.node
              (.leaf [(.function_header, 5, lm2), (.abbreviation_28_1, 0, lm2), (.abbreviation_28_2, 0, lm2), (.abbreviation_40, 0, lm2)])
              .empty))
          (.node
            (.node
              (.leaf [(.id_attr, 2, lm6)])
              .empty)
            (.node
              (.leaf [(.literal_1, 0, lm1), (.literal_2, 0, lm1), (.literal_3, 0, lm1), (.bool_literal_1, 0, lm1), (.bool_literal_2, 0, lm1), (.int_literal_1, 0, lm1), (.int_literal_2, 0, lm1), (.decimal_int_literal_1, 0, lm1), (.decimal_int_literal_2, 0, lm1), (.hex_int_literal, 0, lm1), (.float_literal_1, 0, lm1), (.float_literal_2, 0, lm1), (.decimal_float_literal_1, 0, lm1), (.decimal_float_literal_2, 0, lm1), (.decimal_float_literal_3, 0, lm1), (.decimal_float_literal_4, 0, lm1), (.decimal_float_literal_5, 0, lm1), (.hex_float_literal_1, 0, lm1), (.hex_float_literal_2, 0, lm1), (.hex_float_literal_3, 0, lm1), (.ident, 0, lm66), (.ident_pattern_token, 0, lm66), (.template_elaborated_ident, 0, lm87), (.variable_or_value_statement_4, 3, lm3), (.primary_expression_1, 0, lm1), (.primary_expression_2, 0, lm1), (.primary_expression_3, 0, lm1), (.primary_expression_4, 0, lm1), (.call_expression, 0, lm1), (.call_phrase, 0, lm1), (.paren_expression, 0, lm1), (.unary_expression_1, 0, lm20), (.unary_expression_2, 0, lm20), (.unary_expression_3, 0, lm20), (.unary_expression_4, 0, lm20), (.unary_expression_5, 0, lm20), (.unary_expression_6, 0, lm20), (.singular_expression, 0, lm20), (.multiplicative_expression_1, 0, lm65), (.multiplicative_expression_2, 0, lm65), (.additive_expression_1, 0, lm64), (.additive_expression_2, 0, lm64), (.shift_expression_1, 0, lm38), (.shift_expression_2, 0, lm38), (.shift_expression_3, 0, lm38), (.relational_expression_1, 0, lm19), (.relational_expression_2, 0, lm19), (.relational_expression_3, 0, lm19), (.relational_expression_4, 0, lm19), (.relational_expression_5, 0, lm19), (.relational_expression_6, 0, lm19), (.relational_expression_7, 0, lm19), (.short_circuit_and_expression_1, 0, lm15), (.short_circuit_and_expression_2, 0, lm15), (.short_circuit_or_expression_1, 0, lm16), (.short_circuit_or_expression_2, 0, lm16), (.binary_or_expression_1, 0, lm17), (.binary_or_expression_2, 0, lm17), (.binary_and_expression_1, 0, lm14), (.binary_and_expression_2, 0, lm14), (.binary_xor_expression_1, 0, lm18), (.binary_xor_expression_2, 0, lm18), (.bitwise_expression_1, 0, lm3), (.bitwise_expression_2, 0, lm3), (.bitwise_expression_3, 0, lm3), (.expression_1, 0, lm3), (.expression_2, 0, lm3), (.expression_3, 0, lm3), (.expression_4, 0, lm3)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.attribute_16, 1, lm6)])
              .empty)
            (.node
              (.leaf [(.abbreviation_28_2, 1, lm2)])
              .empty))
          (.node
            (.node
              (.leaf [(.variable_decl, 3, lm61)])
              .empty)
            (.node
              (.leaf [(.ident, 0, lm85), (.ident_pattern_token, 0, lm85), (.template_elaborated_ident, 0, lm63), (.call_expression, 0, lm59), (.call_phrase, 0, lm70), (.lhs_expression_1, 0, lm71), (.lhs_expression_2, 0, lm71), (.lhs_expression_3, 0, lm71), (.core_lhs_expression_1, 0, lm59), (.core_lhs_expression_2, 0, lm59), (.core_lhs_expression_3, 0, lm59), (.assignment_statement_1, 0, lm12), (.assignment_statement_2, 0, lm12), (.increment_statement, 0, lm12), (.decrement_statement, 0, lm12), (.for_header, 4, lm12), (.for_update_1, 0, lm12), (.for_update_2, 0, lm12), (.func_call_statement, 0, lm12), (.variable_updating_statement_1, 0, lm12), (.variable_updating_statement_2, 0, lm12), (.variable_updating_statement_3, 0, lm12), (.abbreviation_25_1, 0, lm12), (.abbreviation_25_2, 0, lm12)])
              .empty))))))

private def certSub6 : BTree (List (Production × Nat × Nat)) :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.abbreviation_1_2, 2, lm58)])
              (.leaf [(.abbreviation_26_2, 1, lm55)]))
            (.node
              (.leaf [(.abbreviation_37, 2, lm3)])
              .empty))
          (.node
            (.node
              (.leaf [(.abbreviation_10_2, 1, lm61)])
              .empty)
            (.node
              (.leaf [(.variable_or_value_statement_3, 2, lm3)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.int_literal_2, 1, lm4)])
              .empty)
            (.node
              (.leaf [(.ident, 0, lm107), (.ident_pattern_token, 0, lm107), (.variable_or_value_statement_3, 1, lm3), (.optionally_typed_ident, 0, lm93)])
              .empty))
          (.node
            (.node
              (.leaf [(.abbreviation_33, 2, lm52)])
              .empty)
            (.node
              (.leaf [(.variable_or_value_statement_4, 4, lm3)])
              .empty))))
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.requires_directive, 3, lm58)])
              .empty)
            (.node
              (.leaf [(.diagnostic_control, 6, lm109)])
              .empty))
          (.node
            (.node
              (.leaf [(.literal_1, 0, lm43), (.literal_2, 0, lm43), (.literal_3, 0, lm43), (.bool_literal_1, 0, lm43), (.bool_literal_2, 0, lm43), (.int_literal_1, 0, lm43), (.int_literal_2, 0, lm43), (.decimal_int_literal_1, 0, lm43), (.decimal_int_literal_2, 0, lm43), (.hex_int_literal, 0, lm43), (.float_literal_1, 0, lm43), (.float_literal_2, 0, lm43), (.decimal_float_literal_1, 0, lm43), (.decimal_float_literal_2, 0, lm43), (.decimal_float_literal_3, 0, lm43), (.decimal_float_literal_4, 0, lm43), (.decimal_float_literal_5, 0, lm43), (.hex_float_literal_1, 0, lm43), (.hex_float_literal_2, 0, lm43), (.hex_float_literal_3, 0, lm43), (.ident, 0, 0x1080000000fff4f8143000003), (.ident_pattern_token, 0, 0x1080000000fff4f8143000003), (.template_elaborated_ident, 0, 0x1080000000fff4f8142000003), (.primary_expression_1, 0, lm43), (.primary_expression_2, 0, lm43), (.primary_expression_3, 0, lm43), (.primary_expression_4, 0, lm43), (.call_expression, 0, lm43), (.call_phrase, 0, lm43), (.paren_expression, 0, lm43), (.unary_expression_1, 0, lm102), (.unary_expression_2, 0, lm102), (.unary_expression_3, 0, lm102), (.unary_expression_4, 0, lm102), (.unary_expression_5, 0, lm102), (.unary_expression_6, 0, lm102), (.singular_expression, 0, lm102), (.multiplicative_expression_1, 0, 0x1080000000fe74d0142000001), (.multiplicative_expression_2, 0, 0x1080000000fe74d0142000001), (.additive_expression_1, 0, 0x1080000000fe40d0142000001), (.additive_expression_2, 0, 0x1080000000fe40d0142000001), (.shift_expression_1, 0, lm143), (.shift_expression_2, 0, lm143), (.shift_expression_3, 0, lm143), (.relational_expression_1, 0, lm101), (.relational_expression_2, 0, lm101), (.relational_expression_3, 0, lm101), (.relational_expression_4, 0, lm101), (.relational_expression_5, 0, lm101), (.relational_expression_6, 0, lm101), (.relational_expression_7, 0, lm101), (.short_circuit_and_expression_2, 2, lm15), (.expression_3, 2, lm69)])
              .empty)
            (.node
              (.leaf [(.statement_15, 2, lm13)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.compound_statement, 0, lm32), (.function_decl, 2, lm32), (.abbreviation_8_1, 0, lm2), (.abbreviation_8_2, 0, lm2)])
              .empty)
            (.node
              (.leaf [(.statement_13, 1, lm13)])
              .empty))
          (.node
            (.node
              (.leaf [(.multiplicative_expression_2, 3, lm57)])
              .empty)
            (.node
              (.leaf [(.loop_statement, 6, lm13)])
              .empty)))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.ident, 0, lm93), (.ident_pattern_token, 0, lm93), (.type_alias_decl, 1, lm3)])
              .empty)
            (.node
              (.leaf [(.ident, 0, lm92), (.ident_pattern_token, 0, lm92), (.param, 1, lm8), (.attribute_1, 0, lm7), (.attribute_2, 0, lm7), (.attribute_3, 0, lm7), (.attribute_4, 0, lm7), (.attribute_5, 0, lm7), (.attribute_6, 0, lm7), (.attribute_7, 0, lm7), (.attribute_8, 0, lm7), (.attribute_9, 0, lm7), (.attribute_10, 0, lm7), (.attribute_11, 0, lm7), (.attribute_12, 0, lm7), (.attribute_13, 0, lm7), (.attribute_14, 0, lm7), (.attribute_15, 0, lm7), (.attribute_16, 0, lm7), (.attribute_17, 0, lm7), (.attribute_18, 0, lm7), (.attribute_19, 0, lm7), (.align_attr, 0, lm7), (.binding_attr, 0, lm7), (.blend_src_attr, 0, lm7), (.builtin_attr_1, 0, lm7), (.builtin_attr_2, 0, lm7), (.const_attr, 0, lm7), (.diagnostic_attr, 0, lm7), (.group_attr, 0, lm7), (.id_attr, 0, lm7), (.interpolate_attr_1, 0, lm7), (.interpolate_attr_2, 0, lm7), (.invariant_attr, 0, lm7), (.location_attr, 0, lm7), (.must_use_attr, 0, lm7), (.size_attr, 0, lm7), (.subgroup_size_attr, 0, lm7), (.workgroup_size_attr_1, 0, lm7), (.workgroup_size_attr_2, 0, lm7), (.workgroup_size_attr_3, 0, lm7), (.vertex_attr, 0, lm7), (.fragment_attr, 0, lm7), (.compute_attr, 0, lm7), (.abbreviation_8_2, 1, lm7)])
              .empty))
          (.node
            (.node
              (.leaf [(.singular_expression, 2, lm27)])
              .empty)
            (.node
              (.leaf [(.compound_assignment_operator_5, 1, lm21)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.short_circuit_and_expression_2, 1, lm15), (.expression_3, 1, lm69)])
              .empty)
            (.node
              (.leaf [(.assignment_statement_1, 1, lm35), (.compound_assignment_operator_1, 0, lm21), (.compound_assignment_operator_2, 0, lm21), (.compound_assignment_operator_3, 0, lm21), (.compound_assignment_operator_4, 0, lm21), (.compound_assignment_operator_5, 0, lm21), (.compound_assignment_operator_6, 0, lm21), (.compound_assignment_operator_7, 0, lm21), (.compound_assignment_operator_8, 0, lm21), (.compound_assignment_operator_9, 0, lm21), (.compound_assignment_operator_10, 0, lm21), (.increment_statement, 1, lm35), (.decrement_statement, 1, lm35), (.abbreviation_16_1, 0, lm21), (.abbreviation_16_2, 0, lm21)])
              .empty))
          (.node
            (.node
              (.leaf [(.expression_comma_list, 1, lm12), (.abbreviation_13_1, 0, lm8), (.abbreviation_13_2, 0, lm8)])
              .empty)
            (.node
              (.leaf [(.workgroup_size_attr_3, 9, lm6)])
              .empty))))
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.decimal_float_literal_3, 1, lm4)])
              .empty)
            (.node
              (.leaf [(.align_attr, 5, lm6)])
              .empty))
          (.node
            (.node
              (.leaf [(.interpolate_attr_1, 2, lm6), (.interpolate_attr_2, 2, lm6)])
              .empty)
            (.node
              (.leaf [(.core_lhs_expression_2, 3, lm70)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.attribute_15, 1, lm6)])
              .empty)
            (.node
              (.leaf [(.align_attr, 6, lm6)])
              .empty))
          (.node
            (.node
              (.leaf [(.global_value_decl_2, 4, lm3)])
              .empty)
            (.node
              (.leaf [(.else_if_clause, 4, lm72)])
              .empty))))))

private def certSub7 : BTree (List (Production × Nat × Nat)) :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.global_directive_2, 1, lm58)])
              (.leaf [(.continuing_compound_statement, 4, lm55)]))
            (.node
              (.leaf [(.compound_statement, 2, lm135), (.abbreviation_15_1, 0, lm29), (.abbreviation_15_2, 0, lm29)])
              .empty))
          (.node
            (.node
              (.leaf [(.literal_1, 0, lm1), (.literal_2, 0, lm1), (.literal_3, 0, lm1), (.bool_literal_1, 0, lm1), (.bool_literal_2, 0, lm1), (.int_literal_1, 0, lm1), (.int_literal_2, 0, lm1), (.decimal_int_literal_1, 0, lm1), (.decimal_int_literal_2, 0, lm1), (.hex_int_literal, 0, lm1), (.float_literal_1, 0, lm1), (.float_literal_2, 0, lm1), (.decimal_float_literal_1, 0, lm1), (.decimal_float_literal_2, 0, lm1), (.decimal_float_literal_3, 0, lm1), (.decimal_float_literal_4, 0, lm1), (.decimal_float_literal_5, 0, lm1), (.hex_float_literal_1, 0, lm1), (.hex_float_literal_2, 0, lm1), (.hex_float_literal_3, 0, lm1), (.ident, 0, lm66), (.ident_pattern_token, 0, lm66), (.template_elaborated_ident, 0, lm87), (.global_value_decl_1, 3, lm3), (.primary_expression_1, 0, lm1), (.primary_expression_2, 0, lm1), (.primary_expression_3, 0, lm1), (.primary_expression_4, 0, lm1), (.call_expression, 0, lm1), (.call_phrase, 0, lm1), (.paren_expression, 0, lm1), (.unary_expression_1, 0, lm20), (.unary_expression_2, 0, lm20), (.unary_expression_3, 0, lm20), (.unary_expression_4, 0, lm20), (.unary_expression_5, 0, lm20), (.unary_expression_6, 0, lm20), (.singular_expression, 0, lm20), (.multiplicative_expression_1, 0, lm65), (.multiplicative_expression_2, 0, lm65), (.additive_expression_1, 0, lm64), (.additive_expression_2, 0, lm64), (.shift_expression_1, 0, lm38), (.shift_expression_2, 0, lm38), (.shift_expression_3, 0, lm38), (.relational_expression_1, 0, lm19), (.relational_expression_2, 0, lm19), (.relational_expression_3, 0, lm19), (.relational_expression_4, 0, lm19), (.relational_expression_5, 0, lm19), (.relational_expression_6, 0, lm19), (.relational_expression_7, 0, lm19), (.short_circuit_and_expression_1, 0, lm15), (.short_circuit_and_expression_2, 0, lm15), (.short_circuit_or_expression_1, 0, lm16), (.short_circuit_or_expression_2, 0, lm16), (.binary_or_expression_1, 0, lm17), (.binary_or_expression_2, 0, lm17), (.binary_and_expression_1, 0, lm14), (.binary_and_expression_2, 0, lm14), (.binary_xor_expression_1, 0, lm18), (.binary_xor_expression_2, 0, lm18), (.bitwise_expression_1, 0, lm3), (.bitwise_expression_2, 0, lm3), (.bitwise_expression_3, 0, lm3), (.expression_1, 0, lm3), (.expression_2, 0, lm3), (.expression_3, 0, lm3), (.expression_4, 0, lm3)])
              .empty)
            (.node
              (.leaf [(.variable_or_value_statement_4, 2, lm3)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.literal_2, 1, lm4)])
              .empty)
            (.node
              (.leaf [(.ident, 0, lm107), (.ident_pattern_token, 0, lm107), (.variable_or_value_statement_4, 1, lm3), (.optionally_typed_ident, 0, lm93)])
              .empty))
          (.node
            (.node
              (.leaf [(.abbreviation_34, 2, lm52)])
              .empty)
            (.node
              (.leaf [(.if_clause, 3, lm72)])
              .empty))))
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.severity_control_name, 1, lm67)])
              .empty)
            (.node
              (.leaf [(.diagnostic_rule_name_2, 3, lm8)])
              .empty))
          (.node
            (.node
              (.leaf [(.literal_1, 0, lm44), (.literal_2, 0, lm44), (.literal_3, 0, lm44), (.bool_literal_1, 0, lm44), (.bool_literal_2, 0, lm44), (.int_literal_1, 0, lm44), (.int_literal_2, 0, lm44), (.decimal_int_literal_1, 0, lm44), (.decimal_int_literal_2, 0, lm44), (.hex_int_literal, 0, lm44), (.float_literal_1, 0, lm44), (.float_literal_2, 0, lm44), (.decimal_float_literal_1, 0, lm44), (.decimal_float_literal_2, 0, lm44), (.decimal_float_literal_3, 0, lm44), (.decimal_float_literal_4, 0, lm44), (.decimal_float_literal_5, 0, lm44), (.hex_float_literal_1, 0, lm44), (.hex_float_literal_2, 0, lm44), (.hex_float_literal_3, 0, lm44), (.ident, 0, 0x10800000017ff4f8143000003), (.ident_pattern_token, 0, 0x10800000017ff4f8143000003), (.template_elaborated_ident, 0, 0x10800000017ff4f8142000003), (.primary_expression_1, 0, lm44), (.primary_expression_2, 0, lm44), (.primary_expression_3, 0, lm44), (.primary_expression_4, 0, lm44), (.call_expression, 0, lm44), (.call_phrase, 0, lm44), (.paren_expression, 0, lm44), (.unary_expression_1, 0, lm104), (.unary_expression_2, 0, lm104), (.unary_expression_3, 0, lm104), (.unary_expression_4, 0, lm104), (.unary_expression_5, 0, lm104), (.unary_expression_6, 0, lm104), (.singular_expression, 0, lm104), (.multiplicative_expression_1, 0, 0x10800000017e74d0142000001), (.multiplicative_expression_2, 0, 0x10800000017e74d0142000001), (.additive_expression_1, 0, 0x10800000017e40d0142000001), (.additive_expression_2, 0, 0x10800000017e40d0142000001), (.shift_expression_1, 0, lm144), (.shift_expression_2, 0, lm144), (.shift_expression_3, 0, lm144), (.relational_expression_1, 0, lm103), (.relational_expression_2, 0, lm103), (.relational_expression_3, 0, lm103), (.relational_expression_4, 0, lm103), (.relational_expression_5, 0, lm103), (.relational_expression_6, 0, lm103), (.relational_expression_7, 0, lm103), (.short_circuit_or_expression_2, 2, lm16), (.expression_2, 2, lm69)])
              .empty)
            (.node
              (.leaf [(.literal_1, 0, lm9), (.literal_2, 0, lm9), (.literal_3, 0, lm9), (.bool_literal_1, 0, lm9), (.bool_literal_2, 0, lm9), (.int_literal_1, 0, lm9), (.int_literal_2, 0, lm9), (.decimal_int_literal_1, 0, lm9), (.decimal_int_literal_2, 0, lm9), (.hex_int_literal, 0, lm9), (.float_literal_1, 0, lm9), (.float_literal_2, 0, lm9), (.decimal_float_literal_1, 0, lm9), (.decimal_float_literal_2, 0, lm9), (.decimal_float_literal_3, 0, lm9), (.decimal_float_literal_4, 0, lm9), (.decimal_float_literal_5, 0, lm9), (.hex_float_literal_1, 0, lm9), (.hex_float_literal_2, 0, lm9), (.hex_float_literal_3, 0, lm9), (.ident, 0, lm90), (.ident_pattern_token, 0, lm90), (.template_elaborated_ident, 0, lm124), (.primary_expression_1, 0, lm9), (.primary_expression_2, 0, lm9), (.primary_expression_3, 0, lm9), (.primary_expression_4, 0, lm9), (.call_expression, 0, lm9), (.call_phrase, 0, lm9), (.paren_expression, 0, lm9), (.unary_expression_1, 0, lm37), (.unary_expression_2, 0, lm37), (.unary_expression_3, 0, lm37), (.unary_expression_4, 0, lm37), (.unary_expression_5, 0, lm37), (.unary_expression_6, 0, lm37), (.singular_expression, 0, lm37), (.multiplicative_expression_1, 0, lm89), (.multiplicative_expression_2, 0, lm89), (.additive_expression_1, 0, lm88), (.additive_expression_2, 0, lm88), (.shift_expression_1, 0, lm81), (.shift_expression_2, 0, lm81), (.shift_expression_3, 0, lm81), (.relational_expression_1, 0, lm36), (.relational_expression_2, 0, lm36), (.relational_expression_3, 0, lm36), (.relational_expression_4, 0, lm36), (.relational_expression_5, 0, lm36), (.relational_expression_6, 0, lm36), (.relational_expression_7, 0, lm36), (.short_circuit_and_expression_1, 0, lm15), (.short_circuit_and_expression_2, 0, lm15), (.short_circuit_or_expression_1, 0, lm16), (.short_circuit_or_expression_2, 0, lm16), (.binary_or_expression_1, 0, lm17), (.binary_or_expression_2, 0, lm17), (.binary_and_expression_1, 0, lm14), (.binary_and_expression_2, 0, lm14), (.binary_xor_expression_1, 0, lm18), (.binary_xor_expression_2, 0, lm18), (.bitwise_expression_1, 0, lm2), (.bitwise_expression_2, 0, lm2), (.bitwise_expression_3, 0, lm2), (.expression_1, 0, lm2), (.expression_2, 0, lm2), (.expression_3, 0, lm2), (.expression_4, 0, lm2), (.if_clause, 1, lm72)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.abbreviation_8_2, 2, lm6)])
              .empty)
            (.node
              (.leaf [(.assert_statement, 1, lm3)])
              .empty))
          (.node
            (.node
              (.leaf [(.multiplicative_expression_1, 1, lm57)])
              .empty)
            (.node
              (.leaf [(.for_statement, 6, lm13)])
              .empty)))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.ident, 0, lm107), (.ident_pattern_token, 0, lm107), (.optionally_typed_ident, 0, lm93), (.global_value_decl_1, 1, lm3)])
              .empty)
            (.node
              (.leaf [(.function_header, 4, lm2)])
              .empty))
          (.node
            (.node
              (.leaf [(.literal_1, 0, lm24), (.literal_2, 0, lm24), (.literal_3, 0, lm24), (.bool_literal_1, 0, lm24), (.bool_literal_2, 0, lm24), (.int_literal_1, 0, lm24), (.int_literal_2, 0, lm24), (.decimal_int_literal_1, 0, lm24), (.decimal_int_literal_2, 0, lm24), (.hex_int_literal, 0, lm24), (.float_literal_1, 0, lm24), (.float_literal_2, 0, lm24), (.decimal_float_literal_1, 0, lm24), (.decimal_float_literal_2, 0, lm24), (.decimal_float_literal_3, 0, lm24), (.decimal_float_literal_4, 0, lm24), (.decimal_float_literal_5, 0, lm24), (.hex_float_literal_1, 0, lm24), (.hex_float_literal_2, 0, lm24), (.hex_float_literal_3, 0, lm24), (.ident, 0, lm128), (.ident_pattern_token, 0, lm128), (.template_elaborated_ident, 0, 0x1080000001fe0078142000003), (.primary_expression_1, 0, lm24), (.primary_expression_2, 0, lm24), (.primary_expression_3, 0, lm24), (.primary_expression_4, 0, lm24), (.call_expression, 0, lm24), (.call_phrase, 0, lm24), (.paren_expression, 0, lm24), (.unary_expression_1, 0, lm56), (.unary_expression_2, 0, lm56), (.unary_expression_3, 0, lm56), (.unary_expression_4, 0, lm56), (.unary_expression_5, 0, lm56), (.unary_expression_6, 0, lm56), (.singular_expression, 0, lm56), (.shift_expression_2, 2, lm56)])
              .empty)
            (.node
              (.leaf [(.compound_assignment_operator_6, 1, lm21)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.short_circuit_or_expression_2, 1, lm16), (.expression_2, 1, lm69)])
              .empty)
            (.node
              (.leaf [(.component_or_swizzle_specifier_1, 0, lm68), (.component_or_swizzle_specifier_2, 0, lm68), (.component_or_swizzle_specifier_3, 0, lm68), (.lhs_expression_1, 1, lm68), (.abbreviation_14_1, 0, lm68), (.abbreviation_14_2, 0, lm68)])
              .empty))
          (.node
            (.node
              (.leaf [(.argument_expression_list, 2, lm145)])
              .empty)
            (.node
              (.leaf [(.switch_body, 2, lm13), (.switch_clause_1, 0, lm51), (.switch_clause_2, 0, lm51), (.case_clause, 0, lm51), (.default_alone_clause, 0, lm51), (.abbreviation_19_1, 0, lm51), (.abbreviation_19_2, 0, lm51)])
              .empty))))
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.decimal_float_literal_4, 1, lm4)])
              .empty)
            (.node
              (.leaf [(.binding_attr, 5, lm6)])
              .empty))
          (.node
            (.node
              (.leaf [(.invariant_attr, 2, lm6)])
              .empty)
            (.node
              (.leaf [(.assignment_statement_2, 3, lm35)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.attribute_17, 1, lm6)])
              .empty)
            (.node
              (.leaf [(.binding_attr, 6, lm6)])
              .empty))
          (.node
            (.node
              (.leaf [(.function_header, 3, lm2), (.param_list, 0, lm12), (.param, 0, lm8), (.abbreviation_8_1, 0, lm7), (.abbreviation_8_2, 0, lm7), (.abbreviation_27_1, 0, lm12), (.abbreviation_27_2, 0, lm12)])
              .empty)
            (.node
              (.leaf [(.compound_statement, 0, lm51), (.case_clause, 3, lm51), (.abbreviation_8_1, 0, lm2), (.abbreviation_8_2, 0, lm2)])
              .empty))))))

private def certSub8 : BTree (List (Production × Nat × Nat)) :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.global_directive_3, 1, lm58)])
              (.leaf [(.literal_1, 0, lm1), (.literal_2, 0, lm1), (.literal_3, 0, lm1), (.bool_literal_1, 0, lm1), (.bool_literal_2, 0, lm1), (.int_literal_1, 0, lm1), (.int_literal_2, 0, lm1), (.decimal_int_literal_1, 0, lm1), (.decimal_int_literal_2, 0, lm1), (.hex_int_literal, 0, lm1), (.float_literal_1, 0, lm1), (.float_literal_2, 0, lm1), (.decimal_float_literal_1, 0, lm1), (.decimal_float_literal_2, 0, lm1), (.decimal_float_literal_3, 0, lm1), (.decimal_float_literal_4, 0, lm1), (.decimal_float_literal_5, 0, lm1), (.hex_float_literal_1, 0, lm1), (.hex_float_literal_2, 0, lm1), (.hex_float_literal_3, 0, lm1), (.ident, 0, lm66), (.ident_pattern_token, 0, lm66), (.template_elaborated_ident, 0, lm87), (.primary_expression_1, 0, lm1), (.primary_expression_2, 0, lm1), (.primary_expression_3, 0, lm1), (.primary_expression_4, 0, lm1), (.call_expression, 0, lm1), (.call_phrase, 0, lm1), (.paren_expression, 0, lm1), (.unary_expression_1, 0, lm20), (.unary_expression_2, 0, lm20), (.unary_expression_3, 0, lm20), (.unary_expression_4, 0, lm20), (.unary_expression_5, 0, lm20), (.unary_expression_6, 0, lm20), (.singular_expression, 0, lm20), (.multiplicative_expression_1, 0, lm65), (.multiplicative_expression_2, 0, lm65), (.additive_expression_1, 0, lm64), (.additive_expression_2, 0, lm64), (.shift_expression_1, 0, lm38), (.shift_expression_2, 0, lm38), (.shift_expression_3, 0, lm38), (.relational_expression_1, 0, lm19), (.relational_expression_2, 0, lm19), (.relational_expression_3, 0, lm19), (.relational_expression_4, 0, lm19), (.relational_expression_5, 0, lm19), (.relational_expression_6, 0, lm19), (.relational_expression_7, 0, lm19), (.short_circuit_and_expression_1, 0, lm15), (.short_circuit_and_expression_2, 0, lm15), (.short_circuit_or_expression_1, 0, lm16), (.short_circuit_or_expression_2, 0, lm16), (.binary_or_expression_1, 0, lm17), (.binary_or_expression_2, 0, lm17), (.binary_and_expression_1, 0, lm14), (.binary_and_expression_2, 0, lm14), (.binary_xor_expression_1, 0, lm18), (.binary_xor_expression_2, 0, lm18), (.bitwise_expression_1, 0, lm3), (.bitwise_expression_2, 0, lm3), (.bitwise_expression_3, 0, lm3), (.expression_1, 0, lm3), (.expression_2, 0, lm3), (.expression_3, 0, lm3), (.expression_4, 0, lm3), (.break_if_statement, 2, lm55)]))
            (.node
              (.leaf [(.abbreviation_4_2, 1, lm12)])
              .empty))
          (.node
            (.node
              (.leaf [(.paren_expression, 2, lm4)])
              .empty)
            (.node
              (.leaf [(.core_lhs_expression_2, 2, lm70)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.float_literal_1, 1, lm4)])
              .empty)
            (.node
              (.leaf [(.ident, 0, 0x38001000002), (.ident_pattern_token, 0, 0x38001000002), (.template_elaborated_ident, 0, lm63), (.call_expression, 0, lm113), (.call_phrase, 0, lm113), (.lhs_expression_1, 0, lm12), (.lhs_expression_2, 0, lm12), (.lhs_expression_3, 0, lm12), (.core_lhs_expression_1, 0, lm113), (.core_lhs_expression_2, 0, lm113), (.core_lhs_expression_2, 1, lm70), (.core_lhs_expression_3, 0, lm113)])
              .empty))
          (.node
            (.node
              (.leaf [(.diagnostic_control, 4, lm109), (.abbreviation_4_1, 0, lm12), (.abbreviation_4_2, 0, lm12)])
              .empty)
            (.node
              (.leaf [(.switch_statement, 4, lm13)])
              .empty))))
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.diagnostic_control, 2, lm109)])
              .empty)
            (.node
              (.leaf [(.struct_member, 0, lm73), (.abbreviation_4_2, 1, lm55), (.abbreviation_8_1, 0, lm7), (.abbreviation_8_2, 0, lm7), (.abbreviation_35, 1, lm73)])
              .empty))
          (.node
            (.node
              (.leaf [(.literal_1, 0, lm45), (.literal_2, 0, lm45), (.literal_3, 0, lm45), (.bool_literal_1, 0, lm45), (.bool_literal_2, 0, lm45), (.int_literal_1, 0, lm45), (.int_literal_2, 0, lm45), (.decimal_int_literal_1, 0, lm45), (.decimal_int_literal_2, 0, lm45), (.hex_int_literal, 0, lm45), (.float_literal_1, 0, lm45), (.float_literal_2, 0, lm45), (.decimal_float_literal_1, 0, lm45), (.decimal_float_literal_2, 0, lm45), (.decimal_float_literal_3, 0, lm45), (.decimal_float_literal_4, 0, lm45), (.decimal_float_literal_5, 0, lm45), (.hex_float_literal_1, 0, lm45), (.hex_float_literal_2, 0, lm45), (.hex_float_literal_3, 0, lm45), (.ident, 0, 0x1080000002000078143000003), (.ident_pattern_token, 0, 0x1080000002000078143000003), (.template_elaborated_ident, 0, 0x1080000002000078142000003), (.primary_expression_1, 0, lm45), (.primary_expression_2, 0, lm45), (.primary_expression_3, 0, lm45), (.primary_expression_4, 0, lm45), (.call_expression, 0, lm45), (.call_phrase, 0, lm45), (.paren_expression, 0, lm45), (.unary_expression_1, 0, lm105), (.unary_expression_2, 0, lm105), (.unary_expression_3, 0, lm105), (.unary_expression_4, 0, lm105), (.unary_expression_5, 0, lm105), (.unary_expression_6, 0, lm105), (.singular_expression, 0, lm105), (.binary_or_expression_2, 2, lm17), (.bitwise_expression_2, 2, lm69)])
              .empty)
            (.node
              (.leaf [(.literal_1, 0, lm9), (.literal_2, 0, lm9), (.literal_3, 0, lm9), (.bool_literal_1, 0, lm9), (.bool_literal_2, 0, lm9), (.int_literal_1, 0, lm9), (.int_literal_2, 0, lm9), (.decimal_int_literal_1, 0, lm9), (.decimal_int_literal_2, 0, lm9), (.hex_int_literal, 0, lm9), (.float_literal_1, 0, lm9), (.float_literal_2, 0, lm9), (.decimal_float_literal_1, 0, lm9), (.decimal_float_literal_2, 0, lm9), (.decimal_float_literal_3, 0, lm9), (.decimal_float_literal_4, 0, lm9), (.decimal_float_literal_5, 0, lm9), (.hex_float_literal_1, 0, lm9), (.hex_float_literal_2, 0, lm9), (.hex_float_literal_3, 0, lm9), (.ident, 0, lm90), (.ident_pattern_token, 0, lm90), (.template_elaborated_ident, 0, lm124), (.primary_expression_1, 0, lm9), (.primary_expression_2, 0, lm9), (.primary_expression_3, 0, lm9), (.primary_expression_4, 0, lm9), (.call_expression, 0, lm9), (.call_phrase, 0, lm9), (.paren_expression, 0, lm9), (.unary_expression_1, 0, lm37), (.unary_expression_2, 0, lm37), (.unary_expression_3, 0, lm37), (.unary_expression_4, 0, lm37), (.unary_expression_5, 0, lm37), (.unary_expression_6, 0, lm37), (.singular_expression, 0, lm37), (.multiplicative_expression_1, 0, lm89), (.multiplicative_expression_2, 0, lm89), (.additive_expression_1, 0, lm88), (.additive_expression_2, 0, lm88), (.shift_expression_1, 0, lm81), (.shift_expression_2, 0, lm81), (.shift_expression_3, 0, lm81), (.relational_expression_1, 0, lm36), (.relational_expression_2, 0, lm36), (.relational_expression_3, 0, lm36), (.relational_expression_4, 0, lm36), (.relational_expression_5, 0, lm36), (.relational_expression_6, 0, lm36), (.relational_expression_7, 0, lm36), (.short_circuit_and_expression_1, 0, lm15), (.short_circuit_and_expression_2, 0, lm15), (.short_circuit_or_expression_1, 0, lm16), (.short_circuit_or_expression_2, 0, lm16), (.binary_or_expression_1, 0, lm17), (.binary_or_expression_2, 0, lm17), (.binary_and_expression_1, 0, lm14), (.binary_and_expression_2, 0, lm14), (.binary_xor_expression_1, 0, lm18), (.binary_xor_expression_2, 0, lm18), (.bitwise_expression_1, 0, lm2), (.bitwise_expression_2, 0, lm2), (.bitwise_expression_3, 0, lm2), (.expression_1, 0, lm2), (.expression_2, 0, lm2), (.expression_3, 0, lm2), (.expression_4, 0, lm2), (.switch_statement, 2, lm13)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.attribute_2, 1, lm6)])
              .empty)
            (.node
              (.leaf [(.statement_15, 1, lm13)])
              .empty))
          (.node
            (.node
              (.leaf [(.multiplicative_expression_2, 1, lm57), (.multiplicative_operator_1, 0, lm21), (.multiplicative_operator_2, 0, lm21), (.multiplicative_operator_3, 0, lm21), (.additive_expression_2, 3, lm130)])
              .empty)
            (.node
              (.leaf [(.for_header, 3, lm12)])
              .empty)))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.literal_1, 0, lm1), (.literal_2, 0, lm1), (.literal_3, 0, lm1), (.bool_literal_1, 0, lm1), (.bool_literal_2, 0, lm1), (.int_literal_1, 0, lm1), (.int_literal_2, 0, lm1), (.decimal_int_literal_1, 0, lm1), (.decimal_int_literal_2, 0, lm1), (.hex_int_literal, 0, lm1), (.float_literal_1, 0, lm1), (.float_literal_2, 0, lm1), (.decimal_float_literal_1, 0, lm1), (.decimal_float_literal_2, 0, lm1), (.decimal_float_literal_3, 0, lm1), (.decimal_float_literal_4, 0, lm1), (.decimal_float_literal_5, 0, lm1), (.hex_float_literal_1, 0, lm1), (.hex_float_literal_2, 0, lm1), (.hex_float_literal_3, 0, lm1), (.ident, 0, lm66), (.ident_pattern_token, 0, lm66), (.template_elaborated_ident, 0, lm87), (.primary_expression_1, 0, lm1), (.primary_expression_2, 0, lm1), (.primary_expression_3, 0, lm1), (.primary_expression_4, 0, lm1), (.call_expression, 0, lm1), (.call_phrase, 0, lm1), (.paren_expression, 0, lm1), (.unary_expression_1, 0, lm20), (.unary_expression_2, 0, lm20), (.unary_expression_3, 0, lm20), (.unary_expression_4, 0, lm20), (.unary_expression_5, 0, lm20), (.unary_expression_6, 0, lm20), (.singular_expression, 0, lm20), (.multiplicative_expression_1, 0, lm65), (.multiplicative_expression_2, 0, lm65), (.additive_expression_1, 0, lm64), (.additive_expression_2, 0, lm64), (.shift_expression_1, 0, lm38), (.shift_expression_2, 0, lm38), (.shift_expression_3, 0, lm38), (.relational_expression_1, 0, lm19), (.relational_expression_2, 0, lm19), (.relational_expression_3, 0, lm19), (.relational_expression_4, 0, lm19), (.relational_expression_5, 0, lm19), (.relational_expression_6, 0, lm19), (.relational_expression_7, 0, lm19), (.short_circuit_and_expression_1, 0, lm15), (.short_circuit_and_expression_2, 0, lm15), (.short_circuit_or_expression_1, 0, lm16), (.short_circuit_or_expression_2, 0, lm16), (.binary_or_expression_1, 0, lm17), (.binary_or_expression_2, 0, lm17), (.binary_and_expression_1, 0, lm14), (.binary_and_expression_2, 0, lm14), (.binary_xor_expression_1, 0, lm18), (.binary_xor_expression_2, 0, lm18), (.bitwise_expression_1, 0, lm3), (.bitwise_expression_2, 0, lm3), (.bitwise_expression_3, 0, lm3), (.expression_1, 0, lm3), (.expression_2, 0, lm3), (.expression_3, 0, lm3), (.expression_4, 0, lm3), (.const_assert, 1, lm3)])
              .empty)
            (.node
              (.leaf [(.align_attr, 4, lm6), (.abbreviation_4_1, 0, lm12), (.abbreviation_4_2, 0, lm12)])
              .empty))
          (.node
            (.node
              (.leaf [(.literal_1, 0, lm24), (.literal_2, 0, lm24), (.literal_3, 0, lm24), (.bool_literal_1, 0, lm24), (.bool_literal_2, 0, lm24), (.int_literal_1, 0, lm24), (.int_literal_2, 0, lm24), (.decimal_int_literal_1, 0, lm24), (.decimal_int_literal_2, 0, lm24), (.hex_int_literal, 0, lm24), (.float_literal_1, 0, lm24), (.float_literal_2, 0, lm24), (.decimal_float_literal_1, 0, lm24), (.decimal_float_literal_2, 0, lm24), (.decimal_float_literal_3, 0, lm24), (.decimal_float_literal_4, 0, lm24), (.decimal_float_literal_5, 0, lm24), (.hex_float_literal_1, 0, lm24), (.hex_float_literal_2, 0, lm24), (.hex_float_literal_3, 0, lm24), (.ident, 0, lm128), (.ident_pattern_token, 0, lm128), (.template_elaborated_ident, 0, 0x1080000001fe0078142000003), (.primary_expression_1, 0, lm24), (.primary_expression_2, 0, lm24), (.primary_expression_3, 0, lm24), (.primary_expression_4, 0, lm24), (.call_expression, 0, lm24), (.call_phrase, 0, lm24), (.paren_expression, 0, lm24), (.unary_expression_1, 0, lm56), (.unary_expression_2, 0, lm56), (.unary_expression_3, 0, lm56), (.unary_expression_4, 0, lm56), (.unary_expression_5, 0, lm56), (.unary_expression_6, 0, lm56), (.singular_expression, 0, lm56), (.shift_expression_3, 2, lm56)])
              .empty)
            (.node
              (.leaf [(.compound_assignment_operator_7, 1, lm21)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.binary_or_expression_2, 1, lm17), (.bitwise_expression_2, 1, lm69)])
              .empty)
            (.node
              (.leaf [(.statement_14, 1, lm13)])
              .empty))
          (.node
            (.node
              (.leaf [(.swizzle_name_1, 1, lm60)])
              .empty)
            (.node
              (.leaf [(.ident, 0, lm85), (.ident_pattern_token, 0, lm85), (.template_elaborated_ident, 0, lm63), (.variable_or_value_statement_1, 0, lm3), (.variable_or_value_statement_2, 0, lm3), (.variable_or_value_statement_3, 0, lm3), (.variable_or_value_statement_4, 0, lm3), (.variable_decl, 0, lm61), (.call_expression, 0, lm59), (.call_phrase, 0, lm121), (.lhs_expression_1, 0, lm71), (.lhs_expression_2, 0, lm71), (.lhs_expression_3, 0, lm71), (.core_lhs_expression_1, 0, lm59), (.core_lhs_expression_2, 0, lm59), (.core_lhs_expression_3, 0, lm59), (.compound_statement, 0, lm13), (.assignment_statement_1, 0, lm3), (.assignment_statement_2, 0, lm3), (.increment_statement, 0, lm3), (.decrement_statement, 0, lm3), (.if_statement, 0, lm13), (.switch_statement, 0, lm13), (.loop_statement, 0, lm13), (.loop_statement, 5, lm13), (.for_statement, 0, lm13), (.while_statement, 0, lm13), (.break_statement, 0, lm3), (.continue_statement, 0, lm3), (.continuing_statement, 0, lm55), (.return_statement, 0, lm3), (.func_call_statement, 0, lm3), (.statement_1, 0, lm13), (.statement_2, 0, lm13), (.statement_3, 0, lm13), (.statement_4, 0, lm13), (.statement_5, 0, lm13), (.statement_6, 0, lm13), (.statement_7, 0, lm13), (.statement_8, 0, lm13), (.statement_9, 0, lm13), (.statement_10, 0, lm13), (.statement_11, 0, lm13), (.statement_12, 0, lm13), (.statement_13, 0, lm13), (.statement_14, 0, lm13), (.statement_15, 0, lm13), (.variable_updating_statement_1, 0, lm3), (.variable_updating_statement_2, 0, lm3), (.variable_updating_statement_3, 0, lm3), (.const_assert, 0, lm3), (.assert_statement, 0, lm3), (.abbreviation_8_1, 0, lm28), (.abbreviation_8_2, 0, lm28), (.abbreviation_15_2, 1, lm13), (.abbreviation_22_1, 0, lm55), (.abbreviation_22_2, 0, lm55)])
              .empty))))
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.decimal_float_literal_5, 1, lm4)])
              .empty)
            (.node
              (.leaf [(.blend_src_attr, 5, lm6)])
              .empty))
          (.node
            (.node
              (.leaf [(.location_attr, 2, lm6)])
              .empty)
            (.node
              (.leaf [(.variable_or_value_statement_2, 3, lm3)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.attribute_18, 1, lm6)])
              .empty)
            (.node
              (.leaf [(.blend_src_attr, 6, lm6)])
              .empty))
          (.node
            (.node
              (.leaf [(.diagnostic_attr, 3, lm6)])
              .empty)
            (.node
              (.leaf [(.case_selectors, 2, lm99), (.abbreviation_4_1, 0, lm99), (.abbreviation_4_2, 0, lm99), (.abbreviation_21_2, 1, lm41), (.abbreviation_39, 0, lm41)])
              .empty))))))

private def certSub9 : BTree (List (Production × Nat × Nat)) :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.global_directive_1, 1, lm58)])
              (.leaf [(.continuing_compound_statement, 5, lm55)]))
            (.node
              (.leaf [(.diagnostic_control, 5, lm109)])
              .empty))
          (.node
            (.node
              (.leaf [(.unary_expression_2, 2, lm27)])
              .empty)
            (.node
              (.leaf [(.lhs_expression_2, 2, lm68)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.float_literal_2, 1, lm4)])
              .empty)
            (.node
              (.leaf [(.ident, 0, lm122), (.ident_pattern_token, 0, lm122), (.template_elaborated_ident, 0, lm63), (.call_expression, 0, lm70), (.call_phrase, 0, lm70), (.lhs_expression_1, 0, lm68), (.lhs_expression_2, 0, lm68), (.lhs_expression_2, 1, lm68), (.lhs_expression_3, 0, lm68), (.core_lhs_expression_1, 0, lm70), (.core_lhs_expression_2, 0, lm70), (.core_lhs_expression_3, 0, lm70)])
              .empty))
          (.node
            (.node
              (.leaf [(.diagnostic_name_token, 1, lm142)])
              .empty)
            (.node
              (.leaf [(.switch_body, 1, lm13), (.attribute_1, 0, lm2), (.attribute_2, 0, lm2), (.attribute_3, 0, lm2), (.attribute_4, 0, lm2), (.attribute_5, 0, lm2), (.attribute_6, 0, lm2), (.attribute_7, 0, lm2), (.attribute_8, 0, lm2), (.attribute_9, 0, lm2), (.attribute_10, 0, lm2), (.attribute_11, 0, lm2), (.attribute_12, 0, lm2), (.attribute_13, 0, lm2), (.attribute_14, 0, lm2), (.attribute_15, 0, lm2), (.attribute_16, 0, lm2), (.attribute_17, 0, lm2), (.attribute_18, 0, lm2), (.attribute_19, 0, lm2), (.align_attr, 0, lm2), (.binding_attr, 0, lm2), (.blend_src_attr, 0, lm2), (.builtin_attr_1, 0, lm2), (.builtin_attr_2, 0, lm2), (.const_attr, 0, lm2), (.diagnostic_attr, 0, lm2), (.group_attr, 0, lm2), (.id_attr, 0, lm2), (.interpolate_attr_1, 0, lm2), (.interpolate_attr_2, 0, lm2), (.invariant_attr, 0, lm2), (.location_attr, 0, lm2), (.must_use_attr, 0, lm2), (.size_attr, 0, lm2), (.subgroup_size_attr, 0, lm2), (.workgroup_size_attr_1, 0, lm2), (.workgroup_size_attr_2, 0, lm2), (.workgroup_size_attr_3, 0, lm2), (.vertex_attr, 0, lm2), (.fragment_attr, 0, lm2), (.compute_attr, 0, lm2), (.abbreviation_8_2, 1, lm2)])
              .empty))))
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.diagnostic_directive, 3, lm58)])
              .empty)
            (.node
              (.leaf [(.struct_body_decl, 4, lm32)])
              .empty))
          (.node
            (.node
              (.leaf [(.literal_1, 0, lm42), (.literal_2, 0, lm42), (.literal_3, 0, lm42), (.bool_literal_1, 0, lm42), (.bool_literal_2, 0, lm42), (.int_literal_1, 0, lm42), (.int_literal_2, 0, lm42), (.decimal_int_literal_1, 0, lm42), (.decimal_int_literal_2, 0, lm42), (.hex_int_literal, 0, lm42), (.float_literal_1, 0, lm42), (.float_literal_2, 0, lm42), (.decimal_float_literal_1, 0, lm42), (.decimal_float_literal_2, 0, lm42), (.decimal_float_literal_3, 0, lm42), (.decimal_float_literal_4, 0, lm42), (.decimal_float_literal_5, 0, lm42), (.hex_float_literal_1, 0, lm42), (.hex_float_literal_2, 0, lm42), (.hex_float_literal_3, 0, lm42), (.ident, 0, 0x1080000000000878143000003), (.ident_pattern_token, 0, 0x1080000000000878143000003), (.template_elaborated_ident, 0, 0x1080000000000878142000003), (.primary_expression_1, 0, lm42), (.primary_expression_2, 0, lm42), (.primary_expression_3, 0, lm42), (.primary_expression_4, 0, lm42), (.call_expression, 0, lm42), (.call_phrase, 0, lm42), (.paren_expression, 0, lm42), (.unary_expression_1, 0, lm100), (.unary_expression_2, 0, lm100), (.unary_expression_3, 0, lm100), (.unary_expression_4, 0, lm100), (.unary_expression_5, 0, lm100), (.unary_expression_6, 0, lm100), (.singular_expression, 0, lm100), (.binary_and_expression_2, 2, lm14), (.bitwise_expression_1, 2, lm69)])
              .empty)
            (.node
              (.leaf [(.loop_statement, 2, lm13), (.abbreviation_8_1, 0, lm2), (.abbreviation_8_2, 0, lm2)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.attribute_3, 1, lm6)])
              .empty)
            (.node
              (.leaf [(.compound_statement, 1, lm13), (.if_statement, 1, lm13), (.if_clause, 0, lm72), (.switch_statement, 1, lm13), (.loop_statement, 1, lm13), (.for_statement, 1, lm13), (.while_statement, 1, lm13), (.attribute_1, 0, lm28), (.attribute_2, 0, lm28), (.attribute_3, 0, lm28), (.attribute_4, 0, lm28), (.attribute_5, 0, lm28), (.attribute_6, 0, lm28), (.attribute_7, 0, lm28), (.attribute_8, 0, lm28), (.attribute_9, 0, lm28), (.attribute_10, 0, lm28), (.attribute_11, 0, lm28), (.attribute_12, 0, lm28), (.attribute_13, 0, lm28), (.attribute_14, 0, lm28), (.attribute_15, 0, lm28), (.attribute_16, 0, lm28), (.attribute_17, 0, lm28), (.attribute_18, 0, lm28), (.attribute_19, 0, lm28), (.align_attr, 0, lm28), (.binding_attr, 0, lm28), (.blend_src_attr, 0, lm28), (.builtin_attr_1, 0, lm28), (.builtin_attr_2, 0, lm28), (.const_attr, 0, lm28), (.diagnostic_attr, 0, lm28), (.group_attr, 0, lm28), (.id_attr, 0, lm28), (.interpolate_attr_1, 0, lm28), (.interpolate_attr_2, 0, lm28), (.invariant_attr, 0, lm28), (.location_attr, 0, lm28), (.must_use_attr, 0, lm28), (.size_attr, 0, lm28), (.subgroup_size_attr, 0, lm28), (.workgroup_size_attr_1, 0, lm28), (.workgroup_size_attr_2, 0, lm28), (.workgroup_size_attr_3, 0, lm28), (.vertex_attr, 0, lm28), (.fragment_attr, 0, lm28), (.compute_attr, 0, lm28), (.abbreviation_8_2, 1, lm28)])
              .empty))
          (.node
            (.node
              (.leaf [(.multiplicative_expression_1, 1, lm57), (.shift_expression_2, 1, lm56), (.shift_expression_3, 1, lm56)])
              .empty)
            (.node
              (.leaf [(.compound_statement, 0, lm72), (.else_if_clause, 3, lm72), (.abbreviation_8_1, 0, lm2), (.abbreviation_8_2, 0, lm2)])
              .empty)))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.abbreviation_31_1, 1, lm32)])
              .empty)
            (.node
              (.leaf [(.binding_attr, 4, lm6), (.abbreviation_4_1, 0, lm12), (.abbreviation_4_2, 0, lm12)])
              .empty))
          (.node
            (.node
              (.leaf [(.multiplicative_operator_1, 1, lm21)])
              .empty)
            (.node
              (.leaf [(.compound_assignment_operator_8, 1, lm21)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.binary_and_expression_2, 1, lm14), (.bitwise_expression_1, 1, lm69)])
              .empty)
            (.node
              (.leaf [(.variable_updating_statement_1, 1, lm35)])
              .empty))
          (.node
            (.node
              (.leaf [(.swizzle_name_2, 1, lm60)])
              .empty)
            (.node
              (.leaf [(.compound_statement, 0, lm13), (.for_statement, 5, lm13), (.abbreviation_8_1, 0, lm2), (.abbreviation_8_2, 0, lm2)])
              .empty))))
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.hex_float_literal_1, 1, lm4)])
              .empty)
            (.node
              (.leaf [(.ident_pattern_token, 0, lm8), (.builtin_attr_2, 5, lm6), (.depth_mode_name, 0, lm8), (.abbreviation_4_2, 1, lm12)])
              .empty))
          (.node
            (.node
              (.leaf [(.must_use_attr, 2, lm6)])
              .empty)
            (.node
              (.leaf [(.assignment_statement_1, 3, lm35)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.attribute_19, 1, lm6)])
              .empty)
            (.node
              (.leaf [(.depth_mode_name, 1, lm8)])
              .empty))
          (.node
            (.node
              (.leaf [(.literal_1, 0, lm0), (.literal_2, 0, lm0), (.literal_3, 0, lm0), (.bool_literal_1, 0, lm0), (.bool_literal_2, 0, lm0), (.int_literal_1, 0, lm0), (.int_literal_2, 0, lm0), (.decimal_int_literal_1, 0, lm0), (.decimal_int_literal_2, 0, lm0), (.hex_int_literal, 0, lm0), (.float_literal_1, 0, lm0), (.float_literal_2, 0, lm0), (.decimal_float_literal_1, 0, lm0), (.decimal_float_literal_2, 0, lm0), (.decimal_float_literal_3, 0, lm0), (.decimal_float_literal_4, 0, lm0), (.decimal_float_literal_5, 0, lm0), (.hex_float_literal_1, 0, lm0), (.hex_float_literal_2, 0, lm0), (.hex_float_literal_3, 0, lm0), (.ident, 0, lm49), (.ident_pattern_token, 0, lm49), (.template_elaborated_ident, 0, lm80), (.primary_expression_1, 0, lm0), (.primary_expression_2, 0, lm0), (.primary_expression_3, 0, lm0), (.primary_expression_4, 0, lm0), (.call_expression, 0, lm0), (.call_phrase, 0, lm0), (.paren_expression, 0, lm0), (.unary_expression_1, 0, lm11), (.unary_expression_2, 0, lm11), (.unary_expression_3, 0, lm11), (.unary_expression_4, 0, lm11), (.unary_expression_5, 0, lm11), (.unary_expression_6, 0, lm11), (.singular_expression, 0, lm11), (.multiplicative_expression_1, 0, lm48), (.multiplicative_expression_2, 0, lm48), (.additive_expression_1, 0, lm47), (.additive_expression_2, 0, lm47), (.shift_expression_1, 0, lm33), (.shift_expression_2, 0, lm33), (.shift_expression_3, 0, lm33), (.relational_expression_1, 0, lm10), (.relational_expression_2, 0, lm10), (.relational_expression_3, 0, lm10), (.relational_expression_4, 0, lm10), (.relational_expression_5, 0, lm10), (.relational_expression_6, 0, lm10), (.relational_expression_7, 0, lm10), (.short_circuit_and_expression_1, 0, lm15), (.short_circuit_and_expression_2, 0, lm15), (.short_circuit_or_expression_1, 0, lm16), (.short_circuit_or_expression_2, 0, lm16), (.binary_or_expression_1, 0, lm17), (.binary_or_expression_2, 0, lm17), (.binary_and_expression_1, 0, lm14), (.binary_and_expression_2, 0, lm14), (.binary_xor_expression_1, 0, lm18), (.binary_xor_expression_2, 0, lm18), (.bitwise_expression_1, 0, lm8), (.bitwise_expression_2, 0, lm8), (.bitwise_expression_3, 0, lm8), (.expression_1, 0, lm8), (.expression_2, 0, lm8), (.expression_3, 0, lm8), (.expression_4, 0, lm8), (.align_attr, 3, lm6)])
              .empty)
            (.node
              (.leaf [(.default_alone_clause, 3, lm51)])
              .empty))))))

private def certSub10 : BTree (List (Production × Nat × Nat)) :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.translation_unit, 2, lm146), (.global_decl_1, 0, lm32), (.global_decl_2, 0, lm32), (.global_decl_3, 0, lm32), (.global_decl_4, 0, lm32), (.global_decl_5, 0, lm32), (.struct_decl, 0, lm32), (.type_alias_decl, 0, lm3), (.global_variable_decl, 0, lm3), (.global_value_decl_1, 0, lm3), (.global_value_decl_2, 0, lm3), (.global_assert, 0, lm32), (.const_assert, 0, lm3), (.function_decl, 0, lm32), (.abbreviation_2_2, 1, lm32), (.abbreviation_8_1, 0, lm30), (.abbreviation_8_2, 0, lm30), (.abbreviation_31_1, 0, lm32), (.abbreviation_31_2, 0, lm32), (.abbreviation_31_3, 0, lm32)])
              (.leaf [(.break_if_statement, 3, lm55)]))
            (.node
              (.leaf [(.diagnostic_rule_name_2, 2, lm8), (.ident_pattern_token, 0, lm8), (.diagnostic_name_token, 0, lm8)])
              .empty))
          (.node
            (.node
              (.leaf [(.unary_expression_3, 2, lm27)])
              .empty)
            (.node
              (.leaf [(.lhs_expression_3, 2, lm68)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.template_list, 0, lm115), (.template_elaborated_ident, 1, lm115), (.abbreviation_9_1, 0, lm115), (.abbreviation_9_2, 0, lm115)])
              .empty)
            (.node
              (.leaf [(.ident, 0, lm122), (.ident_pattern_token, 0, lm122), (.template_elaborated_ident, 0, lm63), (.call_expression, 0, lm70), (.call_phrase, 0, lm70), (.lhs_expression_1, 0, lm68), (.lhs_expression_2, 0, lm68), (.lhs_expression_3, 0, lm68), (.lhs_expression_3, 1, lm68), (.core_lhs_expression_1, 0, lm70), (.core_lhs_expression_2, 0, lm70), (.core_lhs_expression_3, 0, lm70)])
              .empty))
          (.node
            (.node
              (.leaf [(.diagnostic_rule_name_1, 1, lm8), (.diagnostic_rule_name_2, 1, lm8)])
              .empty)
            (.node
              (.leaf [(.loop_statement, 4, lm13), (.abbreviation_15_1, 0, lm13), (.abbreviation_15_2, 0, lm13)])
              .empty))))
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.struct_decl, 2, lm32), (.struct_body_decl, 0, lm32)])
              .empty)
            (.node
              (.leaf [(.abbreviation_7_2, 2, lm73)])
              .empty))
          (.node
            (.node
              (.leaf [(.literal_1, 0, lm46), (.literal_2, 0, lm46), (.literal_3, 0, lm46), (.bool_literal_1, 0, lm46), (.bool_literal_2, 0, lm46), (.int_literal_1, 0, lm46), (.int_literal_2, 0, lm46), (.decimal_int_literal_1, 0, lm46), (.decimal_int_literal_2, 0, lm46), (.hex_int_literal, 0, lm46), (.float_literal_1, 0, lm46), (.float_literal_2, 0, lm46), (.decimal_float_literal_1, 0, lm46), (.decimal_float_literal_2, 0, lm46), (.decimal_float_literal_3, 0, lm46), (.decimal_float_literal_4, 0, lm46), (.decimal_float_literal_5, 0, lm46), (.hex_float_literal_1, 0, lm46), (.hex_float_literal_2, 0, lm46), (.hex_float_literal_3, 0, lm46), (.ident, 0, 0x1080000004000078143000003), (.ident_pattern_token, 0, 0x1080000004000078143000003), (.template_elaborated_ident, 0, 0x1080000004000078142000003), (.primary_expression_1, 0, lm46), (.primary_expression_2, 0, lm46), (.primary_expression_3, 0, lm46), (.primary_expression_4, 0, lm46), (.call_expression, 0, lm46), (.call_phrase, 0, lm46), (.paren_expression, 0, lm46), (.unary_expression_1, 0, lm106), (.unary_expression_2, 0, lm106), (.unary_expression_3, 0, lm106), (.unary_expression_4, 0, lm106), (.unary_expression_5, 0, lm106), (.unary_expression_6, 0, lm106), (.singular_expression, 0, lm106), (.binary_xor_expression_2, 2, lm18), (.bitwise_expression_3, 2, lm69)])
              .empty)
            (.node
              (.leaf [(.for_statement, 2, lm13)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.attribute_4, 1, lm6)])
              .empty)
            (.node
              (.leaf [(.abbreviation_35, 2, lm73)])
              .empty))
          (.node
            (.node
              (.leaf [(.relational_expression_2, 3, lm34)])
              .empty)
            (.node
              (.leaf [(.case_selector_1, 1, lm41)])
              .empty)))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.global_decl_4, 1, lm32)])
              .empty)
            (.node
              (.leaf [(.blend_src_attr, 4, lm6), (.abbreviation_4_1, 0, lm12), (.abbreviation_4_2, 0, lm12)])
              .empty))
          (.node
            (.node
              (.leaf [(.multiplicative_operator_2, 1, lm21)])
              .empty)
            (.node
              (.leaf [(.compound_assignment_operator_9, 1, lm21)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.binary_xor_expression_2, 1, lm18), (.bitwise_expression_3, 1, lm69)])
              .empty)
            (.node
              (.leaf [(.variable_updating_statement_2, 1, lm35)])
              .empty))
          (.node
            (.node
              (.leaf [(.swizzle_name_3, 1, lm60)])
              .empty)
            (.node
              (.leaf [(.literal_1, 0, lm1), (.literal_2, 0, lm1), (.literal_3, 0, lm1), (.bool_literal_1, 0, lm1), (.bool_literal_2, 0, lm1), (.int_literal_1, 0, lm1), (.int_literal_2, 0, lm1), (.decimal_int_literal_1, 0, lm1), (.decimal_int_literal_2, 0, lm1), (.hex_int_literal, 0, lm1), (.float_literal_1, 0, lm1), (.float_literal_2, 0, lm1), (.decimal_float_literal_1, 0, lm1), (.decimal_float_literal_2, 0, lm1), (.decimal_float_literal_3, 0, lm1), (.decimal_float_literal_4, 0, lm1), (.decimal_float_literal_5, 0, lm1), (.hex_float_literal_1, 0, lm1), (.hex_float_literal_2, 0, lm1), (.hex_float_literal_3, 0, lm1), (.ident, 0, lm66), (.ident_pattern_token, 0, lm66), (.template_elaborated_ident, 0, lm87), (.primary_expression_1, 0, lm1), (.primary_expression_2, 0, lm1), (.primary_expression_3, 0, lm1), (.primary_expression_4, 0, lm1), (.call_expression, 0, lm1), (.call_phrase, 0, lm1), (.paren_expression, 0, lm1), (.unary_expression_1, 0, lm20), (.unary_expression_2, 0, lm20), (.unary_expression_3, 0, lm20), (.unary_expression_4, 0, lm20), (.unary_expression_5, 0, lm20), (.unary_expression_6, 0, lm20), (.singular_expression, 0, lm20), (.multiplicative_expression_1, 0, lm65), (.multiplicative_expression_2, 0, lm65), (.additive_expression_1, 0, lm64), (.additive_expression_2, 0, lm64), (.shift_expression_1, 0, lm38), (.shift_expression_2, 0, lm38), (.shift_expression_3, 0, lm38), (.relational_expression_1, 0, lm19), (.relational_expression_2, 0, lm19), (.relational_expression_3, 0, lm19), (.relational_expression_4, 0, lm19), (.relational_expression_5, 0, lm19), (.relational_expression_6, 0, lm19), (.relational_expression_7, 0, lm19), (.short_circuit_and_expression_1, 0, lm15), (.short_circuit_and_expression_2, 0, lm15), (.short_circuit_or_expression_1, 0, lm16), (.short_circuit_or_expression_2, 0, lm16), (.binary_or_expression_1, 0, lm17), (.binary_or_expression_2, 0, lm17), (.binary_and_expression_1, 0, lm14), (.binary_and_expression_2, 0, lm14), (.binary_xor_expression_1, 0, lm18), (.binary_xor_expression_2, 0, lm18), (.bitwise_expression_1, 0, lm3), (.bitwise_expression_2, 0, lm3), (.bitwise_expression_3, 0, lm3), (.expression_1, 0, lm3), (.expression_2, 0, lm3), (.expression_3, 0, lm3), (.expression_4, 0, lm3), (.for_header, 2, lm12), (.abbreviation_24_1, 0, lm3), (.abbreviation_24_2, 0, lm3)])
              .empty))))
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.hex_float_literal_2, 1, lm4)])
              .empty)
            (.node
              (.leaf [(.builtin_attr_1, 5, lm6)])
              .empty))
          (.node
            (.node
              (.leaf [(.size_attr, 2, lm6)])
              .empty)
            (.node
              (.leaf [(.compound_statement, 0, lm72), (.if_clause, 2, lm72), (.abbreviation_8_1, 0, lm2), (.abbreviation_8_2, 0, lm2)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.ident_pattern_token, 0, lm52), (.enable_extension_name, 0, lm52), (.abbreviation_4_2, 1, lm3), (.abbreviation_33, 1, lm52)])
              .empty)
            (.node
              (.leaf [(.builtin_attr_2, 6, lm6), (.abbreviation_4_1, 0, lm12), (.abbreviation_4_2, 0, lm12)])
              .empty))
          (.node
            (.node
              (.leaf [(.literal_1, 0, lm0), (.literal_2, 0, lm0), (.literal_3, 0, lm0), (.bool_literal_1, 0, lm0), (.bool_literal_2, 0, lm0), (.int_literal_1, 0, lm0), (.int_literal_2, 0, lm0), (.decimal_int_literal_1, 0, lm0), (.decimal_int_literal_2, 0, lm0), (.hex_int_literal, 0, lm0), (.float_literal_1, 0, lm0), (.float_literal_2, 0, lm0), (.decimal_float_literal_1, 0, lm0), (.decimal_float_literal_2, 0, lm0), (.decimal_float_literal_3, 0, lm0), (.decimal_float_literal_4, 0, lm0), (.decimal_float_literal_5, 0, lm0), (.hex_float_literal_1, 0, lm0), (.hex_float_literal_2, 0, lm0), (.hex_float_literal_3, 0, lm0), (.ident, 0, lm49), (.ident_pattern_token, 0, lm49), (.template_elaborated_ident, 0, lm80), (.primary_expression_1, 0, lm0), (.primary_expression_2, 0, lm0), (.primary_expression_3, 0, lm0), (.primary_expression_4, 0, lm0), (.call_expression, 0, lm0), (.call_phrase, 0, lm0), (.paren_expression, 0, lm0), (.unary_expression_1, 0, lm11), (.unary_expression_2, 0, lm11), (.unary_expression_3, 0, lm11), (.unary_expression_4, 0, lm11), (.unary_expression_5, 0, lm11), (.unary_expression_6, 0, lm11), (.singular_expression, 0, lm11), (.multiplicative_expression_1, 0, lm48), (.multiplicative_expression_2, 0, lm48), (.additive_expression_1, 0, lm47), (.additive_expression_2, 0, lm47), (.shift_expression_1, 0, lm33), (.shift_expression_2, 0, lm33), (.shift_expression_3, 0, lm33), (.relational_expression_1, 0, lm10), (.relational_expression_2, 0, lm10), (.relational_expression_3, 0, lm10), (.relational_expression_4, 0, lm10), (.relational_expression_5, 0, lm10), (.relational_expression_6, 0, lm10), (.relational_expression_7, 0, lm10), (.short_circuit_and_expression_1, 0, lm15), (.short_circuit_and_expression_2, 0, lm15), (.short_circuit_or_expression_1, 0, lm16), (.short_circuit_or_expression_2, 0, lm16), (.binary_or_expression_1, 0, lm17), (.binary_or_expression_2, 0, lm17), (.binary_and_expression_1, 0, lm14), (.binary_and_expression_2, 0, lm14), (.binary_xor_expression_1, 0, lm18), (.binary_xor_expression_2, 0, lm18), (.bitwise_expression_1, 0, lm8), (.bitwise_expression_2, 0, lm8), (.bitwise_expression_3, 0, lm8), (.expression_1, 0, lm8), (.expression_2, 0, lm8), (.expression_3, 0, lm8), (.expression_4, 0, lm8), (.binding_attr, 3, lm6)])
              .empty)
            (.node
              (.leaf [(.continuing_compound_statement, 2, lm55), (.abbreviation_15_1, 0, lm29), (.abbreviation_15_2, 0, lm29)])
              .empty))))))

private def certSub11 : BTree (List (Production × Nat × Nat)) :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.ident_pattern_token, 1, 0x10c0e5fff7fffcfe5c3008003)])
              (.leaf [(.break_if_statement, 4, lm55)]))
            (.node
              (.leaf [(.struct_body_decl, 3, lm32), (.abbreviation_4_1, 0, lm55), (.abbreviation_4_2, 0, lm55), (.abbreviation_7_2, 1, lm73), (.abbreviation_35, 0, lm73)])
              .empty))
          (.node
            (.node
              (.leaf [(.unary_expression_4, 2, lm27)])
              .empty)
            (.node
              (.leaf [(.literal_1, 0, lm22), (.literal_2, 0, lm22), (.literal_3, 0, lm22), (.bool_literal_1, 0, lm22), (.bool_literal_2, 0, lm22), (.int_literal_1, 0, lm22), (.int_literal_2, 0, lm22), (.decimal_int_literal_1, 0, lm22), (.decimal_int_literal_2, 0, lm22), (.hex_int_literal, 0, lm22), (.float_literal_1, 0, lm22), (.float_literal_2, 0, lm22), (.decimal_float_literal_1, 0, lm22), (.decimal_float_literal_2, 0, lm22), (.decimal_float_literal_3, 0, lm22), (.decimal_float_literal_4, 0, lm22), (.decimal_float_literal_5, 0, lm22), (.hex_float_literal_1, 0, lm22), (.hex_float_literal_2, 0, lm22), (.hex_float_literal_3, 0, lm22), (.ident, 0, lm119), (.ident_pattern_token, 0, lm119), (.template_elaborated_ident, 0, 0x7fffcb8000000003), (.primary_expression_1, 0, lm22), (.primary_expression_2, 0, lm22), (.primary_expression_3, 0, lm22), (.primary_expression_4, 0, lm22), (.call_expression, 0, lm22), (.call_phrase, 0, lm22), (.paren_expression, 0, lm22), (.unary_expression_1, 0, lm75), (.unary_expression_2, 0, lm75), (.unary_expression_3, 0, lm75), (.unary_expression_4, 0, lm75), (.unary_expression_5, 0, lm75), (.unary_expression_6, 0, lm75), (.singular_expression, 0, lm75), (.multiplicative_expression_1, 0, lm118), (.multiplicative_expression_2, 0, lm118), (.additive_expression_1, 0, lm117), (.additive_expression_2, 0, lm117), (.shift_expression_1, 0, lm108), (.shift_expression_2, 0, lm108), (.shift_expression_3, 0, lm108), (.relational_expression_1, 0, lm74), (.relational_expression_2, 0, lm74), (.relational_expression_3, 0, lm74), (.relational_expression_4, 0, lm74), (.relational_expression_5, 0, lm74), (.relational_expression_6, 0, lm74), (.relational_expression_7, 0, lm74), (.short_circuit_and_expression_1, 0, lm15), (.short_circuit_and_expression_2, 0, lm15), (.short_circuit_or_expression_1, 0, lm16), (.short_circuit_or_expression_2, 0, lm16), (.binary_or_expression_1, 0, lm17), (.binary_or_expression_2, 0, lm17), (.binary_and_expression_1, 0, lm14), (.binary_and_expression_2, 0, lm14), (.binary_xor_expression_1, 0, lm18), (.binary_xor_expression_2, 0, lm18), (.bitwise_expression_1, 0, lm35), (.bitwise_expression_2, 0, lm35), (.bitwise_expression_3, 0, lm35), (.expression_1, 0, lm35), (.expression_2, 0, lm35), (.expression_3, 0, lm35), (.expression_4, 0, lm35), (.assignment_statement_2, 2, lm35)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.primary_expression_1, 1, lm4), (.call_phrase, 1, lm4), (.argument_expression_list, 0, lm4)])
              .empty)
            (.node
              (.leaf [(.assignment_statement_2, 1, lm35)])
              .empty))
          (.node
            (.node
              (.leaf [(.struct_body_decl, 2, lm32), (.abbreviation_7_1, 0, lm73), (.abbreviation_7_2, 0, lm73)])
              .empty)
            (.node
              (.leaf [(.for_init_1, 1, lm3)])
              .empty))))
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.ident, 1, 0x108000fff7fffcf85c3000003)])
              .empty)
            (.node
              (.leaf [(.ident, 0, 0x1000000000000000081000000), (.ident_pattern_token, 0, 0x1000000000000000081000000), (.struct_member, 3, lm73), (.type_specifier, 0, lm73), (.template_elaborated_ident, 0, lm73)])
              .empty))
          (.node
            (.node
              (.leaf [(.ident, 0, lm116), (.ident_pattern_token, 0, lm116), (.variable_decl, 2, lm61), (.optionally_typed_ident, 0, lm61)])
              .empty)
            (.node
              (.leaf [(.literal_1, 0, lm9), (.literal_2, 0, lm9), (.literal_3, 0, lm9), (.bool_literal_1, 0, lm9), (.bool_literal_2, 0, lm9), (.int_literal_1, 0, lm9), (.int_literal_2, 0, lm9), (.decimal_int_literal_1, 0, lm9), (.decimal_int_literal_2, 0, lm9), (.hex_int_literal, 0, lm9), (.float_literal_1, 0, lm9), (.float_literal_2, 0, lm9), (.decimal_float_literal_1, 0, lm9), (.decimal_float_literal_2, 0, lm9), (.decimal_float_literal_3, 0, lm9), (.decimal_float_literal_4, 0, lm9), (.decimal_float_literal_5, 0, lm9), (.hex_float_literal_1, 0, lm9), (.hex_float_literal_2, 0, lm9), (.hex_float_literal_3, 0, lm9), (.ident, 0, lm90), (.ident_pattern_token, 0, lm90), (.template_elaborated_ident, 0, lm124), (.primary_expression_1, 0, lm9), (.primary_expression_2, 0, lm9), (.primary_expression_3, 0, lm9), (.primary_expression_4, 0, lm9), (.call_expression, 0, lm9), (.call_phrase, 0, lm9), (.paren_expression, 0, lm9), (.unary_expression_1, 0, lm37), (.unary_expression_2, 0, lm37), (.unary_expression_3, 0, lm37), (.unary_expression_4, 0, lm37), (.unary_expression_5, 0, lm37), (.unary_expression_6, 0, lm37), (.singular_expression, 0, lm37), (.multiplicative_expression_1, 0, lm89), (.multiplicative_expression_2, 0, lm89), (.additive_expression_1, 0, lm88), (.additive_expression_2, 0, lm88), (.shift_expression_1, 0, lm81), (.shift_expression_2, 0, lm81), (.shift_expression_3, 0, lm81), (.relational_expression_1, 0, lm36), (.relational_expression_2, 0, lm36), (.relational_expression_3, 0, lm36), (.relational_expression_4, 0, lm36), (.relational_expression_5, 0, lm36), (.relational_expression_6, 0, lm36), (.relational_expression_7, 0, lm36), (.short_circuit_and_expression_1, 0, lm15), (.short_circuit_and_expression_2, 0, lm15), (.short_circuit_or_expression_1, 0, lm16), (.short_circuit_or_expression_2, 0, lm16), (.binary_or_expression_1, 0, lm17), (.binary_or_expression_2, 0, lm17), (.binary_and_expression_1, 0, lm14), (.binary_and_expression_2, 0, lm14), (.binary_xor_expression_1, 0, lm18), (.binary_xor_expression_2, 0, lm18), (.bitwise_expression_1, 0, lm2), (.bitwise_expression_2, 0, lm2), (.bitwise_expression_3, 0, lm2), (.expression_1, 0, lm2), (.expression_2, 0, lm2), (.expression_3, 0, lm2), (.expression_4, 0, lm2), (.while_statement, 2, lm13)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.attribute_5, 1, lm6)])
              .empty)
            (.node
              (.leaf [(.struct_body_decl, 5, lm32)])
              .empty))
          (.node
            (.node
              (.leaf [(.relational_expression_3, 3, lm34)])
              .empty)
            (.node
              (.leaf [(.case_selector_2, 1, lm41)])
              .empty)))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.global_decl_3, 1, lm32)])
              .empty)
            (.node
              (.leaf [(.builtin_value_name, 1, lm8)])
              .empty))
          (.node
            (.node
              (.leaf [(.multiplicative_operator_3, 1, lm21)])
              .empty)
            (.node
              (.leaf [(.compound_assignment_operator_10, 1, lm21)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.expression_4, 1, lm69)])
              .empty)
            (.node
              (.leaf [(.variable_updating_statement_3, 1, lm35)])
              .empty))
          (.node
            (.node
              (.leaf [(.swizzle_name_4, 1, lm60)])
              .empty)
            (.node
              (.leaf [(.literal_1, 0, lm9), (.literal_2, 0, lm9), (.literal_3, 0, lm9), (.bool_literal_1, 0, lm9), (.bool_literal_2, 0, lm9), (.int_literal_1, 0, lm9), (.int_literal_2, 0, lm9), (.decimal_int_literal_1, 0, lm9), (.decimal_int_literal_2, 0, lm9), (.hex_int_literal, 0, lm9), (.float_literal_1, 0, lm9), (.float_literal_2, 0, lm9), (.decimal_float_literal_1, 0, lm9), (.decimal_float_literal_2, 0, lm9), (.decimal_float_literal_3, 0, lm9), (.decimal_float_literal_4, 0, lm9), (.decimal_float_literal_5, 0, lm9), (.hex_float_literal_1, 0, lm9), (.hex_float_literal_2, 0, lm9), (.hex_float_literal_3, 0, lm9), (.ident, 0, lm90), (.ident_pattern_token, 0, lm90), (.template_elaborated_ident, 0, lm124), (.primary_expression_1, 0, lm9), (.primary_expression_2, 0, lm9), (.primary_expression_3, 0, lm9), (.primary_expression_4, 0, lm9), (.call_expression, 0, lm9), (.call_phrase, 0, lm9), (.paren_expression, 0, lm9), (.unary_expression_1, 0, lm37), (.unary_expression_2, 0, lm37), (.unary_expression_3, 0, lm37), (.unary_expression_4, 0, lm37), (.unary_expression_5, 0, lm37), (.unary_expression_6, 0, lm37), (.singular_expression, 0, lm37), (.multiplicative_expression_1, 0, lm89), (.multiplicative_expression_2, 0, lm89), (.additive_expression_1, 0, lm88), (.additive_expression_2, 0, lm88), (.shift_expression_1, 0, lm81), (.shift_expression_2, 0, lm81), (.shift_expression_3, 0, lm81), (.relational_expression_1, 0, lm36), (.relational_expression_2, 0, lm36), (.relational_expression_3, 0, lm36), (.relational_expression_4, 0, lm36), (.relational_expression_5, 0, lm36), (.relational_expression_6, 0, lm36), (.relational_expression_7, 0, lm36), (.short_circuit_and_expression_1, 0, lm15), (.short_circuit_and_expression_2, 0, lm15), (.short_circuit_or_expression_1, 0, lm16), (.short_circuit_or_expression_2, 0, lm16), (.binary_or_expression_1, 0, lm17), (.binary_or_expression_2, 0, lm17), (.binary_and_expression_1, 0, lm14), (.binary_and_expression_2, 0, lm14), (.binary_xor_expression_1, 0, lm18), (.binary_xor_expression_2, 0, lm18), (.bitwise_expression_1, 0, lm2), (.bitwise_expression_2, 0, lm2), (.bitwise_expression_3, 0, lm2), (.expression_1, 0, lm2), (.expression_2, 0, lm2), (.expression_3, 0, lm2), (.expression_4, 0, lm2), (.else_if_clause, 2, lm72)])
              .empty))))
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.hex_float_literal_3, 1, lm4)])
              .empty)
            (.node
              (.leaf [(.group_attr, 5, lm6)])
              .empty))
          (.node
            (.node
              (.leaf [(.subgroup_size_attr, 2, lm6)])
              .empty)
            (.node
              (.leaf [(.switch_statement, 3, lm13), (.switch_body, 0, lm13), (.abbreviation_8_1, 0, lm2), (.abbreviation_8_2, 0, lm2)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.enable_extension_list, 3, lm3)])
              .empty)
            (.node
              (.leaf [(.builtin_attr_1, 6, lm6)])
              .empty))
          (.node
            (.node
              (.leaf [(.literal_1, 0, lm0), (.literal_2, 0, lm0), (.literal_3, 0, lm0), (.bool_literal_1, 0, lm0), (.bool_literal_2, 0, lm0), (.int_literal_1, 0, lm0), (.int_literal_2, 0, lm0), (.decimal_int_literal_1, 0, lm0), (.decimal_int_literal_2, 0, lm0), (.hex_int_literal, 0, lm0), (.float_literal_1, 0, lm0), (.float_literal_2, 0, lm0), (.decimal_float_literal_1, 0, lm0), (.decimal_float_literal_2, 0, lm0), (.decimal_float_literal_3, 0, lm0), (.decimal_float_literal_4, 0, lm0), (.decimal_float_literal_5, 0, lm0), (.hex_float_literal_1, 0, lm0), (.hex_float_literal_2, 0, lm0), (.hex_float_literal_3, 0, lm0), (.ident, 0, lm49), (.ident_pattern_token, 0, lm49), (.template_elaborated_ident, 0, lm80), (.primary_expression_1, 0, lm0), (.primary_expression_2, 0, lm0), (.primary_expression_3, 0, lm0), (.primary_expression_4, 0, lm0), (.call_expression, 0, lm0), (.call_phrase, 0, lm0), (.paren_expression, 0, lm0), (.unary_expression_1, 0, lm11), (.unary_expression_2, 0, lm11), (.unary_expression_3, 0, lm11), (.unary_expression_4, 0, lm11), (.unary_expression_5, 0, lm11), (.unary_expression_6, 0, lm11), (.singular_expression, 0, lm11), (.multiplicative_expression_1, 0, lm48), (.multiplicative_expression_2, 0, lm48), (.additive_expression_1, 0, lm47), (.additive_expression_2, 0, lm47), (.shift_expression_1, 0, lm33), (.shift_expression_2, 0, lm33), (.shift_expression_3, 0, lm33), (.relational_expression_1, 0, lm10), (.relational_expression_2, 0, lm10), (.relational_expression_3, 0, lm10), (.relational_expression_4, 0, lm10), (.relational_expression_5, 0, lm10), (.relational_expression_6, 0, lm10), (.relational_expression_7, 0, lm10), (.short_circuit_and_expression_1, 0, lm15), (.short_circuit_and_expression_2, 0, lm15), (.short_circuit_or_expression_1, 0, lm16), (.short_circuit_or_expression_2, 0, lm16), (.binary_or_expression_1, 0, lm17), (.binary_or_expression_2, 0, lm17), (.binary_and_expression_1, 0, lm14), (.binary_and_expression_2, 0, lm14), (.binary_xor_expression_1, 0, lm18), (.binary_xor_expression_2, 0, lm18), (.bitwise_expression_1, 0, lm8), (.bitwise_expression_2, 0, lm8), (.bitwise_expression_3, 0, lm8), (.expression_1, 0, lm8), (.expression_2, 0, lm8), (.expression_3, 0, lm8), (.expression_4, 0, lm8), (.blend_src_attr, 3, lm6)])
              .empty)
            (.node
              (.leaf [(.abbreviation_25_2, 1, lm12)])
              .empty))))))

private def certSub12 : BTree (List (Production × Nat × Nat)) :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.enable_extension_name, 1, lm52)])
              .empty)
            (.node
              (.leaf [(.struct_member, 2, lm73)])
              .empty))
          (.node
            (.node
              (.leaf [(.unary_expression_5, 2, lm27)])
              .empty)
            (.node
              (.leaf [(.abbreviation_24_2, 1, lm3)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.component_or_swizzle_specifier_1, 0, lm27), (.component_or_swizzle_specifier_2, 0, lm27), (.component_or_swizzle_specifier_3, 0, lm27), (.singular_expression, 1, lm27), (.abbreviation_14_1, 0, lm27), (.abbreviation_14_2, 0, lm27)])
              .empty)
            (.node
              (.leaf [(.break_statement, 1, lm3)])
              .empty))
          (.node
            (.node
              (.leaf [(.member_ident, 0, lm92), (.ident_pattern_token, 0, lm92), (.struct_member, 1, lm73), (.attribute_1, 0, lm7), (.attribute_2, 0, lm7), (.attribute_3, 0, lm7), (.attribute_4, 0, lm7), (.attribute_5, 0, lm7), (.attribute_6, 0, lm7), (.attribute_7, 0, lm7), (.attribute_8, 0, lm7), (.attribute_9, 0, lm7), (.attribute_10, 0, lm7), (.attribute_11, 0, lm7), (.attribute_12, 0, lm7), (.attribute_13, 0, lm7), (.attribute_14, 0, lm7), (.attribute_15, 0, lm7), (.attribute_16, 0, lm7), (.attribute_17, 0, lm7), (.attribute_18, 0, lm7), (.attribute_19, 0, lm7), (.align_attr, 0, lm7), (.binding_attr, 0, lm7), (.blend_src_attr, 0, lm7), (.builtin_attr_1, 0, lm7), (.builtin_attr_2, 0, lm7), (.const_attr, 0, lm7), (.diagnostic_attr, 0, lm7), (.group_attr, 0, lm7), (.id_attr, 0, lm7), (.interpolate_attr_1, 0, lm7), (.interpolate_attr_2, 0, lm7), (.invariant_attr, 0, lm7), (.location_attr, 0, lm7), (.must_use_attr, 0, lm7), (.size_attr, 0, lm7), (.subgroup_size_attr, 0, lm7), (.workgroup_size_attr_1, 0, lm7), (.workgroup_size_attr_2, 0, lm7), (.workgroup_size_attr_3, 0, lm7), (.vertex_attr, 0, lm7), (.fragment_attr, 0, lm7), (.compute_attr, 0, lm7), (.abbreviation_8_2, 1, lm7)])
              .empty)
            (.node
              (.leaf [(.for_statement, 4, lm13)])
              .empty))))
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.type_alias_decl, 2, lm3)])
              .empty)
            (.node
              (.leaf [(.literal_1, 0, lm23), (.literal_2, 0, lm23), (.literal_3, 0, lm23), (.bool_literal_1, 0, lm23), (.bool_literal_2, 0, lm23), (.int_literal_1, 0, lm23), (.int_literal_2, 0, lm23), (.decimal_int_literal_1, 0, lm23), (.decimal_int_literal_2, 0, lm23), (.hex_int_literal, 0, lm23), (.float_literal_1, 0, lm23), (.float_literal_2, 0, lm23), (.decimal_float_literal_1, 0, lm23), (.decimal_float_literal_2, 0, lm23), (.decimal_float_literal_3, 0, lm23), (.decimal_float_literal_4, 0, lm23), (.decimal_float_literal_5, 0, lm23), (.hex_float_literal_1, 0, lm23), (.hex_float_literal_2, 0, lm23), (.hex_float_literal_3, 0, lm23), (.ident, 0, lm127), (.ident_pattern_token, 0, lm127), (.template_arg_expression, 0, lm53), (.template_elaborated_ident, 0, 0x1000000007fffca8002000002), (.primary_expression_1, 0, lm23), (.primary_expression_2, 0, lm23), (.primary_expression_3, 0, lm23), (.primary_expression_4, 0, lm23), (.call_expression, 0, lm23), (.call_phrase, 0, lm23), (.paren_expression, 0, lm23), (.unary_expression_1, 0, lm77), (.unary_expression_2, 0, lm77), (.unary_expression_3, 0, lm77), (.unary_expression_4, 0, lm77), (.unary_expression_5, 0, lm77), (.unary_expression_6, 0, lm77), (.singular_expression, 0, lm77), (.multiplicative_expression_1, 0, lm126), (.multiplicative_expression_2, 0, lm126), (.additive_expression_1, 0, lm125), (.additive_expression_2, 0, lm125), (.shift_expression_1, 0, lm110), (.shift_expression_2, 0, lm110), (.shift_expression_3, 0, lm110), (.relational_expression_1, 0, lm76), (.relational_expression_2, 0, lm76), (.relational_expression_3, 0, lm76), (.relational_expression_4, 0, lm76), (.relational_expression_5, 0, lm76), (.relational_expression_6, 0, lm76), (.relational_expression_7, 0, lm76), (.short_circuit_and_expression_1, 0, lm15), (.short_circuit_and_expression_2, 0, lm15), (.short_circuit_or_expression_1, 0, lm16), (.short_circuit_or_expression_2, 0, lm16), (.binary_or_expression_1, 0, lm17), (.binary_or_expression_2, 0, lm17), (.binary_and_expression_1, 0, lm14), (.binary_and_expression_2, 0, lm14), (.binary_xor_expression_1, 0, lm18), (.binary_xor_expression_2, 0, lm18), (.bitwise_expression_1, 0, lm53), (.bitwise_expression_2, 0, lm53), (.bitwise_expression_3, 0, lm53), (.expression_1, 0, lm53), (.expression_2, 0, lm53), (.expression_3, 0, lm53), (.expression_4, 0, lm53), (.abbreviation_4_2, 1, lm91), (.abbreviation_32, 1, lm53)])
              .empty))
          (.node
            (.node
              (.leaf [(.global_value_decl_2, 3, lm3), (.abbreviation_11_1, 0, lm3), (.abbreviation_11_2, 0, lm3), (.abbreviation_37, 0, lm3)])
              .empty)
            (.node
              (.leaf [(.if_statement, 2, lm13), (.abbreviation_17_1, 0, lm72), (.abbreviation_17_2, 0, lm72)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.attribute_6, 1, lm6)])
              .empty)
            (.node
              (.leaf [(.struct_member, 4, lm73)])
              .empty))
          (.node
            (.node
              (.leaf [(.relational_expression_4, 3, lm34)])
              .empty)
            (.node
              (.leaf [(.case_clause, 2, lm51), (.abbreviation_20_1, 0, lm2), (.abbreviation_20_2, 0, lm2)])
              .empty)))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.global_decl_1, 1, lm32)])
              .empty)
            (.node
              (.leaf [(.builtin_attr_1, 4, lm6), (.builtin_attr_2, 4, lm6), (.abbreviation_4_1, 0, lm12), (.abbreviation_4_2, 0, lm12)])
              .empty))
          (.node
            (.node
              (.leaf [(.literal_1, 0, lm25), (.literal_2, 0, lm25), (.literal_3, 0, lm25), (.bool_literal_1, 0, lm25), (.bool_literal_2, 0, lm25), (.int_literal_1, 0, lm25), (.int_literal_2, 0, lm25), (.decimal_int_literal_1, 0, lm25), (.decimal_int_literal_2, 0, lm25), (.hex_int_literal, 0, lm25), (.float_literal_1, 0, lm25), (.float_literal_2, 0, lm25), (.decimal_float_literal_1, 0, lm25), (.decimal_float_literal_2, 0, lm25), (.decimal_float_literal_3, 0, lm25), (.decimal_float_literal_4, 0, lm25), (.decimal_float_literal_5, 0, lm25), (.hex_float_literal_1, 0, lm25), (.hex_float_literal_2, 0, lm25), (.hex_float_literal_3, 0, lm25), (.ident, 0, lm132), (.ident_pattern_token, 0, lm132), (.template_elaborated_ident, 0, 0x1080000001fe74f8142000003), (.primary_expression_1, 0, lm25), (.primary_expression_2, 0, lm25), (.primary_expression_3, 0, lm25), (.primary_expression_4, 0, lm25), (.call_expression, 0, lm25), (.call_phrase, 0, lm25), (.paren_expression, 0, lm25), (.unary_expression_1, 0, lm57), (.unary_expression_2, 0, lm57), (.unary_expression_3, 0, lm57), (.unary_expression_4, 0, lm57), (.unary_expression_5, 0, lm57), (.unary_expression_6, 0, lm57), (.singular_expression, 0, lm57), (.multiplicative_expression_2, 2, lm57)])
              .empty)
            (.node
              (.leaf [(.increment_statement, 2, lm35)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.const_assert, 2, lm3)])
              .empty)
            (.node
              (.leaf [(.statement_3, 1, lm13)])
              .empty))
          (.node
            (.node
              (.leaf [(.swizzle_name_5, 1, lm60)])
              .empty)
            (.node
              (.leaf [(.else_clause, 2, lm13)])
              .empty))))
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.literal_1, 0, lm39), (.literal_2, 0, lm39), (.literal_3, 0, lm39), (.bool_literal_1, 0, lm39), (.bool_literal_2, 0, lm39), (.int_literal_1, 0, lm39), (.int_literal_2, 0, lm39), (.decimal_int_literal_1, 0, lm39), (.decimal_int_literal_2, 0, lm39), (.hex_int_literal, 0, lm39), (.float_literal_1, 0, lm39), (.float_literal_2, 0, lm39), (.decimal_float_literal_1, 0, lm39), (.decimal_float_literal_2, 0, lm39), (.decimal_float_literal_3, 0, lm39), (.decimal_float_literal_4, 0, lm39), (.decimal_float_literal_5, 0, lm39), (.hex_float_literal_1, 0, lm39), (.hex_float_literal_2, 0, lm39), (.hex_float_literal_3, 0, lm39), (.ident, 0, 0x7fffcb8001000002), (.ident_pattern_token, 0, 0x7fffcb8001000002), (.template_elaborated_ident, 0, 0x7fffcb8000000002), (.primary_expression_1, 0, lm39), (.primary_expression_2, 0, lm39), (.primary_expression_3, 0, lm39), (.primary_expression_4, 0, lm39), (.call_expression, 0, lm39), (.call_phrase, 0, lm39), (.paren_expression, 0, lm39), (.paren_expression, 1, lm4), (.unary_expression_1, 0, lm97), (.unary_expression_2, 0, lm97), (.unary_expression_3, 0, lm97), (.unary_expression_4, 0, lm97), (.unary_expression_5, 0, lm97), (.unary_expression_6, 0, lm97), (.singular_expression, 0, lm97), (.multiplicative_expression_1, 0, 0x1fe7490000000000), (.multiplicative_expression_2, 0, 0x1fe7490000000000), (.additive_expression_1, 0, 0x1fe4090000000000), (.additive_expression_2, 0, 0x1fe4090000000000), (.shift_expression_1, 0, lm138), (.shift_expression_2, 0, lm138), (.shift_expression_3, 0, lm138), (.relational_expression_1, 0, lm95), (.relational_expression_2, 0, lm95), (.relational_expression_3, 0, lm95), (.relational_expression_4, 0, lm95), (.relational_expression_5, 0, lm95), (.relational_expression_6, 0, lm95), (.relational_expression_7, 0, lm95), (.short_circuit_and_expression_1, 0, lm15), (.short_circuit_and_expression_2, 0, lm15), (.short_circuit_or_expression_1, 0, lm16), (.short_circuit_or_expression_2, 0, lm16), (.binary_or_expression_1, 0, lm17), (.binary_or_expression_2, 0, lm17), (.binary_and_expression_1, 0, lm14), (.binary_and_expression_2, 0, lm14), (.binary_xor_expression_1, 0, lm18), (.binary_xor_expression_2, 0, lm18), (.bitwise_expression_1, 0, lm12), (.bitwise_expression_2, 0, lm12), (.bitwise_expression_3, 0, lm12), (.expression_1, 0, lm12), (.expression_2, 0, lm12), (.expression_3, 0, lm12), (.expression_4, 0, lm12)])
              .empty)
            (.node
              (.leaf [(.id_attr, 5, lm6)])
              .empty))
          (.node
            (.node
              (.leaf [(.workgroup_size_attr_1, 2, lm6), (.workgroup_size_attr_2, 2, lm6), (.workgroup_size_attr_3, 2, lm6)])
              .empty)
            (.node
              (.leaf [(.loop_statement, 3, lm13), (.attribute_1, 0, lm2), (.attribute_2, 0, lm2), (.attribute_3, 0, lm2), (.attribute_4, 0, lm2), (.attribute_5, 0, lm2), (.attribute_6, 0, lm2), (.attribute_7, 0, lm2), (.attribute_8, 0, lm2), (.attribute_9, 0, lm2), (.attribute_10, 0, lm2), (.attribute_11, 0, lm2), (.attribute_12, 0, lm2), (.attribute_13, 0, lm2), (.attribute_14, 0, lm2), (.attribute_15, 0, lm2), (.attribute_16, 0, lm2), (.attribute_17, 0, lm2), (.attribute_18, 0, lm2), (.attribute_19, 0, lm2), (.align_attr, 0, lm2), (.binding_attr, 0, lm2), (.blend_src_attr, 0, lm2), (.builtin_attr_1, 0, lm2), (.builtin_attr_2, 0, lm2), (.const_attr, 0, lm2), (.diagnostic_attr, 0, lm2), (.group_attr, 0, lm2), (.id_attr, 0, lm2), (.interpolate_attr_1, 0, lm2), (.interpolate_attr_2, 0, lm2), (.invariant_attr, 0, lm2), (.location_attr, 0, lm2), (.must_use_attr, 0, lm2), (.size_attr, 0, lm2), (.subgroup_size_attr, 0, lm2), (.workgroup_size_attr_1, 0, lm2), (.workgroup_size_attr_2, 0, lm2), (.workgroup_size_attr_3, 0, lm2), (.vertex_attr, 0, lm2), (.fragment_attr, 0, lm2), (.compute_attr, 0, lm2), (.abbreviation_8_2, 1, lm2)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.abbreviation_5_2, 2, lm52)])
              .empty)
            (.node
              (.leaf [(.group_attr, 6, lm6)])
              .empty))
          (.node
            (.node
              (.leaf [(.ident_pattern_token, 0, lm8), (.builtin_value_name, 0, lm8), (.builtin_attr_1, 3, lm6), (.builtin_attr_2, 3, lm6)])
              .empty)
            (.node
              (.leaf [(.for_update_2, 1, lm12)])
              .empty))))))

private def certSub13 : BTree (List (Production × Nat × Nat)) :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.enable_extension_list, 1, lm3), (.abbreviation_5_1, 0, lm52), (.abbreviation_5_2, 0, lm52)])
              .empty)
            (.node
              (.leaf [(.template_list, 3, lm134)])
              .empty))
          (.node
            (.node
              (.leaf [(.unary_expression_6, 2, lm27)])
              .empty)
            (.node
              (.leaf [(.return_statement, 2, lm3)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.primary_expression_2, 1, lm4)])
              .empty)
            (.node
              (.leaf [(.continue_statement, 1, lm3)])
              .empty))
          (.node
            (.node
              (.leaf [(.type_alias_decl, 4, lm3)])
              .empty)
            (.node
              (.leaf [(.abbreviation_23_2, 1, lm3)])
              .empty))))
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.optionally_typed_ident, 1, lm61), (.abbreviation_10_1, 0, lm61), (.abbreviation_10_2, 0, lm61), (.abbreviation_36, 0, lm61)])
              .empty)
            (.node
              (.leaf [(.template_arg_comma_list, 3, lm91)])
              .empty))
          (.node
            (.node
              (.leaf [(.function_header, 2, lm2)])
              .empty)
            (.node
              (.leaf [(.abbreviation_41, 2, lm8)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.attribute_7, 1, lm6)])
              .empty)
            (.node
              (.leaf [(.abbreviation_32, 2, lm53)])
              .empty))
          (.node
            (.node
              (.leaf [(.relational_expression_5, 3, lm34)])
              .empty)
            (.node
              (.leaf [(.case_selectors, 1, lm99), (.abbreviation_21_1, 0, lm41), (.abbreviation_21_2, 0, lm41)])
              .empty)))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.global_decl_2, 1, lm32)])
              .empty)
            (.node
              (.leaf [(.group_attr, 4, lm6), (.abbreviation_4_1, 0, lm12), (.abbreviation_4_2, 0, lm12)])
              .empty))
          (.node
            (.node
              (.leaf [(.additive_operator_2, 1, lm21)])
              .empty)
            (.node
              (.leaf [(.decrement_statement, 2, lm35)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.global_decl_3, 2, lm32)])
              .empty)
            (.node
              (.leaf [(.statement_4, 1, lm13)])
              .empty))
          (.node
            (.node
              (.leaf [(.swizzle_name_6, 1, lm60)])
              .empty)
            (.node
              (.leaf [(.workgroup_size_attr_3, 10, lm6)])
              .empty))))
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.literal_1, 0, lm4), (.literal_2, 0, lm4), (.literal_3, 0, lm4), (.bool_literal_1, 0, lm4), (.bool_literal_2, 0, lm4), (.int_literal_1, 0, lm4), (.int_literal_2, 0, lm4), (.decimal_int_literal_1, 0, lm4), (.decimal_int_literal_2, 0, lm4), (.hex_int_literal, 0, lm4), (.float_literal_1, 0, lm4), (.float_literal_2, 0, lm4), (.decimal_float_literal_1, 0, lm4), (.decimal_float_literal_2, 0, lm4), (.decimal_float_literal_3, 0, lm4), (.decimal_float_literal_4, 0, lm4), (.decimal_float_literal_5, 0, lm4), (.hex_float_literal_1, 0, lm4), (.hex_float_literal_2, 0, lm4), (.hex_float_literal_3, 0, lm4), (.ident, 0, lm86), (.ident_pattern_token, 0, lm86), (.template_elaborated_ident, 0, lm114), (.primary_expression_1, 0, lm4), (.primary_expression_2, 0, lm4), (.primary_expression_3, 0, lm4), (.primary_expression_4, 0, lm4), (.call_expression, 0, lm4), (.call_phrase, 0, lm4), (.paren_expression, 0, lm4), (.unary_expression_1, 0, lm27), (.unary_expression_2, 0, lm27), (.unary_expression_2, 1, lm27), (.unary_expression_3, 0, lm27), (.unary_expression_4, 0, lm27), (.unary_expression_5, 0, lm27), (.unary_expression_6, 0, lm27), (.singular_expression, 0, lm27)])
              .empty)
            (.node
              (.leaf [(.ident_pattern_token, 0, lm8), (.interpolate_sampling_name, 0, lm8), (.interpolate_attr_2, 5, lm6), (.abbreviation_4_2, 1, lm12)])
              .empty))
          (.node
            (.node
              (.leaf [(.vertex_attr, 2, lm6)])
              .empty)
            (.node
              (.leaf [(.ident, 0, lm85), (.ident_pattern_token, 0, lm85), (.template_elaborated_ident, 0, lm63), (.variable_or_value_statement_1, 0, lm3), (.variable_or_value_statement_2, 0, lm3), (.variable_or_value_statement_3, 0, lm3), (.variable_or_value_statement_4, 0, lm3), (.variable_decl, 0, lm61), (.call_expression, 0, lm59), (.call_phrase, 0, lm121), (.lhs_expression_1, 0, lm71), (.lhs_expression_2, 0, lm71), (.lhs_expression_3, 0, lm71), (.core_lhs_expression_1, 0, lm59), (.core_lhs_expression_2, 0, lm59), (.core_lhs_expression_3, 0, lm59), (.assignment_statement_1, 0, lm3), (.assignment_statement_2, 0, lm3), (.increment_statement, 0, lm3), (.decrement_statement, 0, lm3), (.for_statement, 3, lm13), (.for_header, 0, lm12), (.for_init_1, 0, lm3), (.for_init_2, 0, lm3), (.for_init_3, 0, lm3), (.func_call_statement, 0, lm3), (.variable_updating_statement_1, 0, lm3), (.variable_updating_statement_2, 0, lm3), (.variable_updating_statement_3, 0, lm3), (.abbreviation_23_1, 0, lm3), (.abbreviation_23_2, 0, lm3)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.ident_pattern_token, 0, lm52), (.language_extension_name, 0, lm52), (.abbreviation_4_2, 1, lm3), (.abbreviation_34, 1, lm52)])
              .empty)
            (.node
              (.leaf [(.id_attr, 6, lm6)])
              .empty))
          (.node
            (.node
              (.leaf [(.literal_1, 0, lm0), (.literal_2, 0, lm0), (.literal_3, 0, lm0), (.bool_literal_1, 0, lm0), (.bool_literal_2, 0, lm0), (.int_literal_1, 0, lm0), (.int_literal_2, 0, lm0), (.decimal_int_literal_1, 0, lm0), (.decimal_int_literal_2, 0, lm0), (.hex_int_literal, 0, lm0), (.float_literal_1, 0, lm0), (.float_literal_2, 0, lm0), (.decimal_float_literal_1, 0, lm0), (.decimal_float_literal_2, 0, lm0), (.decimal_float_literal_3, 0, lm0), (.decimal_float_literal_4, 0, lm0), (.decimal_float_literal_5, 0, lm0), (.hex_float_literal_1, 0, lm0), (.hex_float_literal_2, 0, lm0), (.hex_float_literal_3, 0, lm0), (.ident, 0, lm49), (.ident_pattern_token, 0, lm49), (.template_elaborated_ident, 0, lm80), (.primary_expression_1, 0, lm0), (.primary_expression_2, 0, lm0), (.primary_expression_3, 0, lm0), (.primary_expression_4, 0, lm0), (.call_expression, 0, lm0), (.call_phrase, 0, lm0), (.paren_expression, 0, lm0), (.unary_expression_1, 0, lm11), (.unary_expression_2, 0, lm11), (.unary_expression_3, 0, lm11), (.unary_expression_4, 0, lm11), (.unary_expression_5, 0, lm11), (.unary_expression_6, 0, lm11), (.singular_expression, 0, lm11), (.multiplicative_expression_1, 0, lm48), (.multiplicative_expression_2, 0, lm48), (.additive_expression_1, 0, lm47), (.additive_expression_2, 0, lm47), (.shift_expression_1, 0, lm33), (.shift_expression_2, 0, lm33), (.shift_expression_3, 0, lm33), (.relational_expression_1, 0, lm10), (.relational_expression_2, 0, lm10), (.relational_expression_3, 0, lm10), (.relational_expression_4, 0, lm10), (.relational_expression_5, 0, lm10), (.relational_expression_6, 0, lm10), (.relational_expression_7, 0, lm10), (.short_circuit_and_expression_1, 0, lm15), (.short_circuit_and_expression_2, 0, lm15), (.short_circuit_or_expression_1, 0, lm16), (.short_circuit_or_expression_2, 0, lm16), (.binary_or_expression_1, 0, lm17), (.binary_or_expression_2, 0, lm17), (.binary_and_expression_1, 0, lm14), (.binary_and_expression_2, 0, lm14), (.binary_xor_expression_1, 0, lm18), (.binary_xor_expression_2, 0, lm18), (.bitwise_expression_1, 0, lm8), (.bitwise_expression_2, 0, lm8), (.bitwise_expression_3, 0, lm8), (.expression_1, 0, lm8), (.expression_2, 0, lm8), (.expression_3, 0, lm8), (.expression_4, 0, lm8), (.group_attr, 3, lm6)])
              .empty)
            (.node
              (.leaf [(.for_update_1, 1, lm12)])
              .empty))))))

private def certSub14 : BTree (List (Production × Nat × Nat)) :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.enable_directive, 2, lm58)])
              .empty)
            (.node
              (.leaf [(.template_arg_comma_list, 2, lm91), (.abbreviation_3_2, 1, lm53), (.abbreviation_4_1, 0, lm91), (.abbreviation_4_2, 0, lm91), (.abbreviation_32, 0, lm53)])
              .empty))
          (.node
            (.node
              (.leaf [(.literal_1, 0, lm23), (.literal_2, 0, lm23), (.literal_3, 0, lm23), (.bool_literal_1, 0, lm23), (.bool_literal_2, 0, lm23), (.int_literal_1, 0, lm23), (.int_literal_2, 0, lm23), (.decimal_int_literal_1, 0, lm23), (.decimal_int_literal_2, 0, lm23), (.hex_int_literal, 0, lm23), (.float_literal_1, 0, lm23), (.float_literal_2, 0, lm23), (.decimal_float_literal_1, 0, lm23), (.decimal_float_literal_2, 0, lm23), (.decimal_float_literal_3, 0, lm23), (.decimal_float_literal_4, 0, lm23), (.decimal_float_literal_5, 0, lm23), (.hex_float_literal_1, 0, lm23), (.hex_float_literal_2, 0, lm23), (.hex_float_literal_3, 0, lm23), (.ident, 0, lm127), (.ident_pattern_token, 0, lm127), (.template_list, 1, lm134), (.template_arg_comma_list, 0, lm91), (.template_arg_expression, 0, lm53), (.template_elaborated_ident, 0, 0x1000000007fffca8002000002), (.primary_expression_1, 0, lm23), (.primary_expression_2, 0, lm23), (.primary_expression_3, 0, lm23), (.primary_expression_4, 0, lm23), (.call_expression, 0, lm23), (.call_phrase, 0, lm23), (.paren_expression, 0, lm23), (.unary_expression_1, 0, lm77), (.unary_expression_2, 0, lm77), (.unary_expression_3, 0, lm77), (.unary_expression_4, 0, lm77), (.unary_expression_5, 0, lm77), (.unary_expression_6, 0, lm77), (.singular_expression, 0, lm77), (.multiplicative_expression_1, 0, lm126), (.multiplicative_expression_2, 0, lm126), (.additive_expression_1, 0, lm125), (.additive_expression_2, 0, lm125), (.shift_expression_1, 0, lm110), (.shift_expression_2, 0, lm110), (.shift_expression_3, 0, lm110), (.relational_expression_1, 0, lm76), (.relational_expression_2, 0, lm76), (.relational_expression_3, 0, lm76), (.relational_expression_4, 0, lm76), (.relational_expression_5, 0, lm76), (.relational_expression_6, 0, lm76), (.relational_expression_7, 0, lm76), (.short_circuit_and_expression_1, 0, lm15), (.short_circuit_and_expression_2, 0, lm15), (.short_circuit_or_expression_1, 0, lm16), (.short_circuit_or_expression_2, 0, lm16), (.binary_or_expression_1, 0, lm17), (.binary_or_expression_2, 0, lm17), (.binary_and_expression_1, 0, lm14), (.binary_and_expression_2, 0, lm14), (.binary_xor_expression_1, 0, lm18), (.binary_xor_expression_2, 0, lm18), (.bitwise_expression_1, 0, lm53), (.bitwise_expression_2, 0, lm53), (.bitwise_expression_3, 0, lm53), (.expression_1, 0, lm53), (.expression_2, 0, lm53), (.expression_3, 0, lm53), (.expression_4, 0, lm53)])
              .empty)
            (.node
              (.leaf [(.statement_12, 2, lm13)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.call_expression, 1, lm60)])
              .empty)
            (.node
              (.leaf [(.literal_1, 0, lm1), (.literal_2, 0, lm1), (.literal_3, 0, lm1), (.bool_literal_1, 0, lm1), (.bool_literal_2, 0, lm1), (.int_literal_1, 0, lm1), (.int_literal_2, 0, lm1), (.decimal_int_literal_1, 0, lm1), (.decimal_int_literal_2, 0, lm1), (.hex_int_literal, 0, lm1), (.float_literal_1, 0, lm1), (.float_literal_2, 0, lm1), (.decimal_float_literal_1, 0, lm1), (.decimal_float_literal_2, 0, lm1), (.decimal_float_literal_3, 0, lm1), (.decimal_float_literal_4, 0, lm1), (.decimal_float_literal_5, 0, lm1), (.hex_float_literal_1, 0, lm1), (.hex_float_literal_2, 0, lm1), (.hex_float_literal_3, 0, lm1), (.ident, 0, lm66), (.ident_pattern_token, 0, lm66), (.template_elaborated_ident, 0, lm87), (.primary_expression_1, 0, lm1), (.primary_expression_2, 0, lm1), (.primary_expression_3, 0, lm1), (.primary_expression_4, 0, lm1), (.call_expression, 0, lm1), (.call_phrase, 0, lm1), (.paren_expression, 0, lm1), (.unary_expression_1, 0, lm20), (.unary_expression_2, 0, lm20), (.unary_expression_3, 0, lm20), (.unary_expression_4, 0, lm20), (.unary_expression_5, 0, lm20), (.unary_expression_6, 0, lm20), (.singular_expression, 0, lm20), (.multiplicative_expression_1, 0, lm65), (.multiplicative_expression_2, 0, lm65), (.additive_expression_1, 0, lm64), (.additive_expression_2, 0, lm64), (.shift_expression_1, 0, lm38), (.shift_expression_2, 0, lm38), (.shift_expression_3, 0, lm38), (.relational_expression_1, 0, lm19), (.relational_expression_2, 0, lm19), (.relational_expression_3, 0, lm19), (.relational_expression_4, 0, lm19), (.relational_expression_5, 0, lm19), (.relational_expression_6, 0, lm19), (.relational_expression_7, 0, lm19), (.short_circuit_and_expression_1, 0, lm15), (.short_circuit_and_expression_2, 0, lm15), (.short_circuit_or_expression_1, 0, lm16), (.short_circuit_or_expression_2, 0, lm16), (.binary_or_expression_1, 0, lm17), (.binary_or_expression_2, 0, lm17), (.binary_and_expression_1, 0, lm14), (.binary_and_expression_2, 0, lm14), (.binary_xor_expression_1, 0, lm18), (.binary_xor_expression_2, 0, lm18), (.bitwise_expression_1, 0, lm3), (.bitwise_expression_2, 0, lm3), (.bitwise_expression_3, 0, lm3), (.expression_1, 0, lm3), (.expression_2, 0, lm3), (.expression_3, 0, lm3), (.expression_4, 0, lm3), (.return_statement, 1, lm3), (.abbreviation_24_1, 0, lm3), (.abbreviation_24_2, 0, lm3)])
              .empty))
          (.node
            (.node
              (.leaf [(.type_specifier, 1, 0x1000000000000010480000001)])
              .empty)
            (.node
              (.leaf [(.for_init_3, 1, lm3)])
              .empty))))
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.global_value_decl_1, 2, lm3)])
              .empty)
            (.node
              (.leaf [(.abbreviation_3_2, 2, lm53)])
              .empty))
          (.node
            (.node
              (.leaf [(.diagnostic_attr, 2, lm6), (.diagnostic_control, 0, lm6)])
              .empty)
            (.node
              (.leaf [(.param, 4, lm8)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.attribute_8, 1, lm6)])
              .empty)
            (.node
              (.leaf [(.abbreviation_38, 2, lm8)])
              .empty))
          (.node
            (.node
              (.leaf [(.relational_expression_6, 3, lm34)])
              .empty)
            (.node
              (.leaf [(.abbreviation_20_2, 1, lm2)])
              .empty)))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.abbreviation_31_2, 1, lm32)])
              .empty)
            (.node
              (.leaf [(.id_attr, 4, lm6), (.abbreviation_4_1, 0, lm12), (.abbreviation_4_2, 0, lm12)])
              .empty))
          (.node
            (.node
              (.leaf [(.additive_operator_1, 1, lm21)])
              .empty)
            (.node
              (.leaf [(.abbreviation_16_2, 1, lm21)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.global_decl_1, 2, lm32)])
              .empty)
            (.node
              (.leaf [(.statement_5, 1, lm13)])
              .empty))
          (.node
            (.node
              (.leaf [(.swizzle_name_7, 1, lm60)])
              .empty)
            (.node
              (.leaf [(.literal_1, 0, lm26), (.literal_2, 0, lm26), (.literal_3, 0, lm26), (.bool_literal_1, 0, lm26), (.bool_literal_2, 0, lm26), (.int_literal_1, 0, lm26), (.int_literal_2, 0, lm26), (.decimal_int_literal_1, 0, lm26), (.decimal_int_literal_2, 0, lm26), (.hex_int_literal, 0, lm26), (.float_literal_1, 0, lm26), (.float_literal_2, 0, lm26), (.decimal_float_literal_1, 0, lm26), (.decimal_float_literal_2, 0, lm26), (.decimal_float_literal_3, 0, lm26), (.decimal_float_literal_4, 0, lm26), (.decimal_float_literal_5, 0, lm26), (.hex_float_literal_1, 0, lm26), (.hex_float_literal_2, 0, lm26), (.hex_float_literal_3, 0, lm26), (.ident, 0, lm133), (.ident_pattern_token, 0, lm133), (.template_elaborated_ident, 0, 0x1080000007fffca8140000002), (.primary_expression_1, 0, lm26), (.primary_expression_2, 0, lm26), (.primary_expression_3, 0, lm26), (.primary_expression_4, 0, lm26), (.call_expression, 0, lm26), (.call_phrase, 0, lm26), (.paren_expression, 0, lm26), (.unary_expression_1, 0, lm79), (.unary_expression_2, 0, lm79), (.unary_expression_3, 0, lm79), (.unary_expression_4, 0, lm79), (.unary_expression_5, 0, lm79), (.unary_expression_6, 0, lm79), (.singular_expression, 0, lm79), (.multiplicative_expression_1, 0, lm131), (.multiplicative_expression_2, 0, lm131), (.additive_expression_1, 0, lm129), (.additive_expression_2, 0, lm129), (.shift_expression_1, 0, lm112), (.shift_expression_2, 0, lm112), (.shift_expression_3, 0, lm112), (.relational_expression_1, 0, lm78), (.relational_expression_2, 0, lm78), (.relational_expression_3, 0, lm78), (.relational_expression_4, 0, lm78), (.relational_expression_5, 0, lm78), (.relational_expression_6, 0, lm78), (.relational_expression_7, 0, lm78), (.short_circuit_and_expression_1, 0, lm15), (.short_circuit_and_expression_2, 0, lm15), (.short_circuit_or_expression_1, 0, lm16), (.short_circuit_or_expression_2, 0, lm16), (.binary_or_expression_1, 0, lm17), (.binary_or_expression_2, 0, lm17), (.binary_and_expression_1, 0, lm14), (.binary_and_expression_2, 0, lm14), (.binary_xor_expression_1, 0, lm18), (.binary_xor_expression_2, 0, lm18), (.bitwise_expression_1, 0, lm41), (.bitwise_expression_2, 0, lm41), (.bitwise_expression_3, 0, lm41), (.expression_1, 0, lm41), (.expression_2, 0, lm41), (.expression_3, 0, lm41), (.expression_4, 0, lm41), (.case_clause, 1, lm51), (.case_selectors, 0, lm99), (.case_selector_1, 0, lm41), (.case_selector_2, 0, lm41)])
              .empty))))
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.literal_1, 0, lm4), (.literal_2, 0, lm4), (.literal_3, 0, lm4), (.bool_literal_1, 0, lm4), (.bool_literal_2, 0, lm4), (.int_literal_1, 0, lm4), (.int_literal_2, 0, lm4), (.decimal_int_literal_1, 0, lm4), (.decimal_int_literal_2, 0, lm4), (.hex_int_literal, 0, lm4), (.float_literal_1, 0, lm4), (.float_literal_2, 0, lm4), (.decimal_float_literal_1, 0, lm4), (.decimal_float_literal_2, 0, lm4), (.decimal_float_literal_3, 0, lm4), (.decimal_float_literal_4, 0, lm4), (.decimal_float_literal_5, 0, lm4), (.hex_float_literal_1, 0, lm4), (.hex_float_literal_2, 0, lm4), (.hex_float_literal_3, 0, lm4), (.ident, 0, lm86), (.ident_pattern_token, 0, lm86), (.template_elaborated_ident, 0, lm114), (.primary_expression_1, 0, lm4), (.primary_expression_2, 0, lm4), (.primary_expression_3, 0, lm4), (.primary_expression_4, 0, lm4), (.call_expression, 0, lm4), (.call_phrase, 0, lm4), (.paren_expression, 0, lm4), (.unary_expression_1, 0, lm27), (.unary_expression_2, 0, lm27), (.unary_expression_3, 0, lm27), (.unary_expression_3, 1, lm27), (.unary_expression_4, 0, lm27), (.unary_expression_5, 0, lm27), (.unary_expression_6, 0, lm27), (.singular_expression, 0, lm27)])
              .empty)
            (.node
              (.leaf [(.interpolate_attr_1, 5, lm6)])
              .empty))
          (.node
            (.node
              (.leaf [(.fragment_attr, 2, lm6)])
              .empty)
            (.node
              (.leaf [(.compound_statement, 0, lm13), (.while_statement, 3, lm13), (.abbreviation_8_1, 0, lm2), (.abbreviation_8_2, 0, lm2)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.language_extension_list, 3, lm3)])
              .empty)
            (.node
              (.leaf [(.interpolate_sampling_name, 1, lm8)])
              .empty))
          (.node
            (.node
              (.leaf [(.literal_1, 0, lm0), (.literal_2, 0, lm0), (.literal_3, 0, lm0), (.bool_literal_1, 0, lm0), (.bool_literal_2, 0, lm0), (.int_literal_1, 0, lm0), (.int_literal_2, 0, lm0), (.decimal_int_literal_1, 0, lm0), (.decimal_int_literal_2, 0, lm0), (.hex_int_literal, 0, lm0), (.float_literal_1, 0, lm0), (.float_literal_2, 0, lm0), (.decimal_float_literal_1, 0, lm0), (.decimal_float_literal_2, 0, lm0), (.decimal_float_literal_3, 0, lm0), (.decimal_float_literal_4, 0, lm0), (.decimal_float_literal_5, 0, lm0), (.hex_float_literal_1, 0, lm0), (.hex_float_literal_2, 0, lm0), (.hex_float_literal_3, 0, lm0), (.ident, 0, lm49), (.ident_pattern_token, 0, lm49), (.template_elaborated_ident, 0, lm80), (.primary_expression_1, 0, lm0), (.primary_expression_2, 0, lm0), (.primary_expression_3, 0, lm0), (.primary_expression_4, 0, lm0), (.call_expression, 0, lm0), (.call_phrase, 0, lm0), (.paren_expression, 0, lm0), (.unary_expression_1, 0, lm11), (.unary_expression_2, 0, lm11), (.unary_expression_3, 0, lm11), (.unary_expression_4, 0, lm11), (.unary_expression_5, 0, lm11), (.unary_expression_6, 0, lm11), (.singular_expression, 0, lm11), (.multiplicative_expression_1, 0, lm48), (.multiplicative_expression_2, 0, lm48), (.additive_expression_1, 0, lm47), (.additive_expression_2, 0, lm47), (.shift_expression_1, 0, lm33), (.shift_expression_2, 0, lm33), (.shift_expression_3, 0, lm33), (.relational_expression_1, 0, lm10), (.relational_expression_2, 0, lm10), (.relational_expression_3, 0, lm10), (.relational_expression_4, 0, lm10), (.relational_expression_5, 0, lm10), (.relational_expression_6, 0, lm10), (.relational_expression_7, 0, lm10), (.short_circuit_and_expression_1, 0, lm15), (.short_circuit_and_expression_2, 0, lm15), (.short_circuit_or_expression_1, 0, lm16), (.short_circuit_or_expression_2, 0, lm16), (.binary_or_expression_1, 0, lm17), (.binary_or_expression_2, 0, lm17), (.binary_and_expression_1, 0, lm14), (.binary_and_expression_2, 0, lm14), (.binary_xor_expression_1, 0, lm18), (.binary_xor_expression_2, 0, lm18), (.bitwise_expression_1, 0, lm8), (.bitwise_expression_2, 0, lm8), (.bitwise_expression_3, 0, lm8), (.expression_1, 0, lm8), (.expression_2, 0, lm8), (.expression_3, 0, lm8), (.expression_4, 0, lm8), (.id_attr, 3, lm6)])
              .empty)
            (.node
              (.leaf [(.for_header, 5, lm12)])
              .empty))))))

private def certSub15 : BTree (List (Production × Nat × Nat)) :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.language_extension_name, 1, lm52)])
              .empty)
            (.node
              (.leaf [(.expression_comma_list, 2, lm12), (.abbreviation_4_1, 0, lm12), (.abbreviation_4_2, 0, lm12), (.abbreviation_13_2, 1, lm8), (.abbreviation_38, 0, lm8)])
              .empty))
          (.node
            (.node
              (.leaf [(.abbreviation_9_2, 1, lm134)])
              .empty)
            (.node
              (.leaf [(.statement_9, 2, lm13)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.primary_expression_4, 1, lm4)])
              .empty)
            (.node
              (.leaf [(.statement_12, 1, lm13)])
              .empty))
          (.node
            (.node
              (.leaf [(.abbreviation_36, 2, lm61)])
              .empty)
            (.node
              (.leaf [(.for_init_2, 1, lm3)])
              .empty))))
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.bool_literal_1, 1, lm4)])
              .empty)
            (.node
              (.leaf [(.literal_1, 0, lm0), (.literal_2, 0, lm0), (.literal_3, 0, lm0), (.bool_literal_1, 0, lm0), (.bool_literal_2, 0, lm0), (.int_literal_1, 0, lm0), (.int_literal_2, 0, lm0), (.decimal_int_literal_1, 0, lm0), (.decimal_int_literal_2, 0, lm0), (.hex_int_literal, 0, lm0), (.float_literal_1, 0, lm0), (.float_literal_2, 0, lm0), (.decimal_float_literal_1, 0, lm0), (.decimal_float_literal_2, 0, lm0), (.decimal_float_literal_3, 0, lm0), (.decimal_float_literal_4, 0, lm0), (.decimal_float_literal_5, 0, lm0), (.hex_float_literal_1, 0, lm0), (.hex_float_literal_2, 0, lm0), (.hex_float_literal_3, 0, lm0), (.ident, 0, lm49), (.ident_pattern_token, 0, lm49), (.template_elaborated_ident, 0, lm80), (.primary_expression_1, 0, lm0), (.primary_expression_2, 0, lm0), (.primary_expression_3, 0, lm0), (.primary_expression_4, 0, lm0), (.call_expression, 0, lm0), (.call_phrase, 0, lm0), (.paren_expression, 0, lm0), (.unary_expression_1, 0, lm11), (.unary_expression_2, 0, lm11), (.unary_expression_3, 0, lm11), (.unary_expression_4, 0, lm11), (.unary_expression_5, 0, lm11), (.unary_expression_6, 0, lm11), (.singular_expression, 0, lm11), (.multiplicative_expression_1, 0, lm48), (.multiplicative_expression_2, 0, lm48), (.additive_expression_1, 0, lm47), (.additive_expression_2, 0, lm47), (.shift_expression_1, 0, lm33), (.shift_expression_2, 0, lm33), (.shift_expression_3, 0, lm33), (.relational_expression_1, 0, lm10), (.relational_expression_2, 0, lm10), (.relational_expression_3, 0, lm10), (.relational_expression_4, 0, lm10), (.relational_expression_5, 0, lm10), (.relational_expression_6, 0, lm10), (.relational_expression_7, 0, lm10), (.short_circuit_and_expression_1, 0, lm15), (.short_circuit_and_expression_2, 0, lm15), (.short_circuit_or_expression_1, 0, lm16), (.short_circuit_or_expression_2, 0, lm16), (.binary_or_expression_1, 0, lm17), (.binary_or_expression_2, 0, lm17), (.binary_and_expression_1, 0, lm14), (.binary_and_expression_2, 0, lm14), (.binary_xor_expression_1, 0, lm18), (.binary_xor_expression_2, 0, lm18), (.bitwise_expression_1, 0, lm8), (.bitwise_expression_2, 0, lm8), (.bitwise_expression_3, 0, lm8), (.expression_1, 0, lm8), (.expression_2, 0, lm8), (.expression_3, 0, lm8), (.expression_4, 0, lm8), (.abbreviation_4_2, 1, lm12), (.abbreviation_38, 1, lm8)])
              .empty))
          (.node
            (.node
              (.leaf [(.const_attr, 2, lm6)])
              .empty)
            (.node
              (.leaf [(.ident, 0, 0x80000000000000041000000), (.ident_pattern_token, 0, 0x80000000000000041000000), (.template_elaborated_ident, 0, lm2), (.attribute_1, 0, lm7), (.attribute_2, 0, lm7), (.attribute_3, 0, lm7), (.attribute_4, 0, lm7), (.attribute_5, 0, lm7), (.attribute_6, 0, lm7), (.attribute_7, 0, lm7), (.attribute_8, 0, lm7), (.attribute_9, 0, lm7), (.attribute_10, 0, lm7), (.attribute_11, 0, lm7), (.attribute_12, 0, lm7), (.attribute_13, 0, lm7), (.attribute_14, 0, lm7), (.attribute_15, 0, lm7), (.attribute_16, 0, lm7), (.attribute_17, 0, lm7), (.attribute_18, 0, lm7), (.attribute_19, 0, lm7), (.align_attr, 0, lm7), (.binding_attr, 0, lm7), (.blend_src_attr, 0, lm7), (.builtin_attr_1, 0, lm7), (.builtin_attr_2, 0, lm7), (.const_attr, 0, lm7), (.diagnostic_attr, 0, lm7), (.group_attr, 0, lm7), (.id_attr, 0, lm7), (.interpolate_attr_1, 0, lm7), (.interpolate_attr_2, 0, lm7), (.invariant_attr, 0, lm7), (.location_attr, 0, lm7), (.must_use_attr, 0, lm7), (.size_attr, 0, lm7), (.subgroup_size_attr, 0, lm7), (.workgroup_size_attr_1, 0, lm7), (.workgroup_size_attr_2, 0, lm7), (.workgroup_size_attr_3, 0, lm7), (.vertex_attr, 0, lm7), (.fragment_attr, 0, lm7), (.compute_attr, 0, lm7), (.abbreviation_8_2, 1, lm7), (.abbreviation_40, 2, lm2)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.attribute_9, 1, lm6)])
              .empty)
            (.node
              (.leaf [(.param, 0, lm8), (.abbreviation_4_2, 1, lm12), (.abbreviation_8_1, 0, lm7), (.abbreviation_8_2, 0, lm7), (.abbreviation_41, 1, lm8)])
              .empty))
          (.node
            (.node
              (.leaf [(.relational_expression_7, 3, lm34)])
              .empty)
            (.node
              (.leaf [(.compound_statement, 0, lm51), (.default_alone_clause, 2, lm51), (.abbreviation_8_1, 0, lm2), (.abbreviation_8_2, 0, lm2)])
              .empty)))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.global_assert, 1, lm32)])
              .empty)
            (.node
              (.leaf [(.interpolate_type_name, 1, lm8)])
              .empty))
          (.node
            (.node
              (.leaf [(.literal_1, 0, lm25), (.literal_2, 0, lm25), (.literal_3, 0, lm25), (.bool_literal_1, 0, lm25), (.bool_literal_2, 0, lm25), (.int_literal_1, 0, lm25), (.int_literal_2, 0, lm25), (.decimal_int_literal_1, 0, lm25), (.decimal_int_literal_2, 0, lm25), (.hex_int_literal, 0, lm25), (.float_literal_1, 0, lm25), (.float_literal_2, 0, lm25), (.decimal_float_literal_1, 0, lm25), (.decimal_float_literal_2, 0, lm25), (.decimal_float_literal_3, 0, lm25), (.decimal_float_literal_4, 0, lm25), (.decimal_float_literal_5, 0, lm25), (.hex_float_literal_1, 0, lm25), (.hex_float_literal_2, 0, lm25), (.hex_float_literal_3, 0, lm25), (.ident, 0, lm132), (.ident_pattern_token, 0, lm132), (.template_elaborated_ident, 0, 0x1080000001fe74f8142000003), (.primary_expression_1, 0, lm25), (.primary_expression_2, 0, lm25), (.primary_expression_3, 0, lm25), (.primary_expression_4, 0, lm25), (.call_expression, 0, lm25), (.call_phrase, 0, lm25), (.paren_expression, 0, lm25), (.unary_expression_1, 0, lm57), (.unary_expression_2, 0, lm57), (.unary_expression_3, 0, lm57), (.unary_expression_4, 0, lm57), (.unary_expression_5, 0, lm57), (.unary_expression_6, 0, lm57), (.singular_expression, 0, lm57), (.multiplicative_expression_1, 0, lm57), (.multiplicative_expression_2, 0, lm57), (.additive_expression_2, 2, lm130)])
              .empty)
            (.node
              (.leaf [(.literal_1, 0, lm22), (.literal_2, 0, lm22), (.literal_3, 0, lm22), (.bool_literal_1, 0, lm22), (.bool_literal_2, 0, lm22), (.int_literal_1, 0, lm22), (.int_literal_2, 0, lm22), (.decimal_int_literal_1, 0, lm22), (.decimal_int_literal_2, 0, lm22), (.hex_int_literal, 0, lm22), (.float_literal_1, 0, lm22), (.float_literal_2, 0, lm22), (.decimal_float_literal_1, 0, lm22), (.decimal_float_literal_2, 0, lm22), (.decimal_float_literal_3, 0, lm22), (.decimal_float_literal_4, 0, lm22), (.decimal_float_literal_5, 0, lm22), (.hex_float_literal_1, 0, lm22), (.hex_float_literal_2, 0, lm22), (.hex_float_literal_3, 0, lm22), (.ident, 0, lm119), (.ident_pattern_token, 0, lm119), (.template_elaborated_ident, 0, 0x7fffcb8000000003), (.primary_expression_1, 0, lm22), (.primary_expression_2, 0, lm22), (.primary_expression_3, 0, lm22), (.primary_expression_4, 0, lm22), (.call_expression, 0, lm22), (.call_phrase, 0, lm22), (.paren_expression, 0, lm22), (.unary_expression_1, 0, lm75), (.unary_expression_2, 0, lm75), (.unary_expression_3, 0, lm75), (.unary_expression_4, 0, lm75), (.unary_expression_5, 0, lm75), (.unary_expression_6, 0, lm75), (.singular_expression, 0, lm75), (.multiplicative_expression_1, 0, lm118), (.multiplicative_expression_2, 0, lm118), (.additive_expression_1, 0, lm117), (.additive_expression_2, 0, lm117), (.shift_expression_1, 0, lm108), (.shift_expression_2, 0, lm108), (.shift_expression_3, 0, lm108), (.relational_expression_1, 0, lm74), (.relational_expression_2, 0, lm74), (.relational_expression_3, 0, lm74), (.relational_expression_4, 0, lm74), (.relational_expression_5, 0, lm74), (.relational_expression_6, 0, lm74), (.relational_expression_7, 0, lm74), (.short_circuit_and_expression_1, 0, lm15), (.short_circuit_and_expression_2, 0, lm15), (.short_circuit_or_expression_1, 0, lm16), (.short_circuit_or_expression_2, 0, lm16), (.binary_or_expression_1, 0, lm17), (.binary_or_expression_2, 0, lm17), (.binary_and_expression_1, 0, lm14), (.binary_and_expression_2, 0, lm14), (.binary_xor_expression_1, 0, lm18), (.binary_xor_expression_2, 0, lm18), (.bitwise_expression_1, 0, lm35), (.bitwise_expression_2, 0, lm35), (.bitwise_expression_3, 0, lm35), (.expression_1, 0, lm35), (.expression_2, 0, lm35), (.expression_3, 0, lm35), (.expression_4, 0, lm35), (.assignment_statement_1, 2, lm35)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.global_decl_2, 2, lm32)])
              .empty)
            (.node
              (.leaf [(.statement_6, 1, lm13)])
              .empty))
          (.node
            (.node
              (.leaf [(.swizzle_name_8, 1, lm60)])
              .empty)
            (.node
              (.leaf [(.default_alone_clause, 1, lm51), (.abbreviation_20_1, 0, lm2), (.abbreviation_20_2, 0, lm2)])
              .empty))))
      (.node
        (.node
          (.node
            (.node
              (.leaf [(.literal_1, 0, lm4), (.literal_2, 0, lm4), (.literal_3, 0, lm4), (.bool_literal_1, 0, lm4), (.bool_literal_2, 0, lm4), (.int_literal_1, 0, lm4), (.int_literal_2, 0, lm4), (.decimal_int_literal_1, 0, lm4), (.decimal_int_literal_2, 0, lm4), (.hex_int_literal, 0, lm4), (.float_literal_1, 0, lm4), (.float_literal_2, 0, lm4), (.decimal_float_literal_1, 0, lm4), (.decimal_float_literal_2, 0, lm4), (.decimal_float_literal_3, 0, lm4), (.decimal_float_literal_4, 0, lm4), (.decimal_float_literal_5, 0, lm4), (.hex_float_literal_1, 0, lm4), (.hex_float_literal_2, 0, lm4), (.hex_float_literal_3, 0, lm4), (.ident, 0, lm86), (.ident_pattern_token, 0, lm86), (.template_elaborated_ident, 0, lm114), (.primary_expression_1, 0, lm4), (.primary_expression_2, 0, lm4), (.primary_expression_3, 0, lm4), (.primary_expression_4, 0, lm4), (.call_expression, 0, lm4), (.call_phrase, 0, lm4), (.paren_expression, 0, lm4), (.unary_expression_1, 0, lm27), (.unary_expression_2, 0, lm27), (.unary_expression_3, 0, lm27), (.unary_expression_4, 0, lm27), (.unary_expression_4, 1, lm27), (.unary_expression_5, 0, lm27), (.unary_expression_6, 0, lm27), (.singular_expression, 0, lm27)])
              .empty)
            (.node
              (.leaf [(.location_attr, 5, lm6)])
              .empty))
          (.node
            (.node
              (.leaf [(.compute_attr, 2, lm6)])
              .empty)
            (.node
              (.leaf [(.if_statement, 3, lm13), (.else_if_clause, 0, lm72), (.else_clause, 0, lm13), (.abbreviation_17_2, 1, lm72), (.abbreviation_18_1, 0, lm13), (.abbreviation_18_2, 0, lm13)])
              .empty)))
        (.node
          (.node
            (.node
              (.leaf [(.abbreviation_6_2, 2, lm52)])
              .empty)
            (.node
              (.leaf [(.interpolate_attr_2, 6, lm6), (.abbreviation_4_1, 0, lm12), (.abbreviation_4_2, 0, lm12)])
              .empty))
          (.node
            (.node
              (.leaf [(.ident_pattern_token, 0, lm8), (.interpolate_attr_1, 3, lm6), (.interpolate_attr_2, 3, lm6), (.interpolate_type_name, 0, lm8)])
              .empty)
            (.node
              (.leaf [(.case_clause, 4, lm51)])
              .empty))))))

private def certTree : BTree (List (Production × Nat × Nat)) :=
  .node
    (.node
      (.node (.node certSub0 certSub8) (.node certSub4 certSub12))
      (.node (.node certSub2 certSub10) (.node certSub6 certSub14)))
    (.node
      (.node (.node certSub1 certSub9) (.node certSub5 certSub13))
      (.node (.node certSub3 certSub11) (.node certSub7 certSub15)))


/-! ## 4. Pure-kernel verification of WGSL's 524-state LALR(1) table -/

private def firstDropMask : List (Symbol Token Nonterminal) → Nat → Nat
  | [], tail => tail
  | .token t :: _, _ => 1 <<< t.ctorIdx
  | .list B :: rest, tail =>
    let f := firstMask B
    if isNullable B then f ||| firstDropMask rest tail else f

private theorem firstDropMask_sound {syms : List (Symbol Token Nonterminal)} {la la' : Option Token}
    {tail : Nat}
    (hf : SymSeqFirst isNullable (fun B t => (firstMask B).testBit t.ctorIdx = true) syms la la')
    (htail : tail.testBit (optTokenIdx la) = true) :
    (firstDropMask syms tail).testBit (optTokenIdx la') = true := by
  induction hf with
  | nil la => simpa [firstDropMask] using htail
  | tok t rest la => simp [firstDropMask, optTokenIdx]
  | @nt_first B rest la t hB =>
    simp only [firstDropMask, optTokenIdx]
    split
    · exact testBit_or_left hB
    · exact hB
  | @nt_skip B rest la la' hnull _ ih =>
    simp only [firstDropMask, hnull, ite_true]
    exact testBit_or_right (ih htail)

private theorem allProds_mem (p : Production) : p ∈ allProds := by
  cases p <;> decide

private theorem prodsOf_complete (p : Production) : p ∈ prodsOf (Production.left p) := by
  cases p <;> decide

private def symNull : Symbol Token Nonterminal → Bool
  | .token _ => false
  | .list B => isNullable B

private def checkNullProds : Bool :=
  allProds.all fun p => if (Production.right p).all symNull then isNullable (Production.left p) else true

private theorem allProds_all_split (f : Production → Bool)
    (h1 : (allProds.take 160).all f = true)
    (h2 : (allProds.drop 160).all f = true) :
    allProds.all f = true := by
  have := List.take_append_drop 160 allProds
  rw [← this, List.all_append, h1, h2]; rfl

private theorem checkNullProds_ok : checkNullProds = true :=
  allProds_all_split _ rfl rfl

private def checkFirstProds : Bool :=
  allProds.all fun p => maskSub (firstDropMask (Production.right p) 0) (firstMask (Production.left p))

private theorem checkFirstProds_ok : checkFirstProds = true :=
  allProds_all_split _ rfl rfl

private theorem wgsl_isNull_sound : ∀ B t, Derives grammar (.list B) t → t.leaves = [] → isNullable B = true := by
  suffices h : ∀ n sym t, Derives grammar sym t → nodeCount t ≤ n → t.leaves = [] → symNull sym = true by
    intro B t hd hl; exact h _ _ _ hd (Nat.le_refl _) hl
  intro n
  induction n with
  | zero =>
    intro sym t hd hsz hl
    cases hd with
    | token _ _ _ => simp [Tree.leaves] at hl
    | node _ _ _ => simp [nodeCount] at hsz
  | succ n ih =>
    intro sym t hd hsz hl
    cases hd with
    | token _ _ _ => simp [Tree.leaves] at hl
    | node p parts hparts =>
      simp only [nodeCount] at hsz
      simp only [symNull, grammar]
      have hall : (Production.right p).all symNull = true := by
        have step : ∀ {syms : List (Symbol Token Nonterminal)} {ts : List (Tree Token Production)},
            DerivesAll grammar syms ts → nodeCountAll ts ≤ n → Tree.leavesOfAll ts = [] →
            syms.all symNull = true := by
          intro syms
          induction syms with
          | nil => intro _ _ _ _; rfl
          | cons s syms ihs =>
            intro ts hda hns hls
            cases hda with
            | @cons _ u _ us hu hus =>
              simp only [nodeCountAll] at hns
              simp only [Tree.leavesOfAll, List.append_eq_nil_iff] at hls
              simp only [List.all_cons, Bool.and_eq_true]
              exact ⟨ih s u hu (by omega) hls.1, ihs hus (by omega) hls.2⟩
        exact step hparts (by omega) hl
      have hchk := (List.all_eq_true.1 checkNullProds_ok) p (allProds_mem p)
      rw [hall] at hchk
      simpa using hchk

private theorem wgsl_first_sound : ∀ B t tok text place rest, Derives grammar (.list B) t →
    t.leaves = (tok, text, place) :: rest → (firstMask B).testBit tok.ctorIdx = true := by
  suffices h : ∀ n sym t tok text place rest, Derives grammar sym t → nodeCount t ≤ n →
      t.leaves = (tok, text, place) :: rest →
      (match sym with
       | .token u => u = tok
       | .list B => (firstMask B).testBit tok.ctorIdx = true) by
    intro B t tok text place rest hd hl
    exact h _ _ _ _ _ _ _ hd (Nat.le_refl _) hl
  intro n
  induction n with
  | zero =>
    intro sym t tok text place rest hd hsz hl
    cases hd with
    | token u _ _ => simp [Tree.leaves] at hl; exact hl.1.1
    | node _ _ _ => simp [nodeCount] at hsz
  | succ n ih =>
    intro sym t tok text place rest hd hsz hl
    cases hd with
    | token u _ _ => simp [Tree.leaves] at hl; exact hl.1.1
    | node p parts hparts =>
      simp only [nodeCount] at hsz
      have step : ∀ {syms : List (Symbol Token Nonterminal)} {ts : List (Tree Token Production)} {rest' : _},
          DerivesAll grammar syms ts → nodeCountAll ts ≤ n →
          Tree.leavesOfAll ts = (tok, text, place) :: rest' →
          (firstDropMask syms 0).testBit tok.ctorIdx = true := by
        intro syms ts rest' hda hns hls
        induction syms generalizing ts rest' with
        | nil =>
          cases hda; simp [Tree.leavesOfAll] at hls
        | cons s syms ihs =>
          cases hda with
          | @cons _ u _ us hu hus =>
            simp only [nodeCountAll] at hns
            simp only [Tree.leavesOfAll] at hls
            cases hlu : u.leaves with
            | nil =>
              rw [hlu, List.nil_append] at hls
              cases s with
              | token tok' => cases hu; simp [Tree.leaves] at hlu
              | list B =>
                have hnB := wgsl_isNull_sound B u hu hlu
                simp only [firstDropMask, hnB, ite_true]
                exact testBit_or_right (ihs hus (by omega) hls)
            | cons hd' tl' =>
              obtain ⟨t0, tx0, pl0⟩ := hd'
              rw [hlu, List.cons_append, List.cons.injEq] at hls
              have ht0 : t0 = tok := by cases hls.1; rfl
              subst ht0
              have hres := ih s u t0 tx0 pl0 tl' hu (by omega) hlu
              cases s with
              | token tok' =>
                subst hres
                simp [firstDropMask]
              | list B =>
                simp only [firstDropMask]
                split
                · exact testBit_or_left hres
                · exact hres
      have hfd := step hparts (by omega) hl
      have hchk := (List.all_eq_true.1 checkFirstProds_ok) p (allProds_mem p)
      exact testBit_of_maskSub hchk hfd

private def itemMask (s : Nat) (p : Production) (d : Nat) : Nat :=
  match certTree.get s with
  | none => 0
  | some lst =>
    match lst.find? (fun e => e.1 == p && e.2.1 == d) with
    | some (_, _, m) => m
    | none => 0

private def shiftMaskOf (shifts : List (Token × Nat)) : Nat × Bool :=
  shifts.foldl (fun (m, ok) (t, _) =>
    let b := 1 <<< t.ctorIdx
    (m ||| b, ok && (m &&& b == 0))) (0, true)

private def afterOk (after : List (Nonterminal × Nat)) : Bool :=
  (after.foldl (fun (m, ok) (nt, _) =>
    let b := 1 <<< nt.ctorIdx
    (m ||| b, ok && (m &&& b == 0))) (0, true)).2

private def reduceEntryMask (entry : Production × Bool × List Token) : Nat :=
  let m := entry.2.2.foldl (fun m t => m ||| (1 <<< t.ctorIdx)) 0
  if entry.2.1 then m ||| (1 <<< eofBit) else m

private def checkReduces (shiftMask : Nat) (isEnd : Bool)
    (reduces : List (Production × Bool × List Token)) : Bool :=
  let initSeen := if isEnd then shiftMask ||| (1 <<< eofBit) else shiftMask
  (reduces.foldl (fun (seen, ok) e =>
    let em := reduceEntryMask e
    (seen ||| em, ok && (seen &&& em == 0))) (initSeen, true)).2

private def prodRedMask (p : Production) (reduces : List (Production × Bool × List Token)) : Nat :=
  reduces.foldl (fun m e => if e.1 == p then m ||| reduceEntryMask e else m) 0

private def checkItem (s : Nat) (st : State Token Nonterminal Production)
    (item : Production × Nat × Nat) : Bool :=
  let (p, d, mask) := item
  let rhs := Production.right p
  match rhs[d]? with
  | some (.token t) =>
    match st.shifts.lookup t with
    | some s' => decide (s' < 524) && maskSub mask (itemMask s' p (d + 1))
    | none => false
  | some (.list B) =>
    match st.after.lookup B with
    | some s' =>
      decide (s' < 524) && maskSub mask (itemMask s' p (d + 1)) &&
      let fmask := firstDropMask (rhs.drop (d + 1)) mask
      (prodsOf B).all fun q => maskSub fmask (itemMask s q 0)
    | none => false
  | none =>
    d == rhs.length && maskSub mask (prodRedMask p st.reduces)

private def checkOneState (s : Nat) (st : State Token Nonterminal Production) : Bool :=
  let (sm, sok) := shiftMaskOf st.shifts
  sok && afterOk st.after && checkReduces sm st.isEnd st.reduces &&
  match certTree.get s with
  | none => false
  | some lst => lst.all (checkItem s st)

private def checkStatesFrom : List (State Token Nonterminal Production) → Nat → Bool
  | [], _ => true
  | st :: sts, s => checkOneState s st && checkStatesFrom sts (s + 1)

private theorem checkStatesFrom_get {sts : List (State Token Nonterminal Production)} {start offset : Nat}
    {st : State Token Nonterminal Production}
    (h : checkStatesFrom sts start = true) (hget : sts[offset]? = some st) :
    checkOneState (start + offset) st = true := by
  induction sts generalizing start offset with
  | nil => simp at hget
  | cons s ss ih =>
    simp only [checkStatesFrom, Bool.and_eq_true] at h
    cases offset with
    | zero => simp at hget; subst hget; simpa using h.1
    | succ k =>
      have := ih h.2 (by simpa using hget)
      have heq : start + 1 + k = start + (k + 1) := by omega
      rwa [heq] at this

-- Verify all 524 states via `rfl` in chunks of 40 states.
private theorem check_chunk_0 : checkStatesFrom ((Gen.states.drop 0).take 40) 0 = true := rfl
private theorem check_chunk_1 : checkStatesFrom ((Gen.states.drop 40).take 40) 40 = true := rfl
private theorem check_chunk_2 : checkStatesFrom ((Gen.states.drop 80).take 40) 80 = true := rfl
private theorem check_chunk_3 : checkStatesFrom ((Gen.states.drop 120).take 40) 120 = true := rfl
private theorem check_chunk_4 : checkStatesFrom ((Gen.states.drop 160).take 40) 160 = true := rfl
private theorem check_chunk_5 : checkStatesFrom ((Gen.states.drop 200).take 40) 200 = true := rfl
private theorem check_chunk_6 : checkStatesFrom ((Gen.states.drop 240).take 40) 240 = true := rfl
private theorem check_chunk_7 : checkStatesFrom ((Gen.states.drop 280).take 40) 280 = true := rfl
private theorem check_chunk_8 : checkStatesFrom ((Gen.states.drop 320).take 40) 320 = true := rfl
private theorem check_chunk_9 : checkStatesFrom ((Gen.states.drop 360).take 40) 360 = true := rfl
private theorem check_chunk_10 : checkStatesFrom ((Gen.states.drop 400).take 40) 400 = true := rfl
private theorem check_chunk_11 : checkStatesFrom ((Gen.states.drop 440).take 40) 440 = true := rfl
private theorem check_chunk_12 : checkStatesFrom ((Gen.states.drop 480).take 40) 480 = true := rfl
private theorem check_chunk_13 : checkStatesFrom ((Gen.states.drop 520).take 40) 520 = true := by
  have h : (Gen.states.drop 260).drop 260 = Gen.states.drop 520 := by rw [List.drop_drop]
  rw [← h]; rfl

private theorem wgsl_states_len : Gen.states.length = 524 := by
  have h1 : (Gen.states.take 131).length = 131 := rfl
  have h2 : ((Gen.states.drop 131).take 131).length = 131 := rfl
  have h3 : (((Gen.states.drop 131).drop 131).take 131).length = 131 := rfl
  have h4 : (((Gen.states.drop 131).drop 131).drop 131).length = 131 := rfl
  have ha : ∀ xs : List (State Token Nonterminal Production),
      xs.length = (xs.take 131).length + (xs.drop 131).length := fun xs => by
    have h := congrArg List.length (List.take_append_drop 131 xs)
    rw [List.length_append] at h
    exact h.symm
  rw [ha Gen.states, ha (Gen.states.drop 131), ha ((Gen.states.drop 131).drop 131), h1, h2, h3, h4]

private theorem wgsl_states_ok : ∀ s st, Gen.states[s]? = some st → checkOneState s st = true := by
  intro s st hget
  have hlt : s < 524 := by
    have h1 := (List.getElem?_eq_some_iff.1 hget).1
    rw [wgsl_states_len] at h1; exact h1
  have slice : ∀ lo, lo ≤ s → s < lo + 40 →
      checkStatesFrom ((Gen.states.drop lo).take 40) lo = true →
      checkOneState s st = true := by
    intro lo hle hhi hck
    have hidx : ((Gen.states.drop lo).take 40)[s - lo]? = some st := by
      rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop]
      rwa [show lo + (s - lo) = s by omega]
    have := checkStatesFrom_get hck hidx
    rwa [show lo + (s - lo) = s by omega] at this
  by_cases h0 : s < 40; · exact slice 0 (by omega) h0 check_chunk_0
  by_cases h1 : s < 80; · exact slice 40 (by omega) h1 check_chunk_1
  by_cases h2 : s < 120; · exact slice 80 (by omega) h2 check_chunk_2
  by_cases h3 : s < 160; · exact slice 120 (by omega) h3 check_chunk_3
  by_cases h4 : s < 200; · exact slice 160 (by omega) h4 check_chunk_4
  by_cases h5 : s < 240; · exact slice 200 (by omega) h5 check_chunk_5
  by_cases h6 : s < 280; · exact slice 240 (by omega) h6 check_chunk_6
  by_cases h7 : s < 320; · exact slice 280 (by omega) h7 check_chunk_7
  by_cases h8 : s < 360; · exact slice 320 (by omega) h8 check_chunk_8
  by_cases h9 : s < 400; · exact slice 360 (by omega) h9 check_chunk_9
  by_cases h10 : s < 440; · exact slice 400 (by omega) h10 check_chunk_10
  by_cases h11 : s < 480; · exact slice 440 (by omega) h11 check_chunk_11
  by_cases h12 : s < 520; · exact slice 480 (by omega) h12 check_chunk_12
  exact slice 520 (by omega) (by omega) check_chunk_13

/-! ### Connecting `checkOneState` to `actionOf` and `afterOf` -/

private theorem shiftMask_fold_inv (shifts : List (Token × Nat)) (m0 : Nat) (ok0 : Bool) :
    let res := shifts.foldl (fun (m, ok) (t, _) =>
      let b := 1 <<< t.ctorIdx
      (m ||| b, ok && (m &&& b == 0))) (m0, ok0)
    (∀ i, m0.testBit i = true → res.1.testBit i = true) ∧
    (∀ t to, (t, to) ∈ shifts → res.1.testBit t.ctorIdx = true) ∧
    (res.2 = true → ok0 = true ∧
      (∀ t to, (t, to) ∈ shifts → m0.testBit t.ctorIdx = false) ∧
      (∀ t to1 to2, (t, to1) ∈ shifts → (t, to2) ∈ shifts → to1 = to2)) := by
  induction shifts generalizing m0 ok0 with
  | nil => exact ⟨fun _ h => h, nofun, fun h => ⟨h, nofun, nofun⟩⟩
  | cons entry rest ih =>
    obtain ⟨t, to⟩ := entry
    simp only [List.foldl_cons]
    have step := ih (m0 ||| (1 <<< t.ctorIdx)) (ok0 && (m0 &&& (1 <<< t.ctorIdx) == 0))
    refine ⟨fun i hi => step.1 i (testBit_or_left hi), ?_, ?_⟩
    · intro u uo hu
      cases hu with
      | head => exact step.1 _ (testBit_or_right (testBit_shiftLeft_self _))
      | tail _ hu => exact step.2.1 u uo hu
    · intro hok
      obtain ⟨hpair, hfresh, huniq⟩ := step.2.2 hok
      simp only [Bool.and_eq_true, beq_iff_eq] at hpair
      have hdisj : m0.testBit t.ctorIdx = false := by
        have := congrArg (fun n => n.testBit t.ctorIdx) hpair.2
        simp only [Nat.testBit_and, testBit_shiftLeft_self, Bool.and_true, Nat.zero_testBit] at this
        exact this
      refine ⟨hpair.1, ?_, ?_⟩
      · intro u uo hu
        cases hu with
        | head => exact hdisj
        | tail _ hu =>
          have := hfresh u uo hu
          simp only [Nat.testBit_or, Bool.or_eq_false_iff] at this
          exact this.1
      · intro u o1 o2 h1 h2
        cases h1 with
        | head =>
          cases h2 with
          | head => rfl
          | tail _ h2 =>
            have := hfresh t o2 h2
            simp [Nat.testBit_or] at this
        | tail _ h1 =>
          cases h2 with
          | head =>
            have := hfresh t o1 h1
            simp [Nat.testBit_or] at this
          | tail _ h2 => exact huniq u o1 o2 h1 h2

private theorem reduceEntryMask_spec (e : Production × Bool × List Token) (la : Option Token) :
    (reduceEntryMask e).testBit (optTokenIdx la) = true ↔
    (match la with | none => e.2.1 = true | some t => t ∈ e.2.2) := by
  have fold_spec : ∀ (toks : List Token) (m0 : Nat) (i : Nat),
      (toks.foldl (fun m t => m ||| (1 <<< t.ctorIdx)) m0).testBit i = true ↔
      m0.testBit i = true ∨ ∃ t ∈ toks, t.ctorIdx = i := by
    intro toks
    induction toks with
    | nil => intro m0 i; simp
    | cons t toks ih =>
      intro m0 i
      simp only [List.foldl_cons, ih, Nat.testBit_or, Bool.or_eq_true]
      constructor
      · rintro ((hm | ht) | ⟨u, hu, heq⟩)
        · exact Or.inl hm
        · exact Or.inr ⟨t, .head _, (testBit_shiftLeft_eq ht).symm⟩
        · exact Or.inr ⟨u, .tail _ hu, heq⟩
      · rintro (hm | ⟨u, hu, heq⟩)
        · exact Or.inl (Or.inl hm)
        · cases hu with
          | head => exact Or.inl (Or.inr (heq ▸ testBit_shiftLeft_self _))
          | tail _ hu => exact Or.inr ⟨u, hu, heq⟩
  have tok_inj : ∀ {t u : Token}, t.ctorIdx = u.ctorIdx → t = u := fun h => Token.ctorIdx_inj h
  unfold reduceEntryMask
  cases la with
  | none =>
    simp only [optTokenIdx]
    by_cases he : e.2.1 = true
    · simp [he, Nat.testBit_or]
    · have hf : e.2.1 = false := by cases h' : e.2.1 <;> simp_all
      simp only [hf, Bool.false_eq_true, ite_false, fold_spec, Nat.zero_testBit, false_or]
      constructor
      · rintro ⟨t, _, heq⟩
        have hlt := Token.ctorIdx_lt t
        have : Token.all.length = 110 := rfl
        simp [eofBit] at heq; omega
      · intro h; cases h
  | some t =>
    simp only [optTokenIdx]
    have hneq : t.ctorIdx ≠ eofBit := by
      have := Token.ctorIdx_lt t
      have : Token.all.length = 110 := rfl
      simp [eofBit]; omega
    have hsplit_bit : (if e.2.1 = true then e.2.2.foldl (fun m t => m ||| (1 <<< t.ctorIdx)) 0 ||| (1 <<< eofBit)
        else e.2.2.foldl (fun m t => m ||| (1 <<< t.ctorIdx)) 0).testBit t.ctorIdx =
        (e.2.2.foldl (fun m t => m ||| (1 <<< t.ctorIdx)) 0).testBit t.ctorIdx := by
      split
      · simp only [Nat.testBit_or]
        have : (1 <<< eofBit).testBit t.ctorIdx = false := by
          cases hb : (1 <<< eofBit).testBit t.ctorIdx with
          | false => rfl
          | true => exact absurd (testBit_shiftLeft_eq hb) hneq
        simp [this]
      · rfl
    rw [hsplit_bit, fold_spec]
    simp only [Nat.zero_testBit, Bool.false_eq_true, false_or]
    exact Iff.intro (fun h => (let ⟨u, hu, heq⟩ := h; (tok_inj (t := u) (u := t) heq) ▸ hu)) (fun ht => ⟨t, ht, rfl⟩)

private theorem prodRedMask_spec (p : Production) (reduces : List (Production × Bool × List Token))
    (m0 : Nat) (i : Nat) :
    (reduces.foldl (fun m e => if e.1 == p then m ||| reduceEntryMask e else m) m0).testBit i = true ↔
    m0.testBit i = true ∨ ∃ e ∈ reduces, e.1 = p ∧ (reduceEntryMask e).testBit i = true := by
  induction reduces generalizing m0 with
  | nil => simp
  | cons e rest ih =>
    simp only [List.foldl_cons, ih]
    by_cases hp : e.1 = p
    · simp only [hp, beq_self_eq_true, ite_true, Nat.testBit_or, Bool.or_eq_true]
      constructor
      · rintro ((hm | he) | ⟨e', he', hp', hi'⟩)
        · exact Or.inl hm
        · exact Or.inr ⟨e, .head _, hp, he⟩
        · exact Or.inr ⟨e', .tail _ he', hp', hi'⟩
      · rintro (hm | ⟨e', he', hp', hi'⟩)
        · exact Or.inl (Or.inl hm)
        · cases he' with
          | head => exact Or.inl (Or.inr hi')
          | tail _ he' => exact Or.inr ⟨e', he', hp', hi'⟩
    · simp only [show (e.1 == p) = false by simp [hp], Bool.false_eq_true, ite_false]
      constructor
      · rintro (hm | ⟨e', he', hp', hi'⟩)
        · exact Or.inl hm
        · exact Or.inr ⟨e', .tail _ he', hp', hi'⟩
      · rintro (hm | ⟨e', he', hp', hi'⟩)
        · exact Or.inl hm
        · cases he' with
          | head => exact absurd hp' hp
          | tail _ he' => exact Or.inr ⟨e', he', hp', hi'⟩

private theorem checkReduces_disj (reduces : List (Production × Bool × List Token))
    (seen0 : Nat) (ok0 : Bool) :
    (reduces.foldl (fun (seen, ok) e =>
      let em := reduceEntryMask e
      (seen ||| em, ok && (seen &&& em == 0))) (seen0, ok0)).2 = true →
    ok0 = true ∧
    (∀ e ∈ reduces, ∀ i, (reduceEntryMask e).testBit i = true → seen0.testBit i = false) ∧
    (∀ (l r : List (Production × Bool × List Token)) (e : Production × Bool × List Token),
      reduces = l ++ e :: r → ∀ e' ∈ l, ∀ i,
        (reduceEntryMask e).testBit i = true → (reduceEntryMask e').testBit i = false) := by
  induction reduces generalizing seen0 ok0 with
  | nil => exact fun h => ⟨h, nofun, fun l _ _ hl => by cases l <;> cases hl⟩
  | cons e rest ih =>
    simp only [List.foldl_cons]
    intro hok
    obtain ⟨hpair, hfresh, hrest⟩ := ih _ _ hok
    simp only [Bool.and_eq_true, beq_iff_eq] at hpair
    refine ⟨hpair.1, ?_, ?_⟩
    · intro e' he' i hi
      cases he' with
      | head =>
        have := congrArg (fun n => n.testBit i) hpair.2
        simp only [Nat.testBit_and, hi, Bool.and_true, Nat.zero_testBit] at this
        exact this
      | tail _ he' =>
        have := hfresh e' he' i hi
        simp only [Nat.testBit_or, Bool.or_eq_false_iff] at this
        exact this.1
    · intro l r e1 hl e' he' i hi
      cases l with
      | nil => cases he'
      | cons hd tl =>
        simp only [List.cons_append, List.cons.injEq] at hl
        obtain ⟨rfl, rfl⟩ := hl
        cases he' with
        | head =>
          have he1_mem : e1 ∈ tl ++ e1 :: r := by simp
          have := hfresh e1 he1_mem i hi
          simp only [Nat.testBit_or, Bool.or_eq_false_iff] at this
          exact this.2
        | tail _ he' => exact hrest tl r e1 rfl e' he' i hi

private theorem checkReduces_unique (reduces : List (Production × Bool × List Token))
    (seen0 : Nat) (ok0 : Bool)
    (hok : (reduces.foldl (fun (seen, ok) e =>
      let em := reduceEntryMask e
      (seen ||| em, ok && (seen &&& em == 0))) (seen0, ok0)).2 = true) :
    ∀ e1 e2, e1 ∈ reduces → e2 ∈ reduces → ∀ i,
      (reduceEntryMask e1).testBit i = true → (reduceEntryMask e2).testBit i = true →
      e1.1 = e2.1 := by
  have split_mem : ∀ {α : Type} {xs : List α} {x : α}, x ∈ xs → ∃ l r, xs = l ++ x :: r := by
    intro α xs x hx
    induction xs with
    | nil => cases hx
    | cons a as ih =>
      cases hx with
      | head => exact ⟨[], as, rfl⟩
      | tail _ hx =>
        obtain ⟨l, r, rfl⟩ := ih hx
        exact ⟨a :: l, r, rfl⟩
  have ⟨_, _, hdisj⟩ := checkReduces_disj reduces seen0 ok0 hok
  intro e1 e2 h1 h2 i hi1 hi2
  obtain ⟨l1, r1, rfl⟩ := split_mem h1
  have hmem2 : e2 ∈ l1 ∨ e2 = e1 ∨ e2 ∈ r1 := by
    simpa [List.mem_append] using h2
  rcases hmem2 with hl | rfl | hr
  · have := hdisj l1 r1 e1 rfl e2 hl i hi1; rw [hi2] at this; cases this
  · rfl
  · obtain ⟨l2, r2, hreq⟩ := split_mem hr
    have hsplit : l1 ++ e1 :: r1 = (l1 ++ e1 :: l2) ++ e2 :: r2 := by simp [hreq, List.append_assoc]
    have := hdisj (l1 ++ e1 :: l2) r2 e2 hsplit e1 (by simp) i hi2
    rw [hi1] at this; cases this

private theorem row_shift_eq {st : State Token Nonterminal Production}
    (hsok : (shiftMaskOf st.shifts).2 = true)
    {t : Token} {to : Nat} (hmem : (t, to) ∈ st.shifts) :
    (actions.row st)[optTokenIdx (some t)]?.getD .refuse = .shift to := by
  have hlt : t.ctorIdx < actions.count + 1 := by
    have := Token.ctorIdx_lt t
    show t.ctorIdx < Token.all.length + 1; omega
  have huniq := (shiftMaskOf st.shifts |> fun _ => (shiftMask_fold_inv st.shifts 0 true).2.2) hsok
  have hneq_end : actions.count ≠ t.ctorIdx := by
    have := Token.ctorIdx_lt t
    show Token.all.length ≠ t.ctorIdx; omega
  unfold actions.row
  dsimp only
  simp only [optTokenIdx]
  have hbase_sz : (st.reduces.foldl (fun row (p, atEnd, tokens) =>
      let row := tokens.foldl (fun row t => row.setIfInBounds t.ctorIdx (.reduce p)) row
      if atEnd then row.setIfInBounds actions.count (.reduce p) else row)
      (Array.replicate (actions.count + 1) Action.refuse)).size = actions.count + 1 := by
    have sz_inv : ∀ (rs : List (Production × Bool × List Token)) (arr : Array (Action Production)),
        (rs.foldl (fun row (p, atEnd, tokens) =>
          let row := tokens.foldl (fun row t => row.setIfInBounds t.ctorIdx (.reduce p)) row
          if atEnd then row.setIfInBounds actions.count (.reduce p) else row) arr).size = arr.size := by
      intro rs
      induction rs with
      | nil => intro _; rfl
      | cons e rs ih =>
        intro arr
        simp only [List.foldl_cons]
        rw [ih]
        have inner : ∀ (ts : List Token) (a : Array (Action Production)),
            (ts.foldl (fun row t => row.setIfInBounds t.ctorIdx (.reduce e.1)) a).size = a.size := by
          intro ts; induction ts with
          | nil => intro _; rfl
          | cons _ _ iht => intro _; simp [List.foldl_cons, iht, Array.size_setIfInBounds]
        cases e.2.1 <;> simp [Array.size_setIfInBounds, inner]
    rw [sz_inv, Array.size_replicate]
  have hhit : (st.shifts.foldl (fun row (t, to) => row.setIfInBounds t.ctorIdx (.shift to))
      (st.reduces.foldl (fun row (p, atEnd, tokens) =>
        let row := tokens.foldl (fun row t => row.setIfInBounds t.ctorIdx (.reduce p)) row
        if atEnd then row.setIfInBounds actions.count (.reduce p) else row)
        (Array.replicate (actions.count + 1) Action.refuse)))[t.ctorIdx]? = some (.shift to) := by
    apply foldl_setIfInBounds_hit st.shifts _ (fun x => x.1.ctorIdx) (fun x => Action.shift x.2) t.ctorIdx (Action.shift to)
      (by rw [hbase_sz]; exact hlt)
    · exact ⟨(t, to), hmem, rfl, rfl⟩
    · intro y hy hfy
      have : y.1 = t := Token.ctorIdx_inj hfy
      congr 1
      exact huniq.2.2 t y.2 to (this ▸ hy) hmem
  split
  · rw [Array.getElem?_setIfInBounds, ite_eq_right (by omega), hhit]; rfl
  · rw [hhit]; rfl

private theorem actions_count_eq : actions.count = eofBit := rfl

private theorem optTokenIdx_lt_row (la : Option Token) : optTokenIdx la < actions.count + 1 := by
  rw [actions_count_eq]
  cases la with
  | none => show eofBit < eofBit + 1; exact Nat.lt_succ_self _
  | some t =>
    show t.ctorIdx < eofBit + 1
    exact Nat.lt_trans (Token.ctorIdx_lt t) (Nat.lt_succ_self _)

private theorem inner_red_size (q : Production) (ts : List Token) (a : Array (Action Production)) :
    (ts.foldl (fun row t => row.setIfInBounds t.ctorIdx (.reduce q)) a).size = a.size := by
  induction ts generalizing a with
  | nil => rfl
  | cons _ _ iht =>
    rw [List.foldl_cons, iht, Array.size_setIfInBounds]

private def redStepFn (row : Array (Action Production)) (e : Production × Bool × List Token) :
    Array (Action Production) :=
  let row := e.2.2.foldl (fun row t => row.setIfInBounds t.ctorIdx (.reduce e.1)) row
  if e.2.1 then row.setIfInBounds actions.count (.reduce e.1) else row

private theorem redStepFn_size (arr : Array (Action Production)) (e : Production × Bool × List Token) :
    (redStepFn arr e).size = arr.size := by
  rcases e with ⟨q, atEnd, ts⟩
  unfold redStepFn
  dsimp only
  cases atEnd
  · exact inner_red_size q ts arr
  · rw [ite_eq_left rfl, Array.size_setIfInBounds, inner_red_size]

private theorem redStepFn_miss (arr : Array (Action Production)) (hd : Production × Bool × List Token)
    (la : Option Token) (hf : (reduceEntryMask hd).testBit (optTokenIdx la) = false) :
    (redStepFn arr hd)[optTokenIdx la]? = arr[optTokenIdx la]? := by
  rcases hd with ⟨q, atEnd, ts⟩
  unfold redStepFn
  dsimp only
  cases la with
  | none =>
    cases atEnd
    · exact foldl_setIfInBounds_miss ts arr Token.ctorIdx (fun _ => .reduce q) eofBit (fun t _ =>
        Nat.ne_of_lt (Token.ctorIdx_lt t))
    · have h := (reduceEntryMask_spec (q, true, ts) none).2 rfl
      rw [hf] at h
      exact Bool.noConfusion h
  | some t =>
    have hnm : t ∉ ts := fun hm => by
      have h := (reduceEntryMask_spec (q, atEnd, ts) (some t)).2 hm
      rw [hf] at h
      exact Bool.noConfusion h
    have hmiss : (ts.foldl (fun row u => row.setIfInBounds u.ctorIdx (.reduce q)) arr)[t.ctorIdx]? =
        arr[t.ctorIdx]? :=
      foldl_setIfInBounds_miss ts arr Token.ctorIdx (fun _ => .reduce q) t.ctorIdx (fun u hu heq =>
        hnm ((Token.ctorIdx_inj heq) ▸ hu))
    cases atEnd
    · exact hmiss
    · rw [ite_eq_left rfl, Array.getElem?_setIfInBounds,
        ite_eq_right (by rw [actions_count_eq]; exact Nat.ne_of_gt (Token.ctorIdx_lt t))]
      exact hmiss

private theorem redStepFn_hit (arr : Array (Action Production)) (hd : Production × Bool × List Token)
    (la : Option Token) (hsz : arr.size = actions.count + 1)
    (ht : (reduceEntryMask hd).testBit (optTokenIdx la) = true) :
    (redStepFn arr hd)[optTokenIdx la]? = some (.reduce hd.1) := by
  have hlt : optTokenIdx la < arr.size := by rw [hsz]; exact optTokenIdx_lt_row la
  have hspec := (reduceEntryMask_spec hd la).1 ht
  rcases hd with ⟨q, atEnd, ts⟩
  unfold redStepFn
  dsimp only at hspec ⊢
  cases la with
  | none =>
    cases atEnd
    · exact Bool.noConfusion hspec
    · dsimp only [optTokenIdx]
      rw [ite_eq_left rfl, Array.getElem?_setIfInBounds,
        ite_eq_left actions_count_eq,
        ite_eq_left (by rw [inner_red_size, hsz, actions_count_eq]; exact Nat.lt_succ_self _)]
  | some t =>
    have hhit : (ts.foldl (fun row u => row.setIfInBounds u.ctorIdx (.reduce q)) arr)[t.ctorIdx]? =
        some (.reduce q) :=
      foldl_setIfInBounds_hit ts arr Token.ctorIdx (fun _ => .reduce q) t.ctorIdx (.reduce q)
        hlt ⟨t, hspec, rfl, rfl⟩ (fun _ _ _ => rfl)
    cases atEnd
    · exact hhit
    · rw [ite_eq_left rfl, Array.getElem?_setIfInBounds,
        ite_eq_right (by rw [actions_count_eq]; exact Nat.ne_of_gt (Token.ctorIdx_lt t))]
      exact hhit

private theorem red_fold_miss (rs : List (Production × Bool × List Token))
    (arr : Array (Action Production)) (la : Option Token)
    (hall : ∀ e' ∈ rs, (reduceEntryMask e').testBit (optTokenIdx la) = false) :
    (rs.foldl redStepFn arr)[optTokenIdx la]? = arr[optTokenIdx la]? := by
  induction rs generalizing arr with
  | nil => rfl
  | cons hd tl ih =>
    rw [List.foldl_cons,
      ih (redStepFn arr hd) (fun e' he' => hall e' (.tail _ he')),
      redStepFn_miss arr hd la (hall hd (.head _))]

private theorem red_fold_hit (rs : List (Production × Bool × List Token))
    (arr : Array (Action Production)) (p : Production) (la : Option Token)
    (hsz : arr.size = actions.count + 1)
    (hex : ∃ e' ∈ rs, e'.1 = p ∧ (reduceEntryMask e').testBit (optTokenIdx la) = true)
    (hall : ∀ e' ∈ rs, (reduceEntryMask e').testBit (optTokenIdx la) = true → e'.1 = p) :
    (rs.foldl redStepFn arr)[optTokenIdx la]? = some (.reduce p) := by
  induction rs generalizing arr with
  | nil =>
    obtain ⟨_, hm, _⟩ := hex
    nomatch hm
  | cons hd tl ih =>
    rw [List.foldl_cons]
    have hsz2 : (redStepFn arr hd).size = actions.count + 1 := (redStepFn_size arr hd).trans hsz
    by_cases htl : ∃ e' ∈ tl, (reduceEntryMask e').testBit (optTokenIdx la) = true
    · obtain ⟨e', he', hb'⟩ := htl
      exact ih (redStepFn arr hd) hsz2
        ⟨e', he', hall e' (.tail _ he') hb', hb'⟩
        (fun e'' he'' => hall e'' (.tail _ he''))
    · have htl_f : ∀ e' ∈ tl, (reduceEntryMask e').testBit (optTokenIdx la) = false := fun e' he' =>
        Bool.eq_false_iff.2 fun hb => htl ⟨e', he', hb⟩
      rw [red_fold_miss tl (redStepFn arr hd) la htl_f]
      obtain ⟨e', he', hp', hb'⟩ := hex
      cases he' with
      | head => rw [redStepFn_hit arr hd la hsz hb', hp']
      | tail _ he' => exact absurd ⟨e', he', hb'⟩ htl

private theorem row_reduce_eq {st : State Token Nonterminal Production}
    (_hsok : (shiftMaskOf st.shifts).2 = true)
    (hrok : checkReduces (shiftMaskOf st.shifts).1 st.isEnd st.reduces = true)
    {p : Production} {la : Option Token}
    (hpm : (prodRedMask p st.reduces).testBit (optTokenIdx la) = true) :
    (actions.row st)[optTokenIdx la]?.getD .refuse = .reduce p := by
  unfold prodRedMask at hpm
  rw [prodRedMask_spec] at hpm
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or] at hpm
  obtain ⟨ent, he_mem, he_p, he_bit⟩ := hpm
  unfold checkReduces at hrok
  dsimp only at hrok
  let initSeen := if st.isEnd then (shiftMaskOf st.shifts).1 ||| (1 <<< eofBit) else (shiftMaskOf st.shifts).1
  have hdisj := checkReduces_disj st.reduces initSeen true hrok
  have huniq := checkReduces_unique st.reduces initSeen true hrok
  have hnot_init : initSeen.testBit (optTokenIdx la) = false :=
    hdisj.2.1 ent he_mem (optTokenIdx la) he_bit
  have hnot_shift : ∀ t to, (t, to) ∈ st.shifts → t.ctorIdx ≠ optTokenIdx la := by
    intro t to hm heq
    have hsbit : (shiftMaskOf st.shifts).1.testBit (optTokenIdx la) = true := by
      have h1 := (shiftMask_fold_inv st.shifts 0 true).2.1 t to hm
      rwa [heq] at h1
    cases hend : st.isEnd
    · change (if st.isEnd then (shiftMaskOf st.shifts).1 ||| (1 <<< eofBit) else (shiftMaskOf st.shifts).1).testBit (optTokenIdx la) = false at hnot_init
      rw [hend, ite_eq_right Bool.false_ne_true, hsbit] at hnot_init
      exact Bool.noConfusion hnot_init
    · change (if st.isEnd then (shiftMaskOf st.shifts).1 ||| (1 <<< eofBit) else (shiftMaskOf st.shifts).1).testBit (optTokenIdx la) = false at hnot_init
      rw [hend, ite_eq_left rfl, Nat.testBit_or, hsbit, Bool.true_or] at hnot_init
      exact Bool.noConfusion hnot_init
  have hnot_end : st.isEnd = true → actions.count ≠ optTokenIdx la := by
    intro hend heq
    rw [actions_count_eq] at heq
    change (if st.isEnd then (shiftMaskOf st.shifts).1 ||| (1 <<< eofBit) else (shiftMaskOf st.shifts).1).testBit (optTokenIdx la) = false at hnot_init
    rw [hend, ite_eq_left rfl, ← heq, Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul,
      Nat.testBit_two_pow_self, Bool.or_true] at hnot_init
    exact Bool.noConfusion hnot_init
  have hred_eq : (st.reduces.foldl redStepFn (Array.replicate (actions.count + 1) Action.refuse))[optTokenIdx la]? = some (.reduce p) :=
    red_fold_hit st.reduces _ p la (Array.size_replicate ..)
      ⟨ent, he_mem, he_p, he_bit⟩
      (fun e' he' hb' => (huniq e' ent he' he_mem (optTokenIdx la) hb' he_bit).trans he_p)
  have hsh_miss := foldl_setIfInBounds_miss st.shifts
    (st.reduces.foldl redStepFn (Array.replicate (actions.count + 1) Action.refuse))
    (fun x => x.1.ctorIdx) (fun x => Action.shift x.2)
    (optTokenIdx la) (fun x hx => hnot_shift x.1 x.2 hx)
  unfold actions.row
  dsimp only
  have hred_fn : (fun row (x : Production × Bool × List Token) =>
      if x.2.1 = true then
        (x.2.2.foldl (fun row t => row.setIfInBounds t.ctorIdx (.reduce x.1)) row).setIfInBounds
          actions.count (.reduce x.1)
      else x.2.2.foldl (fun row t => row.setIfInBounds t.ctorIdx (.reduce x.1)) row) = redStepFn := rfl
  rw [hred_fn]
  cases hend : st.isEnd
  · rw [ite_eq_right Bool.false_ne_true, hsh_miss, hred_eq]; rfl
  · rw [ite_eq_left rfl, Array.getElem?_setIfInBounds, ite_eq_right (hnot_end hend), hsh_miss, hred_eq]; rfl

private theorem row_accept_eq {st : State Token Nonterminal Production} (hend : st.isEnd = true) :
    (actions.row st)[optTokenIdx none]?.getD .refuse = .accept := by
  unfold actions.row
  dsimp only
  have hcnt : actions.count = eofBit := rfl
  rw [ite_eq_left hend, Array.getElem?_setIfInBounds]
  have hsz : (st.shifts.foldl (fun row (t, to) => row.setIfInBounds t.ctorIdx (.shift to))
      (st.reduces.foldl (fun row (p, atEnd, tokens) =>
        let row := tokens.foldl (fun row t => row.setIfInBounds t.ctorIdx (.reduce p)) row
        if atEnd then row.setIfInBounds actions.count (.reduce p) else row)
      (Array.replicate (actions.count + 1) Action.refuse))).size = actions.count + 1 := by
    have sh_sz : ∀ (ss : List (Token × Nat)) (a : Array (Action Production)),
        (ss.foldl (fun row (t, to) => row.setIfInBounds t.ctorIdx (.shift to)) a).size = a.size := by
      intro ss; induction ss with
      | nil => intro _; rfl
      | cons _ _ ih => intro _; simp [List.foldl_cons, ih, Array.size_setIfInBounds]
    have red_sz : ∀ (rs : List (Production × Bool × List Token)) (a : Array (Action Production)),
        (rs.foldl (fun row (p, atEnd, tokens) =>
          let row := tokens.foldl (fun row t => row.setIfInBounds t.ctorIdx (.reduce p)) row
          if atEnd then row.setIfInBounds actions.count (.reduce p) else row) a).size = a.size := by
      intro rs; induction rs with
      | nil => intro _; rfl
      | cons e _ ih =>
        intro a; simp only [List.foldl_cons]; rw [ih]
        have inner : ∀ (ts : List Token) (a : Array (Action Production)),
            (ts.foldl (fun row t => row.setIfInBounds t.ctorIdx (.reduce e.1)) a).size = a.size := by
          intro ts; induction ts with
          | nil => intro _; rfl
          | cons _ _ iht => intro _; simp [List.foldl_cons, iht, Array.size_setIfInBounds]
        cases e.2.1 <;> simp [Array.size_setIfInBounds, inner]
    rw [sh_sz, red_sz, Array.size_replicate]
  rw [show optTokenIdx none = actions.count from hcnt.symm, ite_eq_left rfl]
  simp [hsz]

private theorem check_start_and_accept :
    (prodsOf .translation_unit).all (fun p => maskSub (1 <<< eofBit) (itemMask 0 p 0)) = true ∧
    (afterOf 0 .translation_unit = some 1 ∧ actionOf 1 none = .accept) := by
  refine ⟨rfl, ?_, ?_⟩
  · have hs : Gen.states[0]? = some (Gen.states[0]'(by rw [wgsl_states_len]; omega)) :=
      List.getElem?_eq_getElem (by rw [wgsl_states_len]; omega)
    rw [afterOf_eq_lookup hs]; rfl
  · have hs : Gen.states[1]? = some (Gen.states[1]'(by rw [wgsl_states_len]; omega)) :=
      List.getElem?_eq_getElem (by rw [wgsl_states_len]; omega)
    rw [actionOf_eq_row hs]
    exact row_accept_eq rfl

/-- Unconditional LALR(1) completeness certificate for WGSL's 524-state parser table `Gen.states`. -/
private theorem mem_of_lookup_eq_some {α β : Type} [BEq α] [LawfulBEq α] {xs : List (α × β)} {a : α} {b : β}
    (h : xs.lookup a = some b) : (a, b) ∈ xs := by
  induction xs with
  | nil => simp [List.lookup] at h
  | cons x xs ih =>
    simp only [List.lookup] at h
    split at h
    · rename_i heq
      simp only [Option.some.injEq] at h
      have h1 : a = x.1 := eq_of_beq heq
      cases x; subst h1 h; exact .head _
    · exact .tail _ (ih h)

private def wgsl_table_valid :
    LRTableValid grammar .translation_unit actionOf afterOf isNullable
      (fun B t => (firstMask B).testBit t.ctorIdx = true) where
  items s p k la := s < 524 ∧ (itemMask s p k).testBit (optTokenIdx la) = true
  isNull_sound := wgsl_isNull_sound
  first_sound := wgsl_first_sound
  start_items := by
    intro p hp
    have hmem : p ∈ prodsOf .translation_unit := hp ▸ prodsOf_complete p
    have hsub := (List.all_eq_true.1 check_start_and_accept.1) p hmem
    exact ⟨by omega, testBit_of_maskSub hsub (by simp [optTokenIdx])⟩
  accept_ready := ⟨1, check_start_and_accept.2⟩
  closure := by
    intro s p k la B q la' ⟨hlt, hit⟩ hsym hq hfirst
    have hst : Gen.states[s]? = some (Gen.states[s]'(by rw [wgsl_states_len]; exact hlt)) := by
      simp [hlt, wgsl_states_len]
    let st := Gen.states[s]'(by rw [wgsl_states_len]; exact hlt)
    have hok := wgsl_states_ok s st hst
    simp only [checkOneState, Bool.and_eq_true] at hok
    obtain ⟨_, hall⟩ := hok
    cases hget : certTree.get s with
    | none => simp [itemMask, hget] at hit
    | some lst =>
      rw [hget] at hall
      cases hfind : lst.find? (fun e => e.1 == p && e.2.1 == k) with
      | none => simp [itemMask, hget, hfind] at hit
      | some entry =>
        obtain ⟨p', k', mask⟩ := entry
        have hmem := List.mem_of_find?_eq_some hfind
        have hpred := List.find?_some hfind
        simp only [Bool.and_eq_true, beq_iff_eq] at hpred
        obtain ⟨hp_eq, hk_eq⟩ := hpred
        subst hp_eq hk_eq
        have hchk := (List.all_eq_true.1 hall) (p', k', mask) hmem
        simp only [itemMask, hget, hfind] at hit
        unfold checkItem at hchk
        have hsym' : (Production.right p')[k']? = some (.list B) := hsym
        simp only [hsym'] at hchk
        cases haf : st.after.lookup B with
        | none => simp [haf] at hchk
        | some s' =>
          simp only [haf, Bool.and_eq_true] at hchk
          have hq_mem : q ∈ prodsOf B := hq ▸ prodsOf_complete q
          have hsub := (List.all_eq_true.1 hchk.2) q hq_mem
          exact ⟨hlt, testBit_of_maskSub hsub (firstDropMask_sound hfirst hit)⟩
  shift := by
    intro s p k la t ⟨hlt, hit⟩ hsym
    have hst : Gen.states[s]? = some (Gen.states[s]'(by rw [wgsl_states_len]; exact hlt)) := by
      simp [hlt, wgsl_states_len]
    let st := Gen.states[s]'(by rw [wgsl_states_len]; exact hlt)
    have hok := wgsl_states_ok s st hst
    simp only [checkOneState, Bool.and_eq_true] at hok
    obtain ⟨⟨⟨hsok, _⟩, _⟩, hall⟩ := hok
    cases hget : certTree.get s with
    | none => simp [itemMask, hget] at hit
    | some lst =>
      rw [hget] at hall
      cases hfind : lst.find? (fun e => e.1 == p && e.2.1 == k) with
      | none => simp [itemMask, hget, hfind] at hit
      | some entry =>
        obtain ⟨p', k', mask⟩ := entry
        have hmem := List.mem_of_find?_eq_some hfind
        have hpred := List.find?_some hfind
        simp only [Bool.and_eq_true, beq_iff_eq] at hpred
        obtain ⟨hp_eq, hk_eq⟩ := hpred
        subst hp_eq hk_eq
        have hchk := (List.all_eq_true.1 hall) (p', k', mask) hmem
        simp only [itemMask, hget, hfind] at hit
        unfold checkItem at hchk
        have hsym' : (Production.right p')[k']? = some (.token t) := hsym
        simp only [hsym'] at hchk
        cases hsh : st.shifts.lookup t with
        | none => simp [hsh] at hchk
        | some s' =>
          simp only [hsh, Bool.and_eq_true, decide_eq_true_eq] at hchk
          refine ⟨s', ?_, ⟨hchk.1, testBit_of_maskSub hchk.2 hit⟩⟩
          rw [actionOf_eq_row hst]
          exact row_shift_eq hsok (mem_of_lookup_eq_some hsh)
  goto := by
    intro s p k la B ⟨hlt, hit⟩ hsym
    have hst : Gen.states[s]? = some (Gen.states[s]'(by rw [wgsl_states_len]; exact hlt)) := by
      simp [hlt, wgsl_states_len]
    let st := Gen.states[s]'(by rw [wgsl_states_len]; exact hlt)
    have hok := wgsl_states_ok s st hst
    simp only [checkOneState, Bool.and_eq_true] at hok
    obtain ⟨_, hall⟩ := hok
    cases hget : certTree.get s with
    | none => simp [itemMask, hget] at hit
    | some lst =>
      rw [hget] at hall
      cases hfind : lst.find? (fun e => e.1 == p && e.2.1 == k) with
      | none => simp [itemMask, hget, hfind] at hit
      | some entry =>
        obtain ⟨p', k', mask⟩ := entry
        have hmem := List.mem_of_find?_eq_some hfind
        have hpred := List.find?_some hfind
        simp only [Bool.and_eq_true, beq_iff_eq] at hpred
        obtain ⟨hp_eq, hk_eq⟩ := hpred
        subst hp_eq hk_eq
        have hchk := (List.all_eq_true.1 hall) (p', k', mask) hmem
        simp only [itemMask, hget, hfind] at hit
        unfold checkItem at hchk
        have hsym' : (Production.right p')[k']? = some (.list B) := hsym
        simp only [hsym'] at hchk
        cases haf : st.after.lookup B with
        | none => simp [haf] at hchk
        | some s' =>
          simp only [haf, Bool.and_eq_true, decide_eq_true_eq] at hchk
          refine ⟨s', ?_, ⟨hchk.1.1, testBit_of_maskSub hchk.1.2 hit⟩⟩
          rw [afterOf_eq_lookup hst]
          exact haf
  reduce := by
    intro s p k la ⟨hlt, hit⟩ hk
    have hst : Gen.states[s]? = some (Gen.states[s]'(by rw [wgsl_states_len]; exact hlt)) := by
      simp [hlt, wgsl_states_len]
    let st := Gen.states[s]'(by rw [wgsl_states_len]; exact hlt)
    have hok := wgsl_states_ok s st hst
    simp only [checkOneState, Bool.and_eq_true] at hok
    obtain ⟨⟨⟨hsok, _⟩, hrok⟩, hall⟩ := hok
    cases hget : certTree.get s with
    | none => simp [itemMask, hget] at hit
    | some lst =>
      rw [hget] at hall
      cases hfind : lst.find? (fun e => e.1 == p && e.2.1 == k) with
      | none => simp [itemMask, hget, hfind] at hit
      | some entry =>
        obtain ⟨p', k', mask⟩ := entry
        have hmem := List.mem_of_find?_eq_some hfind
        have hpred := List.find?_some hfind
        simp only [Bool.and_eq_true, beq_iff_eq] at hpred
        obtain ⟨hp_eq, hk_eq⟩ := hpred
        subst hp_eq hk_eq
        have hchk := (List.all_eq_true.1 hall) (p', k', mask) hmem
        simp only [itemMask, hget, hfind] at hit
        unfold checkItem at hchk
        have hnone : (Production.right p')[k']? = none := by
          rw [List.getElem?_eq_none]; have : (Production.right p').length = k' := hk.symm; omega
        simp only [hnone, Bool.and_eq_true] at hchk
        rw [actionOf_eq_row hst]
        exact row_reduce_eq hsok hrok (testBit_of_maskSub hchk.2 hit)


private theorem wgsl_table_nonempty :
    Nonempty (LRTableValid grammar .translation_unit actionOf afterOf isNullable
      (fun B t => (firstMask B).testBit t.ctorIdx = true)) :=
  ⟨wgsl_table_valid⟩

private theorem wgsl_listDriver_parse_complete {tree : SyntaxTree}
    (hderives : Derives grammar (.list .translation_unit) tree) :
    (listDriver grammar .translation_unit actionOf afterOf).parse (treeSteps tree) tree.leaves = .ok tree := by
  obtain ⟨V⟩ := wgsl_table_nonempty
  exact listDriver_parse_complete V hderives

/-! ## 5. Linear size and fuel bound for `Shaders.Wgsl.grammar` -/

private def checkNullSize : Bool :=
  allProds.all fun p =>
    let rhs := Production.right p
    if rhs.all symNull then
      let sz := rhs.foldl (fun acc s => acc + match s with | .token _ => 0 | .list B => nullMax B) 1
      sz ≤ nullMax (Production.left p)
    else true

private theorem checkNullSize_ok : checkNullSize = true :=
  allProds_all_split _ rfl rfl

private def symNullWt : Symbol Token Nonterminal → Nat
  | .token _ => 0
  | .list B => nullMax B

private theorem wgsl_null_bound {B : Nonterminal} {t : Tree Token Production}
    (hd : Derives grammar (.list B) t) (hl : t.leaves = []) :
    nodeCount t ≤ nullMax B := by
  have isNull_sym : ∀ (s : Symbol Token Nonterminal) (u : Tree Token Production),
      Derives grammar s u → u.leaves = [] → symNull s = true := by
    intro s u hu hlu
    cases s with
    | token _ => cases hu; simp [Tree.leaves] at hlu
    | list C => exact wgsl_isNull_sound C u hu hlu
  suffices h : ∀ n sym t, Derives grammar sym t → nodeCount t ≤ n → t.leaves = [] →
      nodeCount t ≤ match sym with | .token _ => 0 | .list C => nullMax C by
    exact h _ _ _ hd (Nat.le_refl _) hl
  intro n
  induction n with
  | zero =>
    intro sym t hd hsz hl
    cases hd with
    | token _ _ _ => simp [Tree.leaves] at hl
    | node _ _ _ => simp [nodeCount] at hsz
  | succ n ih =>
    intro sym t hd hsz hl
    cases hd with
    | token _ _ _ => simp [Tree.leaves] at hl
    | node p parts hparts =>
      simp only [nodeCount] at hsz ⊢
      have gen : ∀ (syms : List (Symbol Token Nonterminal)) (ts : List (Tree Token Production)) (acc : Nat),
          DerivesAll grammar syms ts → nodeCountAll ts ≤ n → Tree.leavesOfAll ts = [] →
          syms.all symNull = true ∧
          acc + nodeCountAll ts ≤ syms.foldl (fun acc s => acc + match s with | .token _ => 0 | .list C => nullMax C) acc := by
        intro syms
        induction syms with
        | nil => intro ts acc hda _ _; cases hda; simp [nodeCountAll]
        | cons s syms ihs =>
          intro ts acc hda hns hls
          cases hda with
          | @cons _ u _ us hu hus =>
            simp only [nodeCountAll] at hns ⊢
            simp only [Tree.leavesOfAll, List.append_eq_nil_iff] at hls
            have hu_null := isNull_sym s u hu hls.1
            have hu_sz : nodeCount u ≤ symNullWt s := by
              cases s with
              | token _ => cases hu; simp [nodeCount, symNullWt]
              | list C => exact ih (.list C) u hu (by omega) hls.1
            obtain ⟨hs_null, hs_sz⟩ := ihs us (acc + symNullWt s) hus (by omega) hls.2
            refine ⟨by simp [hu_null, hs_null], ?_⟩
            simp only [List.foldl_cons]
            exact Nat.le_trans (by omega) hs_sz
      obtain ⟨hall, hfold⟩ := gen (Production.right p) parts 1 hparts (by omega) hl
      have hchk := (List.all_eq_true.1 checkNullSize_ok) p (allProds_mem p)
      dsimp only at hchk
      rw [hall] at hchk
      simp only [ite_true, decide_eq_true_eq] at hchk
      exact Nat.le_trans hfold hchk

private theorem nullMax_le_three (B : Nonterminal) : nullMax B ≤ 3 := by
  cases B <;> decide

private theorem symNullWt_le_three (s : Symbol Token Nonterminal) : symNullWt s ≤ 3 := by
  cases s with
  | token _ => simp [symNullWt]
  | list B => exact nullMax_le_three B

private theorem ntCost_le_seventeen (B : Nonterminal) : ntCost B ≤ 17 := by
  cases B <;> decide

private def symCost : Symbol Token Nonterminal → Nat
  | .token _ => 0
  | .list B => ntCost B

private def checkNtCostOne (p : Production) (rhs : List (Symbol Token Nonterminal)) : Bool :=
  let rec go (pref : List (Symbol Token Nonterminal)) : List (Symbol Token Nonterminal) → Bool
    | [] => true
    | s :: suff =>
      let ok :=
        if (pref ++ suff).all symNull then
          let nullSum := (pref ++ suff).foldl (fun acc x => acc + match x with | .token _ => 0 | .list B => nullMax B) 1
          nullSum + symCost s ≤ ntCost (Production.left p)
        else true
      ok && go (pref ++ [s]) suff
  go [] rhs

private def checkNtCosts : Bool :=
  allProds.all fun p => (Production.right p).length ≤ 10 && checkNtCostOne p (Production.right p)

private theorem checkNtCosts_ok : checkNtCosts = true :=
  allProds_all_split _ rfl rfl

private theorem fold_nullWt_add (xs : List (Symbol Token Nonterminal)) (a b : Nat) :
    xs.foldl (fun acc x => acc + symNullWt x) (a + b) =
    a + xs.foldl (fun acc x => acc + symNullWt x) b := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih => simp only [List.foldl_cons, Nat.add_assoc]; exact ih _

private theorem fold_nullWt_eq (xs : List (Symbol Token Nonterminal)) (a : Nat) :
    xs.foldl (fun acc x => acc + symNullWt x) a =
    a + xs.foldl (fun acc x => acc + symNullWt x) 0 := by
  simpa using fold_nullWt_add xs a 0

private theorem fold_nullWt_le (xs : List (Symbol Token Nonterminal)) :
    xs.foldl (fun acc x => acc + symNullWt x) 0 ≤ 3 * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.length_cons, Nat.zero_add]
    rw [fold_nullWt_eq xs (symNullWt x)]
    have h2 := symNullWt_le_three x
    omega

private theorem wgsl_nonempty_bound {sym : Symbol Token Nonterminal} {t : Tree Token Production}
    (hd : Derives grammar sym t) (hne : t.leaves ≠ []) :
    nodeCount t + 100 ≤ 100 * t.leaves.length + symCost sym := by
  suffices h : ∀ n sym t, Derives grammar sym t → nodeCount t ≤ n → t.leaves ≠ [] →
      nodeCount t + 100 ≤ 100 * t.leaves.length + symCost sym from h _ _ _ hd (Nat.le_refl _) hne
  intro n
  induction n with
  | zero =>
    intro sym t hd hsz hne
    cases hd with
    | token _ _ _ => simp [Tree.leaves, nodeCount, symCost]
    | node _ _ _ => simp [nodeCount] at hsz
  | succ n ih =>
    intro sym t hd hsz hne
    cases hd with
    | token _ _ _ => simp [Tree.leaves, nodeCount, symCost]
    | node p parts hparts =>
      simp only [nodeCount] at hsz ⊢
      have hchk := (List.all_eq_true.1 checkNtCosts_ok) p (allProds_mem p)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      obtain ⟨hlen, hcost_ok⟩ := hchk
      -- Walk siblings with exact `k = 0 | 1 | ≥ 2` accounting:
      -- in the `k ≥ 2` case, we have `nodeCountAll ts + 100 * k ≤ 100 * leaves + 17 * k + 3 * nullCount`!
      -- Even simpler: `nodeCountAll ts + 100 ≤ 100 * leaves - 3 * syms.length` (Wait: with `-3*nullCount`, i.e., `3*nullCount ≤ 3*length`!)
      -- Actually SUPER clean: `nodeCountAll ts + 135 ≤ 100 * leaves + 3 * syms.length`?!
      -- No, simply track `nodeCountAll ts ≤ 100 * leaves + 3 * nullCount - 166` (or `nodeCountAll ts + 166 ≤ 100 * leaves + 3 * nullCount`)!
      -- Check: for `k ≥ 2`, each nonempty child gives `nodeCount + 100 ≤ 100 * L + 17`, i.e. `nodeCount + 83 ≤ 100 * L`.
      -- Two nonempty children give `nodeCount_1 + nodeCount_2 + 166 ≤ 100 * (L_1 + L_2)`.
      -- Adding a null child (`≤ 3`) increases `3 * nullCount` by 3 and `nodeCount` by ≤ 3!
      -- Adding another nonempty child (`+ 83`) increases the margin by `+83`!
      -- So for ALL `k ≥ 2`: `nodeCountAll ts + 166 ≤ 100 * leaves + 3 * syms.length`!
      -- And since `syms.length ≤ 10`, `1 + nodeCountAll ts + 100 ≤ 100 * leaves + 1 + 100 + 30 - 166 = 100 * leaves - 35 ≤ 100 * leaves`!
      have walk : ∀ (syms : List (Symbol Token Nonterminal)) (ts : List (Tree Token Production)),
          DerivesAll grammar syms ts → nodeCountAll ts ≤ n →
          (Tree.leavesOfAll ts = [] ∧ syms.all symNull = true ∧
            nodeCountAll ts ≤ syms.foldl (fun acc x => acc + symNullWt x) 0) ∨
          (∃ (pref suff : List (Symbol Token Nonterminal)) (s : Symbol Token Nonterminal),
            syms = pref ++ s :: suff ∧ (pref ++ suff).all symNull = true ∧
            nodeCountAll ts ≤ 100 * (Tree.leavesOfAll ts).length +
              (pref ++ suff).foldl (fun acc x => acc + symNullWt x) 0 + symCost s - 100 ∧
            100 ≤ 100 * (Tree.leavesOfAll ts).length) ∨
          (nodeCountAll ts + 166 ≤ 100 * (Tree.leavesOfAll ts).length + 3 * syms.length) := by
        intro syms
        induction syms with
        | nil =>
          intro ts hda _
          cases hda
          left; exact ⟨rfl, rfl, Nat.le_refl _⟩
        | cons s syms ihs =>
          intro ts hda hns
          cases hda with
          | @cons _ u _ us hu hus =>
            simp only [nodeCountAll] at hns ⊢
            simp only [Tree.leavesOfAll, List.length_append, List.length_cons]
            have hsym_le : symCost s ≤ 17 := by
              cases s with | token _ => simp [symCost] | list B => exact ntCost_le_seventeen B
            have hw3 : symNullWt s ≤ 3 := symNullWt_le_three s
            cases hlu : u.leaves with
            | nil =>
              have hu_null : symNull s = true := by
                cases s with
                | token _ => cases hu; simp [Tree.leaves] at hlu
                | list B => exact wgsl_isNull_sound B u hu hlu
              have hu_sz : nodeCount u ≤ symNullWt s := by
                cases s with
                | token _ => cases hu; simp [nodeCount, symNullWt]
                | list B => exact wgsl_null_bound hu hlu
              rcases ihs us hus (by omega) with ⟨hrl, hrm, hrs⟩ | ⟨pref, suff, s0, heq, hm, hb, h100⟩ | h2
              · left
                refine ⟨by simp [hrl], by simp [hu_null, hrm], ?_⟩
                simp only [List.foldl_cons, Nat.zero_add]
                rw [fold_nullWt_eq syms (symNullWt s)]
                omega
              · right; left
                refine ⟨s :: pref, suff, s0, by simp [heq], by simp [hu_null, hm], ?_, by simp; exact h100⟩
                simp only [List.cons_append, List.foldl_cons, Nat.zero_add, List.length_nil] at hb ⊢
                rw [fold_nullWt_eq (pref ++ suff) (symNullWt s)]
                omega
              · right; right
                simp only [List.length_nil]
                omega
            | cons _ _ =>
              have hu_ne : u.leaves ≠ [] := by simp [hlu]
              have hu_bd := ih s u hu (by omega) hu_ne
              have hu_pos : 1 ≤ u.leaves.length := by simp [hlu]
              rcases ihs us hus (by omega) with ⟨hrl, hrm, hrs⟩ | ⟨pref, suff, s0, heq, hm, hb, h100⟩ | h2
              · right; left
                have h100 : 100 ≤ 100 * (u.leaves.length + (Tree.leavesOfAll us).length) :=
                  Nat.le_trans (Nat.le_refl 100) (Nat.mul_le_mul_left 100 (by omega : 1 ≤ _))
                refine ⟨[], syms, s, by simp, by simpa using hrm, ?_, by rw [← hlu]; exact h100⟩
                have hl0 : (Tree.leavesOfAll us).length = 0 := by rw [hrl]; rfl
                have hbd' : nodeCount u + nodeCountAll us + 100 ≤
                    100 * u.leaves.length + syms.foldl (fun acc x => acc + symNullWt x) 0 + symCost s := by
                  omega
                rw [← hlu, List.nil_append, hl0, Nat.add_zero]
                omega
              · right; right
                have hs0_le : symCost s0 ≤ 17 := by
                  cases s0 with | token _ => simp [symCost] | list B => exact ntCost_le_seventeen B
                have h3 := fold_nullWt_le (pref ++ suff)
                have hlen_ps : (pref ++ suff).length ≤ syms.length := by
                  have := congrArg List.length heq
                  simp only [List.length_append, List.length_cons] at this ⊢
                  omega
                rw [← hlu, List.length_append] at *
                omega
              · right; right
                have hlen_u := congrArg List.length hlu
                simp only [List.length_cons] at hlen_u ⊢
                omega
      simp only [grammar]
      have hsym_eq : symCost (.list (Production.left p)) = ntCost (Production.left p) := rfl
      rw [hsym_eq]
      rcases walk (Production.right p) parts hparts (by omega) with ⟨hrl, _, _⟩ | ⟨pref, suff, s0, heq, hm, hb, h100⟩ | h2
      · exact absurd hrl hne
      · have split_go : ∀ (pr acc rs : List (Symbol Token Nonterminal)),
            checkNtCostOne.go p acc (pr ++ rs) = true →
            checkNtCostOne.go p (acc ++ pr) rs = true := by
          intro pr
          induction pr with
          | nil => intro acc rs h; simpa using h
          | cons x pr ihp =>
            intro acc rs h
            simp only [List.cons_append, checkNtCostOne.go, Bool.and_eq_true] at h
            have := ihp (acc ++ [x]) rs h.2
            simpa [List.append_assoc] using this
        have hgo := split_go pref [] (s0 :: suff) (by rw [← heq]; exact hcost_ok)
        simp only [List.nil_append, checkNtCostOne.go, hm, ite_true, Bool.and_eq_true, decide_eq_true_eq] at hgo
        have hfold_eq : (pref ++ suff).foldl (fun a x => a + symNullWt x) 1 =
            1 + (pref ++ suff).foldl (fun a x => a + symNullWt x) 0 := fold_nullWt_eq (pref ++ suff) 1
        have hle : 1 + (pref ++ suff).foldl (fun a x => a + symNullWt x) 0 + symCost s0 ≤ ntCost (Production.left p) := by
          rw [← hfold_eq]
          exact hgo.1
        simp only [Tree.leaves]
        omega
      · simp only [Tree.leaves]
        omega

/-- Linear step bound for any derivation tree of `translation_unit` in WGSL's grammar. -/
theorem wgsl_tree_steps_le {tree : SyntaxTree}
    (hderives : Derives grammar (.list .translation_unit) tree) :
    treeSteps tree ≤ 101 * tree.leaves.length + 18 := by
  by_cases hl : tree.leaves = []
  · have hnb := wgsl_null_bound hderives hl
    have h3 : nullMax .translation_unit ≤ 3 := nullMax_le_three .translation_unit
    simp only [treeSteps, hl, List.length_nil]
    omega
  · have hbd : nodeCount tree + 100 ≤ 100 * tree.leaves.length + ntCost .translation_unit :=
      wgsl_nonempty_bound hderives hl
    have h17 : ntCost .translation_unit ≤ 17 := ntCost_le_seventeen .translation_unit
    have hmul : 100 * tree.leaves.length + tree.leaves.length = 101 * tree.leaves.length := by
      have := Nat.succ_mul 100 tree.leaves.length; omega
    unfold treeSteps
    omega

/-! ## 6. Scanner completeness and `Shaders.Wgsl.parse_complete` -/

/-- Token-list lookup helper for `tokensFromAscii` vs `tokensFrom`. -/
private theorem tokensFromAt_eq (c : Char) :
    (match tokensFromAscii[c.toNat]? with | some all => all | none => tokensFrom c) = tokensFrom c := by
  unfold tokensFromAscii
  by_cases h : c.toNat < 128
  · have hget : (Array.map (fun x => tokensFrom (Char.ofNat x)) (Array.range 128))[c.toNat]? =
        some (tokensFrom (Char.ofNat c.toNat)) := by
      simp [h]
    rw [hget, Char.ofNat_toNat]
  · have hge : (Array.map (fun x => tokensFrom (Char.ofNat x)) (Array.range 128)).size ≤ c.toNat := by
      simp; omega
    simp [Array.getElem?_eq_none hge]

/-- `longestToken` returns `some (t, n)` when `t` is the winning token in `tokens = pre ++ t :: post`. -/
private theorem longestToken_eq_some {tokens : List Token} {text : List Char} {t : Token} {n : Nat}
    (hmatch : t.pattern.longest text = some n)
    (pre post : List Token) (hsplit : tokens = pre ++ t :: post)
    (hpre : ∀ u ∈ pre, ∀ m, u.pattern.longest text = some m → m < n)
    (hpost : ∀ u ∈ post, ∀ m, u.pattern.longest text = some m → m ≤ n) :
    longestToken tokens text = some (t, n) := by
  let step : Option (Token × Nat) → Token → Option (Token × Nat) := fun best u =>
    match best, u.pattern.longest text with
    | some (v, m), some k => if m < k then some (u, k) else some (v, m)
    | none, some k => some (u, k)
    | best, none => best
  have hpre_fold : ∀ (xs : List Token) (best : Option (Token × Nat)),
      (∀ v m, best = some (v, m) → m < n) →
      (∀ u ∈ xs, ∀ m, u.pattern.longest text = some m → m < n) →
      ∀ v m, xs.foldl step best = some (v, m) → m < n := by
    intro xs
    induction xs with
    | nil => intro best hb _ v m h; exact hb v m h
    | cons u xs ih =>
      intro best hb hxs v m h
      apply ih (step best u) _ (fun w hw => hxs w (.tail _ hw)) v m h
      intro w k hw
      dsimp only [step] at hw
      split at hw
      · split at hw
        · cases hw; exact hxs u (.head _) _ ‹_›
        · cases hw; exact hb _ _ rfl
      · cases hw; exact hxs u (.head _) _ ‹_›
      · exact hb w k hw
  have hpost_fold : ∀ (xs : List Token),
      (∀ u ∈ xs, ∀ m, u.pattern.longest text = some m → m ≤ n) →
      xs.foldl step (some (t, n)) = some (t, n) := by
    intro xs
    induction xs with
    | nil => intro _; rfl
    | cons u xs ih =>
      intro hxs
      simp only [List.foldl_cons]
      have hst : step (some (t, n)) u = some (t, n) := by
        dsimp only [step]
        cases hu : u.pattern.longest text with
        | none => rfl
        | some k =>
          have hle := hxs u (.head _) k hu
          simp [Nat.not_lt.2 hle]
      rw [hst]
      exact ih (fun w hw => hxs w (.tail _ hw))
  unfold longestToken
  rw [hsplit, List.foldl_append, List.foldl_cons]
  have hmid : step (pre.foldl step none) t = some (t, n) := by
    cases hpf : pre.foldl step none with
    | none => simp [step, hmatch]
    | some b =>
      obtain ⟨v, m⟩ := b
      have hlt := hpre_fold pre none nofun hpre v m hpf
      simp [step, hmatch, hlt]
  show post.foldl step (step (pre.foldl step none) t) = some (t, n)
  rw [hmid]
  exact hpost_fold post hpost

/-- Character-level condition ensuring `scan profile` reads a token stream `tokens` starting at
the actual parser stack `stack` and `(place, chars, marks)` under maximal munch, template-list
marks, and WGSL §3.7 keyword rules. Unlike a `∀ stack` requirement, `nextToken` is only asked of
the stack that the parser actually reaches at each token (so contextual keywords such as `size`
used as variable names satisfy `Lexes`). -/
inductive Lexes (profile : Profile) :
    Stack Token Nonterminal Production →
    (place : Nat) → List Char → List (Nat × Bool) → List (Token × String × Nat) → Prop where
  | done (stack : Stack Token Nonterminal Production)
      (place : Nat) (gap : List Char) (marks : List (Nat × Bool)) :
      gap.all isBlank = true →
      Lexes profile stack place gap marks []
  | template_start (stack stack' : Stack Token Nonterminal Production)
      (place : Nat) (gap tail : List Char) (marks : List (Nat × Bool))
      (tokens : List (Token × String × Nat)) :
      gap.all isBlank = true →
      (marks.dropWhile (·.1 < place + gap.length)).head? = some (place + gap.length, true) →
      ShiftStep grammar actionOf afterOf stack (.template_args_start, "<", place + gap.length) stack' →
      Lexes profile stack' (place + gap.length + 1) tail ((marks.dropWhile (·.1 < place + gap.length)).tail) tokens →
      Lexes profile stack place (gap ++ '<' :: tail) marks ((.template_args_start, "<", place + gap.length) :: tokens)
  | template_end (stack stack' : Stack Token Nonterminal Production)
      (place : Nat) (gap tail : List Char) (marks : List (Nat × Bool))
      (tokens : List (Token × String × Nat)) :
      gap.all isBlank = true →
      (marks.dropWhile (·.1 < place + gap.length)).head? = some (place + gap.length, false) →
      ShiftStep grammar actionOf afterOf stack (.template_args_end, ">", place + gap.length) stack' →
      Lexes profile stack' (place + gap.length + 1) tail ((marks.dropWhile (·.1 < place + gap.length)).tail) tokens →
      Lexes profile stack place (gap ++ '>' :: tail) marks ((.template_args_end, ">", place + gap.length) :: tokens)
  | token (stack stack' : Stack Token Nonterminal Production)
      (place : Nat) (gap : List Char) (c : Char) (chars tail : List Char)
      (marks : List (Nat × Bool)) (t : Token) (text : String) (tokens : List (Token × String × Nat)) :
      gap.all isBlank = true →
      isBlank c = false →
      (profile.passesSemicolons = false ∨ c ≠ ';') →
      (∀ starts, (marks.dropWhile (·.1 < place + gap.length)).head? = some (place + gap.length, starts) →
        ¬(starts = true ∧ c = '<') ∧ ¬(starts = false ∧ c = '>')) →
      c :: chars = text.toList ++ tail →
      t.pattern.longest (c :: chars) = some text.length →
      (t = .ident_pattern_token → ¬(Gen.keywords.contains text || Gen.reservedWords.contains text)) →
      nextToken profile stack (tokensFrom c) (c :: chars) = some (t, text.length) →
      ShiftStep grammar actionOf afterOf stack (t, text, place + gap.length) stack' →
      Lexes profile stack' (place + gap.length + text.length) tail (marks.dropWhile (·.1 < place + gap.length)) tokens →
      Lexes profile stack place (gap ++ c :: chars) marks ((t, text, place + gap.length) :: tokens)

/-- Helper: `countGap` stops at the first non-blank (and non-semicolon when `passesSemicolons`). -/
private theorem countGap_append_stop (semicolons : Bool) (count : Nat) (gap : List Char) (c : Char) (rest : List Char)
    (hgap : gap.all isBlank = true) (hc : isBlank c = false) (hsemi : semicolons = false ∨ c ≠ ';') :
    countGap semicolons count (gap ++ c :: rest) = count + gap.length := by
  induction gap generalizing count with
  | nil =>
    simp only [List.nil_append, countGap, hc, Bool.false_or, List.length_nil, Nat.add_zero]
    rcases hsemi with h | h <;> simp [h]
  | cons g gs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hgap
    simp only [List.cons_append, countGap, hgap.1, Bool.true_or, ite_true, List.length_cons]
    have := ih (count + 1) hgap.2
    omega

private theorem countGap_all_blank (semicolons : Bool) (count : Nat) (gap : List Char)
    (hgap : gap.all isBlank = true) :
    countGap semicolons count gap = count + gap.length := by
  induction gap generalizing count with
  | nil => simp [countGap]
  | cons g gs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hgap
    simp only [countGap, hgap.1, Bool.true_or, ite_true, List.length_cons]
    have := ih (count + 1) hgap.2
    omega

private theorem parser_action_eq (profile : Profile) : (parser profile).action = actionOf := by
  simp only [parser]
private theorem parser_after_eq (profile : Profile) : (parser profile).after = afterOf := by
  simp only [parser]
private theorem parser_grammar_eq (profile : Profile) : (parser profile).grammar = grammar := rfl
private theorem parser_start_eq (profile : Profile) : (parser profile).start = .translation_unit := rfl

/-- `Lexes` implies `ScannerFeeds` for `Shaders.Wgsl.parser profile`. -/
private theorem scannerFeeds_of_lexes {profile : Profile} {stack : Stack Token Nonterminal Production}
    {place : Nat} {chars : List Char}
    {marks : List (Nat × Bool)} {tokens : List (Token × String × Nat)}
    (hl : Lexes profile stack place chars marks tokens) :
    ScannerFeeds (parser profile) stack tokens ⟨place, chars, marks⟩ := by
  induction hl with
  | done st place gap marks hgap =>
    refine ⟨⟨place + gap.length, [], marks.dropWhile (·.1 < place + gap.length)⟩, ?_⟩
    simp only [parser, scan, countGap_all_blank _ 0 gap hgap, Nat.zero_add, List.drop_length]
  | template_start st st' place gap tail marks tokens hgap hhead hstep _ ih =>
    have hstop : isBlank '<' = false := by decide
    have hsemi : (profile.passesSemicolons && isBreakIfDone (top st)) = false ∨ '<' ≠ ';' := Or.inr (by decide)
    have hstep' : ShiftStep (parser profile).grammar (parser profile).action (parser profile).after
        st (.template_args_start, "<", place + gap.length) st' := by
      rw [parser_grammar_eq, parser_action_eq, parser_after_eq]; exact hstep
    refine ⟨⟨place + gap.length + 1, tail, (marks.dropWhile (·.1 < place + gap.length)).tail⟩, st', ?_, hstep', ih⟩
    simp only [parser, scan, countGap_append_stop _ 0 gap '<' tail hgap hstop hsemi, Nat.zero_add,
      List.drop_left]
    cases hm : marks.dropWhile (·.1 < place + gap.length) with
    | nil => simp [hm] at hhead
    | cons m ms =>
      simp only [hm, List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      simp
  | template_end st st' place gap tail marks tokens hgap hhead hstep _ ih =>
    have hstop : isBlank '>' = false := by decide
    have hsemi : (profile.passesSemicolons && isBreakIfDone (top st)) = false ∨ '>' ≠ ';' := Or.inr (by decide)
    have hstep' : ShiftStep (parser profile).grammar (parser profile).action (parser profile).after
        st (.template_args_end, ">", place + gap.length) st' := by
      rw [parser_grammar_eq, parser_action_eq, parser_after_eq]; exact hstep
    refine ⟨⟨place + gap.length + 1, tail, (marks.dropWhile (·.1 < place + gap.length)).tail⟩, st', ?_, hstep', ih⟩
    simp only [parser, scan, countGap_append_stop _ 0 gap '>' tail hgap hstop hsemi, Nat.zero_add,
      List.drop_left]
    cases hm : marks.dropWhile (·.1 < place + gap.length) with
    | nil => simp [hm] at hhead
    | cons m ms =>
      simp only [hm, List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      simp
  | token st st' place gap c chars tail marks t text tokens hgap hc hsemi hnomark hchars hlong hnotres hnt hstep _ ih =>
    have hsemi' : (profile.passesSemicolons && isBreakIfDone (top st)) = false ∨ c ≠ ';' := by
      rcases hsemi with h | h
      · exact Or.inl (by simp [h])
      · exact Or.inr h
    have hcand : candidate profile st (place + gap.length) (c :: chars) c
        (marks.dropWhile (·.1 < place + gap.length)) =
        .ok (some (t, text, place + gap.length),
          ⟨place + gap.length + text.length, tail, marks.dropWhile (·.1 < place + gap.length)⟩) := by
      have htake : String.ofList ((c :: chars).take text.length) = text := by
        rw [hchars, ← String.length_toList, List.take_left, String.ofList_toList]
      have hdrop : (c :: chars).drop text.length = tail := by
        rw [hchars, ← String.length_toList, List.drop_left]
      have hnotword : (decide (t = Token.ident_pattern_token) && (Gen.keywords.contains text || Gen.reservedWords.contains text)) = false := by
        by_cases hid : t = Token.ident_pattern_token
        · rw [hid]; simp only [decide_true, Bool.true_and]
          exact Bool.eq_false_iff.2 (hnotres hid)
        · simp [hid]
      have hstep_all : ∀ (all : List Token), all = tokensFrom c →
          (match nextToken profile st all (c :: chars) with
            | none => Except.error (SyntaxError.noToken (place + gap.length))
            | some (u, n) =>
              let word := String.ofList ((c :: chars).take n)
              let isWord := u = Token.ident_pattern_token && (Gen.keywords.contains word || Gen.reservedWords.contains word)
              if isWord && !(profile.takesWordsForNames || (profile.takesWordsForRules && isRuleNext (top st))) then Except.error (SyntaxError.reserved (place + gap.length) word)
              else Except.ok (some (u, word, place + gap.length), Rest.mk (place + gap.length + n) ((c :: chars).drop n) (marks.dropWhile (·.1 < place + gap.length)))) =
          Except.ok (some (t, text, place + gap.length), Rest.mk (place + gap.length + text.length) tail (marks.dropWhile (·.1 < place + gap.length))) := by
        rintro _ rfl
        rw [hnt]
        dsimp only
        rw [htake, hdrop, hnotword]
        simp
      exact hstep_all _ (tokensFromAt_eq c)
    have hstep' : ShiftStep (parser profile).grammar (parser profile).action (parser profile).after
        st (t, text, place + gap.length) st' := by
      rw [parser_grammar_eq, parser_action_eq, parser_after_eq]; exact hstep
    refine ⟨⟨place + gap.length + text.length, tail, marks.dropWhile (·.1 < place + gap.length)⟩, st', ?_, hstep', ih⟩
    simp only [parser, scan, countGap_append_stop _ 0 gap c chars hgap hc hsemi', Nat.zero_add, List.drop_left]
    cases hm : marks.dropWhile (·.1 < place + gap.length) with
    | nil => simpa [hm] using hcand
    | cons m ms =>
      obtain ⟨at_, starts⟩ := m
      have hcand' : candidate profile st (place + gap.length) (c :: chars) c ((at_, starts) :: ms) =
          .ok (some (t, text, place + gap.length), ⟨place + gap.length + text.length, tail, (at_, starts) :: ms⟩) := by
        simpa [hm] using hcand
      by_cases hat : at_ = place + gap.length
      · subst hat
        have hnm := hnomark starts (by simp [hm])
        simp only [true_and]
        rw [ite_eq_right hnm.1, ite_eq_right hnm.2]
        exact hcand'
      · simp only [hat, false_and, ite_false]
        exact hcand'

/-- `Lexes` implies `tokens.length ≤ chars.length` (since every WGSL token is non-empty). -/
private theorem length_le_of_lexes {profile : Profile} {stack : Stack Token Nonterminal Production}
    {place : Nat} {chars : List Char}
    {marks : List (Nat × Bool)} {tokens : List (Token × String × Nat)}
    (hl : Lexes profile stack place chars marks tokens) :
    tokens.length ≤ chars.length := by
  induction hl with
  | done _ _ _ _ _ => simp
  | template_start _ _ _ gap tail _ _ _ _ _ _ ih => simp at ih ⊢; omega
  | template_end _ _ _ gap tail _ _ _ _ _ _ ih => simp at ih ⊢; omega
  | token _ _ _ gap c chars tail _ t text _ _ _ _ _ hchars hlong _ _ _ _ ih =>
    have hspec := Pattern.longest_matches hlong
    have hne : text.length ≠ 0 := by
      intro hz
      have hnil : (c :: chars).take text.length = [] := by simp [hz]
      rw [hnil] at hspec
      exact Token.pattern_not_empty t hspec.2
    have hlen : chars.length + 1 = text.length + tail.length := by
      have := congrArg List.length hchars
      simpa [String.length_toList] using this
    simp at ih ⊢
    omega

/-- The sorted template-list delimiter marks for a comment-free character list. -/
def marksOf (profile : Profile) (chars : List Char) : List (Nat × Bool) :=
  let lists := templateLists profile chars
  ((lists.map fun l => (l.start, true)) ++ lists.map fun l => (l.stop, false)).mergeSort fun a b => a.1 ≤ b.1

/-- spec 067 FR1, FR16: completeness of `Shaders.Wgsl.parse`. If `source` has no null code point,
comment removal yields `chars`, `tree` derives `translation_unit` in the WGSL grammar with no
disallowed `__` identifiers (§3.7), and `Lexes` holds for `tree.leaves` starting from the initial
stack `[]` with the template-list marks of `chars`, then `parse source profile` succeeds and
returns `tree`.

Both the LALR(1) table completeness invariant for all 524 states of `Gen.states` and the
linear fuel bound `(chars.length + 1) * 1024` are proved unconditionally in this file. -/
theorem parse_complete {source : String} {profile : Profile} {chars : List Char} {tree : SyntaxTree}
    (hnoNull : source.toList.findIdx? (· = '\u0000') = none)
    (hcomments : removeComments profile source.toList = .ok chars)
    (hderives : Derives grammar (.list .translation_unit) tree)
    (hlex : Lexes profile [] 0 chars (marksOf profile chars) tree.leaves)
    (hunderscored : underscored profile tree = none) :
    parse source profile = .ok tree := by
  have h1 := wgsl_tree_steps_le hderives
  have h2 := length_le_of_lexes hlex
  have hsteps_le : treeSteps tree ≤ (chars.length + 1) * 1024 := by omega
  have hlist := wgsl_listDriver_parse_complete hderives
  have hfeed := scannerFeeds_of_lexes hlex
  have hdp : (parser profile).parse (treeSteps tree) ⟨0, chars, marksOf profile chars⟩ = .ok tree := by
    have hlist' : (listDriver (parser profile).grammar (parser profile).start
        (parser profile).action (parser profile).after).parse (treeSteps tree) tree.leaves = .ok tree := by
      rw [parser_grammar_eq, parser_start_eq, parser_action_eq, parser_after_eq]
      exact hlist
    exact driver_parse_of_listParse (parser profile) hlist' hfeed
  have htree : treeOf profile chars = .ok tree :=
    Driver.parse_fuel_mono (parser profile) hdp hsteps_le
  simp [parse, hnoNull, hcomments, htree, hunderscored]

/-- spec 067 FR16: completeness under `Profile.standard`, where comment removal never fails. -/
theorem parse_complete_standard {source : String} {tree : SyntaxTree}
    (hnoNull : source.toList.findIdx? (· = '\u0000') = none)
    (hderives : ∀ chars, removeComments .standard source.toList = .ok chars →
      Derives grammar (.list .translation_unit) tree ∧
      Lexes .standard [] 0 chars (marksOf .standard chars) tree.leaves)
    (hunderscored : underscored .standard tree = none) :
    parse source .standard = .ok tree := by
  obtain ⟨chars, hcomm⟩ := removeComments_standard_ok source.toList
  obtain ⟨hd, hl⟩ := hderives chars hcomm
  exact parse_complete hnoNull hcomm hd hl hunderscored

/-- spec 067 FR16: uniqueness (round-trip) of the WGSL parser: any derivation tree of
`translation_unit` having the same token stream as a tree returned by `parse` is identical to it. -/
theorem parse_unique {source : String} {profile : Profile} {t₁ t₂ : SyntaxTree}
    (hparse : parse source profile = .ok t₁)
    (hderives : Derives grammar (.list .translation_unit) t₂)
    (hleaves : t₁.leaves = t₂.leaves) :
    t₁ = t₂ := by
  obtain ⟨chars, _, htree⟩ := parse_tree hparse
  have h1 := listParse_of_driver_parse (parser profile) htree
  have h2 : (listDriver (parser profile).grammar (parser profile).start
      (parser profile).action (parser profile).after).parse (treeSteps t₂) t₂.leaves = .ok t₂ := by
    rw [parser_grammar_eq, parser_start_eq, parser_action_eq, parser_after_eq]
    exact wgsl_listDriver_parse_complete hderives
  rw [hleaves] at h1
  simp only [Driver.parse, listDriver, bind, Except.bind] at h1 h2
  cases hl : t₂.leaves with
  | nil => simp only [hl] at h1 h2; exact listRun_det h1 h2
  | cons hd tl => simp only [hl] at h1 h2; exact listRun_det h1 h2

/-! ## 7. Concrete example: contextual keyword `size` in `fn f() { let size = 1; }` -/

/-- Chunked lookup in `Gen.states` (max drop depth 150) for fast pure-kernel reduction. -/
private def getStateFast (s : Nat) : Option (State Token Nonterminal Production) :=
  if s < 150 then Gen.states[s]?
  else if s < 300 then (Gen.states.drop 150)[s - 150]?
  else if s < 450 then ((Gen.states.drop 150).drop 150)[s - 300]?
  else (((Gen.states.drop 150).drop 150).drop 150)[s - 450]?

private theorem getStateFast_eq (s : Nat) : getStateFast s = Gen.states[s]? := by
  have aux : ∀ (gs : List (State Token Nonterminal Production)),
      (if s < 150 then gs[s]?
       else if s < 300 then (gs.drop 150)[s - 150]?
       else if s < 450 then ((gs.drop 150).drop 150)[s - 300]?
       else (((gs.drop 150).drop 150).drop 150)[s - 450]?) = gs[s]? := by
    intro gs
    by_cases h1 : s < 150
    · rw [ite_eq_left h1]
    · rw [ite_eq_right h1]
      by_cases h2 : s < 300
      · rw [ite_eq_left h2, List.getElem?_drop, show 150 + (s - 150) = s by omega]
      · rw [ite_eq_right h2]
        by_cases h3 : s < 450
        · rw [ite_eq_left h3, List.drop_drop, List.getElem?_drop, show 150 + 150 + (s - 300) = s by omega]
        · rw [ite_eq_right h3, List.drop_drop, List.drop_drop, List.getElem?_drop, show 150 + 150 + 150 + (s - 450) = s by omega]
  unfold getStateFast
  exact aux Gen.states

private def fastAction (s : Nat) (la : Option Token) : Action Production :=
  match getStateFast s with
  | some st => st.action la
  | none => .refuse

private def fastAfter (s : Nat) (nt : Nonterminal) : Option Nat :=
  (getStateFast s).bind (·.after.lookup nt)

private def fastIsValid (s : Nat) (t : Token) : Bool :=
  match fastAction s (some t) with | .refuse => false | _ => true

private theorem actionOf_eq_fastAction (s : Nat) (la : Option Token) :
    actionOf s la = fastAction s la := by
  unfold fastAction
  rw [getStateFast_eq]
  cases hs : Gen.states[s]? with
  | none =>
    unfold actionOf actions
    simp [List.getElem?_toArray, List.getElem?_map, hs]
  | some st =>
    rw [actionOf_eq_row hs la]
    have hck := wgsl_states_ok s st hs
    unfold checkOneState at hck
    dsimp only at hck
    simp only [Bool.and_eq_true] at hck
    have hsok : (shiftMaskOf st.shifts).2 = true := hck.1.1.1
    have hrok : checkReduces (shiftMaskOf st.shifts).1 st.isEnd st.reduces = true := hck.1.2
    have hred_fn : (fun row (x : Production × Bool × List Token) =>
        if x.2.1 = true then
          (x.2.2.foldl (fun row t => row.setIfInBounds t.ctorIdx (.reduce x.1)) row).setIfInBounds
            actions.count (.reduce x.1)
        else x.2.2.foldl (fun row t => row.setIfInBounds t.ctorIdx (.reduce x.1)) row) = redStepFn := rfl
    cases la with
    | none =>
      dsimp only [State.action]
      cases hend : st.isEnd
      · rw [ite_eq_right Bool.false_ne_true]
        cases hfind : st.reduces.find? (·.2.1) with
        | some e =>
          obtain ⟨p, atEnd, ts⟩ := e
          have hmem : (p, atEnd, ts) ∈ st.reduces := List.mem_of_find?_eq_some hfind
          have hat : atEnd = true := List.find?_some hfind
          have hbit : (reduceEntryMask (p, atEnd, ts)).testBit (optTokenIdx none) = true :=
            (reduceEntryMask_spec (p, atEnd, ts) none).2 hat
          have hpm : (prodRedMask p st.reduces).testBit (optTokenIdx none) = true := by
            unfold prodRedMask
            rw [prodRedMask_spec]
            exact Or.inr ⟨(p, atEnd, ts), hmem, rfl, hbit⟩
          exact row_reduce_eq hsok hrok hpm
        | none =>
          have hall : ∀ e ∈ st.reduces, (reduceEntryMask e).testBit (optTokenIdx none) = false := by
            intro e he
            have hne : e.2.1 ≠ true := fun h => by
              have := List.find?_eq_none.1 hfind e he
              simp [h] at this
            exact Bool.eq_false_iff.2 fun hb => hne ((reduceEntryMask_spec e none).1 hb)
          have hsh_miss := foldl_setIfInBounds_miss st.shifts
            (st.reduces.foldl redStepFn (Array.replicate (actions.count + 1) Action.refuse))
            (fun x => x.1.ctorIdx) (fun x => Action.shift x.2) (optTokenIdx none)
            (fun x _ => by
              have := Token.ctorIdx_lt x.1
              have heof : Token.all.length = eofBit := rfl
              show x.1.ctorIdx ≠ eofBit
              omega)
          unfold actions.row
          dsimp only
          rw [hend, ite_eq_right Bool.false_ne_true, hred_fn, hsh_miss,
            red_fold_miss st.reduces _ none hall, Array.getElem?_replicate]
          simp [optTokenIdx_lt_row none]
      · rw [ite_eq_left rfl]
        exact row_accept_eq hend
    | some t =>
      dsimp only [State.action]
      cases hshf : st.shifts.find? (·.1 = t) with
      | some e =>
        obtain ⟨u, to⟩ := e
        have hmem : (u, to) ∈ st.shifts := List.mem_of_find?_eq_some hshf
        have hu : u = t := by simpa using List.find?_some hshf
        subst hu
        exact row_shift_eq hsok hmem
      | none =>
        have hno_sh : ∀ x ∈ st.shifts, x.1.ctorIdx ≠ optTokenIdx (some t) := by
          intro x hx heq
          have hxt : x.1 = t := Token.ctorIdx_inj heq
          have := List.find?_eq_none.1 hshf x hx
          simp [hxt] at this
        have hcont_eq : (fun x : Production × Bool × List Token => x.2.2.contains t) =
            (fun x : Production × Bool × List Token => decide (t ∈ x.2.2)) := by
          funext x; simp
        rw [hcont_eq]
        cases hredf : st.reduces.find? (fun x => decide (t ∈ x.2.2)) with
        | some e =>
          obtain ⟨p, atEnd, ts⟩ := e
          have hmem : (p, atEnd, ts) ∈ st.reduces := List.mem_of_find?_eq_some hredf
          have ht : t ∈ ts := by simpa using List.find?_some hredf
          have hbit : (reduceEntryMask (p, atEnd, ts)).testBit (optTokenIdx (some t)) = true :=
            (reduceEntryMask_spec (p, atEnd, ts) (some t)).2 ht
          have hpm : (prodRedMask p st.reduces).testBit (optTokenIdx (some t)) = true := by
            unfold prodRedMask
            rw [prodRedMask_spec]
            exact Or.inr ⟨(p, atEnd, ts), hmem, rfl, hbit⟩
          exact row_reduce_eq hsok hrok hpm
        | none =>
          have hall : ∀ e ∈ st.reduces, (reduceEntryMask e).testBit (optTokenIdx (some t)) = false := by
            intro e he
            have hnt : t ∉ e.2.2 := by
              have := List.find?_eq_none.1 hredf e he
              simpa using this
            exact Bool.eq_false_iff.2 fun hb => hnt ((reduceEntryMask_spec e (some t)).1 hb)
          have hsh_miss := foldl_setIfInBounds_miss st.shifts
            (st.reduces.foldl redStepFn (Array.replicate (actions.count + 1) Action.refuse))
            (fun x => x.1.ctorIdx) (fun x => Action.shift x.2) (optTokenIdx (some t)) hno_sh
          have hne_end : actions.count ≠ optTokenIdx (some t) := by
            rw [actions_count_eq]
            have := Token.ctorIdx_lt t
            show eofBit ≠ t.ctorIdx
            have heof : Token.all.length = eofBit := rfl
            omega
          unfold actions.row
          dsimp only
          rw [hred_fn]
          cases st.isEnd
          · rw [ite_eq_right Bool.false_ne_true, hsh_miss,
              red_fold_miss st.reduces _ (some t) hall, Array.getElem?_replicate]
            simp [optTokenIdx_lt_row (some t)]
          · rw [ite_eq_left rfl, Array.getElem?_setIfInBounds, ite_eq_right hne_end,
              hsh_miss, red_fold_miss st.reduces _ (some t) hall, Array.getElem?_replicate]
            simp [optTokenIdx_lt_row (some t)]

private theorem afterOf_eq_fastAfter (s : Nat) (nt : Nonterminal) :
    afterOf s nt = fastAfter s nt := by
  unfold afterOf afters fastAfter
  rw [getStateFast_eq]
  cases hs : Gen.states[s]? <;> simp [List.getElem?_toArray, List.getElem?_map, hs]

private theorem isValid_eq_fastIsValid (s : Nat) (t : Token) :
    isValid s t = fastIsValid s t := by
  unfold isValid fastIsValid
  rw [actionOf_eq_fastAction]
  rfl

/-- Fast kernel lemma for `nextToken` without unfolding the `10^12` fuel of `goesOnWith`:
if `t` is valid, goes on in `f ≤ 10^12` steps, and wins `longestToken` among all valid tokens
in `all` (strictly beating any earlier token and tying or beating any later token), then
`nextToken` returns `some (t, n)`. -/
private theorem nextToken_eq_of_valid {profile : Profile}
    {stack : Stack Token Nonterminal Production} {all : List Token} {chars : List Char}
    {t : Token} {n f : Nat}
    (hevery : profile.takesEveryToken = false)
    (hmatch : t.pattern.longest chars = some n)
    (hgoes : goesOn fastAction fastAfter grammar t f [] stack = true)
    (hf : f ≤ 1000000000000)
    (pre post : List Token)
    (hvalid : all.filter (fastIsValid (top stack)) = pre ++ t :: post)
    (hpre : ∀ u ∈ pre, ∀ m, u.pattern.longest chars = some m → m < n)
    (hpost : ∀ u ∈ post, ∀ m, u.pattern.longest chars = some m → m ≤ n) :
    nextToken profile stack all chars = some (t, n) := by
  have hact_fun : actionOf = fastAction := funext fun s => funext fun la => actionOf_eq_fastAction s la
  have hafter_fun : afterOf = fastAfter := funext fun s => funext fun nt => afterOf_eq_fastAfter s nt
  have hval_fun : isValid (top stack) = fastIsValid (top stack) :=
    funext fun u => isValid_eq_fastIsValid (top stack) u
  have hg : goesOnWith stack t = true := by
    unfold goesOnWith
    rw [hact_fun, hafter_fun]
    have := goesOn_fuel_mono (extra := 1000000000000 - f) hgoes
    rwa [Nat.add_sub_cancel' hf] at this
  have hfilt : (all.filter (isValid (top stack))).filter (goesOnWith stack) =
      pre.filter (goesOnWith stack) ++ t :: post.filter (goesOnWith stack) := by
    rw [hval_fun, hvalid, List.filter_append, List.filter_cons, hg, ite_eq_left rfl]
  have hlong := longestToken_eq_some hmatch
    (pre.filter (goesOnWith stack)) (post.filter (goesOnWith stack)) hfilt
    (fun u hu => hpre u (List.mem_filter.1 hu).1)
    (fun u hu => hpost u (List.mem_filter.1 hu).1)
  unfold nextToken
  rw [hevery, ite_eq_right Bool.false_ne_true, hlong]
  rfl

private theorem removeComments_no_slash (profile : Profile) (text : List Char) (h : '/' ∉ text) :
    removeComments profile text = .ok text := by
  have go : ∀ (n : Nat) (passed : Bool) (done rest : List Char),
      rest.length ≤ n → '/' ∉ rest → withoutComments profile passed done rest = .ok (done.reverse ++ rest) := by
    intro n
    induction n with
    | zero =>
      intro passed done rest hlen _
      cases rest with
      | nil => simp [withoutComments]
      | cons _ _ => simp at hlen
    | succ n ih =>
      intro passed done rest hlen hn
      cases rest with
      | nil => simp [withoutComments]
      | cons c r =>
        have hne : c ≠ '/' := fun he => hn (he ▸ .head _)
        have hrest : '/' ∉ r := fun hm => hn (.tail _ hm)
        have hlen' : r.length ≤ n := by simp at hlen; omega
        rw [withoutComments]
        · rw [ih passed (c :: done) r hlen' hrest]
          simp [List.reverse_cons]
        · intro _ hc _; exact hne hc
        · intro _ hc _; exact hne hc
  simpa [removeComments] using go text.length false [] text (Nat.le_refl _) h

private theorem templateLists_no_lt (profile : Profile) (text : List Char) (h : '<' ∉ text) :
    templateLists profile text = [] := by
  have go : ∀ (n : Nat) (d : Discovery) (place : Nat) (rest : List Char),
      rest.length ≤ n → d.pending = [] → d.found = [] → '<' ∉ rest →
      d.go profile place rest = [] := by
    intro n
    induction n with
    | zero =>
      intro d place rest hlen _ hfound _
      cases rest with
      | nil => simp [Discovery.go, hfound]
      | cons _ _ => simp at hlen
    | succ n ih =>
      intro d place rest hlen hpend hfound hlt
      cases rest with
      | nil => simp [Discovery.go, hfound]
      | cons c rest =>
        rw [Discovery.go]
        have hlen' : (rest.drop (d.step profile place c rest).2).length ≤ n := by
          simp only [List.length_cons] at hlen; simp only [List.length_drop]; omega
        have hlt' : '<' ∉ rest.drop (d.step profile place c rest).2 := fun hm =>
          hlt (.tail _ (List.mem_of_mem_drop hm))
        have hstep : (d.step profile place c rest).1.pending = [] ∧
            (d.step profile place c rest).1.found = [] := by
          unfold Discovery.step
          split
          · exact ⟨hpend, hfound⟩
          · split
            · exact ⟨hpend, hfound⟩
            · split
              · dsimp only
                split
                · exact ⟨hpend, hfound⟩
                · split
                  · exact ⟨hpend, hfound⟩
                  · exact ⟨hpend, hfound⟩
                  · rename_i heq
                    exfalso
                    exact hlt (.tail _ (List.mem_of_mem_drop (heq ▸ List.mem_cons_self)))
                  · exact ⟨hpend, hfound⟩
              · split <;> simp [hpend, hfound, Discovery.pop, Discovery.clear]
        exact ih _ _ _ hlen' hstep.1 hstep.2 hlt'
  exact go text.length {} 0 text (Nat.le_refl _) rfl rfl h

/-- The syntax tree for `fn f() { let size = 1; }`. -/
private def contextualKeywordTree : SyntaxTree :=
  .node .translation_unit
    [.node .abbreviation_1_1 [],
     .node .abbreviation_2_2
       [.node .abbreviation_2_1 [],
        .node .abbreviation_31_1
          [.node .global_decl_5
            [.node .function_decl
              [.node .abbreviation_8_1 [],
               .node .function_header
                 [.token .fn "fn" 0,
                  .node .ident [.node .ident_pattern_token [.token .ident_pattern_token "f" 3]],
                  .token .paren_left "(" 4,
                  .node .abbreviation_27_1 [],
                  .token .paren_right ")" 5,
                  .node .abbreviation_28_1 []],
               .node .compound_statement
                 [.node .abbreviation_8_1 [],
                  .token .brace_left "{" 7,
                  .node .abbreviation_15_2
                    [.node .abbreviation_15_1 [],
                     .node .statement_9
                       [.node .variable_or_value_statement_3
                         [.token .let "let" 9,
                          .node .optionally_typed_ident
                            [.node .ident [.node .ident_pattern_token [.token .ident_pattern_token "size" 13]],
                             .node .abbreviation_10_1 []],
                          .token .equal "=" 18,
                          .node .expression_1
                            [.node .relational_expression_1
                              [.node .shift_expression_1
                                [.node .additive_expression_1
                                  [.node .multiplicative_expression_1
                                    [.node .unary_expression_1
                                      [.node .singular_expression
                                        [.node .primary_expression_3
                                          [.node .literal_1
                                            [.node .int_literal_1
                                              [.node .decimal_int_literal_2
                                                [.token .decimal_int_literal_2 "1" 20]]]],
                                         .node .abbreviation_14_1 []]]]]]]]],
                        .token .semicolon ";" 21]],
                  .token .brace_right "}" 23]]]]]]

private def checkDerives : SyntaxTree → Nonterminal → Bool
  | .node p parts, n => p.left == n && checkDerivesAll p.right parts
  | .token _ _ _, _ => false
where
  checkDerivesAll : List (Symbol Token Nonterminal) → List SyntaxTree → Bool
    | [], [] => true
    | .token t :: syms, .token t' _ _ :: ts => t == t' && checkDerivesAll syms ts
    | .list n :: syms, tr :: ts => checkDerives tr n && checkDerivesAll syms ts
    | _, _ => false

private theorem checkDerives_sound {tr : SyntaxTree} {n : Nonterminal}
    (h : checkDerives tr n = true) : Derives grammar (.list n) tr := by
  have go : ∀ k, (∀ t m, nodeCount t ≤ k → checkDerives t m = true → Derives grammar (.list m) t) ∧
      (∀ syms ts, nodeCountAll ts ≤ k → checkDerives.checkDerivesAll syms ts = true →
        DerivesAll grammar syms ts) := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun t m hle hc => ?_, fun syms ts hle hc => ?_⟩
      · cases t with
        | token _ _ _ => simp [checkDerives] at hc
        | node _ _ => simp [nodeCount] at hle
      · induction syms generalizing ts with
        | nil =>
          cases ts with
          | nil => exact .nil
          | cons _ _ => simp [checkDerives.checkDerivesAll] at hc
        | cons s syms ih =>
          cases ts with
          | nil => cases s <;> simp [checkDerives.checkDerivesAll] at hc
          | cons t ts =>
            cases s with
            | token tok =>
              cases t with
              | node _ _ => simp [checkDerives.checkDerivesAll] at hc
              | token tok' text place =>
                simp only [checkDerives.checkDerivesAll, Bool.and_eq_true, beq_iff_eq] at hc
                rcases hc with ⟨rfl, hc'⟩
                simp only [nodeCountAll, nodeCount, Nat.zero_add] at hle
                exact .cons (.token tok text place) (ih ts hle hc')
            | list m =>
              cases t with
              | token _ _ _ => simp [checkDerives.checkDerivesAll, checkDerives] at hc
              | node _ _ => simp [nodeCountAll, nodeCount] at hle
    | succ k ih =>
      have single : ∀ t m, nodeCount t ≤ k + 1 → checkDerives t m = true → Derives grammar (.list m) t := by
        intro t m hle hc
        cases t with
        | token _ _ _ => simp [checkDerives] at hc
        | node p parts =>
          simp only [nodeCount] at hle
          simp only [checkDerives, Bool.and_eq_true, beq_iff_eq] at hc
          rcases hc with ⟨rfl, hc'⟩
          exact .node p parts (ih.2 p.right parts (by omega) hc')
      refine ⟨single, fun syms ts hle hc => ?_⟩
      induction syms generalizing ts with
      | nil =>
        cases ts with
        | nil => exact .nil
        | cons _ _ => simp [checkDerives.checkDerivesAll] at hc
      | cons s syms ihs =>
        cases ts with
        | nil => cases s <;> simp [checkDerives.checkDerivesAll] at hc
        | cons t ts =>
          simp only [nodeCountAll] at hle
          cases s with
          | token tok =>
            cases t with
            | node _ _ => simp [checkDerives.checkDerivesAll] at hc
            | token tok' text place =>
              simp only [checkDerives.checkDerivesAll, Bool.and_eq_true, beq_iff_eq] at hc
              rcases hc with ⟨rfl, hc'⟩
              exact .cons (.token tok text place) (ihs ts (by omega) hc')
          | list m =>
            simp only [checkDerives.checkDerivesAll, Bool.and_eq_true] at hc
            exact .cons (single t m (by omega) hc.1) (ihs ts (by omega) hc.2)
  exact (go (nodeCount tr)).1 tr n (Nat.le_refl _) h

/-- Behind `@` (state 100), `size` lexes as `.size` rather than `.ident_pattern_token`, showing
why `Lexes` must be indexed by the actual parser stack rather than quantifying over all stacks. -/
theorem size_after_at_is_keyword :
    actionOf 100 (some .size) = .shift 186 ∧
    nextToken .standard [(100, .token .attr, .token .attr "@" 0)]
      (tokensFrom 's') "size = 1; }".toList = some (.size, 4) := by
  refine ⟨by rw [actionOf_eq_fastAction]; rfl, ?_⟩
  exact nextToken_eq_of_valid rfl rfl (f := 1) rfl (by omega) [] [.subgroup_size, .ident_pattern_token] rfl
    nofun fun u hu m hm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · cases hm
      · change some 4 = some m at hm; cases hm; omega

/-- Concrete example showing that `fn f() { let size = 1; }` (using the contextual keyword `size`
as a variable name) satisfies every hypothesis of `Shaders.Wgsl.parse_complete` and is accepted
by `Shaders.Wgsl.parse`. -/
theorem parse_complete_contextual_keyword :
    parse "fn f() { let size = 1; }" .standard = .ok contextualKeywordTree := by
  have hnoNull : "fn f() { let size = 1; }".toList.findIdx? (· = '\u0000') = none := rfl
  have hcomm : removeComments .standard "fn f() { let size = 1; }".toList =
      .ok "fn f() { let size = 1; }".toList :=
    removeComments_no_slash .standard _ (by decide)
  have hmarks : marksOf .standard "fn f() { let size = 1; }".toList = [] := by
    unfold marksOf
    rw [templateLists_no_lt .standard "fn f() { let size = 1; }".toList (by decide)]
    simp
  have hder : Derives grammar (.list .translation_unit) contextualKeywordTree :=
    checkDerives_sound rfl
  have hunder : underscored .standard contextualKeywordTree = none := by
    unfold contextualKeywordTree
    simp [underscored, underscoredIn, Tree.leavesOfAll, Tree.leaves, show Profile.standard.takesWordsForNames = false from rfl]
  have hact_sh : ∀ {s : Nat} {t : Token} {to : Nat},
      fastAction s (some t) = .shift to → actionOf s (some t) = .shift to := fun h => by
    rwa [actionOf_eq_fastAction]
  have hact_rd : ∀ {s : Nat} {t : Token} {p : Production},
      fastAction s (some t) = .reduce p → actionOf s (some t) = .reduce p := fun h => by
    rwa [actionOf_eq_fastAction]
  have hgo_nt : ∀ {s : Nat} {nt : Nonterminal} {to : Nat},
      fastAfter s nt = some to → afterOf s nt = some to := fun h => by
    rwa [afterOf_eq_fastAfter]
  have hlex : Lexes .standard [] 0 "fn f() { let size = 1; }".toList [] contextualKeywordTree.leaves := by
    show Lexes .standard [] 0 "fn f() { let size = 1; }".toList []
      [(.fn, "fn", 0), (.ident_pattern_token, "f", 3), (.paren_left, "(", 4),
       (.paren_right, ")", 5), (.brace_left, "{", 7), (.let, "let", 9),
       (.ident_pattern_token, "size", 13), (.equal, "=", 18),
       (.decimal_int_literal_2, "1", 20), (.semicolon, ";", 21), (.brace_right, "}", 23)]
    -- Token 1: "fn" at state 0
    refine .token [] _ 0 [] 'f' "n f() { let size = 1; }".toList " f() { let size = 1; }".toList []
      .fn "fn" _ rfl rfl (Or.inr (by decide)) (fun _ h => by simp at h) rfl rfl (by intro h; cases h)
      (nextToken_eq_of_valid rfl rfl (f := 4) rfl (by omega) [] [] rfl nofun nofun)
      (.reduce (hact_rd rfl) rfl (hgo_nt rfl)
        (.reduce (hact_rd rfl) rfl (hgo_nt rfl)
          (.reduce (hact_rd rfl) rfl (hgo_nt rfl)
            (.shift (hact_sh rfl))))) ?_
    -- Token 2: "f" at state 99
    refine .token _ _ 2 [' '] 'f' "() { let size = 1; }".toList "() { let size = 1; }".toList []
      .ident_pattern_token "f" _ rfl rfl (Or.inr (by decide)) (fun _ h => by simp at h) rfl rfl (by intro _; decide)
      (nextToken_eq_of_valid rfl rfl (f := 1) rfl (by omega) [] [] rfl nofun nofun)
      (.shift (hact_sh rfl)) ?_
    -- Token 3: "(" at state 11
    refine .token _ _ 4 [] '(' ") { let size = 1; }".toList ") { let size = 1; }".toList []
      .paren_left "(" _ rfl rfl (Or.inr (by decide)) (fun _ h => by simp at h) rfl rfl (by intro h; cases h)
      (nextToken_eq_of_valid rfl rfl (f := 3) rfl (by omega) [] [] rfl nofun nofun)
      (.reduce (hact_rd rfl) rfl (hgo_nt rfl)
        (.reduce (hact_rd rfl) rfl (hgo_nt rfl)
          (.shift (hact_sh rfl)))) ?_
    -- Token 4: ")" at state 247
    refine .token _ _ 5 [] ')' " { let size = 1; }".toList " { let size = 1; }".toList []
      .paren_right ")" _ rfl rfl (Or.inr (by decide)) (fun _ h => by simp at h) rfl rfl (by intro h; cases h)
      (nextToken_eq_of_valid rfl rfl (f := 2) rfl (by omega) [] [] rfl nofun nofun)
      (.reduce (hact_rd rfl) rfl (hgo_nt rfl)
        (.shift (hact_sh rfl))) ?_
    -- Token 5: "{" at state 309
    refine .token _ _ 6 [' '] '{' " let size = 1; }".toList " let size = 1; }".toList []
      .brace_left "{" _ rfl rfl (Or.inr (by decide)) (fun _ h => by simp at h) rfl rfl (by intro h; cases h)
      (nextToken_eq_of_valid rfl rfl (f := 4) rfl (by omega) [] [] rfl nofun nofun)
      (.reduce (hact_rd rfl) rfl (hgo_nt rfl)
        (.reduce (hact_rd rfl) rfl (hgo_nt rfl)
          (.reduce (hact_rd rfl) rfl (hgo_nt rfl)
            (.shift (hact_sh rfl))))) ?_
    -- Token 6: "let" at state 263
    refine .token _ _ 8 [' '] 'l' "et size = 1; }".toList " size = 1; }".toList []
      .let "let" _ rfl rfl (Or.inr (by decide)) (fun _ h => by simp at h) rfl rfl (by intro h; cases h)
      (nextToken_eq_of_valid rfl rfl (f := 2) rfl (by omega) [] [.loop, .ident_pattern_token] rfl
        nofun fun u hu m hm => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl
          · cases hm
          · change some 3 = some m at hm; cases hm; decide)
      (.reduce (hact_rd rfl) rfl (hgo_nt rfl)
        (.shift (hact_sh rfl))) ?_
    -- Token 7: contextual keyword "size" at state 326 (after `let`!)
    refine .token _ _ 12 [' '] 's' "ize = 1; }".toList " = 1; }".toList []
      .ident_pattern_token "size" _ rfl rfl (Or.inr (by decide)) (fun _ h => by simp at h) rfl rfl (by intro _; decide)
      (nextToken_eq_of_valid rfl rfl (f := 1) rfl (by omega) [] [] rfl nofun nofun)
      (.shift (hact_sh rfl)) ?_
    -- Token 8: "=" at state 11
    refine .token _ _ 17 [' '] '=' " 1; }".toList " 1; }".toList []
      .equal "=" _ rfl rfl (Or.inr (by decide)) (fun _ h => by simp at h) rfl rfl (by intro h; cases h)
      (nextToken_eq_of_valid rfl rfl (f := 5) rfl (by omega) [] [.equal_equal] rfl
        nofun (by intro u hu m hm; simp at hu; subst hu; cases hm))
      (.reduce (hact_rd rfl) rfl (hgo_nt rfl)
        (.reduce (hact_rd rfl) rfl (hgo_nt rfl)
          (.reduce (hact_rd rfl) rfl (hgo_nt rfl)
            (.reduce (hact_rd rfl) rfl (hgo_nt rfl)
              (.shift (hact_sh rfl)))))) ?_
    -- Token 9: "1" at state 436
    refine .token _ _ 19 [' '] '1' "; }".toList "; }".toList []
      .decimal_int_literal_2 "1" _ rfl rfl (Or.inr (by decide)) (fun _ h => by simp at h) rfl rfl (by intro h; cases h)
      (nextToken_eq_of_valid rfl rfl (f := 1) rfl (by omega) []
        [.decimal_float_literal_2, .decimal_float_literal_3, .decimal_float_literal_4, .decimal_float_literal_5] rfl
        nofun (by intro u hu m hm; simp at hu; rcases hu with rfl | rfl | rfl | rfl <;> cases hm))
      (.shift (hact_sh rfl)) ?_
    -- Token 10: ";" at state 50
    refine .token _ _ 21 [] ';' " }".toList " }".toList []
      .semicolon ";" _ rfl rfl (Or.inl rfl) (fun _ h => by simp at h) rfl rfl (by intro h; cases h)
      (nextToken_eq_of_valid rfl rfl (f := 14) rfl (by omega) [] [] rfl nofun nofun)
      (.reduce (hact_rd rfl) rfl (hgo_nt rfl)
        (.reduce (hact_rd rfl) rfl (hgo_nt rfl)
          (.reduce (hact_rd rfl) rfl (hgo_nt rfl)
            (.reduce (hact_rd rfl) rfl (hgo_nt rfl)
              (.reduce (hact_rd rfl) rfl (hgo_nt rfl)
                (.reduce (hact_rd rfl) rfl (hgo_nt rfl)
                  (.reduce (hact_rd rfl) rfl (hgo_nt rfl)
                    (.reduce (hact_rd rfl) rfl (hgo_nt rfl)
                      (.reduce (hact_rd rfl) rfl (hgo_nt rfl)
                        (.reduce (hact_rd rfl) rfl (hgo_nt rfl)
                          (.reduce (hact_rd rfl) rfl (hgo_nt rfl)
                            (.reduce (hact_rd rfl) rfl (hgo_nt rfl)
                              (.reduce (hact_rd rfl) rfl (hgo_nt rfl)
                                (.shift (hact_sh rfl))))))))))))))) ?_
    -- Token 11: "}" at state 399
    refine .token _ _ 22 [' '] '}' "".toList "".toList []
      .brace_right "}" _ rfl rfl (Or.inr (by decide)) (fun _ h => by simp at h) rfl rfl (by intro h; cases h)
      (nextToken_eq_of_valid rfl rfl (f := 3) rfl (by omega) [] [] rfl nofun nofun)
      (.reduce (hact_rd rfl) rfl (hgo_nt rfl)
        (.reduce (hact_rd rfl) rfl (hgo_nt rfl)
          (.shift (hact_sh rfl)))) ?_
    exact .done _ 24 [] [] rfl
  rw [← hmarks] at hlex
  exact parse_complete hnoNull hcomm hder hlex hunder

end Shaders.Wgsl
