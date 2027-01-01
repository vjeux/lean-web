import EcmaParse.Engine.First
import EcmaParse.Lex.Whole

/-!
# Nonterminals ahead

`[lookahead ∉ N]` asks whether an instance of |N| starts at a place. Where |N| has more texts than can be listed,
a grammar has to be asked, and it can be the same one that has the restriction (`Grammar/Ordered.lean`).

The answers are worked out from the end of the text to its start, and at each code point for one nonterminal after
the other. Each one that matches is written on the code point (`Ch.ahead`), where the restrictions of the next
ones find it. `Marked` says this as a relation; `mark` does it.
-/

namespace EcmaParse
open Ecma Ecma.Notation

/-- `c'` is `c` with those of the nonterminals `gs` written on it that have an instance at the start of `c`, `cs`:
each in turn, with the answers for the ones before it known. -/
inductive Marks (G : Prods) (U : Unicode) (cs : List Ch) : (gs : List (Name × Nat)) → (c c' : Ch) → Prop where
  | nil {c} : Marks G U cs [] c c
  | yes {g gs c c' n t} : Derives G .codePoints (lexReading U (c :: cs)) g.1 g.2 0 n t →
      Marks G U cs gs { c with ahead := g :: c.ahead } c' → Marks G U cs (g :: gs) c c'
  | no {g gs c c'} : (∀ n t, ¬ Derives G .codePoints (lexReading U (c :: cs)) g.1 g.2 0 n t) →
      Marks G U cs gs c c' → Marks G U cs (g :: gs) c c'

/-- `cs'` is the text `cs` with the nonterminals of `gs` that have an instance somewhere written there. -/
inductive Marked (G : Prods) (U : Unicode) (gs : List (Name × Nat)) : List Ch → List Ch → Prop where
  | nil : Marked G U gs [] []
  | cons {c c' cs cs'} : Marked G U gs cs cs' → Marks G U cs' gs c c' → Marked G U gs (c :: cs) (c' :: cs')

namespace Lexer
variable (L : Lexer)

/-- A nonterminal that restrictions ask for, with its parameters. -/
structure Asked where
  nt : Name
  mask : Nat
  /-- The number of the instance. -/
  id : Nat
  /-- The terminals that an instance can start with, as the bits of a number. -/
  first : Nat
deriving Repr, Inhabited

/-- The terminals that a code point is, as the bits of a number. -/
def bitsAt (c : Ch) : Nat := (L.tok c).terms.foldl (fun m x => m ||| 1 <<< x.1) 0

/-- Write on `c` those of `gs` that match at the start of `c`, `cs`. Most cannot start with the code point `c`, whose
terminals are `here`, and the engine does not have to look for them. -/
def markOne (cs : List Ch) (here : Nat) : List Asked → Ch → Res Ch
  | [], c => .ok c
  | g :: gs, c =>
    match Nat.beq (Nat.land g.first here) 0 with
    | true => markOne cs here gs c
    | false =>
      match L.longest (L.goal g.id []) (c :: cs) with
      | .ok (some _) => markOne cs here gs { c with ahead := (g.nt, g.mask) :: c.ahead }
      | .ok none => markOne cs here gs c
      | .ambiguous => .ambiguous
      | .limit => .limit

/-- Write on every code point of a text those of `gs` that match from there. -/
def mark (gs : List Asked) : List Ch → Res (List Ch)
  | [] => .ok []
  | c :: cs =>
    match mark gs cs with
    | .ok cs => match L.markOne cs (L.bitsAt c) gs c with
      | .ok c => .ok (c :: cs)
      | .ambiguous => .ambiguous
      | .limit => .limit
    | r => r

/-! ### In a loop

`mark` takes a stack frame for each code point. The code that runs goes along the text turned around (spec 011 FR17). And where a code point has the same nonterminals written on it as the next one, they are there once:
a pattern can have millions of digits. -/

/-- `c`, whose list of nonterminals is that of the next code point where both are the same. -/
@[inline] def withNext (c : Ch) : List Ch → Ch
  | d :: _ => match decEq d.ahead c.ahead with
    | isTrue _ => { c with ahead := d.ahead }
    | isFalse _ => c
  | [] => c

theorem withNext_eq (c : Ch) (cs : List Ch) : withNext c cs = c := by
  unfold withNext
  split
  · split
    · next e _ => rw [e]
    · rfl
  · rfl

/-- Go on with the code points `cs`, the last one first, before the marked text `done`. -/
def markOnto (gs : List Asked) : (cs done : List Ch) → Res (List Ch)
  | [], done => .ok done
  | c :: cs, done =>
    match L.markOne done (L.bitsAt c) gs c with
    | .ok c => markOnto gs cs (withNext c done :: done)
    | .ambiguous => .ambiguous
    | .limit => .limit

/-- `mark`, in a loop. -/
def markByLoop (gs : List Asked) (cs : List Ch) : Res (List Ch) := L.markOnto gs cs.reverse []

/-- What stops at the end of a text stops all of it. -/
theorem mark_append {gs : List Asked} {bs : List Ch} (h : ∀ cs, L.mark gs bs ≠ .ok cs) :
    ∀ as, L.mark gs (as ++ bs) = L.mark gs bs
  | [] => rfl
  | a :: as => by
    rw [List.cons_append, mark, mark_append h as]
    cases hb : L.mark gs bs with
    | ok cs => exact absurd hb (h cs)
    | ambiguous => rfl
    | limit => rfl

theorem markOnto_eq {gs : List Asked} : ∀ (cs : List Ch) {bs done : List Ch}, L.mark gs bs = .ok done →
    L.markOnto gs cs done = L.mark gs (cs.reverse ++ bs)
  | [], _, _, h => h.symm
  | c :: cs, bs, done, h => by
    have one : L.mark gs (c :: bs) = match L.markOne done (L.bitsAt c) gs c with
        | .ok c => .ok (c :: done)
        | .ambiguous => .ambiguous
        | .limit => .limit := by rw [mark, h]
    rw [markOnto, List.reverse_cons, List.append_assoc, List.singleton_append]
    cases hc : L.markOne done (L.bitsAt c) gs c with
    | ok c' => rw [hc] at one; simp only [withNext_eq]; exact markOnto_eq cs one
    | ambiguous => rw [hc] at one; rw [L.mark_append (fun _ => by rw [one]; nofun), one]
    | limit => rw [hc] at one; rw [L.mark_append (fun _ => by rw [one]; nofun), one]

/-- spec 011 FR17: the loop is the definition. -/
@[csimp] theorem mark_eq : @mark = @markByLoop := by
  funext L gs cs
  rw [markByLoop, L.markOnto_eq cs.reverse (bs := []) rfl, List.reverse_reverse, List.append_nil]

/-! ## The nonterminals that restrictions ask for -/

/-- The number of the instance that the check number `c` asks for. None, when no alternative of the nonterminal is
available with its parameters: then no text is an instance. A number that no instance has, when the tables do not
know it. -/
def asks (c : Nat) : Option Nat :=
  match L.X.checks[c]? with
  | some (.notAhead nt mask) =>
    match L.X.instId nt mask with
    | some B => match (L.C.prodsOf B).isEmpty && (L.X.empties.get? B).isNone with
      | true => none
      | false => some B
    | none => some L.X.size
  | _ => none

/-- Whether everything that the restrictions at the start of a right-hand side ask for is in the set `known`. -/
def asksFirst (known : Nat) : List Sym → Bool
  | .z c :: rest => (match L.asks c with
    | some B => hasBit known B
    | none => true) && asksFirst known rest
  | .e _ :: rest => asksFirst known rest
  | _ => true

/-- The same for all that restrictions ask for at the start of an instance of `A`. Of the productions of the
nonterminals that can start one, `specOf` has those that begin with a restriction. -/
def asksAt (known A : Nat) : Bool := (L.C.specOf A).all fun q => L.asksFirst known q.rhs

/-- Does each of `gs` ask at its start only for what is in `known` or is one before it? -/
def inTurn (known : Nat) : List Asked → Bool
  | [] => true
  | g :: gs => L.asksAt known g.id && inTurn (known ||| 1 <<< g.id) gs

/-- Whether the set `reach` has every instance that one in it refers to or asks for, and `asked` every one that a
restriction in them asks for. -/
def isReach (reach asked : Nat) : Bool :=
  (List.range L.X.size).all fun A => !hasBit reach A || (L.C.prodsOf A).all fun q => q.rhs.all fun
    | .n B => Nat.ble L.X.size B || hasBit reach B
    | .z c => match L.asks c with
      | some B => hasBit reach B && hasBit asked B
      | none => true
    | _ => true

/-- Does `gs` have everything that restrictions ask for in the instances reached from `A`, each after those that
it asks for itself at its start? `reach` has the numbers of these instances. -/
def asksInOrder (reach : Nat) (gs : List Asked) (A : Nat) : Bool :=
  hasBit reach A && L.isReach reach (gs.foldl (fun m g => m ||| 1 <<< g.id) 0) && L.inTurn 0 gs

/-! ### Finding them

Nothing relies on these: what they find is checked. -/

/-- The instances reached from `todo`, in front of `seen`. -/
def reachFrom : Nat → List Nat → List Nat → List Nat
  | 0, _, seen => seen
  | _ + 1, [], seen => seen
  | f + 1, A :: todo, seen =>
    if seen.contains A || Nat.ble L.X.size A then reachFrom f todo seen else
    reachFrom f (((L.C.prodsOf A).flatMap (·.rhs)).filterMap (fun
      | .n B => some B
      | .z c => L.asks c
      | _ => none) ++ todo) (A :: seen)

/-- Put each of the instances `todo` in the list `done` after those that it asks for at its start. -/
def sortAsks : Nat → List Nat → List Nat → List Nat
  | 0, _, done => done
  | _ + 1, [], done => done
  | f + 1, A :: todo, done =>
    if done.contains A then sortAsks f todo done else
    let before := ((L.C.specOf A).flatMap fun q => (q.rhs.takeWhile (!·.eats)).filterMap fun
      | .z c => L.asks c
      | _ => none).filter (!done.contains ·)
    if before.isEmpty then sortAsks f todo (done ++ [A]) else sortAsks f (before ++ A :: todo) done

/-- What restrictions ask for in the instances reached from `A`, each after those it asks for itself. `first` has the
terminals that each nonterminal can start with. -/
def findAsked (first : Tab Nat) (A : Nat) : List Asked :=
  let asked := ((L.reachFrom (2 ^ 16) [A] []).flatMap fun B => (L.C.prodsOf B).flatMap (·.rhs)).filterMap fun
    | .z c => L.asks c
    | _ => none
  (L.sortAsks (2 ^ 16) asked []).filterMap fun B =>
    (L.X.insts.get? B).map fun (nt, mask) => { nt, mask, id := B, first := CG.firstOf first B }

/-! ## What `mark` writes is right -/

/-- The number and the terminals are the ones of the nonterminal, which cannot match nothing. -/
structure Asked.Ok (L : Lexer) (g : Asked) : Prop where
  id : L.X.instId g.nt g.mask = some g.id
  eats : L.X.empties.get? g.id = none
  first : ∀ I j i t, Der L.C I g.id j i t → ∃ a r, I.term j a r ∧ hasBit g.first a = true
  /-- It does not end with a restriction about the value of digits. -/
  shut : L.X.isOpen L.C g.id = false

variable {L : Lexer} {G : Prods}

/-- The nonterminals that are asked for, with their parameters. -/
def names (gs : List Asked) : List (Name × Nat) := gs.map fun g => (g.nt, g.mask)

theorem bitsAt_mem {c : Ch} {a : Nat} {r : Raw} (h : (a, r) ∈ (L.tok c).terms) : hasBit (L.bitsAt c) a = true := by
  have go : ∀ (l : List (Nat × Raw)) (m : Nat),
      (∀ x, m.testBit x = true → (l.foldl (fun m x => m ||| 1 <<< x.1) m).testBit x = true) ∧
      ∀ x ∈ l, (l.foldl (fun m x => m ||| 1 <<< x.1) m).testBit x.1 = true := by
    intro l
    induction l with
    | nil => intro m; exact ⟨fun _ h => h, fun _ h => by cases h⟩
    | cons y l ih =>
      intro m
      obtain ⟨h₁, h₂⟩ := ih (m ||| 1 <<< y.1)
      refine ⟨fun x h => h₁ x (by rw [Nat.testBit_or, h, Bool.true_or]), fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h₁ _ (by rw [Nat.testBit_or, CG.testBit_one_shift]; simp)
      · exact h₂ x hx
  rw [hasBit_eq]
  exact (go _ 0).2 _ h

theorem markOne_spec (ok : L.Ok G) {cs : List Ch} {here : Nat} : ∀ {gs : List Asked} {c c' : Ch},
    (∀ g ∈ gs, g.Ok L) → here = L.bitsAt c → L.markOne cs here gs c = .ok c' → Marks G L.U cs (names gs) c c'
  | [], c, c', _, _, h => by
    simp only [markOne, Res.ok.injEq] at h; subst h; exact .nil
  | g :: gs, c, c', hg, hh, h => by
    have hg₀ := hg g List.mem_cons_self
    have hgs : ∀ g ∈ gs, g.Ok L := fun g h => hg g (List.mem_cons_of_mem _ h)
    -- what the grammar derives is what the engine finds
    have same : ∀ n t, Derives G .codePoints (lexReading L.U (c :: cs)) g.nt g.mask 0 n t ↔
        Der L.C (L.input (c :: cs)) g.id 0 n t := by
      intro n t
      rw [derives_iff ok hg₀.id (.inl hg₀.shut)]
      exact ⟨fun h => h.elim id fun h => (by rw [hg₀.eats] at h; cases h.2), .inl⟩
    unfold markOne at h
    split at h
    · -- it cannot start with this code point
      rename_i hz
      refine .no (fun n t hd => ?_) (markOne_spec ok hgs hh h)
      obtain ⟨a, r, ht, hb⟩ := hg₀.first _ _ _ _ ((same n t).mp hd)
      have ha : hasBit here a = true := by
        rw [hh]
        obtain ⟨e, he, c', hc, hh', rfl⟩ := ht
        cases hc
        exact bitsAt_mem ((tok_terms ok c a _).mpr ⟨rfl, e, he, hh'⟩)
      have hz : g.first &&& here = 0 := Nat.eq_of_beq_eq_true hz
      rw [hasBit_eq] at hb ha
      have := Nat.testBit_and g.first here a
      rw [hz, hb, ha] at this
      simp at this
    · split at h
      · rename_i m hm
        obtain ⟨right, _⟩ := (longest_spec ok hm).1 m rfl
        obtain ⟨t, ht⟩ := right.found
        exact .yes ((same _ t).mpr (right.right.result_sound List.mem_cons_self ht).1) (markOne_spec ok hgs hh h)
      · rename_i hm
        exact .no (fun n t hd => (longest_spec ok hm).2 rfl n t ((same n t).mp hd)) (markOne_spec ok hgs hh h)
      · cases h
      · cases h

/-- `mark` writes on each code point the nonterminals that have an instance there, and no others. -/
theorem mark_spec (ok : L.Ok G) {gs : List Asked} (hg : ∀ g ∈ gs, g.Ok L) : ∀ {cs cs' : List Ch},
    L.mark gs cs = .ok cs' → Marked G L.U (names gs) cs cs'
  | [], cs', h => by
    simp only [mark, Res.ok.injEq] at h; subst h; exact .nil
  | c :: cs, cs', h => by
    unfold mark at h
    split at h
    · rename_i cs₁ h₁
      split at h
      · rename_i c₁ h₂
        simp only [Res.ok.injEq] at h; subst h
        exact .cons (mark_spec ok hg h₁) (markOne_spec ok hg rfl h₂)
      · cases h
      · cases h
    · rename_i h₁
      rw [h] at h₁
      exact absurd rfl (h₁ cs')

/-- Whether `Asked.Ok`, where `first` is a table of what the first `n` nonterminals can start with. -/
def Asked.check (L : Lexer) (first : Tab Nat) (n : Nat) (g : Asked) : Bool :=
  (match L.X.instId g.nt g.mask with
  | some A => Nat.beq A g.id
  | none => false) && (L.X.empties.get? g.id).isNone && Nat.blt g.id n && Nat.beq g.first (CG.firstOf first g.id) && !L.X.isOpen L.C g.id

theorem Asked.Ok.of_check {first : Tab Nat} {n : Nat} (hf : L.C.checkFirsts first n = true) {g : Asked}
    (h : Asked.check L first n g = true) : g.Ok L := by
  simp only [Asked.check, Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩ := h
  refine ⟨?_, h₂, fun I j i t hd => ?_, h₅⟩
  · split at h₁
    · rename_i A hA; rw [hA, Nat.eq_of_beq_eq_true h₁]
    · cases h₁
  · rw [Nat.eq_of_beq_eq_true h₄]; exact hd.first hf (Nat.blt_eq.mp h₃)

end Lexer

/-- There is one way to write the answers on a code point. -/
theorem Marks.unique {G : Prods} {U : Unicode} {cs : List Ch} {gs : List (Name × Nat)} {c c₁ c₂ : Ch}
    (h₁ : Marks G U cs gs c c₁) (h₂ : Marks G U cs gs c c₂) : c₁ = c₂ := by
  induction h₁ with
  | nil => cases h₂; rfl
  | yes h _ ih => cases h₂ with
    | yes _ h₂ => exact ih h₂
    | no hn _ => exact absurd h (hn _ _)
  | no h _ ih => cases h₂ with
    | yes h' _ => exact absurd h' (h _ _)
    | no _ h₂ => exact ih h₂

/-- There is one way to write the answers on a text. -/
theorem Marked.unique {G : Prods} {U : Unicode} {gs : List (Name × Nat)} {cs cs₁ cs₂ : List Ch}
    (h₁ : Marked G U gs cs cs₁) (h₂ : Marked G U gs cs cs₂) : cs₁ = cs₂ := by
  induction h₁ generalizing cs₂ with
  | nil => cases h₂; rfl
  | cons _ hc ih => cases h₂ with
    | cons h₂ hc₂ => rw [← ih h₂] at hc₂ ⊢; rw [hc.unique hc₂]

theorem Marked.length {G : Prods} {U : Unicode} {gs : List (Name × Nat)} {cs cs' : List Ch}
    (h : Marked G U gs cs cs') : cs'.length = cs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

end EcmaParse
