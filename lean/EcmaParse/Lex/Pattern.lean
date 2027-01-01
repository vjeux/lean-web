import EcmaParse.Grammar.Every
import EcmaParse.Lex.Ahead

/-!
# Patterns

Two things in patterns need more than a grammar (§22.2.1, §B.1.2):

* Alternatives are considered in order: that is `Grammar/Ordered.lean` and `Lex/Ahead.lean`.
* `\2` refers to the second group only if the pattern has as many. So what a pattern derives depends on the number
  of groups in the whole of it, and that is a number of its own parse tree: `IsPattern` says so. The parser guesses
  the number from the text, and parses again if the tree it finds has another.
-/

namespace EcmaParse
open Ecma Ecma.Notation

mutual
/-- How many nodes of a tree match one of the alternatives `alts`. -/
def Raw.count (alts : List Name) : Raw → Nat
  | .node alt _ ks => (match alts.any (Nat.beq alt) with | true => 1 | false => 0) + Raw.countAll alts ks
  | _ => 0
/-- `Raw.count` for a list of trees. -/
def Raw.countAll (alts : List Name) : List Raw → Nat
  | [] => 0
  | k :: ks => k.count alts + Raw.countAll alts ks
end

/-- `n`, and one more when `alt` is one of the alternatives. -/
def oneMore (alts : List Name) (alt n : Nat) : Nat := match alts.any (Nat.beq alt) with
  | true => n + 1
  | false => n

/-- `n` and how many nodes of the lists of trees `ks` and `more` match one of the alternatives. -/
def Raw.countLoop (alts : List Name) (n : Nat) (ks : List Raw) (more : List (List Raw)) : Nat :=
  match ks with
  | [] => match more with
    | [] => n
    | ks :: more => Raw.countLoop alts n ks more
  | .absent :: ks => Raw.countLoop alts n ks more
  | .leaf .. :: ks => Raw.countLoop alts n ks more
  | .node alt _ ms :: ks => Raw.countLoop alts (oneMore alts alt n) ms (ks :: more)
termination_by 2 * sizeOf ks + Raw.weight more
decreasing_by all_goals simp only [Raw.weight, List.cons.sizeOf_spec, List.nil.sizeOf_spec, Raw.node.sizeOf_spec]; omega

/-- The same of the lists that are left. -/
def Raw.countMore (alts : List Name) : List (List Raw) → Nat
  | [] => 0
  | ks :: more => Raw.countAll alts ks + Raw.countMore alts more

theorem Raw.countLoop_eq (alts : List Name) (n : Nat) (ks : List Raw) (more : List (List Raw)) :
    Raw.countLoop alts n ks more = n + Raw.countAll alts ks + Raw.countMore alts more := by
  fun_induction Raw.countLoop alts n ks more with
  | case1 n => simp only [Raw.countAll, Raw.countMore, Nat.add_zero]
  | case2 n ks more ih => rw [ih]; simp only [Raw.countAll, Raw.countMore]; omega
  | case3 n more ks ih => rw [ih]; simp only [Raw.countAll, Raw.count]; omega
  | case4 n more _ _ _ ks ih => rw [ih]; simp only [Raw.countAll, Raw.count]; omega
  | case5 n more alt _ ms ks ih => rw [ih]; simp only [oneMore, Raw.countAll, Raw.count, Raw.countMore]; split <;> omega

/-- `Raw.count`, in a loop: a tree can be as deep as its text is long. -/
def Raw.countByLoop (alts : List Name) (r : Raw) : Nat := Raw.countLoop alts 0 [r] []

/-- spec 011 FR17: the loop is the definition. -/
@[csimp] theorem Raw.count_eq : @Raw.count = @Raw.countByLoop := by
  funext alts r
  rw [Raw.countByLoop, Raw.countLoop_eq]; simp only [Raw.countAll, Raw.countMore]; omega

/-- What the lexical grammar takes from elsewhere, for a pattern with `n` groups. -/
def Unicode.with (U : Unicode) (n : Nat) : Unicode := { U with groups := n }

/-- `t` is a parse tree of the pattern `cs` with the parameters `mask`: the grammar derives it when the number of
groups is the one that `t` has, and restrictions ask for the nonterminals `gs`. The alternatives `groups` are the
capturing groups. -/
def IsPattern (G : Prods) (U : Unicode) (groups : List Name) (gs : List (Name × Nat)) (mask : Nat) (cs : List Ch)
    (t : Raw) : Prop :=
  ∃ cs', Marked G (U.with (t.count groups)) gs cs cs' ∧
    Derives G .codePoints (lexReading (U.with (t.count groups)) cs') n%"Pattern" mask 0 cs'.length t

/-- The parser of patterns. -/
structure PatternParser where
  lexer : Lexer
  /-- For each set of parameters of |Pattern|, the nonterminals that restrictions ask for. -/
  asked : List (Nat × List Lexer.Asked)
  /-- The alternatives that are a capturing group. -/
  groups : List Name

namespace PatternParser

/-- How many `(` there are in a text; a pattern has no more groups. -/
def parens : List Ch → Nat
  | [] => 0
  | c :: cs => (match Nat.beq c.cp 0x28 with | true => 1 | false => 0) + parens cs

/-- `n` and how many `(` there are. -/
def parensFrom (n : Nat) : List Ch → Nat
  | [] => n
  | c :: cs => parensFrom (n + match Nat.beq c.cp 0x28 with | true => 1 | false => 0) cs

/-- `parens`, in a loop. -/
def parensByLoop (cs : List Ch) : Nat := parensFrom 0 cs

theorem parensFrom_eq : ∀ (cs : List Ch) (n : Nat), parensFrom n cs = n + parens cs
  | [], _ => rfl
  | c :: cs, n => by rw [parensFrom, parensFrom_eq cs, parens, Nat.add_assoc]

/-- spec 011 FR17: the loop is the definition. -/
@[csimp] theorem parens_eq : @parens = @parensByLoop := by
  funext cs
  rw [parensByLoop, parensFrom_eq, Nat.zero_add]

variable (P : PatternParser)

/-- The lexer for patterns with `n` groups. -/
def lexerWith (n : Nat) : Lexer := { P.lexer with U := P.lexer.U.with n }

/-- What the grammar derives when there are `n` groups. -/
def attempt (gs : List Lexer.Asked) (mask : Nat) (cs : List Ch) (n : Nat) : Res (Option Raw) :=
  match (P.lexerWith n).mark gs cs with
  | .ok cs => ((P.lexerWith n).whole n%"Pattern" mask cs).getD .limit
  | .ambiguous => .ambiguous
  | .limit => .limit

/-- The tree that has as many groups as it was found for, with a number from `n` down to 0, or that there is none. -/
def search (gs : List Lexer.Asked) (mask : Nat) (cs : List Ch) : Nat → Res (Option Raw)
  | 0 => match P.attempt gs mask cs 0 with
    | .ok (some t) => match Nat.beq (t.count P.groups) 0 with
      | true => .ok (some t)
      | false => .ok none
    | r => r
  | n + 1 => match P.attempt gs mask cs (n + 1) with
    | .ok (some t) => match Nat.beq (t.count P.groups) (n + 1) with
      | true => .ok (some t)
      | false => search gs mask cs n
    | .ok none => search gs mask cs n
    | r => r

/-- Whether a name follows a `(?`: `(?<a>`, but not `(?<=` or `(?<!`. -/
def isNamed : List Ch → Bool
  | e :: f :: _ => Nat.beq e.cp 0x3C && !Nat.beq f.cp 0x3D && !Nat.beq f.cp 0x21
  | _ => false

/-- How many groups a pattern seems to have, by its text alone. `parse` starts with this number and does not rely on
it. `inClass`: a `[` is open. -/
def guess (inClass : Bool) : List Ch → Nat
  | [] => 0
  | [_] => 0
  | c :: d :: cs =>
    if Nat.beq c.cp 0x5C then guess inClass cs
    else if inClass then guess (!Nat.beq c.cp 0x5D) (d :: cs)
    else if Nat.beq c.cp 0x5B then guess true (d :: cs)
    else
      -- `(` begins a group, and `(?` only one with a name
      (if Nat.beq c.cp 0x28 && (!Nat.beq d.cp 0x3F || isNamed cs) then 1 else 0) + guess false (d :: cs)

/-- `n` and how many groups there seem to be. -/
def guessFrom (n : Nat) (inClass : Bool) : List Ch → Nat
  | [] => n
  | [_] => n
  | c :: d :: cs =>
    if Nat.beq c.cp 0x5C then guessFrom n inClass cs
    else if inClass then guessFrom n (!Nat.beq c.cp 0x5D) (d :: cs)
    else if Nat.beq c.cp 0x5B then guessFrom n true (d :: cs)
    else guessFrom (n + if Nat.beq c.cp 0x28 && (!Nat.beq d.cp 0x3F || isNamed cs) then 1 else 0) false (d :: cs)

/-- `guess`, in a loop. -/
def guessByLoop (inClass : Bool) (cs : List Ch) : Nat := guessFrom 0 inClass cs

theorem guessFrom_eq (n : Nat) (inClass : Bool) (cs : List Ch) : guessFrom n inClass cs = n + guess inClass cs := by
  fun_induction guessFrom n inClass cs with
  | case1 | case2 => rfl
  | case3 n b c d cs h ih => rw [ih, guess, ite_eq_left h]
  | case4 n c d cs h ih => rw [ih, guess, ite_eq_right h, ite_eq_left rfl]
  | case5 n b c d cs h hb hc ih => rw [ih, guess, ite_eq_right h, ite_eq_right hb, ite_eq_left hc]
  | case6 n b c d cs h hb hc ih => rw [ih, guess, ite_eq_right h, ite_eq_right hb, ite_eq_right hc, Nat.add_assoc]

/-- spec 011 FR17: the loop is the definition. -/
@[csimp] theorem guess_eq : @guess = @guessByLoop := by
  funext inClass cs
  rw [guessByLoop, guessFrom_eq, Nat.zero_add]

/-- The parse tree of a pattern, or that there is none. A tree that does not have the number of groups it was found for is
not one; then every number that there can be is tried. The outer `none` when the compiled grammar has no such parameters. -/
def parse (mask : Nat) (cs : List Ch) : Option (Res (Option Raw)) :=
  match P.asked.find? fun x => Nat.beq x.1 mask with
  | none => none
  | some (_, gs) =>
    some <| match P.attempt gs mask cs (guess false cs) with
    | .ok (some t) =>
      match Nat.beq (t.count P.groups) (guess false cs) with
      | true => .ok (some t)
      | false => P.search gs mask cs (parens cs)
    | .ok none => P.search gs mask cs (parens cs)
    | r => r

/-- Whether an alternative is a capturing group: “the |Atom| :: `(` |GroupSpecifier|? |Disjunction| `)`”
(§22.2.1.2), and |ExtendedAtom|'s that is the same (§B.1.2). A restriction can be in front of it. -/
def isGroup (a : Alternative) : Bool :=
  match a.symbols.filter Symbol.hasChild with
  | [.terminal l, .opt (.nonterminal s _), .nonterminal d _, .terminal r] =>
    decide (l = [0x28]) && Nat.beq s n%"GroupSpecifier" && Nat.beq d n%"Disjunction" && decide (r = [0x29])
  | _ => false

/-- The alternatives of a grammar that are capturing groups. -/
def groupsOf (G : Prods) : List Name :=
  (G.toList.flatMap fun (_, p) => (p.alternatives.filter isGroup).map (·.id)).eraseDups

/-- Whether every capturing group starts with a `(`. -/
def checkGroups (G : Prods) (groups : List Name) : Bool :=
  !groups.any (Nat.beq 0) && every (fun _ p => p.alternatives.all fun a =>
    !groups.any (Nat.beq a.id) || a.symbols.any fun
      | .terminal t => decide (t = [0x28])
      | _ => false) G

theorem checkGroups_spec {G : Prods} {groups : List Name} (h : checkGroups G groups = true) :
    groups.any (Nat.beq 0) = false ∧
    ∀ nt p, G.find? nt = some p → ∀ a ∈ p.alternatives, groups.any (Nat.beq a.id) = true →
      .terminal [0x28] ∈ a.symbols := by
  simp only [checkGroups, Bool.and_eq_true, Bool.not_eq_true'] at h
  refine ⟨h.1, fun nt p hp a ha hg => ?_⟩
  have := List.all_eq_true.mp (every_find? h.2 hp) a ha
  rw [hg] at this
  simp only [Bool.not_true, Bool.false_or, List.any_eq_true] at this
  obtain ⟨s, hs, ht⟩ := this
  split at ht
  · rw [of_decide_eq_true ht] at hs; exact hs
  · cases ht

/-! ## The parser is right -/

/-- What the parser relies on. -/
structure Ok (G : Prods) (P : PatternParser) : Prop where
  lexer : P.lexer.Ok G
  asked : ∀ x ∈ P.asked, ∀ g ∈ x.2, g.Ok P.lexer
  /-- Everything that restrictions ask for has an answer, and has it before they ask. -/
  inOrder : ∀ x ∈ P.asked, ∃ A reach, P.lexer.X.instId n%"Pattern" x.1 = some A ∧
    P.lexer.asksInOrder reach x.2 A = true
  /-- Every capturing group starts with a `(`, and is no run of code points. -/
  groups : checkGroups G P.groups = true

/-- The number of the engine's nonterminals. -/
def size (L : Lexer) : Nat := L.X.size + L.X.texts.length

/-- Whether the parser has what it relies on, but for its lexer. `first` has the terminals that each nonterminal can
start with, and `reach` the instances reached from |Pattern|, for each entry of `asked`. -/
def check (G : Prods) (P : PatternParser) (first : Tab Nat) (reach : List Nat) : Bool :=
  P.lexer.C.checkFirsts first (size P.lexer) &&
  P.asked.all (fun x => x.2.all (Lexer.Asked.check P.lexer first (size P.lexer))) &&
  go P.asked reach && checkGroups G P.groups
where
  /-- Whether `Ok.inOrder`. -/
  go : List (Nat × List Lexer.Asked) → List Nat → Bool
    | [], _ => true
    | x :: xs, r :: rs => (match P.lexer.X.instId n%"Pattern" x.1 with
      | some A => P.lexer.asksInOrder r x.2 A
      | none => false) && go xs rs
    | _, _ => false

theorem check_go {P : PatternParser} : ∀ {xs : List (Nat × List Lexer.Asked)} {rs : List Nat}, check.go P xs rs = true →
    ∀ x ∈ xs, ∃ A reach, P.lexer.X.instId n%"Pattern" x.1 = some A ∧ P.lexer.asksInOrder reach x.2 A = true
  | [], _, _, x, hx => by cases hx
  | y :: xs, [], h, x, hx => by cases h
  | y :: xs, r :: rs, h, x, hx => by
    simp only [check.go, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · have := h.1
      split at this
      · exact ⟨_, r, ‹_›, this⟩
      · cases this
    · exact check_go h.2 x hx

theorem Ok.of_check {P : PatternParser} {G : Prods} {first : Tab Nat} {reach : List Nat} (lexer : P.lexer.Ok G)
    (h : check G P first reach = true) : P.Ok G := by
  simp only [check, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨hf, ha⟩, ho⟩, hg⟩ := h
  exact ⟨lexer, fun x hx g hg => .of_check hf (ha x hx g hg), check_go ho, hg⟩

/-- For each of the parameters `masks` of |Pattern|, what restrictions ask for, and the instances reached. `first` has
the terminals that each nonterminal can start with. What this finds is checked. -/
def findAsked (L : Lexer) (first : Tab Nat) (masks : List Nat) : List (Nat × List Lexer.Asked) × List Nat :=
  (masks.filterMap fun m => (L.X.instId n%"Pattern" m).map fun A =>
    ((m, L.findAsked first A), (L.reachFrom (2 ^ 16) [A] []).foldl (fun s B => s ||| 1 <<< B) 0)).unzip

variable {P : PatternParser} {G : Prods}

/-- The number of groups does not matter to which elements a code point is. -/
theorem holds_with (U : Unicode) (n c : Nat) (e : Elem) : e.holds (U.with n) c = e.holds U c := by
  cases e with
  | cls d => cases d <;> rfl
  | _ => rfl

theorem asciiOf_with (U : Unicode) (n : Nat) (chars : Tab (List (Nat × Elem))) (classes : List (Nat × Elem)) :
    Lexer.asciiOf (U.with n) chars classes = Lexer.asciiOf U chars classes := by
  have h : ∀ (es : List (Nat × Elem)) c, Lexer.classIds (U.with n) c es = Lexer.classIds U c es := by
    intro es c
    induction es with
    | nil => rfl
    | cons x es ih => simp only [Lexer.classIds, holds_with, ih]
  simp only [Lexer.asciiOf]
  congr 1
  exact List.map_congr_left fun c _ => by simp only [Lexer.idsAt, h]

theorem Ok.lexerWith (ok : P.Ok G) (n : Nat) : (P.lexerWith n).Ok G :=
  ⟨ok.lexer.compiled, by
    have := ok.lexer.tables
    have ha : P.lexer.ascii = Lexer.asciiOf P.lexer.U P.lexer.chars P.lexer.classes := by rw [this]; rfl
    have hc : P.lexer.chars = .file Elem.char? (number 0 P.lexer.X.elems) := by rw [this]; rfl
    have hs : P.lexer.classes = (number 0 P.lexer.X.elems).filter fun e => (Elem.char? e).isNone := by
      rw [this]; rfl
    simp only [PatternParser.lexerWith, Lexer.ofTables, asciiOf_with, ← hc, ← hs, ← ha], ok.lexer.fits, ok.lexer.digits⟩

theorem attempt_spec (ok : P.Ok G) {gs : List Lexer.Asked} (hg : ∀ g ∈ gs, g.Ok P.lexer) {mask n : Nat}
    {cs : List Ch} {r : Option Raw} (h : P.attempt gs mask cs n = .ok r) :
    ∃ cs', Marked G (P.lexer.U.with n) (Lexer.names gs) cs cs' ∧ ∀ t, r = some t ↔
      Derives G .codePoints (lexReading (P.lexer.U.with n) cs') n%"Pattern" mask 0 cs'.length t := by
  unfold attempt at h
  split at h
  · rename_i cs' hm
    refine ⟨cs', Lexer.mark_spec (ok.lexerWith n) (fun g h => ⟨(hg g h).id, (hg g h).eats, (hg g h).first, (hg g h).shut⟩) hm, ?_⟩
    intro t
    cases hw : (P.lexerWith n).whole n%"Pattern" mask cs' with
    | none => rw [hw] at h; cases h
    | some r' =>
      rw [hw] at h
      simp only [Option.getD_some] at h; subst h
      exact Lexer.whole_spec (ok.lexerWith n) hw t
  · cases h
  · cases h

/-! ## A pattern has no more groups than `(` -/

theorem parens_append : ∀ as bs : List Ch, parens (as ++ bs) = parens as + parens bs
  | [], bs => by simp [parens]
  | a :: as, bs => by simp only [List.cons_append, parens, parens_append as bs]; omega

theorem parens_take_succ {cs : List Ch} {j : Nat} {c : Ch} (h : cs[j]? = some c) :
    parens (cs.take (j + 1)) =
      parens (cs.take j) + (match Nat.beq c.cp 0x28 with | true => 1 | false => 0) := by
  rw [List.take_add_one, parens_append, h]; simp [parens]

/-- How many of the parts are a `(`. -/
def openers : List Part → Nat
  | [] => 0
  | .elem (.char c) :: ps => (match Nat.beq c 0x28 with | true => 1 | false => 0) + openers ps
  | _ :: ps => openers ps

theorem openers_cons (p : Part) (ps : List Part) : openers ps ≤ openers (p :: ps) := by
  cases p with
  | elem e => cases e <;> simp only [openers] <;> omega
  | _ => simp only [openers]; omega

theorem openers_mem : ∀ {ps : List Part}, .elem (.char 0x28) ∈ ps → 1 ≤ openers ps
  | p :: ps, h => by
    rcases List.mem_cons.mp h with rfl | h
    · simp [openers]
    · exact Nat.le_trans (openers_mem h) (openers_cons p ps)

/-- A group's alternative has a `(` among its parts. -/
theorem opener {p : Production} {mask : Nat} {a : Alternative} {qs : List Part}
    (h : readAlternative G .codePoints p mask a = some qs) (ha : .terminal [0x28] ∈ a.symbols) :
    1 ≤ openers qs := by
  simp only [readAlternative] at h
  split at h
  · obtain ⟨rs, hr, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [readSymbols] at hr
    obtain ⟨rss, hs, rfl⟩ := Option.map_eq_some_iff.mp hr
    obtain ⟨r, hm, hr'⟩ := (allSome_some hs).1 _ ha
    simp only [readSymbol, Option.some.injEq] at hr'; subst hr'
    refine openers_mem (List.mem_map.mpr ⟨.elem (.char 0x28), List.mem_flatten.mpr ⟨_, hm, by simp⟩, ?_⟩)
    rfl
  · cases h

theorem countAll_append (alts : List Name) : ∀ as bs : List Raw,
    Raw.countAll alts (as ++ bs) = Raw.countAll alts as + Raw.countAll alts bs
  | [], bs => by simp [Raw.countAll]
  | a :: as, bs => by simp only [List.cons_append, Raw.countAll, countAll_append alts as bs]; omega

theorem countAll_reverse (alts : List Name) : ∀ ks : List Raw,
    Raw.countAll alts ks.reverse = Raw.countAll alts ks
  | [] => rfl
  | k :: ks => by
    simp only [List.reverse_cons, countAll_append, countAll_reverse alts ks, Raw.countAll]; omega

theorem readsText_count {U : Unicode} {cs : List Ch} (alts : List Name) : ∀ {text : List Nat} {j : Nat}
    {rs : List Raw}, ReadsText (lexReading U cs) text j rs →
      Raw.countAll alts rs = 0 ∧ parens (cs.take j) ≤ parens (cs.take (j + text.length))
  | [], j, rs, h => by cases h; exact ⟨rfl, Nat.le_refl _⟩
  | c :: text, j, rs, ⟨r, rs', ⟨c', hc, _, hr⟩, h, e⟩ => by
    subst e hr
    obtain ⟨h₁, h₂⟩ := readsText_count alts h
    have := parens_take_succ hc
    refine ⟨by simp only [Raw.countAll, Raw.count, h₁], ?_⟩
    rw [show j + (c :: text).length = j + 1 + text.length by simp; omega]; omega

theorem parts_count {U : Unicode} {cs : List Ch} {alts : List Name} (h₀ : alts.any (Nat.beq 0) = false)
    (ha : ∀ nt p, G.find? nt = some p → ∀ a ∈ p.alternatives, alts.any (Nat.beq a.id) = true →
      .terminal [0x28] ∈ a.symbols) {env : Name → Bool} {ps : List Part} {j i : Nat} {ks ks' : List Raw}
    (h : Parts G .codePoints (lexReading U cs) env ps j i ks ks') :
    Raw.countAll alts ks' + openers ps + parens (cs.take j) ≤ Raw.countAll alts ks + parens (cs.take i) := by
  induction h with
  | nil => simp [openers]
  | @elem env e ps j i r ks ks' hr _ ih =>
    obtain ⟨c, hc, he, rfl⟩ := hr
    have step := parens_take_succ hc
    have here : openers (.elem e :: ps) ≤ openers ps + (match Nat.beq c.cp 0x28 with | true => 1 | false => 0) := by
      cases e with
      | char d =>
        simp only [Elem.holds, Nat.beq_eq] at he
        subst he; simp only [openers]; omega
      | _ => simp only [openers]; omega
    simp only [Raw.countAll, Raw.count] at ih
    omega
  | text ht _ ih =>
    obtain ⟨h₁, h₂⟩ := readsText_count alts ht
    simp only [Raw.countAll, textTree, Raw.count, h₀, h₁] at ih
    simp only [openers]; omega
  | @inst env nt args p a qs ps j m i ks ks₁ ks' hG hm hR _ _ ih₁ ih₂ =>
    simp only [Raw.countAll, Raw.count, countAll_reverse] at ih₁ ih₂
    simp only [openers]
    cases hb : alts.any (Nat.beq a.id) with
    | true =>
      rw [hb] at ih₂
      have := opener hR (ha nt p hG a hm hb)
      simp only at ih₂; omega
    | false => rw [hb] at ih₂; simp only at ih₂; omega
  | check _ _ ih => simpa only [openers] using ih
  | absent _ ih => simpa only [openers, Raw.countAll, Raw.count, Nat.zero_add] using ih
  | @present env p ps j i ks ks' _ ih =>
    have := openers_cons p ps
    simp only [openers]; omega

theorem derives_count {U : Unicode} {cs : List Ch} {alts : List Name} (h₀ : alts.any (Nat.beq 0) = false)
    (ha : ∀ nt p, G.find? nt = some p → ∀ a ∈ p.alternatives, alts.any (Nat.beq a.id) = true →
      .terminal [0x28] ∈ a.symbols) {nt : Name} {mask i : Nat} {t : Raw}
    (h : Derives G .codePoints (lexReading U cs) nt mask 0 i t) : t.count alts ≤ parens (cs.take i) := by
  obtain ⟨p, a, qs, ks, hG, hm, hR, hP, rfl⟩ := h
  have := parts_count h₀ ha hP
  simp only [Raw.count, countAll_reverse, Raw.countAll] at this ⊢
  cases hb : alts.any (Nat.beq a.id) with
  | true => have := opener hR (ha nt p hG a hm hb); simp only; omega
  | false => simp only; omega

theorem Marks.cp {U : Unicode} {cs : List Ch} {gs : List (Name × Nat)} {c c' : Ch} (h : Marks G U cs gs c c') :
    c'.cp = c.cp := by
  induction h with
  | nil => rfl
  | yes _ _ ih => exact ih
  | no _ _ ih => exact ih

theorem Marked.parens {U : Unicode} {gs : List (Name × Nat)} {cs cs' : List Ch} (h : Marked G U gs cs cs') :
    parens cs' = PatternParser.parens cs := by
  induction h with
  | nil => rfl
  | cons _ hc ih => simp only [PatternParser.parens, ih, Marks.cp hc]

/-! ## The answers -/

/-- What `search` finds has as many groups as it was found for, and when it finds nothing there is no such tree. -/
theorem search_spec {gs : List Lexer.Asked} {mask : Nat} {cs : List Ch} : ∀ {n : Nat} {r : Option Raw},
    P.search gs mask cs n = .ok r →
      (∀ t, r = some t → P.attempt gs mask cs (t.count P.groups) = .ok (some t)) ∧
      (r = none → ∀ k ≤ n, ∃ r', P.attempt gs mask cs k = .ok r' ∧ ∀ t, r' = some t → t.count P.groups ≠ k) := by
  intro n
  induction n with
  | zero =>
    intro r h
    unfold search at h
    split at h
    · rename_i t ht
      split at h
      · rename_i hb
        cases h
        have hb := Nat.eq_of_beq_eq_true hb
        exact ⟨fun t' e => (by cases e; rw [hb]; exact ht), nofun⟩
      · rename_i hb
        cases h
        refine ⟨nofun, fun _ k hk => ⟨some t, by rw [Nat.le_zero.mp hk]; exact ht, fun t' e hc => ?_⟩⟩
        cases e
        rw [hc, Nat.le_zero.mp hk] at hb; cases hb
    · rename_i hn
      cases r with
      | some t => exact absurd h (hn t)
      | none => exact ⟨nofun, fun _ k hk => ⟨none, by rw [Nat.le_zero.mp hk]; exact h, nofun⟩⟩
  | succ n ih =>
    intro r h
    unfold search at h
    -- the numbers below, and this one
    have go : P.search gs mask cs n = .ok r → (∃ r', P.attempt gs mask cs (n + 1) = .ok r' ∧ ∀ t, r' = some t → t.count P.groups ≠ n + 1) →
        (∀ t, r = some t → P.attempt gs mask cs (t.count P.groups) = .ok (some t)) ∧
        (r = none → ∀ k ≤ n + 1, ∃ r', P.attempt gs mask cs k = .ok r' ∧ ∀ t, r' = some t → t.count P.groups ≠ k) := by
      intro h here
      obtain ⟨h₁, h₂⟩ := ih h
      refine ⟨h₁, fun e k hk => ?_⟩
      by_cases hk' : k = n + 1
      · subst hk'; exact here
      · exact h₂ e k (by omega)
    split at h
    · rename_i t ht
      split at h
      · rename_i hb
        cases h
        have hb := Nat.eq_of_beq_eq_true hb
        exact ⟨fun t' e => (by cases e; rw [hb]; exact ht), nofun⟩
      · rename_i hb
        refine go h ⟨some t, ht, fun t' e hc => ?_⟩
        cases e; rw [hc, Nat.beq_refl] at hb; cases hb
    · rename_i ht; exact go h ⟨none, ht, nofun⟩
    · rename_i h₁ h₂
      cases r with
      | some t => exact absurd h (h₁ t)
      | none => exact absurd h h₂

/-- The nonterminals that restrictions ask for in a pattern with the parameters `mask`. -/
def askedFor (P : PatternParser) (mask : Nat) : List (Name × Nat) :=
  match P.asked.find? fun x => Nat.beq x.1 mask with
  | some (_, gs) => Lexer.names gs
  | none => []

theorem askedFor_eq {mask m : Nat} {gs : List Lexer.Asked}
    (h : (P.asked.find? fun x => Nat.beq x.1 mask) = some (m, gs)) : P.askedFor mask = Lexer.names gs := by
  simp only [askedFor, h]

/-- spec 015 FR9: what the parser returns is a parse tree of the pattern, and the only one with that number of groups. -/
theorem sound (ok : P.Ok G) {mask : Nat} {cs : List Ch} {t : Raw} (h : P.parse mask cs = some (.ok (some t))) :
    IsPattern G P.lexer.U P.groups (P.askedFor mask) mask cs t ∧
      ∀ t', IsPattern G P.lexer.U P.groups (P.askedFor mask) mask cs t' →
        t'.count P.groups = t.count P.groups → t' = t := by
  have right : ∀ {gs}, (∀ g ∈ gs, g.Ok P.lexer) → P.attempt gs mask cs (t.count P.groups) = .ok (some t) →
      IsPattern G P.lexer.U P.groups (Lexer.names gs) mask cs t ∧
        ∀ t', IsPattern G P.lexer.U P.groups (Lexer.names gs) mask cs t' →
          t'.count P.groups = t.count P.groups → t' = t := by
    intro gs hg ha
    obtain ⟨cs', hm, hd⟩ := attempt_spec ok hg ha
    refine ⟨⟨cs', hm, (hd t).mp rfl⟩, fun t' ⟨cs'', hm', hd'⟩ e => ?_⟩
    rw [e] at hm' hd'
    obtain rfl := hm.unique hm'
    have := (hd t').mpr hd'
    exact (Option.some.inj this).symm
  unfold parse at h
  split at h
  · cases h
  · rename_i m gs hf
    rw [askedFor_eq hf]
    have hg := ok.asked _ (List.mem_of_find?_eq_some hf)
    simp only at hg
    simp only [Option.some.injEq] at h
    split at h
    · rename_i t₀ h₀
      split at h
      · rename_i hz
        simp only [Res.ok.injEq, Option.some.injEq] at h; subst h
        exact right hg (by rw [Nat.eq_of_beq_eq_true hz]; exact h₀)
      · exact right hg ((search_spec h).1 t rfl)
    · exact right hg ((search_spec h).1 t rfl)
    · rename_i hn _; exact absurd h (hn t)

/-- spec 015 FR9: when the parser refuses a pattern, it has no parse tree. -/
theorem refuses (ok : P.Ok G) {mask : Nat} {cs : List Ch}
    (h : P.parse mask cs = some (.ok none)) (t : Raw) :
    ¬ IsPattern G P.lexer.U P.groups (P.askedFor mask) mask cs t := by
  unfold parse at h
  split at h
  · cases h
  · rename_i m gs hf
    rw [askedFor_eq hf]
    have hg := ok.asked _ (List.mem_of_find?_eq_some hf)
    simp only at hg
    -- no number of groups that there can be gives a tree with as many
    have none_ : P.search gs mask cs (parens cs) = .ok none →
        ¬ IsPattern G P.lexer.U P.groups (Lexer.names gs) mask cs t := by
      rintro hs ⟨cs', hm, hd⟩
      have few := derives_count (checkGroups_spec ok.groups).1 (checkGroups_spec ok.groups).2 hd
      rw [List.take_length, Marked.parens hm] at few
      obtain ⟨r, hr, hc⟩ := (search_spec hs).2 rfl _ few
      obtain ⟨cs'', hm', hd'⟩ := attempt_spec ok hg hr
      obtain rfl := hm.unique hm'
      exact hc t ((hd' t).mpr hd) rfl
    simp only [Option.some.injEq] at h
    split at h
    · split at h
      · cases h
      · exact none_ h
    · exact none_ h
    · rename_i hn; exact absurd h hn

/-! ## There is always an answer, but for an ambiguous pattern -/

theorem _root_.EcmaParse.Lexer.markOne_ends {L : Lexer} (ok : L.Ok G) {cs : List Ch} {here : Nat} (hl : cs.length + 1 < 2 ^ 63) :
    ∀ (gs : List Lexer.Asked) (c : Ch), L.markOne cs here gs c ≠ .limit
  | [], _ => nofun
  | g :: gs, c => by
    unfold Lexer.markOne
    split
    · exact markOne_ends ok hl gs c
    · split
      · exact markOne_ends ok hl gs _
      · exact markOne_ends ok hl gs c
      · exact nofun
      · rename_i h; exact absurd h (Lexer.longest_ends ok hl)

theorem _root_.EcmaParse.Lexer.mark_ends {L : Lexer} (ok : L.Ok G) {gs : List Lexer.Asked} (hg : ∀ g ∈ gs, g.Ok L) : ∀ cs : List Ch,
    cs.length < 2 ^ 63 → L.mark gs cs ≠ .limit
  | [], _ => nofun
  | c :: cs, hl => by
    simp only [List.length_cons] at hl
    unfold Lexer.mark
    split
    · rename_i cs' h
      have := (Lexer.mark_spec ok hg h).length
      split
      · exact nofun
      · exact nofun
      · rename_i h; exact absurd h (Lexer.markOne_ends ok (by omega) gs c)
    · rename_i h; exact mark_ends ok hg cs (by omega)

theorem attempt_ends (ok : P.Ok G) {gs : List Lexer.Asked} (hg : ∀ g ∈ gs, g.Ok P.lexer) {mask n : Nat}
    (hi : P.lexer.X.instId n%"Pattern" mask ≠ none) {cs : List Ch} (hl : cs.length < 2 ^ 63) : P.attempt gs mask cs n ≠ .limit := by
  have hg : ∀ g ∈ gs, g.Ok (P.lexerWith n) := fun g h => ⟨(hg g h).id, (hg g h).eats, (hg g h).first, (hg g h).shut⟩
  unfold attempt
  split
  · rename_i cs' hm
    have same := (Lexer.mark_spec (ok.lexerWith n) hg hm).length
    cases hw : (P.lexerWith n).whole n%"Pattern" mask cs' with
    | none =>
      unfold Lexer.whole at hw
      split at hw
      · rename_i h; exact absurd h hi
      · cases hw
    | some r =>
      intro h
      simp only [Option.getD_some] at h; subst h
      exact Lexer.whole_ends (ok.lexerWith n) (by omega) hw
  · exact nofun
  · rename_i h; exact absurd h (Lexer.mark_ends (ok.lexerWith n) hg cs hl)

theorem search_ends (ok : P.Ok G) {gs : List Lexer.Asked} (hg : ∀ g ∈ gs, g.Ok P.lexer) {mask : Nat}
    (hi : P.lexer.X.instId n%"Pattern" mask ≠ none) {cs : List Ch} (hl : cs.length < 2 ^ 63) : ∀ n : Nat, P.search gs mask cs n ≠ .limit := by
  intro n
  induction n with
  | zero =>
    unfold search
    split
    · split <;> exact nofun
    · exact attempt_ends ok hg hi hl
  | succ n ih =>
    unfold search
    split
    · split
      · exact nofun
      · exact ih
    · exact ih
    · exact attempt_ends ok hg hi hl

/-- spec 015 FR9, FR17: patterns of less than 2 ^ 63 code points end at no limit. -/
theorem no_limit (ok : P.Ok G) {mask : Nat} {cs : List Ch} (hl : cs.length < 2 ^ 63) : P.parse mask cs ≠ some .limit := by
  unfold parse
  split
  · exact nofun
  · rename_i m gs hf
    have mem := List.mem_of_find?_eq_some hf
    have hg := ok.asked _ mem
    obtain ⟨A, _, hA, _⟩ := ok.inOrder _ mem
    have hm : m = mask := Nat.eq_of_beq_eq_true (List.find?_some (p := fun x : Nat × List Lexer.Asked => Nat.beq x.1 mask) hf)
    simp only [hm] at hg hA
    have hi : P.lexer.X.instId n%"Pattern" mask ≠ none := by rw [hA]; exact nofun
    simp only [ne_eq, Option.some.injEq]
    split
    · split
      · exact nofun
      · exact search_ends ok hg hi hl _
    · exact search_ends ok hg hi hl _
    · exact attempt_ends ok hg hi hl

end PatternParser
end EcmaParse
