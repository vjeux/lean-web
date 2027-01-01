import EcmaParse.Syntax.Next

/-!
# The parser is right

`Parse.sound`: a tree that the parser returns is the parse of the source, and the only one.
`Parse.refuses`: when it reports a syntax error there is none. (`Parse.complete`, in `Ends.lean`: when
the source has a parse, the parser returns it, or stops with `ambiguous`.) No assumption about the grammar
is made beyond what `Parser.Ok` checks of the compiled tables.
-/

namespace EcmaParse
open Ecma Ecma.Notation

namespace Parser
variable {G : Prods} {P : Parser} {nt g₀ : Name} {mask A : Nat} {src : List Ch}

/-- The input of the engine for the tokens `ts` of `src`, whose first input element has the goal symbol
`g₀` in restrictions. -/
abbrev inputOf (G : Prods) (P : Parser) (g₀ : Name) (src : List Ch) (ts : List Token) : Input :=
  P.X.input (tokenReading G P.L.U g₀ src ts)

/-- The parse so far is right after the tokens `ts`. -/
structure Right (G : Prods) (P : Parser) (g₀ : Name) (A : Nat) (src : List Ch) (ts : List Token)
    (w : Work) : Prop where
  toks : w.ts = ts.reverse
  st : w.st.Right P.C (inputOf G P g₀ src ts) [A]
  i : w.st.i = ts.length
  rest : w.rest = restAt src ts ts.length
  ahead : Ahead G P P.divTokens (if Nat.beq ts.length 0 then g₀ else n%"InputElementDiv") w.rest w.ahead

/-- The goal symbol of the first input element of a parse for `nt`, in restrictions. -/
abbrev start (nt : Name) : Name := firstGoal nt 0 n%"InputElementDiv"

theorem start_eq (nt : Name) (j : Nat) :
    (if Nat.beq j 0 then start nt else n%"InputElementDiv") = firstGoal nt j n%"InputElementDiv" := by
  cases j <;> rfl

theorem Ok.engine (ok : P.Ok G) : P.C.Ok := ok.compiled.ok

theorem Ok.fields (ok : P.Ok G) : P.words = .file Elem.word? (number 0 P.X.elems) ∧
    P.semis = semiElems (number 0 P.X.elems) ∧
    tokElems P.L (number 0 P.X.elems) = some P.toks ∧
    P.regExp = elemsOf n%"RegularExpressionLiteral" (number 0 P.X.elems) ∧
    P.tail = elemsOf n%"TemplateMiddle" (number 0 P.X.elems) ++
      elemsOf n%"TemplateTail" (number 0 P.X.elems) := by
  have h := ok.tables
  simp only [ofTables] at h
  split at h
  · rename_i ids toks _ htoks
    have h₁ := congrArg (Option.map Parser.words) h
    have h₂ := congrArg (Option.map Parser.semis) h
    have h₃ := congrArg (Option.map Parser.toks) h
    have h₄ := congrArg (Option.map Parser.regExp) h
    have h₅ := congrArg (Option.map Parser.tail) h
    simp only [Option.map_some, Option.some.injEq] at h₁ h₂ h₃ h₄ h₅
    exact ⟨h₁.symm, h₂.symm, by rw [htoks, h₃], h₄.symm, h₅.symm⟩
  · cases h

/-- The keys of texts are indices that the tables hold. -/
theorem word_fits : ∀ a ∈ number 0 P.X.elems, ∀ n, Elem.word? a = some n → Tab.fits n = true := by
  intro a _ n h
  obtain ⟨_, e⟩ := a
  cases e <;> cases h
  simp only [Tab.fits, Nat.blt_eq]
  exact Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)

theorem mem_elems {X : Tables} {a : Nat} {e : Elem} :
    (a, e) ∈ number 0 X.elems ↔ X.elems[a]? = some e := by
  rw [mem_number]
  constructor
  · rintro ⟨k, rfl, h⟩; simpa using h
  · intro h; exact ⟨a, by omega, h⟩

theorem mem_elemsOf {nt : Name} {a : Nat} : a ∈ elemsOf nt (number 0 P.X.elems) ↔
    P.X.elems[a]? = some (.token nt []) := by
  simp only [elemsOf, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨b, e⟩, ⟨h₁, h₂⟩, rfl⟩
    simp only at h₂; subst h₂; exact mem_elems.mp h₁
  · intro h; exact ⟨(a, _), ⟨mem_elems.mpr h, rfl⟩, rfl⟩

theorem mem_semiElems {a : Nat} {s : Semi} : ∀ {es : List (Nat × Elem)},
    (a, s) ∈ semiElems es ↔ (a, .semi s) ∈ es := by
  intro es
  induction es with
  | nil => simp [semiElems]
  | cons x es ih =>
    obtain ⟨b, e⟩ := x
    cases e <;> simp [semiElems, ih]

theorem mem_tokElems {L : Lexer} : ∀ {es : List (Nat × Elem)} {ts : List TokElem},
    tokElems L es = some ts →
    (∀ a nt ex, (a, .token nt ex) ∈ es → ∃ A, L.X.instId nt 0 = some A ∧
      ⟨a, ex, keysOf ex, A⟩ ∈ ts) ∧
    (∀ t ∈ ts, ∃ nt, (t.id, .token nt t.excluded) ∈ es ∧ L.X.instId nt 0 = some t.nt ∧
      t.keys = keysOf t.excluded) := by
  intro es
  induction es with
  | nil => intro ts h; cases h; simp
  | cons x es ih =>
    obtain ⟨b, e⟩ := x
    intro ts h
    cases e with
    | token nt ex =>
      simp only [tokElems] at h
      split at h
      · rename_i A ts' hA hts
        cases h
        obtain ⟨h₁, h₂⟩ := ih hts
        constructor
        · intro a nt' ex' hm
          rcases List.mem_cons.mp hm with he | hm
          · cases he; exact ⟨A, hA, List.mem_cons_self⟩
          · obtain ⟨A', h, hm⟩ := h₁ a nt' ex' hm; exact ⟨A', h, List.mem_cons_of_mem _ hm⟩
        · intro t ht
          rcases List.mem_cons.mp ht with rfl | ht
          · exact ⟨nt, List.mem_cons_self, hA, rfl⟩
          · obtain ⟨nt', hm, h⟩ := h₂ t ht; exact ⟨nt', List.mem_cons_of_mem _ hm, h⟩
      · cases h
    | _ =>
      simp only [tokElems] at h
      obtain ⟨h₁, h₂⟩ := ih h
      constructor
      · intro a nt' ex' hm
        rcases List.mem_cons.mp hm with he | hm
        · cases he
        · exact h₁ a nt' ex' hm
      · intro t ht; obtain ⟨nt', hm, h⟩ := h₂ t ht; exact ⟨nt', List.mem_cons_of_mem _ hm, h⟩

/-! ## One more token -/

theorem getElem?_snoc (ts : List Token) (k : Token) {j : Nat} (h : j < ts.length) :
    (ts ++ [k])[j]? = ts[j]? := List.getElem?_append_left h

theorem getElem?_last (ts : List Token) (k : Token) : (ts ++ [k])[ts.length]? = some k := by simp

theorem restAt_snoc (ts : List Token) (k : Token) {j : Nat} (h : j ≤ ts.length) :
    restAt src (ts ++ [k]) j = restAt src ts j := by
  cases j with
  | zero => rfl
  | succ j => simp only [restAt, getElem?_snoc ts k (show j < ts.length by omega)]

theorem restAt_last (ts : List Token) (k : Token) :
    restAt src (ts ++ [k]) (ts.length + 1) = k.rest := by
  simp only [restAt, getElem?_last]

/-- A right parse stays right when a token is added to what it is compared with. -/
theorem Right.snoc (ok : P.Ok G) {ts : List Token} {w : Work} (h : Right G P g₀ A src ts w)
    (k : Token) : w.st.Right P.C (inputOf G P g₀ src (ts ++ [k])) [A] := by
  refine h.st.congr ok.engine (fun j hj a t => ?_) (fun j hj c ks => ?_)
  · rw [h.i] at hj
    simp only [inputOf, Tables.input, tokenReading, getElem?_snoc ts k hj]
  · rw [h.i] at hj
    simp only [inputOf, Tables.input, tokenReading, restAt_snoc ts k hj]

/-- The terminals that the token `k` is, in the input after it. -/
theorem term_last {ts : List Token} {k : Token} {a : Nat} {t : Raw} :
    (inputOf G P g₀ src (ts ++ [k])).term ts.length a t ↔
      ∃ e, P.X.elems[a]? = some e ∧ k.Is G P.L.U e t := by
  simp only [inputOf, Tables.input, tokenReading, getElem?_last, Option.some.injEq, exists_eq_left']

/-- The token `k` is one of the elements that may come next. -/
def Fits (G : Prods) (P : Parser) (g₀ : Name) (src : List Ch) (ts : List Token) (w : Work)
    (k : Token) : Prop :=
  ∃ a t, (inputOf G P g₀ src (ts ++ [k])).term ts.length a t ∧ w.st.permits P.C a = true

/-- `push` reads a token that fits and refuses another. `terms` has to give what the token is. -/
theorem push_fits (ok : P.Ok G) {ts : List Token} {w : Work} (h : Right G P g₀ A src ts w) {k : Token}
    {terms : Tok} (gives : Engine.Gives P.C (inputOf G P g₀ src (ts ++ [k])) [A] ts.length terms) :
    (∀ w', P.push w k terms = some (.ok w') →
      Right G P g₀ A src (ts ++ [k]) w' ∧ Fits G P g₀ src ts w k) ∧
    (P.push w k terms = none → ¬ Fits G P g₀ src ts w k) := by
  have st := h.snoc ok k
  have gives' : Engine.Gives P.C (inputOf G P g₀ src (ts ++ [k])) [A] w.st.i terms := by
    rw [h.i]; exact gives
  constructor
  · intro w' hw
    simp only [push] at hw
    split at hw
    · rename_i ahead held hl
      obtain ⟨hx, hheld⟩ := look_spec ok ok.looks.1 hl
      split at hw
      · cases hw
      · rename_i st' hf
        cases hw
        obtain ⟨st', hi⟩ := St.feed_right ok.engine st gives' (fun c ks => by
          rw [hheld c, h.i]
          simp only [inputOf, Tables.input, tokenReading, restAt_last]; rfl) hf
        refine ⟨⟨by simp [h.toks], st', by simp [hi, h.i], ?_, ?_⟩, ?_⟩
        · simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
          exact (restAt_last ts k).symm
        · simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
          exact hx
        · apply Classical.byContradiction
          intro hn
          have : St.feed P.C w.st terms (fun c _ => held.contains c) = none :=
            (st.feed_none ok.engine).mpr fun a t hm hp => hn ⟨a, t, gives.sound a t hm,
              (st.permits_iff ok.engine a).mpr hp⟩
          rw [this] at hf; cases hf
      · cases hw
      · cases hw
    · cases hw
    · cases hw
  · intro hw
    simp only [push] at hw
    split at hw
    · split at hw
      · rename_i hf
        rintro ⟨a, t, ht, hp⟩
        have hp := (st.permits_iff ok.engine a).mp hp
        exact st.refused ok.engine gives' hf a t (by rw [h.i]; exact ht) hp
      · cases hw
      · cases hw
      · cases hw
    · cases hw
    · cases hw

/-- What may come next is what the grammar permits. -/
theorem Right.permits (ok : P.Ok G) (hA : P.X.instId nt mask = some A) {ts : List Token} {w : Work}
    (h : Right G P (start nt) A src ts w) {e : Elem} : PermitsAfter G P.L.U nt mask src ts e ↔
      ∃ a, P.X.elems[a]? = some e ∧ w.st.permits P.C a = true := by
  unfold PermitsAfter
  rw [permitted_iff ok.compiled ok.texts hA]
  simp only [h.st.permits_iff ok.engine, h.i]

/-- A token is allowed exactly when something that it is, is permitted. -/
theorem Right.allowed (ok : P.Ok G) (hA : P.X.instId nt mask = some A) {ts : List Token} {w : Work}
    (h : Right G P (start nt) A src ts w) {k : Token} : Allowed G P.L.U nt mask src ts k ↔
      Fits G P (start nt) src ts w k := by
  simp only [Allowed, h.permits ok hA, Fits, term_last]
  constructor
  · rintro ⟨e, r, hk, a, ha, hp⟩; exact ⟨a, r, ⟨e, ha, hk⟩, hp⟩
  · rintro ⟨a, r, ⟨e, ha, hk⟩, hp⟩; exact ⟨e, r, hk, a, ha, hp⟩

/-- `push` reads an allowed token and refuses another. -/
theorem push_spec (ok : P.Ok G) (hA : P.X.instId nt mask = some A) {ts : List Token} {w : Work}
    (h : Right G P (start nt) A src ts w) {k : Token} {terms : Tok}
    (gives : Engine.Gives P.C (inputOf G P (start nt) src (ts ++ [k])) [A] ts.length terms) :
    (∀ w', P.push w k terms = some (.ok w') →
      Right G P (start nt) A src (ts ++ [k]) w' ∧ Allowed G P.L.U nt mask src ts k) ∧
    (P.push w k terms = none → ¬ Allowed G P.L.U nt mask src ts k) := by
  rw [h.allowed ok hA]; exact push_fits ok h gives

/-! ## What a token is -/

theorem mem_keysOf {text : List Nat} : ∀ {texts : List (List Nat)}, text ∈ texts →
    (keysOf texts).testBit (textKey text) = true := by
  intro texts
  induction texts with
  | nil => intro h; cases h
  | cons t ts ih =>
    intro h
    rw [keysOf, Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.mp h with rfl | h
    · right; rw [Nat.one_shiftLeft, Nat.testBit_two_pow]; simp
    · exact .inl (ih h)

theorem excludes_iff {e : TokElem} (h : e.keys = keysOf e.excluded) (text : List Nat) :
    e.excludes (textKey text) text = true ↔ text ∈ e.excluded := by
  rw [TokElem.excludes, hasBit_eq, h]
  constructor
  · intro hx
    split at hx
    · simpa using hx
    · cases hx
  · intro hm
    rw [mem_keysOf hm]; simpa using hm

/-- The number of an element of the lexical grammar names its nonterminal in the lexer. -/
theorem Ok.tok (ok : P.Ok G) {e : TokElem} (he : e ∈ P.toks) :
    ∃ nt, P.X.elems[e.id]? = some (.token nt e.excluded) ∧ P.L.Named nt e.nt := by
  obtain ⟨_, _, ht, _⟩ := ok.fields
  obtain ⟨nt, hn, hi, _⟩ := (mem_tokElems ht).2 e he
  exact ⟨nt, mem_elems.mp hn, ok.named hi (by
    simp only [List.mem_cons, List.mem_append, List.mem_map]
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨e, he, rfl⟩))))))))⟩

/-- `tokenTerms` gives what a token of the source is, at a boundary `j` of any input that has it
there. `st` is the lexer's state after the token. What it says about the elements `toks` is right, and it
has everything that may come next. -/
theorem tokenTerms_gives (ok : P.Ok G) {I : Input} {goals : List Nat} {j : Nat} {s : List Ch}
    {st : St} {toks : List TokElem}
    (term : ∀ a t, I.term j a t ↔ ∃ e, P.X.elems[a]? = some e ∧
      (Token.source s st.i).Is G P.L.U e t)
    (sub : ∀ e ∈ toks, e ∈ P.toks)
    (has : ∀ e ∈ toks, st.has e.nt = true ↔ ∃ t, st.result e.nt = some t)
    (sound : ∀ e ∈ toks, ∀ nt, P.L.Named nt e.nt → ∀ t,
      st.result e.nt = some t → LexDerives G P.L.U nt s st.i t)
    (all : ∀ e ∈ P.toks, Permits P.C I goals j e.id → ∀ nt, P.L.Named nt e.nt → ∀ t,
      LexDerives G P.L.U nt s st.i t → e ∈ toks ∧ st.result e.nt = some t) :
    Engine.Gives P.C I goals j (P.tokenTerms toks s st) := by
  obtain ⟨hw, hs, ht, _, _⟩ := ok.fields
  obtain ⟨t₁, t₂⟩ := mem_tokElems ht
  constructor
  · intro a t hm'
    rw [term]
    simp only [tokenTerms, List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq,
      List.mem_filterMap] at hm'
    rcases hm' with ⟨⟨a', e⟩, ⟨hw', he⟩, h⟩ | h | ⟨e, he, h⟩
    · cases h
      rw [hw, Tab.mem_file _ _ word_fits] at hw'
      simp only at he; subst he
      exact ⟨_, mem_elems.mp hw'.1, rfl, rfl⟩
    · split at h
      · rename_i htext
        obtain ⟨⟨a', s'⟩, hs', h⟩ := List.mem_map.mp h
        cases h
        rw [hs, mem_semiElems] at hs'
        exact ⟨_, mem_elems.mp hs', htext, rfl⟩
      · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · rename_i hex
          obtain ⟨t', ht', h⟩ := Option.map_eq_some_iff.mp h
          cases h
          obtain ⟨nt', hn, hN⟩ := ok.tok (sub e he)
          obtain ⟨_, _, _, hk⟩ := t₂ e (sub e he)
          refine ⟨_, hn, t', sound e he nt' hN t' ht', fun hm => ?_, rfl⟩
          rw [(excludes_iff hk _).mpr hm] at hex; cases hex
  · intro a t ht' hp
    rw [term] at ht'
    obtain ⟨e, he, hk⟩ := ht'
    simp only [tokenTerms, List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq,
      List.mem_filterMap]
    cases e with
    | word w' =>
      obtain ⟨rfl, rfl⟩ := hk
      refine .inl ⟨(a, _), ⟨?_, rfl⟩, rfl⟩
      rw [hw, Tab.mem_file _ _ word_fits]
      exact ⟨mem_elems.mpr he, rfl⟩
    | semi s' =>
      obtain ⟨htext, rfl⟩ := hk
      refine .inr (.inl ?_)
      rw [ite_eq_left htext]
      refine List.mem_map.mpr ⟨(a, s'), ?_, rfl⟩
      rw [hs, mem_semiElems]; exact mem_elems.mpr he
    | token nt' ex =>
      obtain ⟨t', hd, hex, rfl⟩ := hk
      obtain ⟨A', hi, hmem⟩ := t₁ a nt' ex (mem_elems.mpr he)
      obtain ⟨nt'', hn, hN⟩ := ok.tok hmem
      obtain ⟨_, _, _, hkeys⟩ := t₂ _ hmem
      rw [he] at hn; cases hn
      obtain ⟨hmem', hr⟩ := all _ hmem hp _ hN _ hd
      refine .inr (.inr ⟨_, hmem', ?_⟩)
      have hx : TokElem.excludes ⟨a, ex, keysOf ex, A'⟩ (textKey (Token.source s st.i).text)
          (Token.source s st.i).text = false := by
        cases hc : TokElem.excludes ⟨a, ex, keysOf ex, A'⟩ (textKey (Token.source s st.i).text)
            (Token.source s st.i).text with
        | false => rfl
        | true => exact absurd ((excludes_iff hkeys _).mp hc) hex
      simp only [(has _ hmem').mpr ⟨_, hr⟩, hx, hr]
      rfl
    | char c => cases hk
    | cls d => cases hk

/-- `semiTerms` gives what an inserted semicolon is. -/
theorem semiTerms_gives (ok : P.Ok G) (ts : List Token) (doWhile : Bool) (pos : Nat)
    (rest : List Ch) : Engine.Gives P.C (inputOf G P g₀ src (ts ++ [.semicolon doWhile pos rest])) [A]
      ts.length (P.semiTerms doWhile pos) := by
  obtain ⟨_, hs, _⟩ := ok.fields
  have key : ∀ a t, (a, t) ∈ (P.semiTerms doWhile pos).terms ↔
      (inputOf G P g₀ src (ts ++ [.semicolon doWhile pos rest])).term ts.length a t := by
    intro a t
    rw [term_last]
    simp only [semiTerms, List.mem_map, List.mem_filter, Bool.or_eq_true, decide_eq_true_eq,
      Bool.and_eq_true, Bool.not_eq_true']
    constructor
    · rintro ⟨⟨a', s⟩, ⟨hm, hc⟩, h⟩
      cases h
      rw [hs, mem_semiElems] at hm
      exact ⟨_, mem_elems.mp hm, hc, rfl⟩
    · rintro ⟨e, he, hk⟩
      cases e with
      | semi s =>
        obtain ⟨hc, rfl⟩ := hk
        refine ⟨(a, s), ⟨?_, hc⟩, rfl⟩
        rw [hs, mem_semiElems]; exact mem_elems.mpr he
      | _ => cases hk
  exact ⟨fun a t h => (key a t).mp h, fun a t h _ => (key a t).mpr h⟩

/-! ## The next token under the right goal symbol -/

theorem readable_all {toks : List TokElem} {skip : List Nat} {B : Nat} (h : B ∈ readable toks skip) :
    B ∈ readable toks [] := by
  obtain ⟨e, he, _, h⟩ := mem_readable.mp h
  exact mem_readable.mpr ⟨e, he, by simp, h⟩

/-- The goal symbol of a first input element. -/
theorem Ok.first (ok : P.Ok G) (nt : Name) (j : Nat) {gN : Name} {g : Lexer.Goal} {others : List Nat}
    (hg : P.LooksFor others gN g) (sub : ∀ B ∈ others, B ∈ readable P.toks []) :
    P.LooksFor others (firstGoal nt j gN)
      (if Nat.beq j 0 && startsScript nt then P.goals.hashbang else g) := by
  unfold firstGoal startsScript
  by_cases h : (Nat.beq j 0 && (Nat.beq nt n%"Script" || Nat.beq nt n%"Module")) = true
  · rw [ite_eq_left h, ite_eq_left h]; exact ok.looks.2.2.2.2.mono sub
  · rw [ite_eq_right h, ite_eq_right h]; exact hg

/-- The goal symbol of the first input element of a parse, in restrictions. -/
theorem Ok.start (ok : P.Ok G) (nt : Name) :
    P.LooksFor P.divTokens (start nt) (if startsScript nt then P.goals.hashbang else P.goals.div) :=
  ok.first nt 0 ok.looks.1 fun _ => readable_all

theorem Right.isEmpty {ts : List Token} {w : Work} (h : Right G P (start nt) A src ts w) :
    w.ts.isEmpty = ts.isEmpty := by
  rw [h.toks]; cases ts <;> simp

/-- The parser's test for an element of the lexical grammar is the grammar's. -/
theorem Right.any (ok : P.Ok G) (hA : P.X.instId nt mask = some A) {ts : List Token} {w : Work}
    (h : Right G P (start nt) A src ts w) (e : Name) :
    (∃ a ∈ elemsOf e (number 0 P.X.elems), w.st.permits P.C a = true) ↔
      PermitsAfter G P.L.U nt mask src ts (.token e []) := by
  rw [h.permits ok hA]
  constructor
  · rintro ⟨a, ha, hp⟩; exact ⟨a, mem_elemsOf.mp ha, hp⟩
  · rintro ⟨a, ha, hp⟩; exact ⟨a, mem_elemsOf.mpr ha, hp⟩

/-- The parser's test for a text is the grammar's. -/
theorem Right.permitsWord (ok : P.Ok G) (hA : P.X.instId nt mask = some A) {ts : List Token} {w : Work}
    (h : Right G P (start nt) A src ts w) (text : List Nat) :
    P.permitsWord w text = true ↔ PermitsAfter G P.L.U nt mask src ts (.word text) := by
  rw [h.permits ok hA]
  simp only [Parser.permitsWord, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  rw [ok.fields.1]
  constructor
  · rintro ⟨⟨a, e⟩, hm, he, hp⟩
    rw [Tab.mem_file _ _ word_fits] at hm
    simp only at he hp; subst he
    exact ⟨a, mem_elems.mp hm.1, hp⟩
  · rintro ⟨a, ha, hp⟩
    exact ⟨(a, .word text), (Tab.mem_file _ _ word_fits _ _).mpr ⟨mem_elems.mpr ha, rfl⟩, rfl, hp⟩

/-- And so is its test whether the source goes on with a division. -/
theorem Right.divides (ok : P.Ok G) (hA : P.X.instId nt mask = some A) {ts : List Token} {w : Work}
    (h : Right G P (start nt) A src ts w) (s : List Ch) :
    P.divides w s = true ↔ Divides G P.L.U nt mask src ts s := by
  cases s with
  | nil => simp [Parser.divides, Divides]
  | cons x s =>
    simp only [Parser.divides, Divides, Bool.and_eq_true, Bool.or_eq_true, h.permitsWord ok hA, Nat.beq_eq, List.head?_cons,
      Option.map_some, Option.some.injEq]

/-- The grammar asks for one of the goal symbols. -/
theorem GoalAfter.exists (G : Prods) (U : Unicode) (nt : Name) (mask : Nat) (src : List Ch) (ts : List Token) :
    ∃ g ∈ goalNames, GoalAfter G U nt mask src ts g := by
  by_cases h₁ : PermitsAfter G U nt mask src ts (.token n%"RegularExpressionLiteral" []) <;>
    by_cases h₂ : PermitsAfter G U nt mask src ts (.token n%"TemplateMiddle" []) ∨
      PermitsAfter G U nt mask src ts (.token n%"TemplateTail" [])
  · exact ⟨_, by simp [goalNames], .inl ⟨h₁, h₂, rfl⟩⟩
  · exact ⟨_, by simp [goalNames], .inr (.inl ⟨h₁, h₂, rfl⟩)⟩
  · exact ⟨_, by simp [goalNames], .inr (.inr (.inl ⟨h₁, h₂, rfl⟩))⟩
  · exact ⟨_, by simp [goalNames], .inr (.inr (.inr ⟨h₁, h₂, rfl⟩))⟩

/-- What is read alike under every goal symbol is read alike from each of them. -/
theorem Alike.to {g c g' c' : Name} {cs s : List Ch} {b : Bool} {n : Nat} (h : Alike G P g c cs b s n)
    (hg : g ∈ goalNames) (hc : c' = c ∨ c ∈ goalNames ∧ c' ∈ goalNames) : Alike G P g' c' cs b s n := by
  refine ⟨h.1, fun g₂ c₂ _ hg₂ hc₂ => h.2 g₂ c₂ hg hg₂ ?_⟩
  rcases hc with rfl | ⟨h₁, h₂⟩
  · exact hc₂
  · rcases hc₂ with rfl | ⟨_, h₃⟩
    · exact .inr ⟨h₁, h₂⟩
    · exact .inr ⟨h₁, h₃⟩

/-- `nextToken` goes to the next token under the goal symbol of §12, and its match answers for every
token that is permitted. -/
theorem nextToken_spec (ok : P.Ok G) (hA : P.X.instId nt mask = some A) {ts : List Token}
    {w : Work} (h : Right G P (start nt) A src ts w) {x : Next}
    (hx : P.nextToken (startsScript nt) w = .ok x) :
    ∃ g others, GoalAfter G P.L.U nt mask src ts g ∧
      NextIs G P others g (firstGoal nt ts.length g) (restAt src ts ts.length) false x ∧
      ∀ nl s m any, x = .tok nl s m any → ∀ e ∈ P.toks, w.st.permits P.C e.id = true →
        ∀ nt' t, P.L.Named nt' e.nt → LexDerives G P.L.U nt' s m.st.i t → m.st.result e.nt = some t := by
  obtain ⟨_, _, _, hr, ht⟩ := ok.fields
  have regExp : P.regExp.any (w.st.permits P.C) = true ↔
      PermitsAfter G P.L.U nt mask src ts (.token n%"RegularExpressionLiteral" []) := by
    rw [← h.any ok hA, hr, List.any_eq_true]
  have tail : P.tail.any (w.st.permits P.C) = true ↔
      PermitsAfter G P.L.U nt mask src ts (.token n%"TemplateMiddle" []) ∨
        PermitsAfter G P.L.U nt mask src ts (.token n%"TemplateTail" []) := by
    rw [← h.any ok hA, ← h.any ok hA, ht, List.any_eq_true]
    simp only [List.mem_append, or_and_right, exists_or]
  obtain ⟨_, l₂, l₃, l₄, _⟩ := ok.looks
  -- a match that answers for all but the elements `skip`, when none of these is permitted
  have answers : ∀ {skip : List Nat}, (∀ a ∈ skip, ¬ w.st.permits P.C a = true) → ∀ {g c : Name} {x : Next},
      NextIs G P (readable P.toks skip) g c (restAt src ts ts.length) false x →
      ∀ nl s m any, x = .tok nl s m any → ∀ e ∈ P.toks, w.st.permits P.C e.id = true →
        ∀ nt' t, P.L.Named nt' e.nt → LexDerives G P.L.U nt' s m.st.i t → m.st.result e.nt = some t := by
    rintro skip hs g c x hn nl s m any rfl e he hp nt' t hN hd
    obtain ⟨_, _, A', goals, _, _, _, _, _, _, hm, sub, _⟩ := hn
    exact (Lexer.Match.answers ok.lexer hm hN
      (sub _ (mem_readable.mpr ⟨e, he, fun hm => hs _ hm hp, rfl⟩)) t).mpr hd
  -- reading under a goal symbol
  have read : ∀ {gN : Name} {g : Lexer.Goal} {skip : List Nat}, P.LooksFor (readable P.toks skip) gN g →
      P.next g w.rest (P.firstGoalOf (startsScript nt) w g) w.rest false true = .ok x →
      NextIs G P (readable P.toks skip) gN (firstGoal nt ts.length gN) (restAt src ts ts.length) false x := by
    intro gN g skip hg hx
    have hc : P.LooksFor (readable P.toks skip) (firstGoal nt ts.length gN)
        (P.firstGoalOf (startsScript nt) w g) := by
      have : ts.isEmpty = Nat.beq ts.length 0 := by cases ts <;> rfl
      rw [firstGoalOf, h.isEmpty, this]
      exact ok.first nt _ hg fun _ => readable_all
    rw [← h.rest]
    exact next_spec ok hg _ hc hx
  have none : ∀ {as : List Nat}, ¬ as.any (w.st.permits P.C) = true → ∀ a ∈ as, ¬ w.st.permits P.C a = true :=
    fun h a ha hp => h (List.any_eq_true.mpr ⟨a, ha, hp⟩)
  have ahead := h.ahead
  rw [start_eq, h.rest] at ahead
  simp only [nextToken] at hx
  split at hx
  · -- every goal symbol reads what the state of the parse has
    rename_i nl s m hw
    cases hx
    rw [hw] at ahead ⊢
    obtain ⟨g, hg, hgoal⟩ := GoalAfter.exists G P.L.U nt mask src ts
    obtain ⟨b, c', A', goals, _, hb, hne, _, htr, hsep, hm, sub, alike⟩ := ahead
    have alike := alike rfl
    have hdiv : n%"InputElementDiv" ∈ goalNames := by simp [goalNames]
    have hc : firstGoal nt ts.length g = firstGoal nt ts.length n%"InputElementDiv" ∨
        firstGoal nt ts.length n%"InputElementDiv" ∈ goalNames ∧ firstGoal nt ts.length g ∈ goalNames := by
      unfold firstGoal
      split
      · exact .inl rfl
      · exact .inr ⟨hdiv, hg⟩
    obtain ⟨c'', hs, hl⟩ := alike.2 g _ hdiv hg hc
    refine ⟨g, P.divTokens, hgoal, ⟨b, c'', A', goals, hs, hb, hne, hl, htr, hsep, hm, sub,
      fun _ => alike.to hdiv hc⟩, ?_⟩
    rintro _ _ _ _ ⟨⟩ e he hp nt' t hN hd
    obtain ⟨⟨x, xs, rfl, hx⟩, _⟩ := alike
    by_cases hs : e.id ∈ P.regExp ++ P.tail
    · exact absurd hd (ok.not_apart he hs hN hx)
    · exact (Lexer.Match.answers ok.lexer hm hN (sub _ (mem_readable.mpr ⟨e, he, hs, rfl⟩)) t).mpr hd
  · split at hx
    · rename_i hR hT
      have hn := read l₃ hx
      exact ⟨_, _, .inl ⟨regExp.mp hR, tail.mp hT, rfl⟩, hn, answers (by simp) hn⟩
    · rename_i hR hT
      have hT : ¬ P.tail.any (w.st.permits P.C) = true := by rw [hT]; simp
      have hn := read l₂ hx
      exact ⟨_, _, .inr (.inl ⟨regExp.mp hR, fun h => hT (tail.mpr h), rfl⟩), hn, answers (none hT) hn⟩
    · rename_i hR hT
      have hR : ¬ P.regExp.any (w.st.permits P.C) = true := by rw [hR]; simp
      have hn := read l₄ hx
      exact ⟨_, _, .inr (.inr (.inl ⟨fun h => hR (regExp.mpr h), tail.mp hT, rfl⟩)), hn, answers (none hR) hn⟩
    · rename_i hR hT
      have hR : ¬ P.regExp.any (w.st.permits P.C) = true := by rw [hR]; simp
      have hT : ¬ P.tail.any (w.st.permits P.C) = true := by rw [hT]; simp
      cases hx
      refine ⟨_, _, .inr (.inr (.inr ⟨fun h => hR (regExp.mpr h), fun h => hT (tail.mpr h), rfl⟩)), ahead,
        answers (fun a ha => ?_) ahead⟩
      rcases List.mem_append.mp ha with ha | ha
      · exact none hR a ha
      · exact none hT a ha

/-- There is one goal symbol. -/
theorem GoalAfter.unique {U : Unicode} {ts : List Token} {g g' : Name} (h : GoalAfter G U nt mask src ts g)
    (h' : GoalAfter G U nt mask src ts g') : g = g' := by
  unfold GoalAfter at h h'
  rcases h with ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩ <;>
    rcases h' with ⟨a', b', rfl⟩ | ⟨a', b', rfl⟩ | ⟨a', b', rfl⟩ | ⟨a', b', rfl⟩ <;>
    first | rfl | exact absurd a a' | exact absurd a' a | exact absurd b b' | exact absurd b' b

/-! ## The end of the source -/

/-- `finish` returns what the grammar derives from the tokens. -/
theorem finish_derives (ok : P.Ok G) (hA : P.X.instId nt mask = some A) {ts : List Token} {w : Work}
    (h : Right G P g₀ A src ts w) (t : Raw) : P.finish A w = some t ↔
      Derives G .tokens (tokenReading G P.L.U g₀ src ts) nt mask 0 ts.length t := by
  rw [compile_correct ok.compiled hA]
  cases ts with
  | nil =>
    have : w.ts = [] := by rw [h.toks]; rfl
    simp only [finish, this, List.length_nil, true_and]
    constructor
    · exact .inr
    · rintro (hd | ht)
      · have := Engine.Der.lt ok.engine hd; omega
      · exact ht
  | cons k ts =>
    have hw : ∃ k' ts', w.ts = k' :: ts' := by
      cases hw : w.ts with
      | nil => have := h.toks; rw [hw] at this; simp at this
      | cons k' ts' => exact ⟨k', ts', rfl⟩
    obtain ⟨k', ts', hw⟩ := hw
    simp only [finish, hw, List.length_cons, Nat.right_eq_add, Nat.add_eq_zero_iff,
      Nat.succ_ne_self, and_false, false_and, or_false]
    rw [show ts.length + 1 = w.st.i by rw [h.i]; rfl]
    exact ⟨fun ht => (h.st.result_sound List.mem_cons_self ht).1,
      fun hd => h.st.result_complete List.mem_cons_self hd⟩

/-- `finish` returns the parse tree of the tokens, or there is none. -/
theorem finish_spec (ok : P.Ok G) (hA : P.X.instId nt mask = some A) {ts : List Token} {w : Work}
    (h : Right G P (start nt) A src ts w) (t : Raw) :
    P.finish A w = some t ↔ Tree G P.L.U nt mask src ts t := finish_derives ok hA h t

theorem finish_none (ok : P.Ok G) (hA : P.X.instId nt mask = some A) {ts : List Token} {w : Work}
    (h : Right G P (start nt) A src ts w) :
    P.finish A w = none ↔ ∀ t, ¬ Tree G P.L.U nt mask src ts t := by
  simp only [← finish_spec ok hA h]
  cases P.finish A w <;> simp

theorem Right.lastStop {ts : List Token} {w : Work} (h : Right G P (start nt) A src ts w) :
    w.lastStop = lastStop ts := by
  unfold Work.lastStop EcmaParse.lastStop
  rw [h.toks]
  cases hr : ts.reverse with
  | nil => rw [List.reverse_eq_nil_iff.mp hr]; rfl
  | cons k ks =>
    have : ts.getLast? = some k := by rw [List.getLast?_eq_head?_reverse, hr]; rfl
    rw [this]; rfl

theorem Right.head {ts : List Token} {w : Work} (h : Right G P (start nt) A src ts w) :
    w.ts.head? = ts.getLast? := by rw [h.toks, List.getLast?_eq_head?_reverse]

/-- A source read as more than `ts` has a next token after `ts`. -/
theorem _root_.EcmaParse.Reads.next {U : Unicode} {ts ts' : List Token} (h : Reads G U nt mask src ts')
    (hp : ts <+: ts') : ts = ts' ∨ ∃ k, Follows G U nt mask src ts k ∧ ts ++ [k] <+: ts' := by
  induction h with
  | nil => exact .inl (List.prefix_nil.mp hp)
  | @snoc ts₁ k _ hf ih =>
    rcases List.prefix_concat_iff.mp hp with rfl | hp
    · exact .inl rfl
    · rcases ih hp with rfl | ⟨k', hk, hp'⟩
      · exact .inr ⟨k, hf, List.prefix_refl _⟩
      · exact .inr ⟨k', hk, hp'.trans (List.prefix_append _ _)⟩

/-- A parse whose tokens go on from `ts`. -/
def ParseFrom (G : Prods) (U : Unicode) (nt : Name) (mask : Nat) (src : List Ch) (ts : List Token)
    (ts' : List Token) (t : Raw) : Prop :=
  ∃ ts₁, ts <+: ts₁ ∧ Reads G U nt mask src ts₁ ∧ Finished G U nt mask src ts₁ ∧
    ((ts' = ts₁ ∧ Tree G U nt mask src ts₁ t) ∨
     (ts' = ts₁ ++ [.semicolon false (EcmaParse.lastStop ts₁) []] ∧
      (∀ t', ¬ Tree G U nt mask src ts₁ t') ∧
      Tree G U nt mask src (ts₁ ++ [.semicolon false (EcmaParse.lastStop ts₁) []]) t))

theorem parseFrom_nil {U : Unicode} {ts : List Token} {t : Raw} :
    ParseFrom G U nt mask src [] ts t ↔ IsParse G U nt mask src ts t := by
  constructor
  · rintro ⟨ts₁, _, hr, hf, ⟨rfl, ht⟩ | ⟨rfl, hn, ht⟩⟩
    · exact .whole hr hf ht
    · exact .semicolon hr hf hn ht
  · intro h
    cases h with
    | whole hr hf ht => exact ⟨_, List.nil_prefix, hr, hf, .inl ⟨rfl, ht⟩⟩
    | semicolon hr hf hn ht => exact ⟨_, List.nil_prefix, hr, hf, .inr ⟨rfl, hn, ht⟩⟩

/-- The last token of a tree is allowed after the others. -/
theorem Right.allowed_of_tree (ok : P.Ok G) (hA : P.X.instId nt mask = some A) {ts : List Token}
    {w : Work} (h : Right G P (start nt) A src ts w) {k : Token} {t : Raw}
    (ht : Tree G P.L.U nt mask src (ts ++ [k]) t) : Allowed G P.L.U nt mask src ts k := by
  unfold Tree at ht
  rw [compile_correct ok.compiled hA] at ht
  rcases ht with hd | ⟨h0, _⟩
  · obtain ⟨θ, hi, _⟩ := Item.of_der (goals := [A]) List.mem_cons_self hd
    obtain ⟨a, t', hp, ht'⟩ := hi.through ts.length (by simp)
    exact (h.allowed ok hA).mpr
      ⟨a, t', ht', ((h.snoc ok k).permits_iff ok.engine a).mpr (by rw [h.i]; exact hp)⟩
  · simp at h0

/-- What an outcome says about the parses that go on from `ts`. -/
def Answers (G : Prods) (U : Unicode) (nt : Name) (mask : Nat) (src : List Ch) (ts : List Token) :
    Outcome → Prop
  | .tree ts' t => ParseFrom G U nt mask src ts ts' t ∧
      ∀ ts₂ t₂, ParseFrom G U nt mask src ts ts₂ t₂ → ts₂ = ts' ∧ t₂ = t
  | .syntaxError _ => ∀ ts' t, ¬ ParseFrom G U nt mask src ts ts' t
  | .ambiguous | .limit => True

/-- The answer after one more token is the answer before it, when that token is the only way to go
on. -/
theorem Answers.step {U : Unicode} {ts : List Token} {k : Token} {o : Outcome}
    (h : Answers G U nt mask src (ts ++ [k]) o)
    (only : ∀ k', Follows G U nt mask src ts k' → k' = k)
    (more : ¬ Finished G U nt mask src ts) : Answers G U nt mask src ts o := by
  -- a parse that goes on from `ts` goes on from `ts ++ [k]`
  have up : ∀ {ts' t}, ParseFrom G U nt mask src ts ts' t →
      ParseFrom G U nt mask src (ts ++ [k]) ts' t := by
    rintro ts' t ⟨ts₁, hp, hr, hf, ht⟩
    rcases hr.next hp with rfl | ⟨k', hk, hp'⟩
    · exact absurd hf more
    · obtain rfl := only k' hk
      exact ⟨ts₁, hp', hr, hf, ht⟩
  cases o with
  | tree ts' t =>
    obtain ⟨⟨ts₁, hp, h₁⟩, h₂⟩ := h
    exact ⟨⟨ts₁, (List.prefix_append _ _).trans hp, h₁⟩, fun ts₂ t₂ h => h₂ ts₂ t₂ (up h)⟩
  | syntaxError n => exact fun ts' t h' => h ts' t (up h')
  | ambiguous => trivial
  | limit => trivial

/-- `tokenTerms` gives what the token is that `nextToken` found. -/
theorem token_gives (ok : P.Ok G) {ts : List Token} {w : Work} (h : Right G P (start nt) A src ts w) {s : List Ch} {m : Lexer.Match}
    {g' : Nat} {goals : List Nat} (hm : m.Right P.L g' goals s) (all : ∀ e ∈ P.toks, w.st.permits P.C e.id = true →
      ∀ nt' t, P.L.Named nt' e.nt → LexDerives G P.L.U nt' s m.st.i t → m.st.result e.nt = some t) :
    Engine.Gives P.C (inputOf G P (start nt) src (ts ++ [.source s m.st.i])) [A] ts.length (P.tokenTerms P.toks s m.st) :=
  tokenTerms_gives ok (fun a t => term_last) (fun _ he => he) (fun _ _ => hm.right.has_iff)
    (fun _ _ _ hN t ht => (Lexer.lexDerives_iff ok.lexer hN).mpr (hm.right.result_der ht))
    (fun e he hp nt' hN t hd => ⟨he, all e he
      (((h.snoc ok _).permits_iff ok.engine e.id).mpr (by rw [h.i]; exact hp)) nt' t hN hd⟩)

theorem loop_spec (ok : P.Ok G) (hA : P.X.instId nt mask = some A) :
    ∀ (f : Nat) {ts : List Token} {w : Work}, Right G P (start nt) A src ts w → Reads G P.L.U nt mask src ts →
      Answers G P.L.U nt mask src ts (P.loop A (startsScript nt) f w) := by
  intro f
  induction f with
  | zero => intro ts w _ _; trivial
  | succ f ih =>
    intro ts w h hr
    simp only [loop]
    split
    · trivial
    · trivial
    · -- no input element: no parse goes on from here
      rename_i s hx
      obtain ⟨g, others, hg, hn, _⟩ := nextToken_spec ok hA h hx
      obtain ⟨n₁, n₂⟩ := NextIs.bad ok hn
      rintro ts' t ⟨ts₁, hp, hr₁, hf, _⟩
      rcases hr₁.next hp with rfl | ⟨k, hk, _⟩
      · obtain ⟨g', hg', hf⟩ := hf
        rw [← GoalAfter.unique hg hg'] at hf; exact n₂ hf
      · cases hk with
        | token hg' h' _ => rw [← GoalAfter.unique hg hg'] at h'; exact n₁ _ _ _ h'
        | semicolon hg' h' _ _ _ => rw [← GoalAfter.unique hg hg'] at h'; exact n₁ _ _ _ h'
        | doWhile hg' h' _ _ _ _ => rw [← GoalAfter.unique hg hg'] at h'; exact n₁ _ _ _ h'
    · -- the end of the source
      rename_i nl hx
      obtain ⟨g, others, hg, hn, _⟩ := nextToken_spec ok hA h hx
      obtain ⟨n₁, n₂⟩ := NextIs.fin ok hn
      have fin : Finished G P.L.U nt mask src ts := ⟨g, hg, n₁⟩
      -- so a parse that goes on from here ends here
      have here : ∀ {ts₁}, ts <+: ts₁ → Reads G P.L.U nt mask src ts₁ → ts₁ = ts := by
        intro ts₁ hp hr₁
        rcases hr₁.next hp with rfl | ⟨k, hk, _⟩
        · rfl
        · cases hk with
          | token hg' h' _ => rw [← GoalAfter.unique hg hg'] at h'; exact absurd h' (n₂ _ _ _)
          | semicolon hg' h' _ _ _ =>
            rw [← GoalAfter.unique hg hg'] at h'; exact absurd h' (n₂ _ _ _)
          | doWhile hg' h' _ _ _ _ =>
            rw [← GoalAfter.unique hg hg'] at h'; exact absurd h' (n₂ _ _ _)
      split
      · rename_i t ht
        have ht' := (finish_spec ok hA h t).mp ht
        rw [h.toks, List.reverse_reverse]
        refine ⟨⟨ts, List.prefix_refl _, hr, fin, .inl ⟨rfl, ht'⟩⟩, ?_⟩
        rintro ts₂ t₂ ⟨ts₁, hp, hr₁, _, ⟨rfl, h₂⟩ | ⟨_, none, _⟩⟩
        · obtain rfl := here hp hr₁
          refine ⟨rfl, ?_⟩
          have := (finish_spec ok hA h t₂).mpr h₂
          rw [ht] at this; cases this; rfl
        · obtain rfl := here hp hr₁
          exact absurd ht' (none t)
      · rename_i ht
        have none := (finish_none ok hA h).mp ht
        rw [h.lastStop]
        obtain ⟨p₁, p₂⟩ := push_spec ok hA h
          (semiTerms_gives ok ts false (EcmaParse.lastStop ts) [])
        -- the only parse is with a semicolon at the end
        have semi : ∀ {ts₂ t₂}, ParseFrom G P.L.U nt mask src ts ts₂ t₂ →
            ts₂ = ts ++ [.semicolon false (EcmaParse.lastStop ts) []] ∧
            Tree G P.L.U nt mask src (ts ++ [.semicolon false (EcmaParse.lastStop ts) []]) t₂ := by
          rintro ts₂ t₂ ⟨ts₁, hp, hr₁, _, ⟨rfl, h₂⟩ | ⟨rfl, _, h₂⟩⟩
          · obtain rfl := here hp hr₁; exact absurd h₂ (none t₂)
          · obtain rfl := here hp hr₁; exact ⟨rfl, h₂⟩
        split
        · rename_i w' hw
          obtain ⟨h', _⟩ := p₁ w' hw
          split
          · rename_i t' ht'
            have ht'' := (finish_spec ok hA h' t').mp ht'
            rw [h'.toks, List.reverse_reverse]
            refine ⟨⟨ts, List.prefix_refl _, hr, fin, .inr ⟨rfl, none, ht''⟩⟩, fun ts₂ t₂ hp => ?_⟩
            obtain ⟨rfl, h₂⟩ := semi hp
            refine ⟨rfl, ?_⟩
            have := (finish_spec ok hA h' t₂).mpr h₂
            rw [ht'] at this; cases this; rfl
          · rename_i ht'
            intro ts₂ t₂ hp
            exact (finish_none ok hA h').mp ht' t₂ (semi hp).2
        · trivial
        · trivial
        · rename_i hw
          intro ts₂ t₂ hp
          -- a tree over the semicolon would have it allowed
          exact p₂ hw (h.allowed_of_tree ok hA (semi hp).2)
    · -- a token
      rename_i nl s m any hx
      obtain ⟨g, others, hg, hn, all⟩ := nextToken_spec ok hA h hx
      obtain ⟨n₁, n₂⟩ := NextIs.tok ok hn
      obtain ⟨g', goals, hm⟩ : ∃ g' goals, m.Right P.L g' goals s := by
        obtain ⟨_, _, g', goals, _, _, _, _, _, _, hm, _⟩ := hn; exact ⟨g', goals, hm⟩
      have next : NextToken G P.L.U g (firstGoal nt ts.length g) (restAt src ts ts.length) nl s m.st.i :=
        (n₁ _ _ _).mpr ⟨rfl, rfl, rfl⟩
      have more : ¬ Finished G P.L.U nt mask src ts := by
        rintro ⟨g'', hg', hf⟩; rw [← GoalAfter.unique hg hg'] at hf; exact n₂ hf
      -- no parse goes on from here when no token follows
      have over : (∀ k, ¬ Follows G P.L.U nt mask src ts k) → ∀ n,
          Answers G P.L.U nt mask src ts (.syntaxError n) := by
        rintro none n ts' t ⟨ts₁, hp, hr₁, hf, _⟩
        rcases hr₁.next hp with rfl | ⟨k, hk, _⟩
        · exact more hf
        · exact none k hk
      obtain ⟨p₁, p₂⟩ := push_spec ok hA h (k := .source s m.st.i) (token_gives ok h hm (all _ _ _ _ rfl))
      split
      · -- it is allowed
        rename_i w' hw
        obtain ⟨h', al⟩ := p₁ w' hw
        refine (ih h' (.snoc hr (.token hg next al))).step (fun k' hk => ?_) more
        cases hk with
        | token hg' h' _ =>
          rw [← GoalAfter.unique hg hg'] at h'
          obtain ⟨_, rfl, rfl⟩ := (n₁ _ _ _).mp h'; rfl
        | semicolon hg' h' na _ _ =>
          rw [← GoalAfter.unique hg hg'] at h'
          obtain ⟨_, rfl, rfl⟩ := (n₁ _ _ _).mp h'; exact absurd al na
        | doWhile hg' h' na _ _ _ =>
          rw [← GoalAfter.unique hg hg'] at h'
          obtain ⟨_, rfl, rfl⟩ := (n₁ _ _ _).mp h'; exact absurd al na
      · trivial
      · trivial
      · -- it is an offending token
        rename_i hw
        have na := p₂ hw
        have any : (nl && !P.divides w s || decide ((Token.source s m.st.i).text = [0x7D])) = true ↔
            (nl = true ∧ ¬ Divides G P.L.U nt mask src ts s ∨ (Token.source s m.st.i).text = [0x7D]) := by
          rw [← h.divides ok hA]; simp
        have paren : decide (w.ts.head?.map Token.text = some [0x29]) = true ↔
            ts.getLast?.map Token.text = some [0x29] := by rw [h.head]; simp
        split
        · rename_i hc
          rw [h.lastStop]
          obtain ⟨q₁, q₂⟩ := push_spec ok hA h (semiTerms_gives ok ts
            (!(nl && !P.divides w s || decide ((Token.source s m.st.i).text = [0x7D]))) (EcmaParse.lastStop ts) s)
          -- the only token that can follow is this semicolon
          have only : ∀ k', Follows G P.L.U nt mask src ts k' → k' =
              .semicolon (!(nl && !P.divides w s || decide ((Token.source s m.st.i).text = [0x7D])))
                (EcmaParse.lastStop ts) s := by
            intro k' hk
            cases hk with
            | token hg' h' al =>
              rw [← GoalAfter.unique hg hg'] at h'
              obtain ⟨_, rfl, rfl⟩ := (n₁ _ _ _).mp h'; exact absurd al na
            | semicolon hg' h' _ hc' _ =>
              rw [← GoalAfter.unique hg hg'] at h'
              obtain ⟨e₁, e₂, e₃⟩ := (n₁ _ _ _).mp h'
              rw [e₁, e₂, e₃] at hc'
              rw [any.mpr hc', e₂]; rfl
            | doWhile hg' h' _ hc' _ _ =>
              rw [← GoalAfter.unique hg hg'] at h'
              obtain ⟨e₁, e₂, e₃⟩ := (n₁ _ _ _).mp h'
              rw [e₁, e₂, e₃] at hc'
              have : (nl && !P.divides w s || decide ((Token.source s m.st.i).text = [0x7D])) = false := by
                cases hb : (nl && !P.divides w s || decide ((Token.source s m.st.i).text = [0x7D])) with
                | false => rfl
                | true => exact absurd (any.mp hb) hc'
              rw [this, e₂]; rfl
          split
          · rename_i w' hw'
            obtain ⟨h', al⟩ := q₁ w' hw'
            refine (ih h' (.snoc hr ?_)).step only more
            cases hb : (nl && !P.divides w s || decide ((Token.source s m.st.i).text = [0x7D])) with
            | true =>
              rw [hb] at al
              exact .semicolon hg next na (any.mp hb) al
            | false =>
              rw [hb] at al hc
              refine .doWhile hg next na (fun h => ?_) (paren.mp (by simpa using hc)) al
              rw [any.mpr h] at hb; cases hb
          · trivial
          · trivial
          · rename_i hw'
            refine over (fun k' hk => ?_) _
            have na' := q₂ hw'
            rw [← only k' hk] at na'
            cases hk with
            | token hg' h' al =>
              rw [← GoalAfter.unique hg hg'] at h'
              obtain ⟨_, e₂, e₃⟩ := (n₁ _ _ _).mp h'
              rw [e₂, e₃] at al; exact na al
            | semicolon _ _ _ _ al => exact na' al
            | doWhile _ _ _ _ _ al => exact na' al
        · rename_i hc
          refine over (fun k' hk => ?_) _
          cases hk with
          | token hg' h' al =>
            rw [← GoalAfter.unique hg hg'] at h'
            obtain ⟨_, rfl, rfl⟩ := (n₁ _ _ _).mp h'; exact na al
          | semicolon hg' h' _ hc' _ =>
            rw [← GoalAfter.unique hg hg'] at h'
            obtain ⟨e₁, e₂, e₃⟩ := (n₁ _ _ _).mp h'
            rw [e₁, e₂, e₃] at hc'
            exact hc (by rw [any.mpr hc']; rfl)
          | doWhile hg' h' _ _ hc' _ =>
            exact hc (by rw [paren.mpr hc', Bool.or_true])

/-- A parse starts right. -/
theorem start_spec (ok : P.Ok G) {c : Lexer.Goal} (hc : P.LooksFor P.divTokens g₀ c) {w : Work}
    (h : P.start? A c src = .ok w) : Right G P g₀ A src [] w := by
  simp only [start?] at h
  split at h
  · cases h
  · cases h
  · rename_i ahead held hl
    obtain ⟨hx, hheld⟩ := look_spec ok hc hl
    split at h
    · cases h
    · cases h
    · rename_i st hs
      cases h
      obtain ⟨right, hi⟩ := St.init_right (I := inputOf G P g₀ src []) ok.engine
        (fun c ks => by rw [hheld c]; rfl) hs
      exact ⟨rfl, right, hi, rfl, hx⟩

/-- What `run` answers is right. -/
theorem run_spec (ok : P.Ok G) {o : Outcome} (h : P.run nt mask src = some o) :
    Answers G P.L.U nt mask src [] o := by
  simp only [run] at h
  split at h
  · cases h
  · rename_i A hA
    simp only [Option.some.injEq] at h
    split at h
    · subst h; trivial
    · subst h; trivial
    · rename_i w hw
      rw [← h]
      exact loop_spec ok hA _ (start_spec ok (ok.start nt) hw) .nil

end Parser

/-- What is asked of a function that parses: a tree that it returns is the parse of the source, and the only one. -/
def Parse.Sound (G : Prods) (U : Unicode) (run : Name → Nat → List Ch → Option Outcome) : Prop :=
  ∀ {nt : Name} {mask : Nat} {src : List Ch} {ts : List Token} {t : Raw}, run nt mask src = some (.tree ts t) →
    IsParse G U nt mask src ts t ∧ ∀ ts' t', IsParse G U nt mask src ts' t' → ts' = ts ∧ t' = t

/-- And: a source for which it reports a syntax error has no parse. -/
def Parse.Refuses (G : Prods) (U : Unicode) (run : Name → Nat → List Ch → Option Outcome) : Prop :=
  ∀ {nt : Name} {mask n : Nat} {src : List Ch}, run nt mask src = some (.syntaxError n) → ∀ ts t, ¬ IsParse G U nt mask src ts t

/-- And: a source of less than 2 ^ 62 code points that has a parse as one of the goal symbols `goals` gets it, unless a nonterminal
has two derivations over the same text. -/
def Parse.Complete (G : Prods) (U : Unicode) (goals : Name → Nat → Prop) (run : Name → Nat → List Ch → Option Outcome) : Prop :=
  ∀ {nt : Name} {mask : Nat} {src : List Ch} {ts : List Token} {t : Raw}, IsParse G U nt mask src ts t → goals nt mask →
    src.length < 2 ^ 62 → run nt mask src = some (.tree ts t) ∨ run nt mask src = some .ambiguous

/-- spec 015 FR2, FR15: a tree that the parser returns is the parse of the source, and the only one. -/
theorem Parse.sound {G : Prods} {P : Parser} (ok : P.Ok G) : Parse.Sound G P.L.U P.run := by
  intro nt mask src ts t h
  obtain ⟨h₁, h₂⟩ := Parser.run_spec ok h
  exact ⟨Parser.parseFrom_nil.mp h₁, fun ts' t' h => h₂ ts' t' (Parser.parseFrom_nil.mpr h)⟩

/-- spec 015 FR2: when the parser reports a syntax error, the source has no parse. -/
theorem Parse.refuses {G : Prods} {P : Parser} (ok : P.Ok G) : Parse.Refuses G P.L.U P.run := by
  intro nt mask n src h ts t h'
  exact Parser.run_spec ok h ts t (Parser.parseFrom_nil.mpr h')

end EcmaParse
