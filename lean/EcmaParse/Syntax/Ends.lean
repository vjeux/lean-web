import EcmaParse.Engine.Twice
import EcmaParse.Syntax.AgainCorrect

/-!
# The parser has an answer for every source

`Parser.run_ends`: the parser does not end at `limit` for a source of less than 2 ^ 62 code points, so `Parse.complete`: it
returns the parse of a source that has one, or stops with `ambiguous`. Each token takes a code point, and
at most one semicolon is inserted at one place, so the loop has fuel enough; and the engine meets no limit where its tables can index
the tokens.
-/

namespace EcmaParse
open Ecma Ecma.Notation

/-- `T` is about the semicolons and the `}` of the parser's grammar. -/
structure Twice.For (T : Twice) (P : Parser) : Prop where
  holds : T.Holds P.C
  semis : ∀ a s, P.X.elems[a]? = some (.semi s) → s ≠ .never → T.semis.testBit a = true
  brace : P.X.elems[T.brace]? = some (.word [0x7D])

/-- The sets of `Twice` for a parser. -/
def Twice.of (P : Parser) : Twice :=
  let es := number 0 P.X.elems
  find P.C (P.X.size + P.X.texts.length)
    ((Parser.semiElems es).foldl (fun m e => if e.2 = .never then m else m ||| 1 <<< e.1) 0)
    (((es.find? fun e => decide (e.2 = .word [0x7D])).map (·.1)).getD 0) 64

/-- Whether `T.For P`. -/
def Twice.checkFor (T : Twice) (P : Parser) : Bool :=
  T.check P.C && P.semis.all (fun e => decide (e.2 = .never) || hasBit T.semis e.1) &&
    decide (P.X.elems[T.brace]? = some (.word [0x7D]))

theorem Twice.For.of_check {G : Prods} {P : Parser} {T : Twice} (ok : P.Ok G) (h : T.checkFor P = true) : T.For P := by
  simp only [Twice.checkFor, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h₁, h₂⟩, h₃⟩ := h
  refine ⟨T.holds_of_check h₁, fun a s ha hs => ?_, h₃⟩
  have := List.all_eq_true.mp h₂ (a, s) (by rw [ok.fields.2.1, Parser.mem_semiElems]; exact Parser.mem_elems.mpr ha)
  simpa [hs, hasBit_eq] using this

/-- Whether `nt` with the parameters `mask` is a goal symbol of `P` after which no `}` may come. Those of a class body are not: they
would go on with inserted semicolons for ever. -/
def Twice.isGoal (T : Twice) (P : Parser) (nt : Name) (mask : Nat) : Bool :=
  match P.X.instId nt mask with
  | some A => !hasBit T.closes A
  | none => false

theorem Twice.isGoal_spec {T : Twice} {P : Parser} {nt : Name} {mask A : Nat} (h : T.isGoal P nt mask = true)
    (hA : P.X.instId nt mask = some A) : T.closes.testBit A = false := by
  simpa [Twice.isGoal, hA, hasBit_eq] using h

namespace Parser
variable {G : Prods} {P : Parser} {nt g₀ : Name} {mask A : Nat} {src : List Ch} {T : Twice}

/-- 0 after an inserted semicolon, and 1 where one can be inserted. -/
def spare (w : Work) : Nat :=
  match w.ts with
  | .semicolon _ _ _ :: _ => 0
  | _ => 1

theorem spare_le (w : Work) : spare w ≤ 1 := by unfold spare; split <;> decide

/-- Where the last token is an inserted semicolon and another one is allowed, a `}` is allowed too. -/
theorem brace_fits (ok : P.Ok G) (ht : T.For P) (hc : T.closes.testBit A = false) {ts : List Token} {w : Work}
    (h : Right G P g₀ A src ts w) (hs : spare w = 0) {d : Bool} {pos : Nat} {r : List Ch}
    (hf : Fits G P g₀ src ts w (.semicolon d pos r)) {s : List Ch} {n : Nat} (hk : (Token.source s n).text = [0x7D]) :
    Fits G P g₀ src ts w (.source s n) := by
  -- the tokens end with a semicolon
  obtain ⟨ts₀, d₀, p₀, r₀, rfl⟩ : ∃ ts₀ d₀ p₀ r₀, ts = ts₀ ++ [.semicolon d₀ p₀ r₀] := by
    unfold spare at hs
    split at hs
    · rename_i d₀ p₀ r₀ ks hw
      refine ⟨ks.reverse, d₀, p₀, r₀, ?_⟩
      rw [← List.reverse_reverse ts, ← h.toks, hw, List.reverse_cons]
    · cases hs
  -- what an inserted semicolon is
  have semi : ∀ {ts : List Token} {d : Bool} {p : Nat} {r : List Ch} {a : Nat} {t : Raw},
      (inputOf G P g₀ src (ts ++ [.semicolon d p r])).term ts.length a t → T.semis.testBit a = true := by
    intro ts d p r a t h
    obtain ⟨e, he, hk⟩ := term_last.mp h
    cases e with
    | semi s =>
      refine ht.semis a s he fun hs => ?_
      subst hs
      rcases hk.1 with h | ⟨h, _⟩ <;> cases h
    | _ => cases hk
  obtain ⟨a, t, ha, hp⟩ := hf
  have hp := (h.st.permits_iff ok.engine a).mp hp
  have hi : w.st.i = ts₀.length + 1 := by rw [h.i]; simp
  rw [hi] at hp
  have := Twice.brace_spec ht.holds ok.engine (fun B hB => by rw [List.mem_singleton.mp hB]; exact hc)
    (fun a r h => semi h) (semi ha) hp
  exact ⟨T.brace, _, term_last.mpr ⟨_, ht.brace, hk, rfl⟩, (h.st.permits_iff ok.engine _).mpr (by rw [hi]; exact this)⟩

theorem push_ends (ok : P.Ok G) {ts : List Token} {w : Work} (h : Right G P g₀ A src ts w) {k : Token} {terms : Tok}
    (gives : Engine.Gives P.C (inputOf G P g₀ src (ts ++ [k])) [A] ts.length terms) (hr : k.rest.length < 2 ^ 63)
    (hi : ts.length < 2 ^ 63) : P.push w k terms ≠ some .limit := by
  have st := h.snoc ok k
  simp only [push]
  split
  · rename_i ahead held hl
    obtain ⟨_, hheld⟩ := look_spec ok ok.looks.1 hl
    have ends := St.feed_ends ok.engine ok.compiled.tame st (by rw [h.i]; exact gives) (zw := fun c _ => held.contains c) (fun c ks => by
      rw [hheld c, h.i]
      simp only [inputOf, Tables.input, tokenReading, restAt_last]; rfl) (by rw [h.i]; exact hi)
    split
    · exact nofun
    · exact nofun
    · exact nofun
    · rename_i hf; exact absurd hf ends
  · exact nofun
  · rename_i hl; exact absurd hl (look_ends ok ok.looks.1 hr)

theorem nextToken_ends (ok : P.Ok G) {ts : List Token} {w : Work} (h : Right G P (start nt) A src ts w)
    (hl : w.rest.length < 2 ^ 63) : P.nextToken (startsScript nt) w ≠ .limit := by
  obtain ⟨_, l₂, l₃, l₄, _⟩ := ok.looks
  have read : ∀ {gN : Name} {g : Lexer.Goal} {skip : List Nat}, P.LooksFor (readable P.toks skip) gN g →
      P.next g w.rest (P.firstGoalOf (startsScript nt) w g) w.rest false true ≠ .limit := by
    intro gN g skip hg
    have hc : P.LooksFor (readable P.toks skip) (firstGoal nt ts.length gN) (P.firstGoalOf (startsScript nt) w g) := by
      have : ts.isEmpty = Nat.beq ts.length 0 := by cases ts <;> rfl
      rw [firstGoalOf, h.isEmpty, this]
      exact ok.first nt _ hg fun _ => readable_all
    exact next_ends ok hg _ hc (Nat.le_refl _) hl
  simp only [nextToken]
  split
  · exact nofun
  · split
    · exact read l₃
    · exact read l₂
    · exact read l₄
    · exact nofun

/-- Where a line terminator was skipped, less of the source is left. -/
theorem _root_.EcmaParse.Skip.length_lt {U : Unicode} {g c c' : Name} {cs cs' : List Ch} (h : Skip G U g c cs true cs' c')
    (hne : cs' ≠ []) : cs'.length < cs.length := by
  generalize hb : true = b at h
  cases h with
  | none => cases hb
  | more hl _ hs =>
    have h₁ := hs.length_le
    have h₂ := List.length_pos_iff.mpr hne
    have h₃ := hl.1
    rw [List.length_drop] at h₁; omega

/-- An outcome that is no limit, and no tree of more tokens than the tables can index. -/
def Small : Outcome → Prop
  | .limit => False
  | .tree ts _ => ts.length ≤ 2 ^ 63
  | _ => True

/-- The loop has fuel for two steps at each code point and one more, and does not meet the end of the tables. -/
theorem loop_ends (ok : P.Ok G) (ht : T.For P) (hA : P.X.instId nt mask = some A) (hc : T.closes.testBit A = false) :
    ∀ (f : Nat) {ts : List Token} {w : Work}, Right G P (start nt) A src ts w → 2 * w.rest.length + spare w < f →
      ts.length + 2 * w.rest.length + spare w < 2 ^ 63 → Small (P.loop A (startsScript nt) f w) := by
  intro f
  induction f with
  | zero => intro ts w _ h _; omega
  | succ f ih =>
    intro ts w h hf hn
    have le := spare_le w
    simp only [loop]
    split
    · trivial
    · rename_i hx; exact absurd hx (nextToken_ends ok h (by omega))
    · trivial
    · -- the end of the source
      split
      · simp only [Small, List.length_reverse, h.toks]; omega
      · have semi := semiTerms_gives (A := A) (src := src) (g₀ := start nt) ok ts false w.lastStop []
        have ends := push_ends ok h semi (Nat.two_pow_pos 63) (by omega)
        split
        · rename_i w' hw
          split
          · have h' := ((push_fits ok h semi).1 w' hw).1
            simp only [Small, List.length_reverse, h'.toks, List.length_append, List.length_singleton]; omega
          · trivial
        · trivial
        · rename_i hp; exact absurd hp ends
        · trivial
    · rename_i nl s m any hx
      obtain ⟨g, others, _, hn', all⟩ := nextToken_spec ok hA h hx
      obtain ⟨b, c', g', goals, hs, hb, hne, _, _, _, hm, _⟩ := id hn'
      obtain ⟨l₁, l₂⟩ := NextIs.length_le hn'
      rw [← h.rest] at l₁ hs
      have hr : (Token.source s m.st.i).rest = m.rest := hm.rest.symm
      have gives := token_gives ok h hm (all _ _ _ _ rfl)
      have ends := push_ends ok h gives (by rw [hr]; omega) (by omega)
      obtain ⟨p₁, p₂⟩ := push_fits ok h gives
      split
      · rename_i w' hw
        obtain ⟨h', _⟩ := p₁ w' hw
        have hw' : w'.rest = m.rest := by rw [h'.rest, List.length_append]; exact (restAt_last ts _).trans hr
        have le' := spare_le w'
        exact ih h' (by rw [hw']; omega) (by rw [hw', List.length_append]; simp only [List.length_singleton]; omega)
      · trivial
      · rename_i hp; exact absurd hp ends
      · -- an offending token
        rename_i hw
        split
        · rename_i hany
          have semi := semiTerms_gives (A := A) (src := src) (g₀ := start nt) ok ts
            (!(nl && !P.divides w s || decide ((Token.source s m.st.i).text = [0x7D]))) w.lastStop s
          have ends := push_ends ok h semi (show s.length < 2 ^ 63 by omega) (by omega)
          obtain ⟨q₁, _⟩ := push_fits ok h semi
          split
          · rename_i w' hw'
            obtain ⟨h', fits⟩ := q₁ w' hw'
            have hw'' : w'.rest = s := by rw [h'.rest, List.length_append]; exact restAt_last ts _
            have hs' : spare w' = 0 := by unfold spare; rw [h'.toks, List.reverse_append]; rfl
            -- either less of the source is left, or no semicolon was inserted here
            have less : 2 * s.length < 2 * w.rest.length + spare w := by
              cases hsp : spare w with
              | succ n => omega
              | zero =>
                have last : decide (w.ts.head?.map Token.text = some [0x29]) = false := by
                  unfold spare at hsp
                  split at hsp
                  · rename_i hw; rw [hw]; rfl
                  · cases hsp
                rw [last, Bool.or_false, Bool.or_eq_true] at hany
                rcases hany with hnl | hbr
                · have hnl : nl = true := by simp only [Bool.and_eq_true] at hnl; exact hnl.1
                  rw [hnl] at hb
                  rw [Bool.false_or] at hb; subst hb
                  have := hs.length_lt hne; omega
                · exact absurd (brace_fits ok ht hc h hsp fits (of_decide_eq_true hbr)) (p₂ hw)
            exact ih h' (by rw [hw'', hs']; omega) (by
              rw [hw'', hs', List.length_append]; simp only [List.length_singleton]; omega)
          · trivial
          · rename_i hp; exact absurd hp ends
          · trivial
        · trivial

theorem start_ends (ok : P.Ok G) {c : Lexer.Goal} (hc : P.LooksFor P.divTokens g₀ c) (hl : src.length < 2 ^ 63) :
    P.start? A c src ≠ .limit := by
  simp only [start?]
  split
  · exact nofun
  · rename_i h; exact absurd h (look_ends ok hc hl)
  · rename_i ahead held hh
    obtain ⟨_, hheld⟩ := look_spec ok hc hh
    have ends := St.init_ends (I := inputOf G P g₀ src []) (goals := [A]) ok.engine ok.compiled.tame
      (zw := fun c _ => held.contains c) (fun c ks => by rw [hheld c]; rfl)
    split
    · exact nofun
    · rename_i h; exact absurd h ends
    · exact nofun

/-- `run` ends at no limit for a source of less than 2 ^ 62 code points, and its trees have no more tokens than the tables can
index. -/
theorem run_ends (ok : P.Ok G) (ht : T.For P) (hc : ∀ A, P.X.instId nt mask = some A → T.closes.testBit A = false)
    (hl : src.length < 2 ^ 62) {o : Outcome} (h : P.run nt mask src = some o) : Small o := by
  unfold run at h
  split at h
  · cases h
  · rename_i A hA
    simp only [Option.some.injEq] at h
    split at h
    · subst h; trivial
    · rename_i hs; exact absurd hs (start_ends ok (ok.start nt) (by omega))
    · rename_i w hw
      have hw := start_spec ok (ok.start nt) hw
      have hr : w.rest = src := hw.rest
      have le := spare_le w
      rw [← h]
      exact loop_ends ok ht hA (hc A hA) _ hw (by rw [hr]; omega) (by rw [hr]; simp only [List.length_nil]; omega)

/-! ## Tokens that are parsed again -/

/-- How much of the source there is from a token on. -/
def _root_.EcmaParse.Token.left : Token → Nat
  | .source s _ => s.length
  | .semicolon _ _ rest => rest.length

theorem _root_.EcmaParse.Token.rest_le (k : Token) : k.rest.length ≤ k.left := by
  cases k with
  | source s n => simp only [Token.rest, Token.left, List.length_drop]; omega
  | semicolon => exact Nat.le_refl _

theorem restAt_le {ts : List Token} {n : Nat} (hs : src.length ≤ n) (h : ∀ k ∈ ts, k.left ≤ n) (j : Nat) :
    (restAt src ts j).length ≤ n := by
  cases j with
  | zero => exact hs
  | succ j =>
    simp only [restAt]
    split
    · rename_i k hk; exact Nat.le_trans k.rest_le (h k (List.mem_of_getElem? hk))
    · exact Nat.zero_le _

/-- The tokens that a source is read as are parts of it. -/
theorem _root_.EcmaParse.Reads.left_le {U : Unicode} {ts : List Token} (h : Reads G U nt mask src ts) :
    ∀ k ∈ ts, k.left ≤ src.length := by
  induction h with
  | nil => intro k hk; cases hk
  | @snoc ts k hr hf ih =>
    have part : ∀ {g c : Name} {nl : Bool} {s : List Ch} {n : Nat}, NextToken G U g c (restAt src ts ts.length) nl s n →
        s.length ≤ src.length := by
      rintro g c nl s n ⟨_, hs, _⟩
      exact Nat.le_trans hs.length_le (restAt_le (Nat.le_refl _) ih _)
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact ih x hx
    · rw [List.mem_singleton.mp hx]
      cases hf with
      | token _ h _ => exact part h
      | semicolon _ h _ _ _ => exact part h
      | doWhile _ h _ _ _ _ => exact part h

/-- The same for the tokens of a parse, which can have one more semicolon at the end. -/
theorem _root_.EcmaParse.IsParse.left_le {U : Unicode} {ts : List Token} {t : Raw} (h : IsParse G U nt mask src ts t) :
    ∀ k ∈ ts, k.left ≤ src.length := by
  cases h with
  | whole hr _ _ => exact hr.left_le
  | semicolon hr _ _ _ =>
    intro k hk
    rcases List.mem_append.mp hk with hk | hk
    · exact hr.left_le k hk
    · rw [List.mem_singleton.mp hk]; exact Nat.zero_le _

theorem termsOf_ends (ok : P.Ok G) (s : St) (k : Token) (hk : k.left < 2 ^ 63) : P.termsOf s k ≠ .limit := by
  cases k with
  | semicolon => exact nofun
  | source src n =>
    simp only [termsOf]
    split
    · exact nofun
    · exact nofun
    · exact nofun
    · rename_i h; exact absurd h (Lexer.exactly_ends ok.lexer hk)

theorem readTokens_ends (ok : P.Ok G) : ∀ (ks : List Token) {ts : List Token} {w : Work}, Right G P g₀ A src ts w →
    (∀ k ∈ ks, k.left < 2 ^ 63) → ts.length + ks.length ≤ 2 ^ 63 → P.readTokens ks w ≠ .limit := by
  intro ks
  induction ks with
  | nil => intro ts w _ _ _; exact nofun
  | cons k ks ih =>
    intro ts w h hk hn
    have hk₀ := hk k List.mem_cons_self
    simp only [List.length_cons] at hn
    simp only [readTokens]
    split
    · rename_i terms ht
      have gives := termsOf_gives ok h ht
      have ends := push_ends ok h gives (Nat.lt_of_le_of_lt k.rest_le hk₀) (by omega)
      split
      · exact nofun
      · rename_i w' hw
        exact ih ((push_fits ok h gives).1 w' hw).1 (fun k hm => hk k (List.mem_cons_of_mem _ hm))
          (by simp only [List.length_append, List.length_singleton]; omega)
      · exact nofun
      · rename_i hp; exact absurd hp ends
    · exact nofun
    · rename_i ht; exact absurd ht (termsOf_ends ok _ k hk₀)

/-- Tokens that the tables can index are parsed again without a limit. -/
theorem again_ends (ok : P.Ok G) {c : Lexer.Goal} (hc : P.LooksFor P.divTokens g₀ c) (hs : src.length < 2 ^ 63) {ts : List Token}
    (hk : ∀ k ∈ ts, k.left < 2 ^ 63) (hn : ts.length ≤ 2 ^ 63) : P.again nt mask c src ts ≠ some .limit := by
  simp only [again]
  split
  · exact nofun
  · simp only [ne_eq, Option.some.injEq]
    split
    · exact nofun
    · rename_i h; exact absurd h (start_ends ok hc hs)
    · rename_i w hw
      have ends := readTokens_ends ok ts (start_spec (A := _) ok hc hw) hk (by simpa using hn)
      split
      · exact nofun
      · rename_i h; exact absurd h ends
      · exact nofun
      · exact nofun

end Parser

/-- spec 015 FR3: when the source has a parse, the parser returns it, unless it stops with `ambiguous`. -/
theorem Parse.complete {G : Prods} {P : Parser} {T : Twice} (ok : P.Ok G) (semis : T.For P) :
    Parse.Complete G P.L.U (fun nt mask => T.isGoal P nt mask = true) P.run := by
  intro nt mask src ts t h goal hl
  cases ho : P.run nt mask src with
  | none =>
    unfold Parser.run at ho
    split at ho
    · rename_i hn; simp [Twice.isGoal, hn] at goal
    · cases ho
  | some o =>
    cases o with
    | tree ts' t' => obtain ⟨rfl, rfl⟩ := (Parse.sound ok ho).2 ts t h; exact .inl rfl
    | syntaxError n => exact absurd h (Parse.refuses ok ho ts t)
    | ambiguous => exact .inr rfl
    | limit => exact (Parser.run_ends ok semis (fun _ => Twice.isGoal_spec goal) hl ho).elim

end EcmaParse
