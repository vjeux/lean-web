import Wasm.Steps.BulkArrays

/-!
# Blocks, and branches that ask something

(spec 016 FR16)
-/

namespace Wasm.Machine

open Steps Types

variable {H : Host} {P : Profile} {c : Config}

/-- **One rule, and then something else**: where the only rule for the instruction leaves the values `ws` and gives `o`, the machine's answer is the one that it has there. -/
theorem does_one {P : Choices} {i : Instr} (p : Plain i) {ws vs : List Val} {z' : State} {o : List Instr} (e : c.frame.vals = vs.reverse ++ ws) (r : Redex H P c.state vs i z' o)
    (only : ∀ ws' vs' z'' o', c.frame.vals = vs'.reverse ++ ws' → Redex H P c.state vs' i z'' o' → ws' = ws ∧ z'' = z' ∧ o' = o) {answer : Option Next}
    (h : Reaches H P (inCallers z'.store c.frame.arity z'.frame c.callers (inBlocks c.frame.blocks (valueCode ws.reverse ++ (o ++ c.frame.code)))) answer) (later : Later answer) : Does H P (c.taking i) answer := by
  have some_ : ∃ ws vs z' o, c.frame.vals = vs.reverse ++ ws ∧ Redex H P c.state vs i z' o := ⟨ws, vs, z', o, e, r⟩
  refine h.behind ⟨⟨_, (taking_step p some_ _).mpr ⟨ws, vs, z', o, e, r, rfl⟩⟩, fun D s => ?_⟩ later
  obtain ⟨ws', vs', z'', o', e', r', rfl⟩ := (taking_step p some_ _).mp s
  obtain ⟨rfl, rfl, rfl⟩ := only _ _ _ _ e' r'
  exact .here

/-- No rule at all. -/
theorem does_nothing {P : Choices} {i : Instr} (p : Plain i) (no : ∀ ws vs z' o, c.frame.vals = vs.reverse ++ ws → ¬ Redex H P c.state vs i z' o) : Does H P (c.taking i) none := ⟨_, .here, no_rule_stays p no⟩

/-- A trap where the instruction stands. -/
theorem does_trap (why : Trap) (ws : List Val) : Does H P.choices (inCallers c.state.store c.frame.arity c.state.frame c.callers (inBlocks c.frame.blocks (valueCode ws ++ ([.TRAP] ++ c.frame.code)))) (c.trap why) := by
  obtain ⟨f, g⟩ := config_traps (H := H) (P := P.choices) c
  exact ⟨f, (Goes.trans (goes_inCallers (goes_inBlocks (leaves_rest (.inl rfl) _ _))) g).must⟩

/-! ## The type of a block -/

theorem blocktype_iff (t : TypesOf c.frame.home) {bt : BlockType} {m n : Nat} : blockShape c.frame.home bt = some (m, n) ↔
    ∃ ts us, ts.length = m ∧ us.length = n ∧ Spec.blocktype_ c.state bt = some ⟨ts, [], us⟩ := by
  cases bt with
  | RESULT t? =>
    constructor
    · intro h; cases h; exact ⟨[], t?.toList, rfl, by cases t? <;> rfl, rfl⟩
    · rintro ⟨ts, us, rfl, rfl, h⟩
      have h : some (InstrType.mk [] [] t?.toList) = some ⟨ts, [], us⟩ := h
      cases h; show some _ = some _; cases t? <;> rfl
  | IDX x =>
    have source : ∀ {ts us}, Spec.blocktype_ c.state (.IDX x) = some ⟨ts, [], us⟩ ↔ ∃ dt, Spec.type c.state x = some dt ∧ Spec.Expand dt (.FUNC ts us) := by
      intro ts us
      show ((Spec.type c.state x).bind fun dt => (Spec.unrolldt dt).bind fun st => match st with | .SUB _ _ (.FUNC ts us) => some (InstrType.mk ts [] us) | _ => none) = _ ↔ _
      simp only [Option.bind_eq_some_iff]
      constructor
      · rintro ⟨dt, h₁, st, h₂, h₃⟩
        obtain ⟨f, tus, ct⟩ := st
        cases ct with
        | FUNC ts' us' => cases h₃; exact ⟨dt, h₁, .mk h₂⟩
        | _ => cases h₃
      · rintro ⟨dt, h₁, ⟨h₂⟩⟩
        exact ⟨dt, h₁, _, h₂, rfl⟩
    unfold blockShape
    simp only
    constructor
    · intro h
      cases e : c.frame.home.shapes[x.toNat]? with
      | none => rw [e] at h; cases h
      | some ct =>
        rw [e] at h
        cases ct with
        | FUNC ts us => cases h; exact ⟨ts, us, rfl, rfl, source.mpr ((stands_iff t).mp e)⟩
        | _ => cases h
    · rintro ⟨ts, us, rfl, rfl, h⟩
      rw [(stands_iff t).mpr (source.mp h)]

/-! ## Into a block -/

theorem wraps_one (a : Around) (l : List Instr) : wraps [a] l = [a.wrap l] := rfl

/-- **Into a block**: where the rules take as many values as its type has parameters and put a label around them and its instructions. -/
theorem does_enter {P : Choices} {i : Instr} (p : Plain i) {again body : List Instr} {handler : Handler} {arity : Nat × Nat → Nat} {m n : Nat}
    (rule : ∀ vs z' o, Redex H P c.state vs i z' o ↔ vs.length = m ∧ z' = c.state ∧ o = wraps (Block.around ⟨arity (m, n), again, [], [], handler⟩) (valueCode vs ++ body)) : Does H P (c.taking i) (enter c m (arity (m, n)) again body handler) := by
  show Does H P (c.taking i) ((split m c.frame.vals).bind fun q => some (.step { c with frame := { c.frame with blocks := ⟨arity (m, n), again, q.2, c.frame.code, handler⟩ :: c.frame.blocks, vals := q.1, code := body } }))
  cases s : split m c.frame.vals with
  | none =>
    refine does_nothing p fun ws vs z' o e r => ?_
    have := split_iff.mpr ⟨e, show vs.reverse.length = m by rw [List.length_reverse, ((rule _ _ _).mp r).1]⟩
    rw [s] at this; cases this
  | some q =>
    obtain ⟨taken, below⟩ := q
    obtain ⟨e, l⟩ := split_iff.mp s
    simp only [Option.bind_some]
    refine does_one p (ws := below) (vs := taken.reverse) (by rw [List.reverse_reverse]; exact e) ((rule _ _ _).mpr ⟨by rw [List.length_reverse, l], rfl, rfl⟩) (fun ws' vs' z' o e' r => ?_) ?_ trivial
    · obtain ⟨l', rfl, rfl⟩ := (rule _ _ _).mp r
      have := split_iff.mpr ⟨e', show vs'.reverse.length = m by rw [List.length_reverse, l']⟩
      cases s.symm.trans this
      rw [List.reverse_reverse]; exact ⟨rfl, rfl, rfl⟩
    · show Must H P _ _
      refine (congrArg (Must H P _) ?_).mp .here
      rfl

/-- The machine's answer for a block whose type it looks up first. -/
theorem does_block {P : Choices} {i : Instr} (p : Plain i) {bt : BlockType} {again body : List Instr} {handler : Handler} {arity : Nat × Nat → Nat}
    (shaped : ∀ vs z' o, Redex H P c.state vs i z' o → ∃ m n, blockShape c.frame.home bt = some (m, n) ∧ vs.length = m ∧ z' = c.state ∧ o = wraps (Block.around ⟨arity (m, n), again, [], [], handler⟩) (valueCode vs ++ body))
    (rule : ∀ vs m n, blockShape c.frame.home bt = some (m, n) → vs.length = m → Redex H P c.state vs i c.state (wraps (Block.around ⟨arity (m, n), again, [], [], handler⟩) (valueCode vs ++ body))) :
    Does H P (c.taking i) ((blockShape c.frame.home bt).bind fun q => enter c q.1 (arity q) again body handler) := by
  cases s : blockShape c.frame.home bt with
  | none => exact does_nothing p fun ws vs z' o _ r => by obtain ⟨_, _, h, _⟩ := shaped _ _ _ r; rw [s] at h; cases h
  | some q =>
    obtain ⟨m, n⟩ := q
    refine does_enter p (arity := arity) fun vs z' o => ⟨fun r => ?_, ?_⟩
    · obtain ⟨_, _, h, l, e, e'⟩ := shaped _ _ _ r
      cases s.symm.trans h; exact ⟨l, e, e'⟩
    · rintro ⟨l, rfl, rfl⟩; exact rule vs m n s l

theorem plain_block {bt : BlockType} {body : List Instr} : Plain (.BLOCK bt body) := ⟨rfl, by simp, fun b m => by cases b <;> simp [Around.wrap]⟩
theorem plain_loop {bt : BlockType} {body : List Instr} : Plain (.LOOP bt body) := ⟨rfl, by simp, fun b m => by cases b <;> simp [Around.wrap]⟩
theorem plain_try_table {bt : BlockType} {cs : List Catch} {body : List Instr} : Plain (.TRY_TABLE bt cs body) := ⟨rfl, by simp, fun b m => by cases b <;> simp [Around.wrap]⟩
theorem plain_try {bt : BlockType} {body : List Instr} {cs : List Clause} : Plain (.TRY bt body cs) := ⟨rfl, by simp, fun b m => by cases b <;> simp [Around.wrap]⟩
theorem plain_try_delegate {bt : BlockType} {body : List Instr} {l : LabelIdx} : Plain (.TRY_DELEGATE bt body l) := ⟨rfl, by simp, fun b m => by cases b <;> simp [Around.wrap]⟩
theorem plain_if {bt : BlockType} {one two : List Instr} : Plain (.IF_ELSE bt one two) := ⟨rfl, by simp, fun b m => by cases b <;> simp [Around.wrap]⟩

/-- spec 016 FR16: `block`. -/
theorem does_block_ (t : TypesOf c.frame.home) {bt : BlockType} {body : List Instr} : Does H P.choices (c.taking (.BLOCK bt body)) (exec P (.BLOCK bt body) c) := by
  have step : exec P (.BLOCK bt body) c = (blockShape c.frame.home bt).bind fun q => enter c q.1 q.2 [] body := by
    obtain ⟨s, ⟨ar, lo, ho, bl, va, co⟩, ca, de⟩ := c
    cases va with
    | nil => cases h : blockShape ho bt <;> (show (blockShape ho bt).bind _ = _; rw [h])
    | cons v va => cases h : blockShape ho bt <;> (show (blockShape ho bt).bind _ = _; rw [h])
  rw [step]
  refine does_block plain_block (arity := (·.2)) (handler := .none) (fun vs z' o r => ?_) fun vs m n shape l => ?_
  · cases r with | block l₁ l₂ l₃ type => exact ⟨_, _, (blocktype_iff t).mpr ⟨_, _, l₂, l₃, type⟩, l₁, rfl, rfl⟩
  · obtain ⟨ts, us, l₂, l₃, type⟩ := (blocktype_iff t).mp shape; exact .block l l₂ l₃ type

/-- spec 016 FR16: `loop`, whose label brings it back. -/
theorem does_loop (t : TypesOf c.frame.home) {bt : BlockType} {body : List Instr} : Does H P.choices (c.taking (.LOOP bt body)) (exec P (.LOOP bt body) c) := by
  have step : exec P (.LOOP bt body) c = (blockShape c.frame.home bt).bind fun q => enter c q.1 q.1 [.LOOP bt body] body := by
    obtain ⟨s, ⟨ar, lo, ho, bl, va, co⟩, ca, de⟩ := c
    cases va with
    | nil => cases h : blockShape ho bt <;> (show (blockShape ho bt).bind _ = _; rw [h])
    | cons v va => cases h : blockShape ho bt <;> (show (blockShape ho bt).bind _ = _; rw [h])
  rw [step]
  refine does_block plain_loop (arity := (·.1)) (handler := .none) (fun vs z' o r => ?_) fun vs m n shape l => ?_
  · cases r with | loop l₁ l₂ l₃ type => exact ⟨_, _, (blocktype_iff t).mpr ⟨_, _, l₂, l₃, type⟩, l₁, rfl, rfl⟩
  · obtain ⟨ts, us, l₂, l₃, type⟩ := (blocktype_iff t).mp shape; exact .loop l l₂ l₃ type

/-- spec 016 FR16: `try_table`, whose clauses are outside of its label. -/
theorem does_try_table (t : TypesOf c.frame.home) {bt : BlockType} {cs : List Catch} {body : List Instr} : Does H P.choices (c.taking (.TRY_TABLE bt cs body)) (exec P (.TRY_TABLE bt cs body) c) := by
  have step : exec P (.TRY_TABLE bt cs body) c = (blockShape c.frame.home bt).bind fun q => enter c q.1 q.2 [] body (.table cs) := by
    obtain ⟨s, ⟨ar, lo, ho, bl, va, co⟩, ca, de⟩ := c
    cases va with
    | nil => cases h : blockShape ho bt <;> (show (blockShape ho bt).bind _ = _; rw [h])
    | cons v va => cases h : blockShape ho bt <;> (show (blockShape ho bt).bind _ = _; rw [h])
  rw [step]
  refine does_block plain_try_table (arity := (·.2)) (handler := .table cs) (fun vs z' o r => ?_) fun vs m n shape l => ?_
  · cases r with | try_table l₁ l₂ l₃ type => exact ⟨_, _, (blocktype_iff t).mpr ⟨_, _, l₂, l₃, type⟩, l₁, rfl, rfl⟩
  · obtain ⟨ts, us, l₂, l₃, type⟩ := (blocktype_iff t).mp shape; exact .try_table l l₂ l₃ type

/-- spec 016 FR16: the legacy `try`, whose clauses are inside. -/
theorem does_try (t : TypesOf c.frame.home) {bt : BlockType} {body : List Instr} {cs : List Clause} : Does H P.choices (c.taking (.TRY bt body cs)) (exec P (.TRY bt body cs) c) := by
  have step : exec P (.TRY bt body cs) c = (blockShape c.frame.home bt).bind fun q => enter c q.1 q.2 [] body (.legacy cs) := by
    obtain ⟨s, ⟨ar, lo, ho, bl, va, co⟩, ca, de⟩ := c
    cases va with
    | nil => cases h : blockShape ho bt <;> (show (blockShape ho bt).bind _ = _; rw [h])
    | cons v va => cases h : blockShape ho bt <;> (show (blockShape ho bt).bind _ = _; rw [h])
  rw [step]
  refine does_block plain_try (arity := (·.2)) (handler := .legacy cs) (fun vs z' o r => ?_) fun vs m n shape l => ?_
  · cases r with | try_ l₁ l₂ l₃ type => exact ⟨_, _, (blocktype_iff t).mpr ⟨_, _, l₂, l₃, type⟩, l₁, rfl, rfl⟩
  · obtain ⟨ts, us, l₂, l₃, type⟩ := (blocktype_iff t).mp shape; exact .try_ l l₂ l₃ type

theorem does_try_delegate (t : TypesOf c.frame.home) {bt : BlockType} {body : List Instr} {l : LabelIdx} : Does H P.choices (c.taking (.TRY_DELEGATE bt body l)) (exec P (.TRY_DELEGATE bt body l) c) := by
  have step : exec P (.TRY_DELEGATE bt body l) c = (blockShape c.frame.home bt).bind fun q => enter c q.1 q.2 [] body (.delegate l) := by
    obtain ⟨s, ⟨ar, lo, ho, bl, va, co⟩, ca, de⟩ := c
    cases va with
    | nil => cases h : blockShape ho bt <;> (show (blockShape ho bt).bind _ = _; rw [h])
    | cons v va => cases h : blockShape ho bt <;> (show (blockShape ho bt).bind _ = _; rw [h])
  rw [step]
  refine does_block plain_try_delegate (arity := (·.2)) (handler := .delegate l) (fun vs z' o r => ?_) fun vs m n shape l => ?_
  · cases r with | try_delegate l₁ l₂ l₃ type => exact ⟨_, _, (blocktype_iff t).mpr ⟨_, _, l₂, l₃, type⟩, l₁, rfl, rfl⟩
  · obtain ⟨ts, us, l₂, l₃, type⟩ := (blocktype_iff t).mp shape; exact .try_delegate l l₂ l₃ type

theorem later_enter (c : Config) (m n : Nat) (again body : List Instr) (handler : Handler) : Later (enter c m n again body handler) := later_bind (o := split m c.frame.vals) fun _ _ => trivial

/-- What an instruction does that asks for an `i32`: where the rules have something for the number, the machine's answer is the one that it has there. -/
theorem does_ask {i : Instr} (p : Plain i) (o : Num_ .I32 → Option (List Instr))
    (only : ∀ vs z' o', Redex H P.choices c.state vs i z' o' → ∃ n : Num_ .I32, vs = [.CONST .I32 n] ∧ z' = c.state ∧ o n = some o') (has : ∀ n o', o n = some o' → Redex H P.choices c.state [.CONST .I32 n] i c.state o')
    {answer : List Val → Option Next} (nothing : ∀ vals, (∀ n vs, vals ≠ .CONST .I32 n :: vs) → answer vals = none) (none_ : ∀ n vs, o n = none → answer (.CONST .I32 n :: vs) = none) (later : ∀ vs, Later (answer vs))
    (h : ∀ n vs o', o n = some o' → Reaches H P.choices ((c.put vs).at_ (valueCode vs.reverse ++ (o' ++ c.frame.code))) (answer (.CONST .I32 n :: vs))) : Does H P.choices (c.taking i) (answer c.frame.vals) := by
  generalize e : c.frame.vals = vals
  cases top32 vals with
  | nat n vs =>
    cases r : o n with
    | none =>
      rw [none_ n vs r]
      refine does_nothing p fun ws vs' z' o' e' r' => ?_
      obtain ⟨n', rfl, _, h'⟩ := only _ _ _ r'
      rw [e] at e'; cases e'; rw [r] at h'; cases h'
    | some o' =>
      refine does_one p (ws := vs) (vs := [.CONST .I32 n]) e (has n o' r) (fun ws' vs' z'' o'' e' r' => ?_) (h n vs o' r) (later _)
      obtain ⟨n', rfl, rfl, h'⟩ := only _ _ _ r'
      rw [e] at e'; cases e'; cases r.symm.trans h'; exact ⟨rfl, rfl, rfl⟩
  | none_ no =>
    rw [nothing vals no]
    refine does_nothing p fun ws vs' z' o' e' r' => ?_
    obtain ⟨n', rfl, _, _⟩ := only _ _ _ r'
    rw [e] at e'; exact no n' ws e'

/-- A machine's answer only for an `i32`. -/
theorem answer_none {vals : List Val} {answer : Num_ .I32 → List Val → Option Next} (no : ∀ (n : Num_ .I32) (vs : List Val), vals ≠ .CONST .I32 n :: vs) : (match vals with | .CONST .I32 n :: vs => answer n vs | _ => none) = none := by
  rcases vals with _ | ⟨v, vs⟩
  · rfl
  · cases v with
    | CONST nt n => cases nt with
      | I32 => exact (no n vs rfl).elim
      | _ => rfl
    | _ => rfl

/-- spec 016 FR16: `if`. -/
theorem does_if (t : TypesOf c.frame.home) {bt : BlockType} {one two : List Instr} : Does H P.choices (c.taking (.IF_ELSE bt one two)) (exec P (.IF_ELSE bt one two) c) := by
  let answer : List Val → Option Next := fun vals => match vals with
    | .CONST .I32 n :: vs => (blockShape c.frame.home bt).bind fun q => enter (c.put vs) q.1 q.2 [] (if n.toNat ≠ 0 then one else two)
    | _ => none
  have step : exec P (.IF_ELSE bt one two) c = answer c.frame.vals := by
    obtain ⟨s, ⟨ar, lo, ho, bl, va, co⟩, ca, de⟩ := c
    cases top32 va with
    | nat n vs => cases h : blockShape ho bt <;> (show (blockShape ho bt).bind _ = (blockShape ho bt).bind _; rw [h])
    | none_ no =>
      rcases va with _ | ⟨v, vs⟩
      · rfl
      · cases v with
        | CONST nt n => cases nt with
          | I32 => exact (no n vs rfl).elim
          | _ => rfl
        | _ => rfl
  rw [step]
  refine does_ask plain_if (fun n => some [.BLOCK bt (if n.toNat ≠ 0 then one else two)]) (fun vs z' o r => ?_) (fun n o' e => ?_) (fun vals no => ?_) (fun n vs e => by cases e) (fun vals => ?_) (fun n vs o' e => ?_)
  · cases r with
    | if_true _ some_ => exact ⟨_, rfl, rfl, by rw [ite_eq_left some_]⟩
    | if_false _ zero => exact ⟨_, rfl, rfl, by rw [ite_eq_right (by simpa using zero)]⟩
  · cases e
    by_cases some_ : n.toNat ≠ 0
    · rw [ite_eq_left some_]; exact .if_true _ some_
    · rw [ite_eq_right some_]; exact .if_false _ (by simpa using some_)
  · exact answer_none no
  · simp only [answer]
    split
    · exact later_bind fun q _ => later_enter _ _ _ _ _ _
    · trivial
  · cases e
    have := does_block_ (H := H) (P := P) (c := c.put vs) t (bt := bt) (body := if n.toNat ≠ 0 then one else two)
    have same : exec P (.BLOCK bt (if n.toNat ≠ 0 then one else two)) (c.put vs) = answer (.CONST .I32 n :: vs) := by
      obtain ⟨s, ⟨ar, lo, ho, bl, va, co⟩, ca, de⟩ := c
      cases vs <;> cases h : blockShape ho bt <;> (show (blockShape ho bt).bind _ = (blockShape ho bt).bind _; rw [h])
    rw [same] at this; exact this.reaches

/-! ## Branches that ask something -/

/-- Every block that is open is as a block may be. -/
def GoodBlocks (c : Config) : Prop := ∀ b ∈ c.frame.blocks, b.Good

theorem plain_br_if {l : LabelIdx} : Plain (.BR_IF l) := ⟨rfl, by simp, fun b m => by cases b <;> simp [Around.wrap]⟩
theorem plain_br_table {ls : List LabelIdx} {l : LabelIdx} : Plain (.BR_TABLE ls l) := ⟨rfl, by simp, fun b m => by cases b <;> simp [Around.wrap]⟩
theorem plain_br_on_null {l : LabelIdx} : Plain (.BR_ON_NULL l) := ⟨rfl, by simp, fun b m => by cases b <;> simp [Around.wrap]⟩
theorem plain_br_on_non_null {l : LabelIdx} : Plain (.BR_ON_NON_NULL l) := ⟨rfl, by simp, fun b m => by cases b <;> simp [Around.wrap]⟩
theorem plain_br_on_cast {l : LabelIdx} {rt rt' : RefType} : Plain (.BR_ON_CAST l rt rt') := ⟨rfl, by simp, fun b m => by cases b <;> simp [Around.wrap]⟩
theorem plain_br_on_cast_fail {l : LabelIdx} {rt rt' : RefType} : Plain (.BR_ON_CAST_FAIL l rt rt') := ⟨rfl, by simp, fun b m => by cases b <;> simp [Around.wrap]⟩

/-- The configuration itself, when nothing stands in front of what comes next. -/
theorem does_here {P : Choices} (c : Config) : Reaches H P (c.at_ (valueCode c.frame.vals.reverse ++ c.frame.code)) (some (.step c)) := .here

/-- spec 016 FR16: `br_if`. -/
theorem does_br_if (good : GoodBlocks c) {l : LabelIdx} : Does H P.choices (c.taking (.BR_IF l)) (exec P (.BR_IF l) c) := by
  let answer : List Val → Option Next := fun vals => match vals with
    | .CONST .I32 n :: vs => if n.toNat ≠ 0 then branch P (c.put vs) l.toNat else some (.step (c.put vs))
    | _ => none
  have step : exec P (.BR_IF l) c = answer c.frame.vals := by
    obtain ⟨s, ⟨ar, lo, ho, bl, va, co⟩, ca, de⟩ := c
    cases top32 va with
    | nat n vs => rfl
    | none_ no =>
      rcases va with _ | ⟨v, vs⟩
      · rfl
      · cases v with
        | CONST nt n => cases nt with
          | I32 => exact (no n vs rfl).elim
          | _ => rfl
        | _ => rfl
  rw [step]
  refine does_ask plain_br_if (fun n => some (if n.toNat ≠ 0 then [.BR l] else [])) (fun vs z' o r => ?_) (fun n o' e => ?_) (fun vals no => ?_) (fun n vs e => by cases e) (fun vals => ?_) (fun n vs o' e => ?_)
  · cases r with
    | br_if_true _ some_ => exact ⟨_, rfl, rfl, by rw [ite_eq_left some_]⟩
    | br_if_false _ zero => exact ⟨_, rfl, rfl, by rw [ite_eq_right (by simpa using zero)]⟩
  · cases e
    by_cases some_ : n.toNat ≠ 0
    · rw [ite_eq_left some_]; exact .br_if_true _ some_
    · rw [ite_eq_right some_]; exact .br_if_false _ (by simpa using some_)
  · exact answer_none no
  · simp only [answer]
    split
    · split
      · exact later_branch _ _ _
      · trivial
    · trivial
  · cases e
    show Reaches H P.choices _ (if n.toNat ≠ 0 then branch P (c.put vs) l.toNat else some (.step (c.put vs)))
    split
    · exact (does_branch (c := c.put vs) good).reaches
    · exact does_here (c.put vs)

/-- spec 016 FR16: `br_table`. -/
theorem does_br_table (good : GoodBlocks c) {ls : List LabelIdx} {l : LabelIdx} : Does H P.choices (c.taking (.BR_TABLE ls l)) (exec P (.BR_TABLE ls l) c) := by
  let answer : List Val → Option Next := fun vals => match vals with
    | .CONST .I32 n :: vs => branch P (c.put vs) ((ls[n.toNat]?).getD l).toNat
    | _ => none
  have step : exec P (.BR_TABLE ls l) c = answer c.frame.vals := by
    obtain ⟨s, ⟨ar, lo, ho, bl, va, co⟩, ca, de⟩ := c
    cases top32 va with
    | nat n vs => rfl
    | none_ no =>
      rcases va with _ | ⟨v, vs⟩
      · rfl
      · cases v with
        | CONST nt n => cases nt with
          | I32 => exact (no n vs rfl).elim
          | _ => rfl
        | _ => rfl
  rw [step]
  refine does_ask plain_br_table (fun n => some [.BR ((ls[n.toNat]?).getD l)]) (fun vs z' o r => ?_) (fun n o' e => ?_) (fun vals no => ?_) (fun n vs e => by cases e) (fun vals => ?_) (fun n vs o' e => ?_)
  · cases r with
    | br_table_lt _ _ there => exact ⟨_, rfl, rfl, by rw [there]; rfl⟩
    | br_table_ge _ over => exact ⟨_, rfl, rfl, by rw [List.getElem?_eq_none over]; rfl⟩
  · cases e
    cases there : ls[n.toNat]? with
    | none => exact .br_table_ge _ (List.getElem?_eq_none_iff.mp there)
    | some l' => exact .br_table_lt _ (List.getElem?_eq_some_iff.mp there).1 there
  · exact answer_none no
  · simp only [answer]
    split
    · exact later_branch _ _ _
    · trivial
  · cases e; exact (does_branch (c := c.put vs) good).reaches

/-- The same for an instruction that asks for a value, whatever it is. -/
theorem does_ask_value {i : Instr} (p : Plain i) (o : Val → Option (List Instr))
    (only : ∀ vs z' o', Redex H P.choices c.state vs i z' o' → ∃ v, vs = [v] ∧ z' = c.state ∧ o v = some o') (has : ∀ v o', o v = some o' → Redex H P.choices c.state [v] i c.state o')
    {answer : Val → List Val → Option Next} (none_ : ∀ v vs, o v = none → answer v vs = none) (later : ∀ v vs, Later (answer v vs))
    (h : ∀ v vs o', c.frame.vals = v :: vs → o v = some o' → Reaches H P.choices (c.at_ (valueCode vs.reverse ++ (o' ++ c.frame.code))) (answer v vs)) : Does H P.choices (c.taking i) (match c.frame.vals with | v :: vs => answer v vs | [] => none) := by
  cases e : c.frame.vals with
  | nil =>
    refine does_nothing p fun ws vs' z' o' e' r' => ?_
    obtain ⟨v, rfl, _⟩ := only _ _ _ r'
    rw [e] at e'; cases e'
  | cons v vs =>
    cases r : o v with
    | none =>
      simp only
      rw [none_ v vs r]
      refine does_nothing p fun ws vs' z' o' e' r' => ?_
      obtain ⟨v', rfl, _, h'⟩ := only _ _ _ r'
      rw [e] at e'; cases e'; rw [r] at h'; cases h'
    | some o' =>
      refine does_one p (ws := vs) (vs := [v]) e (has v o' r) (fun ws' vs' z'' o'' e' r' => ?_) (h v vs o' e r) (later _ _)
      obtain ⟨v', rfl, rfl, h'⟩ := only _ _ _ r'
      rw [e] at e'; cases e'; cases r.symm.trans h'; exact ⟨rfl, rfl, rfl⟩

/-- The value on top of the stack, when it comes back. -/
theorem put_back {c : Config} {v : Val} {vs : List Val} (e : c.frame.vals = v :: vs) (is : List Instr) : valueCode vs.reverse ++ (v.toInstr :: is) = valueCode c.frame.vals.reverse ++ is := by simp [e, valueCode]

theorem before_on_null {v : Val} {l : LabelIdx} : Spec.Step_pure.before_br_on_null_addr [v.toInstr, .BR_ON_NULL l] ↔ v = .REF_NULL_ADDR := by
  refine ⟨fun h => ?_, fun h => .br_on_null_null h⟩
  generalize e : [v.toInstr, .BR_ON_NULL l] = is at h
  cases h with | br_on_null_null h => exact (instrs_value e).1.trans h

theorem before_on_non_null {v : Val} {l : LabelIdx} : Spec.Step_pure.before_br_on_non_null_addr [v.toInstr, .BR_ON_NON_NULL l] ↔ v = .REF_NULL_ADDR := by
  refine ⟨fun h => ?_, fun h => .br_on_non_null_null h⟩
  generalize e : [v.toInstr, .BR_ON_NON_NULL l] = is at h
  cases h with | br_on_non_null_null h => exact (instrs_value e).1.trans h

/-- spec 016 FR16: `br_on_null`. -/
theorem does_br_on_null (good : GoodBlocks c) {l : LabelIdx} : Does H P.choices (c.taking (.BR_ON_NULL l)) (exec P (.BR_ON_NULL l) c) := by
  have step : exec P (.BR_ON_NULL l) c = match c.frame.vals with | v :: vs => (if v = .REF_NULL_ADDR then branch P (c.put vs) l.toNat else some (.step c)) | [] => none := by
    obtain ⟨s, ⟨ar, lo, ho, bl, va, co⟩, ca, de⟩ := c; cases va <;> rfl
  rw [step]
  refine does_ask_value plain_br_on_null (fun v => some (if v = .REF_NULL_ADDR then [.BR l] else [v.toInstr])) (fun vs z' o r => ?_) (fun v o' e => ?_) (answer := fun v vs => if v = .REF_NULL_ADDR then branch P (c.put vs) l.toNat else some (.step c)) (fun n vs e => by cases e) (fun v vs => ?_) (fun v vs o' e h => ?_)
  · cases r with
    | br_on_null_null _ null => exact ⟨_, rfl, rfl, by rw [ite_eq_left null]⟩
    | br_on_null_addr _ no => exact ⟨_, rfl, rfl, by rw [ite_eq_right fun null => no (before_on_null.mpr null)]⟩
  · cases e
    split
    · next null => exact .br_on_null_null _ null
    · next no => exact .br_on_null_addr _ fun b => no (before_on_null.mp b)
  · split
    · exact later_branch _ _ _
    · trivial
  · cases h
    split
    · exact (does_branch (c := c.put vs) good).reaches
    · show Reaches H P.choices (c.at_ (valueCode vs.reverse ++ (v.toInstr :: c.frame.code))) _
      rw [put_back e]; exact does_here c

/-- spec 016 FR16: `br_on_non_null`, which takes the reference along. -/
theorem does_br_on_non_null (good : GoodBlocks c) {l : LabelIdx} : Does H P.choices (c.taking (.BR_ON_NON_NULL l)) (exec P (.BR_ON_NON_NULL l) c) := by
  have step : exec P (.BR_ON_NON_NULL l) c = match c.frame.vals with | v :: vs => (if v = .REF_NULL_ADDR then some (.step (c.put vs)) else branch P c l.toNat) | [] => none := by
    obtain ⟨s, ⟨ar, lo, ho, bl, va, co⟩, ca, de⟩ := c; cases va <;> rfl
  rw [step]
  refine does_ask_value plain_br_on_non_null (fun v => some (if v = .REF_NULL_ADDR then [] else [v.toInstr, .BR l])) (fun vs z' o r => ?_) (fun v o' e => ?_) (answer := fun v vs => if v = .REF_NULL_ADDR then some (.step (c.put vs)) else branch P c l.toNat) (fun n vs e => by cases e) (fun v vs => ?_) (fun v vs o' e h => ?_)
  · cases r with
    | br_on_non_null_null _ null => exact ⟨_, rfl, rfl, by rw [ite_eq_left null]⟩
    | br_on_non_null_addr _ no => exact ⟨_, rfl, rfl, by rw [ite_eq_right fun null => no (before_on_non_null.mpr null)]⟩
  · cases e
    split
    · next null => exact .br_on_non_null_null _ null
    · next no => exact .br_on_non_null_addr _ fun b => no (before_on_non_null.mp b)
  · split
    · trivial
    · exact later_branch _ _ _
  · cases h
    split
    · exact does_here (c.put vs)
    · show Reaches H P.choices (c.at_ (valueCode vs.reverse ++ (v.toInstr :: .BR l :: c.frame.code))) _
      rw [put_back e]; exact (does_branch good).reaches

theorem before_on_cast {s : Wasm.Store} {f : Wasm.Frame} {r : Ref} {l : LabelIdx} {rt rt' : RefType} : Spec.Step_read.before_br_on_cast_fail ⟨⟨s, f⟩, [r.toInstr, .BR_ON_CAST l rt rt']⟩ ↔ ∃ t, Spec.inst_reftype f.MODULE rt' = some t ∧ Spec.Ref_ok s r t := by
  refine ⟨fun h => ?_, fun ⟨t, e, h⟩ => .br_on_cast_succeed e h⟩
  generalize e : [r.toInstr, .BR_ON_CAST l rt rt'] = is at h
  cases h with | br_on_cast_succeed a b =>
    obtain ⟨e₁, e₂⟩ := List.cons.inj e
    cases toInstr_inj e₁; cases e₂; exact ⟨_, a, b⟩

theorem before_on_cast_fail {s : Wasm.Store} {f : Wasm.Frame} {r : Ref} {l : LabelIdx} {rt rt' : RefType} : Spec.Step_read.before_br_on_cast_fail_fail ⟨⟨s, f⟩, [r.toInstr, .BR_ON_CAST_FAIL l rt rt']⟩ ↔ ∃ t, Spec.inst_reftype f.MODULE rt' = some t ∧ Spec.Ref_ok s r t := by
  refine ⟨fun h => ?_, fun ⟨t, e, h⟩ => .br_on_cast_fail_succeed e h⟩
  generalize e : [r.toInstr, .BR_ON_CAST_FAIL l rt rt'] = is at h
  cases h with | br_on_cast_fail_succeed a b =>
    obtain ⟨e₁, e₂⟩ := List.cons.inj e
    cases toInstr_inj e₁; cases e₂; exact ⟨_, a, b⟩

/-- spec 016 FR16: `br_on_cast`. -/
theorem does_br_on_cast (good : GoodBlocks c) (s : TypesIn c.store) (t : TypesOf c.frame.home) {l : LabelIdx} {rt rt' : RefType} (w : SyntaxOnly rt'.heaptype) : Does H P.choices (c.taking (.BR_ON_CAST l rt rt')) (exec P (.BR_ON_CAST l rt rt') c) := by
  have step : exec P (.BR_ON_CAST l rt rt') c = match c.frame.vals with | v :: _ => (ref? v).bind fun r => if c.isOf r rt' then branch P c l.toNat else some (.step c) | [] => none := by
    obtain ⟨s, ⟨ar, lo, ho, bl, va, co⟩, ca, de⟩ := c; cases va <;> rfl
  rw [step]
  refine does_ask_value plain_br_on_cast (fun v => (ref? v).map fun r => if c.isOf r rt' then [r.toInstr, .BR l] else [r.toInstr]) (fun vs z' o r => ?_) (fun v o' e => ?_) (answer := fun v _ => (ref? v).bind fun r => if c.isOf r rt' then branch P c l.toNat else some (.step c)) (fun v vs e => ?_) (fun v vs => ?_) (fun v vs o' e h => ?_)
  · cases r with
    | br_on_cast_succeed a b => exact ⟨_, rfl, rfl, by rw [ref?_toVal, Option.map_some, ite_eq_left ((isOf_iff s t w).mpr ⟨_, a, b⟩)]⟩
    | br_on_cast_fail no => exact ⟨_, rfl, rfl, by rw [ref?_toVal, Option.map_some, ite_eq_right fun h => no (before_on_cast.mpr ((isOf_iff s t w).mp h))]⟩
  · obtain ⟨r, e₁, rfl⟩ := Option.map_eq_some_iff.mp e
    rw [ref?_some e₁]
    split
    · next h => obtain ⟨_, a, b⟩ := (isOf_iff s t w).mp h; exact .br_on_cast_succeed a b
    · next h => exact .br_on_cast_fail fun b => h ((isOf_iff s t w).mpr (before_on_cast.mp b))
  · cases r : ref? v with
    | none => rfl
    | some r' => rw [r] at e; cases e
  · refine later_bind fun r _ => ?_
    split
    · exact later_branch _ _ _
    · trivial
  · obtain ⟨r, e₁, rfl⟩ := Option.map_eq_some_iff.mp h
    have e := e
    rw [ref?_some e₁] at e
    simp only [e₁, Option.bind_some]
    split
    · show Reaches H P.choices (c.at_ (valueCode vs.reverse ++ (r.toInstr :: .BR l :: c.frame.code))) _
      rw [← code_one_ref, put_back e]; exact (does_branch good).reaches
    · show Reaches H P.choices (c.at_ (valueCode vs.reverse ++ (r.toInstr :: c.frame.code))) _
      rw [← code_one_ref, put_back e]; exact does_here c

/-- spec 016 FR16: `br_on_cast_fail`. -/
theorem does_br_on_cast_fail (good : GoodBlocks c) (s : TypesIn c.store) (t : TypesOf c.frame.home) {l : LabelIdx} {rt rt' : RefType} (w : SyntaxOnly rt'.heaptype) : Does H P.choices (c.taking (.BR_ON_CAST_FAIL l rt rt')) (exec P (.BR_ON_CAST_FAIL l rt rt') c) := by
  have step : exec P (.BR_ON_CAST_FAIL l rt rt') c = match c.frame.vals with | v :: _ => (ref? v).bind fun r => if c.isOf r rt' then some (.step c) else branch P c l.toNat | [] => none := by
    obtain ⟨s, ⟨ar, lo, ho, bl, va, co⟩, ca, de⟩ := c; cases va <;> rfl
  rw [step]
  refine does_ask_value plain_br_on_cast_fail (fun v => (ref? v).map fun r => if c.isOf r rt' then [r.toInstr] else [r.toInstr, .BR l]) (fun vs z' o r => ?_) (fun v o' e => ?_) (answer := fun v _ => (ref? v).bind fun r => if c.isOf r rt' then some (.step c) else branch P c l.toNat) (fun v vs e => ?_) (fun v vs => ?_) (fun v vs o' e h => ?_)
  · cases r with
    | br_on_cast_fail_succeed a b => exact ⟨_, rfl, rfl, by rw [ref?_toVal, Option.map_some, ite_eq_left ((isOf_iff s t w).mpr ⟨_, a, b⟩)]⟩
    | br_on_cast_fail_fail no => exact ⟨_, rfl, rfl, by rw [ref?_toVal, Option.map_some, ite_eq_right fun h => no (before_on_cast_fail.mpr ((isOf_iff s t w).mp h))]⟩
  · obtain ⟨r, e₁, rfl⟩ := Option.map_eq_some_iff.mp e
    rw [ref?_some e₁]
    split
    · next h => obtain ⟨_, a, b⟩ := (isOf_iff s t w).mp h; exact .br_on_cast_fail_succeed a b
    · next h => exact .br_on_cast_fail_fail fun b => h ((isOf_iff s t w).mpr (before_on_cast_fail.mp b))
  · cases r : ref? v with
    | none => rfl
    | some r' => rw [r] at e; cases e
  · refine later_bind fun r _ => ?_
    split
    · trivial
    · exact later_branch _ _ _
  · obtain ⟨r, e₁, rfl⟩ := Option.map_eq_some_iff.mp h
    have e := e
    rw [ref?_some e₁] at e
    simp only [e₁, Option.bind_some]
    split
    · show Reaches H P.choices (c.at_ (valueCode vs.reverse ++ (r.toInstr :: c.frame.code))) _
      rw [← code_one_ref, put_back e]; exact does_here c
    · show Reaches H P.choices (c.at_ (valueCode vs.reverse ++ (r.toInstr :: .BR l :: c.frame.code))) _
      rw [← code_one_ref, put_back e]; exact (does_branch good).reaches

end Wasm.Machine
