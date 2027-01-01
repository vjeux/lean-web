import Wasm.Steps.Numbers

/-!
# The instructions on vectors

(spec 016 FR16)
-/

namespace Wasm.Machine

open Steps Operators.Open

variable {H : Host} {P : Profile} {c : Config}

/-- A vector, as a value. -/
def vector (v : V128) : Val := .VCONST .V128 v

/-- **An operator on vectors** that the source has a list for. -/
theorem right_vectors {i : Instr} {vs below : List Val} (e : c.frame.vals = vs.reverse ++ below) {r : Option (Results V128)} {l : Option (List V128)} (s : Same r l) (total : Total r)
    (only : ∀ ws' vs' z' o, c.frame.vals = vs'.reverse ++ ws' → Redex H P.choices c.state vs' i z' o → ws' = below ∧ z' = c.state ∧ ∃ out, l = some out ∧ ((∃ n ∈ out, o = [(vector n).toInstr]) ∨ out = [] ∧ o = [.TRAP]))
    (each : ∀ out, l = some out → ∀ n ∈ out, Redex H P.choices c.state vs i c.state [(vector n).toInstr]) (none_ : l = some [] → Redex H P.choices c.state vs i c.state [.TRAP])
    {answer : Option Next} (a : answer = ((vectors r).map (·, below)).bind fun p => match p.1 with
      | .error why => some (.done c.store (.trap why))
      | .ok r => if r.count = 1 then (r.get 0).map fun v => .step (c.put (v :: p.2)) else some (.ask (r.map fun v => c.put (v :: p.2)))) : Right H P.choices c i answer := by
  subst a
  cases r with
  | none =>
    cases l with
    | some l => exact s.elim
    | none => exact right_none fun ws vs z' o e' r => by obtain ⟨-, -, out, h, -⟩ := only _ _ _ _ e' r; cases h
  | some r =>
    cases l with
    | none => exact s.elim
    | some l =>
      have empty := same_empty s total
      have := right_results (P := P) (H := H) (i := i) (vs := vs) (below := below) e (r.map vector) .noResult (fun ws' vs' z' o e' r' => by
          obtain ⟨rfl, rfl, out, h, ⟨n, m, rfl⟩ | ⟨rfl, rfl⟩⟩ := only _ _ _ _ e' r'
          · cases h; exact ⟨rfl, rfl, .inl ⟨vector n, Results.has_map.mpr ⟨n, (s n).mpr m, rfl⟩, rfl⟩⟩
          · cases h; exact ⟨rfl, rfl, .inr ⟨empty.mpr rfl, rfl⟩⟩)
        (fun v has => by obtain ⟨n, one_of, rfl⟩ := Results.has_map.mp has; exact each l rfl n ((s n).mp one_of)) (fun zero => none_ (by rw [empty.mp zero])) (total_map total)
      rw [show vectors (some r) = some (if r.count = 0 then .error .noResult else .ok (r.map vector)) from rfl]
      by_cases zero : r.count = 0
      · simpa [zero, Results.map] using this
      · by_cases one : r.count = 1
        · obtain ⟨n, get⟩ := Option.isSome_iff_exists.mp (total 0 (by omega))
          simpa [one, Results.map, get] using this
        · simpa [zero, one, Results.map, Function.comp_def] using this

theorem one_vec (vs : List Val) : (∃ (v : V128) (below : List Val), vs = .VCONST .V128 v :: below) ∨ ∀ (vt : VecType) (v : Vec_ vt) (below : List Val), vs ≠ .VCONST vt v :: below := by
  rcases vs with _ | ⟨v, vs⟩
  · exact .inr (by simp)
  · cases v with
    | VCONST vt v => exact .inl ⟨v, vs, rfl⟩
    | _ => exact .inr (by simp)

theorem two_vecs (vs : List Val) : (∃ (v_2 v_1 : V128) (below : List Val), vs = .VCONST .V128 v_2 :: .VCONST .V128 v_1 :: below) ∨
    ∀ (vt vt' : VecType) (v_2 : Vec_ vt) (v_1 : Vec_ vt') (below : List Val), vs ≠ .VCONST vt v_2 :: .VCONST vt' v_1 :: below := by
  rcases one_vec vs with ⟨v_2, below, rfl⟩ | no
  · rcases one_vec below with ⟨v_1, below, rfl⟩ | no
    · exact .inl ⟨v_2, v_1, below, rfl⟩
    · exact .inr fun vt vt' w_2 w_1 b h => by cases h; exact no _ _ _ rfl
  · exact .inr fun vt vt' w_2 w_1 b h => no _ _ _ h

theorem three_vecs (vs : List Val) : (∃ (v_3 v_2 v_1 : V128) (below : List Val), vs = .VCONST .V128 v_3 :: .VCONST .V128 v_2 :: .VCONST .V128 v_1 :: below) ∨
    ∀ (vt vt' vt'' : VecType) (v_3 : Vec_ vt) (v_2 : Vec_ vt') (v_1 : Vec_ vt'') (below : List Val), vs ≠ .VCONST vt v_3 :: .VCONST vt' v_2 :: .VCONST vt'' v_1 :: below := by
  rcases one_vec vs with ⟨v_3, below, rfl⟩ | no
  · rcases two_vecs below with ⟨v_2, v_1, below, rfl⟩ | no
    · exact .inl ⟨v_3, v_2, v_1, below, rfl⟩
    · exact .inr fun vt vt' vt'' w_3 w_2 w_1 b h => by cases h; exact no _ _ _ _ _ rfl
  · exact .inr fun vt vt' vt'' w_3 w_2 w_1 b h => no _ _ _ h

/-- The answer for an instruction that takes one vector, where there is none. -/
macro "no_vector " vals:ident no:ident : tactic => `(tactic| (
  rcases $vals:ident with _ | ⟨v, _ | ⟨w, _ | ⟨u, vs⟩⟩⟩ <;> first
    | rfl
    | (cases v <;> first
        | rfl
        | exact ($no _ _ _ rfl).elim
        | (cases w <;> first
            | rfl
            | exact ($no _ _ _ _ _ rfl).elim
            | (cases u <;> first
                | rfl
                | exact ($no _ _ _ _ _ _ _ rfl).elim)))))

section
variable {sh : Shape}

theorem right_vunop {op : VUnOp sh} (total : ∀ v, Total (vunop P.choices sh op v)) : Right H P.choices c (.VUNOP sh op) (compute P (.VUNOP sh op) c) := by
  rw [compute_eq]
  generalize h : c.frame.vals = vals
  rcases one_vec vals with ⟨v, below, rfl⟩ | no
  · refine right_vectors (vs := [vector v]) (below := below) h (vunop_same sh op v) (total v) (fun ws' vs' z' o e' r' => ?_) (fun out e n m => .vunop_val _ e m) (fun e => .vunop_trap _ e) rfl
    rw [h] at e'
    cases r'
    case vunop_val => cases e'; exact ⟨rfl, rfl, _, ‹Spec.vunop_ _ _ _ _ = _›, .inl ⟨_, ‹_ ∈ _›, rfl⟩⟩
    case vunop_trap => cases e'; exact ⟨rfl, rfl, _, ‹Spec.vunop_ _ _ _ _ = _›, .inr ⟨rfl, rfl⟩⟩
  · rw [show numeric P.choices (.VUNOP sh op) vals = none by no_vector vals no]
    refine right_none fun ws vs' z' o e' r => ?_
    rw [h] at e'
    cases r <;> exact no _ _ _ e'

theorem right_vbinop {op : VBinOp sh} (total : ∀ v w, Total (vbinop P.choices sh op v w)) : Right H P.choices c (.VBINOP sh op) (compute P (.VBINOP sh op) c) := by
  rw [compute_eq]
  generalize h : c.frame.vals = vals
  rcases two_vecs vals with ⟨v_2, v_1, below, rfl⟩ | no
  · refine right_vectors (vs := [vector v_1, vector v_2]) (below := below) h (vbinop_same sh op v_1 v_2) (total _ _) (fun ws' vs' z' o e' r' => ?_) (fun out e n m => .vbinop_val _ e m) (fun e => .vbinop_trap _ e) rfl
    rw [h] at e'
    cases r'
    case vbinop_val => cases e'; exact ⟨rfl, rfl, _, ‹Spec.vbinop_ _ _ _ _ _ = _›, .inl ⟨_, ‹_ ∈ _›, rfl⟩⟩
    case vbinop_trap => cases e'; exact ⟨rfl, rfl, _, ‹Spec.vbinop_ _ _ _ _ _ = _›, .inr ⟨rfl, rfl⟩⟩
  · rw [show numeric P.choices (.VBINOP sh op) vals = none by no_vector vals no]
    refine right_none fun ws vs' z' o e' r => ?_
    rw [h] at e'
    cases r <;> exact no _ _ _ _ _ e'

theorem right_vternop {op : VTernOp sh} (total : ∀ v w u, Total (vternop P.choices sh op v w u)) : Right H P.choices c (.VTERNOP sh op) (compute P (.VTERNOP sh op) c) := by
  rw [compute_eq]
  generalize h : c.frame.vals = vals
  rcases three_vecs vals with ⟨v_3, v_2, v_1, below, rfl⟩ | no
  · refine right_vectors (vs := [vector v_1, vector v_2, vector v_3]) (below := below) h (vternop_same sh op v_1 v_2 v_3) (total _ _ _) (fun ws' vs' z' o e' r' => ?_) (fun out e n m => .vternop_val _ e m) (fun e => .vternop_trap _ e) rfl
    rw [h] at e'
    cases r'
    case vternop_val => cases e'; exact ⟨rfl, rfl, _, ‹Spec.vternop_ _ _ _ _ _ _ = _›, .inl ⟨_, ‹_ ∈ _›, rfl⟩⟩
    case vternop_trap => cases e'; exact ⟨rfl, rfl, _, ‹Spec.vternop_ _ _ _ _ _ _ = _›, .inr ⟨rfl, rfl⟩⟩
  · rw [show numeric P.choices (.VTERNOP sh op) vals = none by no_vector vals no]
    refine right_none fun ws vs' z' o e' r => ?_
    rw [h] at e'
    cases r <;> exact no _ _ _ _ _ _ _ e'
end

/-! ## Lists without a rule for an empty one -/

theorem right_listed {i : Instr} {vs below : List Val} (e : c.frame.vals = vs.reverse ++ below) {l : Option (List V128)}
    (only : ∀ ws' vs' z' o, c.frame.vals = vs'.reverse ++ ws' → Redex H P.choices c.state vs' i z' o → ws' = below ∧ z' = c.state ∧ ∃ out, l = some out ∧ ∃ n ∈ out, o = [(vector n).toInstr])
    (each : ∀ out, l = some out → ∀ n ∈ out, Redex H P.choices c.state vs i c.state [(vector n).toInstr])
    {answer : Option Next} (a : answer = ((listed l).map (·, below)).bind fun p => match p.1 with
      | .error why => some (.done c.store (.trap why))
      | .ok r => if r.count = 1 then (r.get 0).map fun v => .step (c.put (v :: p.2)) else some (.ask (r.map fun v => c.put (v :: p.2)))) : Right H P.choices c i answer := by
  rcases l with _ | _ | ⟨n, l⟩
  · subst a; exact right_none fun ws vs z' o e' r => by obtain ⟨-, -, out, h, -⟩ := only _ _ _ _ e' r; cases h
  · subst a; exact right_none fun ws vs z' o e' r => by obtain ⟨-, -, out, h, n, m, -⟩ := only _ _ _ _ e' r; cases h; cases m
  · refine right_vectors e (r := some (.ofList (n :: l))) (l := some (n :: l)) (same_list (some (n :: l))) (total_list (some (n :: l))) (fun ws' vs' z' o e' r' => ?_) each (by simp) a
    obtain ⟨h₁, h₂, out, h, x⟩ := only _ _ _ _ e' r'
    exact ⟨h₁, h₂, out, h, .inl x⟩

/-- In the case without the operands: no answer, and no rule. -/
macro "without " no:ident h:ident : tactic => `(tactic| (
  refine right_none fun ws vs' z' o e' r => ?_
  rw [$h:ident] at e'
  cases r <;> first | exact $no _ _ _ e' | exact $no _ _ _ _ _ e' | exact $no _ _ _ _ _ _ _ e'))

attribute [local irreducible] Spec.vvunop_ in
theorem right_vvunop {vt : VecType} {op : VVUnOp} : Right H P.choices c (.VVUNOP vt op) (compute P (.VVUNOP vt op) c) := by
  rw [compute_eq]
  generalize h : c.frame.vals = vals
  rcases one_vec vals with ⟨v, below, rfl⟩ | no
  · refine right_listed (vs := [vector v]) (below := below) h (l := Spec.vvunop_ .V128 op v) (fun ws' vs' z' o e' r' => ?_) (fun out e n m => .vvunop (H := H) (P := P.choices) c.state e m) rfl
    rw [h] at e'
    cases r' with | vvunop _ e m => cases e'; exact ⟨rfl, rfl, _, e, _, m, rfl⟩
  · rw [show numeric P.choices (.VVUNOP vt op) vals = none by no_vector vals no]
    without no h

theorem right_vvbinop {vt : VecType} {op : VVBinOp} : Right H P.choices c (.VVBINOP vt op) (compute P (.VVBINOP vt op) c) := by
  rw [compute_eq]
  generalize h : c.frame.vals = vals
  rcases two_vecs vals with ⟨v_2, v_1, below, rfl⟩ | no
  · refine right_listed (vs := [vector v_1, vector v_2]) (below := below) h (l := Spec.vvbinop_ .V128 op v_1 v_2) (fun ws' vs' z' o e' r' => ?_) (fun out e n m => .vvbinop (H := H) (P := P.choices) c.state e m) rfl
    rw [h] at e'
    cases r' with | vvbinop _ e m => cases e'; exact ⟨rfl, rfl, _, e, _, m, rfl⟩
  · rw [show numeric P.choices (.VVBINOP vt op) vals = none by no_vector vals no]
    without no h

attribute [local irreducible] Spec.vvternop_ in
theorem right_vvternop {vt : VecType} {op : VVTernOp} : Right H P.choices c (.VVTERNOP vt op) (compute P (.VVTERNOP vt op) c) := by
  rw [compute_eq]
  generalize h : c.frame.vals = vals
  rcases three_vecs vals with ⟨v_3, v_2, v_1, below, rfl⟩ | no
  · refine right_listed (vs := [vector v_1, vector v_2, vector v_3]) (below := below) h (l := Spec.vvternop_ .V128 op v_1 v_2 v_3) (fun ws' vs' z' o e' r' => ?_) (fun out e n m => .vvternop (H := H) (P := P.choices) c.state e m) rfl
    rw [h] at e'
    cases r' with | vvternop _ e m => cases e'; exact ⟨rfl, rfl, _, e, _, m, rfl⟩
  · rw [show numeric P.choices (.VVTERNOP vt op) vals = none by no_vector vals no]
    without no h

/-! ## One vector -/

theorem right_vector {i : Instr} {vs below : List Val} (e : c.frame.vals = vs.reverse ++ below) (v? : Option V128)
    (only : ∀ ws' vs' z' o, c.frame.vals = vs'.reverse ++ ws' → Redex H P.choices c.state vs' i z' o → ws' = below ∧ z' = c.state ∧ ∃ v, v? = some v ∧ o = [(vector v).toInstr])
    (each : ∀ v, v? = some v → Redex H P.choices c.state vs i c.state [(vector v).toInstr])
    {answer : Option Next} (a : answer = ((oneVector v?).map (·, below)).bind fun p => match p.1 with
      | .error why => some (.done c.store (.trap why))
      | .ok r => if r.count = 1 then (r.get 0).map fun v => .step (c.put (v :: p.2)) else some (.ask (r.map fun v => c.put (v :: p.2)))) : Right H P.choices c i answer := by
  subst a
  have := right_value (H := H) (P := P) (i := i) e (v?.map vector) (fun ws' vs' z' o e' r' => by obtain ⟨h₁, h₂, v, h, x⟩ := only _ _ _ _ e' r'; exact ⟨h₁, h₂, _, by rw [h]; rfl, x⟩)
    (fun v h => by obtain ⟨w, h₁, rfl⟩ := Option.map_eq_some_iff.mp h; exact each w h₁)
  cases v? <;> exact this

theorem right_vrelop {sh : Shape} {op : VRelOp sh} : Right H P.choices c (.VRELOP sh op) (compute P (.VRELOP sh op) c) := by
  rw [compute_eq]
  generalize h : c.frame.vals = vals
  rcases two_vecs vals with ⟨v_2, v_1, below, rfl⟩ | no
  · refine right_vector (vs := [vector v_1, vector v_2]) (below := below) h (Spec.vrelop_ sh op v_1 v_2) (fun ws' vs' z' o e' r' => ?_) (fun v e => .vrelop _ e) rfl
    rw [h] at e'
    cases r'; cases e'; exact ⟨rfl, rfl, _, ‹Spec.vrelop_ _ _ _ _ = _›, rfl⟩
  · rw [show numeric P.choices (.VRELOP sh op) vals = none by no_vector vals no]
    without no h

theorem right_vswizzlop {sh : BShape} {op : VSwizzleOp sh} : Right H P.choices c (.VSWIZZLOP sh op) (compute P (.VSWIZZLOP sh op) c) := by
  rw [compute_eq]
  generalize h : c.frame.vals = vals
  rcases two_vecs vals with ⟨v_2, v_1, below, rfl⟩ | no
  · refine right_vector (vs := [vector v_1, vector v_2]) (below := below) h (Spec.vswizzlop_ P.choices sh op v_1 v_2) (fun ws' vs' z' o e' r' => ?_) (fun v e => .vswizzlop _ e) rfl
    rw [h] at e'
    cases r'; cases e'; exact ⟨rfl, rfl, _, ‹Spec.vswizzlop_ _ _ _ _ _ = _›, rfl⟩
  · rw [show numeric P.choices (.VSWIZZLOP sh op) vals = none by no_vector vals no]
    without no h

theorem right_vshuffle {sh : BShape} {is : List LaneIdx} {ok : Instr.VSHUFFLE_ok sh is} : Right H P.choices c (.VSHUFFLE sh is ok) (compute P (.VSHUFFLE sh is ok) c) := by
  rw [compute_eq]
  generalize h : c.frame.vals = vals
  rcases two_vecs vals with ⟨v_2, v_1, below, rfl⟩ | no
  · refine right_vector (vs := [vector v_1, vector v_2]) (below := below) h (Spec.vshufflop_ sh is v_1 v_2) (fun ws' vs' z' o e' r' => ?_) (fun v e => .vshuffle _ ok e) rfl
    rw [h] at e'
    cases r'; cases e'; exact ⟨rfl, rfl, _, ‹Spec.vshufflop_ _ _ _ _ = _›, rfl⟩
  · rw [show numeric P.choices (.VSHUFFLE sh is ok) vals = none by no_vector vals no]
    without no h

theorem right_vextunop {sh_2 sh_1 : IShape} {op : VExtUnOp sh_1 sh_2} : Right H P.choices c (.VEXTUNOP sh_2 sh_1 op) (compute P (.VEXTUNOP sh_2 sh_1 op) c) := by
  rw [compute_eq]
  generalize h : c.frame.vals = vals
  rcases one_vec vals with ⟨v, below, rfl⟩ | no
  · refine right_vector (vs := [vector v]) (below := below) h (Spec.vextunop__ sh_1 sh_2 op v) (fun ws' vs' z' o e' r' => ?_) (fun v e => .vextunop _ e) rfl
    rw [h] at e'
    cases r'; cases e'; exact ⟨rfl, rfl, _, ‹Spec.vextunop__ _ _ _ _ = _›, rfl⟩
  · rw [show numeric P.choices (.VEXTUNOP sh_2 sh_1 op) vals = none by no_vector vals no]
    without no h

theorem right_vextbinop {sh_2 sh_1 : IShape} {op : VExtBinOp sh_1 sh_2} : Right H P.choices c (.VEXTBINOP sh_2 sh_1 op) (compute P (.VEXTBINOP sh_2 sh_1 op) c) := by
  rw [compute_eq]
  generalize h : c.frame.vals = vals
  rcases two_vecs vals with ⟨v_2, v_1, below, rfl⟩ | no
  · refine right_vector (vs := [vector v_1, vector v_2]) (below := below) h (Spec.vextbinop__ P.choices sh_1 sh_2 op v_1 v_2) (fun ws' vs' z' o e' r' => ?_) (fun v e => .vextbinop _ e) rfl
    rw [h] at e'
    cases r'; cases e'; exact ⟨rfl, rfl, _, ‹Spec.vextbinop__ _ _ _ _ _ _ = _›, rfl⟩
  · rw [show numeric P.choices (.VEXTBINOP sh_2 sh_1 op) vals = none by no_vector vals no]
    without no h

theorem right_vnarrow {sh_2 sh_1 : IShape} {sx : Sx} {ok : Instr.VNARROW_ok sh_2 sh_1 sx} : Right H P.choices c (.VNARROW sh_2 sh_1 sx ok) (compute P (.VNARROW sh_2 sh_1 sx ok) c) := by
  rw [compute_eq]
  generalize h : c.frame.vals = vals
  rcases two_vecs vals with ⟨v_2, v_1, below, rfl⟩ | no
  · refine right_vector (vs := [vector v_1, vector v_2]) (below := below) h (Spec.vnarrowop__ sh_1.shape sh_2.shape sx v_1 v_2) (fun ws' vs' z' o e' r' => ?_) (fun v e => .vnarrow _ ok e) rfl
    rw [h] at e'
    cases r'; cases e'; exact ⟨rfl, rfl, _, ‹Spec.vnarrowop__ _ _ _ _ _ = _›, rfl⟩
  · rw [show numeric P.choices (.VNARROW sh_2 sh_1 sx ok) vals = none by no_vector vals no]
    without no h

/-! ## One value -/

/-- The answer of an instruction that gives one value. -/
theorem right_answer {i : Instr} {vs below : List Val} (e : c.frame.vals = vs.reverse ++ below) (v? : Option Val)
    (only : ∀ ws' vs' z' o, c.frame.vals = vs'.reverse ++ ws' → Redex H P.choices c.state vs' i z' o → ws' = below ∧ z' = c.state ∧ ∃ v, v? = some v ∧ o = [v.toInstr])
    (each : ∀ v, v? = some v → Redex H P.choices c.state vs i c.state [v.toInstr])
    {answer : Option Next} (a : answer = (v?.map fun v => (value v, below)).bind fun p => match p.1 with
      | .error why => some (.done c.store (.trap why))
      | .ok r => if r.count = 1 then (r.get 0).map fun v => .step (c.put (v :: p.2)) else some (.ask (r.map fun v => c.put (v :: p.2)))) : Right H P.choices c i answer := by
  subst a
  have := right_value (H := H) (P := P) (i := i) e v? only each
  cases v? <;> exact this

/-- Whether a number is not 0, as a number. -/
theorem bool_inez {N : Nat} (i : iN N) : bool (i.toNat != 0) = .CONST .I32 (Spec.inez_ N i) := by
  have same : (i.toNat != 0) = decide (i.toNat ≠ 0) := by by_cases zero : i.toNat = 0 <;> simp [zero]
  unfold bool i32 Spec.inez_
  rw [same]
  cases decide (i.toNat ≠ 0) <;> rfl

theorem right_vvtestop {vt : VecType} {op : VVTestOp} : Right H P.choices c (.VVTESTOP vt op) (compute P (.VVTESTOP vt op) c) := by
  rw [compute_eq]
  generalize h : c.frame.vals = vals
  cases op
  rcases one_vec vals with ⟨v, below, rfl⟩ | no
  · have same := bool_inez (N := Spec.vsize .V128) v
    refine right_answer (vs := [vector v]) (below := below) h (some (.CONST .I32 (Spec.inez_ (Spec.vsize .V128) v))) (fun ws' vs' z' o e' r' => ?_) (fun w e => by cases e; exact .vvtestop _ rfl) (by rw [← same]; rfl)
    rw [h] at e'
    cases r' with | vvtestop _ e => cases e'; subst e; exact ⟨rfl, rfl, _, rfl, rfl⟩
  · rw [show numeric P.choices (.VVTESTOP vt .ANY_TRUE) vals = none by no_vector vals no]
    without no h

theorem right_vbitmask {sh : IShape} : Right H P.choices c (.VBITMASK sh) (compute P (.VBITMASK sh) c) := by
  rw [compute_eq]
  generalize h : c.frame.vals = vals
  rcases one_vec vals with ⟨v, below, rfl⟩ | no
  · refine right_answer (vs := [vector v]) (below := below) h ((Spec.vbitmaskop_ sh v).map (.CONST .I32)) (fun ws' vs' z' o e' r' => ?_) (fun w e => by obtain ⟨n, e₁, rfl⟩ := Option.map_eq_some_iff.mp e; exact .vbitmask _ e₁) ?_
    · rw [h] at e'
      cases r' with | vbitmask _ e => cases e'; exact ⟨rfl, rfl, _, by rw [e]; rfl, rfl⟩
    · simp only [numeric, vectorial]; cases Spec.vbitmaskop_ sh v <;> rfl
  · rw [show numeric P.choices (.VBITMASK sh) vals = none by no_vector vals no]
    without no h

/-- A number of 32 bits on a vector. -/
theorem shift_ops (vs : List Val) : (∃ (n : Num_ .I32) (v : V128) (below : List Val), vs = .CONST .I32 n :: .VCONST .V128 v :: below) ∨
    ∀ (n : Num_ .I32) (vt : VecType) (v : Vec_ vt) (below : List Val), vs ≠ .CONST .I32 n :: .VCONST vt v :: below := by
  cases top32 vs with
  | none_ no => exact .inr fun n vt v b => no n _
  | nat n vs =>
    rcases one_vec vs with ⟨v, below, rfl⟩ | no
    · exact .inl ⟨n, v, below, rfl⟩
    · exact .inr fun n' vt v b h => by cases h; exact no _ _ _ rfl

theorem right_vshiftop {sh : IShape} {op : VShiftOp sh} : Right H P.choices c (.VSHIFTOP sh op) (compute P (.VSHIFTOP sh op) c) := by
  rw [compute_eq]
  generalize h : c.frame.vals = vals
  rcases shift_ops vals with ⟨n, v, below, rfl⟩ | no
  · refine right_vector (vs := [vector v, .CONST .I32 n]) (below := below) h (Spec.vshiftop_ sh op v n) (fun ws' vs' z' o e' r' => ?_) (fun v e => .vshiftop _ e) rfl
    rw [h] at e'
    cases r' with | vshiftop _ e => cases e'; exact ⟨rfl, rfl, _, e, rfl⟩
  · have : numeric P.choices (.VSHIFTOP sh op) vals = none := by
      rcases vals with _ | ⟨v, _ | ⟨w, vs⟩⟩
      · rfl
      · cases v with
        | CONST nt n => cases nt <;> rfl
        | _ => rfl
      · cases v with
        | CONST nt n => cases nt <;> first | rfl | (cases w <;> first | rfl | exact (no _ _ _ _ rfl).elim)
        | _ => rfl
    rw [this]
    refine right_none fun ws vs' z' o e' r => ?_
    rw [h] at e'
    cases r; exact no _ _ _ _ e'

/-! ## Lanes -/

/-- `$extend__`, on numbers. -/
theorem extend_nat {N N' : Nat} (h : 1 ≤ N) (longer : N ≤ N') (sx : Sx) (i : iN N) : Spec.extend__ N N' sx i = some (BitVec.ofNat N' (extendNat N N' sx i.toNat)) := by
  have half : 2 ^ N = 2 ^ (N - 1) + 2 ^ (N - 1) := by
    have := Nat.pow_succ 2 (N - 1); rw [show (N - 1).succ = N by omega] at this; omega
  have more := Nat.pow_le_pow_right (n := 2) (by decide) longer
  cases sx with
  | U =>
    rw [(Integers.extend__ h longer i).1]
    refine congrArg some (BitVec.eq_of_toNat_eq ?_)
    simp [extendNat]
  | S =>
    rw [(Integers.extend__ h longer i).2]
    refine congrArg some (BitVec.eq_of_toNat_eq ?_)
    have small := i.isLt
    rw [BitVec.toNat_signExtend]
    simp only [extendNat, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le small more), BitVec.msb_eq_decide, decide_eq_true_eq]
    by_cases low : i.toNat < 2 ^ (N - 1)
    · rw [ite_eq_right (by omega), ite_eq_left low, Nat.mod_eq_of_lt (by omega)]; rfl
    · rw [ite_eq_left (by omega), ite_eq_right low, Nat.mod_eq_of_lt (by omega)]; exact (Nat.add_sub_assoc more _).symm

/-- A product of numbers that are 0 or 1 is 1 if all are. -/
theorem prod_bits : ∀ bs : List Bool, Spec.prod (bs.map fun b => if b then 1 else 0) = if bs.all id then 1 else 0
  | [] => rfl
  | b :: bs => by cases b <;> simp [Spec.prod, prod_bits bs]

theorem inez_toNat {N : Nat} (i : iN N) : (Spec.inez_ N i).toNat = if i.toNat != 0 then 1 else 0 := by
  have same : (i.toNat != 0) = decide (i.toNat ≠ 0) := by by_cases zero : i.toNat = 0 <;> simp [zero]
  unfold Spec.inez_
  rw [same]
  cases decide (i.toNat ≠ 0) <;> rfl

/-- Whether all lanes of integers are not 0, as the source counts it. -/
theorem all_true (jnn : Jnn) (is : List (Lane_ jnn.toLaneType)) :
    Spec.prod (is.map fun i => (Spec.inez_ (Spec.jsizenn jnn) (cast (Lane__of_Jnn jnn) i)).toNat) = if is.all (fun l => laneNat _ l != 0) then 1 else 0 := by
  have each (i : Lane_ jnn.toLaneType) : (Spec.inez_ (Spec.jsizenn jnn) (cast (Lane__of_Jnn jnn) i)).toNat = if laneNat _ i != 0 then 1 else 0 := by
    rw [inez_toNat]; cases jnn <;> rfl
  have := prod_bits (is.map fun l => laneNat _ l != 0)
  simp only [List.map_map, List.all_map, Function.comp_def, id] at this
  simpa only [each] using this

theorem right_vtestop {sh : Shape} {op : VTestOp sh} : Right H P.choices c (.VTESTOP sh op) (compute P (.VTESTOP sh op) c) := by
  rw [compute_eq]
  generalize h : c.frame.vals = vals
  rcases one_vec vals with ⟨v, below, rfl⟩ | no
  · have number (b : Bool) (n : Num_ .I32) (e : n.toNat = if b then 1 else 0) : n = BitVec.ofNat 32 (if b then 1 else 0) := by
      apply BitVec.eq_of_toNat_eq; rw [e]; cases b <;> rfl
    have bit (b : Bool) : (BitVec.ofNat 32 (if b then 1 else 0)).toNat = if b then 1 else 0 := by cases b <;> rfl
    refine right_answer (vs := [vector v]) (below := below) h ((Spec.lanes_ sh v).map fun cs => bool (cs.all fun l => laneNat _ l != 0)) (fun ws' vs' z' o e' r' => ?_) (fun w e => ?_) ?_
    · rw [h] at e'
      cases r' with
      | vtestop _ ok e m =>
        cases e'
        exact ⟨rfl, rfl, _, (congrArg (Option.map _) e).trans rfl, by rw [number _ _ (m.trans (all_true _ _))]; rfl⟩
    · obtain ⟨cs, e₁, rfl⟩ := Option.map_eq_some_iff.mp e
      obtain ⟨lt, M, ok⟩ := sh
      cases lt with
      | I32 => cases op; exact .vtestop (jnn := .I32) _ ok e₁ ((bit _).trans (all_true .I32 cs).symm)
      | I64 => cases op; exact .vtestop (jnn := .I64) _ ok e₁ ((bit _).trans (all_true .I64 cs).symm)
      | I8 => cases op; exact .vtestop (jnn := .I8) _ ok e₁ ((bit _).trans (all_true .I8 cs).symm)
      | I16 => cases op; exact .vtestop (jnn := .I16) _ ok e₁ ((bit _).trans (all_true .I16 cs).symm)
      | F32 => cases op
      | F64 => cases op
    · simp only [numeric, vectorial]; cases Spec.lanes_ sh v <;> rfl
  · rw [show numeric P.choices (.VTESTOP sh op) vals = none by no_vector vals no]
    without no h

theorem bind_pair {α β : Type} (x : Option α) (b : β) : (x.bind fun a => some (a, b)) = x.map (·, b) := by cases x <;> rfl

theorem right_vsplat {sh : Shape} : Right H P.choices c (.VSPLAT sh) (compute P (.VSPLAT sh) c) := by
  rw [compute_eq]
  generalize h : c.frame.vals = vals
  obtain ⟨lt, M, ok⟩ := sh
  cases topNum (Spec.lunpack lt) vals with
  | none_ no why =>
    have : numeric P.choices (.VSPLAT (.X lt M ok)) vals = none := by
      rcases vals with _ | ⟨v, vs⟩
      · rfl
      · simp only [numeric, vectorial, Spec.lanetype, why v vs rfl, Option.bind_eq_bind, Option.bind_none]
    rw [this]
    refine right_none fun ws vs' z' o e' r => ?_
    rw [h] at e'
    cases r; exact no _ _ e'
  | num n vs =>
    refine right_vector (vs := [.CONST _ n]) (below := vs) h (Spec.inv_lanes_ (.X lt M ok) (List.replicate M.i (Spec.lpacknum_ lt n))) (fun ws' vs' z' o e' r' => ?_) (fun v e => .vsplat _ ok e) ?_
    · rw [h] at e'
      cases r' with | vsplat _ _ e => cases e'; exact ⟨rfl, rfl, _, e, rfl⟩
    · simp only [numeric, vectorial, Spec.lanetype, num?_const, Option.bind_eq_bind, Option.bind_some, Spec.dim]
      exact congrArg (Option.bind · _) (bind_pair _ vs)

/-- A number of this type on a vector. -/
theorem replace_ops (nt : NumType) (vs : List Val) : (∃ (n : Num_ nt) (v : V128) (below : List Val), vs = .CONST nt n :: .VCONST .V128 v :: below) ∨
    (∀ (n : Num_ nt) (vt : VecType) (v : Vec_ vt) (below : List Val), vs ≠ .CONST nt n :: .VCONST vt v :: below) ∧
      ∀ (w : Val) (vt : VecType) (v : Vec_ vt) (below : List Val), vs = w :: .VCONST vt v :: below → num? nt w = none := by
  cases topNum nt vs with
  | none_ no why => exact .inr ⟨fun n vt v b => no n _, fun w vt v b h => why w _ h⟩
  | num n vs =>
    rcases one_vec vs with ⟨v, below, rfl⟩ | no
    · exact .inl ⟨n, v, below, rfl⟩
    · exact .inr ⟨fun n' vt v b h => by cases h; exact no _ _ _ rfl, fun w vt v b h => by cases h; exact (no _ _ _ rfl).elim⟩

theorem right_vreplace_lane {sh : Shape} {i : LaneIdx} : Right H P.choices c (.VREPLACE_LANE sh i) (compute P (.VREPLACE_LANE sh i) c) := by
  rw [compute_eq]
  generalize h : c.frame.vals = vals
  obtain ⟨lt, M, ok⟩ := sh
  rcases replace_ops (Spec.lunpack lt) vals with ⟨n, v, below, rfl⟩ | ⟨no, why⟩
  · let out : Option V128 := (Spec.lanes_ (.X lt M ok) v).bind fun ls => if i.toNat < ls.length then Spec.inv_lanes_ (.X lt M ok) (ls.set i.toNat (Spec.lpacknum_ lt n)) else none
    refine right_vector (vs := [vector v, .CONST _ n]) (below := below) h out (fun ws' vs' z' o e' r' => ?_) (fun w e => ?_) ?_
    · rw [h] at e'
      cases r' with
      | vreplace_lane _ _ e less e₁ =>
        cases e'
        exact ⟨rfl, rfl, _, (congrArg (Option.bind · _) e).trans ((ite_eq_left less).trans e₁), rfl⟩
    · obtain ⟨ls, e₁, e₂⟩ := Option.bind_eq_some_iff.mp e
      by_cases less : i.toNat < ls.length
      · exact .vreplace_lane _ ok e₁ less ((ite_eq_left less).symm.trans e₂)
      · exact nomatch (ite_eq_right less).symm.trans e₂
    · simp only [numeric, vectorial, Spec.lanetype, num?_const, Option.bind_eq_bind, Option.bind_some, out]
      cases Spec.lanes_ (.X lt M ok) v with
      | none => rfl
      | some ls =>
        exact congrArg (Option.bind · _) (bind_pair _ below)
  · have : numeric P.choices (.VREPLACE_LANE (.X lt M ok) i) vals = none := by
      rcases vals with _ | ⟨w, _ | ⟨v, vs⟩⟩
      · rfl
      · cases w <;> rfl
      · cases v with
        | VCONST vt v => simp only [numeric, vectorial, Spec.lanetype, why w vt v vs rfl, Option.bind_eq_bind, Option.bind_none]
        | _ => cases w <;> rfl
    rw [this]
    refine right_none fun ws vs' z' o e' r => ?_
    rw [h] at e'
    cases r; exact no _ _ _ _ e'

theorem lunpack_const (nt : NumType) (m : Num_ (Spec.lunpack nt.toLaneType)) : some (Val.CONST (Spec.lunpack nt.toLaneType) m) = some (.CONST nt (cast (Num__of_NumType nt) m)) := by cases nt <;> rfl

theorem packed_lane (pt : PackType) {sx : Sx} (l : Lane_ pt.toLaneType) {n : Num_ .I32} (e : Spec.extend__ (Spec.psize pt) 32 sx (cast (Lane__of_PackType pt) l) = some n) :
    some (i32 (extendNat (Spec.lsize pt.toLaneType) 32 sx (laneNat pt.toLaneType l))) = some (.CONST .I32 n) := by
  rw [extend_nat (by cases pt <;> decide) (by cases pt <;> decide)] at e
  cases e; cases pt <;> rfl

theorem right_vextract_lane {sh : Shape} {sx? : Option Sx} {i : LaneIdx} {ok' : Instr.VEXTRACT_LANE_ok sh sx? i} : Right H P.choices c (.VEXTRACT_LANE sh sx? i ok') (compute P (.VEXTRACT_LANE sh sx? i ok') c) := by
  rw [compute_eq]
  generalize h : c.frame.vals = vals
  rcases one_vec vals with ⟨v, below, rfl⟩ | no
  · let out : Option Val := ((Spec.lanes_ sh v).bind fun ls => ls[i.toNat]?).bind fun l => match sx? with
      | none => (Spec.lunpacknum_ (Spec.lanetype sh) l).map (.CONST _)
      | some sx => some (i32 (extendNat (Spec.lsize (Spec.lanetype sh)) 32 sx (laneNat _ l)))
    refine right_answer (vs := [vector v]) (below := below) h out (fun ws' vs' z' o e' r' => ?_) (fun w e => ?_) ?_
    · rw [h] at e'
      cases r' with
      | vextract_lane_num _ ok'' ok''' e e₁ e₂ e₃ =>
        cases e'
        have first := (congrArg (Option.bind · fun ls => ls[i.toNat]?) e).trans e₁
        refine ⟨rfl, rfl, .CONST _ _, (congrArg (Option.bind · _) first).trans ((congrArg (Option.map (Val.CONST _)) e₂).trans ?_), rfl⟩
        subst e₃
        exact lunpack_const _ _
      | vextract_lane_pack _ ok'' ok''' e e₁ e₂ =>
        cases e'
        have first := (congrArg (Option.bind · fun ls => ls[i.toNat]?) e).trans e₁
        refine ⟨rfl, rfl, .CONST .I32 _, (congrArg (Option.bind · _) first).trans ?_, rfl⟩
        exact packed_lane _ _ e₂
    · obtain ⟨l, e₁, e₂⟩ := Option.bind_eq_some_iff.mp e
      obtain ⟨ls, e₃, e₄⟩ := Option.bind_eq_some_iff.mp e₁
      obtain ⟨lt, M, ok⟩ := sh
      have number (nt : NumType) (ok : Shape.X_ok nt.toLaneType M) (ok' : Instr.VEXTRACT_LANE_ok (.X nt.toLaneType M ok) none i) {ls : List (Lane_ nt.toLaneType)} {l : Lane_ nt.toLaneType} {m : Num_ (Spec.lunpack nt.toLaneType)}
          (e₃ : Spec.lanes_ (.X nt.toLaneType M ok) v = some ls) (e₄ : ls[i.toNat]? = some l) (e₅ : Spec.lunpacknum_ nt.toLaneType l = some m) :
          Redex H P.choices c.state [vector v] (.VEXTRACT_LANE (.X nt.toLaneType M ok) none i ok') c.state [.CONST nt (cast (Num__of_NumType nt) m)] := .vextract_lane_num _ ok ok' e₃ e₄ e₅ rfl
      have packed (pt : PackType) (sx : Sx) (ok : Shape.X_ok pt.toLaneType M) (ok' : Instr.VEXTRACT_LANE_ok (.X pt.toLaneType M ok) (some sx) i) {ls : List (Lane_ pt.toLaneType)} {l : Lane_ pt.toLaneType}
          (e₃ : Spec.lanes_ (.X pt.toLaneType M ok) v = some ls) (e₄ : ls[i.toNat]? = some l) :
          Redex H P.choices c.state [vector v] (.VEXTRACT_LANE (.X pt.toLaneType M ok) (some sx) i ok') c.state [(i32 (extendNat (Spec.psize pt) 32 sx (cast (Lane__of_PackType pt) l).toNat)).toInstr] :=
        .vextract_lane_pack _ ok ok' e₃ e₄ (extend_nat (by cases pt <;> decide) (by cases pt <;> decide) sx _)
      cases sx? with
      | none =>
        obtain ⟨m, e₅, rfl⟩ := Option.map_eq_some_iff.mp e₂
        cases lt with
        | I32 => exact number .I32 ok ok' e₃ e₄ e₅
        | I64 => exact number .I64 ok ok' e₃ e₄ e₅
        | F32 => exact number .F32 ok ok' e₃ e₄ e₅
        | F64 => exact number .F64 ok ok' e₃ e₄ e₅
        | I8 => exact (ok'.mpr (by decide : LaneType.I8 ≠ .I32) rfl).elim
        | I16 => exact (ok'.mpr (by decide : LaneType.I16 ≠ .I32) rfl).elim
      | some sx =>
        cases e₂
        cases lt with
        | I8 => exact packed .I8 sx ok ok' e₃ e₄
        | I16 => exact packed .I16 sx ok ok' e₃ e₄
        | I32 | I64 | F32 | F64 => exact (ok'.mp (by simp) rfl).elim
    · simp only [numeric, vectorial, Option.bind_eq_bind, out]
      cases Spec.lanes_ sh v with
      | none => rfl
      | some ls =>
        simp only [Option.bind_some]
        cases ls[i.toNat]? with
        | none => rfl
        | some l =>
          cases sx? with
          | none => simp only [Option.bind_some]; cases Spec.lunpacknum_ (Spec.lanetype sh) l <;> rfl
          | some sx => rfl
  · rw [show numeric P.choices (.VEXTRACT_LANE sh sx? i ok') vals = none by no_vector vals no]
    without no h

end Wasm.Machine
