import Wasm.Document
import Wasm.Steps.Vectors

/-!
# Conversions of vectors, and the relaxed dot product with a sum

The source says by a relation what these operators give, and the machine by a function (spec 016 FR16).
-/

namespace Wasm.Machine

open Steps Operators.Open

variable {H : Host} {P : Profile} {c : Config}

theorem relaxed2_some {P : Choices} {X : Type} (R : Relaxed2) (x y : X) : ∃ z, Spec.relaxed2 P R x y = some z := by
  obtain ⟨i, hi⟩ := R
  unfold Spec.relaxed2
  split
  · rcases hi with rfl | rfl <;> exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

section
attribute [local irreducible] Spec.lanes_ Spec.inv_lanes_ Spec.extend__ Spec.ivrelaxed_dot_ Spec.ivadd_pairwise_ Spec.vbinop_ Spec.relaxed2

/-- The function, for the shapes that the operator has. -/
theorem dotAdd_eq {P : Choices} {M_1 M_2 : Dim} (ok_1 : Shape.X_ok .I8 M_1) (ok_2 : Shape.X_ok .I32 M_2) (ok_1' : IShape.mk_ok (.X .I8 M_1 ok_1)) (ok_2' : IShape.mk_ok (.X .I32 M_2 ok_2))
    (op : VExtTernOp ⟨.X .I8 M_1 ok_1, ok_1'⟩ ⟨.X .I32 M_2 ok_2, ok_2'⟩) (v_1 v_2 v_3 : V128) : dotAdd P ⟨.X .I8 M_1 ok_1, ok_1'⟩ ⟨.X .I32 M_2 ok_2, ok_2'⟩ op v_1 v_2 v_3 =
      (Spec.relaxed2 P P.R_idot_add 16 32).bind fun N => (Spec.lanes_ (.X .I8 M_1 ok_1) v_1).bind fun is_1 => (Spec.lanes_ (.X .I8 M_1 ok_1) v_2).bind fun is_2 =>
      (is_1.mapM fun i => Spec.extend__ 8 N .S i).bind fun js_1 => (Spec.relaxed2 P P.R_idot Sx.S Sx.U).bind fun sx => (is_2.mapM fun i => Spec.extend__ 8 N sx i).bind fun js_2 =>
      (Spec.ivrelaxed_dot_ P N js_1 js_2).bind fun sums => (sums.mapM fun i => Spec.extend__ N 32 .S i).bind fun sums => (Spec.ivadd_pairwise_ 32 sums).bind fun sums =>
      (Spec.inv_lanes_ (.X .I32 M_2 ok_2) sums).bind fun v => Spec.vbinop_ P (.X .I32 M_2 ok_2) .ADD v v_3 := rfl

theorem bind_some {α β : Type} {o : Option α} {f : α → Option β} {a : α} {b : β} (h : o = some a) (k : f a = some b) : o.bind f = some b := by subst h; exact k

theorem some_bind {α β : Type} {o : Option α} {f : α → Option β} {b : β} (h : o.bind f = some b) : ∃ a, o = some a ∧ f a = some b := Option.bind_eq_some_iff.mp h

/-- The relaxed dot product with a sum: the vectors that the relation has are those of the list. -/
theorem dotAdd_iff {P : Choices} {sh_1 sh_2 : IShape} {op : VExtTernOp sh_1 sh_2} {v_1 v_2 v_3 v : V128} : Spec.vextternop__ P sh_1 sh_2 op v_1 v_2 v_3 v ↔ ∃ out, dotAdd P sh_1 sh_2 op v_1 v_2 v_3 = some out ∧ v ∈ out := by
  obtain ⟨sx, hsx⟩ := relaxed2_some (P := P) P.R_idot Sx.S Sx.U
  constructor
  · intro h
    cases h with
    | clause_1 h h_1 h_2 h_3 h_4 a b c d e f g k l m n o =>
      subst b
      simp only [hsx, Option.bind_eq_bind, Option.bind_some] at f
      refine ⟨_, (dotAdd_eq h h_2 h_1 h_3 _ v_1 v_2 v_3).trans ?_, o⟩
      exact bind_some a (bind_some c (bind_some d (bind_some e (bind_some hsx (bind_some f (bind_some g (bind_some k (bind_some l (bind_some m n)))))))))
  · rintro ⟨out, h, o⟩
    obtain ⟨⟨lt_1, M_1, ok_1⟩, ok_1'⟩ := sh_1
    obtain ⟨⟨lt_2, M_2, ok_2⟩, ok_2'⟩ := sh_2
    cases lt_1 <;> cases lt_2
    case I8.I32 =>
      obtain ⟨N, a, h⟩ := some_bind ((dotAdd_eq ok_1 ok_2 ok_1' ok_2' op v_1 v_2 v_3).symm.trans h)
      obtain ⟨is_1, c, h⟩ := some_bind h
      obtain ⟨is_2, d, h⟩ := some_bind h
      obtain ⟨js_1, e, h⟩ := some_bind h
      obtain ⟨sx', hsx', h⟩ := some_bind h
      cases hsx.symm.trans hsx'
      obtain ⟨js_2, f, h⟩ := some_bind h
      obtain ⟨sums, g, h⟩ := some_bind h
      obtain ⟨sums', k, h⟩ := some_bind h
      obtain ⟨sums'', l, h⟩ := some_bind h
      obtain ⟨w, m, n⟩ := some_bind h
      cases op
      refine .clause_1 (N := N) ok_1 ok_1' ok_2 ok_2' _ a rfl c d e ?_ g k l m n o
      simp only [hsx, Option.bind_eq_bind, Option.bind_some]; exact f
    all_goals cases h
end

theorem right_vextternop {sh_2 sh_1 : IShape} {op : VExtTernOp sh_1 sh_2} : Right H P.choices c (.VEXTTERNOP sh_2 sh_1 op) (compute P (.VEXTTERNOP sh_2 sh_1 op) c) := by
  rw [compute_eq]
  generalize h : c.frame.vals = vals
  rcases three_vecs vals with ⟨v_3, v_2, v_1, below, rfl⟩ | no
  · refine right_listed (vs := [vector v_1, vector v_2, vector v_3]) (below := below) h (l := dotAdd P.choices sh_1 sh_2 op v_1 v_2 v_3) (fun ws' vs' z' o e' r' => ?_) (fun out e n m => .vextternop _ (dotAdd_iff.mpr ⟨out, e, m⟩) rfl) rfl
    rw [h] at e'
    cases r' with | vextternop _ e e₁ => cases e'; subst e₁; obtain ⟨out, e, m⟩ := dotAdd_iff.mp e; exact ⟨rfl, rfl, _, e, _, m, rfl⟩
  · rw [show numeric P.choices (.VEXTTERNOP sh_2 sh_1 op) vals = none by no_vector vals no]
    without no h

/-! ## Conversions -/

theorem total_ofLanes (sh : Shape) (rs : List (Results (Lane_ (Spec.lanetype sh)))) (len : rs.length = (Spec.dim sh).i) (each : ∀ r ∈ rs, ∀ k, k < r.count → (r.get k).isSome) : Total (some (ofLanes sh rs)) := by
  intro k less
  have all : ∀ {rs : List (Results (Lane_ (Spec.lanetype sh)))}, (∀ r ∈ rs, ∀ k, k < r.count → (r.get k).isSome) → ∀ k, k < (Results.each rs).count → ∃ as, (Results.each rs).get k = some as ∧ as.length = rs.length := by
    intro rs
    induction rs with
    | nil => intro _ k _; exact ⟨[], rfl, rfl⟩
    | cons r rs ih =>
      intro each k less
      have pos : 0 < (Results.each rs).count := Nat.pos_of_ne_zero fun zero => by simp [Results.each, zero] at less
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (each r (.head _) (k / (Results.each rs).count) (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact less)))
      obtain ⟨as, has, l⟩ := ih (fun r m => each r (.tail _ m)) (k % (Results.each rs).count) (Nat.mod_lt _ pos)
      exact ⟨a :: as, by simp [Results.each, ha, has], by simp [l]⟩
  obtain ⟨as, has, l⟩ := all each k less
  obtain ⟨v, hv⟩ := (Sentences.lanes_are_bijective sh).2.1 as (by rw [l, len])
  have : (ofLanes sh rs).get k = some v := (congrArg (Option.bind · _) has).trans (((Sentences.lanes_are_bijective sh).2.2 v as).mp hv)
  rw [this]; rfl

/-- The lanes that a conversion is made from. -/
def chosen {α : Type} (half : Option HalfOp) (M_2 : Nat) (cs : List α) : List α := match half with
  | some h => (cs.drop (Spec.half h 0 M_2)).take M_2
  | none => cs

/-- The lanes behind those that are converted. -/
def filled {α : Type} (zero : Option ZeroOp) (M_1 : Nat) (z : Option α) : Option (List α) := match zero with
  | some _ => z.map (List.replicate M_1 ·)
  | none => some []

/-- What the relation has, as a list: the lanes of a half or all of them, converted, with zeros behind them where the operator says so. -/
def convertList (P : Choices) (sh_1 sh_2 : Shape) (op : VCvtOp sh_1 sh_2) (v : V128) : Option (List V128) :=
  (Spec.halfop sh_1 sh_2 op).bind fun half => (Spec.zeroop sh_1 sh_2 op).bind fun zero => (Spec.lanes_ sh_1 v).bind fun cs =>
  ((chosen half (Spec.dim sh_2).i cs).mapM fun c => Spec.lcvtop__ P sh_1 sh_2 op c).bind fun laness => (filled zero (Spec.dim sh_1).i ((Spec.zero (Spec.lanetype sh_2)).map fun z => [z])).bind fun more =>
  (Spec.setproduct_ (laness ++ more)).mapM fun cs => Spec.inv_lanes_ sh_2 cs

theorem convertLanes_eq (P : Choices) (sh_1 sh_2 : Shape) (op : VCvtOp sh_1 sh_2) (v : V128) : convertLanes P sh_1 sh_2 op v =
    (Spec.halfop sh_1 sh_2 op).bind fun half => (Spec.zeroop sh_1 sh_2 op).bind fun zero => (Spec.lanes_ sh_1 v).bind fun cs =>
    ((chosen half (Spec.dim sh_2).i cs).mapM (convertLane P sh_1 sh_2 op)).bind fun out => (filled zero (Spec.dim sh_1).i ((Spec.zero (Spec.lanetype sh_2)).map fun z => Results.one z)).bind fun more =>
    some (ofLanes sh_2 (out ++ more)) := by
  unfold convertLanes
  simp only [Option.bind_eq_bind]
  cases Spec.halfop sh_1 sh_2 op with
  | none => rfl
  | some half =>
    cases Spec.zeroop sh_1 sh_2 op with
    | none => rfl
    | some zero =>
      cases Spec.lanes_ sh_1 v with
      | none => rfl
      | some cs =>
        simp only [Option.bind_some]
        cases half <;> cases zero <;> simp only [chosen, filled] <;> congr 1 <;> funext out
        · simp
        · cases Spec.zero (Spec.lanetype sh_2) <;> rfl
        · simp
        · cases Spec.zero (Spec.lanetype sh_2) <;> rfl

/-- A conversion of all lanes, without zeros behind them, has lanes of one size. -/
theorem same_size (sh_1 sh_2 : Shape) (op : VCvtOp sh_1 sh_2) (e : Spec.halfop sh_1 sh_2 op = some none) (e' : Spec.zeroop sh_1 sh_2 op = some none) : Spec.lsize (Spec.lanetype sh_1) = Spec.lsize (Spec.lanetype sh_2) := by
  obtain ⟨lt_1, M_1, h_1⟩ := sh_1
  obtain ⟨lt_2, M_2, h_2⟩ := sh_2
  cases lt_1 <;> cases lt_2 <;> first
    | rfl
    | (cases op <;> first
        | (simp [Spec.halfop] at e; done)
        | (simp [Spec.zeroop] at e'; done)
        | (rename_i ok
           rcases ok with ⟨⟨size, _⟩, no⟩ | ⟨_, no⟩ <;> first
             | exact absurd size (by decide)
             | (subst no; simp [Spec.halfop] at e; done)
             | (subst no; simp [Spec.zeroop] at e'; done)))

/-- Lanes of one size are equally many. -/
theorem equally_many {lt_1 lt_2 : LaneType} {M_1 M_2 : Dim} (h_1 : Shape.X_ok lt_1 M_1) (h_2 : Shape.X_ok lt_2 M_2) (h : Spec.lsize lt_1 = Spec.lsize lt_2) : M_1.i = M_2.i := by
  have a : Spec.lsize lt_1 * M_1.i = 128 := h_1
  have b : Spec.lsize lt_2 * M_2.i = 128 := h_2
  rw [← h] at b
  exact Nat.eq_of_mul_eq_mul_left (Document.lsize_pos lt_1) (a.trans b.symm)

/-- How many lanes a conversion gives. -/
theorem chosen_length {sh_1 sh_2 : Shape} {op : VCvtOp sh_1 sh_2} {half : Option HalfOp} {zero : Option ZeroOp} (hh : Spec.halfop sh_1 sh_2 op = some half) (hz : Spec.zeroop sh_1 sh_2 op = some zero) {α : Type}
    {cs : List α} (len : cs.length = (Spec.dim sh_1).i) : (chosen half (Spec.dim sh_2).i cs).length + (if zero.isSome then (Spec.dim sh_1).i else 0) = (Spec.dim sh_2).i := by
  obtain ⟨lt_1, M_1, h_1⟩ := sh_1
  obtain ⟨lt_2, M_2, h_2⟩ := sh_2
  simp only [Spec.dim] at len ⊢
  cases half with
  | some half =>
    obtain ⟨none_, twice⟩ := Document.of_half _ _ _ _ hh
    have many : M_1.i = 2 * M_2.i := Document.half_as_many h_1 h_2 twice
    cases hz.symm.trans none_
    cases half <;> simp [chosen, Spec.half, len, many] <;> omega
  | none =>
    cases zero with
    | some zero =>
      obtain ⟨_, twice⟩ := Document.of_zero _ _ _ _ hz
      have many : M_2.i = 2 * M_1.i := Document.half_as_many h_2 h_1 twice
      simp only [chosen, len, Option.isSome_some, ite_true]; omega
    | none => simpa [chosen, len] using equally_many h_1 h_2 (same_size _ _ _ hh hz)

section
attribute [local irreducible] Spec.lanes_ Spec.inv_lanes_ Spec.lcvtop__ Spec.setproduct_ Spec.halfop Spec.zeroop Spec.zero

theorem filled_some {lt : LaneType} {n : Nat} {z : Lane_ lt} (h : Spec.zero lt = some z) : filled (some .ZERO) n ((Spec.zero lt).map fun z => [z]) = some (List.replicate n [z]) := by rw [h]; rfl

/-- spec 016 FR16: the vectors that the relation has for a conversion are those of the list. -/
theorem convertList_iff {P : Choices} {sh_1 sh_2 : Shape} {op : VCvtOp sh_1 sh_2} {v w : V128} : Spec.vcvtop__ P sh_1 sh_2 op v w ↔ ∃ out, convertList P sh_1 sh_2 op v = some out ∧ w ∈ out := by
  constructor
  · intro h
    cases h with
    | clause_1 h_1 h_2 half zero e each all back is_in =>
      subst all
      exact ⟨_, bind_some half (bind_some zero (bind_some e (bind_some each (bind_some rfl (by rw [List.append_nil]; exact back))))), is_in⟩
    | clause_2 h_1 h_2 half e fits part each all back is_in =>
      subst all part
      obtain ⟨zero, -⟩ := Document.of_half _ _ _ _ half
      exact ⟨_, bind_some half (bind_some zero (bind_some e (bind_some each (bind_some rfl (by rw [List.append_nil]; exact back))))), is_in⟩
    | clause_3 h_1 h_2 zero e each z all back is_in =>
      subst all
      obtain ⟨half, -⟩ := Document.of_zero _ _ _ _ zero
      exact ⟨_, bind_some half (bind_some zero (bind_some e (bind_some each (bind_some (filled_some z) back)))), is_in⟩
  · rintro ⟨out, h, is_in⟩
    obtain ⟨half, e_1, h⟩ := some_bind h
    obtain ⟨zero, e_2, h⟩ := some_bind h
    obtain ⟨cs, e_3, h⟩ := some_bind h
    obtain ⟨laness, e_4, h⟩ := some_bind h
    obtain ⟨more, e_5, h⟩ := some_bind h
    have len : cs.length = (Spec.dim sh_1).i := by
      obtain ⟨cs', e, l⟩ := (Sentences.lanes_are_bijective sh_1).1 v
      rw [e_3] at e; cases e; exact l
    have count := chosen_length e_1 e_2 len
    obtain ⟨lt_1, M_1, h_1⟩ := sh_1
    obtain ⟨lt_2, M_2, h_2⟩ := sh_2
    cases half with
    | some half =>
      obtain ⟨none_, twice⟩ := Document.of_half _ _ _ _ e_1
      have many : M_1.i = 2 * M_2.i := Document.half_as_many h_1 h_2 twice
      cases e_2.symm.trans none_
      cases e_5
      rw [List.append_nil] at h
      refine .clause_2 h_1 h_2 e_1 e_3 ?_ rfl e_4 rfl h is_in
      have len : cs.length = M_1.i := len
      cases half <;> simp only [Spec.half] <;> omega
    | none =>
      cases zero with
      | some zero =>
        obtain ⟨z, e⟩ := Document.zero_isSome lt_2
        cases (filled_some e).symm.trans e_5
        exact .clause_3 h_1 h_2 e_2 e_3 e_4 e rfl h is_in
      | none =>
        cases e_5
        rw [List.append_nil] at h
        have size : M_1 = M_2 := Document.dim_ext (equally_many h_1 h_2 (same_size _ _ _ e_1 e_2))
        subst size
        exact .clause_1 h_1 h_2 e_1 e_2 e_3 e_4 rfl h is_in
end

theorem same_length {α : Type} : ∀ {rs : List (Results α)} {ls : List (List α)}, SameEach rs ls → rs.length = ls.length
  | [], [], _ => rfl
  | r :: rs, l :: ls, h => by simp [same_length h.2]
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem total_lane {P : Choices} {sh_1 sh_2 : Shape} {op : VCvtOp sh_1 sh_2} {l : Lane_ (Spec.lanetype sh_1)} : Total (convertLane P sh_1 sh_2 op l) := by
  have relaxed {N N' : Nat} {sx : Sx} {z : fN N} : Total (relaxedTrunc P N N' sx z) := by
    unfold relaxedTrunc
    split
    · cases Spec.trunc__ N N' sx z with
      | none => trivial
      | some i? => cases i? <;> exact fun _ _ => rfl
    · cases Spec.trunc_sat__ N N' sx z with
      | none => trivial
      | some i? => exact total_list (some i?.toList)
  obtain ⟨lt_1, M_1, h_1⟩ := sh_1
  obtain ⟨lt_2, M_2, h_2⟩ := sh_2
  cases lt_1 <;> cases lt_2
  case F32.F64 => exact total_resized (P := P) Numbers.width_64 l fun _ => Spec.lcvtop__ P (.X .F32 M_1 h_1) (.X .F64 M_2 h_2) op l
  case F64.F32 => exact total_resized (P := P) Numbers.width_32 l fun _ => Spec.lcvtop__ P (.X .F64 M_1 h_1) (.X .F32 M_2 h_2) op l
  case F32.I32 => cases op <;> first | exact relaxed | exact total_list (Spec.lcvtop__ P (.X .F32 M_1 h_1) (.X .I32 M_2 h_2) _ l)
  case F32.I64 => cases op <;> first | exact relaxed | exact total_list (Spec.lcvtop__ P (.X .F32 M_1 h_1) (.X .I64 M_2 h_2) _ l)
  case F64.I32 => cases op <;> first | exact relaxed | exact total_list (Spec.lcvtop__ P (.X .F64 M_1 h_1) (.X .I32 M_2 h_2) _ l)
  case F64.I64 => cases op <;> first | exact relaxed | exact total_list (Spec.lcvtop__ P (.X .F64 M_1 h_1) (.X .I64 M_2 h_2) _ l)
  all_goals first
    | exact total_list _
    | exact nomatch op

theorem total_mapM {α γ : Type} {f : γ → Option (Results α)} (h : ∀ c, Total (f c)) : ∀ {cs : List γ} {rs : List (Results α)}, cs.mapM f = some rs → ∀ r ∈ rs, ∀ k, k < r.count → (r.get k).isSome
  | [], rs, e => by simp at e; subst e; simp
  | c :: cs, rs, e => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨r, hr, rs', hrs, e⟩ := e
    cases e
    intro r' m
    rcases List.mem_cons.mp m with rfl | m
    · have := h c; rw [hr] at this; exact this
    · exact total_mapM h hrs r' m

section
attribute [local irreducible] Spec.lanes_ Spec.inv_lanes_ Spec.lcvtop__ Spec.setproduct_ Spec.halfop Spec.zeroop Spec.zero convertLane

/-- spec 016 FR3, FR16: the machine has the vectors of the list, and each has its number. -/
theorem convert_same {P : Choices} (sh_1 sh_2 : Shape) (op : VCvtOp sh_1 sh_2) (v : V128) : Same (convertLanes P sh_1 sh_2 op v) (convertList P sh_1 sh_2 op v) ∧ Total (convertLanes P sh_1 sh_2 op v) := by
  rw [convertLanes_eq]
  unfold convertList
  cases e_1 : Spec.halfop sh_1 sh_2 op with
  | none => exact ⟨trivial, trivial⟩
  | some half =>
    cases e_2 : Spec.zeroop sh_1 sh_2 op with
    | none => exact ⟨trivial, trivial⟩
    | some zero =>
      obtain ⟨cs, e_3, len⟩ := (Sentences.lanes_are_bijective sh_1).1 v
      have count := chosen_length e_1 e_2 len
      simp only [e_3, Option.bind_some]
      rcases mapM_same (convertLane_same (P := P) sh_1 sh_2 op) (chosen half (Spec.dim sh_2).i cs) with ⟨n_1, n_2⟩ | ⟨rs, ls, s_1, s_2, each, l⟩
      · rw [n_1, n_2]; exact ⟨trivial, trivial⟩
      · rw [s_1, s_2]
        simp only [Option.bind_some]
        obtain ⟨z, hz⟩ := Document.zero_isSome (Spec.lanetype sh_2)
        have total := total_mapM (fun c => total_lane (P := P) (op := op) (l := c)) s_1
        cases zero with
        | none =>
          simp only [filled, Option.bind_some, List.append_nil]
          have n : ls.length = (Spec.dim sh_2).i := by simpa [l] using count
          exact ⟨ofLanes_same sh_2 each n, total_ofLanes sh_2 rs (by rw [same_length each, n]) total⟩
        | some zero =>
          cases zero
          have f_1 : filled (some .ZERO) (Spec.dim sh_1).i ((Spec.zero (Spec.lanetype sh_2)).map fun z => Results.one z) = some (List.replicate (Spec.dim sh_1).i (.one z)) := by rw [hz]; rfl
          rw [f_1, filled_some hz]
          simp only [Option.bind_some]
          have both := same_append each (same_replicate z (Spec.dim sh_1).i)
          have n : (ls ++ List.replicate (Spec.dim sh_1).i [z]).length = (Spec.dim sh_2).i := by simpa [l] using count
          refine ⟨ofLanes_same sh_2 both n, total_ofLanes sh_2 _ (by rw [same_length both, n]) fun r m => ?_⟩
          rcases List.mem_append.mp m with m | m
          · exact total r m
          · rw [List.eq_of_mem_replicate m]; exact fun _ _ => rfl
end

/-- spec 016 FR16: a conversion of vectors has the results of its rules. -/
theorem right_vcvtop {sh_2 sh_1 : Shape} {op : VCvtOp sh_1 sh_2} : Right H P.choices c (.VCVTOP sh_2 sh_1 op) (compute P (.VCVTOP sh_2 sh_1 op) c) := by
  rw [compute_eq]
  generalize h : c.frame.vals = vals
  rcases one_vec vals with ⟨v, below, rfl⟩ | no
  · obtain ⟨same, total⟩ := convert_same (P := P.choices) sh_1 sh_2 op v
    have only : ∀ ws' vs' z' o, c.frame.vals = vs'.reverse ++ ws' → Redex H P.choices c.state vs' (.VCVTOP sh_2 sh_1 op) z' o →
        ws' = below ∧ z' = c.state ∧ ∃ out, convertList P.choices sh_1 sh_2 op v = some out ∧ ∃ n ∈ out, o = [(vector n).toInstr] := fun ws' vs' z' o e' r' => by
      rw [h] at e'
      cases r' with | vcvtop _ e e₁ => cases e'; subst e₁; obtain ⟨out, e, m⟩ := convertList_iff.mp e; exact ⟨rfl, rfl, _, e, _, m, rfl⟩
    have each : ∀ out, convertList P.choices sh_1 sh_2 op v = some out → ∀ n ∈ out, Redex H P.choices c.state [vector v] (.VCVTOP sh_2 sh_1 op) c.state [(vector n).toInstr] :=
      fun out e n m => .vcvtop _ (convertList_iff.mpr ⟨out, e, m⟩) rfl
    have answer : numeric P.choices (.VCVTOP sh_2 sh_1 op) (.VCONST .V128 v :: below) = (converted (convertLanes P.choices sh_1 sh_2 op v)).map (·, below) := rfl
    rw [answer]
    have none_ : (∀ out, convertList P.choices sh_1 sh_2 op v = some out → out = []) → Right H P.choices c (.VCVTOP sh_2 sh_1 op) none := fun empty =>
      right_none fun ws vs z' o e' r => by
        obtain ⟨-, -, out, e, n, m, -⟩ := only _ _ _ _ e' r
        rw [empty out e] at m; cases m
    generalize convertLanes P.choices sh_1 sh_2 op v = r at same total
    generalize convertList P.choices sh_1 sh_2 op v = l at same only each none_
    cases r with
    | none =>
      cases l with
      | none => exact none_ (by simp)
      | some l => exact same.elim
    | some r =>
      cases l with
      | none => exact same.elim
      | some l =>
        have empty := same_empty same total
        by_cases zero : r.count = 0
        · simpa [converted, zero] using none_ (by simp [empty.mp zero])
        · refine right_vectors (vs := [vector v]) (below := below) h same total (fun ws' vs' z' o e' r' => ?_) each (fun e => ?_) ?_
          · obtain ⟨h₁, h₂, out, e, x⟩ := only _ _ _ _ e' r'
            exact ⟨h₁, h₂, out, e, .inl x⟩
          · cases e; exact (zero (empty.mpr rfl)).elim
          · simp only [converted, vectors, zero, ite_false]; rfl
  · rw [show numeric P.choices (.VCVTOP sh_2 sh_1 op) vals = none by no_vector vals no]
    without no h

/-! ## Each result of an operator on vectors has its number -/

theorem total_lanes {γ : Type} (sh : Shape) {f : γ → Option (Results (Lane_ (Spec.lanetype sh)))} (h : ∀ c, Total (f c)) (cs : List γ) (len : cs.length = (Spec.dim sh).i) : Total ((cs.mapM f).bind fun rs => some (ofLanes sh rs)) := by
  cases e : cs.mapM f with
  | none => trivial
  | some rs =>
    have l : rs.length = cs.length := by
      clear len
      induction cs generalizing rs with
      | nil => simp at e; subst e; rfl
      | cons c cs ih =>
        simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
        obtain ⟨r, hr, rs', hrs, e⟩ := e
        cases e; simp [ih _ hrs]
    exact total_ofLanes sh rs (by rw [l, len]) (total_mapM h e)

theorem total_float1 {P : Choices} {N M E B : Nat} (w : Numbers.Width N M E B) {fnn : Fnn} {D : Dim} {op : VUnOp.Fnn fnn D} {z : fN N} : Total (float1 P N op z) := by
  cases op <;> simp only [float1]
  case ABS => exact total_list (some _)
  case NEG => exact total_list (some _)
  all_goals exact total_computed w _ _

theorem total_relaxedOf {P : Choices} {N M E B : Nat} (w : Numbers.Width N M E B) (R : Relaxed4) (z_1 z_2 : fN N) (out : Unit → Option (List (fN N))) : Total (relaxedOf P R z_1 z_2 out) := by
  unfold relaxedOf
  split
  · split
    · exact total_nans w _
    · exact total_one _
    · exact total_one _
    · split <;> exact total_one _
  · exact total_list _

theorem total_float2 {P : Choices} {N M E B : Nat} (w : Numbers.Width N M E B) {fnn : Fnn} {D : Dim} {op : VBinOp.Fnn fnn D} {z_1 z_2 : fN N} : Total (float2 P N op z_1 z_2) := by
  cases op <;> simp only [float2] <;> first
    | exact total_computed w _ _
    | exact total_list _
    | exact total_relaxedOf w _ _ _ _

theorem total_float3 {P : Choices} {N M E B : Nat} (w : Numbers.Width N M E B) {fnn : Fnn} {D : Dim} {op : VTernOp.Fnn fnn D} {z_1 z_2 z_3 : fN N} : Total (float3 P N op z_1 z_2 z_3) := by
  cases op <;> simp only [float3] <;> exact total_computed w _ _

section
attribute [local irreducible] Spec.lanes_ Spec.vunop_ Spec.vbinop_ Spec.vternop_ float1 float2 float3 ofLanes

theorem single : Numbers.Width (Spec.sizenn .F32) 23 8 127 := Numbers.width_32
theorem double : Numbers.Width (Spec.sizenn .F64) 52 11 1023 := Numbers.width_64

theorem total_vunop {P : Choices} {sh : Shape} {op : VUnOp sh} (v : V128) : Total (vunop P sh op v) := by
  obtain ⟨lt, M, h⟩ := sh
  have one (sh : Shape) (f : Lane_ (Spec.lanetype sh) → Option (Results (Lane_ (Spec.lanetype sh)))) (each : ∀ a, Total (f a)) : Total (lanes1 sh f v) := by
    obtain ⟨cs, e, l⟩ := (Sentences.lanes_are_bijective sh).1 v
    have := total_lanes sh (f := f) each cs l
    unfold lanes1
    rw [e]
    exact this
  cases lt with
  | I32 => exact total_list (Spec.vunop_ P (.X .I32 M h) op v)
  | I64 => exact total_list (Spec.vunop_ P (.X .I64 M h) op v)
  | I8 => exact total_list (Spec.vunop_ P (.X .I8 M h) op v)
  | I16 => exact total_list (Spec.vunop_ P (.X .I16 M h) op v)
  | F32 => exact one (.X .F32 M h) (float1 P (Spec.sizenn .F32) op) fun z => total_float1 single
  | F64 => exact one (.X .F64 M h) (float1 P (Spec.sizenn .F64) op) fun z => total_float1 double

theorem total_vbinop {P : Choices} {sh : Shape} {op : VBinOp sh} (v_1 v_2 : V128) : Total (vbinop P sh op v_1 v_2) := by
  obtain ⟨lt, M, h⟩ := sh
  have both (sh : Shape) (f : Lane_ (Spec.lanetype sh) → Lane_ (Spec.lanetype sh) → Option (Results (Lane_ (Spec.lanetype sh)))) (each : ∀ a b, Total (f a b)) : Total (lanes2 sh f v_1 v_2) := by
    obtain ⟨cs, e, l⟩ := (Sentences.lanes_are_bijective sh).1 v_1
    obtain ⟨cs', e', l'⟩ := (Sentences.lanes_are_bijective sh).1 v_2
    have := total_lanes sh (f := fun p : Lane_ (Spec.lanetype sh) × Lane_ (Spec.lanetype sh) => f p.1 p.2) (fun p => each p.1 p.2) (cs.zip cs') (by rw [List.length_zip, l, l', Nat.min_self])
    unfold lanes2
    rw [e, e']
    exact this
  cases lt with
  | I32 => exact total_list (Spec.vbinop_ P (.X .I32 M h) op v_1 v_2)
  | I64 => exact total_list (Spec.vbinop_ P (.X .I64 M h) op v_1 v_2)
  | I8 => exact total_list (Spec.vbinop_ P (.X .I8 M h) op v_1 v_2)
  | I16 => exact total_list (Spec.vbinop_ P (.X .I16 M h) op v_1 v_2)
  | F32 => exact both (.X .F32 M h) (float2 P (Spec.sizenn .F32) op) fun a b => total_float2 single
  | F64 => exact both (.X .F64 M h) (float2 P (Spec.sizenn .F64) op) fun a b => total_float2 double

theorem total_vternop {P : Choices} {sh : Shape} {op : VTernOp sh} (v_1 v_2 v_3 : V128) : Total (vternop P sh op v_1 v_2 v_3) := by
  obtain ⟨lt, M, h⟩ := sh
  have all (sh : Shape) (f : Lane_ (Spec.lanetype sh) → Lane_ (Spec.lanetype sh) → Lane_ (Spec.lanetype sh) → Option (Results (Lane_ (Spec.lanetype sh)))) (each : ∀ a b c, Total (f a b c)) : Total (lanes3 sh f v_1 v_2 v_3) := by
    obtain ⟨cs, e, l⟩ := (Sentences.lanes_are_bijective sh).1 v_1
    obtain ⟨cs', e', l'⟩ := (Sentences.lanes_are_bijective sh).1 v_2
    obtain ⟨cs'', e'', l''⟩ := (Sentences.lanes_are_bijective sh).1 v_3
    have := total_lanes sh (f := fun p : Lane_ (Spec.lanetype sh) × Lane_ (Spec.lanetype sh) × Lane_ (Spec.lanetype sh) => f p.1 p.2.1 p.2.2) (fun p => each p.1 p.2.1 p.2.2) (cs.zip (cs'.zip cs''))
      (by rw [List.length_zip, List.length_zip, l, l', l'', Nat.min_self, Nat.min_self])
    unfold lanes3
    rw [e, e', e'']
    exact this
  cases lt with
  | I32 => exact total_list (Spec.vternop_ P (.X .I32 M h) op v_1 v_2 v_3)
  | I64 => exact total_list (Spec.vternop_ P (.X .I64 M h) op v_1 v_2 v_3)
  | I8 => exact total_list (Spec.vternop_ P (.X .I8 M h) op v_1 v_2 v_3)
  | I16 => exact total_list (Spec.vternop_ P (.X .I16 M h) op v_1 v_2 v_3)
  | F32 => exact all (.X .F32 M h) (float3 P (Spec.sizenn .F32) op) fun a b c => total_float3 single
  | F64 => exact all (.X .F64 M h) (float3 P (Spec.sizenn .F64) op) fun a b c => total_float3 double
end

end Wasm.Machine
