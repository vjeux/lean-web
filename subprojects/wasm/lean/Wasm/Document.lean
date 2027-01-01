import Wasm.Gen.DocumentNumerics
import Wasm.Numbers
import Wasm.Symmetric

/-!
# What the document says of functions that the source defines too

The chapter on numerics has formulas for many functions that the source defines itself. `Spec.document_iadd_` is what the formula of
`\iadd` says, and here is that it is the source's `Spec.iadd_` (spec 016 FR1). The formulas about single numbers become Lean by
themselves (`numerics.rs` of `wasm-gen`), and those about sequences and vectors by `document.spectec`, which quotes them.

Integers without bits are the one place where some of them differ, and there are none: the source has no signed interpretation of them.
-/

namespace Wasm.Document
open Numbers

variable {N : Nat} {P : Choices}

/-! ## Single numbers -/

theorem bool (c : Bool) : Spec.document_bool c = Spec.bool c := by cases c <;> rfl

theorem signed_ (i : Nat) : Spec.document_signed_ N i = Spec.signed_ N i := by unfold Spec.document_signed_ Spec.signed_; simp

theorem sat_u_ (i : Int) : Spec.document_sat_u_ N i = Spec.sat_u_ N i := rfl

theorem sat_s_ (i : Int) : Spec.document_sat_s_ N i = Spec.sat_s_ N i := rfl

theorem iadd_ (i_1 i_2 : iN N) : Spec.document_iadd_ N i_1 i_2 = Spec.iadd_ N i_1 i_2 := rfl

theorem isub_ (i_1 i_2 : iN N) : Spec.document_isub_ N i_1 i_2 = Spec.isub_ N i_1 i_2 := by
  unfold Spec.document_isub_ Spec.isub_
  rw [show ((i_1.toNat : Int) - (i_2.toNat : Int)) + ((2 ^ N : Nat) : Int) = ((2 ^ N + i_1.toNat : Nat) : Int) - (i_2.toNat : Int) by omega]

theorem imul_ (i_1 i_2 : iN N) : Spec.document_imul_ N i_1 i_2 = Spec.imul_ N i_1 i_2 := rfl

theorem idiv_ (sx : Sx) (i_1 i_2 : iN N) : Spec.document_idiv_ N sx i_1 i_2 = Spec.idiv_ N sx i_1 i_2 := by cases sx <;> rfl

theorem irem_ (sx : Sx) (i_1 i_2 : iN N) : Spec.document_irem_ N sx i_1 i_2 = Spec.irem_ N sx i_1 i_2 := by cases sx <;> rfl

theorem ieqz_ (i : iN N) : Spec.document_ieqz_ N i = Spec.ieqz_ N i := rfl

theorem inez_ (i : iN N) : Spec.document_inez_ N i = Spec.inez_ N i := rfl

theorem ieq_ (i_1 i_2 : iN N) : Spec.document_ieq_ N i_1 i_2 = Spec.ieq_ N i_1 i_2 := rfl

theorem ine_ (i_1 i_2 : iN N) : Spec.document_ine_ N i_1 i_2 = Spec.ine_ N i_1 i_2 := rfl

theorem ilt_ (sx : Sx) (i_1 i_2 : iN N) : Spec.document_ilt_ N sx i_1 i_2 = Spec.ilt_ N sx i_1 i_2 := by cases sx <;> rfl

theorem igt_ (sx : Sx) (i_1 i_2 : iN N) : Spec.document_igt_ N sx i_1 i_2 = Spec.igt_ N sx i_1 i_2 := by cases sx <;> rfl

theorem ile_ (sx : Sx) (i_1 i_2 : iN N) : Spec.document_ile_ N sx i_1 i_2 = Spec.ile_ N sx i_1 i_2 := by cases sx <;> rfl

theorem ige_ (sx : Sx) (i_1 i_2 : iN N) : Spec.document_ige_ N sx i_1 i_2 = Spec.ige_ N sx i_1 i_2 := by cases sx <;> rfl

/-- The document only has this one for signed numbers. -/
theorem iextend_ (K : Nat) (i : iN N) : Spec.document_iextend_ N K .S i = Spec.iextend_ N K .S i := by
  simp [Spec.document_iextend_, Spec.iextend_, Spec.extend__, Spec.wrap__]

theorem ineg_ (i : iN N) : Spec.document_ineg_ N i = Spec.ineg_ N i := rfl

theorem iabs_ (h : 1 ≤ N) (i : iN N) : Spec.document_iabs_ N i = Spec.iabs_ N i := by
  unfold Spec.document_iabs_ Spec.iabs_ Spec.ineg_
  split
  · rfl
  · next negative =>
    have double : 2 ^ N = 2 * 2 ^ (N - 1) := by rw [← Nat.pow_succ']; congr 1; omega
    have small := i.isLt
    by_cases low : i.toNat < 2 ^ (N - 1)
    · exact absurd ⟨(i.toNat : Int), by simp [Spec.signed_, h, low], by omega⟩ negative
    · have value : Spec.signed_ N i.toNat = some ((i.toNat : Int) - ((2 ^ N : Nat) : Int)) := by
        unfold Spec.signed_
        rw [ite_eq_right (by omega), ite_eq_left ⟨h, by omega, small⟩]
      simp only [value, Option.bind_eq_bind, Option.bind_some, Int.neg_sub]

/-- The sign of a comparison, as the number that the document asks for. -/
theorem is_one (c : Bool) : (BitVec.ofNat 32 (Spec.bool c)).toNat = 1 ↔ c = true := by cases c <;> decide

theorem imin_ (sx : Sx) (i_1 i_2 : iN N) : Spec.document_imin_ N sx i_1 i_2 = Spec.imin_ N sx i_1 i_2 := by
  cases sx with
  | U =>
    simp only [Spec.document_imin_, Spec.imin_, Spec.ilt_, Option.mem_def, Option.some.injEq, exists_eq_left', is_one, decide_eq_true_eq]
    rcases Nat.lt_trichotomy i_1.toNat i_2.toNat with h | h | h
    · simp [h, Nat.le_of_lt h]
    · simp [BitVec.eq_of_toNat_eq h]
    · simp [Nat.not_lt.mpr (Nat.le_of_lt h), Nat.not_le.mpr h, h]
  | S =>
    simp only [Spec.document_imin_, Spec.imin_, Spec.ilt_, Option.mem_def]
    cases h_1 : Spec.signed_ N i_1.toNat with
    | none => simp
    | some n_1 =>
      cases h_2 : Spec.signed_ N i_2.toNat with
      | none => simp
      | some n_2 =>
        simp only [Option.bind_eq_bind, Option.bind_some, Option.some.injEq, exists_eq_left', is_one, decide_eq_true_eq]
        by_cases low : n_1 < n_2
        · simp [low, Int.le_of_lt low]
        · by_cases same : n_1 = n_2
          · subst same
            simp [Symmetric.signed_inj h_1 h_2]
          · simp [low, show ¬n_1 ≤ n_2 by omega]

theorem imax_ (sx : Sx) (i_1 i_2 : iN N) : Spec.document_imax_ N sx i_1 i_2 = Spec.imax_ N sx i_1 i_2 := by
  cases sx with
  | U =>
    simp only [Spec.document_imax_, Spec.imax_, Spec.igt_, Option.mem_def, Option.some.injEq, exists_eq_left', is_one, decide_eq_true_eq]
    rcases Nat.lt_trichotomy i_2.toNat i_1.toNat with h | h | h
    · simp [h, Nat.le_of_lt h]
    · simp [BitVec.eq_of_toNat_eq h]
    · simp [Nat.not_lt.mpr (Nat.le_of_lt h), Nat.not_le.mpr h, h]
  | S =>
    simp only [Spec.document_imax_, Spec.imax_, Spec.igt_, Option.mem_def]
    cases h_1 : Spec.signed_ N i_1.toNat with
    | none => simp
    | some n_1 =>
      cases h_2 : Spec.signed_ N i_2.toNat with
      | none => simp
      | some n_2 =>
        simp only [Option.bind_eq_bind, Option.bind_some, Option.some.injEq, exists_eq_left', is_one, decide_eq_true_eq]
        by_cases high : n_2 < n_1
        · simp [high, Int.le_of_lt high]
        · by_cases same : n_1 = n_2
          · subst same
            simp [Symmetric.signed_inj h_1 h_2]
          · simp [high, show ¬n_2 ≤ n_1 by omega]

theorem iadd_sat_ (sx : Sx) (i_1 i_2 : iN N) : Spec.document_iadd_sat_ N sx i_1 i_2 = Spec.iadd_sat_ N sx i_1 i_2 := by cases sx <;> rfl

theorem isub_sat_ (sx : Sx) (i_1 i_2 : iN N) : Spec.document_isub_sat_ N sx i_1 i_2 = Spec.isub_sat_ N sx i_1 i_2 := by cases sx <;> rfl

/-! ## Pairs -/

theorem chunks_map {α β : Type} (f : α → β) (n : Nat) (xs : List α) : chunks? n (xs.map f) = (chunks? n xs).map (List.map (List.map f)) := by
  have go : ∀ (fuel : Nat) (xs : List α), chunks?.go n fuel (xs.map f) = (chunks?.go n fuel xs).map (List.map (List.map f)) := by
    intro fuel
    induction fuel with
    | zero => intro xs; cases xs <;> simp [chunks?.go]
    | succ fuel ih =>
      intro xs
      cases xs with
      | nil => simp [chunks?.go]
      | cons x xs =>
        simp only [List.map_cons, chunks?.go, List.length_cons, List.length_map]
        by_cases h : n ≤ xs.length + 1
        · have := ih ((x :: xs).drop n)
          rw [List.map_drop, List.map_cons] at this
          simp only [ite_eq_left h, this, Option.map_map]
          congr 1
          funext t
          simp [List.map_take]
        · simp [ite_eq_right h]
  unfold chunks?
  rw [List.length_map]
  exact go _ _

/-- One of the two parts of each pair. -/
theorem parts_map {α β : Type} (f : α → β) {pick : List α → Option α} {pick' : List β → Option β} (h : ∀ xs, pick' (xs.map f) = (pick xs).map f) :
    ∀ xss : List (List α), (xss.map (List.map f)).mapM pick' = (xss.mapM pick).map (List.map f)
  | [] => rfl
  | xs :: xss => by
    simp only [List.map_cons, List.mapM_cons, h, parts_map f h xss, Option.bind_eq_bind]
    cases pick xs <;> simp
    cases xss.mapM pick <;> simp

theorem ivadd_pairwise_ (is : List (iN N)) : Spec.document_ivadd_pairwise_ N is = Spec.ivadd_pairwise_ N is := by
  have pair : ∀ xs ys : List (iN N), (List.zip (xs.map BitVec.toNat) (ys.map BitVec.toNat)).mapM (fun x =>
      (uN.mk? N x.1).bind fun c => (uN.mk? N x.2).bind fun c_1 => some (Spec.iadd_ N c c_1)) = some ((List.zip xs ys).map fun x => Spec.iadd_ N x.1 x.2) := by
    have back (i : iN N) : uN.mk? N i.toNat = some i := uN.mk?_eq_some.mpr rfl
    intro xs
    induction xs with
    | nil => intro ys; rfl
    | cons x xs ih =>
      intro ys
      cases ys with
      | nil => rfl
      | cons y ys => simp [List.mapM_cons, back, ih]
  unfold Spec.document_ivadd_pairwise_ Spec.ivadd_pairwise_
  simp only [Option.bind_eq_bind]
  rw [chunks_map]
  cases chunks? 2 is with
  | none => rfl
  | some chunks =>
    simp only [Option.map_some, Option.bind_some]
    rw [parts_map BitVec.toNat (pick := fun is => match is with | [i_1, i_2] => some i_1 | _ => none) (fun xs => by rcases xs with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> rfl),
      parts_map BitVec.toNat (pick := fun is => match is with | [i_1, i_2] => some i_2 | _ => none) (fun xs => by rcases xs with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> rfl)]
    cases chunks.mapM fun is => match is with | [i_1, i_2] => some i_1 | _ => none with
    | none => rfl
    | some xs =>
      cases chunks.mapM fun is => match is with | [i_1, i_2] => some i_2 | _ => none with
      | none => rfl
      | some ys => simp only [Option.map_some, Option.bind_some, List.length_map, pair]

theorem ivmul_ (is_1 is_2 : List (iN N)) : Spec.document_ivmul_ N is_1 is_2 = Spec.ivmul_ N is_1 is_2 := rfl

theorem ivdot_ (is_1 is_2 : List (iN N)) : Spec.document_ivdot_ N is_1 is_2 = Spec.ivdot_ N is_1 is_2 := rfl

theorem ivdot_sat_ (is_1 is_2 : List (iN N)) : Spec.document_ivdot_sat_ N is_1 is_2 = Spec.ivdot_sat_ N is_1 is_2 := rfl

theorem ivrelaxed_dot_ (is_1 is_2 : List (iN N)) : Spec.document_ivrelaxed_dot_ P N is_1 is_2 = Spec.ivrelaxed_dot_ P N is_1 is_2 := rfl

/-! ## Vectors -/

theorem pairwise : Spec.document_ivadd_pairwise_ = Spec.ivadd_pairwise_ := funext fun _ => funext fun is => ivadd_pairwise_ is

theorem vextunop__ : (sh_1 sh_2 : IShape) → (op : VExtUnOp sh_1 sh_2) → (v : Vec_ .V128) →
    Spec.document_vextunop__ sh_1 sh_2 op v = Spec.vextunop__ sh_1 sh_2 op v
  | ⟨.X lt_1 M_1 h_1, i_1⟩, ⟨.X lt_2 M_2 h_2, i_2⟩, op, v => by
    unfold Spec.document_vextunop__
    rw [pairwise]
    cases lt_1 <;> cases lt_2 <;> first | (cases op; rfl) | rfl | (exfalso; revert i_1 i_2; decide +revert)

theorem mul : Spec.document_ivmul_ = Spec.ivmul_ := rfl
theorem dot : Spec.document_ivdot_ = Spec.ivdot_ := rfl
theorem relaxed_dot : Spec.document_ivrelaxed_dot_ P = Spec.ivrelaxed_dot_ P := rfl

theorem dim_fits (M : Dim) : uN.mk? 8 M.i = some (BitVec.ofNat 8 M.i) := by
  obtain ⟨m, h⟩ := M
  rcases h with (((rfl | rfl) | rfl) | rfl) | rfl <;> rfl

theorem dim_toNat (M : Dim) : (BitVec.ofNat 8 M.i).toNat = M.i := uN.mk?_eq_some.mp (dim_fits M)

theorem ivextbinop__ (f : (N : Nat) → List (iN N) → List (iN N) → Option (List (iN N))) (sx_1 sx_2 : Sx) (i k : LaneIdx) (v_1 v_2 : Vec_ .V128) :
    (sh_1 sh_2 : Shape) → Spec.document_ivextbinop__ f sh_1 sh_2 sx_1 sx_2 i.toNat k.toNat v_1 v_2 = Spec.ivextbinop__ f sh_1 sh_2 sx_1 sx_2 i k v_1 v_2
  | .X lt_1 M_1 h_1, .X lt_2 M_2 h_2 => by cases lt_1 <;> cases lt_2 <;> rfl

theorem one {α β : Type} {a : Option α} {x : α} {f : α → Option β} (h : a = some x) : (a.bind f) = f x := by rw [h]; rfl

theorem both {α β : Type} {a b : Option α} {x y : α} {f : α → α → Option β} (h : a = some x) (h' : b = some y) :
    (a.bind fun x => b.bind (f x)) = f x y := by rw [h, h']; rfl

theorem vextbinop__ : (sh_1 sh_2 : IShape) → (op : VExtBinOp sh_1 sh_2) → (v_1 v_2 : Vec_ .V128) →
    Spec.document_vextbinop__ P sh_1 sh_2 op v_1 v_2 = Spec.vextbinop__ P sh_1 sh_2 op v_1 v_2
  | ⟨.X lt_1 M_1 h_1, i_1⟩, ⟨.X lt_2 M_2 h_2, i_2⟩, op, v_1, v_2 => by
    have fits := dim_fits M_1
    have fits' := dim_fits M_2
    have zero : uN.mk? 8 (Spec.half .LOW 0 M_2.i) = some (BitVec.ofNat 8 0) := uN.mk?_eq_some.mpr rfl
    have high_half : uN.mk? 8 (Spec.half .HIGH 0 M_2.i) = some (BitVec.ofNat 8 M_2.i) := fits'
    have first := fun f sx_1 sx_2 => ivextbinop__ f sx_1 sx_2 (BitVec.ofNat 8 0) (BitVec.ofNat 8 M_1.i) v_1 v_2 (.X lt_1 M_1 h_1) (.X lt_2 M_2 h_2)
    have low := fun f sx_1 sx_2 => ivextbinop__ f sx_1 sx_2 (BitVec.ofNat 8 0) (BitVec.ofNat 8 M_2.i) v_1 v_2 (.X lt_1 M_1 h_1) (.X lt_2 M_2 h_2)
    have high := fun f sx_1 sx_2 => ivextbinop__ f sx_1 sx_2 (BitVec.ofNat 8 M_2.i) (BitVec.ofNat 8 M_2.i) v_1 v_2 (.X lt_1 M_1 h_1) (.X lt_2 M_2 h_2)
    simp only [dim_toNat, show (BitVec.ofNat 8 0).toNat = 0 from rfl] at first low high
    cases lt_1 <;> cases lt_2 <;>
      first
      | (cases op with
          | EXTMUL half sx ok =>
            cases half with
            | LOW => exact (low Spec.ivmul_ sx sx).trans (both (f := fun i k => Spec.ivextbinop__ Spec.ivmul_ _ _ sx sx i k v_1 v_2) zero fits').symm
            | HIGH => exact (high Spec.ivmul_ sx sx).trans (both (f := fun i k => Spec.ivextbinop__ Spec.ivmul_ _ _ sx sx i k v_1 v_2) high_half fits').symm
          | DOT_S ok => exact (first Spec.ivdot_ .S .S).trans (one (f := fun k => Spec.ivextbinop__ Spec.ivdot_ _ _ .S .S _ k v_1 v_2) fits).symm
          | RELAXED_DOT_S ok =>
            refine Option.bind_congr (o := Spec.relaxed2 P P.R_idot Sx.S Sx.U) fun sx _ => ?_
            rw [relaxed_dot]
            exact (first _ .S sx).trans (one (f := fun k => Spec.ivextbinop__ (Spec.ivrelaxed_dot_ P) _ _ .S sx _ k v_1 v_2) fits).symm)
      | rfl

theorem vextternop__ (sh_1 sh_2 : IShape) (op : VExtTernOp sh_1 sh_2) (c_1 c_2 c_3 c : Vec_ .V128) :
    Spec.document_vextternop__ P sh_1 sh_2 op c_1 c_2 c_3 c ↔ Spec.vextternop__ P sh_1 sh_2 op c_1 c_2 c_3 c := by
  constructor
  · intro h
    cases h with
    | clause_1 h h_1 h_2 h_3 h_4 a b c d e f g k l m n o => rw [ivadd_pairwise_] at l; exact .clause_1 h h_1 h_2 h_3 h_4 a b c d e f g k l m n o
  · intro h
    cases h with
    | clause_1 h h_1 h_2 h_3 h_4 a b c d e f g k l m n o => rw [← ivadd_pairwise_] at l; exact .clause_1 h h_1 h_2 h_3 h_4 a b c d e f g k l m n o

theorem iswizzle_lane_ (cs : List (iN N)) (i : iN N) : Spec.document_iswizzle_lane_ N cs i = Spec.iswizzle_lane_ N cs i := rfl

/-- The document says 16 where the source has the number of lanes, which is 16 in all vectors that it is used for. -/
theorem irelaxed_swizzle_lane_ (cs : List (iN 8)) (h : cs.length = 16) (i : iN 8) :
    Spec.document_irelaxed_swizzle_lane_ P cs i = Spec.irelaxed_swizzle_lane_ P 8 cs i := by
  unfold Spec.document_irelaxed_swizzle_lane_ Spec.irelaxed_swizzle_lane_
  rw [h]
  split
  · rfl
  · split
    · rfl
    · simp only [show uN.mk? 8 0 = some (BitVec.ofNat 8 0) from rfl, Option.bind_eq_bind, Option.bind_some]

/-- The number of lanes of a vector. -/
theorem lanes_length {sh : Shape} {v : Vec_ .V128} {cs : List (Lane_ (Spec.lanetype sh))} (h : Spec.lanes_ sh v = some cs) : cs.length = (Spec.dim sh).i := by
  obtain ⟨cs', e, l⟩ := lanes_isSome sh v
  rw [h] at e
  exact Option.some.inj e ▸ l

theorem of_mapM {α β : Type} {f : α → Option β} : {xs : List α} → {ys : List β} → xs.mapM f = some ys → ys.length = xs.length ∧ ∀ x ∈ xs, ∃ y, f x = some y
  | [], _, h => by simp at h; subst h; simp
  | x :: xs, _, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨y, hy, ys, hys, e⟩ := h
    obtain ⟨l, all⟩ := of_mapM hys
    cases e
    exact ⟨by simp [l], fun x' hx => (List.mem_cons.mp hx).elim (fun e => ⟨y, e ▸ hy⟩) (all x')⟩

section
attribute [local irreducible] Spec.lanes_ Spec.inv_lanes_ Spec.ilt_ Spec.inv_ibits_ Spec.irev_ Spec.narrow__

/-- What `ivbitmaskop_` does with the lanes. -/
def mask (N M : Nat) (cs : List (iN N)) : Option U32 := do
  let bits ← cs.mapM fun c => do let u ← Spec.ilt_ N .S c (BitVec.ofNat N 0); Bit.mk? u.toNat
  if M ≤ 32 then
    let i ← Spec.inv_ibits_ 32 (bits ++ List.replicate (32 - M) (BitVec.ofNat 1 0))
    Spec.irev_ 32 i
  else none

theorem mask_eq (cs : List (iN N)) : mask N cs.length cs = Spec.document_ivbitmask_ N cs := by
  have zero : uN.mk? N 0 = some (BitVec.ofNat N 0) := uN.mk?_eq_some.mpr (by simp)
  simp only [mask, Spec.document_ivbitmask_, zero, Option.bind_eq_bind, Option.bind_some]

/-- The lanes of an integer shape, each with its width. -/
def integers : (sh : Shape) → List (Lane_ (Spec.lanetype sh)) → Option U32
  | .X .I32 _ _, cs => Spec.document_ivbitmask_ 32 cs
  | .X .I64 _ _, cs => Spec.document_ivbitmask_ 64 cs
  | .X .I8 _ _, cs => Spec.document_ivbitmask_ 8 cs
  | .X .I16 _ _, cs => Spec.document_ivbitmask_ 16 cs
  | _, _ => none

theorem with_lanes {sh : Shape} {v : Vec_ .V128} {α : Type} {f g : List (Lane_ (Spec.lanetype sh)) → Option α}
    (h : ∀ cs, cs.length = (Spec.dim sh).i → f cs = g cs) : (Spec.lanes_ sh v).bind f = (Spec.lanes_ sh v).bind g :=
  Option.bind_congr fun cs e => h cs (lanes_length e)

/-- `ivbitmask_N` of the lanes of a vector. -/
def maskOf (sh : Shape) (v : Vec_ .V128) : Option U32 := (Spec.lanes_ sh v).bind (integers sh)

theorem ivbitmask_ : (sh : IShape) → (v : Vec_ .V128) → Spec.vbitmaskop_ sh v = maskOf sh.shape v
  | ⟨.X .I32 M h, _⟩, v => with_lanes (sh := .X .I32 M h) (f := mask 32 M.i) fun cs l => by rw [← show cs.length = M.i from l]; exact mask_eq cs
  | ⟨.X .I64 M h, _⟩, v => with_lanes (sh := .X .I64 M h) (f := mask 64 M.i) fun cs l => by rw [← show cs.length = M.i from l]; exact mask_eq cs
  | ⟨.X .I8 M h, _⟩, v => with_lanes (sh := .X .I8 M h) (f := mask 8 M.i) fun cs l => by rw [← show cs.length = M.i from l]; exact mask_eq cs
  | ⟨.X .I16 M h, _⟩, v => with_lanes (sh := .X .I16 M h) (f := mask 16 M.i) fun cs l => by rw [← show cs.length = M.i from l]; exact mask_eq cs
  | ⟨.X .F32 M h, i⟩, v => nomatch (i : (none : Option Jnn).isSome = true)
  | ⟨.X .F64 M h, i⟩, v => nomatch (i : (none : Option Jnn).isSome = true)

/-- A vector from the lanes of two others, by an operator of the document on both lists of lanes. -/
def byLanes (sh : Shape) (f : List (Lane_ (Spec.lanetype sh)) → List (Lane_ (Spec.lanetype sh)) → Option (List (Lane_ (Spec.lanetype sh)))) (v_1 v_2 : Vec_ .V128) : Option (Vec_ .V128) :=
  (Spec.lanes_ sh v_1).bind fun cs => (Spec.lanes_ sh v_2).bind fun cs' => (f cs cs').bind (Spec.inv_lanes_ sh)

/-- `ivswizzle_8` on the lanes of two vectors. -/
def swizzle (M : Dim) (h : Shape.X_ok .I8 M) : Vec_ .V128 → Vec_ .V128 → Option (Vec_ .V128) := byLanes (.X .I8 M h) (Spec.document_ivswizzle_ 8)

/-- `ivrelaxedswizzle` on them. -/
def relaxedSwizzle (P : Choices) (M : Dim) (h : Shape.X_ok .I8 M) : Vec_ .V128 → Vec_ .V128 → Option (Vec_ .V128) := byLanes (.X .I8 M h) (Spec.document_ivrelaxed_swizzle_ P)

/-- `ivshuffle` with these indices. -/
def shuffle (M : Dim) (h : Shape.X_ok .I8 M) (is : List LaneIdx) : Vec_ .V128 → Vec_ .V128 → Option (Vec_ .V128) := byLanes (.X .I8 M h) (Spec.document_ivshuffle_ 8 is)

theorem ivswizzle_ (M : Dim) (h : Shape.X_ok .I8 M) (i : BShape.mk_ok (.X .I8 M h)) (v_1 v_2 : Vec_ .V128) :
    Spec.vswizzlop_ P ⟨.X .I8 M h, i⟩ .SWIZZLE v_1 v_2 = swizzle M h v_1 v_2 := by
  refine with_lanes (sh := .X .I8 M h) fun cs l => with_lanes (sh := .X .I8 M h) fun is l' => ?_
  have same : Spec.document_ivswizzle_ 8 cs is = is.mapM (Spec.iswizzle_lane_ 8 cs) := ite_eq_left (l.trans l'.symm)
  rw [same]
  rfl

theorem sixteen {M : Dim} (h : Shape.X_ok .I8 M) : M.i = 16 := by
  have : 8 * M.i = 128 := h
  omega

theorem ivrelaxed_swizzle_ (M : Dim) (h : Shape.X_ok .I8 M) (i : BShape.mk_ok (.X .I8 M h)) (v_1 v_2 : Vec_ .V128) :
    Spec.vswizzlop_ P ⟨.X .I8 M h, i⟩ .RELAXED_SWIZZLE v_1 v_2 = relaxedSwizzle P M h v_1 v_2 := by
  refine with_lanes (sh := .X .I8 M h) fun cs l => with_lanes (sh := .X .I8 M h) fun is l' => ?_
  have same : Spec.document_ivrelaxed_swizzle_ P cs is = is.mapM (Spec.document_irelaxed_swizzle_lane_ P cs) := ite_eq_left (l.trans l'.symm)
  rw [same, show Spec.document_irelaxed_swizzle_lane_ P cs = Spec.irelaxed_swizzle_lane_ P 8 cs from
    funext fun j => irelaxed_swizzle_lane_ cs (l.trans (sixteen h)) j]
  rfl

/-- What shuffles has as many indices as lanes, each below the number of all lanes, or there is no result in the source either. -/
theorem ivshuffle_ (M : Dim) (h : Shape.X_ok .I8 M) (i : BShape.mk_ok (.X .I8 M h)) (is : List LaneIdx) (v_1 v_2 : Vec_ .V128) :
    Spec.vshufflop_ ⟨.X .I8 M h, i⟩ is v_1 v_2 = shuffle M h is v_1 v_2 := by
  refine with_lanes (sh := .X .I8 M h) fun cs l => with_lanes (sh := .X .I8 M h) fun cs' l' => ?_
  show ((is.mapM fun i => (cs ++ cs')[i.toNat]?).bind (Spec.inv_lanes_ (.X .I8 M h))) = _
  unfold Spec.document_ivshuffle_
  split
  · rfl
  · next no =>
    cases e : is.mapM fun i => (cs ++ cs')[i.toNat]? with
    | none => rfl
    | some out =>
      have all : ∀ j ∈ is, j.toNat < 2 * cs.length := fun j hj => by
        have length : (cs ++ cs').length = 2 * cs.length := by rw [List.length_append, show cs'.length = cs.length from l'.trans l.symm]; omega
        obtain ⟨y, hy⟩ := (of_mapM e).2 j hj
        rw [← length]
        exact (List.getElem?_eq_some_iff.mp hy).1
      have other : is.length ≠ M.i := fun same => no ⟨same.trans l.symm, l.trans l'.symm, all⟩
      show Spec.inv_lanes_ (.X .I8 M h) out = none
      cases e' : Spec.inv_lanes_ (.X .I8 M h) out with
      | none => rfl
      | some v => exact absurd ((of_mapM e).1.symm.trans (lanes_length (lanes_iff.mpr e'))) other

theorem vnarrowop__ : (sh_1 sh_2 : Shape) → (sx : Sx) → (v_1 v_2 : Vec_ .V128) → Spec.document_vnarrowop__ sh_1 sh_2 sx v_1 v_2 = Spec.vnarrowop__ sh_1 sh_2 sx v_1 v_2
  | .X lt_1 M_1 h_1, .X lt_2 M_2 h_2, sx, v_1, v_2 => by cases lt_1 <;> cases lt_2 <;> rfl

end

/-! ## Conversions of vectors -/

/-- What converts half of the lanes makes them twice as large. -/
theorem of_half : (sh_1 sh_2 : Shape) → (op : VCvtOp sh_1 sh_2) → (half : HalfOp) → Spec.halfop sh_1 sh_2 op = some (some half) →
    Spec.zeroop sh_1 sh_2 op = some none ∧ Spec.lsize (Spec.lanetype sh_2) = 2 * Spec.lsize (Spec.lanetype sh_1)
  | .X lt_1 M_1 h_1, .X lt_2 M_2 h_2, op, half, e => by
    cases lt_1 <;> cases lt_2 <;> cases op <;> first
      | exact ⟨rfl, ‹_ = 2 * _›⟩
      | exact ⟨rfl, (‹2 * _ = _›).symm⟩
      | (rename_i ok
         rcases ok with ⟨_, no⟩ | ⟨size, _⟩
         · subst no; exact nomatch e
         · exact ⟨rfl, size⟩)
      | exact nomatch e

/-- What fills up with zeroes makes them half as large. -/
theorem of_zero : (sh_1 sh_2 : Shape) → (op : VCvtOp sh_1 sh_2) → (zero : ZeroOp) → Spec.zeroop sh_1 sh_2 op = some (some zero) →
    Spec.halfop sh_1 sh_2 op = some none ∧ Spec.lsize (Spec.lanetype sh_1) = 2 * Spec.lsize (Spec.lanetype sh_2)
  | .X lt_1 M_1 h_1, .X lt_2 M_2 h_2, op, zero, e => by
    cases lt_1 <;> cases lt_2 <;> cases op <;> first
      | exact ⟨rfl, ‹_ = 2 * _›⟩
      | (rename_i ok
         rcases ok with ⟨_, no⟩ | ⟨size, _⟩
         · subst no; exact nomatch e
         · exact ⟨rfl, size⟩)
      | exact nomatch e

theorem lsize_pos (lt : LaneType) : 0 < Spec.lsize lt := by cases lt <;> decide

/-- Lanes of twice the size are half as many. -/
theorem half_as_many {lt_1 lt_2 : LaneType} {M_1 M_2 : Dim} (h_1 : Shape.X_ok lt_1 M_1) (h_2 : Shape.X_ok lt_2 M_2)
    (h : Spec.lsize lt_2 = 2 * Spec.lsize lt_1) : M_1.i = 2 * M_2.i := by
  have a : Spec.lsize lt_1 * M_1.i = 128 := h_1
  have b : Spec.lsize lt_2 * M_2.i = 128 := h_2
  rw [h, Nat.mul_comm 2, Nat.mul_assoc] at b
  exact Nat.eq_of_mul_eq_mul_left (lsize_pos lt_1) (a.trans b.symm)

theorem zero_isSome (lt : LaneType) : ∃ c, Spec.zero lt = some c := by
  cases lt <;> first | exact ⟨_, rfl⟩ | (simp only [Spec.zero]; exact ⟨_, rfl⟩)

theorem dim_ext {M_1 M_2 : Dim} (h : M_1.i = M_2.i) : M_1 = M_2 := by cases M_1; cases M_2; cases h; rfl

section
attribute [local irreducible] Spec.lanes_ Spec.inv_lanes_ Spec.lcvtop__ Spec.setproduct_ Spec.halfop Spec.zeroop Spec.zero

/-- spec 016 FR1: a conversion of vectors by the document's table is that of the source, whatever the conversion and the vector are. -/
theorem vcvtop__ (sh_1 sh_2 : Shape) (op : VCvtOp sh_1 sh_2) (v_1 v : Vec_ .V128) :
    Spec.document_vcvtop__ P sh_1 sh_2 op v_1 v ↔ Spec.vcvtop__ P sh_1 sh_2 op v_1 v := by
  constructor
  · intro h
    cases h with
    | @clause_1 lt_1 M_1 lt_2 M_2 h_1 h_2 _ _ _ half? zero? cs css b lanes n k laness lane m vecs half zero condition holds e start count fits part each z more all back is_in =>
      have length : lanes.length = M_1.i := lanes_length e
      subst holds
      match half?, zero? with
      | none, none =>
        simp only [Spec.document_convert_h, Spec.document_convert_k, Spec.document_convert_n, Spec.document_convert_if, Option.some.injEq, decide_eq_true_eq] at condition start count more
        subst condition start count more
        rw [List.drop_zero, ← length, List.take_length] at part
        subst part
        rw [List.replicate_zero, List.append_eq, List.append_nil] at all
        exact .clause_1 h_1 h_2 half zero e each all back is_in
      | some .LOW, none =>
        simp only [Spec.document_convert_h, Spec.document_convert_k, Spec.document_convert_n, Option.some.injEq] at start count more
        subst start count more
        rw [List.replicate_zero, List.append_eq, List.append_nil] at all
        exact .clause_2 h_1 h_2 half e fits part each all back is_in
      | some .HIGH, none =>
        simp only [Spec.document_convert_h, Spec.document_convert_k, Spec.document_convert_n, Option.some.injEq] at start count more
        subst start count more
        rw [List.replicate_zero, List.append_eq, List.append_nil] at all
        exact .clause_2 h_1 h_2 half e fits part each all back is_in
      | none, some .ZERO =>
        simp only [Spec.document_convert_h, Spec.document_convert_k, Spec.document_convert_n, Option.some.injEq] at start count more
        subst start count more
        rw [List.drop_zero, ← length, List.take_length] at part
        subst part
        exact .clause_3 h_1 h_2 zero e each z all back is_in
      | some .LOW, some .ZERO => exact nomatch condition
      | some .HIGH, some .ZERO => exact nomatch condition
  · intro h
    cases h with
    | @clause_1 lt_1 M lt_2 h_1 h_2 _ _ _ cs css laness vecs half zero e each all back is_in =>
      have length : cs.length = M.i := lanes_length e
      obtain ⟨lane, z⟩ := zero_isSome lt_2
      refine .clause_1 (half? := none) (zero? := none) (b := true) (n := 0) (n_1 := M.i) (n_2 := 0) h_1 h_2 half zero (by simp [Spec.document_convert_if]) rfl e rfl rfl
        (by omega) (by rw [List.drop_zero, ← length, List.take_length]) each z rfl ?_ back is_in
      rw [List.replicate_zero, List.append_eq, List.append_nil]; exact all
    | @clause_2 lt_1 M_1 lt_2 M_2 h_1 h_2 _ _ _ half cs css lanes laness vecs is_half e fits part each all back is_in =>
      obtain ⟨zero, twice⟩ := of_half _ _ _ _ is_half
      have many : M_1.i = 2 * M_2.i := half_as_many h_1 h_2 twice
      obtain ⟨lane, z⟩ := zero_isSome lt_2
      refine .clause_1 (half? := some half) (zero? := none) (b := true) (n := Spec.half half 0 M_2.i) (n_1 := M_2.i) (n_2 := 0) h_1 h_2 is_half zero
        (by cases half <;> simp [Spec.document_convert_if, many]) rfl e (by cases half <;> rfl) (by cases half <;> rfl) fits part each z (by cases half <;> rfl) ?_ back is_in
      rw [List.replicate_zero, List.append_eq, List.append_nil]; exact all
    | @clause_3 lt_1 M_1 lt_2 M_2 h_1 h_2 _ _ _ cs css laness lane vecs is_zero e each z all back is_in =>
      obtain ⟨half, twice⟩ := of_zero _ _ _ _ is_zero
      have many : M_2.i = 2 * M_1.i := half_as_many h_2 h_1 twice
      have length : cs.length = M_1.i := lanes_length e
      refine .clause_1 (half? := none) (zero? := some .ZERO) (b := true) (n := 0) (n_1 := M_1.i) (n_2 := M_1.i) h_1 h_2 half is_zero ?_ rfl e rfl rfl
        (by omega) (by rw [List.drop_zero, ← length, List.take_length]) each z rfl all back is_in
      have ok : Dim.mk_ok (2 * M_1.i) := many ▸ M_2.h
      simp only [Spec.document_convert_if, dite_eq_left ok, Option.some.injEq, decide_eq_true_eq]
      exact dim_ext many.symm

end

/-! ## What the document only writes in words, or in a formula that defines no function of the source -/

/-- `relaxed(R)[A_0, …, A_n]` is `A_R`, and `A_0` in the deterministic profile:

    | \EXPROFDET & \relaxed(R)[ A_0, \dots, A_n ] = A_R \\
    | & \relaxed(R)[ A_0, \dots, A_n ] = A_0 \\
-/
def relaxed {X : Type} (P : Choices) (R : Nat) (As : List X) : Option X := if P.ND = true then As[R]? else As[0]?

theorem relaxed2 {X : Type} (R : Relaxed2) (A_0 A_1 : X) : Spec.relaxed2 P R A_0 A_1 = relaxed P R.i [A_0, A_1] := rfl

theorem relaxed4 {X : Type} (R : Relaxed4) (A_0 A_1 A_2 A_3 : X) : Spec.relaxed4 P R A_0 A_1 A_2 A_3 = relaxed P R.i [A_0, A_1, A_2, A_3] := rfl

/-- spec 016 FR1, FR3: "Every such parameter is an index into a sequence of possible sets of results and must be instantiated to a defined
index." -/
theorem parameters_are_defined {X : Type} : (∀ (R : Relaxed2) (A_0 A_1 : X), (relaxed P R.i [A_0, A_1]).isSome) ∧
    ∀ (R : Relaxed4) (A_0 A_1 A_2 A_3 : X), (relaxed P R.i [A_0, A_1, A_2, A_3]).isSome := by
  refine ⟨fun R A_0 A_1 => ?_, fun R A_0 A_1 A_2 A_3 => ?_⟩
  · obtain ⟨i, h⟩ := R
    unfold relaxed
    split
    · rcases h with rfl | rfl <;> rfl
    · rfl
  · obtain ⟨i, h⟩ := R
    unfold relaxed
    split
    · rcases h with ((rfl | rfl) | rfl) | rfl <;> rfl
    · rfl

/-- An operator on a sequence is that on each of its elements, and undefined if one of these is:

    | op(c_1^n, \dots, c_k^n) &=& op(c_1^n[0], \dots, c_k^n[0])~\dots~op(c_1^n[n-1], \dots, c_k^n[n-1])

The source writes it out, `$f_(N, c)*`, which is `mapM` here. -/
theorem lifted {α β : Type} {op : α → Option β} {cs : List α} {ds : List β} :
    cs.mapM op = some ds ↔ ds.length = cs.length ∧ ∀ i, (h : i < cs.length) → (h' : i < ds.length) → op cs[i] = some ds[i] := by
  induction cs generalizing ds with
  | nil => cases ds <;> simp
  | cons c cs ih =>
    cases ds with
    | nil =>
      simp only [List.mapM_cons, Option.bind_eq_bind, List.length_nil, List.length_cons]
      constructor
      · intro h
        obtain ⟨d, _, e⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨ds, _, e'⟩ := Option.bind_eq_some_iff.mp e
        exact nomatch e'
      · exact fun h => absurd h.1 (by omega)
    | cons d ds =>
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, List.length_cons]
      constructor
      · rintro ⟨d', hd, ds', hds, e⟩
        cases e
        obtain ⟨l, all⟩ := ih.mp hds
        refine ⟨by omega, fun i h h' => ?_⟩
        cases i with
        | zero => exact hd
        | succ i => exact all i (by simpa using h) (by simpa using h')
      · rintro ⟨l, all⟩
        exact ⟨d, all 0 (by simp) (by simp), ds, ih.mpr ⟨by omega, fun i h h' => all (i + 1) (by simp; omega) (by simp; omega)⟩, rfl⟩

theorem mem_setproduct2 {X : Type} {w : X} {xs : List X} : ∀ {wss : List (List X)}, xs ∈ Spec.setproduct2_ w wss ↔ ∃ ys ∈ wss, xs = w :: ys
  | [] => by simp [Spec.setproduct2_]
  | ws :: wss => by simp [Spec.setproduct2_, mem_setproduct2 (wss := wss)]

theorem mem_setproduct1 {X : Type} {xs : List X} {wss : List (List X)} : ∀ {ws : List X}, xs ∈ Spec.setproduct1_ ws wss ↔ ∃ w ∈ ws, ∃ ys ∈ wss, xs = w :: ys
  | [] => by simp [Spec.setproduct1_]
  | w :: ws => by simp [Spec.setproduct1_, mem_setproduct2, mem_setproduct1 (ws := ws)]

/-- The product of sets has the sequences with an element of each:

    | \Large\times (S_1 \dots S_N) &=& \{ x_1 \dots x_N ~|~ x_1 \in S_1 \land \dots \land x_N \in S_N \}
-/
theorem mem_setproduct {X : Type} : ∀ {Ss : List (List X)} {xs : List X},
    xs ∈ Spec.setproduct_ Ss ↔ xs.length = Ss.length ∧ ∀ i, (h : i < xs.length) → (h' : i < Ss.length) → xs[i] ∈ Ss[i]
  | [], xs => by simp only [Spec.setproduct_, List.mem_singleton]; cases xs <;> simp
  | S :: Ss, xs => by
    rw [Spec.setproduct_, mem_setproduct1]
    constructor
    · rintro ⟨x, hx, ys, hys, rfl⟩
      obtain ⟨l, all⟩ := mem_setproduct.mp hys
      refine ⟨by simp [l], fun i h h' => ?_⟩
      cases i with
      | zero => exact hx
      | succ i => exact all i (by simpa using h) (by simpa using h')
    · rintro ⟨l, all⟩
      cases xs with
      | nil => exact absurd l (by simp)
      | cons x ys => exact ⟨x, all 0 (by simp) (by simp), ys, mem_setproduct.mpr ⟨by simpa using l, fun i h h' => all (i + 1) (by simpa using h) (by simpa using h')⟩, rfl⟩

/-- "When there are multiple inputs, they must be of equal length": the pairs of elements are as many as in both. -/
theorem lifted_to_pairs {α β : Type} (cs : List α) (ds : List β) (h : cs.length = ds.length) :
    (List.zip cs ds).length = cs.length ∧ ∀ i, (hc : i < cs.length) → (List.zip cs ds)[i]? = some (cs[i], ds[i]) := by
  refine ⟨by simp [h], fun i hc => ?_⟩
  rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_zip]

end Wasm.Document
