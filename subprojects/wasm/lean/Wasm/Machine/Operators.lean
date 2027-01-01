import Wasm.Machine.Config
import Wasm.Nans

/-!
# The operators, with their results by number

The operators are those of the source, which gives a list of what each can give. Where that list is long, it is not made here: with a NaN whose payload is not canonical an operator can give every arithmetic NaN, and a relaxed
truncation out of its range every number. `Wasm.Operators.Open` has the theorems that these are the same results (spec 016 FR3, FR10, FR16).
-/

namespace Wasm.Machine

variable {N : Nat}

/-! ## NaNs -/

/-- Whether one of these is a NaN whose payload is not canonical. Only then can an operator give more than two. -/
def anyPayload (zs : List (fN N)) : Bool := zs.any fun z => !decide (Nans.Canonical z)

/-- The NaN with this sign and payload, if there is one. -/
def nan? (N : Nat) (negative : Bool) (n : Nat) : Option (fN N) :=
  if h : FNMag.NAN_ok N n then some (if negative then .NEG (.NAN n h) else .POS (.NAN n h)) else none

/-- `$nans_`: with such an operand every payload that has the highest bit, first with the one sign and then with the other. -/
def nansOf (P : Choices) (zs : List (fN N)) : Option (Results (fN N)) :=
  if P.ND = true ∧ anyPayload zs = true then do
    let n ← Spec.canon_ N
    some ⟨2 * n, fun k => if k < n then nan? N false (n + k) else nan? N true k⟩
  else (Spec.nans_ P N zs).map .ofList

/-- What an operator gives that has the NaNs of `$nans_` for its operands where one of them is a NaN: the source is only asked where it makes no long list. -/
def computed (P : Choices) (zs : List (fN N)) (out : Unit → Option (List (fN N))) : Option (Results (fN N)) :=
  if P.ND = true ∧ anyPayload zs = true then nansOf P zs else (out ()).map .ofList

/-- A number of another width. A NaN with a payload is there one that has any. -/
def resized (P : Choices) (N' : Nat) (z : fN N) (out : Unit → Option (List (fN N'))) : Option (Results (fN N')) :=
  if P.ND = true ∧ anyPayload [z] = true then do nansOf P [← nan? N' false 1] else (out ()).map .ofList

/-- `$frelaxed_min_` and `$frelaxed_max_` where an operand is a NaN: a NaN as of `min`, or the first operand as it is, or the second one, or the one that is no NaN. -/
def relaxedOf (P : Choices) (R : Relaxed4) (z_1 z_2 : fN N) (out : Unit → Option (List (fN N))) : Option (Results (fN N)) :=
  if P.ND = true ∧ anyPayload [z_1, z_2] = true then match R.i with
    | 0 => nansOf P [z_1, z_2]
    | 1 => some (.one z_1)
    | 2 => some (.one z_2)
    | _ => match z_1 with
      | .POS (.NAN ..) | .NEG (.NAN ..) => some (.one z_2)
      | _ => some (.one z_1)
  else (out ()).map .ofList

/-- The choice of an implementation for a relaxed truncation with this sign. -/
def truncation (P : Choices) : Sx → Relaxed2
  | .U => P.R_trunc_u
  | .S => P.R_trunc_s

/-- `$relaxed_trunc__`: every number of the type, where the second choice is taken for a number out of its range. -/
def relaxedTrunc (P : Choices) (N N' : Nat) (sx : Sx) (z : fN N) : Option (Results (iN N')) :=
  if P.ND = true ∧ (truncation P sx).i ≠ 0 then (Spec.trunc__ N N' sx z).map fun
    | some i => .one i
    | none => ⟨2 ^ N', fun k => some (BitVec.ofNat N' k)⟩
  else (Spec.trunc_sat__ N N' sx z).map fun i? => .ofList i?.toList

/-! ## The operators on numbers -/

def unop (P : Choices) : (nt : NumType) → UnOp nt → Num_ nt → Option (Results (Num_ nt))
  | .F32, .ABS, z => (Spec.unop_ P .F32 .ABS z).map .ofList
  | .F32, .NEG, z => (Spec.unop_ P .F32 .NEG z).map .ofList
  | .F32, op, z => computed P [z] fun _ => Spec.unop_ P .F32 op z
  | .F64, .ABS, z => (Spec.unop_ P .F64 .ABS z).map .ofList
  | .F64, .NEG, z => (Spec.unop_ P .F64 .NEG z).map .ofList
  | .F64, op, z => computed P [z] fun _ => Spec.unop_ P .F64 op z
  | nt, op, c => (Spec.unop_ P nt op c).map .ofList

def binop (P : Choices) : (nt : NumType) → BinOp nt → Num_ nt → Num_ nt → Option (Results (Num_ nt))
  | .F32, .COPYSIGN, z_1, z_2 => (Spec.binop_ P .F32 .COPYSIGN z_1 z_2).map .ofList
  | .F32, op, z_1, z_2 => computed P [z_1, z_2] fun _ => Spec.binop_ P .F32 op z_1 z_2
  | .F64, .COPYSIGN, z_1, z_2 => (Spec.binop_ P .F64 .COPYSIGN z_1 z_2).map .ofList
  | .F64, op, z_1, z_2 => computed P [z_1, z_2] fun _ => Spec.binop_ P .F64 op z_1 z_2
  | nt, op, c_1, c_2 => (Spec.binop_ P nt op c_1 c_2).map .ofList

def cvtop (P : Choices) : (nt_1 nt_2 : NumType) → CvtOp nt_1 nt_2 → Num_ nt_1 → Option (Results (Num_ nt_2))
  | .F32, .F64, op, z => resized P 64 z fun _ => Spec.cvtop__ P .F32 .F64 op z
  | .F64, .F32, op, z => resized P 32 z fun _ => Spec.cvtop__ P .F64 .F32 op z
  | nt_1, nt_2, op, c => (Spec.cvtop__ P nt_1 nt_2 op c).map .ofList

/-! ## The operators on vectors -/

/-- A vector of one result for each lane. -/
def ofLanes (sh : Shape) (rs : List (Results (Lane_ (Spec.lanetype sh)))) : Results V128 :=
  let all := Results.each rs
  ⟨all.count, fun k => do Spec.inv_lanes_ sh (← all.get k)⟩

def float1 (P : Choices) (N : Nat) {fnn : Fnn} {M : Dim} : VUnOp.Fnn fnn M → fN N → Option (Results (fN N))
  | .ABS, z => some (.ofList (Spec.fabs_ N z))
  | .NEG, z => some (.ofList (Spec.fneg_ N z))
  | .SQRT, z => computed P [z] fun _ => Spec.fsqrt_ P N z
  | .CEIL, z => computed P [z] fun _ => Spec.fceil_ P N z
  | .FLOOR, z => computed P [z] fun _ => Spec.ffloor_ P N z
  | .TRUNC, z => computed P [z] fun _ => Spec.ftrunc_ P N z
  | .NEAREST, z => computed P [z] fun _ => Spec.fnearest_ P N z

def float2 (P : Choices) (N : Nat) {fnn : Fnn} {M : Dim} : VBinOp.Fnn fnn M → fN N → fN N → Option (Results (fN N))
  | .ADD, z_1, z_2 => computed P [z_1, z_2] fun _ => Spec.fadd_ P N z_1 z_2
  | .SUB, z_1, z_2 => computed P [z_1, z_2] fun _ => Spec.fsub_ P N z_1 z_2
  | .MUL, z_1, z_2 => computed P [z_1, z_2] fun _ => Spec.fmul_ P N z_1 z_2
  | .DIV, z_1, z_2 => computed P [z_1, z_2] fun _ => Spec.fdiv_ P N z_1 z_2
  | .MIN, z_1, z_2 => computed P [z_1, z_2] fun _ => Spec.fmin_ P N z_1 z_2
  | .MAX, z_1, z_2 => computed P [z_1, z_2] fun _ => Spec.fmax_ P N z_1 z_2
  | .PMIN, z_1, z_2 => (Spec.fpmin_ N z_1 z_2).map .ofList
  | .PMAX, z_1, z_2 => (Spec.fpmax_ N z_1 z_2).map .ofList
  | .RELAXED_MIN, z_1, z_2 => relaxedOf P P.R_fmin z_1 z_2 fun _ => Spec.frelaxed_min_ P N z_1 z_2
  | .RELAXED_MAX, z_1, z_2 => relaxedOf P P.R_fmax z_1 z_2 fun _ => Spec.frelaxed_max_ P N z_1 z_2

def float3 (P : Choices) (N : Nat) {fnn : Fnn} {M : Dim} : VTernOp.Fnn fnn M → fN N → fN N → fN N → Option (Results (fN N))
  | .RELAXED_MADD, z_1, z_2, z_3 => computed P [z_1, z_2, z_3] fun _ => Spec.frelaxed_madd_ P N z_1 z_2 z_3
  | .RELAXED_NMADD, z_1, z_2, z_3 => computed P [z_1, z_2, z_3] fun _ => Spec.frelaxed_nmadd_ P N z_1 z_2 z_3

def lanes1 (sh : Shape) (f : Lane_ (Spec.lanetype sh) → Option (Results (Lane_ (Spec.lanetype sh)))) (v : V128) : Option (Results V128) := do
  some (ofLanes sh (← (← Spec.lanes_ sh v).mapM f))

def lanes2 (sh : Shape) (f : Lane_ (Spec.lanetype sh) → Lane_ (Spec.lanetype sh) → Option (Results (Lane_ (Spec.lanetype sh)))) (v_1 v_2 : V128) : Option (Results V128) := do
  some (ofLanes sh (← ((← Spec.lanes_ sh v_1).zip (← Spec.lanes_ sh v_2)).mapM fun (c_1, c_2) => f c_1 c_2))

def lanes3 (sh : Shape) (f : Lane_ (Spec.lanetype sh) → Lane_ (Spec.lanetype sh) → Lane_ (Spec.lanetype sh) → Option (Results (Lane_ (Spec.lanetype sh)))) (v_1 v_2 v_3 : V128) :
    Option (Results V128) := do
  some (ofLanes sh (← ((← Spec.lanes_ sh v_1).zip ((← Spec.lanes_ sh v_2).zip (← Spec.lanes_ sh v_3))).mapM fun (c_1, c_2, c_3) => f c_1 c_2 c_3))

def vunop (P : Choices) : (sh : Shape) → VUnOp sh → V128 → Option (Results V128)
  | .X .F32 M h, op, v => lanes1 (.X .F32 M h) (float1 P (Spec.sizenn .F32) op) v
  | .X .F64 M h, op, v => lanes1 (.X .F64 M h) (float1 P (Spec.sizenn .F64) op) v
  | sh, op, v => (Spec.vunop_ P sh op v).map .ofList

def vbinop (P : Choices) : (sh : Shape) → VBinOp sh → V128 → V128 → Option (Results V128)
  | .X .F32 M h, op, v_1, v_2 => lanes2 (.X .F32 M h) (float2 P (Spec.sizenn .F32) op) v_1 v_2
  | .X .F64 M h, op, v_1, v_2 => lanes2 (.X .F64 M h) (float2 P (Spec.sizenn .F64) op) v_1 v_2
  | sh, op, v_1, v_2 => (Spec.vbinop_ P sh op v_1 v_2).map .ofList

def vternop (P : Choices) : (sh : Shape) → VTernOp sh → V128 → V128 → V128 → Option (Results V128)
  | .X .F32 M h, op, v_1, v_2, v_3 => lanes3 (.X .F32 M h) (float3 P (Spec.sizenn .F32) op) v_1 v_2 v_3
  | .X .F64 M h, op, v_1, v_2, v_3 => lanes3 (.X .F64 M h) (float3 P (Spec.sizenn .F64) op) v_1 v_2 v_3
  | sh, op, v_1, v_2, v_3 => (Spec.vternop_ P sh op v_1 v_2 v_3).map .ofList

/-- `$lcvtop__`, a lane of another type. -/
def convertLane (P : Choices) : (sh_1 sh_2 : Shape) → VCvtOp sh_1 sh_2 → Lane_ (Spec.lanetype sh_1) → Option (Results (Lane_ (Spec.lanetype sh_2)))
  | .X .F32 _ _, .X .I32 _ _, VCvtOp.Fnn_Inn.RELAXED_TRUNC sx _ _, c => relaxedTrunc P (Spec.lsizenn1 .F32) (Spec.lsizenn2 .I32) sx c
  | .X .F32 _ _, .X .I64 _ _, VCvtOp.Fnn_Inn.RELAXED_TRUNC sx _ _, c => relaxedTrunc P (Spec.lsizenn1 .F32) (Spec.lsizenn2 .I64) sx c
  | .X .F64 _ _, .X .I32 _ _, VCvtOp.Fnn_Inn.RELAXED_TRUNC sx _ _, c => relaxedTrunc P (Spec.lsizenn1 .F64) (Spec.lsizenn2 .I32) sx c
  | .X .F64 _ _, .X .I64 _ _, VCvtOp.Fnn_Inn.RELAXED_TRUNC sx _ _, c => relaxedTrunc P (Spec.lsizenn1 .F64) (Spec.lsizenn2 .I64) sx c
  | .X .F32 M_1 h_1, .X .F64 M_2 h_2, op, c => resized P (Spec.lsizenn2 .F64) c fun _ => Spec.lcvtop__ P (.X .F32 M_1 h_1) (.X .F64 M_2 h_2) op c
  | .X .F64 M_1 h_1, .X .F32 M_2 h_2, op, c => resized P (Spec.lsizenn2 .F32) c fun _ => Spec.lcvtop__ P (.X .F64 M_1 h_1) (.X .F32 M_2 h_2) op c
  | sh_1, sh_2, op, c => (Spec.lcvtop__ P sh_1 sh_2 op c).map .ofList

/-- `$vcvtop__`, as a function: the lanes of a half, or all of them, with zeros behind them where the operator says so. -/
def convertLanes (P : Choices) (sh_1 sh_2 : Shape) (op : VCvtOp sh_1 sh_2) (v : V128) : Option (Results V128) := do
  let half ← Spec.halfop sh_1 sh_2 op
  let zero ← Spec.zeroop sh_1 sh_2 op
  let cs ← Spec.lanes_ sh_1 v
  let M_1 := (Spec.dim sh_1).i
  let M_2 := (Spec.dim sh_2).i
  let cs := match half with
    | some h => (cs.drop (Spec.half h 0 M_2)).take M_2
    | none => cs
  let out ← cs.mapM (convertLane P sh_1 sh_2 op)
  let out ← match zero with
    | some _ => do let z ← Spec.zero (Spec.lanetype sh_2); some (out ++ List.replicate M_1 (.one z))
    | none => some out
  some (ofLanes sh_2 out)

end Wasm.Machine
