import Wasm.Machine.Operators

/-!
# The instructions on vectors

What a vector instruction makes of the values on the stack, without the store. Where an operator is open, the answer has every value that it can be, by number (spec 016 FR3, FR10).
-/

namespace Wasm.Machine

/-- The values that an operator can give, or why there is none. `none` is an operator that is not defined there. -/
abbrev Computed := Option (Except Trap (Results Val))

def value (v : Val) : Except Trap (Results Val) := .ok (.one v)

def vectors : Option (Results V128) → Computed
  | none => none
  | some r => some (if r.count = 0 then .error .noResult else .ok (r.map (.VCONST .V128)))

/-- And for a conversion, which has no rule where there is none. -/
def converted : Option (Results V128) → Computed
  | none => none
  | some r => if r.count = 0 then none else some (.ok (r.map (.VCONST .V128)))

/-- The vectors of a list of the source. -/
def listed (vs : Option (List V128)) : Computed := match vs with
  | none | some [] => none
  | some vs => vectors (some (.ofList vs))

def oneVector (c : Option V128) : Computed := c.map fun c => value (.VCONST .V128 c)

/-- The number in a lane of integers. -/
def laneNat : (lt : LaneType) → Lane_ lt → Nat
  | .I8, c => c.toNat
  | .I16, c => c.toNat
  | .I32, c => c.toNat
  | .I64, c => c.toNat
  | .F32, _ | .F64, _ => 0

/-- `$vextternop__`, as a function: the relaxed dot product with its sum. -/
def dotAdd (P : Choices) : (sh_1 sh_2 : IShape) → VExtTernOp sh_1 sh_2 → V128 → V128 → V128 → Option (List V128)
  | ⟨.X .I8 M_1 h, _⟩, ⟨.X .I32 M_2 h_2, _⟩, _, c_1, c_2, c_3 => do
    let N ← Spec.relaxed2 P P.R_idot_add 16 32
    let is_1 ← Spec.lanes_ (.X .I8 M_1 h) c_1
    let is_2 ← Spec.lanes_ (.X .I8 M_1 h) c_2
    let is_1 ← is_1.mapM fun i => Spec.extend__ 8 N .S i
    let sx ← Spec.relaxed2 P P.R_idot Sx.S Sx.U
    let is_2 ← is_2.mapM fun i => Spec.extend__ 8 N sx i
    let sums ← Spec.ivrelaxed_dot_ P N is_1 is_2
    let sums ← sums.mapM fun i => Spec.extend__ N 32 .S i
    let sums ← Spec.ivadd_pairwise_ 32 sums
    let c ← Spec.inv_lanes_ (.X .I32 M_2 h_2) sums
    Spec.vbinop_ P (.X .I32 M_2 h_2) .ADD c c_3
  | _, _, _, _, _, _ => none

/-- What a vector instruction makes of the values on the stack: the results, and the values that stay. -/
def vectorial (P : Choices) (i : Instr) (vs : List Val) : Option (Except Trap (Results Val) × List Val) :=
  match i, vs with
  | .VCONST vt c, vs => some (value (.VCONST vt c), vs)
  | .VVUNOP _ op, .VCONST _ c :: vs => (listed (Spec.vvunop_ .V128 op c)).map (·, vs)
  | .VVBINOP _ op, .VCONST _ c_2 :: .VCONST _ c_1 :: vs => (listed (Spec.vvbinop_ .V128 op c_1 c_2)).map (·, vs)
  | .VVTERNOP _ op, .VCONST _ c_3 :: .VCONST _ c_2 :: .VCONST _ c_1 :: vs => (listed (Spec.vvternop_ .V128 op c_1 c_2 c_3)).map (·, vs)
  | .VVTESTOP _ _, .VCONST _ c :: vs => some (value (bool (c.toNat != 0)), vs)
  | .VUNOP sh op, .VCONST _ c :: vs => (vectors (vunop P sh op c)).map (·, vs)
  | .VBINOP sh op, .VCONST _ c_2 :: .VCONST _ c_1 :: vs => (vectors (vbinop P sh op c_1 c_2)).map (·, vs)
  | .VTERNOP sh op, .VCONST _ c_3 :: .VCONST _ c_2 :: .VCONST _ c_1 :: vs => (vectors (vternop P sh op c_1 c_2 c_3)).map (·, vs)
  | .VTESTOP sh _, .VCONST _ c :: vs => (Spec.lanes_ sh c).map fun cs => (value (bool (cs.all fun l => laneNat _ l != 0)), vs)
  | .VRELOP sh op, .VCONST _ c_2 :: .VCONST _ c_1 :: vs => (oneVector (Spec.vrelop_ sh op c_1 c_2)).map (·, vs)
  | .VSHIFTOP sh op, .CONST .I32 n :: .VCONST _ c :: vs => (oneVector (Spec.vshiftop_ sh op c n)).map (·, vs)
  | .VBITMASK sh, .VCONST _ c :: vs => (Spec.vbitmaskop_ sh c).map fun n => (value (.CONST .I32 n), vs)
  | .VSWIZZLOP sh op, .VCONST _ c_2 :: .VCONST _ c_1 :: vs => (oneVector (Spec.vswizzlop_ P sh op c_1 c_2)).map (·, vs)
  | .VSHUFFLE sh is _, .VCONST _ c_2 :: .VCONST _ c_1 :: vs => (oneVector (Spec.vshufflop_ sh is c_1 c_2)).map (·, vs)
  | .VEXTUNOP sh_2 sh_1 op, .VCONST _ c :: vs => (oneVector (Spec.vextunop__ sh_1 sh_2 op c)).map (·, vs)
  | .VEXTBINOP sh_2 sh_1 op, .VCONST _ c_2 :: .VCONST _ c_1 :: vs => (oneVector (Spec.vextbinop__ P sh_1 sh_2 op c_1 c_2)).map (·, vs)
  | .VEXTTERNOP sh_2 sh_1 op, .VCONST _ c_3 :: .VCONST _ c_2 :: .VCONST _ c_1 :: vs => (listed (dotAdd P sh_1 sh_2 op c_1 c_2 c_3)).map (·, vs)
  | .VNARROW sh_2 sh_1 sx _, .VCONST _ c_2 :: .VCONST _ c_1 :: vs => (oneVector (Spec.vnarrowop__ sh_1.shape sh_2.shape sx c_1 c_2)).map (·, vs)
  | .VCVTOP sh_2 sh_1 op, .VCONST _ c :: vs => (converted (convertLanes P sh_1 sh_2 op c)).map (·, vs)
  | .VSPLAT sh, v :: vs => do
    let c ← num? (Spec.lunpack (Spec.lanetype sh)) v
    let out ← oneVector (Spec.inv_lanes_ sh (List.replicate (Spec.dim sh).i (Spec.lpacknum_ (Spec.lanetype sh) c)))
    some (out, vs)
  | .VEXTRACT_LANE sh sx? i _, .VCONST _ c :: vs => do
    let l ← (← Spec.lanes_ sh c)[i.toNat]?
    match sx? with
    | none => do let c ← Spec.lunpacknum_ (Spec.lanetype sh) l; some (value (.CONST _ c), vs)
    | some sx => some (value (i32 (extendNat (Spec.lsize (Spec.lanetype sh)) 32 sx (laneNat _ l))), vs)
  | .VREPLACE_LANE sh i, v :: .VCONST _ c :: vs => do
    let n ← num? (Spec.lunpack (Spec.lanetype sh)) v
    let ls ← Spec.lanes_ sh c
    let out ← oneVector (if i.toNat < ls.length then Spec.inv_lanes_ sh (ls.set i.toNat (Spec.lpacknum_ (Spec.lanetype sh) n)) else none)
    some (out, vs)
  | _, _ => none

end Wasm.Machine
