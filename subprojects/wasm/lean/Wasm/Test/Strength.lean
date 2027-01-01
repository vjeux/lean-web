import Wasm.Operators.Large
import Wasm.Test.Never
import Wasm.Operators.Bounds
import Wasm.Tactic.Compute
import Wasm.Utf8

/-!
# What the theorems refuse

A theorem can be true and say too little. So each statement here is a predicate of what it is about, which ours satisfies, and
something wrong is shown not to (spec 005 FR13).
-/

namespace Wasm.Test

/-! ## The function that is written by hand -/

/-- What `Spec.utf8single_iff` says of an encoder: the clauses of `$utf8single` hold of its bytes, and of no others. -/
def Encodes (encode : Char → List Byte) : Prop := ∀ ch bs, Spec.utf8single_clauses ch bs ↔ bs = encode ch

/-- spec 016 FR1: ours does. -/
theorem utf8_spec : Encodes Spec.utf8single := fun _ _ => Spec.utf8single_iff

/-- spec 016 FR1: an encoder that gives one byte for each character is refused, though it is right for the first 128. -/
theorem one_byte_is_refused : ¬Encodes fun ch => [UInt8.ofNat ch.toNat] := fun h => by
  have := (h 'é' _).mpr rfl
  exact absurd ((utf8_spec 'é' _).mp this) (by decide +kernel)

/-- spec 016 FR1: and so is one that gives a character more bytes than it needs: 0 as C0 80. -/
theorem overlong_is_refused : ¬Encodes fun ch => if ch.toNat = 0 then [0xC0, 0x80] else Spec.utf8single ch := fun h => by
  have := (h (Char.ofNat 0) _).mpr rfl
  exact absurd ((utf8_spec _ _).mp this) (by decide +kernel)

/-! ## From clause to clause -/

/-- What `Wasm.Undefined` says of a way to read clauses: on every lane of a vector it gives what the generated functions do. -/
def Reads (read : {α : Type} → List (Tried α) → Option α) : Prop :=
  ∀ (lt : LaneType) (sx : Sx) (i_1 i_2 : iN (Spec.lsizenn lt)),
    read (Spec.iabs__tried _ i_1) = Spec.iabs_ _ i_1 ∧ read (Spec.imin__tried _ sx i_1 i_2) = Spec.imin_ _ sx i_1 i_2 ∧
      read (Spec.imax__tried _ sx i_1 i_2) = Spec.imax_ _ sx i_1 i_2

/-- spec 016 FR1: both of the official readings do. -/
theorem both_readings : Reads firstTaken ∧ Reads firstStrict :=
  ⟨fun _ _ _ _ => ⟨(Spec.iabs__eq_first ..).symm, (Spec.imin__eq_first ..).symm, (Spec.imax__eq_first ..).symm⟩,
    fun lt _ _ _ => ⟨iabs_strict (lanes_have_a_width lt) _, imin_strict (lanes_have_a_width lt) _ _ _, imax_strict (lanes_have_a_width lt) _ _ _⟩⟩

/-- spec 016 FR1: one that tries the clauses from the last on is refused: the absolute value of 1 would be -1. -/
theorem from_the_last_is_refused : ¬Reads fun clauses => firstTaken clauses.reverse := fun h =>
  absurd (h .I8 .S 1 0).1 (by decide +kernel)

/-- spec 016 FR1: and so is one that only tries the first clause. -/
theorem only_the_first_is_refused : ¬Reads fun clauses => firstTaken (clauses.take 1) := fun h =>
  absurd (h .I8 .S 255 0).1 (by decide +kernel)

/-! ## What is too large for examples -/

/-- What `growing_a_table` says of a function. -/
def GrowsTables (grow : TableInst → Nat → Ref → Option TableInst) : Prop := ∀ table n r, grow table n r =
  if (∀ j ∈ table.TYPE.limits.u64?, table.REFS.length + n ≤ j.toNat) ∧ table.REFS.length + n ≤ mostElements table.TYPE.addrtype then
    some { TYPE := .mk table.TYPE.addrtype (.mk (BitVec.ofNat 64 (table.REFS.length + n)) table.TYPE.limits.u64?) table.TYPE.reftype
           REFS := table.REFS ++ List.replicate n r }
  else none

/-- spec 016 FR1: ours does that. -/
theorem grows_tables : GrowsTables Spec.growtable := growing_a_table

/-- A growing that asks for the table's own limit only. -/
def growingWithoutAddresses (table : TableInst) (n : Nat) (r : Ref) : Option TableInst :=
  if ∀ j ∈ table.TYPE.limits.u64?, table.REFS.length + n ≤ j.toNat then
    some { TYPE := .mk table.TYPE.addrtype (.mk (BitVec.ofNat 64 (table.REFS.length + n)) table.TYPE.limits.u64?) table.TYPE.reftype
           REFS := table.REFS ++ List.replicate n r }
  else none

/-- spec 016 FR1: it is refused: a table with addresses of 32 bits has no 2^32 elements. -/
theorem growing_without_addresses_is_refused : ¬GrowsTables growingWithoutAddresses := fun h => by
  have := h { TYPE := .mk .I32 (.mk 0 none) (.REF none .FUNC), REFS := [] } (2 ^ 32) (.REF_FUNC_ADDR 0)
  rw [growingWithoutAddresses, ite_eq_left (by simp), ite_eq_right (by simp [mostElements])] at this
  exact Option.some_ne_none _ this

/-- What `growing_a_memory` says of a function. -/
def GrowsMemories (grow : MemInst → Nat → Option MemInst) : Prop :=
  ∀ (addresses : AddrType) (least : U64) (most : Option U64) (share? : Option Share) (bytes : List Byte) (n : Nat),
    grow { TYPE := .PAGE addresses (.mk least most) share?, BYTES := bytes } n =
      if share? = none ∧ 65536 ∣ bytes.length ∧ (∀ j ∈ most, bytes.length / 65536 + n ≤ j.toNat) ∧ bytes.length / 65536 + n ≤ mostPages addresses then
        some { TYPE := .PAGE addresses (.mk (BitVec.ofNat 64 (bytes.length / 65536 + n)) most) none
               BYTES := bytes ++ List.replicate (n * 65536) 0 }
      else none

/-- spec 016 FR1: ours does that. -/
theorem grows_memories : GrowsMemories Spec.growmem := growing_a_memory

/-- spec 016 FR1: one that adds bytes where pages are asked for is refused, and so is one that never grows. -/
theorem growing_by_bytes_is_refused :
    (¬GrowsMemories fun memory n => some { memory with BYTES := memory.BYTES ++ List.replicate n 0 }) ∧ ¬GrowsMemories fun _ _ => none := by
  constructor <;> intro h <;> have := h .I32 0 none none [] 1 <;> rw [ite_eq_left (by simp [mostPages])] at this
  · have := congrArg (·.map (·.BYTES.length)) this
    simp [-List.reduceReplicate] at this
  · exact Option.some_ne_none _ this.symm

/-- What `allocating_a_memory` says of a function. -/
def AllocatesMemories (allocate : Store → MemType → Store × MemAddr) : Prop :=
  ∀ (s : Store) (addresses : AddrType) (least : U64) (most : Option U64),
    allocate s (.PAGE addresses (.mk least most) none) =
      ({ s with MEMS := s.MEMS ++ [{ TYPE := .PAGE addresses (.mk least most) none, BYTES := List.replicate (least.toNat * 65536) 0 }] }, s.MEMS.length) ∧
    allocate s (.PAGE addresses (.mk least most) (some .SHARED)) =
      ({ s with MEMS := s.MEMS ++ [{ TYPE := .PAGE addresses (.mk least most) (some .SHARED), BYTES := [] }] }, s.MEMS.length)

/-- spec 016 FR1: ours does that. -/
theorem allocates_memories : AllocatesMemories Spec.allocmem := allocating_a_memory

/-- spec 016 FR1: a new memory without its pages is refused. -/
theorem allocating_nothing_is_refused :
    ¬AllocatesMemories fun s type => ({ s with MEMS := s.MEMS ++ [{ TYPE := type, BYTES := [] }] }, s.MEMS.length) := fun h => by
  have := congrArg (fun p => p.1.MEMS.map (·.BYTES.length)) (h ⟨[], [], [], [], [], [], [], [], [], []⟩ .I32 1 none).1
  simp [-List.reduceReplicate] at this

/-- spec 016 FR7: a shared memory with bytes of its own is refused. -/
theorem sharing_bytes_is_refused :
    ¬AllocatesMemories fun s type => ({ s with MEMS := s.MEMS ++ [{ TYPE := type, BYTES := List.replicate (type.limits.u64.toNat * 65536) 0 }] }, s.MEMS.length) := fun h => by
  have := congrArg (fun p => p.1.MEMS.map (·.BYTES.length)) (h ⟨[], [], [], [], [], [], [], [], [], []⟩ .I32 1 none).2
  simp [-List.reduceReplicate] at this

/-- What `division_has_no_result` says of a function. -/
def Traps (divide : (N : Nat) → Sx → iN N → iN N → Option (Option (iN N))) : Prop :=
  ∀ N sx i_1 i_2, divide N sx i_1 i_2 = some none ↔ i_2.toNat = 0 ∨ (sx = .S ∧ i_1.toInt = -2 ^ (N - 1) ∧ i_2.toInt = -1)

/-- spec 016 FR1: ours does that. -/
theorem division_traps : Traps Spec.idiv_ := Integers.division_has_no_result

/-- spec 016 FR1: one that only traps for the divisor 0 is refused. -/
theorem trapping_for_zero_only_is_refused : ¬Traps fun _ _ _ i_2 => if i_2.toNat = 0 then some none else some (some 0) := fun h =>
  absurd ((h 32 .S (BitVec.ofNat 32 0x80000000) (BitVec.ofNat 32 0xFFFFFFFF)).mpr (by decide +kernel)) (by decide +kernel)

/-- What `relaxed_swizzle_lane` says of a function. -/
def Swizzles (swizzle : Choices → (N : Nat) → List (iN N) → iN N → Option (iN N)) : Prop :=
  ∀ (P : Choices) {N : Nat} (cs : List (iN N)) (i : iN N), swizzle P N cs i =
    if i.toNat < cs.length then cs[i.toNat]?
    else if i.toInt < 0 then some 0
    else if cs = [] then none
    else (cs[i.toNat % cs.length]?).bind fun c => Spec.relaxed2 P P.R_swizzle 0 c

/-- spec 016 FR1: ours does that. -/
theorem relaxed_swizzles : Swizzles Spec.irelaxed_swizzle_lane_ := relaxed_swizzle_lane

/-- A profile that chooses the second result of each relaxed operation. -/
def secondResults : Choices where
  ND := true
  R_fmadd := ⟨1, by decide⟩
  R_fmax := ⟨1, by decide⟩
  R_fmin := ⟨1, by decide⟩
  R_idot := ⟨1, by decide⟩
  R_idot_add := ⟨1, by decide⟩
  R_iq15mulr := ⟨1, by decide⟩
  R_laneselect := ⟨1, by decide⟩
  R_swizzle := ⟨1, by decide⟩
  R_trunc_s := ⟨1, by decide⟩
  R_trunc_u := ⟨1, by decide⟩
  dots := ()

/-- spec 016 FR1: the swizzle that is not relaxed is refused: it gives 0 where a profile may choose the lane of the index modulo their number. -/
theorem the_plain_swizzle_is_refused : ¬Swizzles fun _ => Spec.iswizzle_lane_ := fun h =>
  absurd (h secondResults (N := 8) [7] 1) (by decide +kernel)

/-! ## What always holds -/

/-- What `min_and_max_are_whole` says of the conditions of a second clause, one for `$imin_` and one for `$imax_`. -/
def Whole (min max : Nat → Nat → Prop) : Prop := ∀ (N : Nat) (i_1 i_2 : iN N),
  (¬i_1.toNat ≤ i_2.toNat → min i_1.toNat i_2.toNat) ∧ (¬i_1.toNat ≥ i_2.toNat → max i_1.toNat i_2.toNat)

/-- spec 016 FR1: the source's are whole. -/
theorem conditions_are_whole : Whole (· > ·) (· < ·) := min_and_max_are_whole

/-- spec 016 FR1: a condition that leaves out a pair is refused. -/
theorem a_gap_is_refused : ¬Whole (fun a b => a > b + 1) (· < ·) := fun h => absurd (h 8 1 0).1 (by decide +kernel)

/-- What `functions_get_the_next_addresses` says of a way to allocate functions. -/
def NextAddresses (allocate : Store → List DefType → List FuncCode → List ModuleInst → Option (Store × List FuncAddr)) : Prop :=
  ∀ {s s_2 s_4 s_5 s_6 s_7 : Store} {jts gts vals gas mts tts refs tas oks bss das rts refss eas dts codes mis fas},
    Spec.allocglobals (Spec.alloctags s jts).1 gts vals = some (s_2, gas) → Spec.alloctables (Spec.allocmems s_2 mts).1 tts refs = some (s_4, tas) →
    Spec.allocdatas s_4 oks bss = some (s_5, das) → Spec.allocelems s_5 rts refss = some (s_6, eas) → allocate s_6 dts codes mis = some (s_7, fas) →
    fas = (List.range dts.length).map fun i => s.FUNCS.length + i

/-- spec 016 FR1: ours does that. -/
theorem next_addresses : NextAddresses Spec.allocfuncs := functions_get_the_next_addresses

def noStore : Store := ⟨[], [], [], [], [], [], [], [], [], []⟩
def noModule : ModuleInst := ⟨[], [], [], [], [], [], [], [], []⟩

/-- spec 016 FR1: addresses that count from 1 are refused. -/
theorem counting_from_one_is_refused : ¬NextAddresses fun s dts codes mis =>
    (Spec.allocfuncs s dts codes mis).map fun (s', fas) => (s', fas.map (· + 1)) := fun h => by
  have := h (s := noStore) (jts := []) (gts := []) (vals := []) (mts := []) (tts := []) (refs := []) (oks := []) (bss := []) (rts := [])
    (refss := []) (dts := [.DEF (.REC []) 0]) (codes := [.HOSTFUNC ""]) (mis := [noModule]) rfl rfl rfl rfl rfl
  exact absurd this (by decide)

/-- What `clos_deftypes_defined` and `alloctypes_defined` say of functions: they give a type for each one, up to 2^32 of them. -/
def Closes (close : List DefType → Option (List DefType)) : Prop :=
  ∀ dts, dts.length ≤ 2 ^ 32 → ∃ dts', close dts = some dts' ∧ dts'.length = dts.length
def AllocatesTypes (allocate : List TypeDef → Option (List DefType)) : Prop :=
  ∀ types, typeCount types < 2 ^ 32 → ∃ dts, allocate types = some dts ∧ dts.length = typeCount types

/-- spec 016 FR1: ours does. -/
theorem closes : Closes Spec.clos_deftypes := clos_deftypes_defined

/-- spec 016 FR1: and so does ours for the types of a module. -/
theorem allocates_types : AllocatesTypes Spec.alloctypes := alloctypes_defined

/-- spec 016 FR1: a closing that leaves out the first type is refused, and so is one that never answers. -/
theorem closing_the_rest_is_refused : (¬Closes fun dts => Spec.clos_deftypes dts.tail) ∧ ¬Closes fun _ => none := by
  constructor <;> intro h <;> obtain ⟨dts', h1, h2⟩ := h [.DEF (.REC []) 0] (by decide)
  · obtain rfl : [] = dts' := Option.some.inj h1
    simp at h2
  · simp at h1

/-- spec 016 FR1: allocating one type for each definition is refused: a definition can have two types that refer to each other. -/
theorem one_type_for_each_definition_is_refused :
    ¬AllocatesTypes fun types => some (types.map fun type => .DEF type.rectype 0) := fun h => by
  obtain ⟨dts, h1, h2⟩ := h [.TYPE (.REC [.SUB none [] (.STRUCT []), .SUB none [] (.STRUCT [])])] (by decide)
  obtain rfl := Option.some.inj h1
  exact absurd h2 (by decide)

/-- What `growing_too_far` says of a function. -/
def StopsAt64Bits (grow : TableInst → Nat → Ref → Option TableInst) : Prop := ∀ table r, grow table (2 ^ 64) r = none

/-- spec 016 FR1: ours does that. -/
theorem stops_at_64_bits : StopsAt64Bits Spec.growtable := growing_too_far

/-- spec 016 FR1: the growing that asks for the table's own limit only is refused by this, too. -/
theorem growing_for_ever_is_refused : ¬StopsAt64Bits growingWithoutAddresses := fun h => by
  have := h { TYPE := .mk .I64 (.mk 0 none) (.REF none .FUNC), REFS := [] } (.REF_FUNC_ADDR 0)
  rw [growingWithoutAddresses, ite_eq_left (by simp)] at this
  exact Option.some_ne_none _ this

/-! ## What the reading of undefined premises is about -/

/-- What `functions_with_undefined_premises` and `uses_that_matter` say of the list that the generator writes. -/
def IsKnown (all : List (String × List String)) : Prop :=
  all.map (·.1) = ["aligned", "demote__", "fceil_", "fexp_", "ffloor_", "fmax_", "fmin_", "fnearest_", "fpmax_", "fpmin_", "fround_", "fsqrt_near_", "ftrunc_",
      "iabs_", "idiv_", "imax_", "imin_", "inv_fmagbits_", "inv_signed_", "irelaxed_q15mulr_", "irelaxed_swizzle_lane_", "is_shared", "promote__",
      "relaxed_trunc__", "sat_s_", "signed_", "tearing", "trunc__"] ∧
    all.filter (·.1 ∈ ["aligned", "iabs_", "imax_", "imin_", "sat_s_", "fround_", "irelaxed_q15mulr_", "relaxed_trunc__", "trunc__"]) =
      [("aligned", ["Step", "Step_pure", "Step_read", "Step_shared"]), ("fround_", ["ieee_"]), ("iabs_", ["vunop_"]), ("imax_", ["vbinop_"]), ("imin_", ["vbinop_"]), ("irelaxed_q15mulr_", ["vbinop_"]),
        ("relaxed_trunc__", ["lcvtop__"]), ("sat_s_", ["iadd_sat_", "iq15mulr_sat_", "isub_sat_", "narrow__", "trunc_sat__"]),
        ("trunc__", ["cvtop__", "relaxed_trunc__"])]

/-- spec 016 FR1: this version's is known. -/
theorem is_known : IsKnown Spec.withUndefinedPremises := ⟨functions_with_undefined_premises, uses_that_matter⟩

/-- spec 016 FR1: one more function in it is refused, and so is one more use of a function where the reading matters. -/
theorem something_new_is_refused : ¬IsKnown (Spec.withUndefinedPremises ++ [("new", [])]) ∧
    ¬IsKnown (Spec.withUndefinedPremises.map fun (f, users) => (f, if f = "iabs_" then "unop_" :: users else users)) := by
  constructor <;> intro h
  · exact absurd h.1 (by decide +kernel)
  · exact absurd h.2 (by decide +kernel)

/-- What `readings_differ_at_zero` says of the strict reading, and what `saturated` says of it. -/
def DiffersAtZero (read : {α : Type} → List (Tried α) → Option α) : Prop :=
  read (Spec.sat_s__tried 0 5) = none ∧ Spec.sat_s_ 0 5 = 5 ∧ read (Spec.iabs__tried 0 0) = none ∧ Spec.iabs_ 0 0 = some 0 ∧
    read (Spec.imin__tried 0 .S 0 0) = none ∧ Spec.imin_ 0 .S 0 0 = some 0 ∧ read (Spec.imax__tried 0 .S 0 0) = none ∧ Spec.imax_ 0 .S 0 0 = some 0
def Saturates (read : {α : Type} → List (Tried α) → Option α) : Prop := ∀ (N : Nat) (i : Int),
  (read (Spec.sat_s__tried N i)).bind (Spec.inv_signed_ N) = Spec.inv_signed_ N (Spec.sat_s_ N i)

/-- spec 016 FR1: the strict reading has both. -/
theorem strict_differs_and_saturates : DiffersAtZero firstStrict ∧ Saturates firstStrict := ⟨readings_differ_at_zero, saturated⟩

/-- spec 016 FR1: at the width 0 the other reading is refused, which is the one that is generated: so the two are not the same. -/
theorem the_other_reading_is_refused : ¬DiffersAtZero firstTaken := fun h => absurd h.1 (by decide +kernel)

/-- spec 016 FR1: one whose clauses are tried from the last on is refused: 127 + 1 would have no result with 8 bits, and not 127. -/
theorem a_sum_from_the_last_is_refused : ¬Saturates fun clauses => firstTaken clauses.reverse := fun h => absurd (h 8 128) (by decide +kernel)

/-- What `lanes_have_a_width` says of the widths of lanes. -/
def HaveWidths (width : LaneType → Nat) : Prop := ∀ lt, 1 ≤ width lt

/-- spec 016 FR1: this version's are. -/
theorem widths : HaveWidths Spec.lsizenn := lanes_have_a_width

/-- spec 016 FR1: a lane without bits is refused. -/
theorem no_bits_are_refused : ¬HaveWidths fun lt => Spec.lsizenn lt - 8 := fun h => absurd (h .I8) (by decide)

/-! ## Rounding and NaNs -/

section
open Numbers

/-- What `float_iff` says of a function that rounds. -/
def Rounds (N : Nat) (round : Rat → Option (fN N)) : Prop := ∀ r z, round r = some z ↔ Ieee N r z

/-- spec 016 FR1: ours does, for both widths. -/
theorem rounds : Rounds 32 (Spec.float_ 32) ∧ Rounds 64 (Spec.float_ 64) := ⟨fun _ _ => float_iff width_32, fun _ _ => float_iff width_64⟩

/-- spec 016 FR1: a function that gives another result for one number is refused, whatever the number and the result are: so one that rounds
halves up, or gives the largest number for an infinity. -/
theorem another_result_is_refused (r : Rat) (z : Option (fN 32)) (h : z ≠ Spec.float_ 32 r) :
    ¬Rounds 32 fun q => if q = r then z else Spec.float_ 32 q := fun other => by
  refine h (Option.ext fun z' => ?_)
  have this : (if r = r then z else Spec.float_ 32 r) = some z' ↔ Ieee 32 r z' := other r z'
  rw [ite_eq_left rfl] at this
  exact this.trans (rounds.1 r z').symm

/-- spec 016 FR1: 2^24 + 1 lies in the middle of two numbers of 32 bits, and the even one is 2^24. -/
theorem a_half_goes_to_the_even_one : Spec.float_ 32 16777217 = some (.POS (.NORM 0 24 (by decide +kernel))) ∧
    Spec.float_ 32 16777219 = some (.POS (.NORM 2 24 (by decide +kernel))) := by constructor <;> compute

/-- What `mem_nans` says of the NaNs that an operator can give. -/
def GivesNans (nans : List (fN 32) → List (fN 32)) : Prop := ∀ zs z, z ∈ nans zs ↔ ∃ n ok, (z = .POS (.NAN n ok) ∨ z = .NEG (.NAN n ok)) ∧
  (n = 2 ^ 22 ∨ 2 ^ 22 ≤ n ∧ ∃ z ∈ zs, ¬Nans.Canonical z)

/-- spec 016 FR1: ours are these, and the canonical ones alone are refused. -/
theorem nans_of_operators (P : Choices) (h : P.ND = true) : GivesNans (fun zs => (Spec.nans_ P 32 zs).getD []) := fun zs z => by
  obtain ⟨out, e, all⟩ := Nans.mem_nans (P := P) width_32 h zs
  show z ∈ (Spec.nans_ P 32 zs).getD [] ↔ _
  rw [e]; exact all z
theorem only_canonical_nans_are_refused : ¬GivesNans fun _ => [.POS (.NAN 4194304 (by decide +kernel)), .NEG (.NAN 4194304 (by decide +kernel))] := fun h => by
  have := (h [.POS (.NAN 1 (by decide +kernel))] (.POS (.NAN 4194305 (by decide +kernel)))).mpr
    ⟨_, _, .inl rfl, .inr ⟨by decide, _, List.mem_singleton.mpr rfl, by decide +kernel⟩⟩
  exact absurd this (by decide +kernel)

end

/-! ## Recursive types -/

/-- What `unrollrt_defined` says of a function: a recursive type can be unrolled. -/
def Unrolls (unroll : RecType → Option RecType) : Prop := ∀ rt, ∃ rt', unroll rt = some rt'

/-- spec 016 FR1: ours does. -/
theorem unrolls : Unrolls Spec.unrollrt := unrollrt_defined

/-- spec 016 FR1: one with a variable too few is refused. -/
theorem unrolling_with_a_variable_too_few_is_refused : ¬Unrolls fun
    | .REC sts => (sts.mapM fun st => Spec.subst_subtype st ((List.range (sts.length - 1)).map TypeVar.REC)
        ((List.range sts.length).map fun i => TypeUse.DEF (.REC sts) i)).map .REC := fun h => by
  exact absurd (Option.isSome_iff_exists.mpr (h (.REC [.SUB none [.REC 0] (.STRUCT [])]))) (by decide +kernel)

end Wasm.Test
