import Wasm.Gen.TextTypes

/-!
Generated from `specification/wasm-latest/6.3-text.instructions.spectec` of the WebAssembly specification. Do not edit.
-/

set_option linter.unusedVariables false

namespace Wasm

/-- `Tlabel_` -/
inductive Spec.Tlabel_ : (I : IdCtxt) → List String → (Option Name) × IdCtxt → Prop where
  | mk {I : IdCtxt} {id? : Option Name} :
      id? = none →
      Spec.Tlabel_ I [] (none, { I with LABELS := [id?] ++ I.LABELS })
  | id {I : IdCtxt} {id : Name} {bs : List String} :
      Lexeme Spec.Tid bs id →
      ¬ some id ∈ I.LABELS →
      Spec.Tlabel_ I bs (some id, { I with LABELS := [some id] ++ I.LABELS })
  | id_2 {I : IdCtxt} {id : Name} {x : Idx} {bs : List String} :
      Lexeme Spec.Tid bs id →
      I.LABELS[x.toNat]? = some (some id) →
      x.toNat < I.LABELS.length →
      Spec.Tlabel_ I bs (some id, { { I with LABELS := I.LABELS.set x.toNat none } with LABELS := [some id] ++ { I with LABELS := I.LABELS.set x.toNat none }.LABELS })

/-- A production before `IDX` derives this. -/
inductive Spec.Tblocktype_.before_IDX : (I : IdCtxt) → List String → Prop where
  | RESULT {I : IdCtxt} {t? : Option ValType} {bs bs_1 : List String} :
      Spec.Tparam_.many I bs [] →
      Spec.Tresult_.many I bs_1 t?.toList →
      Spec.Tblocktype_.before_IDX I (bs ++ bs_1)

/-- `Tblocktype_` -/
inductive Spec.Tblocktype_ : (I : IdCtxt) → List String → BlockType → Prop where
  | RESULT {I : IdCtxt} {t? : Option ValType} {bs bs_1 : List String} :
      Spec.Tparam_.many I bs [] →
      Spec.Tresult_.many I bs_1 t?.toList →
      Spec.Tblocktype_ I (bs ++ bs_1) (BlockType.RESULT t?)
  | IDX {I : IdCtxt} {x : Idx} {I' : IdCtxt} {id?s : List (Option Name)} {bs : List String} :
      Spec.Ttypeuse_ I bs (x, I') →
      I' = { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := id?s, LABELS := [], FIELDS := [], TYPEDEFS := [] : IdCtxt } →
      (∀ id? ∈ id?s, id? = none) →
      ¬ Spec.Tblocktype_.before_IDX I bs →
      Spec.Tblocktype_ I bs (BlockType.IDX x)

/-- `Tcatch_` -/
inductive Spec.Tcatch_ : (I : IdCtxt) → List String → Catch → Prop where
  | CATCH {I : IdCtxt} {x : Idx} {l : LabelIdx} {bs bs_1 : List String} :
      Spec.Ttagidx_ I bs x →
      Spec.Tlabelidx_ I bs_1 l →
      Spec.Tcatch_ I (["(", "catch"] ++ bs ++ bs_1 ++ [")"]) (Catch.CATCH x l)
  | CATCH_REF {I : IdCtxt} {x : Idx} {l : LabelIdx} {bs bs_1 : List String} :
      Spec.Ttagidx_ I bs x →
      Spec.Tlabelidx_ I bs_1 l →
      Spec.Tcatch_ I (["(", "catch_ref"] ++ bs ++ bs_1 ++ [")"]) (Catch.CATCH_REF x l)
  | CATCH_ALL {I : IdCtxt} {l : LabelIdx} {bs : List String} :
      Spec.Tlabelidx_ I bs l →
      Spec.Tcatch_ I (["(", "catch_all"] ++ bs ++ [")"]) (Catch.CATCH_ALL l)
  | CATCH_ALL_REF {I : IdCtxt} {l : LabelIdx} {bs : List String} :
      Spec.Tlabelidx_ I bs l →
      Spec.Tcatch_ I (["(", "catch_all_ref"] ++ bs ++ [")"]) (Catch.CATCH_ALL_REF l)

/-- `Tlaneidx` -/
inductive Spec.Tlaneidx : List String → LaneIdx → Prop where
  | mk {i : U8} {bs : List String} :
      Lexeme Spec.Tu8 bs i →
      Spec.Tlaneidx bs i

/-- `Talign_` -/
inductive Spec.Talign_ : (N : Nat) → List Char → U32 → Prop where
  | u64 {N n : Nat} {m : uN 64} {bs : List Char} {c : uN 32} :
      Spec.Tu64 bs m →
      m.toNat = 2 ^ n →
      uN.mk? 32 n = some c →
      Spec.Talign_ N ("align=".toList ++ bs) c
  | mk {N n : Nat} {c : uN 32} :
      N = 2 ^ n →
      uN.mk? 32 n = some c →
      Spec.Talign_ N [] c

/-- `Toffset` -/
inductive Spec.Toffset : List Char → U64 → Prop where
  | u64 {m : uN 64} {bs : List Char} :
      Spec.Tu64 bs m →
      Spec.Toffset ("offset=".toList ++ bs) m
  | mk :
      Spec.Toffset [] (BitVec.ofNat 64 0)

/-- `Tmemarg_` -/
inductive Spec.Tmemarg_ : (N : Nat) → List String → MemArg → Prop where
  | mk {N : Nat} {n : uN 32} {m : uN 64} {bs bs_1 : List String} :
      Lexeme Spec.Toffset bs m →
      Lexeme (Spec.Talign_ N) bs_1 n →
      Spec.Tmemarg_ N (bs ++ bs_1) { ALIGN := n, OFFSET := m : MemArg }

/-- A production before `SELECT_2` derives this. -/
inductive Spec.Tplaininstr_.before_SELECT_2 : (I : IdCtxt) → List String → Prop where
  | SELECT {I : IdCtxt} :
      Spec.Tplaininstr_.before_SELECT_2 I ["select"]

/-- `Tplaininstr_` -/
inductive Spec.Tplaininstr_ : (I : IdCtxt) → List String → Instr → Prop where
  | UNREACHABLE {I : IdCtxt} :
      Spec.Tplaininstr_ I ["unreachable"] Instr.UNREACHABLE
  | NOP {I : IdCtxt} :
      Spec.Tplaininstr_ I ["nop"] Instr.NOP
  | DROP {I : IdCtxt} :
      Spec.Tplaininstr_ I ["drop"] Instr.DROP
  | SELECT {I : IdCtxt} :
      Spec.Tplaininstr_ I ["select"] (Instr.SELECT none)
  | SELECT_2 {I : IdCtxt} {ts : List ValType} {bs : List String} :
      Spec.Tresult_.many I bs ts →
      ¬ Spec.Tplaininstr_.before_SELECT_2 I (["select"] ++ bs) →
      Spec.Tplaininstr_ I (["select"] ++ bs) (Instr.SELECT (some ts))
  | BR {I : IdCtxt} {l : LabelIdx} {bs : List String} :
      Spec.Tlabelidx_ I bs l →
      Spec.Tplaininstr_ I (["br"] ++ bs) (Instr.BR l)
  | BR_IF {I : IdCtxt} {l : LabelIdx} {bs : List String} :
      Spec.Tlabelidx_ I bs l →
      Spec.Tplaininstr_ I (["br_if"] ++ bs) (Instr.BR_IF l)
  | BR_TABLE {I : IdCtxt} {ls : List LabelIdx} {l' : LabelIdx} {bss : List (List String)} {bs_1 : List String} :
      ls.length = bss.length →
      (∀ labelidx bs, (labelidx, bs) ∈ List.zip ls bss → Spec.Tlabelidx_ I bs labelidx) →
      Spec.Tlabelidx_ I bs_1 l' →
      Spec.Tplaininstr_ I (["br_table"] ++ bss.flatten ++ bs_1) (Instr.BR_TABLE ls l')
  | BR_ON_NULL {I : IdCtxt} {l : LabelIdx} {bs : List String} :
      Spec.Tlabelidx_ I bs l →
      Spec.Tplaininstr_ I (["br_on_null"] ++ bs) (Instr.BR_ON_NULL l)
  | BR_ON_NON_NULL {I : IdCtxt} {l : LabelIdx} {bs : List String} :
      Spec.Tlabelidx_ I bs l →
      Spec.Tplaininstr_ I (["br_on_non_null"] ++ bs) (Instr.BR_ON_NON_NULL l)
  | BR_ON_CAST {I : IdCtxt} {l : LabelIdx} {rt_1 rt_2 : RefType} {bs bs_1 bs_2 : List String} :
      Spec.Tlabelidx_ I bs l →
      Spec.Treftype_ I bs_1 rt_1 →
      Spec.Treftype_ I bs_2 rt_2 →
      Spec.Tplaininstr_ I (["br_on_cast"] ++ bs ++ bs_1 ++ bs_2) (Instr.BR_ON_CAST l rt_1 rt_2)
  | BR_ON_CAST_FAIL {I : IdCtxt} {l : LabelIdx} {rt_1 rt_2 : RefType} {bs bs_1 bs_2 : List String} :
      Spec.Tlabelidx_ I bs l →
      Spec.Treftype_ I bs_1 rt_1 →
      Spec.Treftype_ I bs_2 rt_2 →
      Spec.Tplaininstr_ I (["br_on_cast_fail"] ++ bs ++ bs_1 ++ bs_2) (Instr.BR_ON_CAST_FAIL l rt_1 rt_2)
  | CALL {I : IdCtxt} {x : Idx} {bs : List String} :
      Spec.Tfuncidx_ I bs x →
      Spec.Tplaininstr_ I (["call"] ++ bs) (Instr.CALL x)
  | CALL_REF_IDX {I : IdCtxt} {x : Idx} {bs : List String} :
      Spec.Ttypeidx_ I bs x →
      Spec.Tplaininstr_ I (["call_ref"] ++ bs) (Instr.CALL_REF (TypeUse.IDX x))
  | CALL_INDIRECT_IDX {I : IdCtxt} {x y : Idx} {I' : IdCtxt} {id?s : List (Option Name)} {bs bs_1 : List String} :
      Spec.Ttableidx_ I bs x →
      Spec.Ttypeuse_ I bs_1 (y, I') →
      I' = { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := id?s, LABELS := [], FIELDS := [], TYPEDEFS := [] : IdCtxt } →
      (∀ id? ∈ id?s, id? = none) →
      Spec.Tplaininstr_ I (["call_indirect"] ++ bs ++ bs_1) (Instr.CALL_INDIRECT x (TypeUse.IDX y))
  | RETURN {I : IdCtxt} :
      Spec.Tplaininstr_ I ["return"] Instr.RETURN
  | RETURN_CALL {I : IdCtxt} {x : Idx} {bs : List String} :
      Spec.Tfuncidx_ I bs x →
      Spec.Tplaininstr_ I (["return_call"] ++ bs) (Instr.RETURN_CALL x)
  | RETURN_CALL_REF_IDX {I : IdCtxt} {x : Idx} {bs : List String} :
      Spec.Ttypeidx_ I bs x →
      Spec.Tplaininstr_ I (["return_call_ref"] ++ bs) (Instr.RETURN_CALL_REF (TypeUse.IDX x))
  | RETURN_CALL_INDIRECT_IDX {I : IdCtxt} {x y : Idx} {I' : IdCtxt} {id?s : List (Option Name)} {bs bs_1 : List String} :
      Spec.Ttableidx_ I bs x →
      Spec.Ttypeuse_ I bs_1 (y, I') →
      I' = { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := id?s, LABELS := [], FIELDS := [], TYPEDEFS := [] : IdCtxt } →
      (∀ id? ∈ id?s, id? = none) →
      Spec.Tplaininstr_ I (["return_call_indirect"] ++ bs ++ bs_1) (Instr.RETURN_CALL_INDIRECT x (TypeUse.IDX y))
  | THROW {I : IdCtxt} {x : Idx} {bs : List String} :
      Spec.Ttagidx_ I bs x →
      Spec.Tplaininstr_ I (["throw"] ++ bs) (Instr.THROW x)
  | RETHROW {I : IdCtxt} {l : LabelIdx} {bs : List String} :
      Spec.Tlabelidx_ I bs l →
      Spec.Tplaininstr_ I (["rethrow"] ++ bs) (Instr.RETHROW l)
  | THROW_REF {I : IdCtxt} :
      Spec.Tplaininstr_ I ["throw_ref"] Instr.THROW_REF
  | LOCAL_GET {I : IdCtxt} {x : Idx} {bs : List String} :
      Spec.Tlocalidx_ I bs x →
      Spec.Tplaininstr_ I (["local.get"] ++ bs) (Instr.LOCAL_GET x)
  | LOCAL_SET {I : IdCtxt} {x : Idx} {bs : List String} :
      Spec.Tlocalidx_ I bs x →
      Spec.Tplaininstr_ I (["local.set"] ++ bs) (Instr.LOCAL_SET x)
  | LOCAL_TEE {I : IdCtxt} {x : Idx} {bs : List String} :
      Spec.Tlocalidx_ I bs x →
      Spec.Tplaininstr_ I (["local.tee"] ++ bs) (Instr.LOCAL_TEE x)
  | GLOBAL_GET {I : IdCtxt} {x : Idx} {bs : List String} :
      Spec.Tglobalidx_ I bs x →
      Spec.Tplaininstr_ I (["global.get"] ++ bs) (Instr.GLOBAL_GET x)
  | GLOBAL_SET {I : IdCtxt} {x : Idx} {bs : List String} :
      Spec.Tglobalidx_ I bs x →
      Spec.Tplaininstr_ I (["global.set"] ++ bs) (Instr.GLOBAL_SET x)
  | TABLE_GET {I : IdCtxt} {x : Idx} {bs : List String} :
      Spec.Ttableidx_ I bs x →
      Spec.Tplaininstr_ I (["table.get"] ++ bs) (Instr.TABLE_GET x)
  | TABLE_SET {I : IdCtxt} {x : Idx} {bs : List String} :
      Spec.Ttableidx_ I bs x →
      Spec.Tplaininstr_ I (["table.set"] ++ bs) (Instr.TABLE_SET x)
  | TABLE_SIZE {I : IdCtxt} {x : Idx} {bs : List String} :
      Spec.Ttableidx_ I bs x →
      Spec.Tplaininstr_ I (["table.size"] ++ bs) (Instr.TABLE_SIZE x)
  | TABLE_GROW {I : IdCtxt} {x : Idx} {bs : List String} :
      Spec.Ttableidx_ I bs x →
      Spec.Tplaininstr_ I (["table.grow"] ++ bs) (Instr.TABLE_GROW x)
  | TABLE_FILL {I : IdCtxt} {x : Idx} {bs : List String} :
      Spec.Ttableidx_ I bs x →
      Spec.Tplaininstr_ I (["table.fill"] ++ bs) (Instr.TABLE_FILL x)
  | TABLE_COPY {I : IdCtxt} {x_1 x_2 : Idx} {bs bs_1 : List String} :
      Spec.Ttableidx_ I bs x_1 →
      Spec.Ttableidx_ I bs_1 x_2 →
      Spec.Tplaininstr_ I (["table.copy"] ++ bs ++ bs_1) (Instr.TABLE_COPY x_1 x_2)
  | TABLE_INIT {I : IdCtxt} {x y : Idx} {bs bs_1 : List String} :
      Spec.Ttableidx_ I bs x →
      Spec.Telemidx_ I bs_1 y →
      Spec.Tplaininstr_ I (["table.init"] ++ bs ++ bs_1) (Instr.TABLE_INIT x y)
  | ELEM_DROP {I : IdCtxt} {x : Idx} {bs : List String} :
      Spec.Telemidx_ I bs x →
      Spec.Tplaininstr_ I (["elem.drop"] ++ bs) (Instr.ELEM_DROP x)
  | LOAD_I32 {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 4 bs_1 ao →
      Spec.Tplaininstr_ I (["i32.load"] ++ bs ++ bs_1) (Instr.LOAD NumType.I32 none x ao)
  | LOAD_I64 {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 8 bs_1 ao →
      Spec.Tplaininstr_ I (["i64.load"] ++ bs ++ bs_1) (Instr.LOAD NumType.I64 none x ao)
  | LOAD_F32 {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 4 bs_1 ao →
      Spec.Tplaininstr_ I (["f32.load"] ++ bs ++ bs_1) (Instr.LOAD NumType.F32 none x ao)
  | LOAD_F64 {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 8 bs_1 ao →
      Spec.Tplaininstr_ I (["f64.load"] ++ bs ++ bs_1) (Instr.LOAD NumType.F64 none x ao)
  | LOAD_I32_8_S {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} (h : Sz.mk_ok 8)
      (h_1 : LoadOp.Inn.mk_ok AddrType.I32 (Sz.mk 8 h) Sx.S) :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 1 bs_1 ao →
      Spec.Tplaininstr_ I (["i32.load8_s"] ++ bs ++ bs_1) (Instr.LOAD NumType.I32 (some (LoadOp.Inn.mk (Sz.mk 8 h) Sx.S h_1)) x ao)
  | LOAD_I32_8_U {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} (h : Sz.mk_ok 8)
      (h_1 : LoadOp.Inn.mk_ok AddrType.I32 (Sz.mk 8 h) Sx.U) :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 1 bs_1 ao →
      Spec.Tplaininstr_ I (["i32.load8_u"] ++ bs ++ bs_1) (Instr.LOAD NumType.I32 (some (LoadOp.Inn.mk (Sz.mk 8 h) Sx.U h_1)) x ao)
  | LOAD_I32_16_S {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} (h : Sz.mk_ok 16)
      (h_1 : LoadOp.Inn.mk_ok AddrType.I32 (Sz.mk 16 h) Sx.S) :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 2 bs_1 ao →
      Spec.Tplaininstr_ I (["i32.load16_s"] ++ bs ++ bs_1) (Instr.LOAD NumType.I32 (some (LoadOp.Inn.mk (Sz.mk 16 h) Sx.S h_1)) x ao)
  | LOAD_I32_16_U {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} (h : Sz.mk_ok 16)
      (h_1 : LoadOp.Inn.mk_ok AddrType.I32 (Sz.mk 16 h) Sx.U) :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 2 bs_1 ao →
      Spec.Tplaininstr_ I (["i32.load16_u"] ++ bs ++ bs_1) (Instr.LOAD NumType.I32 (some (LoadOp.Inn.mk (Sz.mk 16 h) Sx.U h_1)) x ao)
  | LOAD_I64_8_S {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} (h : Sz.mk_ok 8)
      (h_1 : LoadOp.Inn.mk_ok AddrType.I64 (Sz.mk 8 h) Sx.S) :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 1 bs_1 ao →
      Spec.Tplaininstr_ I (["i64.load8_s"] ++ bs ++ bs_1) (Instr.LOAD NumType.I64 (some (LoadOp.Inn.mk (Sz.mk 8 h) Sx.S h_1)) x ao)
  | LOAD_I64_8_U {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} (h : Sz.mk_ok 8)
      (h_1 : LoadOp.Inn.mk_ok AddrType.I64 (Sz.mk 8 h) Sx.U) :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 1 bs_1 ao →
      Spec.Tplaininstr_ I (["i64.load8_u"] ++ bs ++ bs_1) (Instr.LOAD NumType.I64 (some (LoadOp.Inn.mk (Sz.mk 8 h) Sx.U h_1)) x ao)
  | LOAD_I64_16_S {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} (h : Sz.mk_ok 16)
      (h_1 : LoadOp.Inn.mk_ok AddrType.I64 (Sz.mk 16 h) Sx.S) :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 2 bs_1 ao →
      Spec.Tplaininstr_ I (["i64.load16_s"] ++ bs ++ bs_1) (Instr.LOAD NumType.I64 (some (LoadOp.Inn.mk (Sz.mk 16 h) Sx.S h_1)) x ao)
  | LOAD_I64_16_U {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} (h : Sz.mk_ok 16)
      (h_1 : LoadOp.Inn.mk_ok AddrType.I64 (Sz.mk 16 h) Sx.U) :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 2 bs_1 ao →
      Spec.Tplaininstr_ I (["i64.load16_u"] ++ bs ++ bs_1) (Instr.LOAD NumType.I64 (some (LoadOp.Inn.mk (Sz.mk 16 h) Sx.U h_1)) x ao)
  | LOAD_I64_32_S {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} (h : Sz.mk_ok 32)
      (h_1 : LoadOp.Inn.mk_ok AddrType.I64 (Sz.mk 32 h) Sx.S) :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 4 bs_1 ao →
      Spec.Tplaininstr_ I (["i64.load32_s"] ++ bs ++ bs_1) (Instr.LOAD NumType.I64 (some (LoadOp.Inn.mk (Sz.mk 32 h) Sx.S h_1)) x ao)
  | LOAD_I64_32_U {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} (h : Sz.mk_ok 32)
      (h_1 : LoadOp.Inn.mk_ok AddrType.I64 (Sz.mk 32 h) Sx.U) :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 4 bs_1 ao →
      Spec.Tplaininstr_ I (["i64.load32_u"] ++ bs ++ bs_1) (Instr.LOAD NumType.I64 (some (LoadOp.Inn.mk (Sz.mk 32 h) Sx.U h_1)) x ao)
  | VLOAD_V128 {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 16 bs_1 ao →
      Spec.Tplaininstr_ I (["v128.load"] ++ bs ++ bs_1) (Instr.VLOAD VecType.V128 none x ao)
  | VLOAD_V128_SHAPE_X_8_8_S {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} (h : Sz.mk_ok 8)
      (h_1 : Dim.mk_ok 8) (h_2 : VLoadOp.SHAPE_X_ok VecType.V128 (Sz.mk 8 h) (Dim.mk 8 h_1) Sx.S) :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 8 bs_1 ao →
      Spec.Tplaininstr_ I (["v128.load8x8_s"] ++ bs ++ bs_1) (Instr.VLOAD VecType.V128 (some (VLoadOp.SHAPE_X (Sz.mk 8 h) (Dim.mk 8 h_1) Sx.S h_2)) x ao)
  | VLOAD_V128_SHAPE_X_8_8_U {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} (h : Sz.mk_ok 8)
      (h_1 : Dim.mk_ok 8) (h_2 : VLoadOp.SHAPE_X_ok VecType.V128 (Sz.mk 8 h) (Dim.mk 8 h_1) Sx.U) :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 8 bs_1 ao →
      Spec.Tplaininstr_ I (["v128.load8x8_u"] ++ bs ++ bs_1) (Instr.VLOAD VecType.V128 (some (VLoadOp.SHAPE_X (Sz.mk 8 h) (Dim.mk 8 h_1) Sx.U h_2)) x ao)
  | VLOAD_V128_SHAPE_X_16_4_S {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} (h : Sz.mk_ok 16)
      (h_1 : Dim.mk_ok 4) (h_2 : VLoadOp.SHAPE_X_ok VecType.V128 (Sz.mk 16 h) (Dim.mk 4 h_1) Sx.S) :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 8 bs_1 ao →
      Spec.Tplaininstr_ I (["v128.load16x4_s"] ++ bs ++ bs_1) (Instr.VLOAD VecType.V128 (some (VLoadOp.SHAPE_X (Sz.mk 16 h) (Dim.mk 4 h_1) Sx.S h_2)) x ao)
  | VLOAD_V128_SHAPE_X_16_4_U {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} (h : Sz.mk_ok 16)
      (h_1 : Dim.mk_ok 4) (h_2 : VLoadOp.SHAPE_X_ok VecType.V128 (Sz.mk 16 h) (Dim.mk 4 h_1) Sx.U) :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 8 bs_1 ao →
      Spec.Tplaininstr_ I (["v128.load16x4_u"] ++ bs ++ bs_1) (Instr.VLOAD VecType.V128 (some (VLoadOp.SHAPE_X (Sz.mk 16 h) (Dim.mk 4 h_1) Sx.U h_2)) x ao)
  | VLOAD_V128_SHAPE_X_32_2_S {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} (h : Sz.mk_ok 32)
      (h_1 : Dim.mk_ok 2) (h_2 : VLoadOp.SHAPE_X_ok VecType.V128 (Sz.mk 32 h) (Dim.mk 2 h_1) Sx.S) :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 8 bs_1 ao →
      Spec.Tplaininstr_ I (["v128.load32x2_s"] ++ bs ++ bs_1) (Instr.VLOAD VecType.V128 (some (VLoadOp.SHAPE_X (Sz.mk 32 h) (Dim.mk 2 h_1) Sx.S h_2)) x ao)
  | VLOAD_V128_SHAPE_X_32_2_U {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} (h : Sz.mk_ok 32)
      (h_1 : Dim.mk_ok 2) (h_2 : VLoadOp.SHAPE_X_ok VecType.V128 (Sz.mk 32 h) (Dim.mk 2 h_1) Sx.U) :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 8 bs_1 ao →
      Spec.Tplaininstr_ I (["v128.load32x2_u"] ++ bs ++ bs_1) (Instr.VLOAD VecType.V128 (some (VLoadOp.SHAPE_X (Sz.mk 32 h) (Dim.mk 2 h_1) Sx.U h_2)) x ao)
  | VLOAD_V128_SPLAT_8 {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} (h : Sz.mk_ok 8) :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 1 bs_1 ao →
      Spec.Tplaininstr_ I (["v128.load8_splat"] ++ bs ++ bs_1) (Instr.VLOAD VecType.V128 (some (VLoadOp.SPLAT (Sz.mk 8 h))) x ao)
  | VLOAD_V128_SPLAT_16 {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} (h : Sz.mk_ok 16) :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 2 bs_1 ao →
      Spec.Tplaininstr_ I (["v128.load16_splat"] ++ bs ++ bs_1) (Instr.VLOAD VecType.V128 (some (VLoadOp.SPLAT (Sz.mk 16 h))) x ao)
  | VLOAD_V128_SPLAT_32 {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} (h : Sz.mk_ok 32) :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 4 bs_1 ao →
      Spec.Tplaininstr_ I (["v128.load32_splat"] ++ bs ++ bs_1) (Instr.VLOAD VecType.V128 (some (VLoadOp.SPLAT (Sz.mk 32 h))) x ao)
  | VLOAD_V128_SPLAT_64 {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} (h : Sz.mk_ok 64) :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 8 bs_1 ao →
      Spec.Tplaininstr_ I (["v128.load64_splat"] ++ bs ++ bs_1) (Instr.VLOAD VecType.V128 (some (VLoadOp.SPLAT (Sz.mk 64 h))) x ao)
  | VLOAD_V128_ZERO_32 {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} (h : Sz.mk_ok 32)
      (h_1 : VLoadOp.ZERO_ok VecType.V128 (Sz.mk 32 h)) :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 4 bs_1 ao →
      Spec.Tplaininstr_ I (["v128.load32_zero"] ++ bs ++ bs_1) (Instr.VLOAD VecType.V128 (some (VLoadOp.ZERO (Sz.mk 32 h) h_1)) x ao)
  | VLOAD_V128_ZERO_64 {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} (h : Sz.mk_ok 64)
      (h_1 : VLoadOp.ZERO_ok VecType.V128 (Sz.mk 64 h)) :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 8 bs_1 ao →
      Spec.Tplaininstr_ I (["v128.load64_zero"] ++ bs ++ bs_1) (Instr.VLOAD VecType.V128 (some (VLoadOp.ZERO (Sz.mk 64 h) h_1)) x ao)
  | VLOAD_LANE_V128_8 {I : IdCtxt} {x : Idx} {ao : MemArg} {i : LaneIdx} {bs bs_1 bs_2 : List String} (h : Sz.mk_ok 8) :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 1 bs_1 ao →
      Spec.Tlaneidx bs_2 i →
      Spec.Tplaininstr_ I (["v128.load8_lane"] ++ bs ++ bs_1 ++ bs_2) (Instr.VLOAD_LANE VecType.V128 (Sz.mk 8 h) x ao i)
  | VLOAD_LANE_V128_16 {I : IdCtxt} {x : Idx} {ao : MemArg} {i : LaneIdx} {bs bs_1 bs_2 : List String} (h : Sz.mk_ok 16) :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 2 bs_1 ao →
      Spec.Tlaneidx bs_2 i →
      Spec.Tplaininstr_ I (["v128.load16_lane"] ++ bs ++ bs_1 ++ bs_2) (Instr.VLOAD_LANE VecType.V128 (Sz.mk 16 h) x ao i)
  | VLOAD_LANE_V128_32 {I : IdCtxt} {x : Idx} {ao : MemArg} {i : LaneIdx} {bs bs_1 bs_2 : List String} (h : Sz.mk_ok 32) :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 4 bs_1 ao →
      Spec.Tlaneidx bs_2 i →
      Spec.Tplaininstr_ I (["v128.load32_lane"] ++ bs ++ bs_1 ++ bs_2) (Instr.VLOAD_LANE VecType.V128 (Sz.mk 32 h) x ao i)
  | VLOAD_LANE_V128_64 {I : IdCtxt} {x : Idx} {ao : MemArg} {i : LaneIdx} {bs bs_1 bs_2 : List String} (h : Sz.mk_ok 64) :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 8 bs_1 ao →
      Spec.Tlaneidx bs_2 i →
      Spec.Tplaininstr_ I (["v128.load64_lane"] ++ bs ++ bs_1 ++ bs_2) (Instr.VLOAD_LANE VecType.V128 (Sz.mk 64 h) x ao i)
  | STORE_I32 {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 4 bs_1 ao →
      Spec.Tplaininstr_ I (["i32.store"] ++ bs ++ bs_1) (Instr.STORE NumType.I32 none x ao)
  | STORE_I64 {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 8 bs_1 ao →
      Spec.Tplaininstr_ I (["i64.store"] ++ bs ++ bs_1) (Instr.STORE NumType.I64 none x ao)
  | STORE_F32 {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 4 bs_1 ao →
      Spec.Tplaininstr_ I (["f32.store"] ++ bs ++ bs_1) (Instr.STORE NumType.F32 none x ao)
  | STORE_F64 {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 8 bs_1 ao →
      Spec.Tplaininstr_ I (["f64.store"] ++ bs ++ bs_1) (Instr.STORE NumType.F64 none x ao)
  | STORE_I32_8 {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} (h : Sz.mk_ok 8)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I32 (Sz.mk 8 h)) :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 1 bs_1 ao →
      Spec.Tplaininstr_ I (["i32.store8"] ++ bs ++ bs_1) (Instr.STORE NumType.I32 (some (StoreOp.Inn.mk (Sz.mk 8 h) h_1)) x ao)
  | STORE_I32_16 {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} (h : Sz.mk_ok 16)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I32 (Sz.mk 16 h)) :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 2 bs_1 ao →
      Spec.Tplaininstr_ I (["i32.store16"] ++ bs ++ bs_1) (Instr.STORE NumType.I32 (some (StoreOp.Inn.mk (Sz.mk 16 h) h_1)) x ao)
  | STORE_I64_8 {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} (h : Sz.mk_ok 8)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I64 (Sz.mk 8 h)) :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 1 bs_1 ao →
      Spec.Tplaininstr_ I (["i64.store8"] ++ bs ++ bs_1) (Instr.STORE NumType.I64 (some (StoreOp.Inn.mk (Sz.mk 8 h) h_1)) x ao)
  | STORE_I64_16 {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} (h : Sz.mk_ok 16)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I64 (Sz.mk 16 h)) :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 2 bs_1 ao →
      Spec.Tplaininstr_ I (["i64.store16"] ++ bs ++ bs_1) (Instr.STORE NumType.I64 (some (StoreOp.Inn.mk (Sz.mk 16 h) h_1)) x ao)
  | STORE_I64_32 {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} (h : Sz.mk_ok 32)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I64 (Sz.mk 32 h)) :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 4 bs_1 ao →
      Spec.Tplaininstr_ I (["i64.store32"] ++ bs ++ bs_1) (Instr.STORE NumType.I64 (some (StoreOp.Inn.mk (Sz.mk 32 h) h_1)) x ao)
  | VSTORE_V128 {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 16 bs_1 ao →
      Spec.Tplaininstr_ I (["v128.store"] ++ bs ++ bs_1) (Instr.VSTORE VecType.V128 x ao)
  | VSTORE_LANE_V128_8 {I : IdCtxt} {x : Idx} {ao : MemArg} {i : LaneIdx} {bs bs_1 bs_2 : List String} (h : Sz.mk_ok 8) :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 1 bs_1 ao →
      Spec.Tlaneidx bs_2 i →
      Spec.Tplaininstr_ I (["v128.store8_lane"] ++ bs ++ bs_1 ++ bs_2) (Instr.VSTORE_LANE VecType.V128 (Sz.mk 8 h) x ao i)
  | VSTORE_LANE_V128_16 {I : IdCtxt} {x : Idx} {ao : MemArg} {i : LaneIdx} {bs bs_1 bs_2 : List String} (h : Sz.mk_ok 16) :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 2 bs_1 ao →
      Spec.Tlaneidx bs_2 i →
      Spec.Tplaininstr_ I (["v128.store16_lane"] ++ bs ++ bs_1 ++ bs_2) (Instr.VSTORE_LANE VecType.V128 (Sz.mk 16 h) x ao i)
  | VSTORE_LANE_V128_32 {I : IdCtxt} {x : Idx} {ao : MemArg} {i : LaneIdx} {bs bs_1 bs_2 : List String} (h : Sz.mk_ok 32) :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 4 bs_1 ao →
      Spec.Tlaneidx bs_2 i →
      Spec.Tplaininstr_ I (["v128.store32_lane"] ++ bs ++ bs_1 ++ bs_2) (Instr.VSTORE_LANE VecType.V128 (Sz.mk 32 h) x ao i)
  | VSTORE_LANE_V128_64 {I : IdCtxt} {x : Idx} {ao : MemArg} {i : LaneIdx} {bs bs_1 bs_2 : List String} (h : Sz.mk_ok 64) :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 8 bs_1 ao →
      Spec.Tlaneidx bs_2 i →
      Spec.Tplaininstr_ I (["v128.store64_lane"] ++ bs ++ bs_1 ++ bs_2) (Instr.VSTORE_LANE VecType.V128 (Sz.mk 64 h) x ao i)
  | MEMORY_SIZE {I : IdCtxt} {x : Idx} {bs : List String} :
      Spec.Tmemidx_ I bs x →
      Spec.Tplaininstr_ I (["memory.size"] ++ bs) (Instr.MEMORY_SIZE x)
  | MEMORY_GROW {I : IdCtxt} {x : Idx} {bs : List String} :
      Spec.Tmemidx_ I bs x →
      Spec.Tplaininstr_ I (["memory.grow"] ++ bs) (Instr.MEMORY_GROW x)
  | MEMORY_FILL {I : IdCtxt} {x : Idx} {bs : List String} :
      Spec.Tmemidx_ I bs x →
      Spec.Tplaininstr_ I (["memory.fill"] ++ bs) (Instr.MEMORY_FILL x)
  | MEMORY_COPY {I : IdCtxt} {x_1 x_2 : Idx} {bs bs_1 : List String} :
      Spec.Tmemidx_ I bs x_1 →
      Spec.Tmemidx_ I bs_1 x_2 →
      Spec.Tplaininstr_ I (["memory.copy"] ++ bs ++ bs_1) (Instr.MEMORY_COPY x_1 x_2)
  | MEMORY_INIT {I : IdCtxt} {x y : Idx} {bs bs_1 : List String} :
      Spec.Tmemidx_ I bs x →
      Spec.Tdataidx_ I bs_1 y →
      Spec.Tplaininstr_ I (["memory.init"] ++ bs ++ bs_1) (Instr.MEMORY_INIT x y)
  | MEMORY_NOTIFY {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 4 bs_1 ao →
      Spec.Tplaininstr_ I (["memory.atomic.notify"] ++ bs ++ bs_1) (Instr.MEMORY_NOTIFY x ao)
  | MEMORY_WAIT_I32 {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 4 bs_1 ao →
      Spec.Tplaininstr_ I (["memory.atomic.wait32"] ++ bs ++ bs_1) (Instr.MEMORY_WAIT NumType.I32 x ao)
  | MEMORY_WAIT_I64 {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 8 bs_1 ao →
      Spec.Tplaininstr_ I (["memory.atomic.wait64"] ++ bs ++ bs_1) (Instr.MEMORY_WAIT NumType.I64 x ao)
  | ATOMIC_FENCE {I : IdCtxt} :
      Spec.Tplaininstr_ I ["atomic.fence"] Instr.ATOMIC_FENCE
  | ATOMIC_LOAD_I32 {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 4 bs_1 ao →
      Spec.Tplaininstr_ I (["i32.atomic.load"] ++ bs ++ bs_1) (Instr.ATOMIC_LOAD NumType.I32 none x ao)
  | ATOMIC_LOAD_I64 {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 8 bs_1 ao →
      Spec.Tplaininstr_ I (["i64.atomic.load"] ++ bs ++ bs_1) (Instr.ATOMIC_LOAD NumType.I64 none x ao)
  | ATOMIC_LOAD_I32_8 {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} (h : Sz.mk_ok 8)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I32 (Sz.mk 8 h)) :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 1 bs_1 ao →
      Spec.Tplaininstr_ I (["i32.atomic.load8_u"] ++ bs ++ bs_1) (Instr.ATOMIC_LOAD NumType.I32 (some (StoreOp.Inn.mk (Sz.mk 8 h) h_1)) x ao)
  | ATOMIC_LOAD_I32_16 {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} (h : Sz.mk_ok 16)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I32 (Sz.mk 16 h)) :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 2 bs_1 ao →
      Spec.Tplaininstr_ I (["i32.atomic.load16_u"] ++ bs ++ bs_1) (Instr.ATOMIC_LOAD NumType.I32 (some (StoreOp.Inn.mk (Sz.mk 16 h) h_1)) x ao)
  | ATOMIC_LOAD_I64_8 {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} (h : Sz.mk_ok 8)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I64 (Sz.mk 8 h)) :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 1 bs_1 ao →
      Spec.Tplaininstr_ I (["i64.atomic.load8_u"] ++ bs ++ bs_1) (Instr.ATOMIC_LOAD NumType.I64 (some (StoreOp.Inn.mk (Sz.mk 8 h) h_1)) x ao)
  | ATOMIC_LOAD_I64_16 {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} (h : Sz.mk_ok 16)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I64 (Sz.mk 16 h)) :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 2 bs_1 ao →
      Spec.Tplaininstr_ I (["i64.atomic.load16_u"] ++ bs ++ bs_1) (Instr.ATOMIC_LOAD NumType.I64 (some (StoreOp.Inn.mk (Sz.mk 16 h) h_1)) x ao)
  | ATOMIC_LOAD_I64_32 {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} (h : Sz.mk_ok 32)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I64 (Sz.mk 32 h)) :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 4 bs_1 ao →
      Spec.Tplaininstr_ I (["i64.atomic.load32_u"] ++ bs ++ bs_1) (Instr.ATOMIC_LOAD NumType.I64 (some (StoreOp.Inn.mk (Sz.mk 32 h) h_1)) x ao)
  | ATOMIC_STORE_I32 {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 4 bs_1 ao →
      Spec.Tplaininstr_ I (["i32.atomic.store"] ++ bs ++ bs_1) (Instr.ATOMIC_STORE NumType.I32 none x ao)
  | ATOMIC_STORE_I64 {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 8 bs_1 ao →
      Spec.Tplaininstr_ I (["i64.atomic.store"] ++ bs ++ bs_1) (Instr.ATOMIC_STORE NumType.I64 none x ao)
  | ATOMIC_STORE_I32_8 {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} (h : Sz.mk_ok 8)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I32 (Sz.mk 8 h)) :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 1 bs_1 ao →
      Spec.Tplaininstr_ I (["i32.atomic.store8"] ++ bs ++ bs_1) (Instr.ATOMIC_STORE NumType.I32 (some (StoreOp.Inn.mk (Sz.mk 8 h) h_1)) x ao)
  | ATOMIC_STORE_I32_16 {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} (h : Sz.mk_ok 16)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I32 (Sz.mk 16 h)) :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 2 bs_1 ao →
      Spec.Tplaininstr_ I (["i32.atomic.store16"] ++ bs ++ bs_1) (Instr.ATOMIC_STORE NumType.I32 (some (StoreOp.Inn.mk (Sz.mk 16 h) h_1)) x ao)
  | ATOMIC_STORE_I64_8 {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} (h : Sz.mk_ok 8)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I64 (Sz.mk 8 h)) :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 1 bs_1 ao →
      Spec.Tplaininstr_ I (["i64.atomic.store8"] ++ bs ++ bs_1) (Instr.ATOMIC_STORE NumType.I64 (some (StoreOp.Inn.mk (Sz.mk 8 h) h_1)) x ao)
  | ATOMIC_STORE_I64_16 {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} (h : Sz.mk_ok 16)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I64 (Sz.mk 16 h)) :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 2 bs_1 ao →
      Spec.Tplaininstr_ I (["i64.atomic.store16"] ++ bs ++ bs_1) (Instr.ATOMIC_STORE NumType.I64 (some (StoreOp.Inn.mk (Sz.mk 16 h) h_1)) x ao)
  | ATOMIC_STORE_I64_32 {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} (h : Sz.mk_ok 32)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I64 (Sz.mk 32 h)) :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 4 bs_1 ao →
      Spec.Tplaininstr_ I (["i64.atomic.store32"] ++ bs ++ bs_1) (Instr.ATOMIC_STORE NumType.I64 (some (StoreOp.Inn.mk (Sz.mk 32 h) h_1)) x ao)
  | ATOMIC_RMW_I32_ADD {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 4 bs_1 ao →
      Spec.Tplaininstr_ I (["i32.atomic.rmw.add"] ++ bs ++ bs_1) (Instr.ATOMIC_RMW NumType.I32 none Atop.ADD x ao)
  | ATOMIC_RMW_I64_ADD {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 8 bs_1 ao →
      Spec.Tplaininstr_ I (["i64.atomic.rmw.add"] ++ bs ++ bs_1) (Instr.ATOMIC_RMW NumType.I64 none Atop.ADD x ao)
  | ATOMIC_RMW_I32_8_ADD {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} (h : Sz.mk_ok 8)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I32 (Sz.mk 8 h)) :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 1 bs_1 ao →
      Spec.Tplaininstr_ I (["i32.atomic.rmw8.add_u"] ++ bs ++ bs_1) (Instr.ATOMIC_RMW NumType.I32 (some (StoreOp.Inn.mk (Sz.mk 8 h) h_1)) Atop.ADD x ao)
  | ATOMIC_RMW_I32_16_ADD {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} (h : Sz.mk_ok 16)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I32 (Sz.mk 16 h)) :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 2 bs_1 ao →
      Spec.Tplaininstr_ I (["i32.atomic.rmw16.add_u"] ++ bs ++ bs_1) (Instr.ATOMIC_RMW NumType.I32 (some (StoreOp.Inn.mk (Sz.mk 16 h) h_1)) Atop.ADD x ao)
  | ATOMIC_RMW_I64_8_ADD {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} (h : Sz.mk_ok 8)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I64 (Sz.mk 8 h)) :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 1 bs_1 ao →
      Spec.Tplaininstr_ I (["i64.atomic.rmw8.add_u"] ++ bs ++ bs_1) (Instr.ATOMIC_RMW NumType.I64 (some (StoreOp.Inn.mk (Sz.mk 8 h) h_1)) Atop.ADD x ao)
  | ATOMIC_RMW_I64_16_ADD {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} (h : Sz.mk_ok 16)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I64 (Sz.mk 16 h)) :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 2 bs_1 ao →
      Spec.Tplaininstr_ I (["i64.atomic.rmw16.add_u"] ++ bs ++ bs_1) (Instr.ATOMIC_RMW NumType.I64 (some (StoreOp.Inn.mk (Sz.mk 16 h) h_1)) Atop.ADD x ao)
  | ATOMIC_RMW_I64_32_ADD {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} (h : Sz.mk_ok 32)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I64 (Sz.mk 32 h)) :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 4 bs_1 ao →
      Spec.Tplaininstr_ I (["i64.atomic.rmw32.add_u"] ++ bs ++ bs_1) (Instr.ATOMIC_RMW NumType.I64 (some (StoreOp.Inn.mk (Sz.mk 32 h) h_1)) Atop.ADD x ao)
  | ATOMIC_RMW_I32_SUB {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 4 bs_1 ao →
      Spec.Tplaininstr_ I (["i32.atomic.rmw.sub"] ++ bs ++ bs_1) (Instr.ATOMIC_RMW NumType.I32 none Atop.SUB x ao)
  | ATOMIC_RMW_I64_SUB {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 8 bs_1 ao →
      Spec.Tplaininstr_ I (["i64.atomic.rmw.sub"] ++ bs ++ bs_1) (Instr.ATOMIC_RMW NumType.I64 none Atop.SUB x ao)
  | ATOMIC_RMW_I32_8_SUB {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} (h : Sz.mk_ok 8)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I32 (Sz.mk 8 h)) :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 1 bs_1 ao →
      Spec.Tplaininstr_ I (["i32.atomic.rmw8.sub_u"] ++ bs ++ bs_1) (Instr.ATOMIC_RMW NumType.I32 (some (StoreOp.Inn.mk (Sz.mk 8 h) h_1)) Atop.SUB x ao)
  | ATOMIC_RMW_I32_16_SUB {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} (h : Sz.mk_ok 16)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I32 (Sz.mk 16 h)) :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 2 bs_1 ao →
      Spec.Tplaininstr_ I (["i32.atomic.rmw16.sub_u"] ++ bs ++ bs_1) (Instr.ATOMIC_RMW NumType.I32 (some (StoreOp.Inn.mk (Sz.mk 16 h) h_1)) Atop.SUB x ao)
  | ATOMIC_RMW_I64_8_SUB {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} (h : Sz.mk_ok 8)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I64 (Sz.mk 8 h)) :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 1 bs_1 ao →
      Spec.Tplaininstr_ I (["i64.atomic.rmw8.sub_u"] ++ bs ++ bs_1) (Instr.ATOMIC_RMW NumType.I64 (some (StoreOp.Inn.mk (Sz.mk 8 h) h_1)) Atop.SUB x ao)
  | ATOMIC_RMW_I64_16_SUB {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} (h : Sz.mk_ok 16)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I64 (Sz.mk 16 h)) :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 2 bs_1 ao →
      Spec.Tplaininstr_ I (["i64.atomic.rmw16.sub_u"] ++ bs ++ bs_1) (Instr.ATOMIC_RMW NumType.I64 (some (StoreOp.Inn.mk (Sz.mk 16 h) h_1)) Atop.SUB x ao)
  | ATOMIC_RMW_I64_32_SUB {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} (h : Sz.mk_ok 32)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I64 (Sz.mk 32 h)) :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 4 bs_1 ao →
      Spec.Tplaininstr_ I (["i64.atomic.rmw32.sub_u"] ++ bs ++ bs_1) (Instr.ATOMIC_RMW NumType.I64 (some (StoreOp.Inn.mk (Sz.mk 32 h) h_1)) Atop.SUB x ao)
  | ATOMIC_RMW_I32_AND {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 4 bs_1 ao →
      Spec.Tplaininstr_ I (["i32.atomic.rmw.and"] ++ bs ++ bs_1) (Instr.ATOMIC_RMW NumType.I32 none Atop.AND x ao)
  | ATOMIC_RMW_I64_AND {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 8 bs_1 ao →
      Spec.Tplaininstr_ I (["i64.atomic.rmw.and"] ++ bs ++ bs_1) (Instr.ATOMIC_RMW NumType.I64 none Atop.AND x ao)
  | ATOMIC_RMW_I32_8_AND {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} (h : Sz.mk_ok 8)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I32 (Sz.mk 8 h)) :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 1 bs_1 ao →
      Spec.Tplaininstr_ I (["i32.atomic.rmw8.and_u"] ++ bs ++ bs_1) (Instr.ATOMIC_RMW NumType.I32 (some (StoreOp.Inn.mk (Sz.mk 8 h) h_1)) Atop.AND x ao)
  | ATOMIC_RMW_I32_16_AND {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} (h : Sz.mk_ok 16)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I32 (Sz.mk 16 h)) :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 2 bs_1 ao →
      Spec.Tplaininstr_ I (["i32.atomic.rmw16.and_u"] ++ bs ++ bs_1) (Instr.ATOMIC_RMW NumType.I32 (some (StoreOp.Inn.mk (Sz.mk 16 h) h_1)) Atop.AND x ao)
  | ATOMIC_RMW_I64_8_AND {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} (h : Sz.mk_ok 8)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I64 (Sz.mk 8 h)) :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 1 bs_1 ao →
      Spec.Tplaininstr_ I (["i64.atomic.rmw8.and_u"] ++ bs ++ bs_1) (Instr.ATOMIC_RMW NumType.I64 (some (StoreOp.Inn.mk (Sz.mk 8 h) h_1)) Atop.AND x ao)
  | ATOMIC_RMW_I64_16_AND {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} (h : Sz.mk_ok 16)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I64 (Sz.mk 16 h)) :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 2 bs_1 ao →
      Spec.Tplaininstr_ I (["i64.atomic.rmw16.and_u"] ++ bs ++ bs_1) (Instr.ATOMIC_RMW NumType.I64 (some (StoreOp.Inn.mk (Sz.mk 16 h) h_1)) Atop.AND x ao)
  | ATOMIC_RMW_I64_32_AND {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} (h : Sz.mk_ok 32)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I64 (Sz.mk 32 h)) :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 4 bs_1 ao →
      Spec.Tplaininstr_ I (["i64.atomic.rmw32.and_u"] ++ bs ++ bs_1) (Instr.ATOMIC_RMW NumType.I64 (some (StoreOp.Inn.mk (Sz.mk 32 h) h_1)) Atop.AND x ao)
  | ATOMIC_RMW_I32_OR {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 4 bs_1 ao →
      Spec.Tplaininstr_ I (["i32.atomic.rmw.or"] ++ bs ++ bs_1) (Instr.ATOMIC_RMW NumType.I32 none Atop.OR x ao)
  | ATOMIC_RMW_I64_OR {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 8 bs_1 ao →
      Spec.Tplaininstr_ I (["i64.atomic.rmw.or"] ++ bs ++ bs_1) (Instr.ATOMIC_RMW NumType.I64 none Atop.OR x ao)
  | ATOMIC_RMW_I32_8_OR {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} (h : Sz.mk_ok 8)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I32 (Sz.mk 8 h)) :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 1 bs_1 ao →
      Spec.Tplaininstr_ I (["i32.atomic.rmw8.or_u"] ++ bs ++ bs_1) (Instr.ATOMIC_RMW NumType.I32 (some (StoreOp.Inn.mk (Sz.mk 8 h) h_1)) Atop.OR x ao)
  | ATOMIC_RMW_I32_16_OR {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} (h : Sz.mk_ok 16)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I32 (Sz.mk 16 h)) :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 2 bs_1 ao →
      Spec.Tplaininstr_ I (["i32.atomic.rmw16.or_u"] ++ bs ++ bs_1) (Instr.ATOMIC_RMW NumType.I32 (some (StoreOp.Inn.mk (Sz.mk 16 h) h_1)) Atop.OR x ao)
  | ATOMIC_RMW_I64_8_OR {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} (h : Sz.mk_ok 8)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I64 (Sz.mk 8 h)) :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 1 bs_1 ao →
      Spec.Tplaininstr_ I (["i64.atomic.rmw8.or_u"] ++ bs ++ bs_1) (Instr.ATOMIC_RMW NumType.I64 (some (StoreOp.Inn.mk (Sz.mk 8 h) h_1)) Atop.OR x ao)
  | ATOMIC_RMW_I64_16_OR {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} (h : Sz.mk_ok 16)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I64 (Sz.mk 16 h)) :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 2 bs_1 ao →
      Spec.Tplaininstr_ I (["i64.atomic.rmw16.or_u"] ++ bs ++ bs_1) (Instr.ATOMIC_RMW NumType.I64 (some (StoreOp.Inn.mk (Sz.mk 16 h) h_1)) Atop.OR x ao)
  | ATOMIC_RMW_I64_32_OR {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} (h : Sz.mk_ok 32)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I64 (Sz.mk 32 h)) :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 4 bs_1 ao →
      Spec.Tplaininstr_ I (["i64.atomic.rmw32.or_u"] ++ bs ++ bs_1) (Instr.ATOMIC_RMW NumType.I64 (some (StoreOp.Inn.mk (Sz.mk 32 h) h_1)) Atop.OR x ao)
  | ATOMIC_RMW_I32_XOR {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 4 bs_1 ao →
      Spec.Tplaininstr_ I (["i32.atomic.rmw.xor"] ++ bs ++ bs_1) (Instr.ATOMIC_RMW NumType.I32 none Atop.XOR x ao)
  | ATOMIC_RMW_I64_XOR {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 8 bs_1 ao →
      Spec.Tplaininstr_ I (["i64.atomic.rmw.xor"] ++ bs ++ bs_1) (Instr.ATOMIC_RMW NumType.I64 none Atop.XOR x ao)
  | ATOMIC_RMW_I32_8_XOR {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} (h : Sz.mk_ok 8)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I32 (Sz.mk 8 h)) :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 1 bs_1 ao →
      Spec.Tplaininstr_ I (["i32.atomic.rmw8.xor_u"] ++ bs ++ bs_1) (Instr.ATOMIC_RMW NumType.I32 (some (StoreOp.Inn.mk (Sz.mk 8 h) h_1)) Atop.XOR x ao)
  | ATOMIC_RMW_I32_16_XOR {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} (h : Sz.mk_ok 16)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I32 (Sz.mk 16 h)) :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 2 bs_1 ao →
      Spec.Tplaininstr_ I (["i32.atomic.rmw16.xor_u"] ++ bs ++ bs_1) (Instr.ATOMIC_RMW NumType.I32 (some (StoreOp.Inn.mk (Sz.mk 16 h) h_1)) Atop.XOR x ao)
  | ATOMIC_RMW_I64_8_XOR {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} (h : Sz.mk_ok 8)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I64 (Sz.mk 8 h)) :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 1 bs_1 ao →
      Spec.Tplaininstr_ I (["i64.atomic.rmw8.xor_u"] ++ bs ++ bs_1) (Instr.ATOMIC_RMW NumType.I64 (some (StoreOp.Inn.mk (Sz.mk 8 h) h_1)) Atop.XOR x ao)
  | ATOMIC_RMW_I64_16_XOR {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} (h : Sz.mk_ok 16)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I64 (Sz.mk 16 h)) :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 2 bs_1 ao →
      Spec.Tplaininstr_ I (["i64.atomic.rmw16.xor_u"] ++ bs ++ bs_1) (Instr.ATOMIC_RMW NumType.I64 (some (StoreOp.Inn.mk (Sz.mk 16 h) h_1)) Atop.XOR x ao)
  | ATOMIC_RMW_I64_32_XOR {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} (h : Sz.mk_ok 32)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I64 (Sz.mk 32 h)) :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 4 bs_1 ao →
      Spec.Tplaininstr_ I (["i64.atomic.rmw32.xor_u"] ++ bs ++ bs_1) (Instr.ATOMIC_RMW NumType.I64 (some (StoreOp.Inn.mk (Sz.mk 32 h) h_1)) Atop.XOR x ao)
  | ATOMIC_RMW_I32_XCHG {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 4 bs_1 ao →
      Spec.Tplaininstr_ I (["i32.atomic.rmw.xchg"] ++ bs ++ bs_1) (Instr.ATOMIC_RMW NumType.I32 none Atop.XCHG x ao)
  | ATOMIC_RMW_I64_XCHG {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 8 bs_1 ao →
      Spec.Tplaininstr_ I (["i64.atomic.rmw.xchg"] ++ bs ++ bs_1) (Instr.ATOMIC_RMW NumType.I64 none Atop.XCHG x ao)
  | ATOMIC_RMW_I32_8_XCHG {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} (h : Sz.mk_ok 8)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I32 (Sz.mk 8 h)) :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 1 bs_1 ao →
      Spec.Tplaininstr_ I (["i32.atomic.rmw8.xchg_u"] ++ bs ++ bs_1) (Instr.ATOMIC_RMW NumType.I32 (some (StoreOp.Inn.mk (Sz.mk 8 h) h_1)) Atop.XCHG x ao)
  | ATOMIC_RMW_I32_16_XCHG {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} (h : Sz.mk_ok 16)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I32 (Sz.mk 16 h)) :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 2 bs_1 ao →
      Spec.Tplaininstr_ I (["i32.atomic.rmw16.xchg_u"] ++ bs ++ bs_1) (Instr.ATOMIC_RMW NumType.I32 (some (StoreOp.Inn.mk (Sz.mk 16 h) h_1)) Atop.XCHG x ao)
  | ATOMIC_RMW_I64_8_XCHG {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} (h : Sz.mk_ok 8)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I64 (Sz.mk 8 h)) :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 1 bs_1 ao →
      Spec.Tplaininstr_ I (["i64.atomic.rmw8.xchg_u"] ++ bs ++ bs_1) (Instr.ATOMIC_RMW NumType.I64 (some (StoreOp.Inn.mk (Sz.mk 8 h) h_1)) Atop.XCHG x ao)
  | ATOMIC_RMW_I64_16_XCHG {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} (h : Sz.mk_ok 16)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I64 (Sz.mk 16 h)) :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 2 bs_1 ao →
      Spec.Tplaininstr_ I (["i64.atomic.rmw16.xchg_u"] ++ bs ++ bs_1) (Instr.ATOMIC_RMW NumType.I64 (some (StoreOp.Inn.mk (Sz.mk 16 h) h_1)) Atop.XCHG x ao)
  | ATOMIC_RMW_I64_32_XCHG {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} (h : Sz.mk_ok 32)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I64 (Sz.mk 32 h)) :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 4 bs_1 ao →
      Spec.Tplaininstr_ I (["i64.atomic.rmw32.xchg_u"] ++ bs ++ bs_1) (Instr.ATOMIC_RMW NumType.I64 (some (StoreOp.Inn.mk (Sz.mk 32 h) h_1)) Atop.XCHG x ao)
  | ATOMIC_CMPXCHG_I32 {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 4 bs_1 ao →
      Spec.Tplaininstr_ I (["i32.atomic.rmw.cmpxchg"] ++ bs ++ bs_1) (Instr.ATOMIC_CMPXCHG NumType.I32 none x ao)
  | ATOMIC_CMPXCHG_I64 {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 8 bs_1 ao →
      Spec.Tplaininstr_ I (["i64.atomic.rmw.cmpxchg"] ++ bs ++ bs_1) (Instr.ATOMIC_CMPXCHG NumType.I64 none x ao)
  | ATOMIC_CMPXCHG_I32_8 {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} (h : Sz.mk_ok 8)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I32 (Sz.mk 8 h)) :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 1 bs_1 ao →
      Spec.Tplaininstr_ I (["i32.atomic.rmw8.cmpxchg_u"] ++ bs ++ bs_1) (Instr.ATOMIC_CMPXCHG NumType.I32 (some (StoreOp.Inn.mk (Sz.mk 8 h) h_1)) x ao)
  | ATOMIC_CMPXCHG_I32_16 {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} (h : Sz.mk_ok 16)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I32 (Sz.mk 16 h)) :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 2 bs_1 ao →
      Spec.Tplaininstr_ I (["i32.atomic.rmw16.cmpxchg_u"] ++ bs ++ bs_1) (Instr.ATOMIC_CMPXCHG NumType.I32 (some (StoreOp.Inn.mk (Sz.mk 16 h) h_1)) x ao)
  | ATOMIC_CMPXCHG_I64_8 {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} (h : Sz.mk_ok 8)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I64 (Sz.mk 8 h)) :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 1 bs_1 ao →
      Spec.Tplaininstr_ I (["i64.atomic.rmw8.cmpxchg_u"] ++ bs ++ bs_1) (Instr.ATOMIC_CMPXCHG NumType.I64 (some (StoreOp.Inn.mk (Sz.mk 8 h) h_1)) x ao)
  | ATOMIC_CMPXCHG_I64_16 {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} (h : Sz.mk_ok 16)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I64 (Sz.mk 16 h)) :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 2 bs_1 ao →
      Spec.Tplaininstr_ I (["i64.atomic.rmw16.cmpxchg_u"] ++ bs ++ bs_1) (Instr.ATOMIC_CMPXCHG NumType.I64 (some (StoreOp.Inn.mk (Sz.mk 16 h) h_1)) x ao)
  | ATOMIC_CMPXCHG_I64_32 {I : IdCtxt} {x : Idx} {ao : MemArg} {bs bs_1 : List String} (h : Sz.mk_ok 32)
      (h_1 : StoreOp.Inn.mk_ok AddrType.I64 (Sz.mk 32 h)) :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemarg_ 4 bs_1 ao →
      Spec.Tplaininstr_ I (["i64.atomic.rmw32.cmpxchg_u"] ++ bs ++ bs_1) (Instr.ATOMIC_CMPXCHG NumType.I64 (some (StoreOp.Inn.mk (Sz.mk 32 h) h_1)) x ao)
  | DATA_DROP {I : IdCtxt} {x : Idx} {bs : List String} :
      Spec.Tdataidx_ I bs x →
      Spec.Tplaininstr_ I (["data.drop"] ++ bs) (Instr.DATA_DROP x)
  | REF_NULL {I : IdCtxt} {ht : HeapType} {bs : List String} :
      Spec.Theaptype_ I bs ht →
      Spec.Tplaininstr_ I (["ref.null"] ++ bs) (Instr.REF_NULL ht)
  | REF_FUNC {I : IdCtxt} {x : Idx} {bs : List String} :
      Spec.Tfuncidx_ I bs x →
      Spec.Tplaininstr_ I (["ref.func"] ++ bs) (Instr.REF_FUNC x)
  | REF_IS_NULL {I : IdCtxt} :
      Spec.Tplaininstr_ I ["ref.is_null"] Instr.REF_IS_NULL
  | REF_AS_NON_NULL {I : IdCtxt} :
      Spec.Tplaininstr_ I ["ref.as_non_null"] Instr.REF_AS_NON_NULL
  | REF_EQ {I : IdCtxt} :
      Spec.Tplaininstr_ I ["ref.eq"] Instr.REF_EQ
  | REF_TEST {I : IdCtxt} {rt : RefType} {bs : List String} :
      Spec.Treftype_ I bs rt →
      Spec.Tplaininstr_ I (["ref.test"] ++ bs) (Instr.REF_TEST rt)
  | REF_CAST {I : IdCtxt} {rt : RefType} {bs : List String} :
      Spec.Treftype_ I bs rt →
      Spec.Tplaininstr_ I (["ref.cast"] ++ bs) (Instr.REF_CAST rt)
  | REF_I31 {I : IdCtxt} :
      Spec.Tplaininstr_ I ["ref.i31"] Instr.REF_I31
  | I31_GET_S {I : IdCtxt} :
      Spec.Tplaininstr_ I ["i31.get_s"] (Instr.I31_GET Sx.S)
  | I31_GET_U {I : IdCtxt} :
      Spec.Tplaininstr_ I ["i31.get_u"] (Instr.I31_GET Sx.U)
  | STRUCT_NEW {I : IdCtxt} {x : Idx} {bs : List String} :
      Spec.Ttypeidx_ I bs x →
      Spec.Tplaininstr_ I (["struct.new"] ++ bs) (Instr.STRUCT_NEW x)
  | STRUCT_NEW_DEFAULT {I : IdCtxt} {x : Idx} {bs : List String} :
      Spec.Ttypeidx_ I bs x →
      Spec.Tplaininstr_ I (["struct.new_default"] ++ bs) (Instr.STRUCT_NEW_DEFAULT x)
  | STRUCT_GET {I : IdCtxt} {x : Idx} {i : FieldIdx} {bs bs_1 : List String} :
      Spec.Ttypeidx_ I bs x →
      Spec.Tfieldidx__ I x bs_1 i →
      Spec.Tplaininstr_ I (["struct.get"] ++ bs ++ bs_1) (Instr.STRUCT_GET none x i)
  | STRUCT_GET_S {I : IdCtxt} {x : Idx} {i : FieldIdx} {bs bs_1 : List String} :
      Spec.Ttypeidx_ I bs x →
      Spec.Tfieldidx__ I x bs_1 i →
      Spec.Tplaininstr_ I (["struct.get_s"] ++ bs ++ bs_1) (Instr.STRUCT_GET (some Sx.S) x i)
  | STRUCT_GET_U {I : IdCtxt} {x : Idx} {i : FieldIdx} {bs bs_1 : List String} :
      Spec.Ttypeidx_ I bs x →
      Spec.Tfieldidx__ I x bs_1 i →
      Spec.Tplaininstr_ I (["struct.get_u"] ++ bs ++ bs_1) (Instr.STRUCT_GET (some Sx.U) x i)
  | STRUCT_SET {I : IdCtxt} {x : Idx} {i : FieldIdx} {bs bs_1 : List String} :
      Spec.Ttypeidx_ I bs x →
      Spec.Tfieldidx__ I x bs_1 i →
      Spec.Tplaininstr_ I (["struct.set"] ++ bs ++ bs_1) (Instr.STRUCT_SET x i)
  | ARRAY_NEW {I : IdCtxt} {x : Idx} {bs : List String} :
      Spec.Ttypeidx_ I bs x →
      Spec.Tplaininstr_ I (["array.new"] ++ bs) (Instr.ARRAY_NEW x)
  | ARRAY_NEW_DEFAULT {I : IdCtxt} {x : Idx} {bs : List String} :
      Spec.Ttypeidx_ I bs x →
      Spec.Tplaininstr_ I (["array.new_default"] ++ bs) (Instr.ARRAY_NEW_DEFAULT x)
  | ARRAY_NEW_FIXED {I : IdCtxt} {x : Idx} {n : uN 32} {bs bs_1 : List String} :
      Spec.Ttypeidx_ I bs x →
      Lexeme Spec.Tu32 bs_1 n →
      Spec.Tplaininstr_ I (["array.new_fixed"] ++ bs ++ bs_1) (Instr.ARRAY_NEW_FIXED x n)
  | ARRAY_NEW_DATA {I : IdCtxt} {x y : Idx} {bs bs_1 : List String} :
      Spec.Ttypeidx_ I bs x →
      Spec.Tdataidx_ I bs_1 y →
      Spec.Tplaininstr_ I (["array.new_data"] ++ bs ++ bs_1) (Instr.ARRAY_NEW_DATA x y)
  | ARRAY_NEW_ELEM {I : IdCtxt} {x y : Idx} {bs bs_1 : List String} :
      Spec.Ttypeidx_ I bs x →
      Spec.Telemidx_ I bs_1 y →
      Spec.Tplaininstr_ I (["array.new_elem"] ++ bs ++ bs_1) (Instr.ARRAY_NEW_ELEM x y)
  | ARRAY_GET {I : IdCtxt} {x : Idx} {bs : List String} :
      Spec.Ttypeidx_ I bs x →
      Spec.Tplaininstr_ I (["array.get"] ++ bs) (Instr.ARRAY_GET none x)
  | ARRAY_GET_S {I : IdCtxt} {x : Idx} {bs : List String} :
      Spec.Ttypeidx_ I bs x →
      Spec.Tplaininstr_ I (["array.get_s"] ++ bs) (Instr.ARRAY_GET (some Sx.S) x)
  | ARRAY_GET_U {I : IdCtxt} {x : Idx} {bs : List String} :
      Spec.Ttypeidx_ I bs x →
      Spec.Tplaininstr_ I (["array.get_u"] ++ bs) (Instr.ARRAY_GET (some Sx.U) x)
  | ARRAY_SET {I : IdCtxt} {x : Idx} {bs : List String} :
      Spec.Ttypeidx_ I bs x →
      Spec.Tplaininstr_ I (["array.set"] ++ bs) (Instr.ARRAY_SET x)
  | ARRAY_LEN {I : IdCtxt} :
      Spec.Tplaininstr_ I ["array.len"] Instr.ARRAY_LEN
  | ARRAY_FILL {I : IdCtxt} {x : Idx} {bs : List String} :
      Spec.Ttypeidx_ I bs x →
      Spec.Tplaininstr_ I (["array.fill"] ++ bs) (Instr.ARRAY_FILL x)
  | ARRAY_COPY {I : IdCtxt} {x_1 x_2 : Idx} {bs bs_1 : List String} :
      Spec.Ttypeidx_ I bs x_1 →
      Spec.Ttypeidx_ I bs_1 x_2 →
      Spec.Tplaininstr_ I (["array.copy"] ++ bs ++ bs_1) (Instr.ARRAY_COPY x_1 x_2)
  | ARRAY_INIT_DATA {I : IdCtxt} {x y : Idx} {bs bs_1 : List String} :
      Spec.Ttypeidx_ I bs x →
      Spec.Tdataidx_ I bs_1 y →
      Spec.Tplaininstr_ I (["array.init_data"] ++ bs ++ bs_1) (Instr.ARRAY_INIT_DATA x y)
  | ARRAY_INIT_ELEM {I : IdCtxt} {x y : Idx} {bs bs_1 : List String} :
      Spec.Ttypeidx_ I bs x →
      Spec.Telemidx_ I bs_1 y →
      Spec.Tplaininstr_ I (["array.init_elem"] ++ bs ++ bs_1) (Instr.ARRAY_INIT_ELEM x y)
  | ANY_CONVERT_EXTERN {I : IdCtxt} :
      Spec.Tplaininstr_ I ["any.convert_extern"] Instr.ANY_CONVERT_EXTERN
  | EXTERN_CONVERT_ANY {I : IdCtxt} :
      Spec.Tplaininstr_ I ["extern.convert_any"] Instr.EXTERN_CONVERT_ANY
  | CONST_I32 {I : IdCtxt} {c : U32} {bs : List String} :
      Lexeme Spec.Ti32 bs c →
      Spec.Tplaininstr_ I (["i32.const"] ++ bs) (Instr.CONST NumType.I32 c)
  | CONST_I64 {I : IdCtxt} {c : U64} {bs : List String} :
      Lexeme Spec.Ti64 bs c →
      Spec.Tplaininstr_ I (["i64.const"] ++ bs) (Instr.CONST NumType.I64 c)
  | CONST_F32 {I : IdCtxt} {c : F32} {bs : List String} :
      Lexeme Spec.Tf32 bs c →
      Spec.Tplaininstr_ I (["f32.const"] ++ bs) (Instr.CONST NumType.F32 c)
  | CONST_F64 {I : IdCtxt} {c : F64} {bs : List String} :
      Lexeme Spec.Tf64 bs c →
      Spec.Tplaininstr_ I (["f64.const"] ++ bs) (Instr.CONST NumType.F64 c)
  | TESTOP_I32_EQZ {I : IdCtxt} :
      Spec.Tplaininstr_ I ["i32.eqz"] (Instr.TESTOP NumType.I32 TestOp.Inn.EQZ)
  | TESTOP_I64_EQZ {I : IdCtxt} :
      Spec.Tplaininstr_ I ["i64.eqz"] (Instr.TESTOP NumType.I64 TestOp.Inn.EQZ)
  | RELOP_I32_EQ {I : IdCtxt} :
      Spec.Tplaininstr_ I ["i32.eq"] (Instr.RELOP NumType.I32 RelOp.Inn.EQ)
  | RELOP_I32_NE {I : IdCtxt} :
      Spec.Tplaininstr_ I ["i32.ne"] (Instr.RELOP NumType.I32 RelOp.Inn.NE)
  | RELOP_I32_LT_S {I : IdCtxt} :
      Spec.Tplaininstr_ I ["i32.lt_s"] (Instr.RELOP NumType.I32 (RelOp.Inn.LT Sx.S))
  | RELOP_I32_LT_U {I : IdCtxt} :
      Spec.Tplaininstr_ I ["i32.lt_u"] (Instr.RELOP NumType.I32 (RelOp.Inn.LT Sx.U))
  | RELOP_I32_GT_S {I : IdCtxt} :
      Spec.Tplaininstr_ I ["i32.gt_s"] (Instr.RELOP NumType.I32 (RelOp.Inn.GT Sx.S))
  | RELOP_I32_GT_U {I : IdCtxt} :
      Spec.Tplaininstr_ I ["i32.gt_u"] (Instr.RELOP NumType.I32 (RelOp.Inn.GT Sx.U))
  | RELOP_I32_LE_S {I : IdCtxt} :
      Spec.Tplaininstr_ I ["i32.le_s"] (Instr.RELOP NumType.I32 (RelOp.Inn.LE Sx.S))
  | RELOP_I32_LE_U {I : IdCtxt} :
      Spec.Tplaininstr_ I ["i32.le_u"] (Instr.RELOP NumType.I32 (RelOp.Inn.LE Sx.U))
  | RELOP_I32_GE_S {I : IdCtxt} :
      Spec.Tplaininstr_ I ["i32.ge_s"] (Instr.RELOP NumType.I32 (RelOp.Inn.GE Sx.S))
  | RELOP_I32_GE_U {I : IdCtxt} :
      Spec.Tplaininstr_ I ["i32.ge_u"] (Instr.RELOP NumType.I32 (RelOp.Inn.GE Sx.U))
  | RELOP_I64_EQ {I : IdCtxt} :
      Spec.Tplaininstr_ I ["i64.eq"] (Instr.RELOP NumType.I64 RelOp.Inn.EQ)
  | RELOP_I64_NE {I : IdCtxt} :
      Spec.Tplaininstr_ I ["i64.ne"] (Instr.RELOP NumType.I64 RelOp.Inn.NE)
  | RELOP_I64_LT_S {I : IdCtxt} :
      Spec.Tplaininstr_ I ["i64.lt_s"] (Instr.RELOP NumType.I64 (RelOp.Inn.LT Sx.S))
  | RELOP_I64_LT_U {I : IdCtxt} :
      Spec.Tplaininstr_ I ["i64.lt_u"] (Instr.RELOP NumType.I64 (RelOp.Inn.LT Sx.U))
  | RELOP_I64_GT_S {I : IdCtxt} :
      Spec.Tplaininstr_ I ["i64.gt_s"] (Instr.RELOP NumType.I64 (RelOp.Inn.GT Sx.S))
  | RELOP_I64_GT_U {I : IdCtxt} :
      Spec.Tplaininstr_ I ["i64.gt_u"] (Instr.RELOP NumType.I64 (RelOp.Inn.GT Sx.U))
  | RELOP_I64_LE_S {I : IdCtxt} :
      Spec.Tplaininstr_ I ["i64.le_s"] (Instr.RELOP NumType.I64 (RelOp.Inn.LE Sx.S))
  | RELOP_I64_LE_U {I : IdCtxt} :
      Spec.Tplaininstr_ I ["i64.le_u"] (Instr.RELOP NumType.I64 (RelOp.Inn.LE Sx.U))
  | RELOP_I64_GE_S {I : IdCtxt} :
      Spec.Tplaininstr_ I ["i64.ge_s"] (Instr.RELOP NumType.I64 (RelOp.Inn.GE Sx.S))
  | RELOP_I64_GE_U {I : IdCtxt} :
      Spec.Tplaininstr_ I ["i64.ge_u"] (Instr.RELOP NumType.I64 (RelOp.Inn.GE Sx.U))
  | RELOP_F32_EQ {I : IdCtxt} :
      Spec.Tplaininstr_ I ["f32.eq"] (Instr.RELOP NumType.F32 RelOp.Fnn.EQ)
  | RELOP_F32_NE {I : IdCtxt} :
      Spec.Tplaininstr_ I ["f32.ne"] (Instr.RELOP NumType.F32 RelOp.Fnn.NE)
  | RELOP_F32_LT {I : IdCtxt} :
      Spec.Tplaininstr_ I ["f32.lt"] (Instr.RELOP NumType.F32 RelOp.Fnn.LT)
  | RELOP_F32_GT {I : IdCtxt} :
      Spec.Tplaininstr_ I ["f32.gt"] (Instr.RELOP NumType.F32 RelOp.Fnn.GT)
  | RELOP_F32_LE {I : IdCtxt} :
      Spec.Tplaininstr_ I ["f32.le"] (Instr.RELOP NumType.F32 RelOp.Fnn.LE)
  | RELOP_F32_GE {I : IdCtxt} :
      Spec.Tplaininstr_ I ["f32.ge"] (Instr.RELOP NumType.F32 RelOp.Fnn.GE)
  | RELOP_F64_EQ {I : IdCtxt} :
      Spec.Tplaininstr_ I ["f64.eq"] (Instr.RELOP NumType.F64 RelOp.Fnn.EQ)
  | RELOP_F64_NE {I : IdCtxt} :
      Spec.Tplaininstr_ I ["f64.ne"] (Instr.RELOP NumType.F64 RelOp.Fnn.NE)
  | RELOP_F64_LT {I : IdCtxt} :
      Spec.Tplaininstr_ I ["f64.lt"] (Instr.RELOP NumType.F64 RelOp.Fnn.LT)
  | RELOP_F64_GT {I : IdCtxt} :
      Spec.Tplaininstr_ I ["f64.gt"] (Instr.RELOP NumType.F64 RelOp.Fnn.GT)
  | RELOP_F64_LE {I : IdCtxt} :
      Spec.Tplaininstr_ I ["f64.le"] (Instr.RELOP NumType.F64 RelOp.Fnn.LE)
  | RELOP_F64_GE {I : IdCtxt} :
      Spec.Tplaininstr_ I ["f64.ge"] (Instr.RELOP NumType.F64 RelOp.Fnn.GE)
  | UNOP_I32_CLZ {I : IdCtxt} :
      Spec.Tplaininstr_ I ["i32.clz"] (Instr.UNOP NumType.I32 UnOp.Inn.CLZ)
  | UNOP_I32_CTZ {I : IdCtxt} :
      Spec.Tplaininstr_ I ["i32.ctz"] (Instr.UNOP NumType.I32 UnOp.Inn.CTZ)
  | UNOP_I32_POPCNT {I : IdCtxt} :
      Spec.Tplaininstr_ I ["i32.popcnt"] (Instr.UNOP NumType.I32 UnOp.Inn.POPCNT)
  | UNOP_I32_EXTEND_8 {I : IdCtxt} (h : Sz.mk_ok 8) (h_1 : UnOp.Inn.EXTEND_ok AddrType.I32 (Sz.mk 8 h)) :
      Spec.Tplaininstr_ I ["i32.extend8_s"] (Instr.UNOP NumType.I32 (UnOp.Inn.EXTEND (Sz.mk 8 h) h_1))
  | UNOP_I32_EXTEND_16 {I : IdCtxt} (h : Sz.mk_ok 16) (h_1 : UnOp.Inn.EXTEND_ok AddrType.I32 (Sz.mk 16 h)) :
      Spec.Tplaininstr_ I ["i32.extend16_s"] (Instr.UNOP NumType.I32 (UnOp.Inn.EXTEND (Sz.mk 16 h) h_1))
  | UNOP_I64_CLZ {I : IdCtxt} :
      Spec.Tplaininstr_ I ["i64.clz"] (Instr.UNOP NumType.I64 UnOp.Inn.CLZ)
  | UNOP_I64_CTZ {I : IdCtxt} :
      Spec.Tplaininstr_ I ["i64.ctz"] (Instr.UNOP NumType.I64 UnOp.Inn.CTZ)
  | UNOP_I64_POPCNT {I : IdCtxt} :
      Spec.Tplaininstr_ I ["i64.popcnt"] (Instr.UNOP NumType.I64 UnOp.Inn.POPCNT)
  | UNOP_I64_EXTEND_8 {I : IdCtxt} (h : Sz.mk_ok 8) (h_1 : UnOp.Inn.EXTEND_ok AddrType.I64 (Sz.mk 8 h)) :
      Spec.Tplaininstr_ I ["i64.extend8_s"] (Instr.UNOP NumType.I64 (UnOp.Inn.EXTEND (Sz.mk 8 h) h_1))
  | UNOP_I64_EXTEND_16 {I : IdCtxt} (h : Sz.mk_ok 16) (h_1 : UnOp.Inn.EXTEND_ok AddrType.I64 (Sz.mk 16 h)) :
      Spec.Tplaininstr_ I ["i64.extend16_s"] (Instr.UNOP NumType.I64 (UnOp.Inn.EXTEND (Sz.mk 16 h) h_1))
  | UNOP_I64_EXTEND_32 {I : IdCtxt} (h : Sz.mk_ok 32) (h_1 : UnOp.Inn.EXTEND_ok AddrType.I64 (Sz.mk 32 h)) :
      Spec.Tplaininstr_ I ["i64.extend32_s"] (Instr.UNOP NumType.I64 (UnOp.Inn.EXTEND (Sz.mk 32 h) h_1))
  | UNOP_F32_ABS {I : IdCtxt} :
      Spec.Tplaininstr_ I ["f32.abs"] (Instr.UNOP NumType.F32 UnOp.Fnn.ABS)
  | UNOP_F32_NEG {I : IdCtxt} :
      Spec.Tplaininstr_ I ["f32.neg"] (Instr.UNOP NumType.F32 UnOp.Fnn.NEG)
  | UNOP_F32_SQRT {I : IdCtxt} :
      Spec.Tplaininstr_ I ["f32.sqrt"] (Instr.UNOP NumType.F32 UnOp.Fnn.SQRT)
  | UNOP_F32_CEIL {I : IdCtxt} :
      Spec.Tplaininstr_ I ["f32.ceil"] (Instr.UNOP NumType.F32 UnOp.Fnn.CEIL)
  | UNOP_F32_FLOOR {I : IdCtxt} :
      Spec.Tplaininstr_ I ["f32.floor"] (Instr.UNOP NumType.F32 UnOp.Fnn.FLOOR)
  | UNOP_F32_TRUNC {I : IdCtxt} :
      Spec.Tplaininstr_ I ["f32.trunc"] (Instr.UNOP NumType.F32 UnOp.Fnn.TRUNC)
  | UNOP_F32_NEAREST {I : IdCtxt} :
      Spec.Tplaininstr_ I ["f32.nearest"] (Instr.UNOP NumType.F32 UnOp.Fnn.NEAREST)
  | UNOP_F64_ABS {I : IdCtxt} :
      Spec.Tplaininstr_ I ["f64.abs"] (Instr.UNOP NumType.F64 UnOp.Fnn.ABS)
  | UNOP_F64_NEG {I : IdCtxt} :
      Spec.Tplaininstr_ I ["f64.neg"] (Instr.UNOP NumType.F64 UnOp.Fnn.NEG)
  | UNOP_F64_SQRT {I : IdCtxt} :
      Spec.Tplaininstr_ I ["f64.sqrt"] (Instr.UNOP NumType.F64 UnOp.Fnn.SQRT)
  | UNOP_F64_CEIL {I : IdCtxt} :
      Spec.Tplaininstr_ I ["f64.ceil"] (Instr.UNOP NumType.F64 UnOp.Fnn.CEIL)
  | UNOP_F64_FLOOR {I : IdCtxt} :
      Spec.Tplaininstr_ I ["f64.floor"] (Instr.UNOP NumType.F64 UnOp.Fnn.FLOOR)
  | UNOP_F64_TRUNC {I : IdCtxt} :
      Spec.Tplaininstr_ I ["f64.trunc"] (Instr.UNOP NumType.F64 UnOp.Fnn.TRUNC)
  | UNOP_F64_NEAREST {I : IdCtxt} :
      Spec.Tplaininstr_ I ["f64.nearest"] (Instr.UNOP NumType.F64 UnOp.Fnn.NEAREST)
  | BINOP_I32_ADD {I : IdCtxt} :
      Spec.Tplaininstr_ I ["i32.add"] (Instr.BINOP NumType.I32 BinOp.Inn.ADD)
  | BINOP_I32_SUB {I : IdCtxt} :
      Spec.Tplaininstr_ I ["i32.sub"] (Instr.BINOP NumType.I32 BinOp.Inn.SUB)
  | BINOP_I32_MUL {I : IdCtxt} :
      Spec.Tplaininstr_ I ["i32.mul"] (Instr.BINOP NumType.I32 BinOp.Inn.MUL)
  | BINOP_I32_DIV_S {I : IdCtxt} :
      Spec.Tplaininstr_ I ["i32.div_s"] (Instr.BINOP NumType.I32 (BinOp.Inn.DIV Sx.S))
  | BINOP_I32_DIV_U {I : IdCtxt} :
      Spec.Tplaininstr_ I ["i32.div_u"] (Instr.BINOP NumType.I32 (BinOp.Inn.DIV Sx.U))
  | BINOP_I32_REM_S {I : IdCtxt} :
      Spec.Tplaininstr_ I ["i32.rem_s"] (Instr.BINOP NumType.I32 (BinOp.Inn.REM Sx.S))
  | BINOP_I32_REM_U {I : IdCtxt} :
      Spec.Tplaininstr_ I ["i32.rem_u"] (Instr.BINOP NumType.I32 (BinOp.Inn.REM Sx.U))
  | BINOP_I32_AND {I : IdCtxt} :
      Spec.Tplaininstr_ I ["i32.and"] (Instr.BINOP NumType.I32 BinOp.Inn.AND)
  | BINOP_I32_OR {I : IdCtxt} :
      Spec.Tplaininstr_ I ["i32.or"] (Instr.BINOP NumType.I32 BinOp.Inn.OR)
  | BINOP_I32_XOR {I : IdCtxt} :
      Spec.Tplaininstr_ I ["i32.xor"] (Instr.BINOP NumType.I32 BinOp.Inn.XOR)
  | BINOP_I32_SHL {I : IdCtxt} :
      Spec.Tplaininstr_ I ["i32.shl"] (Instr.BINOP NumType.I32 BinOp.Inn.SHL)
  | BINOP_I32_SHR_S {I : IdCtxt} :
      Spec.Tplaininstr_ I ["i32.shr_s"] (Instr.BINOP NumType.I32 (BinOp.Inn.SHR Sx.S))
  | BINOP_I32_SHR_U {I : IdCtxt} :
      Spec.Tplaininstr_ I ["i32.shr_u"] (Instr.BINOP NumType.I32 (BinOp.Inn.SHR Sx.U))
  | BINOP_I32_ROTL {I : IdCtxt} :
      Spec.Tplaininstr_ I ["i32.rotl"] (Instr.BINOP NumType.I32 BinOp.Inn.ROTL)
  | BINOP_I32_ROTR {I : IdCtxt} :
      Spec.Tplaininstr_ I ["i32.rotr"] (Instr.BINOP NumType.I32 BinOp.Inn.ROTR)
  | BINOP_I64_ADD {I : IdCtxt} :
      Spec.Tplaininstr_ I ["i64.add"] (Instr.BINOP NumType.I64 BinOp.Inn.ADD)
  | BINOP_I64_SUB {I : IdCtxt} :
      Spec.Tplaininstr_ I ["i64.sub"] (Instr.BINOP NumType.I64 BinOp.Inn.SUB)
  | BINOP_I64_MUL {I : IdCtxt} :
      Spec.Tplaininstr_ I ["i64.mul"] (Instr.BINOP NumType.I64 BinOp.Inn.MUL)
  | BINOP_I64_DIV_S {I : IdCtxt} :
      Spec.Tplaininstr_ I ["i64.div_s"] (Instr.BINOP NumType.I64 (BinOp.Inn.DIV Sx.S))
  | BINOP_I64_DIV_U {I : IdCtxt} :
      Spec.Tplaininstr_ I ["i64.div_u"] (Instr.BINOP NumType.I64 (BinOp.Inn.DIV Sx.U))
  | BINOP_I64_REM_S {I : IdCtxt} :
      Spec.Tplaininstr_ I ["i64.rem_s"] (Instr.BINOP NumType.I64 (BinOp.Inn.REM Sx.S))
  | BINOP_I64_REM_U {I : IdCtxt} :
      Spec.Tplaininstr_ I ["i64.rem_u"] (Instr.BINOP NumType.I64 (BinOp.Inn.REM Sx.U))
  | BINOP_I64_AND {I : IdCtxt} :
      Spec.Tplaininstr_ I ["i64.and"] (Instr.BINOP NumType.I64 BinOp.Inn.AND)
  | BINOP_I64_OR {I : IdCtxt} :
      Spec.Tplaininstr_ I ["i64.or"] (Instr.BINOP NumType.I64 BinOp.Inn.OR)
  | BINOP_I64_XOR {I : IdCtxt} :
      Spec.Tplaininstr_ I ["i64.xor"] (Instr.BINOP NumType.I64 BinOp.Inn.XOR)
  | BINOP_I64_SHL {I : IdCtxt} :
      Spec.Tplaininstr_ I ["i64.shl"] (Instr.BINOP NumType.I64 BinOp.Inn.SHL)
  | BINOP_I64_SHR_S {I : IdCtxt} :
      Spec.Tplaininstr_ I ["i64.shr_s"] (Instr.BINOP NumType.I64 (BinOp.Inn.SHR Sx.S))
  | BINOP_I64_SHR_U {I : IdCtxt} :
      Spec.Tplaininstr_ I ["i64.shr_u"] (Instr.BINOP NumType.I64 (BinOp.Inn.SHR Sx.U))
  | BINOP_I64_ROTL {I : IdCtxt} :
      Spec.Tplaininstr_ I ["i64.rotl"] (Instr.BINOP NumType.I64 BinOp.Inn.ROTL)
  | BINOP_I64_ROTR {I : IdCtxt} :
      Spec.Tplaininstr_ I ["i64.rotr"] (Instr.BINOP NumType.I64 BinOp.Inn.ROTR)
  | WIDEOP_I64_ADD128 {I : IdCtxt} (h : Wideop_.Inn.ADD128_ok AddrType.I64) :
      Spec.Tplaininstr_ I ["i64.add128"] (Instr.WIDEOP NumType.I64 (Wideop_.Inn.ADD128 h))
  | WIDEOP_I64_SUB128 {I : IdCtxt} (h : Wideop_.Inn.SUB128_ok AddrType.I64) :
      Spec.Tplaininstr_ I ["i64.sub128"] (Instr.WIDEOP NumType.I64 (Wideop_.Inn.SUB128 h))
  | EXTWIDEOP_I64_MUL_WIDE_S {I : IdCtxt} (h : ExtWideop_.Inn.MUL_WIDE_ok AddrType.I64 Sx.S) :
      Spec.Tplaininstr_ I ["i64.mul_wide_s"] (Instr.EXTWIDEOP NumType.I64 (ExtWideop_.Inn.MUL_WIDE Sx.S h))
  | EXTWIDEOP_I64_MUL_WIDE_U {I : IdCtxt} (h : ExtWideop_.Inn.MUL_WIDE_ok AddrType.I64 Sx.U) :
      Spec.Tplaininstr_ I ["i64.mul_wide_u"] (Instr.EXTWIDEOP NumType.I64 (ExtWideop_.Inn.MUL_WIDE Sx.U h))
  | BINOP_F32_ADD {I : IdCtxt} :
      Spec.Tplaininstr_ I ["f32.add"] (Instr.BINOP NumType.F32 BinOp.Fnn.ADD)
  | BINOP_F32_SUB {I : IdCtxt} :
      Spec.Tplaininstr_ I ["f32.sub"] (Instr.BINOP NumType.F32 BinOp.Fnn.SUB)
  | BINOP_F32_MUL {I : IdCtxt} :
      Spec.Tplaininstr_ I ["f32.mul"] (Instr.BINOP NumType.F32 BinOp.Fnn.MUL)
  | BINOP_F32_DIV {I : IdCtxt} :
      Spec.Tplaininstr_ I ["f32.div"] (Instr.BINOP NumType.F32 BinOp.Fnn.DIV)
  | BINOP_F32_MIN {I : IdCtxt} :
      Spec.Tplaininstr_ I ["f32.min"] (Instr.BINOP NumType.F32 BinOp.Fnn.MIN)
  | BINOP_F32_MAX {I : IdCtxt} :
      Spec.Tplaininstr_ I ["f32.max"] (Instr.BINOP NumType.F32 BinOp.Fnn.MAX)
  | BINOP_F32_COPYSIGN {I : IdCtxt} :
      Spec.Tplaininstr_ I ["f32.copysign"] (Instr.BINOP NumType.F32 BinOp.Fnn.COPYSIGN)
  | BINOP_F64_ADD {I : IdCtxt} :
      Spec.Tplaininstr_ I ["f64.add"] (Instr.BINOP NumType.F64 BinOp.Fnn.ADD)
  | BINOP_F64_SUB {I : IdCtxt} :
      Spec.Tplaininstr_ I ["f64.sub"] (Instr.BINOP NumType.F64 BinOp.Fnn.SUB)
  | BINOP_F64_MUL {I : IdCtxt} :
      Spec.Tplaininstr_ I ["f64.mul"] (Instr.BINOP NumType.F64 BinOp.Fnn.MUL)
  | BINOP_F64_DIV {I : IdCtxt} :
      Spec.Tplaininstr_ I ["f64.div"] (Instr.BINOP NumType.F64 BinOp.Fnn.DIV)
  | BINOP_F64_MIN {I : IdCtxt} :
      Spec.Tplaininstr_ I ["f64.min"] (Instr.BINOP NumType.F64 BinOp.Fnn.MIN)
  | BINOP_F64_MAX {I : IdCtxt} :
      Spec.Tplaininstr_ I ["f64.max"] (Instr.BINOP NumType.F64 BinOp.Fnn.MAX)
  | BINOP_F64_COPYSIGN {I : IdCtxt} :
      Spec.Tplaininstr_ I ["f64.copysign"] (Instr.BINOP NumType.F64 BinOp.Fnn.COPYSIGN)
  | CVTOP_I32_I64_WRAP {I : IdCtxt} (h : CvtOp.Inn_Inn.WRAP_ok AddrType.I64 AddrType.I32) :
      Spec.Tplaininstr_ I ["i32.wrap_i64"] (Instr.CVTOP NumType.I32 NumType.I64 (CvtOp.Inn_Inn.WRAP h))
  | CVTOP_I32_F32_TRUNC_S {I : IdCtxt} :
      Spec.Tplaininstr_ I ["i32.trunc_f32_s"] (Instr.CVTOP NumType.I32 NumType.F32 (CvtOp.Fnn_Inn.TRUNC Sx.S))
  | CVTOP_I32_F32_TRUNC_U {I : IdCtxt} :
      Spec.Tplaininstr_ I ["i32.trunc_f32_u"] (Instr.CVTOP NumType.I32 NumType.F32 (CvtOp.Fnn_Inn.TRUNC Sx.U))
  | CVTOP_I32_F64_TRUNC_S {I : IdCtxt} :
      Spec.Tplaininstr_ I ["i32.trunc_f64_s"] (Instr.CVTOP NumType.I32 NumType.F64 (CvtOp.Fnn_Inn.TRUNC Sx.S))
  | CVTOP_I32_F64_TRUNC_U {I : IdCtxt} :
      Spec.Tplaininstr_ I ["i32.trunc_f64_u"] (Instr.CVTOP NumType.I32 NumType.F64 (CvtOp.Fnn_Inn.TRUNC Sx.U))
  | CVTOP_I32_F32_TRUNC_SAT_S {I : IdCtxt} :
      Spec.Tplaininstr_ I ["i32.trunc_sat_f32_s"] (Instr.CVTOP NumType.I32 NumType.F32 (CvtOp.Fnn_Inn.TRUNC_SAT Sx.S))
  | CVTOP_I32_F32_TRUNC_SAT_U {I : IdCtxt} :
      Spec.Tplaininstr_ I ["i32.trunc_sat_f32_u"] (Instr.CVTOP NumType.I32 NumType.F32 (CvtOp.Fnn_Inn.TRUNC_SAT Sx.U))
  | CVTOP_I32_F64_TRUNC_SAT_S {I : IdCtxt} :
      Spec.Tplaininstr_ I ["i32.trunc_sat_f64_s"] (Instr.CVTOP NumType.I32 NumType.F64 (CvtOp.Fnn_Inn.TRUNC_SAT Sx.S))
  | CVTOP_I32_F64_TRUNC_SAT_U {I : IdCtxt} :
      Spec.Tplaininstr_ I ["i32.trunc_sat_f64_u"] (Instr.CVTOP NumType.I32 NumType.F64 (CvtOp.Fnn_Inn.TRUNC_SAT Sx.U))
  | CVTOP_I64_I32_EXTEND_S {I : IdCtxt} (h : CvtOp.Inn_Inn.EXTEND_ok AddrType.I32 AddrType.I64 Sx.S) :
      Spec.Tplaininstr_ I ["i64.extend_i32_s"] (Instr.CVTOP NumType.I64 NumType.I32 (CvtOp.Inn_Inn.EXTEND Sx.S h))
  | CVTOP_I64_I32_EXTEND_U {I : IdCtxt} (h : CvtOp.Inn_Inn.EXTEND_ok AddrType.I32 AddrType.I64 Sx.U) :
      Spec.Tplaininstr_ I ["i64.extend_i32_u"] (Instr.CVTOP NumType.I64 NumType.I32 (CvtOp.Inn_Inn.EXTEND Sx.U h))
  | CVTOP_I64_F32_TRUNC_S {I : IdCtxt} :
      Spec.Tplaininstr_ I ["i64.trunc_f32_s"] (Instr.CVTOP NumType.I64 NumType.F32 (CvtOp.Fnn_Inn.TRUNC Sx.S))
  | CVTOP_I64_F32_TRUNC_U {I : IdCtxt} :
      Spec.Tplaininstr_ I ["i64.trunc_f32_u"] (Instr.CVTOP NumType.I64 NumType.F32 (CvtOp.Fnn_Inn.TRUNC Sx.U))
  | CVTOP_I64_F64_TRUNC_S {I : IdCtxt} :
      Spec.Tplaininstr_ I ["i64.trunc_f64_s"] (Instr.CVTOP NumType.I64 NumType.F64 (CvtOp.Fnn_Inn.TRUNC Sx.S))
  | CVTOP_I64_F64_TRUNC_U {I : IdCtxt} :
      Spec.Tplaininstr_ I ["i64.trunc_f64_u"] (Instr.CVTOP NumType.I64 NumType.F64 (CvtOp.Fnn_Inn.TRUNC Sx.U))
  | CVTOP_I64_F32_TRUNC_SAT_S {I : IdCtxt} :
      Spec.Tplaininstr_ I ["i64.trunc_sat_f32_s"] (Instr.CVTOP NumType.I64 NumType.F32 (CvtOp.Fnn_Inn.TRUNC_SAT Sx.S))
  | CVTOP_I64_F32_TRUNC_SAT_U {I : IdCtxt} :
      Spec.Tplaininstr_ I ["i64.trunc_sat_f32_u"] (Instr.CVTOP NumType.I64 NumType.F32 (CvtOp.Fnn_Inn.TRUNC_SAT Sx.U))
  | CVTOP_I64_F64_TRUNC_SAT_S {I : IdCtxt} :
      Spec.Tplaininstr_ I ["i64.trunc_sat_f64_s"] (Instr.CVTOP NumType.I64 NumType.F64 (CvtOp.Fnn_Inn.TRUNC_SAT Sx.S))
  | CVTOP_I64_F64_TRUNC_SAT_U {I : IdCtxt} :
      Spec.Tplaininstr_ I ["i64.trunc_sat_f64_u"] (Instr.CVTOP NumType.I64 NumType.F64 (CvtOp.Fnn_Inn.TRUNC_SAT Sx.U))
  | CVTOP_F32_F64_DEMOTE {I : IdCtxt} (h : CvtOp.Fnn_Fnn.DEMOTE_ok Fnn.F64 Fnn.F32) :
      Spec.Tplaininstr_ I ["f32.demote_f64"] (Instr.CVTOP NumType.F32 NumType.F64 (CvtOp.Fnn_Fnn.DEMOTE h))
  | CVTOP_F32_I32_CONVERT_S {I : IdCtxt} :
      Spec.Tplaininstr_ I ["f32.convert_i32_s"] (Instr.CVTOP NumType.F32 NumType.I32 (CvtOp.Inn_Fnn.CONVERT Sx.S))
  | CVTOP_F32_I32_CONVERT_U {I : IdCtxt} :
      Spec.Tplaininstr_ I ["f32.convert_i32_u"] (Instr.CVTOP NumType.F32 NumType.I32 (CvtOp.Inn_Fnn.CONVERT Sx.U))
  | CVTOP_F32_I64_CONVERT_S {I : IdCtxt} :
      Spec.Tplaininstr_ I ["f32.convert_i64_s"] (Instr.CVTOP NumType.F32 NumType.I64 (CvtOp.Inn_Fnn.CONVERT Sx.S))
  | CVTOP_F32_I64_CONVERT_U {I : IdCtxt} :
      Spec.Tplaininstr_ I ["f32.convert_i64_u"] (Instr.CVTOP NumType.F32 NumType.I64 (CvtOp.Inn_Fnn.CONVERT Sx.U))
  | CVTOP_F64_F32_PROMOTE {I : IdCtxt} (h : CvtOp.Fnn_Fnn.PROMOTE_ok Fnn.F32 Fnn.F64) :
      Spec.Tplaininstr_ I ["f64.promote_f32"] (Instr.CVTOP NumType.F64 NumType.F32 (CvtOp.Fnn_Fnn.PROMOTE h))
  | CVTOP_F64_I32_CONVERT_S {I : IdCtxt} :
      Spec.Tplaininstr_ I ["f64.convert_i32_s"] (Instr.CVTOP NumType.F64 NumType.I32 (CvtOp.Inn_Fnn.CONVERT Sx.S))
  | CVTOP_F64_I32_CONVERT_U {I : IdCtxt} :
      Spec.Tplaininstr_ I ["f64.convert_i32_u"] (Instr.CVTOP NumType.F64 NumType.I32 (CvtOp.Inn_Fnn.CONVERT Sx.U))
  | CVTOP_F64_I64_CONVERT_S {I : IdCtxt} :
      Spec.Tplaininstr_ I ["f64.convert_i64_s"] (Instr.CVTOP NumType.F64 NumType.I64 (CvtOp.Inn_Fnn.CONVERT Sx.S))
  | CVTOP_F64_I64_CONVERT_U {I : IdCtxt} :
      Spec.Tplaininstr_ I ["f64.convert_i64_u"] (Instr.CVTOP NumType.F64 NumType.I64 (CvtOp.Inn_Fnn.CONVERT Sx.U))
  | CVTOP_I32_F32_REINTERPRET {I : IdCtxt} (h : CvtOp.Fnn_Inn.REINTERPRET_ok Fnn.F32 AddrType.I32) :
      Spec.Tplaininstr_ I ["i32.reinterpret_f32"] (Instr.CVTOP NumType.I32 NumType.F32 (CvtOp.Fnn_Inn.REINTERPRET h))
  | CVTOP_I64_F64_REINTERPRET {I : IdCtxt} (h : CvtOp.Fnn_Inn.REINTERPRET_ok Fnn.F64 AddrType.I64) :
      Spec.Tplaininstr_ I ["i64.reinterpret_f64"] (Instr.CVTOP NumType.I64 NumType.F64 (CvtOp.Fnn_Inn.REINTERPRET h))
  | CVTOP_F32_I32_REINTERPRET {I : IdCtxt} (h : CvtOp.Inn_Fnn.REINTERPRET_ok AddrType.I32 Fnn.F32) :
      Spec.Tplaininstr_ I ["f32.reinterpret_i32"] (Instr.CVTOP NumType.F32 NumType.I32 (CvtOp.Inn_Fnn.REINTERPRET h))
  | CVTOP_F64_I64_REINTERPRET {I : IdCtxt} (h : CvtOp.Inn_Fnn.REINTERPRET_ok AddrType.I64 Fnn.F64) :
      Spec.Tplaininstr_ I ["f64.reinterpret_i64"] (Instr.CVTOP NumType.F64 NumType.I64 (CvtOp.Inn_Fnn.REINTERPRET h))
  | VCONST_V128 {I : IdCtxt} {cs : List U8} {bss : List (List String)} {bytess : List (List Byte)} {i : iN 128} :
      cs.length = 16 →
      cs.length = bss.length →
      (∀ u8 bs, (u8, bs) ∈ List.zip cs bss → Lexeme Spec.Ti8 bs u8) →
      (cs.mapM fun c => Spec.ibytes_ 8 c) = some bytess →
      Spec.inv_ibytes_ 128 (Spec.concat_ bytess) = some i →
      Spec.Tplaininstr_ I (["v128.const", "i8x16"] ++ bss.flatten) (Instr.VCONST VecType.V128 i)
  | VCONST_V128_2 {I : IdCtxt} {cs : List U16} {bss : List (List String)} {bytess : List (List Byte)} {i : iN 128} :
      cs.length = 8 →
      cs.length = bss.length →
      (∀ u16 bs, (u16, bs) ∈ List.zip cs bss → Lexeme Spec.Ti16 bs u16) →
      (cs.mapM fun c => Spec.ibytes_ 16 c) = some bytess →
      Spec.inv_ibytes_ 128 (Spec.concat_ bytess) = some i →
      Spec.Tplaininstr_ I (["v128.const", "i16x8"] ++ bss.flatten) (Instr.VCONST VecType.V128 i)
  | VCONST_V128_3 {I : IdCtxt} {cs : List U32} {bss : List (List String)} {bytess : List (List Byte)} {i : iN 128} :
      cs.length = 4 →
      cs.length = bss.length →
      (∀ u32 bs, (u32, bs) ∈ List.zip cs bss → Lexeme Spec.Ti32 bs u32) →
      (cs.mapM fun c => Spec.ibytes_ 32 c) = some bytess →
      Spec.inv_ibytes_ 128 (Spec.concat_ bytess) = some i →
      Spec.Tplaininstr_ I (["v128.const", "i32x4"] ++ bss.flatten) (Instr.VCONST VecType.V128 i)
  | VCONST_V128_4 {I : IdCtxt} {cs : List U64} {bss : List (List String)} {bytess : List (List Byte)} {i : iN 128} :
      cs.length = 2 →
      cs.length = bss.length →
      (∀ u64 bs, (u64, bs) ∈ List.zip cs bss → Lexeme Spec.Ti64 bs u64) →
      (cs.mapM fun c => Spec.ibytes_ 64 c) = some bytess →
      Spec.inv_ibytes_ 128 (Spec.concat_ bytess) = some i →
      Spec.Tplaininstr_ I (["v128.const", "i64x2"] ++ bss.flatten) (Instr.VCONST VecType.V128 i)
  | VCONST_V128_5 {I : IdCtxt} {cs : List F32} {bss : List (List String)} {bytess : List (List Byte)} {i : iN 128} :
      cs.length = 4 →
      cs.length = bss.length →
      (∀ f32 bs, (f32, bs) ∈ List.zip cs bss → Lexeme Spec.Tf32 bs f32) →
      (cs.mapM fun c => Spec.fbytes_ 32 c) = some bytess →
      Spec.inv_ibytes_ 128 (Spec.concat_ bytess) = some i →
      Spec.Tplaininstr_ I (["v128.const", "f32x4"] ++ bss.flatten) (Instr.VCONST VecType.V128 i)
  | VCONST_V128_6 {I : IdCtxt} {cs : List F64} {bss : List (List String)} {bytess : List (List Byte)} {i : iN 128} :
      cs.length = 2 →
      cs.length = bss.length →
      (∀ f64 bs, (f64, bs) ∈ List.zip cs bss → Lexeme Spec.Tf64 bs f64) →
      (cs.mapM fun c => Spec.fbytes_ 64 c) = some bytess →
      Spec.inv_ibytes_ 128 (Spec.concat_ bytess) = some i →
      Spec.Tplaininstr_ I (["v128.const", "f64x2"] ++ bss.flatten) (Instr.VCONST VecType.V128 i)
  | VSHUFFLE_X_I8_16 {I : IdCtxt} {is : List LaneIdx} {bss : List (List String)} (h : Dim.mk_ok 16)
      (h_1 : Shape.X_ok LaneType.I8 (Dim.mk 16 h)) (h_2 : BShape.mk_ok (Shape.X LaneType.I8 (Dim.mk 16 h) h_1))
      (h_3 : Instr.VSHUFFLE_ok (BShape.mk (Shape.X LaneType.I8 (Dim.mk 16 h) h_1) h_2) is) :
      is.length = 16 →
      is.length = bss.length →
      (∀ laneidx bs, (laneidx, bs) ∈ List.zip is bss → Spec.Tlaneidx bs laneidx) →
      Spec.Tplaininstr_ I (["i8x16.shuffle"] ++ bss.flatten) (Instr.VSHUFFLE (BShape.mk (Shape.X LaneType.I8 (Dim.mk 16 h) h_1) h_2) is h_3)
  | VSWIZZLOP_X_I8_16_SWIZZLE {I : IdCtxt} (h : Dim.mk_ok 16) (h_1 : Shape.X_ok LaneType.I8 (Dim.mk 16 h))
      (h_2 : BShape.mk_ok (Shape.X LaneType.I8 (Dim.mk 16 h) h_1)) :
      Spec.Tplaininstr_ I ["i8x16.swizzle"] (Instr.VSWIZZLOP (BShape.mk (Shape.X LaneType.I8 (Dim.mk 16 h) h_1) h_2) VSwizzleOp.Only.SWIZZLE)
  | VSWIZZLOP_X_I8_16_RELAXED_SWIZZLE {I : IdCtxt} (h : Dim.mk_ok 16) (h_1 : Shape.X_ok LaneType.I8 (Dim.mk 16 h))
      (h_2 : BShape.mk_ok (Shape.X LaneType.I8 (Dim.mk 16 h) h_1)) :
      Spec.Tplaininstr_ I ["i8x16.relaxed_swizzle"] (Instr.VSWIZZLOP (BShape.mk (Shape.X LaneType.I8 (Dim.mk 16 h) h_1) h_2) VSwizzleOp.Only.RELAXED_SWIZZLE)
  | VSPLAT_X_I8_16 {I : IdCtxt} (h : Dim.mk_ok 16) (h_1 : Shape.X_ok LaneType.I8 (Dim.mk 16 h)) :
      Spec.Tplaininstr_ I ["i8x16.splat"] (Instr.VSPLAT (Shape.X LaneType.I8 (Dim.mk 16 h) h_1))
  | VSPLAT_X_I16_8 {I : IdCtxt} (h : Dim.mk_ok 8) (h_1 : Shape.X_ok LaneType.I16 (Dim.mk 8 h)) :
      Spec.Tplaininstr_ I ["i16x8.splat"] (Instr.VSPLAT (Shape.X LaneType.I16 (Dim.mk 8 h) h_1))
  | VSPLAT_X_I32_4 {I : IdCtxt} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.I32 (Dim.mk 4 h)) :
      Spec.Tplaininstr_ I ["i32x4.splat"] (Instr.VSPLAT (Shape.X LaneType.I32 (Dim.mk 4 h) h_1))
  | VSPLAT_X_I64_2 {I : IdCtxt} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.I64 (Dim.mk 2 h)) :
      Spec.Tplaininstr_ I ["i64x2.splat"] (Instr.VSPLAT (Shape.X LaneType.I64 (Dim.mk 2 h) h_1))
  | VSPLAT_X_F32_4 {I : IdCtxt} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.F32 (Dim.mk 4 h)) :
      Spec.Tplaininstr_ I ["f32x4.splat"] (Instr.VSPLAT (Shape.X LaneType.F32 (Dim.mk 4 h) h_1))
  | VSPLAT_X_F64_2 {I : IdCtxt} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.F64 (Dim.mk 2 h)) :
      Spec.Tplaininstr_ I ["f64x2.splat"] (Instr.VSPLAT (Shape.X LaneType.F64 (Dim.mk 2 h) h_1))
  | VEXTRACT_LANE_X_I8_16_S {I : IdCtxt} {i : LaneIdx} {bs : List String} (h : Dim.mk_ok 16)
      (h_1 : Shape.X_ok LaneType.I8 (Dim.mk 16 h))
      (h_2 : Instr.VEXTRACT_LANE_ok (Shape.X LaneType.I8 (Dim.mk 16 h) h_1) (some Sx.S) i) :
      Spec.Tlaneidx bs i →
      Spec.Tplaininstr_ I (["i8x16.extract_lane_s"] ++ bs) (Instr.VEXTRACT_LANE (Shape.X LaneType.I8 (Dim.mk 16 h) h_1) (some Sx.S) i h_2)
  | VEXTRACT_LANE_X_I8_16_U {I : IdCtxt} {i : LaneIdx} {bs : List String} (h : Dim.mk_ok 16)
      (h_1 : Shape.X_ok LaneType.I8 (Dim.mk 16 h))
      (h_2 : Instr.VEXTRACT_LANE_ok (Shape.X LaneType.I8 (Dim.mk 16 h) h_1) (some Sx.U) i) :
      Spec.Tlaneidx bs i →
      Spec.Tplaininstr_ I (["i8x16.extract_lane_u"] ++ bs) (Instr.VEXTRACT_LANE (Shape.X LaneType.I8 (Dim.mk 16 h) h_1) (some Sx.U) i h_2)
  | VEXTRACT_LANE_X_I16_8_S {I : IdCtxt} {i : LaneIdx} {bs : List String} (h : Dim.mk_ok 8)
      (h_1 : Shape.X_ok LaneType.I16 (Dim.mk 8 h))
      (h_2 : Instr.VEXTRACT_LANE_ok (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) (some Sx.S) i) :
      Spec.Tlaneidx bs i →
      Spec.Tplaininstr_ I (["i16x8.extract_lane_s"] ++ bs) (Instr.VEXTRACT_LANE (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) (some Sx.S) i h_2)
  | VEXTRACT_LANE_X_I16_8_U {I : IdCtxt} {i : LaneIdx} {bs : List String} (h : Dim.mk_ok 8)
      (h_1 : Shape.X_ok LaneType.I16 (Dim.mk 8 h))
      (h_2 : Instr.VEXTRACT_LANE_ok (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) (some Sx.U) i) :
      Spec.Tlaneidx bs i →
      Spec.Tplaininstr_ I (["i16x8.extract_lane_u"] ++ bs) (Instr.VEXTRACT_LANE (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) (some Sx.U) i h_2)
  | VEXTRACT_LANE_X_I32_4 {I : IdCtxt} {i : LaneIdx} {bs : List String} (h : Dim.mk_ok 4)
      (h_1 : Shape.X_ok LaneType.I32 (Dim.mk 4 h))
      (h_2 : Instr.VEXTRACT_LANE_ok (Shape.X LaneType.I32 (Dim.mk 4 h) h_1) none i) :
      Spec.Tlaneidx bs i →
      Spec.Tplaininstr_ I (["i32x4.extract_lane"] ++ bs) (Instr.VEXTRACT_LANE (Shape.X LaneType.I32 (Dim.mk 4 h) h_1) none i h_2)
  | VEXTRACT_LANE_X_I64_2 {I : IdCtxt} {i : LaneIdx} {bs : List String} (h : Dim.mk_ok 2)
      (h_1 : Shape.X_ok LaneType.I64 (Dim.mk 2 h))
      (h_2 : Instr.VEXTRACT_LANE_ok (Shape.X LaneType.I64 (Dim.mk 2 h) h_1) none i) :
      Spec.Tlaneidx bs i →
      Spec.Tplaininstr_ I (["i64x2.extract_lane"] ++ bs) (Instr.VEXTRACT_LANE (Shape.X LaneType.I64 (Dim.mk 2 h) h_1) none i h_2)
  | VEXTRACT_LANE_X_F32_4 {I : IdCtxt} {i : LaneIdx} {bs : List String} (h : Dim.mk_ok 4)
      (h_1 : Shape.X_ok LaneType.F32 (Dim.mk 4 h))
      (h_2 : Instr.VEXTRACT_LANE_ok (Shape.X LaneType.F32 (Dim.mk 4 h) h_1) none i) :
      Spec.Tlaneidx bs i →
      Spec.Tplaininstr_ I (["f32x4.extract_lane"] ++ bs) (Instr.VEXTRACT_LANE (Shape.X LaneType.F32 (Dim.mk 4 h) h_1) none i h_2)
  | VEXTRACT_LANE_X_F64_2 {I : IdCtxt} {i : LaneIdx} {bs : List String} (h : Dim.mk_ok 2)
      (h_1 : Shape.X_ok LaneType.F64 (Dim.mk 2 h))
      (h_2 : Instr.VEXTRACT_LANE_ok (Shape.X LaneType.F64 (Dim.mk 2 h) h_1) none i) :
      Spec.Tlaneidx bs i →
      Spec.Tplaininstr_ I (["f64x2.extract_lane"] ++ bs) (Instr.VEXTRACT_LANE (Shape.X LaneType.F64 (Dim.mk 2 h) h_1) none i h_2)
  | VREPLACE_LANE_X_I8_16 {I : IdCtxt} {i : LaneIdx} {bs : List String} (h : Dim.mk_ok 16)
      (h_1 : Shape.X_ok LaneType.I8 (Dim.mk 16 h)) :
      Spec.Tlaneidx bs i →
      Spec.Tplaininstr_ I (["i8x16.replace_lane"] ++ bs) (Instr.VREPLACE_LANE (Shape.X LaneType.I8 (Dim.mk 16 h) h_1) i)
  | VREPLACE_LANE_X_I16_8 {I : IdCtxt} {i : LaneIdx} {bs : List String} (h : Dim.mk_ok 8)
      (h_1 : Shape.X_ok LaneType.I16 (Dim.mk 8 h)) :
      Spec.Tlaneidx bs i →
      Spec.Tplaininstr_ I (["i16x8.replace_lane"] ++ bs) (Instr.VREPLACE_LANE (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) i)
  | VREPLACE_LANE_X_I32_4 {I : IdCtxt} {i : LaneIdx} {bs : List String} (h : Dim.mk_ok 4)
      (h_1 : Shape.X_ok LaneType.I32 (Dim.mk 4 h)) :
      Spec.Tlaneidx bs i →
      Spec.Tplaininstr_ I (["i32x4.replace_lane"] ++ bs) (Instr.VREPLACE_LANE (Shape.X LaneType.I32 (Dim.mk 4 h) h_1) i)
  | VREPLACE_LANE_X_I64_2 {I : IdCtxt} {i : LaneIdx} {bs : List String} (h : Dim.mk_ok 2)
      (h_1 : Shape.X_ok LaneType.I64 (Dim.mk 2 h)) :
      Spec.Tlaneidx bs i →
      Spec.Tplaininstr_ I (["i64x2.replace_lane"] ++ bs) (Instr.VREPLACE_LANE (Shape.X LaneType.I64 (Dim.mk 2 h) h_1) i)
  | VREPLACE_LANE_X_F32_4 {I : IdCtxt} {i : LaneIdx} {bs : List String} (h : Dim.mk_ok 4)
      (h_1 : Shape.X_ok LaneType.F32 (Dim.mk 4 h)) :
      Spec.Tlaneidx bs i →
      Spec.Tplaininstr_ I (["f32x4.replace_lane"] ++ bs) (Instr.VREPLACE_LANE (Shape.X LaneType.F32 (Dim.mk 4 h) h_1) i)
  | VREPLACE_LANE_X_F64_2 {I : IdCtxt} {i : LaneIdx} {bs : List String} (h : Dim.mk_ok 2)
      (h_1 : Shape.X_ok LaneType.F64 (Dim.mk 2 h)) :
      Spec.Tlaneidx bs i →
      Spec.Tplaininstr_ I (["f64x2.replace_lane"] ++ bs) (Instr.VREPLACE_LANE (Shape.X LaneType.F64 (Dim.mk 2 h) h_1) i)
  | VVTESTOP_V128_ANY_TRUE {I : IdCtxt} :
      Spec.Tplaininstr_ I ["v128.any_true"] (Instr.VVTESTOP VecType.V128 VVTestOp.ANY_TRUE)
  | VTESTOP_X_I8_16_ALL_TRUE {I : IdCtxt} (h : Dim.mk_ok 16) (h_1 : Shape.X_ok LaneType.I8 (Dim.mk 16 h)) :
      Spec.Tplaininstr_ I ["i8x16.all_true"] (Instr.VTESTOP (Shape.X LaneType.I8 (Dim.mk 16 h) h_1) VTestOp.Jnn.ALL_TRUE)
  | VTESTOP_X_I16_8_ALL_TRUE {I : IdCtxt} (h : Dim.mk_ok 8) (h_1 : Shape.X_ok LaneType.I16 (Dim.mk 8 h)) :
      Spec.Tplaininstr_ I ["i16x8.all_true"] (Instr.VTESTOP (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) VTestOp.Jnn.ALL_TRUE)
  | VTESTOP_X_I32_4_ALL_TRUE {I : IdCtxt} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.I32 (Dim.mk 4 h)) :
      Spec.Tplaininstr_ I ["i32x4.all_true"] (Instr.VTESTOP (Shape.X LaneType.I32 (Dim.mk 4 h) h_1) VTestOp.Jnn.ALL_TRUE)
  | VTESTOP_X_I64_2_ALL_TRUE {I : IdCtxt} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.I64 (Dim.mk 2 h)) :
      Spec.Tplaininstr_ I ["i64x2.all_true"] (Instr.VTESTOP (Shape.X LaneType.I64 (Dim.mk 2 h) h_1) VTestOp.Jnn.ALL_TRUE)
  | VRELOP_X_I8_16_EQ {I : IdCtxt} (h : Dim.mk_ok 16) (h_1 : Shape.X_ok LaneType.I8 (Dim.mk 16 h)) :
      Spec.Tplaininstr_ I ["i8x16.eq"] (Instr.VRELOP (Shape.X LaneType.I8 (Dim.mk 16 h) h_1) VRelOp.Jnn.EQ)
  | VRELOP_X_I8_16_NE {I : IdCtxt} (h : Dim.mk_ok 16) (h_1 : Shape.X_ok LaneType.I8 (Dim.mk 16 h)) :
      Spec.Tplaininstr_ I ["i8x16.ne"] (Instr.VRELOP (Shape.X LaneType.I8 (Dim.mk 16 h) h_1) VRelOp.Jnn.NE)
  | VRELOP_X_I8_16_LT_S {I : IdCtxt} (h : Dim.mk_ok 16) (h_1 : Shape.X_ok LaneType.I8 (Dim.mk 16 h))
      (h_2 : VRelOp.Jnn.LT_ok Jnn.I8 (Dim.mk 16 h) Sx.S) :
      Spec.Tplaininstr_ I ["i8x16.lt_s"] (Instr.VRELOP (Shape.X LaneType.I8 (Dim.mk 16 h) h_1) (VRelOp.Jnn.LT Sx.S h_2))
  | VRELOP_X_I8_16_LT_U {I : IdCtxt} (h : Dim.mk_ok 16) (h_1 : Shape.X_ok LaneType.I8 (Dim.mk 16 h))
      (h_2 : VRelOp.Jnn.LT_ok Jnn.I8 (Dim.mk 16 h) Sx.U) :
      Spec.Tplaininstr_ I ["i8x16.lt_u"] (Instr.VRELOP (Shape.X LaneType.I8 (Dim.mk 16 h) h_1) (VRelOp.Jnn.LT Sx.U h_2))
  | VRELOP_X_I8_16_GT_S {I : IdCtxt} (h : Dim.mk_ok 16) (h_1 : Shape.X_ok LaneType.I8 (Dim.mk 16 h))
      (h_2 : VRelOp.Jnn.GT_ok Jnn.I8 (Dim.mk 16 h) Sx.S) :
      Spec.Tplaininstr_ I ["i8x16.gt_s"] (Instr.VRELOP (Shape.X LaneType.I8 (Dim.mk 16 h) h_1) (VRelOp.Jnn.GT Sx.S h_2))
  | VRELOP_X_I8_16_GT_U {I : IdCtxt} (h : Dim.mk_ok 16) (h_1 : Shape.X_ok LaneType.I8 (Dim.mk 16 h))
      (h_2 : VRelOp.Jnn.GT_ok Jnn.I8 (Dim.mk 16 h) Sx.U) :
      Spec.Tplaininstr_ I ["i8x16.gt_u"] (Instr.VRELOP (Shape.X LaneType.I8 (Dim.mk 16 h) h_1) (VRelOp.Jnn.GT Sx.U h_2))
  | VRELOP_X_I8_16_LE_S {I : IdCtxt} (h : Dim.mk_ok 16) (h_1 : Shape.X_ok LaneType.I8 (Dim.mk 16 h))
      (h_2 : VRelOp.Jnn.LE_ok Jnn.I8 (Dim.mk 16 h) Sx.S) :
      Spec.Tplaininstr_ I ["i8x16.le_s"] (Instr.VRELOP (Shape.X LaneType.I8 (Dim.mk 16 h) h_1) (VRelOp.Jnn.LE Sx.S h_2))
  | VRELOP_X_I8_16_LE_U {I : IdCtxt} (h : Dim.mk_ok 16) (h_1 : Shape.X_ok LaneType.I8 (Dim.mk 16 h))
      (h_2 : VRelOp.Jnn.LE_ok Jnn.I8 (Dim.mk 16 h) Sx.U) :
      Spec.Tplaininstr_ I ["i8x16.le_u"] (Instr.VRELOP (Shape.X LaneType.I8 (Dim.mk 16 h) h_1) (VRelOp.Jnn.LE Sx.U h_2))
  | VRELOP_X_I8_16_GE_S {I : IdCtxt} (h : Dim.mk_ok 16) (h_1 : Shape.X_ok LaneType.I8 (Dim.mk 16 h))
      (h_2 : VRelOp.Jnn.GE_ok Jnn.I8 (Dim.mk 16 h) Sx.S) :
      Spec.Tplaininstr_ I ["i8x16.ge_s"] (Instr.VRELOP (Shape.X LaneType.I8 (Dim.mk 16 h) h_1) (VRelOp.Jnn.GE Sx.S h_2))
  | VRELOP_X_I8_16_GE_U {I : IdCtxt} (h : Dim.mk_ok 16) (h_1 : Shape.X_ok LaneType.I8 (Dim.mk 16 h))
      (h_2 : VRelOp.Jnn.GE_ok Jnn.I8 (Dim.mk 16 h) Sx.U) :
      Spec.Tplaininstr_ I ["i8x16.ge_u"] (Instr.VRELOP (Shape.X LaneType.I8 (Dim.mk 16 h) h_1) (VRelOp.Jnn.GE Sx.U h_2))
  | VRELOP_X_I16_8_EQ {I : IdCtxt} (h : Dim.mk_ok 8) (h_1 : Shape.X_ok LaneType.I16 (Dim.mk 8 h)) :
      Spec.Tplaininstr_ I ["i16x8.eq"] (Instr.VRELOP (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) VRelOp.Jnn.EQ)
  | VRELOP_X_I16_8_NE {I : IdCtxt} (h : Dim.mk_ok 8) (h_1 : Shape.X_ok LaneType.I16 (Dim.mk 8 h)) :
      Spec.Tplaininstr_ I ["i16x8.ne"] (Instr.VRELOP (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) VRelOp.Jnn.NE)
  | VRELOP_X_I16_8_LT_S {I : IdCtxt} (h : Dim.mk_ok 8) (h_1 : Shape.X_ok LaneType.I16 (Dim.mk 8 h))
      (h_2 : VRelOp.Jnn.LT_ok Jnn.I16 (Dim.mk 8 h) Sx.S) :
      Spec.Tplaininstr_ I ["i16x8.lt_s"] (Instr.VRELOP (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) (VRelOp.Jnn.LT Sx.S h_2))
  | VRELOP_X_I16_8_LT_U {I : IdCtxt} (h : Dim.mk_ok 8) (h_1 : Shape.X_ok LaneType.I16 (Dim.mk 8 h))
      (h_2 : VRelOp.Jnn.LT_ok Jnn.I16 (Dim.mk 8 h) Sx.U) :
      Spec.Tplaininstr_ I ["i16x8.lt_u"] (Instr.VRELOP (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) (VRelOp.Jnn.LT Sx.U h_2))
  | VRELOP_X_I16_8_GT_S {I : IdCtxt} (h : Dim.mk_ok 8) (h_1 : Shape.X_ok LaneType.I16 (Dim.mk 8 h))
      (h_2 : VRelOp.Jnn.GT_ok Jnn.I16 (Dim.mk 8 h) Sx.S) :
      Spec.Tplaininstr_ I ["i16x8.gt_s"] (Instr.VRELOP (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) (VRelOp.Jnn.GT Sx.S h_2))
  | VRELOP_X_I16_8_GT_U {I : IdCtxt} (h : Dim.mk_ok 8) (h_1 : Shape.X_ok LaneType.I16 (Dim.mk 8 h))
      (h_2 : VRelOp.Jnn.GT_ok Jnn.I16 (Dim.mk 8 h) Sx.U) :
      Spec.Tplaininstr_ I ["i16x8.gt_u"] (Instr.VRELOP (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) (VRelOp.Jnn.GT Sx.U h_2))
  | VRELOP_X_I16_8_LE_S {I : IdCtxt} (h : Dim.mk_ok 8) (h_1 : Shape.X_ok LaneType.I16 (Dim.mk 8 h))
      (h_2 : VRelOp.Jnn.LE_ok Jnn.I16 (Dim.mk 8 h) Sx.S) :
      Spec.Tplaininstr_ I ["i16x8.le_s"] (Instr.VRELOP (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) (VRelOp.Jnn.LE Sx.S h_2))
  | VRELOP_X_I16_8_LE_U {I : IdCtxt} (h : Dim.mk_ok 8) (h_1 : Shape.X_ok LaneType.I16 (Dim.mk 8 h))
      (h_2 : VRelOp.Jnn.LE_ok Jnn.I16 (Dim.mk 8 h) Sx.U) :
      Spec.Tplaininstr_ I ["i16x8.le_u"] (Instr.VRELOP (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) (VRelOp.Jnn.LE Sx.U h_2))
  | VRELOP_X_I16_8_GE_S {I : IdCtxt} (h : Dim.mk_ok 8) (h_1 : Shape.X_ok LaneType.I16 (Dim.mk 8 h))
      (h_2 : VRelOp.Jnn.GE_ok Jnn.I16 (Dim.mk 8 h) Sx.S) :
      Spec.Tplaininstr_ I ["i16x8.ge_s"] (Instr.VRELOP (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) (VRelOp.Jnn.GE Sx.S h_2))
  | VRELOP_X_I16_8_GE_U {I : IdCtxt} (h : Dim.mk_ok 8) (h_1 : Shape.X_ok LaneType.I16 (Dim.mk 8 h))
      (h_2 : VRelOp.Jnn.GE_ok Jnn.I16 (Dim.mk 8 h) Sx.U) :
      Spec.Tplaininstr_ I ["i16x8.ge_u"] (Instr.VRELOP (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) (VRelOp.Jnn.GE Sx.U h_2))
  | VRELOP_X_I32_4_EQ {I : IdCtxt} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.I32 (Dim.mk 4 h)) :
      Spec.Tplaininstr_ I ["i32x4.eq"] (Instr.VRELOP (Shape.X LaneType.I32 (Dim.mk 4 h) h_1) VRelOp.Jnn.EQ)
  | VRELOP_X_I32_4_NE {I : IdCtxt} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.I32 (Dim.mk 4 h)) :
      Spec.Tplaininstr_ I ["i32x4.ne"] (Instr.VRELOP (Shape.X LaneType.I32 (Dim.mk 4 h) h_1) VRelOp.Jnn.NE)
  | VRELOP_X_I32_4_LT_S {I : IdCtxt} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.I32 (Dim.mk 4 h))
      (h_2 : VRelOp.Jnn.LT_ok Jnn.I32 (Dim.mk 4 h) Sx.S) :
      Spec.Tplaininstr_ I ["i32x4.lt_s"] (Instr.VRELOP (Shape.X LaneType.I32 (Dim.mk 4 h) h_1) (VRelOp.Jnn.LT Sx.S h_2))
  | VRELOP_X_I32_4_LT_U {I : IdCtxt} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.I32 (Dim.mk 4 h))
      (h_2 : VRelOp.Jnn.LT_ok Jnn.I32 (Dim.mk 4 h) Sx.U) :
      Spec.Tplaininstr_ I ["i32x4.lt_u"] (Instr.VRELOP (Shape.X LaneType.I32 (Dim.mk 4 h) h_1) (VRelOp.Jnn.LT Sx.U h_2))
  | VRELOP_X_I32_4_GT_S {I : IdCtxt} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.I32 (Dim.mk 4 h))
      (h_2 : VRelOp.Jnn.GT_ok Jnn.I32 (Dim.mk 4 h) Sx.S) :
      Spec.Tplaininstr_ I ["i32x4.gt_s"] (Instr.VRELOP (Shape.X LaneType.I32 (Dim.mk 4 h) h_1) (VRelOp.Jnn.GT Sx.S h_2))
  | VRELOP_X_I32_4_GT_U {I : IdCtxt} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.I32 (Dim.mk 4 h))
      (h_2 : VRelOp.Jnn.GT_ok Jnn.I32 (Dim.mk 4 h) Sx.U) :
      Spec.Tplaininstr_ I ["i32x4.gt_u"] (Instr.VRELOP (Shape.X LaneType.I32 (Dim.mk 4 h) h_1) (VRelOp.Jnn.GT Sx.U h_2))
  | VRELOP_X_I32_4_LE_S {I : IdCtxt} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.I32 (Dim.mk 4 h))
      (h_2 : VRelOp.Jnn.LE_ok Jnn.I32 (Dim.mk 4 h) Sx.S) :
      Spec.Tplaininstr_ I ["i32x4.le_s"] (Instr.VRELOP (Shape.X LaneType.I32 (Dim.mk 4 h) h_1) (VRelOp.Jnn.LE Sx.S h_2))
  | VRELOP_X_I32_4_LE_U {I : IdCtxt} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.I32 (Dim.mk 4 h))
      (h_2 : VRelOp.Jnn.LE_ok Jnn.I32 (Dim.mk 4 h) Sx.U) :
      Spec.Tplaininstr_ I ["i32x4.le_u"] (Instr.VRELOP (Shape.X LaneType.I32 (Dim.mk 4 h) h_1) (VRelOp.Jnn.LE Sx.U h_2))
  | VRELOP_X_I32_4_GE_S {I : IdCtxt} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.I32 (Dim.mk 4 h))
      (h_2 : VRelOp.Jnn.GE_ok Jnn.I32 (Dim.mk 4 h) Sx.S) :
      Spec.Tplaininstr_ I ["i32x4.ge_s"] (Instr.VRELOP (Shape.X LaneType.I32 (Dim.mk 4 h) h_1) (VRelOp.Jnn.GE Sx.S h_2))
  | VRELOP_X_I32_4_GE_U {I : IdCtxt} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.I32 (Dim.mk 4 h))
      (h_2 : VRelOp.Jnn.GE_ok Jnn.I32 (Dim.mk 4 h) Sx.U) :
      Spec.Tplaininstr_ I ["i32x4.ge_u"] (Instr.VRELOP (Shape.X LaneType.I32 (Dim.mk 4 h) h_1) (VRelOp.Jnn.GE Sx.U h_2))
  | VRELOP_X_I64_2_EQ {I : IdCtxt} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.I64 (Dim.mk 2 h)) :
      Spec.Tplaininstr_ I ["i64x2.eq"] (Instr.VRELOP (Shape.X LaneType.I64 (Dim.mk 2 h) h_1) VRelOp.Jnn.EQ)
  | VRELOP_X_I64_2_NE {I : IdCtxt} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.I64 (Dim.mk 2 h)) :
      Spec.Tplaininstr_ I ["i64x2.ne"] (Instr.VRELOP (Shape.X LaneType.I64 (Dim.mk 2 h) h_1) VRelOp.Jnn.NE)
  | VRELOP_X_I64_2_LT_S {I : IdCtxt} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.I64 (Dim.mk 2 h))
      (h_2 : VRelOp.Jnn.LT_ok Jnn.I64 (Dim.mk 2 h) Sx.S) :
      Spec.Tplaininstr_ I ["i64x2.lt_s"] (Instr.VRELOP (Shape.X LaneType.I64 (Dim.mk 2 h) h_1) (VRelOp.Jnn.LT Sx.S h_2))
  | VRELOP_X_I64_2_GT_S {I : IdCtxt} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.I64 (Dim.mk 2 h))
      (h_2 : VRelOp.Jnn.GT_ok Jnn.I64 (Dim.mk 2 h) Sx.S) :
      Spec.Tplaininstr_ I ["i64x2.gt_s"] (Instr.VRELOP (Shape.X LaneType.I64 (Dim.mk 2 h) h_1) (VRelOp.Jnn.GT Sx.S h_2))
  | VRELOP_X_I64_2_LE_S {I : IdCtxt} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.I64 (Dim.mk 2 h))
      (h_2 : VRelOp.Jnn.LE_ok Jnn.I64 (Dim.mk 2 h) Sx.S) :
      Spec.Tplaininstr_ I ["i64x2.le_s"] (Instr.VRELOP (Shape.X LaneType.I64 (Dim.mk 2 h) h_1) (VRelOp.Jnn.LE Sx.S h_2))
  | VRELOP_X_I64_2_GE_S {I : IdCtxt} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.I64 (Dim.mk 2 h))
      (h_2 : VRelOp.Jnn.GE_ok Jnn.I64 (Dim.mk 2 h) Sx.S) :
      Spec.Tplaininstr_ I ["i64x2.ge_s"] (Instr.VRELOP (Shape.X LaneType.I64 (Dim.mk 2 h) h_1) (VRelOp.Jnn.GE Sx.S h_2))
  | VRELOP_X_F32_4_EQ {I : IdCtxt} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.F32 (Dim.mk 4 h)) :
      Spec.Tplaininstr_ I ["f32x4.eq"] (Instr.VRELOP (Shape.X LaneType.F32 (Dim.mk 4 h) h_1) VRelOp.Fnn.EQ)
  | VRELOP_X_F32_4_NE {I : IdCtxt} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.F32 (Dim.mk 4 h)) :
      Spec.Tplaininstr_ I ["f32x4.ne"] (Instr.VRELOP (Shape.X LaneType.F32 (Dim.mk 4 h) h_1) VRelOp.Fnn.NE)
  | VRELOP_X_F32_4_LT {I : IdCtxt} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.F32 (Dim.mk 4 h)) :
      Spec.Tplaininstr_ I ["f32x4.lt"] (Instr.VRELOP (Shape.X LaneType.F32 (Dim.mk 4 h) h_1) VRelOp.Fnn.LT)
  | VRELOP_X_F32_4_GT {I : IdCtxt} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.F32 (Dim.mk 4 h)) :
      Spec.Tplaininstr_ I ["f32x4.gt"] (Instr.VRELOP (Shape.X LaneType.F32 (Dim.mk 4 h) h_1) VRelOp.Fnn.GT)
  | VRELOP_X_F32_4_LE {I : IdCtxt} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.F32 (Dim.mk 4 h)) :
      Spec.Tplaininstr_ I ["f32x4.le"] (Instr.VRELOP (Shape.X LaneType.F32 (Dim.mk 4 h) h_1) VRelOp.Fnn.LE)
  | VRELOP_X_F32_4_GE {I : IdCtxt} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.F32 (Dim.mk 4 h)) :
      Spec.Tplaininstr_ I ["f32x4.ge"] (Instr.VRELOP (Shape.X LaneType.F32 (Dim.mk 4 h) h_1) VRelOp.Fnn.GE)
  | VRELOP_X_F64_2_EQ {I : IdCtxt} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.F64 (Dim.mk 2 h)) :
      Spec.Tplaininstr_ I ["f64x2.eq"] (Instr.VRELOP (Shape.X LaneType.F64 (Dim.mk 2 h) h_1) VRelOp.Fnn.EQ)
  | VRELOP_X_F64_2_NE {I : IdCtxt} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.F64 (Dim.mk 2 h)) :
      Spec.Tplaininstr_ I ["f64x2.ne"] (Instr.VRELOP (Shape.X LaneType.F64 (Dim.mk 2 h) h_1) VRelOp.Fnn.NE)
  | VRELOP_X_F64_2_LT {I : IdCtxt} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.F64 (Dim.mk 2 h)) :
      Spec.Tplaininstr_ I ["f64x2.lt"] (Instr.VRELOP (Shape.X LaneType.F64 (Dim.mk 2 h) h_1) VRelOp.Fnn.LT)
  | VRELOP_X_F64_2_GT {I : IdCtxt} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.F64 (Dim.mk 2 h)) :
      Spec.Tplaininstr_ I ["f64x2.gt"] (Instr.VRELOP (Shape.X LaneType.F64 (Dim.mk 2 h) h_1) VRelOp.Fnn.GT)
  | VRELOP_X_F64_2_LE {I : IdCtxt} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.F64 (Dim.mk 2 h)) :
      Spec.Tplaininstr_ I ["f64x2.le"] (Instr.VRELOP (Shape.X LaneType.F64 (Dim.mk 2 h) h_1) VRelOp.Fnn.LE)
  | VRELOP_X_F64_2_GE {I : IdCtxt} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.F64 (Dim.mk 2 h)) :
      Spec.Tplaininstr_ I ["f64x2.ge"] (Instr.VRELOP (Shape.X LaneType.F64 (Dim.mk 2 h) h_1) VRelOp.Fnn.GE)
  | VVUNOP_V128_NOT {I : IdCtxt} :
      Spec.Tplaininstr_ I ["v128.not"] (Instr.VVUNOP VecType.V128 VVUnOp.NOT)
  | VUNOP_X_I8_16_ABS {I : IdCtxt} (h : Dim.mk_ok 16) (h_1 : Shape.X_ok LaneType.I8 (Dim.mk 16 h)) :
      Spec.Tplaininstr_ I ["i8x16.abs"] (Instr.VUNOP (Shape.X LaneType.I8 (Dim.mk 16 h) h_1) VUnOp.Jnn.ABS)
  | VUNOP_X_I8_16_NEG {I : IdCtxt} (h : Dim.mk_ok 16) (h_1 : Shape.X_ok LaneType.I8 (Dim.mk 16 h)) :
      Spec.Tplaininstr_ I ["i8x16.neg"] (Instr.VUNOP (Shape.X LaneType.I8 (Dim.mk 16 h) h_1) VUnOp.Jnn.NEG)
  | VUNOP_X_I8_16_POPCNT {I : IdCtxt} (h : Dim.mk_ok 16) (h_1 : Shape.X_ok LaneType.I8 (Dim.mk 16 h))
      (h_2 : VUnOp.Jnn.POPCNT_ok Jnn.I8 (Dim.mk 16 h)) :
      Spec.Tplaininstr_ I ["i8x16.popcnt"] (Instr.VUNOP (Shape.X LaneType.I8 (Dim.mk 16 h) h_1) (VUnOp.Jnn.POPCNT h_2))
  | VUNOP_X_I16_8_ABS {I : IdCtxt} (h : Dim.mk_ok 8) (h_1 : Shape.X_ok LaneType.I16 (Dim.mk 8 h)) :
      Spec.Tplaininstr_ I ["i16x8.abs"] (Instr.VUNOP (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) VUnOp.Jnn.ABS)
  | VUNOP_X_I16_8_NEG {I : IdCtxt} (h : Dim.mk_ok 8) (h_1 : Shape.X_ok LaneType.I16 (Dim.mk 8 h)) :
      Spec.Tplaininstr_ I ["i16x8.neg"] (Instr.VUNOP (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) VUnOp.Jnn.NEG)
  | VUNOP_X_I32_4_ABS {I : IdCtxt} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.I32 (Dim.mk 4 h)) :
      Spec.Tplaininstr_ I ["i32x4.abs"] (Instr.VUNOP (Shape.X LaneType.I32 (Dim.mk 4 h) h_1) VUnOp.Jnn.ABS)
  | VUNOP_X_I32_4_NEG {I : IdCtxt} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.I32 (Dim.mk 4 h)) :
      Spec.Tplaininstr_ I ["i32x4.neg"] (Instr.VUNOP (Shape.X LaneType.I32 (Dim.mk 4 h) h_1) VUnOp.Jnn.NEG)
  | VUNOP_X_I64_2_ABS {I : IdCtxt} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.I64 (Dim.mk 2 h)) :
      Spec.Tplaininstr_ I ["i64x2.abs"] (Instr.VUNOP (Shape.X LaneType.I64 (Dim.mk 2 h) h_1) VUnOp.Jnn.ABS)
  | VUNOP_X_I64_2_NEG {I : IdCtxt} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.I64 (Dim.mk 2 h)) :
      Spec.Tplaininstr_ I ["i64x2.neg"] (Instr.VUNOP (Shape.X LaneType.I64 (Dim.mk 2 h) h_1) VUnOp.Jnn.NEG)
  | VUNOP_X_F32_4_ABS {I : IdCtxt} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.F32 (Dim.mk 4 h)) :
      Spec.Tplaininstr_ I ["f32x4.abs"] (Instr.VUNOP (Shape.X LaneType.F32 (Dim.mk 4 h) h_1) VUnOp.Fnn.ABS)
  | VUNOP_X_F32_4_NEG {I : IdCtxt} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.F32 (Dim.mk 4 h)) :
      Spec.Tplaininstr_ I ["f32x4.neg"] (Instr.VUNOP (Shape.X LaneType.F32 (Dim.mk 4 h) h_1) VUnOp.Fnn.NEG)
  | VUNOP_X_F32_4_SQRT {I : IdCtxt} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.F32 (Dim.mk 4 h)) :
      Spec.Tplaininstr_ I ["f32x4.sqrt"] (Instr.VUNOP (Shape.X LaneType.F32 (Dim.mk 4 h) h_1) VUnOp.Fnn.SQRT)
  | VUNOP_X_F32_4_CEIL {I : IdCtxt} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.F32 (Dim.mk 4 h)) :
      Spec.Tplaininstr_ I ["f32x4.ceil"] (Instr.VUNOP (Shape.X LaneType.F32 (Dim.mk 4 h) h_1) VUnOp.Fnn.CEIL)
  | VUNOP_X_F32_4_FLOOR {I : IdCtxt} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.F32 (Dim.mk 4 h)) :
      Spec.Tplaininstr_ I ["f32x4.floor"] (Instr.VUNOP (Shape.X LaneType.F32 (Dim.mk 4 h) h_1) VUnOp.Fnn.FLOOR)
  | VUNOP_X_F32_4_TRUNC {I : IdCtxt} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.F32 (Dim.mk 4 h)) :
      Spec.Tplaininstr_ I ["f32x4.trunc"] (Instr.VUNOP (Shape.X LaneType.F32 (Dim.mk 4 h) h_1) VUnOp.Fnn.TRUNC)
  | VUNOP_X_F32_4_NEAREST {I : IdCtxt} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.F32 (Dim.mk 4 h)) :
      Spec.Tplaininstr_ I ["f32x4.nearest"] (Instr.VUNOP (Shape.X LaneType.F32 (Dim.mk 4 h) h_1) VUnOp.Fnn.NEAREST)
  | VUNOP_X_F64_2_ABS {I : IdCtxt} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.F64 (Dim.mk 2 h)) :
      Spec.Tplaininstr_ I ["f64x2.abs"] (Instr.VUNOP (Shape.X LaneType.F64 (Dim.mk 2 h) h_1) VUnOp.Fnn.ABS)
  | VUNOP_X_F64_2_NEG {I : IdCtxt} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.F64 (Dim.mk 2 h)) :
      Spec.Tplaininstr_ I ["f64x2.neg"] (Instr.VUNOP (Shape.X LaneType.F64 (Dim.mk 2 h) h_1) VUnOp.Fnn.NEG)
  | VUNOP_X_F64_2_SQRT {I : IdCtxt} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.F64 (Dim.mk 2 h)) :
      Spec.Tplaininstr_ I ["f64x2.sqrt"] (Instr.VUNOP (Shape.X LaneType.F64 (Dim.mk 2 h) h_1) VUnOp.Fnn.SQRT)
  | VUNOP_X_F64_2_CEIL {I : IdCtxt} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.F64 (Dim.mk 2 h)) :
      Spec.Tplaininstr_ I ["f64x2.ceil"] (Instr.VUNOP (Shape.X LaneType.F64 (Dim.mk 2 h) h_1) VUnOp.Fnn.CEIL)
  | VUNOP_X_F64_2_FLOOR {I : IdCtxt} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.F64 (Dim.mk 2 h)) :
      Spec.Tplaininstr_ I ["f64x2.floor"] (Instr.VUNOP (Shape.X LaneType.F64 (Dim.mk 2 h) h_1) VUnOp.Fnn.FLOOR)
  | VUNOP_X_F64_2_TRUNC {I : IdCtxt} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.F64 (Dim.mk 2 h)) :
      Spec.Tplaininstr_ I ["f64x2.trunc"] (Instr.VUNOP (Shape.X LaneType.F64 (Dim.mk 2 h) h_1) VUnOp.Fnn.TRUNC)
  | VUNOP_X_F64_2_NEAREST {I : IdCtxt} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.F64 (Dim.mk 2 h)) :
      Spec.Tplaininstr_ I ["f64x2.nearest"] (Instr.VUNOP (Shape.X LaneType.F64 (Dim.mk 2 h) h_1) VUnOp.Fnn.NEAREST)
  | VVBINOP_V128_AND {I : IdCtxt} :
      Spec.Tplaininstr_ I ["v128.and"] (Instr.VVBINOP VecType.V128 VVBinOp.AND)
  | VVBINOP_V128_ANDNOT {I : IdCtxt} :
      Spec.Tplaininstr_ I ["v128.andnot"] (Instr.VVBINOP VecType.V128 VVBinOp.ANDNOT)
  | VVBINOP_V128_OR {I : IdCtxt} :
      Spec.Tplaininstr_ I ["v128.or"] (Instr.VVBINOP VecType.V128 VVBinOp.OR)
  | VVBINOP_V128_XOR {I : IdCtxt} :
      Spec.Tplaininstr_ I ["v128.xor"] (Instr.VVBINOP VecType.V128 VVBinOp.XOR)
  | VBINOP_X_I8_16_ADD {I : IdCtxt} (h : Dim.mk_ok 16) (h_1 : Shape.X_ok LaneType.I8 (Dim.mk 16 h)) :
      Spec.Tplaininstr_ I ["i8x16.add"] (Instr.VBINOP (Shape.X LaneType.I8 (Dim.mk 16 h) h_1) VBinOp.Jnn.ADD)
  | VBINOP_X_I8_16_ADD_SAT_S {I : IdCtxt} (h : Dim.mk_ok 16) (h_1 : Shape.X_ok LaneType.I8 (Dim.mk 16 h))
      (h_2 : VBinOp.Jnn.ADD_SAT_ok Jnn.I8 (Dim.mk 16 h) Sx.S) :
      Spec.Tplaininstr_ I ["i8x16.add_sat_s"] (Instr.VBINOP (Shape.X LaneType.I8 (Dim.mk 16 h) h_1) (VBinOp.Jnn.ADD_SAT Sx.S h_2))
  | VBINOP_X_I8_16_ADD_SAT_U {I : IdCtxt} (h : Dim.mk_ok 16) (h_1 : Shape.X_ok LaneType.I8 (Dim.mk 16 h))
      (h_2 : VBinOp.Jnn.ADD_SAT_ok Jnn.I8 (Dim.mk 16 h) Sx.U) :
      Spec.Tplaininstr_ I ["i8x16.add_sat_u"] (Instr.VBINOP (Shape.X LaneType.I8 (Dim.mk 16 h) h_1) (VBinOp.Jnn.ADD_SAT Sx.U h_2))
  | VBINOP_X_I8_16_SUB {I : IdCtxt} (h : Dim.mk_ok 16) (h_1 : Shape.X_ok LaneType.I8 (Dim.mk 16 h)) :
      Spec.Tplaininstr_ I ["i8x16.sub"] (Instr.VBINOP (Shape.X LaneType.I8 (Dim.mk 16 h) h_1) VBinOp.Jnn.SUB)
  | VBINOP_X_I8_16_SUB_SAT_S {I : IdCtxt} (h : Dim.mk_ok 16) (h_1 : Shape.X_ok LaneType.I8 (Dim.mk 16 h))
      (h_2 : VBinOp.Jnn.SUB_SAT_ok Jnn.I8 (Dim.mk 16 h) Sx.S) :
      Spec.Tplaininstr_ I ["i8x16.sub_sat_s"] (Instr.VBINOP (Shape.X LaneType.I8 (Dim.mk 16 h) h_1) (VBinOp.Jnn.SUB_SAT Sx.S h_2))
  | VBINOP_X_I8_16_SUB_SAT_U {I : IdCtxt} (h : Dim.mk_ok 16) (h_1 : Shape.X_ok LaneType.I8 (Dim.mk 16 h))
      (h_2 : VBinOp.Jnn.SUB_SAT_ok Jnn.I8 (Dim.mk 16 h) Sx.U) :
      Spec.Tplaininstr_ I ["i8x16.sub_sat_u"] (Instr.VBINOP (Shape.X LaneType.I8 (Dim.mk 16 h) h_1) (VBinOp.Jnn.SUB_SAT Sx.U h_2))
  | VBINOP_X_I8_16_MIN_S {I : IdCtxt} (h : Dim.mk_ok 16) (h_1 : Shape.X_ok LaneType.I8 (Dim.mk 16 h))
      (h_2 : VBinOp.Jnn.MIN_ok Jnn.I8 (Dim.mk 16 h) Sx.S) :
      Spec.Tplaininstr_ I ["i8x16.min_s"] (Instr.VBINOP (Shape.X LaneType.I8 (Dim.mk 16 h) h_1) (VBinOp.Jnn.MIN Sx.S h_2))
  | VBINOP_X_I8_16_MIN_U {I : IdCtxt} (h : Dim.mk_ok 16) (h_1 : Shape.X_ok LaneType.I8 (Dim.mk 16 h))
      (h_2 : VBinOp.Jnn.MIN_ok Jnn.I8 (Dim.mk 16 h) Sx.U) :
      Spec.Tplaininstr_ I ["i8x16.min_u"] (Instr.VBINOP (Shape.X LaneType.I8 (Dim.mk 16 h) h_1) (VBinOp.Jnn.MIN Sx.U h_2))
  | VBINOP_X_I8_16_MAX_S {I : IdCtxt} (h : Dim.mk_ok 16) (h_1 : Shape.X_ok LaneType.I8 (Dim.mk 16 h))
      (h_2 : VBinOp.Jnn.MAX_ok Jnn.I8 (Dim.mk 16 h) Sx.S) :
      Spec.Tplaininstr_ I ["i8x16.max_s"] (Instr.VBINOP (Shape.X LaneType.I8 (Dim.mk 16 h) h_1) (VBinOp.Jnn.MAX Sx.S h_2))
  | VBINOP_X_I8_16_MAX_U {I : IdCtxt} (h : Dim.mk_ok 16) (h_1 : Shape.X_ok LaneType.I8 (Dim.mk 16 h))
      (h_2 : VBinOp.Jnn.MAX_ok Jnn.I8 (Dim.mk 16 h) Sx.U) :
      Spec.Tplaininstr_ I ["i8x16.max_u"] (Instr.VBINOP (Shape.X LaneType.I8 (Dim.mk 16 h) h_1) (VBinOp.Jnn.MAX Sx.U h_2))
  | VBINOP_X_I8_16_AVGR_U {I : IdCtxt} (h : Dim.mk_ok 16) (h_1 : Shape.X_ok LaneType.I8 (Dim.mk 16 h))
      (h_2 : VBinOp.Jnn.AVGR_U_ok Jnn.I8 (Dim.mk 16 h)) :
      Spec.Tplaininstr_ I ["i8x16.avgr_u"] (Instr.VBINOP (Shape.X LaneType.I8 (Dim.mk 16 h) h_1) (VBinOp.Jnn.AVGR_U h_2))
  | VBINOP_X_I16_8_ADD {I : IdCtxt} (h : Dim.mk_ok 8) (h_1 : Shape.X_ok LaneType.I16 (Dim.mk 8 h)) :
      Spec.Tplaininstr_ I ["i16x8.add"] (Instr.VBINOP (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) VBinOp.Jnn.ADD)
  | VBINOP_X_I16_8_ADD_SAT_S {I : IdCtxt} (h : Dim.mk_ok 8) (h_1 : Shape.X_ok LaneType.I16 (Dim.mk 8 h))
      (h_2 : VBinOp.Jnn.ADD_SAT_ok Jnn.I16 (Dim.mk 8 h) Sx.S) :
      Spec.Tplaininstr_ I ["i16x8.add_sat_s"] (Instr.VBINOP (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) (VBinOp.Jnn.ADD_SAT Sx.S h_2))
  | VBINOP_X_I16_8_ADD_SAT_U {I : IdCtxt} (h : Dim.mk_ok 8) (h_1 : Shape.X_ok LaneType.I16 (Dim.mk 8 h))
      (h_2 : VBinOp.Jnn.ADD_SAT_ok Jnn.I16 (Dim.mk 8 h) Sx.U) :
      Spec.Tplaininstr_ I ["i16x8.add_sat_u"] (Instr.VBINOP (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) (VBinOp.Jnn.ADD_SAT Sx.U h_2))
  | VBINOP_X_I16_8_SUB {I : IdCtxt} (h : Dim.mk_ok 8) (h_1 : Shape.X_ok LaneType.I16 (Dim.mk 8 h)) :
      Spec.Tplaininstr_ I ["i16x8.sub"] (Instr.VBINOP (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) VBinOp.Jnn.SUB)
  | VBINOP_X_I16_8_SUB_SAT_S {I : IdCtxt} (h : Dim.mk_ok 8) (h_1 : Shape.X_ok LaneType.I16 (Dim.mk 8 h))
      (h_2 : VBinOp.Jnn.SUB_SAT_ok Jnn.I16 (Dim.mk 8 h) Sx.S) :
      Spec.Tplaininstr_ I ["i16x8.sub_sat_s"] (Instr.VBINOP (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) (VBinOp.Jnn.SUB_SAT Sx.S h_2))
  | VBINOP_X_I16_8_SUB_SAT_U {I : IdCtxt} (h : Dim.mk_ok 8) (h_1 : Shape.X_ok LaneType.I16 (Dim.mk 8 h))
      (h_2 : VBinOp.Jnn.SUB_SAT_ok Jnn.I16 (Dim.mk 8 h) Sx.U) :
      Spec.Tplaininstr_ I ["i16x8.sub_sat_u"] (Instr.VBINOP (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) (VBinOp.Jnn.SUB_SAT Sx.U h_2))
  | VBINOP_X_I16_8_MUL {I : IdCtxt} (h : Dim.mk_ok 8) (h_1 : Shape.X_ok LaneType.I16 (Dim.mk 8 h))
      (h_2 : VBinOp.Jnn.MUL_ok Jnn.I16 (Dim.mk 8 h)) :
      Spec.Tplaininstr_ I ["i16x8.mul"] (Instr.VBINOP (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) (VBinOp.Jnn.MUL h_2))
  | VBINOP_X_I16_8_MIN_S {I : IdCtxt} (h : Dim.mk_ok 8) (h_1 : Shape.X_ok LaneType.I16 (Dim.mk 8 h))
      (h_2 : VBinOp.Jnn.MIN_ok Jnn.I16 (Dim.mk 8 h) Sx.S) :
      Spec.Tplaininstr_ I ["i16x8.min_s"] (Instr.VBINOP (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) (VBinOp.Jnn.MIN Sx.S h_2))
  | VBINOP_X_I16_8_MIN_U {I : IdCtxt} (h : Dim.mk_ok 8) (h_1 : Shape.X_ok LaneType.I16 (Dim.mk 8 h))
      (h_2 : VBinOp.Jnn.MIN_ok Jnn.I16 (Dim.mk 8 h) Sx.U) :
      Spec.Tplaininstr_ I ["i16x8.min_u"] (Instr.VBINOP (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) (VBinOp.Jnn.MIN Sx.U h_2))
  | VBINOP_X_I16_8_MAX_S {I : IdCtxt} (h : Dim.mk_ok 8) (h_1 : Shape.X_ok LaneType.I16 (Dim.mk 8 h))
      (h_2 : VBinOp.Jnn.MAX_ok Jnn.I16 (Dim.mk 8 h) Sx.S) :
      Spec.Tplaininstr_ I ["i16x8.max_s"] (Instr.VBINOP (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) (VBinOp.Jnn.MAX Sx.S h_2))
  | VBINOP_X_I16_8_MAX_U {I : IdCtxt} (h : Dim.mk_ok 8) (h_1 : Shape.X_ok LaneType.I16 (Dim.mk 8 h))
      (h_2 : VBinOp.Jnn.MAX_ok Jnn.I16 (Dim.mk 8 h) Sx.U) :
      Spec.Tplaininstr_ I ["i16x8.max_u"] (Instr.VBINOP (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) (VBinOp.Jnn.MAX Sx.U h_2))
  | VBINOP_X_I16_8_AVGR_U {I : IdCtxt} (h : Dim.mk_ok 8) (h_1 : Shape.X_ok LaneType.I16 (Dim.mk 8 h))
      (h_2 : VBinOp.Jnn.AVGR_U_ok Jnn.I16 (Dim.mk 8 h)) :
      Spec.Tplaininstr_ I ["i16x8.avgr_u"] (Instr.VBINOP (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) (VBinOp.Jnn.AVGR_U h_2))
  | VBINOP_X_I16_8_Q15MULR_SAT_S {I : IdCtxt} (h : Dim.mk_ok 8) (h_1 : Shape.X_ok LaneType.I16 (Dim.mk 8 h))
      (h_2 : VBinOp.Jnn.Q15MULR_SAT_S_ok Jnn.I16 (Dim.mk 8 h)) :
      Spec.Tplaininstr_ I ["i16x8.q15mulr_sat_s"] (Instr.VBINOP (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) (VBinOp.Jnn.Q15MULR_SAT_S h_2))
  | VBINOP_X_I16_8_RELAXED_Q15MULR_S {I : IdCtxt} (h : Dim.mk_ok 8) (h_1 : Shape.X_ok LaneType.I16 (Dim.mk 8 h))
      (h_2 : VBinOp.Jnn.RELAXED_Q15MULR_S_ok Jnn.I16 (Dim.mk 8 h)) :
      Spec.Tplaininstr_ I ["i16x8.relaxed_q15mulr_s"] (Instr.VBINOP (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) (VBinOp.Jnn.RELAXED_Q15MULR_S h_2))
  | VBINOP_X_I32_4_ADD {I : IdCtxt} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.I32 (Dim.mk 4 h)) :
      Spec.Tplaininstr_ I ["i32x4.add"] (Instr.VBINOP (Shape.X LaneType.I32 (Dim.mk 4 h) h_1) VBinOp.Jnn.ADD)
  | VBINOP_X_I32_4_SUB {I : IdCtxt} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.I32 (Dim.mk 4 h)) :
      Spec.Tplaininstr_ I ["i32x4.sub"] (Instr.VBINOP (Shape.X LaneType.I32 (Dim.mk 4 h) h_1) VBinOp.Jnn.SUB)
  | VBINOP_X_I32_4_MUL {I : IdCtxt} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.I32 (Dim.mk 4 h))
      (h_2 : VBinOp.Jnn.MUL_ok Jnn.I32 (Dim.mk 4 h)) :
      Spec.Tplaininstr_ I ["i32x4.mul"] (Instr.VBINOP (Shape.X LaneType.I32 (Dim.mk 4 h) h_1) (VBinOp.Jnn.MUL h_2))
  | VBINOP_X_I32_4_MIN_S {I : IdCtxt} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.I32 (Dim.mk 4 h))
      (h_2 : VBinOp.Jnn.MIN_ok Jnn.I32 (Dim.mk 4 h) Sx.S) :
      Spec.Tplaininstr_ I ["i32x4.min_s"] (Instr.VBINOP (Shape.X LaneType.I32 (Dim.mk 4 h) h_1) (VBinOp.Jnn.MIN Sx.S h_2))
  | VBINOP_X_I32_4_MIN_U {I : IdCtxt} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.I32 (Dim.mk 4 h))
      (h_2 : VBinOp.Jnn.MIN_ok Jnn.I32 (Dim.mk 4 h) Sx.U) :
      Spec.Tplaininstr_ I ["i32x4.min_u"] (Instr.VBINOP (Shape.X LaneType.I32 (Dim.mk 4 h) h_1) (VBinOp.Jnn.MIN Sx.U h_2))
  | VBINOP_X_I32_4_MAX_S {I : IdCtxt} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.I32 (Dim.mk 4 h))
      (h_2 : VBinOp.Jnn.MAX_ok Jnn.I32 (Dim.mk 4 h) Sx.S) :
      Spec.Tplaininstr_ I ["i32x4.max_s"] (Instr.VBINOP (Shape.X LaneType.I32 (Dim.mk 4 h) h_1) (VBinOp.Jnn.MAX Sx.S h_2))
  | VBINOP_X_I32_4_MAX_U {I : IdCtxt} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.I32 (Dim.mk 4 h))
      (h_2 : VBinOp.Jnn.MAX_ok Jnn.I32 (Dim.mk 4 h) Sx.U) :
      Spec.Tplaininstr_ I ["i32x4.max_u"] (Instr.VBINOP (Shape.X LaneType.I32 (Dim.mk 4 h) h_1) (VBinOp.Jnn.MAX Sx.U h_2))
  | VBINOP_X_I64_2_ADD {I : IdCtxt} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.I64 (Dim.mk 2 h)) :
      Spec.Tplaininstr_ I ["i64x2.add"] (Instr.VBINOP (Shape.X LaneType.I64 (Dim.mk 2 h) h_1) VBinOp.Jnn.ADD)
  | VBINOP_X_I64_2_SUB {I : IdCtxt} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.I64 (Dim.mk 2 h)) :
      Spec.Tplaininstr_ I ["i64x2.sub"] (Instr.VBINOP (Shape.X LaneType.I64 (Dim.mk 2 h) h_1) VBinOp.Jnn.SUB)
  | VBINOP_X_I64_2_MUL {I : IdCtxt} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.I64 (Dim.mk 2 h))
      (h_2 : VBinOp.Jnn.MUL_ok Jnn.I64 (Dim.mk 2 h)) :
      Spec.Tplaininstr_ I ["i64x2.mul"] (Instr.VBINOP (Shape.X LaneType.I64 (Dim.mk 2 h) h_1) (VBinOp.Jnn.MUL h_2))
  | VBINOP_X_F32_4_ADD {I : IdCtxt} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.F32 (Dim.mk 4 h)) :
      Spec.Tplaininstr_ I ["f32x4.add"] (Instr.VBINOP (Shape.X LaneType.F32 (Dim.mk 4 h) h_1) VBinOp.Fnn.ADD)
  | VBINOP_X_F32_4_SUB {I : IdCtxt} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.F32 (Dim.mk 4 h)) :
      Spec.Tplaininstr_ I ["f32x4.sub"] (Instr.VBINOP (Shape.X LaneType.F32 (Dim.mk 4 h) h_1) VBinOp.Fnn.SUB)
  | VBINOP_X_F32_4_MUL {I : IdCtxt} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.F32 (Dim.mk 4 h)) :
      Spec.Tplaininstr_ I ["f32x4.mul"] (Instr.VBINOP (Shape.X LaneType.F32 (Dim.mk 4 h) h_1) VBinOp.Fnn.MUL)
  | VBINOP_X_F32_4_DIV {I : IdCtxt} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.F32 (Dim.mk 4 h)) :
      Spec.Tplaininstr_ I ["f32x4.div"] (Instr.VBINOP (Shape.X LaneType.F32 (Dim.mk 4 h) h_1) VBinOp.Fnn.DIV)
  | VBINOP_X_F32_4_MIN {I : IdCtxt} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.F32 (Dim.mk 4 h)) :
      Spec.Tplaininstr_ I ["f32x4.min"] (Instr.VBINOP (Shape.X LaneType.F32 (Dim.mk 4 h) h_1) VBinOp.Fnn.MIN)
  | VBINOP_X_F32_4_MAX {I : IdCtxt} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.F32 (Dim.mk 4 h)) :
      Spec.Tplaininstr_ I ["f32x4.max"] (Instr.VBINOP (Shape.X LaneType.F32 (Dim.mk 4 h) h_1) VBinOp.Fnn.MAX)
  | VBINOP_X_F32_4_PMIN {I : IdCtxt} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.F32 (Dim.mk 4 h)) :
      Spec.Tplaininstr_ I ["f32x4.pmin"] (Instr.VBINOP (Shape.X LaneType.F32 (Dim.mk 4 h) h_1) VBinOp.Fnn.PMIN)
  | VBINOP_X_F32_4_PMAX {I : IdCtxt} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.F32 (Dim.mk 4 h)) :
      Spec.Tplaininstr_ I ["f32x4.pmax"] (Instr.VBINOP (Shape.X LaneType.F32 (Dim.mk 4 h) h_1) VBinOp.Fnn.PMAX)
  | VBINOP_X_F32_4_RELAXED_MIN {I : IdCtxt} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.F32 (Dim.mk 4 h)) :
      Spec.Tplaininstr_ I ["f32x4.relaxed_min"] (Instr.VBINOP (Shape.X LaneType.F32 (Dim.mk 4 h) h_1) VBinOp.Fnn.RELAXED_MIN)
  | VBINOP_X_F32_4_RELAXED_MAX {I : IdCtxt} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.F32 (Dim.mk 4 h)) :
      Spec.Tplaininstr_ I ["f32x4.relaxed_max"] (Instr.VBINOP (Shape.X LaneType.F32 (Dim.mk 4 h) h_1) VBinOp.Fnn.RELAXED_MAX)
  | VBINOP_X_F64_2_ADD {I : IdCtxt} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.F64 (Dim.mk 2 h)) :
      Spec.Tplaininstr_ I ["f64x2.add"] (Instr.VBINOP (Shape.X LaneType.F64 (Dim.mk 2 h) h_1) VBinOp.Fnn.ADD)
  | VBINOP_X_F64_2_SUB {I : IdCtxt} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.F64 (Dim.mk 2 h)) :
      Spec.Tplaininstr_ I ["f64x2.sub"] (Instr.VBINOP (Shape.X LaneType.F64 (Dim.mk 2 h) h_1) VBinOp.Fnn.SUB)
  | VBINOP_X_F64_2_MUL {I : IdCtxt} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.F64 (Dim.mk 2 h)) :
      Spec.Tplaininstr_ I ["f64x2.mul"] (Instr.VBINOP (Shape.X LaneType.F64 (Dim.mk 2 h) h_1) VBinOp.Fnn.MUL)
  | VBINOP_X_F64_2_DIV {I : IdCtxt} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.F64 (Dim.mk 2 h)) :
      Spec.Tplaininstr_ I ["f64x2.div"] (Instr.VBINOP (Shape.X LaneType.F64 (Dim.mk 2 h) h_1) VBinOp.Fnn.DIV)
  | VBINOP_X_F64_2_MIN {I : IdCtxt} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.F64 (Dim.mk 2 h)) :
      Spec.Tplaininstr_ I ["f64x2.min"] (Instr.VBINOP (Shape.X LaneType.F64 (Dim.mk 2 h) h_1) VBinOp.Fnn.MIN)
  | VBINOP_X_F64_2_MAX {I : IdCtxt} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.F64 (Dim.mk 2 h)) :
      Spec.Tplaininstr_ I ["f64x2.max"] (Instr.VBINOP (Shape.X LaneType.F64 (Dim.mk 2 h) h_1) VBinOp.Fnn.MAX)
  | VBINOP_X_F64_2_PMIN {I : IdCtxt} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.F64 (Dim.mk 2 h)) :
      Spec.Tplaininstr_ I ["f64x2.pmin"] (Instr.VBINOP (Shape.X LaneType.F64 (Dim.mk 2 h) h_1) VBinOp.Fnn.PMIN)
  | VBINOP_X_F64_2_PMAX {I : IdCtxt} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.F64 (Dim.mk 2 h)) :
      Spec.Tplaininstr_ I ["f64x2.pmax"] (Instr.VBINOP (Shape.X LaneType.F64 (Dim.mk 2 h) h_1) VBinOp.Fnn.PMAX)
  | VBINOP_X_F64_2_RELAXED_MIN {I : IdCtxt} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.F64 (Dim.mk 2 h)) :
      Spec.Tplaininstr_ I ["f64x2.relaxed_min"] (Instr.VBINOP (Shape.X LaneType.F64 (Dim.mk 2 h) h_1) VBinOp.Fnn.RELAXED_MIN)
  | VBINOP_X_F64_2_RELAXED_MAX {I : IdCtxt} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.F64 (Dim.mk 2 h)) :
      Spec.Tplaininstr_ I ["f64x2.relaxed_max"] (Instr.VBINOP (Shape.X LaneType.F64 (Dim.mk 2 h) h_1) VBinOp.Fnn.RELAXED_MAX)
  | VVTERNOP_V128_BITSELECT {I : IdCtxt} :
      Spec.Tplaininstr_ I ["v128.bitselect"] (Instr.VVTERNOP VecType.V128 VVTernOp.BITSELECT)
  | VTERNOP_X_I8_16_RELAXED_LANESELECT {I : IdCtxt} (h : Dim.mk_ok 16) (h_1 : Shape.X_ok LaneType.I8 (Dim.mk 16 h)) :
      Spec.Tplaininstr_ I ["i8x16.relaxed_laneselect"] (Instr.VTERNOP (Shape.X LaneType.I8 (Dim.mk 16 h) h_1) VTernOp.Jnn.RELAXED_LANESELECT)
  | VTERNOP_X_I16_8_RELAXED_LANESELECT {I : IdCtxt} (h : Dim.mk_ok 8) (h_1 : Shape.X_ok LaneType.I16 (Dim.mk 8 h)) :
      Spec.Tplaininstr_ I ["i16x8.relaxed_laneselect"] (Instr.VTERNOP (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) VTernOp.Jnn.RELAXED_LANESELECT)
  | VTERNOP_X_I32_4_RELAXED_LANESELECT {I : IdCtxt} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.I32 (Dim.mk 4 h)) :
      Spec.Tplaininstr_ I ["i32x4.relaxed_laneselect"] (Instr.VTERNOP (Shape.X LaneType.I32 (Dim.mk 4 h) h_1) VTernOp.Jnn.RELAXED_LANESELECT)
  | VTERNOP_X_I64_2_RELAXED_LANESELECT {I : IdCtxt} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.I64 (Dim.mk 2 h)) :
      Spec.Tplaininstr_ I ["i64x2.relaxed_laneselect"] (Instr.VTERNOP (Shape.X LaneType.I64 (Dim.mk 2 h) h_1) VTernOp.Jnn.RELAXED_LANESELECT)
  | VTERNOP_X_F32_4_RELAXED_MADD {I : IdCtxt} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.F32 (Dim.mk 4 h)) :
      Spec.Tplaininstr_ I ["f32x4.relaxed_madd"] (Instr.VTERNOP (Shape.X LaneType.F32 (Dim.mk 4 h) h_1) VTernOp.Fnn.RELAXED_MADD)
  | VTERNOP_X_F32_4_RELAXED_NMADD {I : IdCtxt} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.F32 (Dim.mk 4 h)) :
      Spec.Tplaininstr_ I ["f32x4.relaxed_nmadd"] (Instr.VTERNOP (Shape.X LaneType.F32 (Dim.mk 4 h) h_1) VTernOp.Fnn.RELAXED_NMADD)
  | VTERNOP_X_F64_2_RELAXED_MADD {I : IdCtxt} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.F64 (Dim.mk 2 h)) :
      Spec.Tplaininstr_ I ["f64x2.relaxed_madd"] (Instr.VTERNOP (Shape.X LaneType.F64 (Dim.mk 2 h) h_1) VTernOp.Fnn.RELAXED_MADD)
  | VTERNOP_X_F64_2_RELAXED_NMADD {I : IdCtxt} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.F64 (Dim.mk 2 h)) :
      Spec.Tplaininstr_ I ["f64x2.relaxed_nmadd"] (Instr.VTERNOP (Shape.X LaneType.F64 (Dim.mk 2 h) h_1) VTernOp.Fnn.RELAXED_NMADD)
  | VSHIFTOP_X_I8_16_SHL {I : IdCtxt} (h : Dim.mk_ok 16) (h_1 : Shape.X_ok LaneType.I8 (Dim.mk 16 h))
      (h_2 : IShape.mk_ok (Shape.X LaneType.I8 (Dim.mk 16 h) h_1)) :
      Spec.Tplaininstr_ I ["i8x16.shl"] (Instr.VSHIFTOP (IShape.mk (Shape.X LaneType.I8 (Dim.mk 16 h) h_1) h_2) VShiftOp.Jnn.SHL)
  | VSHIFTOP_X_I8_16_SHR_S {I : IdCtxt} (h : Dim.mk_ok 16) (h_1 : Shape.X_ok LaneType.I8 (Dim.mk 16 h))
      (h_2 : IShape.mk_ok (Shape.X LaneType.I8 (Dim.mk 16 h) h_1)) :
      Spec.Tplaininstr_ I ["i8x16.shr_s"] (Instr.VSHIFTOP (IShape.mk (Shape.X LaneType.I8 (Dim.mk 16 h) h_1) h_2) (VShiftOp.Jnn.SHR Sx.S))
  | VSHIFTOP_X_I8_16_SHR_U {I : IdCtxt} (h : Dim.mk_ok 16) (h_1 : Shape.X_ok LaneType.I8 (Dim.mk 16 h))
      (h_2 : IShape.mk_ok (Shape.X LaneType.I8 (Dim.mk 16 h) h_1)) :
      Spec.Tplaininstr_ I ["i8x16.shr_u"] (Instr.VSHIFTOP (IShape.mk (Shape.X LaneType.I8 (Dim.mk 16 h) h_1) h_2) (VShiftOp.Jnn.SHR Sx.U))
  | VSHIFTOP_X_I16_8_SHL {I : IdCtxt} (h : Dim.mk_ok 8) (h_1 : Shape.X_ok LaneType.I16 (Dim.mk 8 h))
      (h_2 : IShape.mk_ok (Shape.X LaneType.I16 (Dim.mk 8 h) h_1)) :
      Spec.Tplaininstr_ I ["i16x8.shl"] (Instr.VSHIFTOP (IShape.mk (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) h_2) VShiftOp.Jnn.SHL)
  | VSHIFTOP_X_I16_8_SHR_S {I : IdCtxt} (h : Dim.mk_ok 8) (h_1 : Shape.X_ok LaneType.I16 (Dim.mk 8 h))
      (h_2 : IShape.mk_ok (Shape.X LaneType.I16 (Dim.mk 8 h) h_1)) :
      Spec.Tplaininstr_ I ["i16x8.shr_s"] (Instr.VSHIFTOP (IShape.mk (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) h_2) (VShiftOp.Jnn.SHR Sx.S))
  | VSHIFTOP_X_I16_8_SHR_U {I : IdCtxt} (h : Dim.mk_ok 8) (h_1 : Shape.X_ok LaneType.I16 (Dim.mk 8 h))
      (h_2 : IShape.mk_ok (Shape.X LaneType.I16 (Dim.mk 8 h) h_1)) :
      Spec.Tplaininstr_ I ["i16x8.shr_u"] (Instr.VSHIFTOP (IShape.mk (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) h_2) (VShiftOp.Jnn.SHR Sx.U))
  | VSHIFTOP_X_I32_4_SHL {I : IdCtxt} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.I32 (Dim.mk 4 h))
      (h_2 : IShape.mk_ok (Shape.X LaneType.I32 (Dim.mk 4 h) h_1)) :
      Spec.Tplaininstr_ I ["i32x4.shl"] (Instr.VSHIFTOP (IShape.mk (Shape.X LaneType.I32 (Dim.mk 4 h) h_1) h_2) VShiftOp.Jnn.SHL)
  | VSHIFTOP_X_I32_4_SHR_S {I : IdCtxt} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.I32 (Dim.mk 4 h))
      (h_2 : IShape.mk_ok (Shape.X LaneType.I32 (Dim.mk 4 h) h_1)) :
      Spec.Tplaininstr_ I ["i32x4.shr_s"] (Instr.VSHIFTOP (IShape.mk (Shape.X LaneType.I32 (Dim.mk 4 h) h_1) h_2) (VShiftOp.Jnn.SHR Sx.S))
  | VSHIFTOP_X_I32_4_SHR_U {I : IdCtxt} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.I32 (Dim.mk 4 h))
      (h_2 : IShape.mk_ok (Shape.X LaneType.I32 (Dim.mk 4 h) h_1)) :
      Spec.Tplaininstr_ I ["i32x4.shr_u"] (Instr.VSHIFTOP (IShape.mk (Shape.X LaneType.I32 (Dim.mk 4 h) h_1) h_2) (VShiftOp.Jnn.SHR Sx.U))
  | VSHIFTOP_X_I64_2_SHL {I : IdCtxt} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.I64 (Dim.mk 2 h))
      (h_2 : IShape.mk_ok (Shape.X LaneType.I64 (Dim.mk 2 h) h_1)) :
      Spec.Tplaininstr_ I ["i64x2.shl"] (Instr.VSHIFTOP (IShape.mk (Shape.X LaneType.I64 (Dim.mk 2 h) h_1) h_2) VShiftOp.Jnn.SHL)
  | VSHIFTOP_X_I64_2_SHR_S {I : IdCtxt} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.I64 (Dim.mk 2 h))
      (h_2 : IShape.mk_ok (Shape.X LaneType.I64 (Dim.mk 2 h) h_1)) :
      Spec.Tplaininstr_ I ["i64x2.shr_s"] (Instr.VSHIFTOP (IShape.mk (Shape.X LaneType.I64 (Dim.mk 2 h) h_1) h_2) (VShiftOp.Jnn.SHR Sx.S))
  | VSHIFTOP_X_I64_2_SHR_U {I : IdCtxt} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.I64 (Dim.mk 2 h))
      (h_2 : IShape.mk_ok (Shape.X LaneType.I64 (Dim.mk 2 h) h_1)) :
      Spec.Tplaininstr_ I ["i64x2.shr_u"] (Instr.VSHIFTOP (IShape.mk (Shape.X LaneType.I64 (Dim.mk 2 h) h_1) h_2) (VShiftOp.Jnn.SHR Sx.U))
  | VBITMASK_X_I8_16 {I : IdCtxt} (h : Dim.mk_ok 16) (h_1 : Shape.X_ok LaneType.I8 (Dim.mk 16 h))
      (h_2 : IShape.mk_ok (Shape.X LaneType.I8 (Dim.mk 16 h) h_1)) :
      Spec.Tplaininstr_ I ["i8x16.bitmask"] (Instr.VBITMASK (IShape.mk (Shape.X LaneType.I8 (Dim.mk 16 h) h_1) h_2))
  | VBITMASK_X_I16_8 {I : IdCtxt} (h : Dim.mk_ok 8) (h_1 : Shape.X_ok LaneType.I16 (Dim.mk 8 h))
      (h_2 : IShape.mk_ok (Shape.X LaneType.I16 (Dim.mk 8 h) h_1)) :
      Spec.Tplaininstr_ I ["i16x8.bitmask"] (Instr.VBITMASK (IShape.mk (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) h_2))
  | VBITMASK_X_I32_4 {I : IdCtxt} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.I32 (Dim.mk 4 h))
      (h_2 : IShape.mk_ok (Shape.X LaneType.I32 (Dim.mk 4 h) h_1)) :
      Spec.Tplaininstr_ I ["i32x4.bitmask"] (Instr.VBITMASK (IShape.mk (Shape.X LaneType.I32 (Dim.mk 4 h) h_1) h_2))
  | VBITMASK_X_I64_2 {I : IdCtxt} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.I64 (Dim.mk 2 h))
      (h_2 : IShape.mk_ok (Shape.X LaneType.I64 (Dim.mk 2 h) h_1)) :
      Spec.Tplaininstr_ I ["i64x2.bitmask"] (Instr.VBITMASK (IShape.mk (Shape.X LaneType.I64 (Dim.mk 2 h) h_1) h_2))
  | VNARROW_X_I8_16_X_I16_8_S {I : IdCtxt} (h : Dim.mk_ok 16) (h_1 : Shape.X_ok LaneType.I8 (Dim.mk 16 h))
      (h_2 : IShape.mk_ok (Shape.X LaneType.I8 (Dim.mk 16 h) h_1)) (h_3 : Dim.mk_ok 8)
      (h_4 : Shape.X_ok LaneType.I16 (Dim.mk 8 h_3)) (h_5 : IShape.mk_ok (Shape.X LaneType.I16 (Dim.mk 8 h_3) h_4))
      (h_6 : Instr.VNARROW_ok (IShape.mk (Shape.X LaneType.I8 (Dim.mk 16 h) h_1) h_2) (IShape.mk (Shape.X LaneType.I16 (Dim.mk 8 h_3) h_4) h_5) Sx.S) :
      Spec.Tplaininstr_ I ["i8x16.narrow_i16x8_s"] (Instr.VNARROW (IShape.mk (Shape.X LaneType.I8 (Dim.mk 16 h) h_1) h_2) (IShape.mk (Shape.X LaneType.I16 (Dim.mk 8 h_3) h_4) h_5) Sx.S h_6)
  | VNARROW_X_I8_16_X_I16_8_U {I : IdCtxt} (h : Dim.mk_ok 16) (h_1 : Shape.X_ok LaneType.I8 (Dim.mk 16 h))
      (h_2 : IShape.mk_ok (Shape.X LaneType.I8 (Dim.mk 16 h) h_1)) (h_3 : Dim.mk_ok 8)
      (h_4 : Shape.X_ok LaneType.I16 (Dim.mk 8 h_3)) (h_5 : IShape.mk_ok (Shape.X LaneType.I16 (Dim.mk 8 h_3) h_4))
      (h_6 : Instr.VNARROW_ok (IShape.mk (Shape.X LaneType.I8 (Dim.mk 16 h) h_1) h_2) (IShape.mk (Shape.X LaneType.I16 (Dim.mk 8 h_3) h_4) h_5) Sx.U) :
      Spec.Tplaininstr_ I ["i8x16.narrow_i16x8_u"] (Instr.VNARROW (IShape.mk (Shape.X LaneType.I8 (Dim.mk 16 h) h_1) h_2) (IShape.mk (Shape.X LaneType.I16 (Dim.mk 8 h_3) h_4) h_5) Sx.U h_6)
  | VNARROW_X_I16_8_X_I32_4_S {I : IdCtxt} (h : Dim.mk_ok 8) (h_1 : Shape.X_ok LaneType.I16 (Dim.mk 8 h))
      (h_2 : IShape.mk_ok (Shape.X LaneType.I16 (Dim.mk 8 h) h_1)) (h_3 : Dim.mk_ok 4)
      (h_4 : Shape.X_ok LaneType.I32 (Dim.mk 4 h_3)) (h_5 : IShape.mk_ok (Shape.X LaneType.I32 (Dim.mk 4 h_3) h_4))
      (h_6 : Instr.VNARROW_ok (IShape.mk (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) h_2) (IShape.mk (Shape.X LaneType.I32 (Dim.mk 4 h_3) h_4) h_5) Sx.S) :
      Spec.Tplaininstr_ I ["i16x8.narrow_i32x4_s"] (Instr.VNARROW (IShape.mk (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) h_2) (IShape.mk (Shape.X LaneType.I32 (Dim.mk 4 h_3) h_4) h_5) Sx.S h_6)
  | VNARROW_X_I16_8_X_I32_4_U {I : IdCtxt} (h : Dim.mk_ok 8) (h_1 : Shape.X_ok LaneType.I16 (Dim.mk 8 h))
      (h_2 : IShape.mk_ok (Shape.X LaneType.I16 (Dim.mk 8 h) h_1)) (h_3 : Dim.mk_ok 4)
      (h_4 : Shape.X_ok LaneType.I32 (Dim.mk 4 h_3)) (h_5 : IShape.mk_ok (Shape.X LaneType.I32 (Dim.mk 4 h_3) h_4))
      (h_6 : Instr.VNARROW_ok (IShape.mk (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) h_2) (IShape.mk (Shape.X LaneType.I32 (Dim.mk 4 h_3) h_4) h_5) Sx.U) :
      Spec.Tplaininstr_ I ["i16x8.narrow_i32x4_u"] (Instr.VNARROW (IShape.mk (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) h_2) (IShape.mk (Shape.X LaneType.I32 (Dim.mk 4 h_3) h_4) h_5) Sx.U h_6)
  | VCVTOP_X_I16_8_X_I8_16_EXTEND_LOW_S {I : IdCtxt} (h : Dim.mk_ok 8) (h_1 : Shape.X_ok LaneType.I16 (Dim.mk 8 h))
      (h_2 : Dim.mk_ok 16) (h_3 : Shape.X_ok LaneType.I8 (Dim.mk 16 h_2))
      (h_4 : VCvtOp.Jnn_Jnn.EXTEND_ok Jnn.I8 (Dim.mk 16 h_2) Jnn.I16 (Dim.mk 8 h) HalfOp.LOW Sx.S) :
      Spec.Tplaininstr_ I ["i16x8.extend_low_i8x16_s"] (Instr.VCVTOP (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) (Shape.X LaneType.I8 (Dim.mk 16 h_2) h_3) (VCvtOp.Jnn_Jnn.EXTEND HalfOp.LOW Sx.S h_4))
  | VCVTOP_X_I16_8_X_I8_16_EXTEND_LOW_U {I : IdCtxt} (h : Dim.mk_ok 8) (h_1 : Shape.X_ok LaneType.I16 (Dim.mk 8 h))
      (h_2 : Dim.mk_ok 16) (h_3 : Shape.X_ok LaneType.I8 (Dim.mk 16 h_2))
      (h_4 : VCvtOp.Jnn_Jnn.EXTEND_ok Jnn.I8 (Dim.mk 16 h_2) Jnn.I16 (Dim.mk 8 h) HalfOp.LOW Sx.U) :
      Spec.Tplaininstr_ I ["i16x8.extend_low_i8x16_u"] (Instr.VCVTOP (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) (Shape.X LaneType.I8 (Dim.mk 16 h_2) h_3) (VCvtOp.Jnn_Jnn.EXTEND HalfOp.LOW Sx.U h_4))
  | VCVTOP_X_I16_8_X_I8_16_EXTEND_HIGH_S {I : IdCtxt} (h : Dim.mk_ok 8) (h_1 : Shape.X_ok LaneType.I16 (Dim.mk 8 h))
      (h_2 : Dim.mk_ok 16) (h_3 : Shape.X_ok LaneType.I8 (Dim.mk 16 h_2))
      (h_4 : VCvtOp.Jnn_Jnn.EXTEND_ok Jnn.I8 (Dim.mk 16 h_2) Jnn.I16 (Dim.mk 8 h) HalfOp.HIGH Sx.S) :
      Spec.Tplaininstr_ I ["i16x8.extend_high_i8x16_s"] (Instr.VCVTOP (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) (Shape.X LaneType.I8 (Dim.mk 16 h_2) h_3) (VCvtOp.Jnn_Jnn.EXTEND HalfOp.HIGH Sx.S h_4))
  | VCVTOP_X_I16_8_X_I8_16_EXTEND_HIGH_U {I : IdCtxt} (h : Dim.mk_ok 8) (h_1 : Shape.X_ok LaneType.I16 (Dim.mk 8 h))
      (h_2 : Dim.mk_ok 16) (h_3 : Shape.X_ok LaneType.I8 (Dim.mk 16 h_2))
      (h_4 : VCvtOp.Jnn_Jnn.EXTEND_ok Jnn.I8 (Dim.mk 16 h_2) Jnn.I16 (Dim.mk 8 h) HalfOp.HIGH Sx.U) :
      Spec.Tplaininstr_ I ["i16x8.extend_high_i8x16_u"] (Instr.VCVTOP (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) (Shape.X LaneType.I8 (Dim.mk 16 h_2) h_3) (VCvtOp.Jnn_Jnn.EXTEND HalfOp.HIGH Sx.U h_4))
  | VCVTOP_X_I32_4_X_I16_8_EXTEND_LOW_S {I : IdCtxt} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.I32 (Dim.mk 4 h))
      (h_2 : Dim.mk_ok 8) (h_3 : Shape.X_ok LaneType.I16 (Dim.mk 8 h_2))
      (h_4 : VCvtOp.Jnn_Jnn.EXTEND_ok Jnn.I16 (Dim.mk 8 h_2) Jnn.I32 (Dim.mk 4 h) HalfOp.LOW Sx.S) :
      Spec.Tplaininstr_ I ["i32x4.extend_low_i16x8_s"] (Instr.VCVTOP (Shape.X LaneType.I32 (Dim.mk 4 h) h_1) (Shape.X LaneType.I16 (Dim.mk 8 h_2) h_3) (VCvtOp.Jnn_Jnn.EXTEND HalfOp.LOW Sx.S h_4))
  | VCVTOP_X_I32_4_X_I16_8_EXTEND_LOW_U {I : IdCtxt} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.I32 (Dim.mk 4 h))
      (h_2 : Dim.mk_ok 8) (h_3 : Shape.X_ok LaneType.I16 (Dim.mk 8 h_2))
      (h_4 : VCvtOp.Jnn_Jnn.EXTEND_ok Jnn.I16 (Dim.mk 8 h_2) Jnn.I32 (Dim.mk 4 h) HalfOp.LOW Sx.U) :
      Spec.Tplaininstr_ I ["i32x4.extend_low_i16x8_u"] (Instr.VCVTOP (Shape.X LaneType.I32 (Dim.mk 4 h) h_1) (Shape.X LaneType.I16 (Dim.mk 8 h_2) h_3) (VCvtOp.Jnn_Jnn.EXTEND HalfOp.LOW Sx.U h_4))
  | VCVTOP_X_I32_4_X_I16_8_EXTEND_HIGH_S {I : IdCtxt} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.I32 (Dim.mk 4 h))
      (h_2 : Dim.mk_ok 8) (h_3 : Shape.X_ok LaneType.I16 (Dim.mk 8 h_2))
      (h_4 : VCvtOp.Jnn_Jnn.EXTEND_ok Jnn.I16 (Dim.mk 8 h_2) Jnn.I32 (Dim.mk 4 h) HalfOp.HIGH Sx.S) :
      Spec.Tplaininstr_ I ["i32x4.extend_high_i16x8_s"] (Instr.VCVTOP (Shape.X LaneType.I32 (Dim.mk 4 h) h_1) (Shape.X LaneType.I16 (Dim.mk 8 h_2) h_3) (VCvtOp.Jnn_Jnn.EXTEND HalfOp.HIGH Sx.S h_4))
  | VCVTOP_X_I32_4_X_I16_8_EXTEND_HIGH_U {I : IdCtxt} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.I32 (Dim.mk 4 h))
      (h_2 : Dim.mk_ok 8) (h_3 : Shape.X_ok LaneType.I16 (Dim.mk 8 h_2))
      (h_4 : VCvtOp.Jnn_Jnn.EXTEND_ok Jnn.I16 (Dim.mk 8 h_2) Jnn.I32 (Dim.mk 4 h) HalfOp.HIGH Sx.U) :
      Spec.Tplaininstr_ I ["i32x4.extend_high_i16x8_u"] (Instr.VCVTOP (Shape.X LaneType.I32 (Dim.mk 4 h) h_1) (Shape.X LaneType.I16 (Dim.mk 8 h_2) h_3) (VCvtOp.Jnn_Jnn.EXTEND HalfOp.HIGH Sx.U h_4))
  | VCVTOP_X_I32_4_X_F32_4_TRUNC_SAT_S {I : IdCtxt} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.I32 (Dim.mk 4 h))
      (h_2 : Shape.X_ok LaneType.F32 (Dim.mk 4 h))
      (h_3 : VCvtOp.Fnn_Inn.TRUNC_SAT_ok Fnn.F32 (Dim.mk 4 h) AddrType.I32 (Dim.mk 4 h) Sx.S none) :
      Spec.Tplaininstr_ I ["i32x4.trunc_sat_f32x4_s"] (Instr.VCVTOP (Shape.X LaneType.I32 (Dim.mk 4 h) h_1) (Shape.X LaneType.F32 (Dim.mk 4 h) h_2) (VCvtOp.Fnn_Inn.TRUNC_SAT Sx.S none h_3))
  | VCVTOP_X_I32_4_X_F32_4_TRUNC_SAT_U {I : IdCtxt} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.I32 (Dim.mk 4 h))
      (h_2 : Shape.X_ok LaneType.F32 (Dim.mk 4 h))
      (h_3 : VCvtOp.Fnn_Inn.TRUNC_SAT_ok Fnn.F32 (Dim.mk 4 h) AddrType.I32 (Dim.mk 4 h) Sx.U none) :
      Spec.Tplaininstr_ I ["i32x4.trunc_sat_f32x4_u"] (Instr.VCVTOP (Shape.X LaneType.I32 (Dim.mk 4 h) h_1) (Shape.X LaneType.F32 (Dim.mk 4 h) h_2) (VCvtOp.Fnn_Inn.TRUNC_SAT Sx.U none h_3))
  | VCVTOP_X_I32_4_X_F64_2_TRUNC_SAT_S_ZERO {I : IdCtxt} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.I32 (Dim.mk 4 h))
      (h_2 : Dim.mk_ok 2) (h_3 : Shape.X_ok LaneType.F64 (Dim.mk 2 h_2))
      (h_4 : VCvtOp.Fnn_Inn.TRUNC_SAT_ok Fnn.F64 (Dim.mk 2 h_2) AddrType.I32 (Dim.mk 4 h) Sx.S (some ZeroOp.ZERO)) :
      Spec.Tplaininstr_ I ["i32x4.trunc_sat_f64x2_s_zero"] (Instr.VCVTOP (Shape.X LaneType.I32 (Dim.mk 4 h) h_1) (Shape.X LaneType.F64 (Dim.mk 2 h_2) h_3) (VCvtOp.Fnn_Inn.TRUNC_SAT Sx.S (some ZeroOp.ZERO) h_4))
  | VCVTOP_X_I32_4_X_F64_2_TRUNC_SAT_U_ZERO {I : IdCtxt} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.I32 (Dim.mk 4 h))
      (h_2 : Dim.mk_ok 2) (h_3 : Shape.X_ok LaneType.F64 (Dim.mk 2 h_2))
      (h_4 : VCvtOp.Fnn_Inn.TRUNC_SAT_ok Fnn.F64 (Dim.mk 2 h_2) AddrType.I32 (Dim.mk 4 h) Sx.U (some ZeroOp.ZERO)) :
      Spec.Tplaininstr_ I ["i32x4.trunc_sat_f64x2_u_zero"] (Instr.VCVTOP (Shape.X LaneType.I32 (Dim.mk 4 h) h_1) (Shape.X LaneType.F64 (Dim.mk 2 h_2) h_3) (VCvtOp.Fnn_Inn.TRUNC_SAT Sx.U (some ZeroOp.ZERO) h_4))
  | VCVTOP_X_I32_4_X_F32_4_RELAXED_TRUNC_S {I : IdCtxt} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.I32 (Dim.mk 4 h))
      (h_2 : Shape.X_ok LaneType.F32 (Dim.mk 4 h))
      (h_3 : VCvtOp.Fnn_Inn.RELAXED_TRUNC_ok Fnn.F32 (Dim.mk 4 h) AddrType.I32 (Dim.mk 4 h) Sx.S none) :
      Spec.Tplaininstr_ I ["i32x4.relaxed_trunc_f32x4_s"] (Instr.VCVTOP (Shape.X LaneType.I32 (Dim.mk 4 h) h_1) (Shape.X LaneType.F32 (Dim.mk 4 h) h_2) (VCvtOp.Fnn_Inn.RELAXED_TRUNC Sx.S none h_3))
  | VCVTOP_X_I32_4_X_F32_4_RELAXED_TRUNC_U {I : IdCtxt} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.I32 (Dim.mk 4 h))
      (h_2 : Shape.X_ok LaneType.F32 (Dim.mk 4 h))
      (h_3 : VCvtOp.Fnn_Inn.RELAXED_TRUNC_ok Fnn.F32 (Dim.mk 4 h) AddrType.I32 (Dim.mk 4 h) Sx.U none) :
      Spec.Tplaininstr_ I ["i32x4.relaxed_trunc_f32x4_u"] (Instr.VCVTOP (Shape.X LaneType.I32 (Dim.mk 4 h) h_1) (Shape.X LaneType.F32 (Dim.mk 4 h) h_2) (VCvtOp.Fnn_Inn.RELAXED_TRUNC Sx.U none h_3))
  | VCVTOP_X_I32_4_X_F64_2_RELAXED_TRUNC_S_ZERO {I : IdCtxt} (h : Dim.mk_ok 4)
      (h_1 : Shape.X_ok LaneType.I32 (Dim.mk 4 h)) (h_2 : Dim.mk_ok 2) (h_3 : Shape.X_ok LaneType.F64 (Dim.mk 2 h_2))
      (h_4 : VCvtOp.Fnn_Inn.RELAXED_TRUNC_ok Fnn.F64 (Dim.mk 2 h_2) AddrType.I32 (Dim.mk 4 h) Sx.S (some ZeroOp.ZERO)) :
      Spec.Tplaininstr_ I ["i32x4.relaxed_trunc_f64x2_s_zero"] (Instr.VCVTOP (Shape.X LaneType.I32 (Dim.mk 4 h) h_1) (Shape.X LaneType.F64 (Dim.mk 2 h_2) h_3) (VCvtOp.Fnn_Inn.RELAXED_TRUNC Sx.S (some ZeroOp.ZERO) h_4))
  | VCVTOP_X_I32_4_X_F64_2_RELAXED_TRUNC_U_ZERO {I : IdCtxt} (h : Dim.mk_ok 4)
      (h_1 : Shape.X_ok LaneType.I32 (Dim.mk 4 h)) (h_2 : Dim.mk_ok 2) (h_3 : Shape.X_ok LaneType.F64 (Dim.mk 2 h_2))
      (h_4 : VCvtOp.Fnn_Inn.RELAXED_TRUNC_ok Fnn.F64 (Dim.mk 2 h_2) AddrType.I32 (Dim.mk 4 h) Sx.U (some ZeroOp.ZERO)) :
      Spec.Tplaininstr_ I ["i32x4.relaxed_trunc_f64x2_u_zero"] (Instr.VCVTOP (Shape.X LaneType.I32 (Dim.mk 4 h) h_1) (Shape.X LaneType.F64 (Dim.mk 2 h_2) h_3) (VCvtOp.Fnn_Inn.RELAXED_TRUNC Sx.U (some ZeroOp.ZERO) h_4))
  | VCVTOP_X_I64_2_X_I32_4_EXTEND_LOW_S {I : IdCtxt} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.I64 (Dim.mk 2 h))
      (h_2 : Dim.mk_ok 4) (h_3 : Shape.X_ok LaneType.I32 (Dim.mk 4 h_2))
      (h_4 : VCvtOp.Jnn_Jnn.EXTEND_ok Jnn.I32 (Dim.mk 4 h_2) Jnn.I64 (Dim.mk 2 h) HalfOp.LOW Sx.S) :
      Spec.Tplaininstr_ I ["i64x2.extend_low_i32x4_s"] (Instr.VCVTOP (Shape.X LaneType.I64 (Dim.mk 2 h) h_1) (Shape.X LaneType.I32 (Dim.mk 4 h_2) h_3) (VCvtOp.Jnn_Jnn.EXTEND HalfOp.LOW Sx.S h_4))
  | VCVTOP_X_I64_2_X_I32_4_EXTEND_LOW_U {I : IdCtxt} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.I64 (Dim.mk 2 h))
      (h_2 : Dim.mk_ok 4) (h_3 : Shape.X_ok LaneType.I32 (Dim.mk 4 h_2))
      (h_4 : VCvtOp.Jnn_Jnn.EXTEND_ok Jnn.I32 (Dim.mk 4 h_2) Jnn.I64 (Dim.mk 2 h) HalfOp.LOW Sx.U) :
      Spec.Tplaininstr_ I ["i64x2.extend_low_i32x4_u"] (Instr.VCVTOP (Shape.X LaneType.I64 (Dim.mk 2 h) h_1) (Shape.X LaneType.I32 (Dim.mk 4 h_2) h_3) (VCvtOp.Jnn_Jnn.EXTEND HalfOp.LOW Sx.U h_4))
  | VCVTOP_X_I64_2_X_I32_4_EXTEND_HIGH_S {I : IdCtxt} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.I64 (Dim.mk 2 h))
      (h_2 : Dim.mk_ok 4) (h_3 : Shape.X_ok LaneType.I32 (Dim.mk 4 h_2))
      (h_4 : VCvtOp.Jnn_Jnn.EXTEND_ok Jnn.I32 (Dim.mk 4 h_2) Jnn.I64 (Dim.mk 2 h) HalfOp.HIGH Sx.S) :
      Spec.Tplaininstr_ I ["i64x2.extend_high_i32x4_s"] (Instr.VCVTOP (Shape.X LaneType.I64 (Dim.mk 2 h) h_1) (Shape.X LaneType.I32 (Dim.mk 4 h_2) h_3) (VCvtOp.Jnn_Jnn.EXTEND HalfOp.HIGH Sx.S h_4))
  | VCVTOP_X_I64_2_X_I32_4_EXTEND_HIGH_U {I : IdCtxt} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.I64 (Dim.mk 2 h))
      (h_2 : Dim.mk_ok 4) (h_3 : Shape.X_ok LaneType.I32 (Dim.mk 4 h_2))
      (h_4 : VCvtOp.Jnn_Jnn.EXTEND_ok Jnn.I32 (Dim.mk 4 h_2) Jnn.I64 (Dim.mk 2 h) HalfOp.HIGH Sx.U) :
      Spec.Tplaininstr_ I ["i64x2.extend_high_i32x4_u"] (Instr.VCVTOP (Shape.X LaneType.I64 (Dim.mk 2 h) h_1) (Shape.X LaneType.I32 (Dim.mk 4 h_2) h_3) (VCvtOp.Jnn_Jnn.EXTEND HalfOp.HIGH Sx.U h_4))
  | VCVTOP_X_F32_4_X_F64_2_DEMOTE_ZERO {I : IdCtxt} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.F32 (Dim.mk 4 h))
      (h_2 : Dim.mk_ok 2) (h_3 : Shape.X_ok LaneType.F64 (Dim.mk 2 h_2))
      (h_4 : VCvtOp.Fnn_Fnn.DEMOTE_ok Fnn.F64 (Dim.mk 2 h_2) Fnn.F32 (Dim.mk 4 h) ZeroOp.ZERO) :
      Spec.Tplaininstr_ I ["f32x4.demote_f64x2_zero"] (Instr.VCVTOP (Shape.X LaneType.F32 (Dim.mk 4 h) h_1) (Shape.X LaneType.F64 (Dim.mk 2 h_2) h_3) (VCvtOp.Fnn_Fnn.DEMOTE ZeroOp.ZERO h_4))
  | VCVTOP_X_F32_4_X_I32_4_CONVERT_S {I : IdCtxt} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.F32 (Dim.mk 4 h))
      (h_2 : Shape.X_ok LaneType.I32 (Dim.mk 4 h))
      (h_3 : VCvtOp.Jnn_Fnn.CONVERT_ok Jnn.I32 (Dim.mk 4 h) Fnn.F32 (Dim.mk 4 h) none Sx.S) :
      Spec.Tplaininstr_ I ["f32x4.convert_i32x4_s"] (Instr.VCVTOP (Shape.X LaneType.F32 (Dim.mk 4 h) h_1) (Shape.X LaneType.I32 (Dim.mk 4 h) h_2) (VCvtOp.Jnn_Fnn.CONVERT none Sx.S h_3))
  | VCVTOP_X_F32_4_X_I32_4_CONVERT_U {I : IdCtxt} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.F32 (Dim.mk 4 h))
      (h_2 : Shape.X_ok LaneType.I32 (Dim.mk 4 h))
      (h_3 : VCvtOp.Jnn_Fnn.CONVERT_ok Jnn.I32 (Dim.mk 4 h) Fnn.F32 (Dim.mk 4 h) none Sx.U) :
      Spec.Tplaininstr_ I ["f32x4.convert_i32x4_u"] (Instr.VCVTOP (Shape.X LaneType.F32 (Dim.mk 4 h) h_1) (Shape.X LaneType.I32 (Dim.mk 4 h) h_2) (VCvtOp.Jnn_Fnn.CONVERT none Sx.U h_3))
  | VCVTOP_X_F64_2_X_F32_4_PROMOTE_LOW {I : IdCtxt} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.F64 (Dim.mk 2 h))
      (h_2 : Dim.mk_ok 4) (h_3 : Shape.X_ok LaneType.F32 (Dim.mk 4 h_2))
      (h_4 : VCvtOp.Fnn_Fnn.PROMOTE_LOW_ok Fnn.F32 (Dim.mk 4 h_2) Fnn.F64 (Dim.mk 2 h)) :
      Spec.Tplaininstr_ I ["f64x2.promote_low_f32x4"] (Instr.VCVTOP (Shape.X LaneType.F64 (Dim.mk 2 h) h_1) (Shape.X LaneType.F32 (Dim.mk 4 h_2) h_3) (VCvtOp.Fnn_Fnn.PROMOTE_LOW h_4))
  | VCVTOP_X_F64_2_X_I32_4_CONVERT_LOW_S {I : IdCtxt} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.F64 (Dim.mk 2 h))
      (h_2 : Dim.mk_ok 4) (h_3 : Shape.X_ok LaneType.I32 (Dim.mk 4 h_2))
      (h_4 : VCvtOp.Jnn_Fnn.CONVERT_ok Jnn.I32 (Dim.mk 4 h_2) Fnn.F64 (Dim.mk 2 h) (some HalfOp.LOW) Sx.S) :
      Spec.Tplaininstr_ I ["f64x2.convert_low_i32x4_s"] (Instr.VCVTOP (Shape.X LaneType.F64 (Dim.mk 2 h) h_1) (Shape.X LaneType.I32 (Dim.mk 4 h_2) h_3) (VCvtOp.Jnn_Fnn.CONVERT (some HalfOp.LOW) Sx.S h_4))
  | VCVTOP_X_F64_2_X_I32_4_CONVERT_LOW_U {I : IdCtxt} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.F64 (Dim.mk 2 h))
      (h_2 : Dim.mk_ok 4) (h_3 : Shape.X_ok LaneType.I32 (Dim.mk 4 h_2))
      (h_4 : VCvtOp.Jnn_Fnn.CONVERT_ok Jnn.I32 (Dim.mk 4 h_2) Fnn.F64 (Dim.mk 2 h) (some HalfOp.LOW) Sx.U) :
      Spec.Tplaininstr_ I ["f64x2.convert_low_i32x4_u"] (Instr.VCVTOP (Shape.X LaneType.F64 (Dim.mk 2 h) h_1) (Shape.X LaneType.I32 (Dim.mk 4 h_2) h_3) (VCvtOp.Jnn_Fnn.CONVERT (some HalfOp.LOW) Sx.U h_4))
  | VEXTUNOP_X_I16_8_X_I8_16_EXTADD_PAIRWISE_S {I : IdCtxt} (h : Dim.mk_ok 8)
      (h_1 : Shape.X_ok LaneType.I16 (Dim.mk 8 h)) (h_2 : IShape.mk_ok (Shape.X LaneType.I16 (Dim.mk 8 h) h_1))
      (h_3 : Dim.mk_ok 16) (h_4 : Shape.X_ok LaneType.I8 (Dim.mk 16 h_3))
      (h_5 : IShape.mk_ok (Shape.X LaneType.I8 (Dim.mk 16 h_3) h_4))
      (h_6 : VExtUnOp.Jnn_Jnn.EXTADD_PAIRWISE_ok Jnn.I8 (Dim.mk 16 h_3) Jnn.I16 (Dim.mk 8 h) Sx.S) :
      Spec.Tplaininstr_ I ["i16x8.extadd_pairwise_i8x16_s"] (Instr.VEXTUNOP (IShape.mk (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) h_2) (IShape.mk (Shape.X LaneType.I8 (Dim.mk 16 h_3) h_4) h_5) (VExtUnOp.Jnn_Jnn.EXTADD_PAIRWISE Sx.S h_6))
  | VEXTUNOP_X_I16_8_X_I8_16_EXTADD_PAIRWISE_U {I : IdCtxt} (h : Dim.mk_ok 8)
      (h_1 : Shape.X_ok LaneType.I16 (Dim.mk 8 h)) (h_2 : IShape.mk_ok (Shape.X LaneType.I16 (Dim.mk 8 h) h_1))
      (h_3 : Dim.mk_ok 16) (h_4 : Shape.X_ok LaneType.I8 (Dim.mk 16 h_3))
      (h_5 : IShape.mk_ok (Shape.X LaneType.I8 (Dim.mk 16 h_3) h_4))
      (h_6 : VExtUnOp.Jnn_Jnn.EXTADD_PAIRWISE_ok Jnn.I8 (Dim.mk 16 h_3) Jnn.I16 (Dim.mk 8 h) Sx.U) :
      Spec.Tplaininstr_ I ["i16x8.extadd_pairwise_i8x16_u"] (Instr.VEXTUNOP (IShape.mk (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) h_2) (IShape.mk (Shape.X LaneType.I8 (Dim.mk 16 h_3) h_4) h_5) (VExtUnOp.Jnn_Jnn.EXTADD_PAIRWISE Sx.U h_6))
  | VEXTUNOP_X_I32_4_X_I16_8_EXTADD_PAIRWISE_S {I : IdCtxt} (h : Dim.mk_ok 4)
      (h_1 : Shape.X_ok LaneType.I32 (Dim.mk 4 h)) (h_2 : IShape.mk_ok (Shape.X LaneType.I32 (Dim.mk 4 h) h_1))
      (h_3 : Dim.mk_ok 8) (h_4 : Shape.X_ok LaneType.I16 (Dim.mk 8 h_3))
      (h_5 : IShape.mk_ok (Shape.X LaneType.I16 (Dim.mk 8 h_3) h_4))
      (h_6 : VExtUnOp.Jnn_Jnn.EXTADD_PAIRWISE_ok Jnn.I16 (Dim.mk 8 h_3) Jnn.I32 (Dim.mk 4 h) Sx.S) :
      Spec.Tplaininstr_ I ["i32x4.extadd_pairwise_i16x8_s"] (Instr.VEXTUNOP (IShape.mk (Shape.X LaneType.I32 (Dim.mk 4 h) h_1) h_2) (IShape.mk (Shape.X LaneType.I16 (Dim.mk 8 h_3) h_4) h_5) (VExtUnOp.Jnn_Jnn.EXTADD_PAIRWISE Sx.S h_6))
  | VEXTUNOP_X_I32_4_X_I16_8_EXTADD_PAIRWISE_U {I : IdCtxt} (h : Dim.mk_ok 4)
      (h_1 : Shape.X_ok LaneType.I32 (Dim.mk 4 h)) (h_2 : IShape.mk_ok (Shape.X LaneType.I32 (Dim.mk 4 h) h_1))
      (h_3 : Dim.mk_ok 8) (h_4 : Shape.X_ok LaneType.I16 (Dim.mk 8 h_3))
      (h_5 : IShape.mk_ok (Shape.X LaneType.I16 (Dim.mk 8 h_3) h_4))
      (h_6 : VExtUnOp.Jnn_Jnn.EXTADD_PAIRWISE_ok Jnn.I16 (Dim.mk 8 h_3) Jnn.I32 (Dim.mk 4 h) Sx.U) :
      Spec.Tplaininstr_ I ["i32x4.extadd_pairwise_i16x8_u"] (Instr.VEXTUNOP (IShape.mk (Shape.X LaneType.I32 (Dim.mk 4 h) h_1) h_2) (IShape.mk (Shape.X LaneType.I16 (Dim.mk 8 h_3) h_4) h_5) (VExtUnOp.Jnn_Jnn.EXTADD_PAIRWISE Sx.U h_6))
  | VEXTBINOP_X_I16_8_X_I8_16_EXTMUL_LOW_S {I : IdCtxt} (h : Dim.mk_ok 8) (h_1 : Shape.X_ok LaneType.I16 (Dim.mk 8 h))
      (h_2 : IShape.mk_ok (Shape.X LaneType.I16 (Dim.mk 8 h) h_1)) (h_3 : Dim.mk_ok 16)
      (h_4 : Shape.X_ok LaneType.I8 (Dim.mk 16 h_3)) (h_5 : IShape.mk_ok (Shape.X LaneType.I8 (Dim.mk 16 h_3) h_4))
      (h_6 : VExtBinOp.Jnn_Jnn.EXTMUL_ok Jnn.I8 (Dim.mk 16 h_3) Jnn.I16 (Dim.mk 8 h) HalfOp.LOW Sx.S) :
      Spec.Tplaininstr_ I ["i16x8.extmul_low_i8x16_s"] (Instr.VEXTBINOP (IShape.mk (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) h_2) (IShape.mk (Shape.X LaneType.I8 (Dim.mk 16 h_3) h_4) h_5) (VExtBinOp.Jnn_Jnn.EXTMUL HalfOp.LOW Sx.S h_6))
  | VEXTBINOP_X_I16_8_X_I8_16_EXTMUL_LOW_U {I : IdCtxt} (h : Dim.mk_ok 8) (h_1 : Shape.X_ok LaneType.I16 (Dim.mk 8 h))
      (h_2 : IShape.mk_ok (Shape.X LaneType.I16 (Dim.mk 8 h) h_1)) (h_3 : Dim.mk_ok 16)
      (h_4 : Shape.X_ok LaneType.I8 (Dim.mk 16 h_3)) (h_5 : IShape.mk_ok (Shape.X LaneType.I8 (Dim.mk 16 h_3) h_4))
      (h_6 : VExtBinOp.Jnn_Jnn.EXTMUL_ok Jnn.I8 (Dim.mk 16 h_3) Jnn.I16 (Dim.mk 8 h) HalfOp.LOW Sx.U) :
      Spec.Tplaininstr_ I ["i16x8.extmul_low_i8x16_u"] (Instr.VEXTBINOP (IShape.mk (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) h_2) (IShape.mk (Shape.X LaneType.I8 (Dim.mk 16 h_3) h_4) h_5) (VExtBinOp.Jnn_Jnn.EXTMUL HalfOp.LOW Sx.U h_6))
  | VEXTBINOP_X_I16_8_X_I8_16_EXTMUL_HIGH_S {I : IdCtxt} (h : Dim.mk_ok 8) (h_1 : Shape.X_ok LaneType.I16 (Dim.mk 8 h))
      (h_2 : IShape.mk_ok (Shape.X LaneType.I16 (Dim.mk 8 h) h_1)) (h_3 : Dim.mk_ok 16)
      (h_4 : Shape.X_ok LaneType.I8 (Dim.mk 16 h_3)) (h_5 : IShape.mk_ok (Shape.X LaneType.I8 (Dim.mk 16 h_3) h_4))
      (h_6 : VExtBinOp.Jnn_Jnn.EXTMUL_ok Jnn.I8 (Dim.mk 16 h_3) Jnn.I16 (Dim.mk 8 h) HalfOp.HIGH Sx.S) :
      Spec.Tplaininstr_ I ["i16x8.extmul_high_i8x16_s"] (Instr.VEXTBINOP (IShape.mk (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) h_2) (IShape.mk (Shape.X LaneType.I8 (Dim.mk 16 h_3) h_4) h_5) (VExtBinOp.Jnn_Jnn.EXTMUL HalfOp.HIGH Sx.S h_6))
  | VEXTBINOP_X_I16_8_X_I8_16_EXTMUL_HIGH_U {I : IdCtxt} (h : Dim.mk_ok 8) (h_1 : Shape.X_ok LaneType.I16 (Dim.mk 8 h))
      (h_2 : IShape.mk_ok (Shape.X LaneType.I16 (Dim.mk 8 h) h_1)) (h_3 : Dim.mk_ok 16)
      (h_4 : Shape.X_ok LaneType.I8 (Dim.mk 16 h_3)) (h_5 : IShape.mk_ok (Shape.X LaneType.I8 (Dim.mk 16 h_3) h_4))
      (h_6 : VExtBinOp.Jnn_Jnn.EXTMUL_ok Jnn.I8 (Dim.mk 16 h_3) Jnn.I16 (Dim.mk 8 h) HalfOp.HIGH Sx.U) :
      Spec.Tplaininstr_ I ["i16x8.extmul_high_i8x16_u"] (Instr.VEXTBINOP (IShape.mk (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) h_2) (IShape.mk (Shape.X LaneType.I8 (Dim.mk 16 h_3) h_4) h_5) (VExtBinOp.Jnn_Jnn.EXTMUL HalfOp.HIGH Sx.U h_6))
  | VEXTBINOP_X_I16_8_X_I8_16_RELAXED_DOT_S {I : IdCtxt} (h : Dim.mk_ok 8) (h_1 : Shape.X_ok LaneType.I16 (Dim.mk 8 h))
      (h_2 : IShape.mk_ok (Shape.X LaneType.I16 (Dim.mk 8 h) h_1)) (h_3 : Dim.mk_ok 16)
      (h_4 : Shape.X_ok LaneType.I8 (Dim.mk 16 h_3)) (h_5 : IShape.mk_ok (Shape.X LaneType.I8 (Dim.mk 16 h_3) h_4))
      (h_6 : VExtBinOp.Jnn_Jnn.RELAXED_DOT_S_ok Jnn.I8 (Dim.mk 16 h_3) Jnn.I16 (Dim.mk 8 h)) :
      Spec.Tplaininstr_ I ["i16x8.relaxed_dot_i8x16_i7x16_s"] (Instr.VEXTBINOP (IShape.mk (Shape.X LaneType.I16 (Dim.mk 8 h) h_1) h_2) (IShape.mk (Shape.X LaneType.I8 (Dim.mk 16 h_3) h_4) h_5) (VExtBinOp.Jnn_Jnn.RELAXED_DOT_S h_6))
  | VEXTBINOP_X_I32_4_X_I16_8_EXTMUL_LOW_S {I : IdCtxt} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.I32 (Dim.mk 4 h))
      (h_2 : IShape.mk_ok (Shape.X LaneType.I32 (Dim.mk 4 h) h_1)) (h_3 : Dim.mk_ok 8)
      (h_4 : Shape.X_ok LaneType.I16 (Dim.mk 8 h_3)) (h_5 : IShape.mk_ok (Shape.X LaneType.I16 (Dim.mk 8 h_3) h_4))
      (h_6 : VExtBinOp.Jnn_Jnn.EXTMUL_ok Jnn.I16 (Dim.mk 8 h_3) Jnn.I32 (Dim.mk 4 h) HalfOp.LOW Sx.S) :
      Spec.Tplaininstr_ I ["i32x4.extmul_low_i16x8_s"] (Instr.VEXTBINOP (IShape.mk (Shape.X LaneType.I32 (Dim.mk 4 h) h_1) h_2) (IShape.mk (Shape.X LaneType.I16 (Dim.mk 8 h_3) h_4) h_5) (VExtBinOp.Jnn_Jnn.EXTMUL HalfOp.LOW Sx.S h_6))
  | VEXTBINOP_X_I32_4_X_I16_8_EXTMUL_LOW_U {I : IdCtxt} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.I32 (Dim.mk 4 h))
      (h_2 : IShape.mk_ok (Shape.X LaneType.I32 (Dim.mk 4 h) h_1)) (h_3 : Dim.mk_ok 8)
      (h_4 : Shape.X_ok LaneType.I16 (Dim.mk 8 h_3)) (h_5 : IShape.mk_ok (Shape.X LaneType.I16 (Dim.mk 8 h_3) h_4))
      (h_6 : VExtBinOp.Jnn_Jnn.EXTMUL_ok Jnn.I16 (Dim.mk 8 h_3) Jnn.I32 (Dim.mk 4 h) HalfOp.LOW Sx.U) :
      Spec.Tplaininstr_ I ["i32x4.extmul_low_i16x8_u"] (Instr.VEXTBINOP (IShape.mk (Shape.X LaneType.I32 (Dim.mk 4 h) h_1) h_2) (IShape.mk (Shape.X LaneType.I16 (Dim.mk 8 h_3) h_4) h_5) (VExtBinOp.Jnn_Jnn.EXTMUL HalfOp.LOW Sx.U h_6))
  | VEXTBINOP_X_I32_4_X_I16_8_EXTMUL_HIGH_S {I : IdCtxt} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.I32 (Dim.mk 4 h))
      (h_2 : IShape.mk_ok (Shape.X LaneType.I32 (Dim.mk 4 h) h_1)) (h_3 : Dim.mk_ok 8)
      (h_4 : Shape.X_ok LaneType.I16 (Dim.mk 8 h_3)) (h_5 : IShape.mk_ok (Shape.X LaneType.I16 (Dim.mk 8 h_3) h_4))
      (h_6 : VExtBinOp.Jnn_Jnn.EXTMUL_ok Jnn.I16 (Dim.mk 8 h_3) Jnn.I32 (Dim.mk 4 h) HalfOp.HIGH Sx.S) :
      Spec.Tplaininstr_ I ["i32x4.extmul_high_i16x8_s"] (Instr.VEXTBINOP (IShape.mk (Shape.X LaneType.I32 (Dim.mk 4 h) h_1) h_2) (IShape.mk (Shape.X LaneType.I16 (Dim.mk 8 h_3) h_4) h_5) (VExtBinOp.Jnn_Jnn.EXTMUL HalfOp.HIGH Sx.S h_6))
  | VEXTBINOP_X_I32_4_X_I16_8_EXTMUL_HIGH_U {I : IdCtxt} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.I32 (Dim.mk 4 h))
      (h_2 : IShape.mk_ok (Shape.X LaneType.I32 (Dim.mk 4 h) h_1)) (h_3 : Dim.mk_ok 8)
      (h_4 : Shape.X_ok LaneType.I16 (Dim.mk 8 h_3)) (h_5 : IShape.mk_ok (Shape.X LaneType.I16 (Dim.mk 8 h_3) h_4))
      (h_6 : VExtBinOp.Jnn_Jnn.EXTMUL_ok Jnn.I16 (Dim.mk 8 h_3) Jnn.I32 (Dim.mk 4 h) HalfOp.HIGH Sx.U) :
      Spec.Tplaininstr_ I ["i32x4.extmul_high_i16x8_u"] (Instr.VEXTBINOP (IShape.mk (Shape.X LaneType.I32 (Dim.mk 4 h) h_1) h_2) (IShape.mk (Shape.X LaneType.I16 (Dim.mk 8 h_3) h_4) h_5) (VExtBinOp.Jnn_Jnn.EXTMUL HalfOp.HIGH Sx.U h_6))
  | VEXTBINOP_X_I32_4_X_I16_8_DOT_S {I : IdCtxt} (h : Dim.mk_ok 4) (h_1 : Shape.X_ok LaneType.I32 (Dim.mk 4 h))
      (h_2 : IShape.mk_ok (Shape.X LaneType.I32 (Dim.mk 4 h) h_1)) (h_3 : Dim.mk_ok 8)
      (h_4 : Shape.X_ok LaneType.I16 (Dim.mk 8 h_3)) (h_5 : IShape.mk_ok (Shape.X LaneType.I16 (Dim.mk 8 h_3) h_4))
      (h_6 : VExtBinOp.Jnn_Jnn.DOT_S_ok Jnn.I16 (Dim.mk 8 h_3) Jnn.I32 (Dim.mk 4 h)) :
      Spec.Tplaininstr_ I ["i32x4.dot_i16x8_s"] (Instr.VEXTBINOP (IShape.mk (Shape.X LaneType.I32 (Dim.mk 4 h) h_1) h_2) (IShape.mk (Shape.X LaneType.I16 (Dim.mk 8 h_3) h_4) h_5) (VExtBinOp.Jnn_Jnn.DOT_S h_6))
  | VEXTBINOP_X_I64_2_X_I32_4_EXTMUL_LOW_S {I : IdCtxt} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.I64 (Dim.mk 2 h))
      (h_2 : IShape.mk_ok (Shape.X LaneType.I64 (Dim.mk 2 h) h_1)) (h_3 : Dim.mk_ok 4)
      (h_4 : Shape.X_ok LaneType.I32 (Dim.mk 4 h_3)) (h_5 : IShape.mk_ok (Shape.X LaneType.I32 (Dim.mk 4 h_3) h_4))
      (h_6 : VExtBinOp.Jnn_Jnn.EXTMUL_ok Jnn.I32 (Dim.mk 4 h_3) Jnn.I64 (Dim.mk 2 h) HalfOp.LOW Sx.S) :
      Spec.Tplaininstr_ I ["i64x2.extmul_low_i32x4_s"] (Instr.VEXTBINOP (IShape.mk (Shape.X LaneType.I64 (Dim.mk 2 h) h_1) h_2) (IShape.mk (Shape.X LaneType.I32 (Dim.mk 4 h_3) h_4) h_5) (VExtBinOp.Jnn_Jnn.EXTMUL HalfOp.LOW Sx.S h_6))
  | VEXTBINOP_X_I64_2_X_I32_4_EXTMUL_LOW_U {I : IdCtxt} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.I64 (Dim.mk 2 h))
      (h_2 : IShape.mk_ok (Shape.X LaneType.I64 (Dim.mk 2 h) h_1)) (h_3 : Dim.mk_ok 4)
      (h_4 : Shape.X_ok LaneType.I32 (Dim.mk 4 h_3)) (h_5 : IShape.mk_ok (Shape.X LaneType.I32 (Dim.mk 4 h_3) h_4))
      (h_6 : VExtBinOp.Jnn_Jnn.EXTMUL_ok Jnn.I32 (Dim.mk 4 h_3) Jnn.I64 (Dim.mk 2 h) HalfOp.LOW Sx.U) :
      Spec.Tplaininstr_ I ["i64x2.extmul_low_i32x4_u"] (Instr.VEXTBINOP (IShape.mk (Shape.X LaneType.I64 (Dim.mk 2 h) h_1) h_2) (IShape.mk (Shape.X LaneType.I32 (Dim.mk 4 h_3) h_4) h_5) (VExtBinOp.Jnn_Jnn.EXTMUL HalfOp.LOW Sx.U h_6))
  | VEXTBINOP_X_I64_2_X_I32_4_EXTMUL_HIGH_S {I : IdCtxt} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.I64 (Dim.mk 2 h))
      (h_2 : IShape.mk_ok (Shape.X LaneType.I64 (Dim.mk 2 h) h_1)) (h_3 : Dim.mk_ok 4)
      (h_4 : Shape.X_ok LaneType.I32 (Dim.mk 4 h_3)) (h_5 : IShape.mk_ok (Shape.X LaneType.I32 (Dim.mk 4 h_3) h_4))
      (h_6 : VExtBinOp.Jnn_Jnn.EXTMUL_ok Jnn.I32 (Dim.mk 4 h_3) Jnn.I64 (Dim.mk 2 h) HalfOp.HIGH Sx.S) :
      Spec.Tplaininstr_ I ["i64x2.extmul_high_i32x4_s"] (Instr.VEXTBINOP (IShape.mk (Shape.X LaneType.I64 (Dim.mk 2 h) h_1) h_2) (IShape.mk (Shape.X LaneType.I32 (Dim.mk 4 h_3) h_4) h_5) (VExtBinOp.Jnn_Jnn.EXTMUL HalfOp.HIGH Sx.S h_6))
  | VEXTBINOP_X_I64_2_X_I32_4_EXTMUL_HIGH_U {I : IdCtxt} (h : Dim.mk_ok 2) (h_1 : Shape.X_ok LaneType.I64 (Dim.mk 2 h))
      (h_2 : IShape.mk_ok (Shape.X LaneType.I64 (Dim.mk 2 h) h_1)) (h_3 : Dim.mk_ok 4)
      (h_4 : Shape.X_ok LaneType.I32 (Dim.mk 4 h_3)) (h_5 : IShape.mk_ok (Shape.X LaneType.I32 (Dim.mk 4 h_3) h_4))
      (h_6 : VExtBinOp.Jnn_Jnn.EXTMUL_ok Jnn.I32 (Dim.mk 4 h_3) Jnn.I64 (Dim.mk 2 h) HalfOp.HIGH Sx.U) :
      Spec.Tplaininstr_ I ["i64x2.extmul_high_i32x4_u"] (Instr.VEXTBINOP (IShape.mk (Shape.X LaneType.I64 (Dim.mk 2 h) h_1) h_2) (IShape.mk (Shape.X LaneType.I32 (Dim.mk 4 h_3) h_4) h_5) (VExtBinOp.Jnn_Jnn.EXTMUL HalfOp.HIGH Sx.U h_6))
  | VEXTTERNOP_X_I32_4_X_I8_16_RELAXED_DOT_ADD_S {I : IdCtxt} (h : Dim.mk_ok 4)
      (h_1 : Shape.X_ok LaneType.I32 (Dim.mk 4 h)) (h_2 : IShape.mk_ok (Shape.X LaneType.I32 (Dim.mk 4 h) h_1))
      (h_3 : Dim.mk_ok 16) (h_4 : Shape.X_ok LaneType.I8 (Dim.mk 16 h_3))
      (h_5 : IShape.mk_ok (Shape.X LaneType.I8 (Dim.mk 16 h_3) h_4))
      (h_6 : VExtTernOp.Jnn_Jnn.RELAXED_DOT_ADD_S_ok Jnn.I8 (Dim.mk 16 h_3) Jnn.I32 (Dim.mk 4 h)) :
      Spec.Tplaininstr_ I ["i32x4.relaxed_dot_i8x16_i7x16_add_s"] (Instr.VEXTTERNOP (IShape.mk (Shape.X LaneType.I32 (Dim.mk 4 h) h_1) h_2) (IShape.mk (Shape.X LaneType.I8 (Dim.mk 16 h_3) h_4) h_5) (VExtTernOp.Jnn_Jnn.RELAXED_DOT_ADD_S h_6))
  | abbrev_call_indirect {I : IdCtxt} {bs : List String} {v : TypeIdx × IdCtxt} {instr : Instr} :
      Spec.Ttypeuse_ I bs v →
      Spec.Tplaininstr_ I (["call_indirect", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["call_indirect"] ++ bs) instr
  | abbrev_return_call_indirect {I : IdCtxt} {bs : List String} {v : TypeIdx × IdCtxt} {instr : Instr} :
      Spec.Ttypeuse_ I bs v →
      Spec.Tplaininstr_ I (["return_call_indirect", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["return_call_indirect"] ++ bs) instr
  | abbrev_table_get {I : IdCtxt} {instr : Instr} :
      Spec.Tplaininstr_ I ["table.get", "0"] instr →
      Spec.Tplaininstr_ I ["table.get"] instr
  | abbrev_table_set {I : IdCtxt} {instr : Instr} :
      Spec.Tplaininstr_ I ["table.set", "0"] instr →
      Spec.Tplaininstr_ I ["table.set"] instr
  | abbrev_table_size {I : IdCtxt} {instr : Instr} :
      Spec.Tplaininstr_ I ["table.size", "0"] instr →
      Spec.Tplaininstr_ I ["table.size"] instr
  | abbrev_table_grow {I : IdCtxt} {instr : Instr} :
      Spec.Tplaininstr_ I ["table.grow", "0"] instr →
      Spec.Tplaininstr_ I ["table.grow"] instr
  | abbrev_table_fill {I : IdCtxt} {instr : Instr} :
      Spec.Tplaininstr_ I ["table.fill", "0"] instr →
      Spec.Tplaininstr_ I ["table.fill"] instr
  | abbrev_table_copy {I : IdCtxt} {instr : Instr} :
      Spec.Tplaininstr_ I ["table.copy", "0", "0"] instr →
      Spec.Tplaininstr_ I ["table.copy"] instr
  | abbrev_table_init {I : IdCtxt} {bs : List String} {elemidx : ElemIdx} {instr : Instr} :
      Spec.Telemidx_ I bs elemidx →
      Spec.Tplaininstr_ I (["table.init", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["table.init"] ++ bs) instr
  | abbrev_i32_load {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 4 bs memarg →
      Spec.Tplaininstr_ I (["i32.load", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["i32.load"] ++ bs) instr
  | abbrev_i64_load {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 8 bs memarg →
      Spec.Tplaininstr_ I (["i64.load", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["i64.load"] ++ bs) instr
  | abbrev_f32_load {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 4 bs memarg →
      Spec.Tplaininstr_ I (["f32.load", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["f32.load"] ++ bs) instr
  | abbrev_f64_load {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 8 bs memarg →
      Spec.Tplaininstr_ I (["f64.load", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["f64.load"] ++ bs) instr
  | abbrev_i32_load8_s {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 1 bs memarg →
      Spec.Tplaininstr_ I (["i32.load8_s", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["i32.load8_s"] ++ bs) instr
  | abbrev_i32_load8_u {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 1 bs memarg →
      Spec.Tplaininstr_ I (["i32.load8_u", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["i32.load8_u"] ++ bs) instr
  | abbrev_i32_load16_s {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 2 bs memarg →
      Spec.Tplaininstr_ I (["i32.load16_s", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["i32.load16_s"] ++ bs) instr
  | abbrev_i32_load16_u {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 2 bs memarg →
      Spec.Tplaininstr_ I (["i32.load16_u", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["i32.load16_u"] ++ bs) instr
  | abbrev_i64_load8_s {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 1 bs memarg →
      Spec.Tplaininstr_ I (["i64.load8_s", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["i64.load8_s"] ++ bs) instr
  | abbrev_i64_load8_u {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 1 bs memarg →
      Spec.Tplaininstr_ I (["i64.load8_u", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["i64.load8_u"] ++ bs) instr
  | abbrev_i64_load16_s {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 2 bs memarg →
      Spec.Tplaininstr_ I (["i64.load16_s", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["i64.load16_s"] ++ bs) instr
  | abbrev_i64_load16_u {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 2 bs memarg →
      Spec.Tplaininstr_ I (["i64.load16_u", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["i64.load16_u"] ++ bs) instr
  | abbrev_i64_load32_s {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 4 bs memarg →
      Spec.Tplaininstr_ I (["i64.load32_s", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["i64.load32_s"] ++ bs) instr
  | abbrev_i64_load32_u {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 4 bs memarg →
      Spec.Tplaininstr_ I (["i64.load32_u", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["i64.load32_u"] ++ bs) instr
  | abbrev_v128_load {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 16 bs memarg →
      Spec.Tplaininstr_ I (["v128.load", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["v128.load"] ++ bs) instr
  | abbrev_v128_load8x8_s {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 8 bs memarg →
      Spec.Tplaininstr_ I (["v128.load8x8_s", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["v128.load8x8_s"] ++ bs) instr
  | abbrev_v128_load8x8_u {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 8 bs memarg →
      Spec.Tplaininstr_ I (["v128.load8x8_u", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["v128.load8x8_u"] ++ bs) instr
  | abbrev_v128_load16x4_s {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 8 bs memarg →
      Spec.Tplaininstr_ I (["v128.load16x4_s", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["v128.load16x4_s"] ++ bs) instr
  | abbrev_v128_load16x4_u {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 8 bs memarg →
      Spec.Tplaininstr_ I (["v128.load16x4_u", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["v128.load16x4_u"] ++ bs) instr
  | abbrev_v128_load32x2_s {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 8 bs memarg →
      Spec.Tplaininstr_ I (["v128.load32x2_s", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["v128.load32x2_s"] ++ bs) instr
  | abbrev_v128_load32x2_u {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 8 bs memarg →
      Spec.Tplaininstr_ I (["v128.load32x2_u", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["v128.load32x2_u"] ++ bs) instr
  | abbrev_v128_load8_splat {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 1 bs memarg →
      Spec.Tplaininstr_ I (["v128.load8_splat", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["v128.load8_splat"] ++ bs) instr
  | abbrev_v128_load16_splat {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 2 bs memarg →
      Spec.Tplaininstr_ I (["v128.load16_splat", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["v128.load16_splat"] ++ bs) instr
  | abbrev_v128_load32_splat {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 4 bs memarg →
      Spec.Tplaininstr_ I (["v128.load32_splat", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["v128.load32_splat"] ++ bs) instr
  | abbrev_v128_load64_splat {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 8 bs memarg →
      Spec.Tplaininstr_ I (["v128.load64_splat", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["v128.load64_splat"] ++ bs) instr
  | abbrev_v128_load32_zero {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 4 bs memarg →
      Spec.Tplaininstr_ I (["v128.load32_zero", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["v128.load32_zero"] ++ bs) instr
  | abbrev_v128_load64_zero {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 8 bs memarg →
      Spec.Tplaininstr_ I (["v128.load64_zero", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["v128.load64_zero"] ++ bs) instr
  | abbrev_v128_load8_lane {I : IdCtxt} {bs : List String} {memarg : MemArg} {bs_1 : List String} {laneidx : LaneIdx}
      {instr : Instr} :
      Spec.Tmemarg_ 1 bs memarg →
      Spec.Tlaneidx bs_1 laneidx →
      Spec.Tplaininstr_ I (["v128.load8_lane", "0"] ++ bs ++ bs_1) instr →
      Spec.Tplaininstr_ I (["v128.load8_lane"] ++ bs ++ bs_1) instr
  | abbrev_v128_load16_lane {I : IdCtxt} {bs : List String} {memarg : MemArg} {bs_1 : List String} {laneidx : LaneIdx}
      {instr : Instr} :
      Spec.Tmemarg_ 2 bs memarg →
      Spec.Tlaneidx bs_1 laneidx →
      Spec.Tplaininstr_ I (["v128.load16_lane", "0"] ++ bs ++ bs_1) instr →
      Spec.Tplaininstr_ I (["v128.load16_lane"] ++ bs ++ bs_1) instr
  | abbrev_v128_load32_lane {I : IdCtxt} {bs : List String} {memarg : MemArg} {bs_1 : List String} {laneidx : LaneIdx}
      {instr : Instr} :
      Spec.Tmemarg_ 4 bs memarg →
      Spec.Tlaneidx bs_1 laneidx →
      Spec.Tplaininstr_ I (["v128.load32_lane", "0"] ++ bs ++ bs_1) instr →
      Spec.Tplaininstr_ I (["v128.load32_lane"] ++ bs ++ bs_1) instr
  | abbrev_v128_load64_lane {I : IdCtxt} {bs : List String} {memarg : MemArg} {bs_1 : List String} {laneidx : LaneIdx}
      {instr : Instr} :
      Spec.Tmemarg_ 8 bs memarg →
      Spec.Tlaneidx bs_1 laneidx →
      Spec.Tplaininstr_ I (["v128.load64_lane", "0"] ++ bs ++ bs_1) instr →
      Spec.Tplaininstr_ I (["v128.load64_lane"] ++ bs ++ bs_1) instr
  | abbrev_i32_store {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 4 bs memarg →
      Spec.Tplaininstr_ I (["i32.store", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["i32.store"] ++ bs) instr
  | abbrev_i64_store {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 8 bs memarg →
      Spec.Tplaininstr_ I (["i64.store", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["i64.store"] ++ bs) instr
  | abbrev_f32_store {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 4 bs memarg →
      Spec.Tplaininstr_ I (["f32.store", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["f32.store"] ++ bs) instr
  | abbrev_f64_store {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 8 bs memarg →
      Spec.Tplaininstr_ I (["f64.store", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["f64.store"] ++ bs) instr
  | abbrev_i32_store8 {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 1 bs memarg →
      Spec.Tplaininstr_ I (["i32.store8", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["i32.store8"] ++ bs) instr
  | abbrev_i32_store16 {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 2 bs memarg →
      Spec.Tplaininstr_ I (["i32.store16", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["i32.store16"] ++ bs) instr
  | abbrev_i64_store8 {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 1 bs memarg →
      Spec.Tplaininstr_ I (["i64.store8", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["i64.store8"] ++ bs) instr
  | abbrev_i64_store16 {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 2 bs memarg →
      Spec.Tplaininstr_ I (["i64.store16", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["i64.store16"] ++ bs) instr
  | abbrev_i64_store32 {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 4 bs memarg →
      Spec.Tplaininstr_ I (["i64.store32", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["i64.store32"] ++ bs) instr
  | abbrev_v128_store {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 16 bs memarg →
      Spec.Tplaininstr_ I (["v128.store", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["v128.store"] ++ bs) instr
  | abbrev_v128_store8_lane {I : IdCtxt} {bs : List String} {memarg : MemArg} {bs_1 : List String} {laneidx : LaneIdx}
      {instr : Instr} :
      Spec.Tmemarg_ 1 bs memarg →
      Spec.Tlaneidx bs_1 laneidx →
      Spec.Tplaininstr_ I (["v128.store8_lane", "0"] ++ bs ++ bs_1) instr →
      Spec.Tplaininstr_ I (["v128.store8_lane"] ++ bs ++ bs_1) instr
  | abbrev_v128_store16_lane {I : IdCtxt} {bs : List String} {memarg : MemArg} {bs_1 : List String} {laneidx : LaneIdx}
      {instr : Instr} :
      Spec.Tmemarg_ 2 bs memarg →
      Spec.Tlaneidx bs_1 laneidx →
      Spec.Tplaininstr_ I (["v128.store16_lane", "0"] ++ bs ++ bs_1) instr →
      Spec.Tplaininstr_ I (["v128.store16_lane"] ++ bs ++ bs_1) instr
  | abbrev_v128_store32_lane {I : IdCtxt} {bs : List String} {memarg : MemArg} {bs_1 : List String} {laneidx : LaneIdx}
      {instr : Instr} :
      Spec.Tmemarg_ 4 bs memarg →
      Spec.Tlaneidx bs_1 laneidx →
      Spec.Tplaininstr_ I (["v128.store32_lane", "0"] ++ bs ++ bs_1) instr →
      Spec.Tplaininstr_ I (["v128.store32_lane"] ++ bs ++ bs_1) instr
  | abbrev_v128_store64_lane {I : IdCtxt} {bs : List String} {memarg : MemArg} {bs_1 : List String} {laneidx : LaneIdx}
      {instr : Instr} :
      Spec.Tmemarg_ 8 bs memarg →
      Spec.Tlaneidx bs_1 laneidx →
      Spec.Tplaininstr_ I (["v128.store64_lane", "0"] ++ bs ++ bs_1) instr →
      Spec.Tplaininstr_ I (["v128.store64_lane"] ++ bs ++ bs_1) instr
  | abbrev_memory_size {I : IdCtxt} {instr : Instr} :
      Spec.Tplaininstr_ I ["memory.size", "0"] instr →
      Spec.Tplaininstr_ I ["memory.size"] instr
  | abbrev_memory_grow {I : IdCtxt} {instr : Instr} :
      Spec.Tplaininstr_ I ["memory.grow", "0"] instr →
      Spec.Tplaininstr_ I ["memory.grow"] instr
  | abbrev_memory_fill {I : IdCtxt} {instr : Instr} :
      Spec.Tplaininstr_ I ["memory.fill", "0"] instr →
      Spec.Tplaininstr_ I ["memory.fill"] instr
  | abbrev_memory_copy {I : IdCtxt} {instr : Instr} :
      Spec.Tplaininstr_ I ["memory.copy", "0", "0"] instr →
      Spec.Tplaininstr_ I ["memory.copy"] instr
  | abbrev_memory_init {I : IdCtxt} {bs : List String} {dataidx : DataIdx} {instr : Instr} :
      Spec.Tdataidx_ I bs dataidx →
      Spec.Tplaininstr_ I (["memory.init", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["memory.init"] ++ bs) instr
  | abbrev_memory_atomic_notify {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 4 bs memarg →
      Spec.Tplaininstr_ I (["memory.atomic.notify", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["memory.atomic.notify"] ++ bs) instr
  | abbrev_memory_atomic_wait32 {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 4 bs memarg →
      Spec.Tplaininstr_ I (["memory.atomic.wait32", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["memory.atomic.wait32"] ++ bs) instr
  | abbrev_memory_atomic_wait64 {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 8 bs memarg →
      Spec.Tplaininstr_ I (["memory.atomic.wait64", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["memory.atomic.wait64"] ++ bs) instr
  | abbrev_i32_atomic_load {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 4 bs memarg →
      Spec.Tplaininstr_ I (["i32.atomic.load", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["i32.atomic.load"] ++ bs) instr
  | abbrev_i64_atomic_load {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 8 bs memarg →
      Spec.Tplaininstr_ I (["i64.atomic.load", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["i64.atomic.load"] ++ bs) instr
  | abbrev_i32_atomic_load8_u {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 1 bs memarg →
      Spec.Tplaininstr_ I (["i32.atomic.load8_u", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["i32.atomic.load8_u"] ++ bs) instr
  | abbrev_i32_atomic_load16_u {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 2 bs memarg →
      Spec.Tplaininstr_ I (["i32.atomic.load16_u", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["i32.atomic.load16_u"] ++ bs) instr
  | abbrev_i64_atomic_load8_u {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 1 bs memarg →
      Spec.Tplaininstr_ I (["i64.atomic.load8_u", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["i64.atomic.load8_u"] ++ bs) instr
  | abbrev_i64_atomic_load16_u {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 2 bs memarg →
      Spec.Tplaininstr_ I (["i64.atomic.load16_u", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["i64.atomic.load16_u"] ++ bs) instr
  | abbrev_i64_atomic_load32_u {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 4 bs memarg →
      Spec.Tplaininstr_ I (["i64.atomic.load32_u", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["i64.atomic.load32_u"] ++ bs) instr
  | abbrev_i32_atomic_store {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 4 bs memarg →
      Spec.Tplaininstr_ I (["i32.atomic.store", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["i32.atomic.store"] ++ bs) instr
  | abbrev_i64_atomic_store {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 8 bs memarg →
      Spec.Tplaininstr_ I (["i64.atomic.store", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["i64.atomic.store"] ++ bs) instr
  | abbrev_i32_atomic_store8 {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 1 bs memarg →
      Spec.Tplaininstr_ I (["i32.atomic.store8", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["i32.atomic.store8"] ++ bs) instr
  | abbrev_i32_atomic_store16 {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 2 bs memarg →
      Spec.Tplaininstr_ I (["i32.atomic.store16", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["i32.atomic.store16"] ++ bs) instr
  | abbrev_i64_atomic_store8 {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 1 bs memarg →
      Spec.Tplaininstr_ I (["i64.atomic.store8", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["i64.atomic.store8"] ++ bs) instr
  | abbrev_i64_atomic_store16 {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 2 bs memarg →
      Spec.Tplaininstr_ I (["i64.atomic.store16", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["i64.atomic.store16"] ++ bs) instr
  | abbrev_i64_atomic_store32 {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 4 bs memarg →
      Spec.Tplaininstr_ I (["i64.atomic.store32", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["i64.atomic.store32"] ++ bs) instr
  | abbrev_i32_atomic_rmw_add {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 4 bs memarg →
      Spec.Tplaininstr_ I (["i32.atomic.rmw.add", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["i32.atomic.rmw.add"] ++ bs) instr
  | abbrev_i64_atomic_rmw_add {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 8 bs memarg →
      Spec.Tplaininstr_ I (["i64.atomic.rmw.add", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["i64.atomic.rmw.add"] ++ bs) instr
  | abbrev_i32_atomic_rmw8_add_u {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 1 bs memarg →
      Spec.Tplaininstr_ I (["i32.atomic.rmw8.add_u", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["i32.atomic.rmw8.add_u"] ++ bs) instr
  | abbrev_i32_atomic_rmw16_add_u {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 2 bs memarg →
      Spec.Tplaininstr_ I (["i32.atomic.rmw16.add_u", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["i32.atomic.rmw16.add_u"] ++ bs) instr
  | abbrev_i64_atomic_rmw8_add_u {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 1 bs memarg →
      Spec.Tplaininstr_ I (["i64.atomic.rmw8.add_u", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["i64.atomic.rmw8.add_u"] ++ bs) instr
  | abbrev_i64_atomic_rmw16_add_u {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 2 bs memarg →
      Spec.Tplaininstr_ I (["i64.atomic.rmw16.add_u", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["i64.atomic.rmw16.add_u"] ++ bs) instr
  | abbrev_i64_atomic_rmw32_add_u {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 4 bs memarg →
      Spec.Tplaininstr_ I (["i64.atomic.rmw32.add_u", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["i64.atomic.rmw32.add_u"] ++ bs) instr
  | abbrev_i32_atomic_rmw_sub {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 4 bs memarg →
      Spec.Tplaininstr_ I (["i32.atomic.rmw.sub", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["i32.atomic.rmw.sub"] ++ bs) instr
  | abbrev_i64_atomic_rmw_sub {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 8 bs memarg →
      Spec.Tplaininstr_ I (["i64.atomic.rmw.sub", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["i64.atomic.rmw.sub"] ++ bs) instr
  | abbrev_i32_atomic_rmw8_sub_u {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 1 bs memarg →
      Spec.Tplaininstr_ I (["i32.atomic.rmw8.sub_u", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["i32.atomic.rmw8.sub_u"] ++ bs) instr
  | abbrev_i32_atomic_rmw16_sub_u {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 2 bs memarg →
      Spec.Tplaininstr_ I (["i32.atomic.rmw16.sub_u", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["i32.atomic.rmw16.sub_u"] ++ bs) instr
  | abbrev_i64_atomic_rmw8_sub_u {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 1 bs memarg →
      Spec.Tplaininstr_ I (["i64.atomic.rmw8.sub_u", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["i64.atomic.rmw8.sub_u"] ++ bs) instr
  | abbrev_i64_atomic_rmw16_sub_u {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 2 bs memarg →
      Spec.Tplaininstr_ I (["i64.atomic.rmw16.sub_u", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["i64.atomic.rmw16.sub_u"] ++ bs) instr
  | abbrev_i64_atomic_rmw32_sub_u {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 4 bs memarg →
      Spec.Tplaininstr_ I (["i64.atomic.rmw32.sub_u", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["i64.atomic.rmw32.sub_u"] ++ bs) instr
  | abbrev_i32_atomic_rmw_and {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 4 bs memarg →
      Spec.Tplaininstr_ I (["i32.atomic.rmw.and", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["i32.atomic.rmw.and"] ++ bs) instr
  | abbrev_i64_atomic_rmw_and {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 8 bs memarg →
      Spec.Tplaininstr_ I (["i64.atomic.rmw.and", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["i64.atomic.rmw.and"] ++ bs) instr
  | abbrev_i32_atomic_rmw8_and_u {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 1 bs memarg →
      Spec.Tplaininstr_ I (["i32.atomic.rmw8.and_u", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["i32.atomic.rmw8.and_u"] ++ bs) instr
  | abbrev_i32_atomic_rmw16_and_u {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 2 bs memarg →
      Spec.Tplaininstr_ I (["i32.atomic.rmw16.and_u", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["i32.atomic.rmw16.and_u"] ++ bs) instr
  | abbrev_i64_atomic_rmw8_and_u {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 1 bs memarg →
      Spec.Tplaininstr_ I (["i64.atomic.rmw8.and_u", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["i64.atomic.rmw8.and_u"] ++ bs) instr
  | abbrev_i64_atomic_rmw16_and_u {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 2 bs memarg →
      Spec.Tplaininstr_ I (["i64.atomic.rmw16.and_u", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["i64.atomic.rmw16.and_u"] ++ bs) instr
  | abbrev_i64_atomic_rmw32_and_u {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 4 bs memarg →
      Spec.Tplaininstr_ I (["i64.atomic.rmw32.and_u", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["i64.atomic.rmw32.and_u"] ++ bs) instr
  | abbrev_i32_atomic_rmw_or {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 4 bs memarg →
      Spec.Tplaininstr_ I (["i32.atomic.rmw.or", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["i32.atomic.rmw.or"] ++ bs) instr
  | abbrev_i64_atomic_rmw_or {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 8 bs memarg →
      Spec.Tplaininstr_ I (["i64.atomic.rmw.or", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["i64.atomic.rmw.or"] ++ bs) instr
  | abbrev_i32_atomic_rmw8_or_u {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 1 bs memarg →
      Spec.Tplaininstr_ I (["i32.atomic.rmw8.or_u", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["i32.atomic.rmw8.or_u"] ++ bs) instr
  | abbrev_i32_atomic_rmw16_or_u {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 2 bs memarg →
      Spec.Tplaininstr_ I (["i32.atomic.rmw16.or_u", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["i32.atomic.rmw16.or_u"] ++ bs) instr
  | abbrev_i64_atomic_rmw8_or_u {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 1 bs memarg →
      Spec.Tplaininstr_ I (["i64.atomic.rmw8.or_u", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["i64.atomic.rmw8.or_u"] ++ bs) instr
  | abbrev_i64_atomic_rmw16_or_u {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 2 bs memarg →
      Spec.Tplaininstr_ I (["i64.atomic.rmw16.or_u", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["i64.atomic.rmw16.or_u"] ++ bs) instr
  | abbrev_i64_atomic_rmw32_or_u {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 4 bs memarg →
      Spec.Tplaininstr_ I (["i64.atomic.rmw32.or_u", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["i64.atomic.rmw32.or_u"] ++ bs) instr
  | abbrev_i32_atomic_rmw_xor {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 4 bs memarg →
      Spec.Tplaininstr_ I (["i32.atomic.rmw.xor", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["i32.atomic.rmw.xor"] ++ bs) instr
  | abbrev_i64_atomic_rmw_xor {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 8 bs memarg →
      Spec.Tplaininstr_ I (["i64.atomic.rmw.xor", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["i64.atomic.rmw.xor"] ++ bs) instr
  | abbrev_i32_atomic_rmw8_xor_u {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 1 bs memarg →
      Spec.Tplaininstr_ I (["i32.atomic.rmw8.xor_u", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["i32.atomic.rmw8.xor_u"] ++ bs) instr
  | abbrev_i32_atomic_rmw16_xor_u {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 2 bs memarg →
      Spec.Tplaininstr_ I (["i32.atomic.rmw16.xor_u", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["i32.atomic.rmw16.xor_u"] ++ bs) instr
  | abbrev_i64_atomic_rmw8_xor_u {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 1 bs memarg →
      Spec.Tplaininstr_ I (["i64.atomic.rmw8.xor_u", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["i64.atomic.rmw8.xor_u"] ++ bs) instr
  | abbrev_i64_atomic_rmw16_xor_u {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 2 bs memarg →
      Spec.Tplaininstr_ I (["i64.atomic.rmw16.xor_u", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["i64.atomic.rmw16.xor_u"] ++ bs) instr
  | abbrev_i64_atomic_rmw32_xor_u {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 4 bs memarg →
      Spec.Tplaininstr_ I (["i64.atomic.rmw32.xor_u", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["i64.atomic.rmw32.xor_u"] ++ bs) instr
  | abbrev_i32_atomic_rmw_xchg {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 4 bs memarg →
      Spec.Tplaininstr_ I (["i32.atomic.rmw.xchg", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["i32.atomic.rmw.xchg"] ++ bs) instr
  | abbrev_i64_atomic_rmw_xchg {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 8 bs memarg →
      Spec.Tplaininstr_ I (["i64.atomic.rmw.xchg", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["i64.atomic.rmw.xchg"] ++ bs) instr
  | abbrev_i32_atomic_rmw8_xchg_u {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 1 bs memarg →
      Spec.Tplaininstr_ I (["i32.atomic.rmw8.xchg_u", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["i32.atomic.rmw8.xchg_u"] ++ bs) instr
  | abbrev_i32_atomic_rmw16_xchg_u {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 2 bs memarg →
      Spec.Tplaininstr_ I (["i32.atomic.rmw16.xchg_u", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["i32.atomic.rmw16.xchg_u"] ++ bs) instr
  | abbrev_i64_atomic_rmw8_xchg_u {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 1 bs memarg →
      Spec.Tplaininstr_ I (["i64.atomic.rmw8.xchg_u", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["i64.atomic.rmw8.xchg_u"] ++ bs) instr
  | abbrev_i64_atomic_rmw16_xchg_u {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 2 bs memarg →
      Spec.Tplaininstr_ I (["i64.atomic.rmw16.xchg_u", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["i64.atomic.rmw16.xchg_u"] ++ bs) instr
  | abbrev_i64_atomic_rmw32_xchg_u {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 4 bs memarg →
      Spec.Tplaininstr_ I (["i64.atomic.rmw32.xchg_u", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["i64.atomic.rmw32.xchg_u"] ++ bs) instr
  | abbrev_i32_atomic_rmw_cmpxchg {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 4 bs memarg →
      Spec.Tplaininstr_ I (["i32.atomic.rmw.cmpxchg", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["i32.atomic.rmw.cmpxchg"] ++ bs) instr
  | abbrev_i64_atomic_rmw_cmpxchg {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 8 bs memarg →
      Spec.Tplaininstr_ I (["i64.atomic.rmw.cmpxchg", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["i64.atomic.rmw.cmpxchg"] ++ bs) instr
  | abbrev_i32_atomic_rmw8_cmpxchg_u {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 1 bs memarg →
      Spec.Tplaininstr_ I (["i32.atomic.rmw8.cmpxchg_u", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["i32.atomic.rmw8.cmpxchg_u"] ++ bs) instr
  | abbrev_i32_atomic_rmw16_cmpxchg_u {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 2 bs memarg →
      Spec.Tplaininstr_ I (["i32.atomic.rmw16.cmpxchg_u", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["i32.atomic.rmw16.cmpxchg_u"] ++ bs) instr
  | abbrev_i64_atomic_rmw8_cmpxchg_u {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 1 bs memarg →
      Spec.Tplaininstr_ I (["i64.atomic.rmw8.cmpxchg_u", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["i64.atomic.rmw8.cmpxchg_u"] ++ bs) instr
  | abbrev_i64_atomic_rmw16_cmpxchg_u {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 2 bs memarg →
      Spec.Tplaininstr_ I (["i64.atomic.rmw16.cmpxchg_u", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["i64.atomic.rmw16.cmpxchg_u"] ++ bs) instr
  | abbrev_i64_atomic_rmw32_cmpxchg_u {I : IdCtxt} {bs : List String} {memarg : MemArg} {instr : Instr} :
      Spec.Tmemarg_ 4 bs memarg →
      Spec.Tplaininstr_ I (["i64.atomic.rmw32.cmpxchg_u", "0"] ++ bs) instr →
      Spec.Tplaininstr_ I (["i64.atomic.rmw32.cmpxchg_u"] ++ bs) instr

mutual
/-- `Tfoldedinstr_` -/
inductive Spec.Tfoldedinstr_ : (I : IdCtxt) → List String → List Instr → Prop where
  | abbrev_plaininstr {I : IdCtxt} {bs : List String} {instr : Instr} {bs_1 : List String} {instrs instrs_1 : List Instr} :
      Spec.Tplaininstr_ I bs instr →
      Spec.Tinstrs_ I bs_1 instrs →
      Spec.Tinstrs_ I (bs_1 ++ bs) instrs_1 →
      Spec.Tfoldedinstr_ I (["("] ++ bs ++ bs_1 ++ [")"]) instrs_1
  | abbrev_block {I I' : IdCtxt} {bs : List String} {v : (Option Name) × IdCtxt} {bs_1 : List String}
      {blocktype : BlockType} {bs_2 : List String} {instrs instrs_1 : List Instr} :
      Spec.Tlabel_ I bs v →
      Spec.Tblocktype_ I bs_1 blocktype →
      Spec.Tinstrs_ I' bs_2 instrs →
      Spec.Tinstrs_ I (["block"] ++ bs ++ bs_1 ++ bs_2 ++ ["end"]) instrs_1 →
      Spec.Tfoldedinstr_ I (["(", "block"] ++ bs ++ bs_1 ++ bs_2 ++ [")"]) instrs_1
  | abbrev_loop {I I' : IdCtxt} {bs : List String} {v : (Option Name) × IdCtxt} {bs_1 : List String}
      {blocktype : BlockType} {bs_2 : List String} {instrs instrs_1 : List Instr} :
      Spec.Tlabel_ I bs v →
      Spec.Tblocktype_ I bs_1 blocktype →
      Spec.Tinstrs_ I' bs_2 instrs →
      Spec.Tinstrs_ I (["loop"] ++ bs ++ bs_1 ++ bs_2 ++ ["end"]) instrs_1 →
      Spec.Tfoldedinstr_ I (["(", "loop"] ++ bs ++ bs_1 ++ bs_2 ++ [")"]) instrs_1
  | abbrev_if {I : IdCtxt} {in_1s : List Instr} {I' : IdCtxt} {in_2s? : Option (List Instr)} {bs : List String}
      {v : (Option Name) × IdCtxt} {bs_1 : List String} {blocktype : BlockType} {bs_2s : List (List String)}
      {instrss : List (List Instr)} {bs_3 : List String} {bs_4? : Option (List String)} {instrs_1 : List Instr} :
      Spec.Tlabel_ I bs v →
      Spec.Tblocktype_ I bs_1 blocktype →
      bs_2s.length = instrss.length →
      (∀ bs_2 instrs, (bs_2, instrs) ∈ List.zip bs_2s instrss → Spec.Tfoldedinstr_ I bs_2 instrs) →
      Spec.Tinstrs_ I' bs_3 in_1s →
      in_2s?.isSome = bs_4?.isSome →
      (∀ in_2s bs_4, (in_2s, bs_4) ∈ zip? in_2s? bs_4? → Spec.Tinstrs_ I' bs_4 in_2s) →
      Spec.Tinstrs_ I (bs_2s.flatten ++ ["if"] ++ bs ++ bs_1 ++ bs_3 ++ (bs_4?.map fun bs_6 => ["else"] ++ bs_6).getD [] ++ ["end"]) instrs_1 →
      Spec.Tfoldedinstr_ I (["(", "if"] ++ bs ++ bs_1 ++ bs_2s.flatten ++ ["(", "then"] ++ bs_3 ++ [")"] ++ (bs_4?.map fun bs_4 => ["(", "else"] ++ bs_4 ++ [")"]).getD [] ++ [")"]) instrs_1
  | abbrev_try {I : IdCtxt} {in_1s : List Instr} {I' : IdCtxt} {in_2ss : List (List Instr)} {bs : List String}
      {v : (Option Name) × IdCtxt} {bs_1 : List String} {blocktype : BlockType} {bs_2 : List String}
      {bs_3s : List (List String)} {tagidxs : List TagIdx} {bs_4s : List (List String)} {instrs : List Instr} :
      Spec.Tlabel_ I bs v →
      Spec.Tblocktype_ I bs_1 blocktype →
      Spec.Tinstrs_ I' bs_2 in_1s →
      in_2ss.length = bs_3s.length →
      in_2ss.length = tagidxs.length →
      in_2ss.length = bs_4s.length →
      (∀ bs_3 tagidx, (bs_3, tagidx) ∈ List.zip bs_3s tagidxs → Spec.Ttagidx_ I bs_3 tagidx) →
      (∀ in_2s bs_4, (in_2s, bs_4) ∈ List.zip in_2ss bs_4s → Spec.Tinstrs_ I' bs_4 in_2s) →
      Spec.Tinstrs_ I (["try"] ++ bs ++ bs_1 ++ bs_2 ++ ((List.zip bs_3s bs_4s).map fun (bs_5, bs_6) => ["catch"] ++ bs_5 ++ bs_6).flatten ++ ["end"]) instrs →
      Spec.Tfoldedinstr_ I (["(", "try"] ++ bs ++ bs_1 ++ ["(", "do"] ++ bs_2 ++ [")"] ++ ((List.zip bs_3s bs_4s).map fun (bs_3, bs_4) => ["(", "catch"] ++ bs_3 ++ bs_4 ++ [")"]).flatten ++ [")"]) instrs
  | abbrev_try_2 {I : IdCtxt} {in_1s : List Instr} {I' : IdCtxt} {in_2ss : List (List Instr)} {in_3s : List Instr}
      {bs : List String} {v : (Option Name) × IdCtxt} {bs_1 : List String} {blocktype : BlockType} {bs_2 : List String}
      {bs_3s : List (List String)} {tagidxs : List TagIdx} {bs_4s : List (List String)} {bs_5 : List String}
      {instrs : List Instr} :
      Spec.Tlabel_ I bs v →
      Spec.Tblocktype_ I bs_1 blocktype →
      Spec.Tinstrs_ I' bs_2 in_1s →
      in_2ss.length = bs_3s.length →
      in_2ss.length = tagidxs.length →
      in_2ss.length = bs_4s.length →
      (∀ bs_3 tagidx, (bs_3, tagidx) ∈ List.zip bs_3s tagidxs → Spec.Ttagidx_ I bs_3 tagidx) →
      (∀ in_2s bs_4, (in_2s, bs_4) ∈ List.zip in_2ss bs_4s → Spec.Tinstrs_ I' bs_4 in_2s) →
      Spec.Tinstrs_ I' bs_5 in_3s →
      Spec.Tinstrs_ I (["try"] ++ bs ++ bs_1 ++ bs_2 ++ ((List.zip bs_3s bs_4s).map fun (bs_6, bs_7) => ["catch"] ++ bs_6 ++ bs_7).flatten ++ ["catch_all"] ++ bs_5 ++ ["end"]) instrs →
      Spec.Tfoldedinstr_ I (["(", "try"] ++ bs ++ bs_1 ++ ["(", "do"] ++ bs_2 ++ [")"] ++ ((List.zip bs_3s bs_4s).map fun (bs_3, bs_4) => ["(", "catch"] ++ bs_3 ++ bs_4 ++ [")"]).flatten ++ ["(", "catch_all"] ++ bs_5 ++ [")", ")"]) instrs
  | abbrev_try_3 {I I' : IdCtxt} {bs : List String} {v : (Option Name) × IdCtxt} {bs_1 : List String}
      {blocktype : BlockType} {bs_2 : List String} {instrs : List Instr} {bs_3 : List String} {labelidx : LabelIdx}
      {instrs_1 : List Instr} :
      Spec.Tlabel_ I bs v →
      Spec.Tblocktype_ I bs_1 blocktype →
      Spec.Tinstrs_ I' bs_2 instrs →
      Spec.Tlabelidx_ I bs_3 labelidx →
      Spec.Tinstrs_ I (["try"] ++ bs ++ bs_1 ++ bs_2 ++ ["delegate"] ++ bs_3) instrs_1 →
      Spec.Tfoldedinstr_ I (["(", "try"] ++ bs ++ bs_1 ++ ["(", "do"] ++ bs_2 ++ [")", "(", "delegate"] ++ bs_3 ++ [")", ")"]) instrs_1
  | abbrev_try_table {I I' : IdCtxt} {bs : List String} {v : (Option Name) × IdCtxt} {bs_1 : List String}
      {blocktype : BlockType} {bs_2s : List (List String)} {catch_s : List Catch} {bs_3 : List String}
      {instrs instrs_1 : List Instr} :
      Spec.Tlabel_ I bs v →
      Spec.Tblocktype_ I bs_1 blocktype →
      bs_2s.length = catch_s.length →
      (∀ bs_2 catch_, (bs_2, catch_) ∈ List.zip bs_2s catch_s → Spec.Tcatch_ I bs_2 catch_) →
      Spec.Tinstrs_ I' bs_3 instrs →
      Spec.Tinstrs_ I (["try_table"] ++ bs ++ bs_1 ++ bs_2s.flatten ++ bs_3 ++ ["end"]) instrs_1 →
      Spec.Tfoldedinstr_ I (["(", "try_table"] ++ bs ++ bs_1 ++ bs_2s.flatten ++ bs_3 ++ [")"]) instrs_1

/-- `Tinstr_` -/
inductive Spec.Tinstr_ : (I : IdCtxt) → List String → Instr → Prop where
  | plaininstr {I : IdCtxt} {in_ : Instr} {bs : List String} :
      Spec.Tplaininstr_ I bs in_ →
      Spec.Tinstr_ I bs in_
  | blockinstr {I : IdCtxt} {in_ : Instr} {bs : List String} :
      Spec.Tblockinstr_ I bs in_ →
      Spec.Tinstr_ I bs in_

/-- `Tinstrs_` -/
inductive Spec.Tinstrs_ : (I : IdCtxt) → List String → List Instr → Prop where
  | instr {I : IdCtxt} {ins : List Instr} {bss : List (List String)} :
      ins.length = bss.length →
      (∀ instr bs, (instr, bs) ∈ List.zip ins bss → Spec.Tinstr_ I bs instr) →
      Spec.Tinstrs_ I bss.flatten ins
  | instrs {I : IdCtxt} {in_1s in_2s : List Instr} {bs bs_1 : List String} :
      Spec.Tfoldedinstr_ I bs in_1s →
      Spec.Tinstrs_ I bs_1 in_2s →
      Spec.Tinstrs_ I (bs ++ bs_1) (in_1s ++ in_2s)
  | instrs_2 {I : IdCtxt} {in_ : Instr} {in_2s : List Instr} {bs bs_1 : List String} :
      Spec.Tinstr_ I bs in_ →
      Spec.Tinstrs_ I bs_1 in_2s →
      Spec.Tinstrs_ I (bs ++ bs_1) ([in_] ++ in_2s)

/-- `Tblockinstr_` -/
inductive Spec.Tblockinstr_ : (I : IdCtxt) → List String → Instr → Prop where
  | BLOCK {I : IdCtxt} {bt : BlockType} {ins : List Instr} {id? : Option Name} {I' : IdCtxt} {id'? : Option Name}
      {bs bs_1 bs_2 : List String} {bs_3? : Option (List String)} :
      Spec.Tlabel_ I bs (id?, I') →
      Spec.Tblocktype_ I bs_1 bt →
      Spec.Tinstrs_ I' bs_2 ins →
      id'?.isSome = bs_3?.isSome →
      (∀ name bs_3, (name, bs_3) ∈ zip? id'? bs_3? → Lexeme Spec.Tid bs_3 name) →
      id'? = none ∨ id'? = id? →
      Spec.Tblockinstr_ I (["block"] ++ bs ++ bs_1 ++ bs_2 ++ ["end"] ++ bs_3?.getD []) (Instr.BLOCK bt ins)
  | LOOP {I : IdCtxt} {bt : BlockType} {ins : List Instr} {id? : Option Name} {I' : IdCtxt} {id'? : Option Name}
      {bs bs_1 bs_2 : List String} {bs_3? : Option (List String)} :
      Spec.Tlabel_ I bs (id?, I') →
      Spec.Tblocktype_ I bs_1 bt →
      Spec.Tinstrs_ I' bs_2 ins →
      id'?.isSome = bs_3?.isSome →
      (∀ name bs_3, (name, bs_3) ∈ zip? id'? bs_3? → Lexeme Spec.Tid bs_3 name) →
      id'? = none ∨ id'? = id? →
      Spec.Tblockinstr_ I (["loop"] ++ bs ++ bs_1 ++ bs_2 ++ ["end"] ++ bs_3?.getD []) (Instr.LOOP bt ins)
  | IF_ELSE {I : IdCtxt} {bt : BlockType} {in_1s in_2s : List Instr} {id? : Option Name} {I' : IdCtxt}
      {id_1? id_2? : Option Name} {bs bs_1 bs_2 : List String} {bs_3? : Option (List String)} {bs_4 : List String}
      {bs_5? : Option (List String)} :
      Spec.Tlabel_ I bs (id?, I') →
      Spec.Tblocktype_ I bs_1 bt →
      Spec.Tinstrs_ I' bs_2 in_1s →
      id_1?.isSome = bs_3?.isSome →
      (∀ name bs_3, (name, bs_3) ∈ zip? id_1? bs_3? → Lexeme Spec.Tid bs_3 name) →
      Spec.Tinstrs_ I' bs_4 in_2s →
      id_2?.isSome = bs_5?.isSome →
      (∀ name_1 bs_5, (name_1, bs_5) ∈ zip? id_2? bs_5? → Lexeme Spec.Tid bs_5 name_1) →
      id_1? = none ∨ id_1? = id? →
      id_2? = none ∨ id_2? = id? →
      Spec.Tblockinstr_ I (["if"] ++ bs ++ bs_1 ++ bs_2 ++ ["else"] ++ bs_3?.getD [] ++ bs_4 ++ ["end"] ++ bs_5?.getD []) (Instr.IF_ELSE bt in_1s in_2s)
  | TRY_CATCH {I : IdCtxt} {bt : BlockType} {ins : List Instr} {in_2ss : List (List Instr)} {xs : List Idx}
      {id? : Option Name} {I' : IdCtxt} {id_1?s : List (Option Name)} {id_2? : Option Name} {bs bs_1 bs_2 : List String}
      {bs_3?s : List (Option (List String))} {bs_4s bs_5s : List (List String)} {bs_6? : Option (List String)} :
      Spec.Tlabel_ I bs (id?, I') →
      Spec.Tblocktype_ I bs_1 bt →
      Spec.Tinstrs_ I' bs_2 ins →
      id_1?s.length = in_2ss.length →
      id_1?s.length = xs.length →
      id_1?s.length = bs_3?s.length →
      id_1?s.length = bs_4s.length →
      id_1?s.length = bs_5s.length →
      (∀ id_1? bs_3?, (id_1?, bs_3?) ∈ List.zip id_1?s bs_3?s → id_1?.isSome = bs_3?.isSome) →
      (∀ id_1? bs_3?, (id_1?, bs_3?) ∈ List.zip id_1?s bs_3?s → (∀ name bs_3, (name, bs_3) ∈ zip? id_1? bs_3? → Lexeme Spec.Tid bs_3 name)) →
      (∀ x bs_4, (x, bs_4) ∈ List.zip xs bs_4s → Spec.Ttagidx_ I bs_4 x) →
      (∀ in_2s bs_5, (in_2s, bs_5) ∈ List.zip in_2ss bs_5s → Spec.Tinstrs_ I' bs_5 in_2s) →
      id_2?.isSome = bs_6?.isSome →
      (∀ name_1 bs_6, (name_1, bs_6) ∈ zip? id_2? bs_6? → Lexeme Spec.Tid bs_6 name_1) →
      (∀ id_1?_1 ∈ id_1?s, id_1?_1 = none ∨ id_1?_1 = id?) →
      id_2? = none ∨ id_2? = id? →
      in_2ss.length = xs.length →
      Spec.Tblockinstr_ I (["try"] ++ bs ++ bs_1 ++ bs_2 ++ ((List.zip bs_3?s (List.zip bs_4s bs_5s)).map fun (bs_3?, bs_4, bs_5) => ["catch"] ++ bs_3?.getD [] ++ bs_4 ++ bs_5).flatten ++ ["end"] ++ bs_6?.getD []) (Instr.TRY bt ins ((List.zip in_2ss xs).map fun (in_2s_1, x_1) => Clause.CATCH x_1 in_2s_1))
  | TRY_CATCH_CATCH_ALL {I : IdCtxt} {bt : BlockType} {ins : List Instr} {in_2ss : List (List Instr)} {xs : List Idx}
      {in_3s : List Instr} {id? : Option Name} {I' : IdCtxt} {id_1?s : List (Option Name)} {id_3? id_2? : Option Name}
      {bs bs_1 bs_2 : List String} {bs_3?s : List (Option (List String))} {bs_4s bs_5s : List (List String)}
      {bs_6? : Option (List String)} {bs_7 : List String} {bs_8? : Option (List String)} :
      Spec.Tlabel_ I bs (id?, I') →
      Spec.Tblocktype_ I bs_1 bt →
      Spec.Tinstrs_ I' bs_2 ins →
      id_1?s.length = in_2ss.length →
      id_1?s.length = xs.length →
      id_1?s.length = bs_3?s.length →
      id_1?s.length = bs_4s.length →
      id_1?s.length = bs_5s.length →
      (∀ id_1? bs_3?, (id_1?, bs_3?) ∈ List.zip id_1?s bs_3?s → id_1?.isSome = bs_3?.isSome) →
      (∀ id_1? bs_3?, (id_1?, bs_3?) ∈ List.zip id_1?s bs_3?s → (∀ name bs_3, (name, bs_3) ∈ zip? id_1? bs_3? → Lexeme Spec.Tid bs_3 name)) →
      (∀ x bs_4, (x, bs_4) ∈ List.zip xs bs_4s → Spec.Ttagidx_ I bs_4 x) →
      (∀ in_2s bs_5, (in_2s, bs_5) ∈ List.zip in_2ss bs_5s → Spec.Tinstrs_ I' bs_5 in_2s) →
      id_3?.isSome = bs_6?.isSome →
      (∀ name_1 bs_6, (name_1, bs_6) ∈ zip? id_3? bs_6? → Lexeme Spec.Tid bs_6 name_1) →
      Spec.Tinstrs_ I' bs_7 in_3s →
      id_2?.isSome = bs_8?.isSome →
      (∀ name_2 bs_8, (name_2, bs_8) ∈ zip? id_2? bs_8? → Lexeme Spec.Tid bs_8 name_2) →
      (∀ id_1?_1 ∈ id_1?s, id_1?_1 = none ∨ id_1?_1 = id?) →
      id_2? = none ∨ id_2? = id? →
      id_3? = none ∨ id_3? = id? →
      in_2ss.length = xs.length →
      Spec.Tblockinstr_ I (["try"] ++ bs ++ bs_1 ++ bs_2 ++ ((List.zip bs_3?s (List.zip bs_4s bs_5s)).map fun (bs_3?, bs_4, bs_5) => ["catch"] ++ bs_3?.getD [] ++ bs_4 ++ bs_5).flatten ++ ["catch_all"] ++ bs_6?.getD [] ++ bs_7 ++ ["end"] ++ bs_8?.getD []) (Instr.TRY bt ins (((List.zip in_2ss xs).map fun (in_2s_1, x_1) => Clause.CATCH x_1 in_2s_1) ++ [Clause.CATCH_ALL in_3s]))
  | TRY_DELEGATE {I : IdCtxt} {bt : BlockType} {ins : List Instr} {l : LabelIdx} {id? : Option Name} {I' : IdCtxt}
      {id_2? : Option Name} {bs bs_1 bs_2 : List String} {bs_3? : Option (List String)} {bs_4 : List String} :
      Spec.Tlabel_ I bs (id?, I') →
      Spec.Tblocktype_ I bs_1 bt →
      Spec.Tinstrs_ I' bs_2 ins →
      id_2?.isSome = bs_3?.isSome →
      (∀ name bs_3, (name, bs_3) ∈ zip? id_2? bs_3? → Lexeme Spec.Tid bs_3 name) →
      Spec.Tlabelidx_ I bs_4 l →
      id_2? = none ∨ id_2? = id? →
      Spec.Tblockinstr_ I (["try"] ++ bs ++ bs_1 ++ bs_2 ++ ["delegate"] ++ bs_3?.getD [] ++ bs_4) (Instr.TRY_DELEGATE bt ins l)
  | TRY_TABLE {I : IdCtxt} {bt : BlockType} {cs : List Catch} {ins : List Instr} {id? : Option Name} {I' : IdCtxt}
      {id'? : Option Name} {bs bs_1 : List String} {bs_2s : List (List String)} {bs_3 : List String}
      {bs_4? : Option (List String)} :
      Spec.Tlabel_ I bs (id?, I') →
      Spec.Tblocktype_ I bs_1 bt →
      cs.length = bs_2s.length →
      (∀ catch_ bs_2, (catch_, bs_2) ∈ List.zip cs bs_2s → Spec.Tcatch_ I bs_2 catch_) →
      Spec.Tinstrs_ I' bs_3 ins →
      id'?.isSome = bs_4?.isSome →
      (∀ name bs_4, (name, bs_4) ∈ zip? id'? bs_4? → Lexeme Spec.Tid bs_4 name) →
      id'? = none ∨ id'? = id? →
      Spec.Tblockinstr_ I (["try_table"] ++ bs ++ bs_1 ++ bs_2s.flatten ++ bs_3 ++ ["end"] ++ bs_4?.getD []) (Instr.TRY_TABLE bt cs ins)
  | abbrev_if {I I' : IdCtxt} {bs : List String} {v : (Option Name) × IdCtxt} {bs_1 : List String}
      {blocktype : BlockType} {bs_2 : List String} {instrs : List Instr} {bs_3? : Option (List String)}
      {name? : Option Name} {instr : Instr} :
      Spec.Tlabel_ I bs v →
      Spec.Tblocktype_ I bs_1 blocktype →
      Spec.Tinstrs_ I' bs_2 instrs →
      bs_3?.isSome = name?.isSome →
      (∀ bs_3 name, (bs_3, name) ∈ zip? bs_3? name? → Lexeme Spec.Tid bs_3 name) →
      Spec.Tblockinstr_ I (["if"] ++ bs ++ bs_1 ++ bs_2 ++ ["else", "end"] ++ bs_3?.getD []) instr →
      Spec.Tblockinstr_ I (["if"] ++ bs ++ bs_1 ++ bs_2 ++ ["end"] ++ bs_3?.getD []) instr
end

/-- `Texpr_` -/
inductive Spec.Texpr_ : (I : IdCtxt) → List String → Expr → Prop where
  | mk {I : IdCtxt} {ins : List Instr} {bs : List String} :
      Spec.Tinstrs_ I bs ins →
      Spec.Texpr_ I bs ins

end Wasm
