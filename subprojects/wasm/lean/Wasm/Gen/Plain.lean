import Wasm.Text.Plain

/-!
The plain instructions of the grammar are those of the rows and those that are read by hand.
Generated from the productions of `Tplaininstr_` in the WebAssembly specification. Do not edit.
-/

set_option maxRecDepth 8000
set_option linter.unusedVariables false

namespace Wasm.Text

variable {I : IdCtxt}

theorem in_0 {w : String} {row : Row} (k : Nat) (h : rows_0[k]? = some (w, row)) : rowOf[w]? = some row := by
  have := List.mem_of_getElem? h
  exact row_of (by unfold plainRows; simp [this])

theorem sound_0 : AllSound I rows_0 :=
  .cons (.alone .UNREACHABLE) (
  .cons (.alone .NOP) (
  .cons (.alone .DROP) (
  .cons (.index rfl .BR) (
  .cons (.index rfl .BR_IF) (
  .cons (.index rfl .BR_ON_NULL) (
  .cons (.index rfl .BR_ON_NON_NULL) (
  .cons (.index rfl .CALL) (
  .cons (.index rfl .CALL_REF_IDX) (
  .cons (.alone .RETURN) (
  .cons (.index rfl .RETURN_CALL) (
  .cons (.index rfl .RETURN_CALL_REF_IDX) (
  .cons (.index rfl .THROW) (
  .cons (.index rfl .RETHROW) (
  .cons (.alone .THROW_REF) (
  .cons (.index rfl .LOCAL_GET) (
  .cons (.index rfl .LOCAL_SET) (
  .cons (.index rfl .LOCAL_TEE) (
  .cons (.index rfl .GLOBAL_GET) (
  .cons (.index rfl .GLOBAL_SET) (
  .cons (.index_or_none .TABLE_GET .abbrev_table_get) (
  .cons (.index_or_none .TABLE_SET .abbrev_table_set) (
  .cons (.index_or_none .TABLE_SIZE .abbrev_table_size) (
  .cons (.index_or_none .TABLE_GROW .abbrev_table_grow) (
  .cons (.index_or_none .TABLE_FILL .abbrev_table_fill) (
  .cons (.copy .TABLE_COPY .abbrev_table_copy) (
  .cons (.init (by decide) .TABLE_INIT .abbrev_table_init) (
  .cons (.index rfl .ELEM_DROP) (
  .cons (.memory .LOAD_I32 .abbrev_i32_load) (
  .cons (.memory .LOAD_I64 .abbrev_i64_load) (
  .cons (.memory .LOAD_F32 .abbrev_f32_load) (
  .cons (.memory .LOAD_F64 .abbrev_f64_load) (
  .cons (.memory (.LOAD_I32_8_S (by decide +kernel) (by decide +kernel)) .abbrev_i32_load8_s) (
  .cons (.memory (.LOAD_I32_8_U (by decide +kernel) (by decide +kernel)) .abbrev_i32_load8_u) (
  .cons (.memory (.LOAD_I32_16_S (by decide +kernel) (by decide +kernel)) .abbrev_i32_load16_s) (
  .cons (.memory (.LOAD_I32_16_U (by decide +kernel) (by decide +kernel)) .abbrev_i32_load16_u) (
  .cons (.memory (.LOAD_I64_8_S (by decide +kernel) (by decide +kernel)) .abbrev_i64_load8_s) (
  .cons (.memory (.LOAD_I64_8_U (by decide +kernel) (by decide +kernel)) .abbrev_i64_load8_u) (
  .cons (.memory (.LOAD_I64_16_S (by decide +kernel) (by decide +kernel)) .abbrev_i64_load16_s) (
  .cons (.memory (.LOAD_I64_16_U (by decide +kernel) (by decide +kernel)) .abbrev_i64_load16_u) (
  .cons (.memory (.LOAD_I64_32_S (by decide +kernel) (by decide +kernel)) .abbrev_i64_load32_s) (
  .cons (.memory (.LOAD_I64_32_U (by decide +kernel) (by decide +kernel)) .abbrev_i64_load32_u) (
  .cons (.memory .VLOAD_V128 .abbrev_v128_load) (
  .cons (.memory (.VLOAD_V128_SHAPE_X_8_8_S (by decide +kernel) (by decide +kernel) (by decide +kernel)) .abbrev_v128_load8x8_s) (
  .cons (.memory (.VLOAD_V128_SHAPE_X_8_8_U (by decide +kernel) (by decide +kernel) (by decide +kernel)) .abbrev_v128_load8x8_u) (
  .cons (.memory (.VLOAD_V128_SHAPE_X_16_4_S (by decide +kernel) (by decide +kernel) (by decide +kernel)) .abbrev_v128_load16x4_s) (
  .cons (.memory (.VLOAD_V128_SHAPE_X_16_4_U (by decide +kernel) (by decide +kernel) (by decide +kernel)) .abbrev_v128_load16x4_u) (
  .cons (.memory (.VLOAD_V128_SHAPE_X_32_2_S (by decide +kernel) (by decide +kernel) (by decide +kernel)) .abbrev_v128_load32x2_s) (
  .cons (.memory (.VLOAD_V128_SHAPE_X_32_2_U (by decide +kernel) (by decide +kernel) (by decide +kernel)) .abbrev_v128_load32x2_u) (
  .cons (.memory (.VLOAD_V128_SPLAT_8 (by decide +kernel)) .abbrev_v128_load8_splat) (
  .cons (.memory (.VLOAD_V128_SPLAT_16 (by decide +kernel)) .abbrev_v128_load16_splat) (
  .cons (.memory (.VLOAD_V128_SPLAT_32 (by decide +kernel)) .abbrev_v128_load32_splat) (
  .cons (.memory (.VLOAD_V128_SPLAT_64 (by decide +kernel)) .abbrev_v128_load64_splat) (
  .cons (.memory (.VLOAD_V128_ZERO_32 (by decide +kernel) (by decide +kernel)) .abbrev_v128_load32_zero) (
  .cons (.memory (.VLOAD_V128_ZERO_64 (by decide +kernel) (by decide +kernel)) .abbrev_v128_load64_zero) (
  .cons (.memoryLane (.VLOAD_LANE_V128_8 (by decide +kernel)) .abbrev_v128_load8_lane) (
  .cons (.memoryLane (.VLOAD_LANE_V128_16 (by decide +kernel)) .abbrev_v128_load16_lane) (
  .cons (.memoryLane (.VLOAD_LANE_V128_32 (by decide +kernel)) .abbrev_v128_load32_lane) (
  .cons (.memoryLane (.VLOAD_LANE_V128_64 (by decide +kernel)) .abbrev_v128_load64_lane) (
  .cons (.memory .STORE_I32 .abbrev_i32_store) (
  .cons (.memory .STORE_I64 .abbrev_i64_store) (
  .cons (.memory .STORE_F32 .abbrev_f32_store) (
  .cons (.memory .STORE_F64 .abbrev_f64_store) (
  .cons (.memory (.STORE_I32_8 (by decide +kernel) (by decide +kernel)) .abbrev_i32_store8) (
  .cons (.memory (.STORE_I32_16 (by decide +kernel) (by decide +kernel)) .abbrev_i32_store16) (
  .cons (.memory (.STORE_I64_8 (by decide +kernel) (by decide +kernel)) .abbrev_i64_store8) (
  .cons (.memory (.STORE_I64_16 (by decide +kernel) (by decide +kernel)) .abbrev_i64_store16) (
  .cons (.memory (.STORE_I64_32 (by decide +kernel) (by decide +kernel)) .abbrev_i64_store32) (
  .cons (.memory .VSTORE_V128 .abbrev_v128_store) (
  .cons (.memoryLane (.VSTORE_LANE_V128_8 (by decide +kernel)) .abbrev_v128_store8_lane) (
  .cons (.memoryLane (.VSTORE_LANE_V128_16 (by decide +kernel)) .abbrev_v128_store16_lane) (
  .cons (.memoryLane (.VSTORE_LANE_V128_32 (by decide +kernel)) .abbrev_v128_store32_lane) (
  .cons (.memoryLane (.VSTORE_LANE_V128_64 (by decide +kernel)) .abbrev_v128_store64_lane) (
  .cons (.index_or_none .MEMORY_SIZE .abbrev_memory_size) (
  .cons (.index_or_none .MEMORY_GROW .abbrev_memory_grow) (
  .cons (.index_or_none .MEMORY_FILL .abbrev_memory_fill) (
  .cons (.copy .MEMORY_COPY .abbrev_memory_copy) (
  .cons (.init (by decide) .MEMORY_INIT .abbrev_memory_init) (
  .cons (.memory .MEMORY_NOTIFY .abbrev_memory_atomic_notify) (
  .cons (.memory .MEMORY_WAIT_I32 .abbrev_memory_atomic_wait32) (
  .cons (.memory .MEMORY_WAIT_I64 .abbrev_memory_atomic_wait64) (
  .cons (.alone .ATOMIC_FENCE) (
  .cons (.memory .ATOMIC_LOAD_I32 .abbrev_i32_atomic_load) (
  .cons (.memory .ATOMIC_LOAD_I64 .abbrev_i64_atomic_load) (
  .cons (.memory (.ATOMIC_LOAD_I32_8 (by decide +kernel) (by decide +kernel)) .abbrev_i32_atomic_load8_u) (
  .cons (.memory (.ATOMIC_LOAD_I32_16 (by decide +kernel) (by decide +kernel)) .abbrev_i32_atomic_load16_u) (
  .cons (.memory (.ATOMIC_LOAD_I64_8 (by decide +kernel) (by decide +kernel)) .abbrev_i64_atomic_load8_u) (
  .cons (.memory (.ATOMIC_LOAD_I64_16 (by decide +kernel) (by decide +kernel)) .abbrev_i64_atomic_load16_u) (
  .cons (.memory (.ATOMIC_LOAD_I64_32 (by decide +kernel) (by decide +kernel)) .abbrev_i64_atomic_load32_u) (
  .cons (.memory .ATOMIC_STORE_I32 .abbrev_i32_atomic_store) (
  .cons (.memory .ATOMIC_STORE_I64 .abbrev_i64_atomic_store) (
  .cons (.memory (.ATOMIC_STORE_I32_8 (by decide +kernel) (by decide +kernel)) .abbrev_i32_atomic_store8) (
  .cons (.memory (.ATOMIC_STORE_I32_16 (by decide +kernel) (by decide +kernel)) .abbrev_i32_atomic_store16) (
  .cons (.memory (.ATOMIC_STORE_I64_8 (by decide +kernel) (by decide +kernel)) .abbrev_i64_atomic_store8) (
  .cons (.memory (.ATOMIC_STORE_I64_16 (by decide +kernel) (by decide +kernel)) .abbrev_i64_atomic_store16) (
  .cons (.memory (.ATOMIC_STORE_I64_32 (by decide +kernel) (by decide +kernel)) .abbrev_i64_atomic_store32) (
  .cons (.memory .ATOMIC_RMW_I32_ADD .abbrev_i32_atomic_rmw_add) (
  .cons (.memory .ATOMIC_RMW_I64_ADD .abbrev_i64_atomic_rmw_add) (
  .cons (.memory (.ATOMIC_RMW_I32_8_ADD (by decide +kernel) (by decide +kernel)) .abbrev_i32_atomic_rmw8_add_u) (
  .cons (.memory (.ATOMIC_RMW_I32_16_ADD (by decide +kernel) (by decide +kernel)) .abbrev_i32_atomic_rmw16_add_u) .nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem in_1 {w : String} {row : Row} (k : Nat) (h : rows_1[k]? = some (w, row)) : rowOf[w]? = some row := by
  have := List.mem_of_getElem? h
  exact row_of (by unfold plainRows; simp [this])

theorem sound_1 : AllSound I rows_1 :=
  .cons (.memory (.ATOMIC_RMW_I64_8_ADD (by decide +kernel) (by decide +kernel)) .abbrev_i64_atomic_rmw8_add_u) (
  .cons (.memory (.ATOMIC_RMW_I64_16_ADD (by decide +kernel) (by decide +kernel)) .abbrev_i64_atomic_rmw16_add_u) (
  .cons (.memory (.ATOMIC_RMW_I64_32_ADD (by decide +kernel) (by decide +kernel)) .abbrev_i64_atomic_rmw32_add_u) (
  .cons (.memory .ATOMIC_RMW_I32_SUB .abbrev_i32_atomic_rmw_sub) (
  .cons (.memory .ATOMIC_RMW_I64_SUB .abbrev_i64_atomic_rmw_sub) (
  .cons (.memory (.ATOMIC_RMW_I32_8_SUB (by decide +kernel) (by decide +kernel)) .abbrev_i32_atomic_rmw8_sub_u) (
  .cons (.memory (.ATOMIC_RMW_I32_16_SUB (by decide +kernel) (by decide +kernel)) .abbrev_i32_atomic_rmw16_sub_u) (
  .cons (.memory (.ATOMIC_RMW_I64_8_SUB (by decide +kernel) (by decide +kernel)) .abbrev_i64_atomic_rmw8_sub_u) (
  .cons (.memory (.ATOMIC_RMW_I64_16_SUB (by decide +kernel) (by decide +kernel)) .abbrev_i64_atomic_rmw16_sub_u) (
  .cons (.memory (.ATOMIC_RMW_I64_32_SUB (by decide +kernel) (by decide +kernel)) .abbrev_i64_atomic_rmw32_sub_u) (
  .cons (.memory .ATOMIC_RMW_I32_AND .abbrev_i32_atomic_rmw_and) (
  .cons (.memory .ATOMIC_RMW_I64_AND .abbrev_i64_atomic_rmw_and) (
  .cons (.memory (.ATOMIC_RMW_I32_8_AND (by decide +kernel) (by decide +kernel)) .abbrev_i32_atomic_rmw8_and_u) (
  .cons (.memory (.ATOMIC_RMW_I32_16_AND (by decide +kernel) (by decide +kernel)) .abbrev_i32_atomic_rmw16_and_u) (
  .cons (.memory (.ATOMIC_RMW_I64_8_AND (by decide +kernel) (by decide +kernel)) .abbrev_i64_atomic_rmw8_and_u) (
  .cons (.memory (.ATOMIC_RMW_I64_16_AND (by decide +kernel) (by decide +kernel)) .abbrev_i64_atomic_rmw16_and_u) (
  .cons (.memory (.ATOMIC_RMW_I64_32_AND (by decide +kernel) (by decide +kernel)) .abbrev_i64_atomic_rmw32_and_u) (
  .cons (.memory .ATOMIC_RMW_I32_OR .abbrev_i32_atomic_rmw_or) (
  .cons (.memory .ATOMIC_RMW_I64_OR .abbrev_i64_atomic_rmw_or) (
  .cons (.memory (.ATOMIC_RMW_I32_8_OR (by decide +kernel) (by decide +kernel)) .abbrev_i32_atomic_rmw8_or_u) (
  .cons (.memory (.ATOMIC_RMW_I32_16_OR (by decide +kernel) (by decide +kernel)) .abbrev_i32_atomic_rmw16_or_u) (
  .cons (.memory (.ATOMIC_RMW_I64_8_OR (by decide +kernel) (by decide +kernel)) .abbrev_i64_atomic_rmw8_or_u) (
  .cons (.memory (.ATOMIC_RMW_I64_16_OR (by decide +kernel) (by decide +kernel)) .abbrev_i64_atomic_rmw16_or_u) (
  .cons (.memory (.ATOMIC_RMW_I64_32_OR (by decide +kernel) (by decide +kernel)) .abbrev_i64_atomic_rmw32_or_u) (
  .cons (.memory .ATOMIC_RMW_I32_XOR .abbrev_i32_atomic_rmw_xor) (
  .cons (.memory .ATOMIC_RMW_I64_XOR .abbrev_i64_atomic_rmw_xor) (
  .cons (.memory (.ATOMIC_RMW_I32_8_XOR (by decide +kernel) (by decide +kernel)) .abbrev_i32_atomic_rmw8_xor_u) (
  .cons (.memory (.ATOMIC_RMW_I32_16_XOR (by decide +kernel) (by decide +kernel)) .abbrev_i32_atomic_rmw16_xor_u) (
  .cons (.memory (.ATOMIC_RMW_I64_8_XOR (by decide +kernel) (by decide +kernel)) .abbrev_i64_atomic_rmw8_xor_u) (
  .cons (.memory (.ATOMIC_RMW_I64_16_XOR (by decide +kernel) (by decide +kernel)) .abbrev_i64_atomic_rmw16_xor_u) (
  .cons (.memory (.ATOMIC_RMW_I64_32_XOR (by decide +kernel) (by decide +kernel)) .abbrev_i64_atomic_rmw32_xor_u) (
  .cons (.memory .ATOMIC_RMW_I32_XCHG .abbrev_i32_atomic_rmw_xchg) (
  .cons (.memory .ATOMIC_RMW_I64_XCHG .abbrev_i64_atomic_rmw_xchg) (
  .cons (.memory (.ATOMIC_RMW_I32_8_XCHG (by decide +kernel) (by decide +kernel)) .abbrev_i32_atomic_rmw8_xchg_u) (
  .cons (.memory (.ATOMIC_RMW_I32_16_XCHG (by decide +kernel) (by decide +kernel)) .abbrev_i32_atomic_rmw16_xchg_u) (
  .cons (.memory (.ATOMIC_RMW_I64_8_XCHG (by decide +kernel) (by decide +kernel)) .abbrev_i64_atomic_rmw8_xchg_u) (
  .cons (.memory (.ATOMIC_RMW_I64_16_XCHG (by decide +kernel) (by decide +kernel)) .abbrev_i64_atomic_rmw16_xchg_u) (
  .cons (.memory (.ATOMIC_RMW_I64_32_XCHG (by decide +kernel) (by decide +kernel)) .abbrev_i64_atomic_rmw32_xchg_u) (
  .cons (.memory .ATOMIC_CMPXCHG_I32 .abbrev_i32_atomic_rmw_cmpxchg) (
  .cons (.memory .ATOMIC_CMPXCHG_I64 .abbrev_i64_atomic_rmw_cmpxchg) (
  .cons (.memory (.ATOMIC_CMPXCHG_I32_8 (by decide +kernel) (by decide +kernel)) .abbrev_i32_atomic_rmw8_cmpxchg_u) (
  .cons (.memory (.ATOMIC_CMPXCHG_I32_16 (by decide +kernel) (by decide +kernel)) .abbrev_i32_atomic_rmw16_cmpxchg_u) (
  .cons (.memory (.ATOMIC_CMPXCHG_I64_8 (by decide +kernel) (by decide +kernel)) .abbrev_i64_atomic_rmw8_cmpxchg_u) (
  .cons (.memory (.ATOMIC_CMPXCHG_I64_16 (by decide +kernel) (by decide +kernel)) .abbrev_i64_atomic_rmw16_cmpxchg_u) (
  .cons (.memory (.ATOMIC_CMPXCHG_I64_32 (by decide +kernel) (by decide +kernel)) .abbrev_i64_atomic_rmw32_cmpxchg_u) (
  .cons (.index rfl .DATA_DROP) (
  .cons (.index rfl .REF_FUNC) (
  .cons (.alone .REF_IS_NULL) (
  .cons (.alone .REF_AS_NON_NULL) (
  .cons (.alone .REF_EQ) (
  .cons (.alone .REF_I31) (
  .cons (.alone .I31_GET_S) (
  .cons (.alone .I31_GET_U) (
  .cons (.index rfl .STRUCT_NEW) (
  .cons (.index rfl .STRUCT_NEW_DEFAULT) (
  .cons (.field .STRUCT_GET) (
  .cons (.field .STRUCT_GET_S) (
  .cons (.field .STRUCT_GET_U) (
  .cons (.field .STRUCT_SET) (
  .cons (.index rfl .ARRAY_NEW) (
  .cons (.index rfl .ARRAY_NEW_DEFAULT) (
  .cons (.indices rfl .ARRAY_NEW_DATA) (
  .cons (.indices rfl .ARRAY_NEW_ELEM) (
  .cons (.index rfl .ARRAY_GET) (
  .cons (.index rfl .ARRAY_GET_S) (
  .cons (.index rfl .ARRAY_GET_U) (
  .cons (.index rfl .ARRAY_SET) (
  .cons (.alone .ARRAY_LEN) (
  .cons (.index rfl .ARRAY_FILL) (
  .cons (.indices rfl .ARRAY_COPY) (
  .cons (.indices rfl .ARRAY_INIT_DATA) (
  .cons (.indices rfl .ARRAY_INIT_ELEM) (
  .cons (.alone .ANY_CONVERT_EXTERN) (
  .cons (.alone .EXTERN_CONVERT_ANY) (
  .cons (.alone .TESTOP_I32_EQZ) (
  .cons (.alone .TESTOP_I64_EQZ) (
  .cons (.alone .RELOP_I32_EQ) (
  .cons (.alone .RELOP_I32_NE) (
  .cons (.alone .RELOP_I32_LT_S) (
  .cons (.alone .RELOP_I32_LT_U) (
  .cons (.alone .RELOP_I32_GT_S) (
  .cons (.alone .RELOP_I32_GT_U) (
  .cons (.alone .RELOP_I32_LE_S) (
  .cons (.alone .RELOP_I32_LE_U) (
  .cons (.alone .RELOP_I32_GE_S) (
  .cons (.alone .RELOP_I32_GE_U) (
  .cons (.alone .RELOP_I64_EQ) (
  .cons (.alone .RELOP_I64_NE) (
  .cons (.alone .RELOP_I64_LT_S) (
  .cons (.alone .RELOP_I64_LT_U) (
  .cons (.alone .RELOP_I64_GT_S) (
  .cons (.alone .RELOP_I64_GT_U) (
  .cons (.alone .RELOP_I64_LE_S) (
  .cons (.alone .RELOP_I64_LE_U) (
  .cons (.alone .RELOP_I64_GE_S) (
  .cons (.alone .RELOP_I64_GE_U) (
  .cons (.alone .RELOP_F32_EQ) (
  .cons (.alone .RELOP_F32_NE) (
  .cons (.alone .RELOP_F32_LT) (
  .cons (.alone .RELOP_F32_GT) .nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem in_2 {w : String} {row : Row} (k : Nat) (h : rows_2[k]? = some (w, row)) : rowOf[w]? = some row := by
  have := List.mem_of_getElem? h
  exact row_of (by unfold plainRows; simp [this])

theorem sound_2 : AllSound I rows_2 :=
  .cons (.alone .RELOP_F32_LE) (
  .cons (.alone .RELOP_F32_GE) (
  .cons (.alone .RELOP_F64_EQ) (
  .cons (.alone .RELOP_F64_NE) (
  .cons (.alone .RELOP_F64_LT) (
  .cons (.alone .RELOP_F64_GT) (
  .cons (.alone .RELOP_F64_LE) (
  .cons (.alone .RELOP_F64_GE) (
  .cons (.alone .UNOP_I32_CLZ) (
  .cons (.alone .UNOP_I32_CTZ) (
  .cons (.alone .UNOP_I32_POPCNT) (
  .cons (.alone (.UNOP_I32_EXTEND_8 (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.UNOP_I32_EXTEND_16 (by decide +kernel) (by decide +kernel))) (
  .cons (.alone .UNOP_I64_CLZ) (
  .cons (.alone .UNOP_I64_CTZ) (
  .cons (.alone .UNOP_I64_POPCNT) (
  .cons (.alone (.UNOP_I64_EXTEND_8 (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.UNOP_I64_EXTEND_16 (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.UNOP_I64_EXTEND_32 (by decide +kernel) (by decide +kernel))) (
  .cons (.alone .UNOP_F32_ABS) (
  .cons (.alone .UNOP_F32_NEG) (
  .cons (.alone .UNOP_F32_SQRT) (
  .cons (.alone .UNOP_F32_CEIL) (
  .cons (.alone .UNOP_F32_FLOOR) (
  .cons (.alone .UNOP_F32_TRUNC) (
  .cons (.alone .UNOP_F32_NEAREST) (
  .cons (.alone .UNOP_F64_ABS) (
  .cons (.alone .UNOP_F64_NEG) (
  .cons (.alone .UNOP_F64_SQRT) (
  .cons (.alone .UNOP_F64_CEIL) (
  .cons (.alone .UNOP_F64_FLOOR) (
  .cons (.alone .UNOP_F64_TRUNC) (
  .cons (.alone .UNOP_F64_NEAREST) (
  .cons (.alone .BINOP_I32_ADD) (
  .cons (.alone .BINOP_I32_SUB) (
  .cons (.alone .BINOP_I32_MUL) (
  .cons (.alone .BINOP_I32_DIV_S) (
  .cons (.alone .BINOP_I32_DIV_U) (
  .cons (.alone .BINOP_I32_REM_S) (
  .cons (.alone .BINOP_I32_REM_U) (
  .cons (.alone .BINOP_I32_AND) (
  .cons (.alone .BINOP_I32_OR) (
  .cons (.alone .BINOP_I32_XOR) (
  .cons (.alone .BINOP_I32_SHL) (
  .cons (.alone .BINOP_I32_SHR_S) (
  .cons (.alone .BINOP_I32_SHR_U) (
  .cons (.alone .BINOP_I32_ROTL) (
  .cons (.alone .BINOP_I32_ROTR) (
  .cons (.alone .BINOP_I64_ADD) (
  .cons (.alone .BINOP_I64_SUB) (
  .cons (.alone .BINOP_I64_MUL) (
  .cons (.alone .BINOP_I64_DIV_S) (
  .cons (.alone .BINOP_I64_DIV_U) (
  .cons (.alone .BINOP_I64_REM_S) (
  .cons (.alone .BINOP_I64_REM_U) (
  .cons (.alone .BINOP_I64_AND) (
  .cons (.alone .BINOP_I64_OR) (
  .cons (.alone .BINOP_I64_XOR) (
  .cons (.alone .BINOP_I64_SHL) (
  .cons (.alone .BINOP_I64_SHR_S) (
  .cons (.alone .BINOP_I64_SHR_U) (
  .cons (.alone .BINOP_I64_ROTL) (
  .cons (.alone .BINOP_I64_ROTR) (
  .cons (.alone (.WIDEOP_I64_ADD128 (by decide +kernel))) (
  .cons (.alone (.WIDEOP_I64_SUB128 (by decide +kernel))) (
  .cons (.alone (.EXTWIDEOP_I64_MUL_WIDE_S (by decide +kernel))) (
  .cons (.alone (.EXTWIDEOP_I64_MUL_WIDE_U (by decide +kernel))) (
  .cons (.alone .BINOP_F32_ADD) (
  .cons (.alone .BINOP_F32_SUB) (
  .cons (.alone .BINOP_F32_MUL) (
  .cons (.alone .BINOP_F32_DIV) (
  .cons (.alone .BINOP_F32_MIN) (
  .cons (.alone .BINOP_F32_MAX) (
  .cons (.alone .BINOP_F32_COPYSIGN) (
  .cons (.alone .BINOP_F64_ADD) (
  .cons (.alone .BINOP_F64_SUB) (
  .cons (.alone .BINOP_F64_MUL) (
  .cons (.alone .BINOP_F64_DIV) (
  .cons (.alone .BINOP_F64_MIN) (
  .cons (.alone .BINOP_F64_MAX) (
  .cons (.alone .BINOP_F64_COPYSIGN) (
  .cons (.alone (.CVTOP_I32_I64_WRAP (by decide +kernel))) (
  .cons (.alone .CVTOP_I32_F32_TRUNC_S) (
  .cons (.alone .CVTOP_I32_F32_TRUNC_U) (
  .cons (.alone .CVTOP_I32_F64_TRUNC_S) (
  .cons (.alone .CVTOP_I32_F64_TRUNC_U) (
  .cons (.alone .CVTOP_I32_F32_TRUNC_SAT_S) (
  .cons (.alone .CVTOP_I32_F32_TRUNC_SAT_U) (
  .cons (.alone .CVTOP_I32_F64_TRUNC_SAT_S) (
  .cons (.alone .CVTOP_I32_F64_TRUNC_SAT_U) (
  .cons (.alone (.CVTOP_I64_I32_EXTEND_S (by decide +kernel))) (
  .cons (.alone (.CVTOP_I64_I32_EXTEND_U (by decide +kernel))) (
  .cons (.alone .CVTOP_I64_F32_TRUNC_S) (
  .cons (.alone .CVTOP_I64_F32_TRUNC_U) (
  .cons (.alone .CVTOP_I64_F64_TRUNC_S) (
  .cons (.alone .CVTOP_I64_F64_TRUNC_U) (
  .cons (.alone .CVTOP_I64_F32_TRUNC_SAT_S) (
  .cons (.alone .CVTOP_I64_F32_TRUNC_SAT_U) (
  .cons (.alone .CVTOP_I64_F64_TRUNC_SAT_S) (
  .cons (.alone .CVTOP_I64_F64_TRUNC_SAT_U) .nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem in_3 {w : String} {row : Row} (k : Nat) (h : rows_3[k]? = some (w, row)) : rowOf[w]? = some row := by
  have := List.mem_of_getElem? h
  exact row_of (by unfold plainRows; simp [this])

theorem sound_3 : AllSound I rows_3 :=
  .cons (.alone (.CVTOP_F32_F64_DEMOTE (by decide +kernel))) (
  .cons (.alone .CVTOP_F32_I32_CONVERT_S) (
  .cons (.alone .CVTOP_F32_I32_CONVERT_U) (
  .cons (.alone .CVTOP_F32_I64_CONVERT_S) (
  .cons (.alone .CVTOP_F32_I64_CONVERT_U) (
  .cons (.alone (.CVTOP_F64_F32_PROMOTE (by decide +kernel))) (
  .cons (.alone .CVTOP_F64_I32_CONVERT_S) (
  .cons (.alone .CVTOP_F64_I32_CONVERT_U) (
  .cons (.alone .CVTOP_F64_I64_CONVERT_S) (
  .cons (.alone .CVTOP_F64_I64_CONVERT_U) (
  .cons (.alone (.CVTOP_I32_F32_REINTERPRET (by decide +kernel))) (
  .cons (.alone (.CVTOP_I64_F64_REINTERPRET (by decide +kernel))) (
  .cons (.alone (.CVTOP_F32_I32_REINTERPRET (by decide +kernel))) (
  .cons (.alone (.CVTOP_F64_I64_REINTERPRET (by decide +kernel))) (
  .cons (.alone (.VSWIZZLOP_X_I8_16_SWIZZLE (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VSWIZZLOP_X_I8_16_RELAXED_SWIZZLE (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VSPLAT_X_I8_16 (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VSPLAT_X_I16_8 (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VSPLAT_X_I32_4 (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VSPLAT_X_I64_2 (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VSPLAT_X_F32_4 (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VSPLAT_X_F64_2 (by decide +kernel) (by decide +kernel))) (
  .cons (.lane (.VEXTRACT_LANE_X_I8_16_S (by decide +kernel) (by decide +kernel) (by unfold Instr.VEXTRACT_LANE_ok; decide +kernel))) (
  .cons (.lane (.VEXTRACT_LANE_X_I8_16_U (by decide +kernel) (by decide +kernel) (by unfold Instr.VEXTRACT_LANE_ok; decide +kernel))) (
  .cons (.lane (.VEXTRACT_LANE_X_I16_8_S (by decide +kernel) (by decide +kernel) (by unfold Instr.VEXTRACT_LANE_ok; decide +kernel))) (
  .cons (.lane (.VEXTRACT_LANE_X_I16_8_U (by decide +kernel) (by decide +kernel) (by unfold Instr.VEXTRACT_LANE_ok; decide +kernel))) (
  .cons (.lane (.VEXTRACT_LANE_X_I32_4 (by decide +kernel) (by decide +kernel) (by unfold Instr.VEXTRACT_LANE_ok; decide +kernel))) (
  .cons (.lane (.VEXTRACT_LANE_X_I64_2 (by decide +kernel) (by decide +kernel) (by unfold Instr.VEXTRACT_LANE_ok; decide +kernel))) (
  .cons (.lane (.VEXTRACT_LANE_X_F32_4 (by decide +kernel) (by decide +kernel) (by unfold Instr.VEXTRACT_LANE_ok; decide +kernel))) (
  .cons (.lane (.VEXTRACT_LANE_X_F64_2 (by decide +kernel) (by decide +kernel) (by unfold Instr.VEXTRACT_LANE_ok; decide +kernel))) (
  .cons (.lane (.VREPLACE_LANE_X_I8_16 (by decide +kernel) (by decide +kernel))) (
  .cons (.lane (.VREPLACE_LANE_X_I16_8 (by decide +kernel) (by decide +kernel))) (
  .cons (.lane (.VREPLACE_LANE_X_I32_4 (by decide +kernel) (by decide +kernel))) (
  .cons (.lane (.VREPLACE_LANE_X_I64_2 (by decide +kernel) (by decide +kernel))) (
  .cons (.lane (.VREPLACE_LANE_X_F32_4 (by decide +kernel) (by decide +kernel))) (
  .cons (.lane (.VREPLACE_LANE_X_F64_2 (by decide +kernel) (by decide +kernel))) (
  .cons (.alone .VVTESTOP_V128_ANY_TRUE) (
  .cons (.alone (.VTESTOP_X_I8_16_ALL_TRUE (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VTESTOP_X_I16_8_ALL_TRUE (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VTESTOP_X_I32_4_ALL_TRUE (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VTESTOP_X_I64_2_ALL_TRUE (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VRELOP_X_I8_16_EQ (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VRELOP_X_I8_16_NE (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VRELOP_X_I8_16_LT_S (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VRELOP_X_I8_16_LT_U (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VRELOP_X_I8_16_GT_S (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VRELOP_X_I8_16_GT_U (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VRELOP_X_I8_16_LE_S (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VRELOP_X_I8_16_LE_U (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VRELOP_X_I8_16_GE_S (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VRELOP_X_I8_16_GE_U (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VRELOP_X_I16_8_EQ (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VRELOP_X_I16_8_NE (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VRELOP_X_I16_8_LT_S (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VRELOP_X_I16_8_LT_U (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VRELOP_X_I16_8_GT_S (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VRELOP_X_I16_8_GT_U (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VRELOP_X_I16_8_LE_S (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VRELOP_X_I16_8_LE_U (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VRELOP_X_I16_8_GE_S (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VRELOP_X_I16_8_GE_U (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VRELOP_X_I32_4_EQ (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VRELOP_X_I32_4_NE (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VRELOP_X_I32_4_LT_S (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VRELOP_X_I32_4_LT_U (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VRELOP_X_I32_4_GT_S (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VRELOP_X_I32_4_GT_U (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VRELOP_X_I32_4_LE_S (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VRELOP_X_I32_4_LE_U (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VRELOP_X_I32_4_GE_S (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VRELOP_X_I32_4_GE_U (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VRELOP_X_I64_2_EQ (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VRELOP_X_I64_2_NE (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VRELOP_X_I64_2_LT_S (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VRELOP_X_I64_2_GT_S (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VRELOP_X_I64_2_LE_S (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VRELOP_X_I64_2_GE_S (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VRELOP_X_F32_4_EQ (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VRELOP_X_F32_4_NE (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VRELOP_X_F32_4_LT (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VRELOP_X_F32_4_GT (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VRELOP_X_F32_4_LE (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VRELOP_X_F32_4_GE (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VRELOP_X_F64_2_EQ (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VRELOP_X_F64_2_NE (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VRELOP_X_F64_2_LT (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VRELOP_X_F64_2_GT (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VRELOP_X_F64_2_LE (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VRELOP_X_F64_2_GE (by decide +kernel) (by decide +kernel))) (
  .cons (.alone .VVUNOP_V128_NOT) (
  .cons (.alone (.VUNOP_X_I8_16_ABS (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VUNOP_X_I8_16_NEG (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VUNOP_X_I8_16_POPCNT (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VUNOP_X_I16_8_ABS (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VUNOP_X_I16_8_NEG (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VUNOP_X_I32_4_ABS (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VUNOP_X_I32_4_NEG (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VUNOP_X_I64_2_ABS (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VUNOP_X_I64_2_NEG (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VUNOP_X_F32_4_ABS (by decide +kernel) (by decide +kernel))) .nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem in_4 {w : String} {row : Row} (k : Nat) (h : rows_4[k]? = some (w, row)) : rowOf[w]? = some row := by
  have := List.mem_of_getElem? h
  exact row_of (by unfold plainRows; simp [this])

theorem sound_4 : AllSound I rows_4 :=
  .cons (.alone (.VUNOP_X_F32_4_NEG (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VUNOP_X_F32_4_SQRT (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VUNOP_X_F32_4_CEIL (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VUNOP_X_F32_4_FLOOR (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VUNOP_X_F32_4_TRUNC (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VUNOP_X_F32_4_NEAREST (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VUNOP_X_F64_2_ABS (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VUNOP_X_F64_2_NEG (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VUNOP_X_F64_2_SQRT (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VUNOP_X_F64_2_CEIL (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VUNOP_X_F64_2_FLOOR (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VUNOP_X_F64_2_TRUNC (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VUNOP_X_F64_2_NEAREST (by decide +kernel) (by decide +kernel))) (
  .cons (.alone .VVBINOP_V128_AND) (
  .cons (.alone .VVBINOP_V128_ANDNOT) (
  .cons (.alone .VVBINOP_V128_OR) (
  .cons (.alone .VVBINOP_V128_XOR) (
  .cons (.alone (.VBINOP_X_I8_16_ADD (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VBINOP_X_I8_16_ADD_SAT_S (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VBINOP_X_I8_16_ADD_SAT_U (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VBINOP_X_I8_16_SUB (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VBINOP_X_I8_16_SUB_SAT_S (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VBINOP_X_I8_16_SUB_SAT_U (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VBINOP_X_I8_16_MIN_S (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VBINOP_X_I8_16_MIN_U (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VBINOP_X_I8_16_MAX_S (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VBINOP_X_I8_16_MAX_U (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VBINOP_X_I8_16_AVGR_U (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VBINOP_X_I16_8_ADD (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VBINOP_X_I16_8_ADD_SAT_S (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VBINOP_X_I16_8_ADD_SAT_U (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VBINOP_X_I16_8_SUB (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VBINOP_X_I16_8_SUB_SAT_S (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VBINOP_X_I16_8_SUB_SAT_U (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VBINOP_X_I16_8_MUL (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VBINOP_X_I16_8_MIN_S (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VBINOP_X_I16_8_MIN_U (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VBINOP_X_I16_8_MAX_S (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VBINOP_X_I16_8_MAX_U (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VBINOP_X_I16_8_AVGR_U (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VBINOP_X_I16_8_Q15MULR_SAT_S (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VBINOP_X_I16_8_RELAXED_Q15MULR_S (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VBINOP_X_I32_4_ADD (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VBINOP_X_I32_4_SUB (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VBINOP_X_I32_4_MUL (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VBINOP_X_I32_4_MIN_S (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VBINOP_X_I32_4_MIN_U (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VBINOP_X_I32_4_MAX_S (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VBINOP_X_I32_4_MAX_U (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VBINOP_X_I64_2_ADD (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VBINOP_X_I64_2_SUB (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VBINOP_X_I64_2_MUL (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VBINOP_X_F32_4_ADD (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VBINOP_X_F32_4_SUB (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VBINOP_X_F32_4_MUL (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VBINOP_X_F32_4_DIV (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VBINOP_X_F32_4_MIN (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VBINOP_X_F32_4_MAX (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VBINOP_X_F32_4_PMIN (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VBINOP_X_F32_4_PMAX (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VBINOP_X_F32_4_RELAXED_MIN (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VBINOP_X_F32_4_RELAXED_MAX (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VBINOP_X_F64_2_ADD (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VBINOP_X_F64_2_SUB (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VBINOP_X_F64_2_MUL (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VBINOP_X_F64_2_DIV (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VBINOP_X_F64_2_MIN (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VBINOP_X_F64_2_MAX (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VBINOP_X_F64_2_PMIN (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VBINOP_X_F64_2_PMAX (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VBINOP_X_F64_2_RELAXED_MIN (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VBINOP_X_F64_2_RELAXED_MAX (by decide +kernel) (by decide +kernel))) (
  .cons (.alone .VVTERNOP_V128_BITSELECT) (
  .cons (.alone (.VTERNOP_X_I8_16_RELAXED_LANESELECT (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VTERNOP_X_I16_8_RELAXED_LANESELECT (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VTERNOP_X_I32_4_RELAXED_LANESELECT (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VTERNOP_X_I64_2_RELAXED_LANESELECT (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VTERNOP_X_F32_4_RELAXED_MADD (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VTERNOP_X_F32_4_RELAXED_NMADD (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VTERNOP_X_F64_2_RELAXED_MADD (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VTERNOP_X_F64_2_RELAXED_NMADD (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VSHIFTOP_X_I8_16_SHL (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VSHIFTOP_X_I8_16_SHR_S (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VSHIFTOP_X_I8_16_SHR_U (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VSHIFTOP_X_I16_8_SHL (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VSHIFTOP_X_I16_8_SHR_S (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VSHIFTOP_X_I16_8_SHR_U (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VSHIFTOP_X_I32_4_SHL (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VSHIFTOP_X_I32_4_SHR_S (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VSHIFTOP_X_I32_4_SHR_U (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VSHIFTOP_X_I64_2_SHL (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VSHIFTOP_X_I64_2_SHR_S (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VSHIFTOP_X_I64_2_SHR_U (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VBITMASK_X_I8_16 (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VBITMASK_X_I16_8 (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VBITMASK_X_I32_4 (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VBITMASK_X_I64_2 (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VNARROW_X_I8_16_X_I16_8_S (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold Instr.VNARROW_ok; decide +kernel))) (
  .cons (.alone (.VNARROW_X_I8_16_X_I16_8_U (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold Instr.VNARROW_ok; decide +kernel))) (
  .cons (.alone (.VNARROW_X_I16_8_X_I32_4_S (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold Instr.VNARROW_ok; decide +kernel))) .nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem in_5 {w : String} {row : Row} (k : Nat) (h : rows_5[k]? = some (w, row)) : rowOf[w]? = some row := by
  have := List.mem_of_getElem? h
  exact row_of (by unfold plainRows; simp [this])

theorem sound_5 : AllSound I rows_5 :=
  .cons (.alone (.VNARROW_X_I16_8_X_I32_4_U (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold Instr.VNARROW_ok; decide +kernel))) (
  .cons (.alone (.VCVTOP_X_I16_8_X_I8_16_EXTEND_LOW_S (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VCVTOP_X_I16_8_X_I8_16_EXTEND_LOW_U (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VCVTOP_X_I16_8_X_I8_16_EXTEND_HIGH_S (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VCVTOP_X_I16_8_X_I8_16_EXTEND_HIGH_U (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VCVTOP_X_I32_4_X_I16_8_EXTEND_LOW_S (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VCVTOP_X_I32_4_X_I16_8_EXTEND_LOW_U (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VCVTOP_X_I32_4_X_I16_8_EXTEND_HIGH_S (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VCVTOP_X_I32_4_X_I16_8_EXTEND_HIGH_U (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VCVTOP_X_I32_4_X_F32_4_TRUNC_SAT_S (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VCVTOP_X_I32_4_X_F32_4_TRUNC_SAT_U (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VCVTOP_X_I32_4_X_F64_2_TRUNC_SAT_S_ZERO (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VCVTOP_X_I32_4_X_F64_2_TRUNC_SAT_U_ZERO (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VCVTOP_X_I32_4_X_F32_4_RELAXED_TRUNC_S (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VCVTOP_X_I32_4_X_F32_4_RELAXED_TRUNC_U (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VCVTOP_X_I32_4_X_F64_2_RELAXED_TRUNC_S_ZERO (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VCVTOP_X_I32_4_X_F64_2_RELAXED_TRUNC_U_ZERO (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VCVTOP_X_I64_2_X_I32_4_EXTEND_LOW_S (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VCVTOP_X_I64_2_X_I32_4_EXTEND_LOW_U (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VCVTOP_X_I64_2_X_I32_4_EXTEND_HIGH_S (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VCVTOP_X_I64_2_X_I32_4_EXTEND_HIGH_U (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VCVTOP_X_F32_4_X_F64_2_DEMOTE_ZERO (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VCVTOP_X_F32_4_X_I32_4_CONVERT_S (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VCVTOP_X_F32_4_X_I32_4_CONVERT_U (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VCVTOP_X_F64_2_X_F32_4_PROMOTE_LOW (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VCVTOP_X_F64_2_X_I32_4_CONVERT_LOW_S (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VCVTOP_X_F64_2_X_I32_4_CONVERT_LOW_U (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VEXTUNOP_X_I16_8_X_I8_16_EXTADD_PAIRWISE_S (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VEXTUNOP_X_I16_8_X_I8_16_EXTADD_PAIRWISE_U (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VEXTUNOP_X_I32_4_X_I16_8_EXTADD_PAIRWISE_S (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VEXTUNOP_X_I32_4_X_I16_8_EXTADD_PAIRWISE_U (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VEXTBINOP_X_I16_8_X_I8_16_EXTMUL_LOW_S (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VEXTBINOP_X_I16_8_X_I8_16_EXTMUL_LOW_U (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VEXTBINOP_X_I16_8_X_I8_16_EXTMUL_HIGH_S (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VEXTBINOP_X_I16_8_X_I8_16_EXTMUL_HIGH_U (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VEXTBINOP_X_I16_8_X_I8_16_RELAXED_DOT_S (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VEXTBINOP_X_I32_4_X_I16_8_EXTMUL_LOW_S (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VEXTBINOP_X_I32_4_X_I16_8_EXTMUL_LOW_U (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VEXTBINOP_X_I32_4_X_I16_8_EXTMUL_HIGH_S (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VEXTBINOP_X_I32_4_X_I16_8_EXTMUL_HIGH_U (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VEXTBINOP_X_I32_4_X_I16_8_DOT_S (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VEXTBINOP_X_I64_2_X_I32_4_EXTMUL_LOW_S (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VEXTBINOP_X_I64_2_X_I32_4_EXTMUL_LOW_U (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VEXTBINOP_X_I64_2_X_I32_4_EXTMUL_HIGH_S (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VEXTBINOP_X_I64_2_X_I32_4_EXTMUL_HIGH_U (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))) (
  .cons (.alone (.VEXTTERNOP_X_I32_4_X_I8_16_RELAXED_DOT_ADD_S (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))) .nil)))))))))))))))))))))))))))))))))))))))))))))

/-- spec 016 FR2: what the rows have, the grammar derives. -/
theorem rows_sound : AllSound I plainRows := by
  unfold plainRows; exact sound_0 |>.append sound_1 |>.append sound_2 |>.append sound_3 |>.append sound_4 |>.append sound_5

/-- spec 016 FR2: and every plain instruction of the grammar has a row, or is read by hand. -/
theorem plain_found {us : List String} {v : Instr} (g : Spec.Tplaininstr_ I us v) : Found I us v := by
  induction g with
  | UNREACHABLE => exact .row (in_0 0 rfl) (.alone)
  | NOP => exact .row (in_0 1 rfl) (.alone)
  | DROP => exact .row (in_0 2 rfl) (.alone)
  | SELECT => exact .hand (hand_SELECT)
  | SELECT_2 g_1 g_2 => exact .hand (hand_SELECT_2 g_1 g_2)
  | BR g_1 => exact .row (in_0 3 rfl) (.index g_1)
  | BR_IF g_1 => exact .row (in_0 4 rfl) (.index g_1)
  | BR_TABLE g_1 g_2 g_3 => exact .hand (hand_BR_TABLE g_1 g_2 g_3)
  | BR_ON_NULL g_1 => exact .row (in_0 5 rfl) (.index g_1)
  | BR_ON_NON_NULL g_1 => exact .row (in_0 6 rfl) (.index g_1)
  | BR_ON_CAST g_1 g_2 g_3 => exact .hand (hand_BR_ON_CAST g_1 g_2 g_3)
  | BR_ON_CAST_FAIL g_1 g_2 g_3 => exact .hand (hand_BR_ON_CAST_FAIL g_1 g_2 g_3)
  | CALL g_1 => exact .row (in_0 7 rfl) (.index g_1)
  | CALL_REF_IDX g_1 => exact .row (in_0 8 rfl) (.index g_1)
  | CALL_INDIRECT_IDX g_1 g_2 g_3 g_4 => exact .hand (hand_CALL_INDIRECT_IDX g_1 g_2 g_3 g_4)
  | RETURN => exact .row (in_0 9 rfl) (.alone)
  | RETURN_CALL g_1 => exact .row (in_0 10 rfl) (.index g_1)
  | RETURN_CALL_REF_IDX g_1 => exact .row (in_0 11 rfl) (.index g_1)
  | RETURN_CALL_INDIRECT_IDX g_1 g_2 g_3 g_4 => exact .hand (hand_RETURN_CALL_INDIRECT_IDX g_1 g_2 g_3 g_4)
  | THROW g_1 => exact .row (in_0 12 rfl) (.index g_1)
  | RETHROW g_1 => exact .row (in_0 13 rfl) (.index g_1)
  | THROW_REF => exact .row (in_0 14 rfl) (.alone)
  | LOCAL_GET g_1 => exact .row (in_0 15 rfl) (.index g_1)
  | LOCAL_SET g_1 => exact .row (in_0 16 rfl) (.index g_1)
  | LOCAL_TEE g_1 => exact .row (in_0 17 rfl) (.index g_1)
  | GLOBAL_GET g_1 => exact .row (in_0 18 rfl) (.index g_1)
  | GLOBAL_SET g_1 => exact .row (in_0 19 rfl) (.index g_1)
  | TABLE_GET g_1 => exact .row (in_0 20 rfl) (.index g_1)
  | TABLE_SET g_1 => exact .row (in_0 21 rfl) (.index g_1)
  | TABLE_SIZE g_1 => exact .row (in_0 22 rfl) (.index g_1)
  | TABLE_GROW g_1 => exact .row (in_0 23 rfl) (.index g_1)
  | TABLE_FILL g_1 => exact .row (in_0 24 rfl) (.index g_1)
  | TABLE_COPY g_1 g_2 => exact .row (in_0 25 rfl) (.indices g_1 g_2)
  | TABLE_INIT g_1 g_2 => exact .row (in_0 26 rfl) (.indices g_1 g_2)
  | ELEM_DROP g_1 => exact .row (in_0 27 rfl) (.index g_1)
  | LOAD_I32 g_1 g_2 => exact .row (in_0 28 rfl) (.memory g_1 g_2)
  | LOAD_I64 g_1 g_2 => exact .row (in_0 29 rfl) (.memory g_1 g_2)
  | LOAD_F32 g_1 g_2 => exact .row (in_0 30 rfl) (.memory g_1 g_2)
  | LOAD_F64 g_1 g_2 => exact .row (in_0 31 rfl) (.memory g_1 g_2)
  | LOAD_I32_8_S _ _ g_1 g_2 => exact .row (in_0 32 rfl) (.memory g_1 g_2)
  | LOAD_I32_8_U _ _ g_1 g_2 => exact .row (in_0 33 rfl) (.memory g_1 g_2)
  | LOAD_I32_16_S _ _ g_1 g_2 => exact .row (in_0 34 rfl) (.memory g_1 g_2)
  | LOAD_I32_16_U _ _ g_1 g_2 => exact .row (in_0 35 rfl) (.memory g_1 g_2)
  | LOAD_I64_8_S _ _ g_1 g_2 => exact .row (in_0 36 rfl) (.memory g_1 g_2)
  | LOAD_I64_8_U _ _ g_1 g_2 => exact .row (in_0 37 rfl) (.memory g_1 g_2)
  | LOAD_I64_16_S _ _ g_1 g_2 => exact .row (in_0 38 rfl) (.memory g_1 g_2)
  | LOAD_I64_16_U _ _ g_1 g_2 => exact .row (in_0 39 rfl) (.memory g_1 g_2)
  | LOAD_I64_32_S _ _ g_1 g_2 => exact .row (in_0 40 rfl) (.memory g_1 g_2)
  | LOAD_I64_32_U _ _ g_1 g_2 => exact .row (in_0 41 rfl) (.memory g_1 g_2)
  | VLOAD_V128 g_1 g_2 => exact .row (in_0 42 rfl) (.memory g_1 g_2)
  | VLOAD_V128_SHAPE_X_8_8_S _ _ _ g_1 g_2 => exact .row (in_0 43 rfl) (.memory g_1 g_2)
  | VLOAD_V128_SHAPE_X_8_8_U _ _ _ g_1 g_2 => exact .row (in_0 44 rfl) (.memory g_1 g_2)
  | VLOAD_V128_SHAPE_X_16_4_S _ _ _ g_1 g_2 => exact .row (in_0 45 rfl) (.memory g_1 g_2)
  | VLOAD_V128_SHAPE_X_16_4_U _ _ _ g_1 g_2 => exact .row (in_0 46 rfl) (.memory g_1 g_2)
  | VLOAD_V128_SHAPE_X_32_2_S _ _ _ g_1 g_2 => exact .row (in_0 47 rfl) (.memory g_1 g_2)
  | VLOAD_V128_SHAPE_X_32_2_U _ _ _ g_1 g_2 => exact .row (in_0 48 rfl) (.memory g_1 g_2)
  | VLOAD_V128_SPLAT_8 _ g_1 g_2 => exact .row (in_0 49 rfl) (.memory g_1 g_2)
  | VLOAD_V128_SPLAT_16 _ g_1 g_2 => exact .row (in_0 50 rfl) (.memory g_1 g_2)
  | VLOAD_V128_SPLAT_32 _ g_1 g_2 => exact .row (in_0 51 rfl) (.memory g_1 g_2)
  | VLOAD_V128_SPLAT_64 _ g_1 g_2 => exact .row (in_0 52 rfl) (.memory g_1 g_2)
  | VLOAD_V128_ZERO_32 _ _ g_1 g_2 => exact .row (in_0 53 rfl) (.memory g_1 g_2)
  | VLOAD_V128_ZERO_64 _ _ g_1 g_2 => exact .row (in_0 54 rfl) (.memory g_1 g_2)
  | VLOAD_LANE_V128_8 _ g_1 g_2 g_3 => exact .row (in_0 55 rfl) (.memoryLane g_1 g_2 g_3)
  | VLOAD_LANE_V128_16 _ g_1 g_2 g_3 => exact .row (in_0 56 rfl) (.memoryLane g_1 g_2 g_3)
  | VLOAD_LANE_V128_32 _ g_1 g_2 g_3 => exact .row (in_0 57 rfl) (.memoryLane g_1 g_2 g_3)
  | VLOAD_LANE_V128_64 _ g_1 g_2 g_3 => exact .row (in_0 58 rfl) (.memoryLane g_1 g_2 g_3)
  | STORE_I32 g_1 g_2 => exact .row (in_0 59 rfl) (.memory g_1 g_2)
  | STORE_I64 g_1 g_2 => exact .row (in_0 60 rfl) (.memory g_1 g_2)
  | STORE_F32 g_1 g_2 => exact .row (in_0 61 rfl) (.memory g_1 g_2)
  | STORE_F64 g_1 g_2 => exact .row (in_0 62 rfl) (.memory g_1 g_2)
  | STORE_I32_8 _ _ g_1 g_2 => exact .row (in_0 63 rfl) (.memory g_1 g_2)
  | STORE_I32_16 _ _ g_1 g_2 => exact .row (in_0 64 rfl) (.memory g_1 g_2)
  | STORE_I64_8 _ _ g_1 g_2 => exact .row (in_0 65 rfl) (.memory g_1 g_2)
  | STORE_I64_16 _ _ g_1 g_2 => exact .row (in_0 66 rfl) (.memory g_1 g_2)
  | STORE_I64_32 _ _ g_1 g_2 => exact .row (in_0 67 rfl) (.memory g_1 g_2)
  | VSTORE_V128 g_1 g_2 => exact .row (in_0 68 rfl) (.memory g_1 g_2)
  | VSTORE_LANE_V128_8 _ g_1 g_2 g_3 => exact .row (in_0 69 rfl) (.memoryLane g_1 g_2 g_3)
  | VSTORE_LANE_V128_16 _ g_1 g_2 g_3 => exact .row (in_0 70 rfl) (.memoryLane g_1 g_2 g_3)
  | VSTORE_LANE_V128_32 _ g_1 g_2 g_3 => exact .row (in_0 71 rfl) (.memoryLane g_1 g_2 g_3)
  | VSTORE_LANE_V128_64 _ g_1 g_2 g_3 => exact .row (in_0 72 rfl) (.memoryLane g_1 g_2 g_3)
  | MEMORY_SIZE g_1 => exact .row (in_0 73 rfl) (.index g_1)
  | MEMORY_GROW g_1 => exact .row (in_0 74 rfl) (.index g_1)
  | MEMORY_FILL g_1 => exact .row (in_0 75 rfl) (.index g_1)
  | MEMORY_COPY g_1 g_2 => exact .row (in_0 76 rfl) (.indices g_1 g_2)
  | MEMORY_INIT g_1 g_2 => exact .row (in_0 77 rfl) (.indices g_1 g_2)
  | MEMORY_NOTIFY g_1 g_2 => exact .row (in_0 78 rfl) (.memory g_1 g_2)
  | MEMORY_WAIT_I32 g_1 g_2 => exact .row (in_0 79 rfl) (.memory g_1 g_2)
  | MEMORY_WAIT_I64 g_1 g_2 => exact .row (in_0 80 rfl) (.memory g_1 g_2)
  | ATOMIC_FENCE => exact .row (in_0 81 rfl) (.alone)
  | ATOMIC_LOAD_I32 g_1 g_2 => exact .row (in_0 82 rfl) (.memory g_1 g_2)
  | ATOMIC_LOAD_I64 g_1 g_2 => exact .row (in_0 83 rfl) (.memory g_1 g_2)
  | ATOMIC_LOAD_I32_8 _ _ g_1 g_2 => exact .row (in_0 84 rfl) (.memory g_1 g_2)
  | ATOMIC_LOAD_I32_16 _ _ g_1 g_2 => exact .row (in_0 85 rfl) (.memory g_1 g_2)
  | ATOMIC_LOAD_I64_8 _ _ g_1 g_2 => exact .row (in_0 86 rfl) (.memory g_1 g_2)
  | ATOMIC_LOAD_I64_16 _ _ g_1 g_2 => exact .row (in_0 87 rfl) (.memory g_1 g_2)
  | ATOMIC_LOAD_I64_32 _ _ g_1 g_2 => exact .row (in_0 88 rfl) (.memory g_1 g_2)
  | ATOMIC_STORE_I32 g_1 g_2 => exact .row (in_0 89 rfl) (.memory g_1 g_2)
  | ATOMIC_STORE_I64 g_1 g_2 => exact .row (in_0 90 rfl) (.memory g_1 g_2)
  | ATOMIC_STORE_I32_8 _ _ g_1 g_2 => exact .row (in_0 91 rfl) (.memory g_1 g_2)
  | ATOMIC_STORE_I32_16 _ _ g_1 g_2 => exact .row (in_0 92 rfl) (.memory g_1 g_2)
  | ATOMIC_STORE_I64_8 _ _ g_1 g_2 => exact .row (in_0 93 rfl) (.memory g_1 g_2)
  | ATOMIC_STORE_I64_16 _ _ g_1 g_2 => exact .row (in_0 94 rfl) (.memory g_1 g_2)
  | ATOMIC_STORE_I64_32 _ _ g_1 g_2 => exact .row (in_0 95 rfl) (.memory g_1 g_2)
  | ATOMIC_RMW_I32_ADD g_1 g_2 => exact .row (in_0 96 rfl) (.memory g_1 g_2)
  | ATOMIC_RMW_I64_ADD g_1 g_2 => exact .row (in_0 97 rfl) (.memory g_1 g_2)
  | ATOMIC_RMW_I32_8_ADD _ _ g_1 g_2 => exact .row (in_0 98 rfl) (.memory g_1 g_2)
  | ATOMIC_RMW_I32_16_ADD _ _ g_1 g_2 => exact .row (in_0 99 rfl) (.memory g_1 g_2)
  | ATOMIC_RMW_I64_8_ADD _ _ g_1 g_2 => exact .row (in_1 0 rfl) (.memory g_1 g_2)
  | ATOMIC_RMW_I64_16_ADD _ _ g_1 g_2 => exact .row (in_1 1 rfl) (.memory g_1 g_2)
  | ATOMIC_RMW_I64_32_ADD _ _ g_1 g_2 => exact .row (in_1 2 rfl) (.memory g_1 g_2)
  | ATOMIC_RMW_I32_SUB g_1 g_2 => exact .row (in_1 3 rfl) (.memory g_1 g_2)
  | ATOMIC_RMW_I64_SUB g_1 g_2 => exact .row (in_1 4 rfl) (.memory g_1 g_2)
  | ATOMIC_RMW_I32_8_SUB _ _ g_1 g_2 => exact .row (in_1 5 rfl) (.memory g_1 g_2)
  | ATOMIC_RMW_I32_16_SUB _ _ g_1 g_2 => exact .row (in_1 6 rfl) (.memory g_1 g_2)
  | ATOMIC_RMW_I64_8_SUB _ _ g_1 g_2 => exact .row (in_1 7 rfl) (.memory g_1 g_2)
  | ATOMIC_RMW_I64_16_SUB _ _ g_1 g_2 => exact .row (in_1 8 rfl) (.memory g_1 g_2)
  | ATOMIC_RMW_I64_32_SUB _ _ g_1 g_2 => exact .row (in_1 9 rfl) (.memory g_1 g_2)
  | ATOMIC_RMW_I32_AND g_1 g_2 => exact .row (in_1 10 rfl) (.memory g_1 g_2)
  | ATOMIC_RMW_I64_AND g_1 g_2 => exact .row (in_1 11 rfl) (.memory g_1 g_2)
  | ATOMIC_RMW_I32_8_AND _ _ g_1 g_2 => exact .row (in_1 12 rfl) (.memory g_1 g_2)
  | ATOMIC_RMW_I32_16_AND _ _ g_1 g_2 => exact .row (in_1 13 rfl) (.memory g_1 g_2)
  | ATOMIC_RMW_I64_8_AND _ _ g_1 g_2 => exact .row (in_1 14 rfl) (.memory g_1 g_2)
  | ATOMIC_RMW_I64_16_AND _ _ g_1 g_2 => exact .row (in_1 15 rfl) (.memory g_1 g_2)
  | ATOMIC_RMW_I64_32_AND _ _ g_1 g_2 => exact .row (in_1 16 rfl) (.memory g_1 g_2)
  | ATOMIC_RMW_I32_OR g_1 g_2 => exact .row (in_1 17 rfl) (.memory g_1 g_2)
  | ATOMIC_RMW_I64_OR g_1 g_2 => exact .row (in_1 18 rfl) (.memory g_1 g_2)
  | ATOMIC_RMW_I32_8_OR _ _ g_1 g_2 => exact .row (in_1 19 rfl) (.memory g_1 g_2)
  | ATOMIC_RMW_I32_16_OR _ _ g_1 g_2 => exact .row (in_1 20 rfl) (.memory g_1 g_2)
  | ATOMIC_RMW_I64_8_OR _ _ g_1 g_2 => exact .row (in_1 21 rfl) (.memory g_1 g_2)
  | ATOMIC_RMW_I64_16_OR _ _ g_1 g_2 => exact .row (in_1 22 rfl) (.memory g_1 g_2)
  | ATOMIC_RMW_I64_32_OR _ _ g_1 g_2 => exact .row (in_1 23 rfl) (.memory g_1 g_2)
  | ATOMIC_RMW_I32_XOR g_1 g_2 => exact .row (in_1 24 rfl) (.memory g_1 g_2)
  | ATOMIC_RMW_I64_XOR g_1 g_2 => exact .row (in_1 25 rfl) (.memory g_1 g_2)
  | ATOMIC_RMW_I32_8_XOR _ _ g_1 g_2 => exact .row (in_1 26 rfl) (.memory g_1 g_2)
  | ATOMIC_RMW_I32_16_XOR _ _ g_1 g_2 => exact .row (in_1 27 rfl) (.memory g_1 g_2)
  | ATOMIC_RMW_I64_8_XOR _ _ g_1 g_2 => exact .row (in_1 28 rfl) (.memory g_1 g_2)
  | ATOMIC_RMW_I64_16_XOR _ _ g_1 g_2 => exact .row (in_1 29 rfl) (.memory g_1 g_2)
  | ATOMIC_RMW_I64_32_XOR _ _ g_1 g_2 => exact .row (in_1 30 rfl) (.memory g_1 g_2)
  | ATOMIC_RMW_I32_XCHG g_1 g_2 => exact .row (in_1 31 rfl) (.memory g_1 g_2)
  | ATOMIC_RMW_I64_XCHG g_1 g_2 => exact .row (in_1 32 rfl) (.memory g_1 g_2)
  | ATOMIC_RMW_I32_8_XCHG _ _ g_1 g_2 => exact .row (in_1 33 rfl) (.memory g_1 g_2)
  | ATOMIC_RMW_I32_16_XCHG _ _ g_1 g_2 => exact .row (in_1 34 rfl) (.memory g_1 g_2)
  | ATOMIC_RMW_I64_8_XCHG _ _ g_1 g_2 => exact .row (in_1 35 rfl) (.memory g_1 g_2)
  | ATOMIC_RMW_I64_16_XCHG _ _ g_1 g_2 => exact .row (in_1 36 rfl) (.memory g_1 g_2)
  | ATOMIC_RMW_I64_32_XCHG _ _ g_1 g_2 => exact .row (in_1 37 rfl) (.memory g_1 g_2)
  | ATOMIC_CMPXCHG_I32 g_1 g_2 => exact .row (in_1 38 rfl) (.memory g_1 g_2)
  | ATOMIC_CMPXCHG_I64 g_1 g_2 => exact .row (in_1 39 rfl) (.memory g_1 g_2)
  | ATOMIC_CMPXCHG_I32_8 _ _ g_1 g_2 => exact .row (in_1 40 rfl) (.memory g_1 g_2)
  | ATOMIC_CMPXCHG_I32_16 _ _ g_1 g_2 => exact .row (in_1 41 rfl) (.memory g_1 g_2)
  | ATOMIC_CMPXCHG_I64_8 _ _ g_1 g_2 => exact .row (in_1 42 rfl) (.memory g_1 g_2)
  | ATOMIC_CMPXCHG_I64_16 _ _ g_1 g_2 => exact .row (in_1 43 rfl) (.memory g_1 g_2)
  | ATOMIC_CMPXCHG_I64_32 _ _ g_1 g_2 => exact .row (in_1 44 rfl) (.memory g_1 g_2)
  | DATA_DROP g_1 => exact .row (in_1 45 rfl) (.index g_1)
  | REF_NULL g_1 => exact .hand (hand_REF_NULL g_1)
  | REF_FUNC g_1 => exact .row (in_1 46 rfl) (.index g_1)
  | REF_IS_NULL => exact .row (in_1 47 rfl) (.alone)
  | REF_AS_NON_NULL => exact .row (in_1 48 rfl) (.alone)
  | REF_EQ => exact .row (in_1 49 rfl) (.alone)
  | REF_TEST g_1 => exact .hand (hand_REF_TEST g_1)
  | REF_CAST g_1 => exact .hand (hand_REF_CAST g_1)
  | REF_I31 => exact .row (in_1 50 rfl) (.alone)
  | I31_GET_S => exact .row (in_1 51 rfl) (.alone)
  | I31_GET_U => exact .row (in_1 52 rfl) (.alone)
  | STRUCT_NEW g_1 => exact .row (in_1 53 rfl) (.index g_1)
  | STRUCT_NEW_DEFAULT g_1 => exact .row (in_1 54 rfl) (.index g_1)
  | STRUCT_GET g_1 g_2 => exact .row (in_1 55 rfl) (.field g_1 g_2)
  | STRUCT_GET_S g_1 g_2 => exact .row (in_1 56 rfl) (.field g_1 g_2)
  | STRUCT_GET_U g_1 g_2 => exact .row (in_1 57 rfl) (.field g_1 g_2)
  | STRUCT_SET g_1 g_2 => exact .row (in_1 58 rfl) (.field g_1 g_2)
  | ARRAY_NEW g_1 => exact .row (in_1 59 rfl) (.index g_1)
  | ARRAY_NEW_DEFAULT g_1 => exact .row (in_1 60 rfl) (.index g_1)
  | ARRAY_NEW_FIXED g_1 g_2 => exact .hand (hand_ARRAY_NEW_FIXED g_1 g_2)
  | ARRAY_NEW_DATA g_1 g_2 => exact .row (in_1 61 rfl) (.indices g_1 g_2)
  | ARRAY_NEW_ELEM g_1 g_2 => exact .row (in_1 62 rfl) (.indices g_1 g_2)
  | ARRAY_GET g_1 => exact .row (in_1 63 rfl) (.index g_1)
  | ARRAY_GET_S g_1 => exact .row (in_1 64 rfl) (.index g_1)
  | ARRAY_GET_U g_1 => exact .row (in_1 65 rfl) (.index g_1)
  | ARRAY_SET g_1 => exact .row (in_1 66 rfl) (.index g_1)
  | ARRAY_LEN => exact .row (in_1 67 rfl) (.alone)
  | ARRAY_FILL g_1 => exact .row (in_1 68 rfl) (.index g_1)
  | ARRAY_COPY g_1 g_2 => exact .row (in_1 69 rfl) (.indices g_1 g_2)
  | ARRAY_INIT_DATA g_1 g_2 => exact .row (in_1 70 rfl) (.indices g_1 g_2)
  | ARRAY_INIT_ELEM g_1 g_2 => exact .row (in_1 71 rfl) (.indices g_1 g_2)
  | ANY_CONVERT_EXTERN => exact .row (in_1 72 rfl) (.alone)
  | EXTERN_CONVERT_ANY => exact .row (in_1 73 rfl) (.alone)
  | CONST_I32 g_1 => exact .hand (hand_CONST_I32 g_1)
  | CONST_I64 g_1 => exact .hand (hand_CONST_I64 g_1)
  | CONST_F32 g_1 => exact .hand (hand_CONST_F32 g_1)
  | CONST_F64 g_1 => exact .hand (hand_CONST_F64 g_1)
  | TESTOP_I32_EQZ => exact .row (in_1 74 rfl) (.alone)
  | TESTOP_I64_EQZ => exact .row (in_1 75 rfl) (.alone)
  | RELOP_I32_EQ => exact .row (in_1 76 rfl) (.alone)
  | RELOP_I32_NE => exact .row (in_1 77 rfl) (.alone)
  | RELOP_I32_LT_S => exact .row (in_1 78 rfl) (.alone)
  | RELOP_I32_LT_U => exact .row (in_1 79 rfl) (.alone)
  | RELOP_I32_GT_S => exact .row (in_1 80 rfl) (.alone)
  | RELOP_I32_GT_U => exact .row (in_1 81 rfl) (.alone)
  | RELOP_I32_LE_S => exact .row (in_1 82 rfl) (.alone)
  | RELOP_I32_LE_U => exact .row (in_1 83 rfl) (.alone)
  | RELOP_I32_GE_S => exact .row (in_1 84 rfl) (.alone)
  | RELOP_I32_GE_U => exact .row (in_1 85 rfl) (.alone)
  | RELOP_I64_EQ => exact .row (in_1 86 rfl) (.alone)
  | RELOP_I64_NE => exact .row (in_1 87 rfl) (.alone)
  | RELOP_I64_LT_S => exact .row (in_1 88 rfl) (.alone)
  | RELOP_I64_LT_U => exact .row (in_1 89 rfl) (.alone)
  | RELOP_I64_GT_S => exact .row (in_1 90 rfl) (.alone)
  | RELOP_I64_GT_U => exact .row (in_1 91 rfl) (.alone)
  | RELOP_I64_LE_S => exact .row (in_1 92 rfl) (.alone)
  | RELOP_I64_LE_U => exact .row (in_1 93 rfl) (.alone)
  | RELOP_I64_GE_S => exact .row (in_1 94 rfl) (.alone)
  | RELOP_I64_GE_U => exact .row (in_1 95 rfl) (.alone)
  | RELOP_F32_EQ => exact .row (in_1 96 rfl) (.alone)
  | RELOP_F32_NE => exact .row (in_1 97 rfl) (.alone)
  | RELOP_F32_LT => exact .row (in_1 98 rfl) (.alone)
  | RELOP_F32_GT => exact .row (in_1 99 rfl) (.alone)
  | RELOP_F32_LE => exact .row (in_2 0 rfl) (.alone)
  | RELOP_F32_GE => exact .row (in_2 1 rfl) (.alone)
  | RELOP_F64_EQ => exact .row (in_2 2 rfl) (.alone)
  | RELOP_F64_NE => exact .row (in_2 3 rfl) (.alone)
  | RELOP_F64_LT => exact .row (in_2 4 rfl) (.alone)
  | RELOP_F64_GT => exact .row (in_2 5 rfl) (.alone)
  | RELOP_F64_LE => exact .row (in_2 6 rfl) (.alone)
  | RELOP_F64_GE => exact .row (in_2 7 rfl) (.alone)
  | UNOP_I32_CLZ => exact .row (in_2 8 rfl) (.alone)
  | UNOP_I32_CTZ => exact .row (in_2 9 rfl) (.alone)
  | UNOP_I32_POPCNT => exact .row (in_2 10 rfl) (.alone)
  | UNOP_I32_EXTEND_8 _ _ => exact .row (in_2 11 rfl) (.alone)
  | UNOP_I32_EXTEND_16 _ _ => exact .row (in_2 12 rfl) (.alone)
  | UNOP_I64_CLZ => exact .row (in_2 13 rfl) (.alone)
  | UNOP_I64_CTZ => exact .row (in_2 14 rfl) (.alone)
  | UNOP_I64_POPCNT => exact .row (in_2 15 rfl) (.alone)
  | UNOP_I64_EXTEND_8 _ _ => exact .row (in_2 16 rfl) (.alone)
  | UNOP_I64_EXTEND_16 _ _ => exact .row (in_2 17 rfl) (.alone)
  | UNOP_I64_EXTEND_32 _ _ => exact .row (in_2 18 rfl) (.alone)
  | UNOP_F32_ABS => exact .row (in_2 19 rfl) (.alone)
  | UNOP_F32_NEG => exact .row (in_2 20 rfl) (.alone)
  | UNOP_F32_SQRT => exact .row (in_2 21 rfl) (.alone)
  | UNOP_F32_CEIL => exact .row (in_2 22 rfl) (.alone)
  | UNOP_F32_FLOOR => exact .row (in_2 23 rfl) (.alone)
  | UNOP_F32_TRUNC => exact .row (in_2 24 rfl) (.alone)
  | UNOP_F32_NEAREST => exact .row (in_2 25 rfl) (.alone)
  | UNOP_F64_ABS => exact .row (in_2 26 rfl) (.alone)
  | UNOP_F64_NEG => exact .row (in_2 27 rfl) (.alone)
  | UNOP_F64_SQRT => exact .row (in_2 28 rfl) (.alone)
  | UNOP_F64_CEIL => exact .row (in_2 29 rfl) (.alone)
  | UNOP_F64_FLOOR => exact .row (in_2 30 rfl) (.alone)
  | UNOP_F64_TRUNC => exact .row (in_2 31 rfl) (.alone)
  | UNOP_F64_NEAREST => exact .row (in_2 32 rfl) (.alone)
  | BINOP_I32_ADD => exact .row (in_2 33 rfl) (.alone)
  | BINOP_I32_SUB => exact .row (in_2 34 rfl) (.alone)
  | BINOP_I32_MUL => exact .row (in_2 35 rfl) (.alone)
  | BINOP_I32_DIV_S => exact .row (in_2 36 rfl) (.alone)
  | BINOP_I32_DIV_U => exact .row (in_2 37 rfl) (.alone)
  | BINOP_I32_REM_S => exact .row (in_2 38 rfl) (.alone)
  | BINOP_I32_REM_U => exact .row (in_2 39 rfl) (.alone)
  | BINOP_I32_AND => exact .row (in_2 40 rfl) (.alone)
  | BINOP_I32_OR => exact .row (in_2 41 rfl) (.alone)
  | BINOP_I32_XOR => exact .row (in_2 42 rfl) (.alone)
  | BINOP_I32_SHL => exact .row (in_2 43 rfl) (.alone)
  | BINOP_I32_SHR_S => exact .row (in_2 44 rfl) (.alone)
  | BINOP_I32_SHR_U => exact .row (in_2 45 rfl) (.alone)
  | BINOP_I32_ROTL => exact .row (in_2 46 rfl) (.alone)
  | BINOP_I32_ROTR => exact .row (in_2 47 rfl) (.alone)
  | BINOP_I64_ADD => exact .row (in_2 48 rfl) (.alone)
  | BINOP_I64_SUB => exact .row (in_2 49 rfl) (.alone)
  | BINOP_I64_MUL => exact .row (in_2 50 rfl) (.alone)
  | BINOP_I64_DIV_S => exact .row (in_2 51 rfl) (.alone)
  | BINOP_I64_DIV_U => exact .row (in_2 52 rfl) (.alone)
  | BINOP_I64_REM_S => exact .row (in_2 53 rfl) (.alone)
  | BINOP_I64_REM_U => exact .row (in_2 54 rfl) (.alone)
  | BINOP_I64_AND => exact .row (in_2 55 rfl) (.alone)
  | BINOP_I64_OR => exact .row (in_2 56 rfl) (.alone)
  | BINOP_I64_XOR => exact .row (in_2 57 rfl) (.alone)
  | BINOP_I64_SHL => exact .row (in_2 58 rfl) (.alone)
  | BINOP_I64_SHR_S => exact .row (in_2 59 rfl) (.alone)
  | BINOP_I64_SHR_U => exact .row (in_2 60 rfl) (.alone)
  | BINOP_I64_ROTL => exact .row (in_2 61 rfl) (.alone)
  | BINOP_I64_ROTR => exact .row (in_2 62 rfl) (.alone)
  | WIDEOP_I64_ADD128 _ => exact .row (in_2 63 rfl) (.alone)
  | WIDEOP_I64_SUB128 _ => exact .row (in_2 64 rfl) (.alone)
  | EXTWIDEOP_I64_MUL_WIDE_S _ => exact .row (in_2 65 rfl) (.alone)
  | EXTWIDEOP_I64_MUL_WIDE_U _ => exact .row (in_2 66 rfl) (.alone)
  | BINOP_F32_ADD => exact .row (in_2 67 rfl) (.alone)
  | BINOP_F32_SUB => exact .row (in_2 68 rfl) (.alone)
  | BINOP_F32_MUL => exact .row (in_2 69 rfl) (.alone)
  | BINOP_F32_DIV => exact .row (in_2 70 rfl) (.alone)
  | BINOP_F32_MIN => exact .row (in_2 71 rfl) (.alone)
  | BINOP_F32_MAX => exact .row (in_2 72 rfl) (.alone)
  | BINOP_F32_COPYSIGN => exact .row (in_2 73 rfl) (.alone)
  | BINOP_F64_ADD => exact .row (in_2 74 rfl) (.alone)
  | BINOP_F64_SUB => exact .row (in_2 75 rfl) (.alone)
  | BINOP_F64_MUL => exact .row (in_2 76 rfl) (.alone)
  | BINOP_F64_DIV => exact .row (in_2 77 rfl) (.alone)
  | BINOP_F64_MIN => exact .row (in_2 78 rfl) (.alone)
  | BINOP_F64_MAX => exact .row (in_2 79 rfl) (.alone)
  | BINOP_F64_COPYSIGN => exact .row (in_2 80 rfl) (.alone)
  | CVTOP_I32_I64_WRAP _ => exact .row (in_2 81 rfl) (.alone)
  | CVTOP_I32_F32_TRUNC_S => exact .row (in_2 82 rfl) (.alone)
  | CVTOP_I32_F32_TRUNC_U => exact .row (in_2 83 rfl) (.alone)
  | CVTOP_I32_F64_TRUNC_S => exact .row (in_2 84 rfl) (.alone)
  | CVTOP_I32_F64_TRUNC_U => exact .row (in_2 85 rfl) (.alone)
  | CVTOP_I32_F32_TRUNC_SAT_S => exact .row (in_2 86 rfl) (.alone)
  | CVTOP_I32_F32_TRUNC_SAT_U => exact .row (in_2 87 rfl) (.alone)
  | CVTOP_I32_F64_TRUNC_SAT_S => exact .row (in_2 88 rfl) (.alone)
  | CVTOP_I32_F64_TRUNC_SAT_U => exact .row (in_2 89 rfl) (.alone)
  | CVTOP_I64_I32_EXTEND_S _ => exact .row (in_2 90 rfl) (.alone)
  | CVTOP_I64_I32_EXTEND_U _ => exact .row (in_2 91 rfl) (.alone)
  | CVTOP_I64_F32_TRUNC_S => exact .row (in_2 92 rfl) (.alone)
  | CVTOP_I64_F32_TRUNC_U => exact .row (in_2 93 rfl) (.alone)
  | CVTOP_I64_F64_TRUNC_S => exact .row (in_2 94 rfl) (.alone)
  | CVTOP_I64_F64_TRUNC_U => exact .row (in_2 95 rfl) (.alone)
  | CVTOP_I64_F32_TRUNC_SAT_S => exact .row (in_2 96 rfl) (.alone)
  | CVTOP_I64_F32_TRUNC_SAT_U => exact .row (in_2 97 rfl) (.alone)
  | CVTOP_I64_F64_TRUNC_SAT_S => exact .row (in_2 98 rfl) (.alone)
  | CVTOP_I64_F64_TRUNC_SAT_U => exact .row (in_2 99 rfl) (.alone)
  | CVTOP_F32_F64_DEMOTE _ => exact .row (in_3 0 rfl) (.alone)
  | CVTOP_F32_I32_CONVERT_S => exact .row (in_3 1 rfl) (.alone)
  | CVTOP_F32_I32_CONVERT_U => exact .row (in_3 2 rfl) (.alone)
  | CVTOP_F32_I64_CONVERT_S => exact .row (in_3 3 rfl) (.alone)
  | CVTOP_F32_I64_CONVERT_U => exact .row (in_3 4 rfl) (.alone)
  | CVTOP_F64_F32_PROMOTE _ => exact .row (in_3 5 rfl) (.alone)
  | CVTOP_F64_I32_CONVERT_S => exact .row (in_3 6 rfl) (.alone)
  | CVTOP_F64_I32_CONVERT_U => exact .row (in_3 7 rfl) (.alone)
  | CVTOP_F64_I64_CONVERT_S => exact .row (in_3 8 rfl) (.alone)
  | CVTOP_F64_I64_CONVERT_U => exact .row (in_3 9 rfl) (.alone)
  | CVTOP_I32_F32_REINTERPRET _ => exact .row (in_3 10 rfl) (.alone)
  | CVTOP_I64_F64_REINTERPRET _ => exact .row (in_3 11 rfl) (.alone)
  | CVTOP_F32_I32_REINTERPRET _ => exact .row (in_3 12 rfl) (.alone)
  | CVTOP_F64_I64_REINTERPRET _ => exact .row (in_3 13 rfl) (.alone)
  | VCONST_V128 g_1 g_2 g_3 g_4 g_5 => exact .hand (hand_VCONST_V128 g_1 g_2 g_3 g_4 g_5)
  | VCONST_V128_2 g_1 g_2 g_3 g_4 g_5 => exact .hand (hand_VCONST_V128_2 g_1 g_2 g_3 g_4 g_5)
  | VCONST_V128_3 g_1 g_2 g_3 g_4 g_5 => exact .hand (hand_VCONST_V128_3 g_1 g_2 g_3 g_4 g_5)
  | VCONST_V128_4 g_1 g_2 g_3 g_4 g_5 => exact .hand (hand_VCONST_V128_4 g_1 g_2 g_3 g_4 g_5)
  | VCONST_V128_5 g_1 g_2 g_3 g_4 g_5 => exact .hand (hand_VCONST_V128_5 g_1 g_2 g_3 g_4 g_5)
  | VCONST_V128_6 g_1 g_2 g_3 g_4 g_5 => exact .hand (hand_VCONST_V128_6 g_1 g_2 g_3 g_4 g_5)
  | VSHUFFLE_X_I8_16 _ _ _ _ g_1 g_2 g_3 => exact .hand (hand_VSHUFFLE_X_I8_16 g_1 g_2 g_3)
  | VSWIZZLOP_X_I8_16_SWIZZLE _ _ _ => exact .row (in_3 14 rfl) (.alone)
  | VSWIZZLOP_X_I8_16_RELAXED_SWIZZLE _ _ _ => exact .row (in_3 15 rfl) (.alone)
  | VSPLAT_X_I8_16 _ _ => exact .row (in_3 16 rfl) (.alone)
  | VSPLAT_X_I16_8 _ _ => exact .row (in_3 17 rfl) (.alone)
  | VSPLAT_X_I32_4 _ _ => exact .row (in_3 18 rfl) (.alone)
  | VSPLAT_X_I64_2 _ _ => exact .row (in_3 19 rfl) (.alone)
  | VSPLAT_X_F32_4 _ _ => exact .row (in_3 20 rfl) (.alone)
  | VSPLAT_X_F64_2 _ _ => exact .row (in_3 21 rfl) (.alone)
  | VEXTRACT_LANE_X_I8_16_S _ _ _ g_1 => exact .row (in_3 22 rfl) (.lane g_1)
  | VEXTRACT_LANE_X_I8_16_U _ _ _ g_1 => exact .row (in_3 23 rfl) (.lane g_1)
  | VEXTRACT_LANE_X_I16_8_S _ _ _ g_1 => exact .row (in_3 24 rfl) (.lane g_1)
  | VEXTRACT_LANE_X_I16_8_U _ _ _ g_1 => exact .row (in_3 25 rfl) (.lane g_1)
  | VEXTRACT_LANE_X_I32_4 _ _ _ g_1 => exact .row (in_3 26 rfl) (.lane g_1)
  | VEXTRACT_LANE_X_I64_2 _ _ _ g_1 => exact .row (in_3 27 rfl) (.lane g_1)
  | VEXTRACT_LANE_X_F32_4 _ _ _ g_1 => exact .row (in_3 28 rfl) (.lane g_1)
  | VEXTRACT_LANE_X_F64_2 _ _ _ g_1 => exact .row (in_3 29 rfl) (.lane g_1)
  | VREPLACE_LANE_X_I8_16 _ _ g_1 => exact .row (in_3 30 rfl) (.lane g_1)
  | VREPLACE_LANE_X_I16_8 _ _ g_1 => exact .row (in_3 31 rfl) (.lane g_1)
  | VREPLACE_LANE_X_I32_4 _ _ g_1 => exact .row (in_3 32 rfl) (.lane g_1)
  | VREPLACE_LANE_X_I64_2 _ _ g_1 => exact .row (in_3 33 rfl) (.lane g_1)
  | VREPLACE_LANE_X_F32_4 _ _ g_1 => exact .row (in_3 34 rfl) (.lane g_1)
  | VREPLACE_LANE_X_F64_2 _ _ g_1 => exact .row (in_3 35 rfl) (.lane g_1)
  | VVTESTOP_V128_ANY_TRUE => exact .row (in_3 36 rfl) (.alone)
  | VTESTOP_X_I8_16_ALL_TRUE _ _ => exact .row (in_3 37 rfl) (.alone)
  | VTESTOP_X_I16_8_ALL_TRUE _ _ => exact .row (in_3 38 rfl) (.alone)
  | VTESTOP_X_I32_4_ALL_TRUE _ _ => exact .row (in_3 39 rfl) (.alone)
  | VTESTOP_X_I64_2_ALL_TRUE _ _ => exact .row (in_3 40 rfl) (.alone)
  | VRELOP_X_I8_16_EQ _ _ => exact .row (in_3 41 rfl) (.alone)
  | VRELOP_X_I8_16_NE _ _ => exact .row (in_3 42 rfl) (.alone)
  | VRELOP_X_I8_16_LT_S _ _ _ => exact .row (in_3 43 rfl) (.alone)
  | VRELOP_X_I8_16_LT_U _ _ _ => exact .row (in_3 44 rfl) (.alone)
  | VRELOP_X_I8_16_GT_S _ _ _ => exact .row (in_3 45 rfl) (.alone)
  | VRELOP_X_I8_16_GT_U _ _ _ => exact .row (in_3 46 rfl) (.alone)
  | VRELOP_X_I8_16_LE_S _ _ _ => exact .row (in_3 47 rfl) (.alone)
  | VRELOP_X_I8_16_LE_U _ _ _ => exact .row (in_3 48 rfl) (.alone)
  | VRELOP_X_I8_16_GE_S _ _ _ => exact .row (in_3 49 rfl) (.alone)
  | VRELOP_X_I8_16_GE_U _ _ _ => exact .row (in_3 50 rfl) (.alone)
  | VRELOP_X_I16_8_EQ _ _ => exact .row (in_3 51 rfl) (.alone)
  | VRELOP_X_I16_8_NE _ _ => exact .row (in_3 52 rfl) (.alone)
  | VRELOP_X_I16_8_LT_S _ _ _ => exact .row (in_3 53 rfl) (.alone)
  | VRELOP_X_I16_8_LT_U _ _ _ => exact .row (in_3 54 rfl) (.alone)
  | VRELOP_X_I16_8_GT_S _ _ _ => exact .row (in_3 55 rfl) (.alone)
  | VRELOP_X_I16_8_GT_U _ _ _ => exact .row (in_3 56 rfl) (.alone)
  | VRELOP_X_I16_8_LE_S _ _ _ => exact .row (in_3 57 rfl) (.alone)
  | VRELOP_X_I16_8_LE_U _ _ _ => exact .row (in_3 58 rfl) (.alone)
  | VRELOP_X_I16_8_GE_S _ _ _ => exact .row (in_3 59 rfl) (.alone)
  | VRELOP_X_I16_8_GE_U _ _ _ => exact .row (in_3 60 rfl) (.alone)
  | VRELOP_X_I32_4_EQ _ _ => exact .row (in_3 61 rfl) (.alone)
  | VRELOP_X_I32_4_NE _ _ => exact .row (in_3 62 rfl) (.alone)
  | VRELOP_X_I32_4_LT_S _ _ _ => exact .row (in_3 63 rfl) (.alone)
  | VRELOP_X_I32_4_LT_U _ _ _ => exact .row (in_3 64 rfl) (.alone)
  | VRELOP_X_I32_4_GT_S _ _ _ => exact .row (in_3 65 rfl) (.alone)
  | VRELOP_X_I32_4_GT_U _ _ _ => exact .row (in_3 66 rfl) (.alone)
  | VRELOP_X_I32_4_LE_S _ _ _ => exact .row (in_3 67 rfl) (.alone)
  | VRELOP_X_I32_4_LE_U _ _ _ => exact .row (in_3 68 rfl) (.alone)
  | VRELOP_X_I32_4_GE_S _ _ _ => exact .row (in_3 69 rfl) (.alone)
  | VRELOP_X_I32_4_GE_U _ _ _ => exact .row (in_3 70 rfl) (.alone)
  | VRELOP_X_I64_2_EQ _ _ => exact .row (in_3 71 rfl) (.alone)
  | VRELOP_X_I64_2_NE _ _ => exact .row (in_3 72 rfl) (.alone)
  | VRELOP_X_I64_2_LT_S _ _ _ => exact .row (in_3 73 rfl) (.alone)
  | VRELOP_X_I64_2_GT_S _ _ _ => exact .row (in_3 74 rfl) (.alone)
  | VRELOP_X_I64_2_LE_S _ _ _ => exact .row (in_3 75 rfl) (.alone)
  | VRELOP_X_I64_2_GE_S _ _ _ => exact .row (in_3 76 rfl) (.alone)
  | VRELOP_X_F32_4_EQ _ _ => exact .row (in_3 77 rfl) (.alone)
  | VRELOP_X_F32_4_NE _ _ => exact .row (in_3 78 rfl) (.alone)
  | VRELOP_X_F32_4_LT _ _ => exact .row (in_3 79 rfl) (.alone)
  | VRELOP_X_F32_4_GT _ _ => exact .row (in_3 80 rfl) (.alone)
  | VRELOP_X_F32_4_LE _ _ => exact .row (in_3 81 rfl) (.alone)
  | VRELOP_X_F32_4_GE _ _ => exact .row (in_3 82 rfl) (.alone)
  | VRELOP_X_F64_2_EQ _ _ => exact .row (in_3 83 rfl) (.alone)
  | VRELOP_X_F64_2_NE _ _ => exact .row (in_3 84 rfl) (.alone)
  | VRELOP_X_F64_2_LT _ _ => exact .row (in_3 85 rfl) (.alone)
  | VRELOP_X_F64_2_GT _ _ => exact .row (in_3 86 rfl) (.alone)
  | VRELOP_X_F64_2_LE _ _ => exact .row (in_3 87 rfl) (.alone)
  | VRELOP_X_F64_2_GE _ _ => exact .row (in_3 88 rfl) (.alone)
  | VVUNOP_V128_NOT => exact .row (in_3 89 rfl) (.alone)
  | VUNOP_X_I8_16_ABS _ _ => exact .row (in_3 90 rfl) (.alone)
  | VUNOP_X_I8_16_NEG _ _ => exact .row (in_3 91 rfl) (.alone)
  | VUNOP_X_I8_16_POPCNT _ _ _ => exact .row (in_3 92 rfl) (.alone)
  | VUNOP_X_I16_8_ABS _ _ => exact .row (in_3 93 rfl) (.alone)
  | VUNOP_X_I16_8_NEG _ _ => exact .row (in_3 94 rfl) (.alone)
  | VUNOP_X_I32_4_ABS _ _ => exact .row (in_3 95 rfl) (.alone)
  | VUNOP_X_I32_4_NEG _ _ => exact .row (in_3 96 rfl) (.alone)
  | VUNOP_X_I64_2_ABS _ _ => exact .row (in_3 97 rfl) (.alone)
  | VUNOP_X_I64_2_NEG _ _ => exact .row (in_3 98 rfl) (.alone)
  | VUNOP_X_F32_4_ABS _ _ => exact .row (in_3 99 rfl) (.alone)
  | VUNOP_X_F32_4_NEG _ _ => exact .row (in_4 0 rfl) (.alone)
  | VUNOP_X_F32_4_SQRT _ _ => exact .row (in_4 1 rfl) (.alone)
  | VUNOP_X_F32_4_CEIL _ _ => exact .row (in_4 2 rfl) (.alone)
  | VUNOP_X_F32_4_FLOOR _ _ => exact .row (in_4 3 rfl) (.alone)
  | VUNOP_X_F32_4_TRUNC _ _ => exact .row (in_4 4 rfl) (.alone)
  | VUNOP_X_F32_4_NEAREST _ _ => exact .row (in_4 5 rfl) (.alone)
  | VUNOP_X_F64_2_ABS _ _ => exact .row (in_4 6 rfl) (.alone)
  | VUNOP_X_F64_2_NEG _ _ => exact .row (in_4 7 rfl) (.alone)
  | VUNOP_X_F64_2_SQRT _ _ => exact .row (in_4 8 rfl) (.alone)
  | VUNOP_X_F64_2_CEIL _ _ => exact .row (in_4 9 rfl) (.alone)
  | VUNOP_X_F64_2_FLOOR _ _ => exact .row (in_4 10 rfl) (.alone)
  | VUNOP_X_F64_2_TRUNC _ _ => exact .row (in_4 11 rfl) (.alone)
  | VUNOP_X_F64_2_NEAREST _ _ => exact .row (in_4 12 rfl) (.alone)
  | VVBINOP_V128_AND => exact .row (in_4 13 rfl) (.alone)
  | VVBINOP_V128_ANDNOT => exact .row (in_4 14 rfl) (.alone)
  | VVBINOP_V128_OR => exact .row (in_4 15 rfl) (.alone)
  | VVBINOP_V128_XOR => exact .row (in_4 16 rfl) (.alone)
  | VBINOP_X_I8_16_ADD _ _ => exact .row (in_4 17 rfl) (.alone)
  | VBINOP_X_I8_16_ADD_SAT_S _ _ _ => exact .row (in_4 18 rfl) (.alone)
  | VBINOP_X_I8_16_ADD_SAT_U _ _ _ => exact .row (in_4 19 rfl) (.alone)
  | VBINOP_X_I8_16_SUB _ _ => exact .row (in_4 20 rfl) (.alone)
  | VBINOP_X_I8_16_SUB_SAT_S _ _ _ => exact .row (in_4 21 rfl) (.alone)
  | VBINOP_X_I8_16_SUB_SAT_U _ _ _ => exact .row (in_4 22 rfl) (.alone)
  | VBINOP_X_I8_16_MIN_S _ _ _ => exact .row (in_4 23 rfl) (.alone)
  | VBINOP_X_I8_16_MIN_U _ _ _ => exact .row (in_4 24 rfl) (.alone)
  | VBINOP_X_I8_16_MAX_S _ _ _ => exact .row (in_4 25 rfl) (.alone)
  | VBINOP_X_I8_16_MAX_U _ _ _ => exact .row (in_4 26 rfl) (.alone)
  | VBINOP_X_I8_16_AVGR_U _ _ _ => exact .row (in_4 27 rfl) (.alone)
  | VBINOP_X_I16_8_ADD _ _ => exact .row (in_4 28 rfl) (.alone)
  | VBINOP_X_I16_8_ADD_SAT_S _ _ _ => exact .row (in_4 29 rfl) (.alone)
  | VBINOP_X_I16_8_ADD_SAT_U _ _ _ => exact .row (in_4 30 rfl) (.alone)
  | VBINOP_X_I16_8_SUB _ _ => exact .row (in_4 31 rfl) (.alone)
  | VBINOP_X_I16_8_SUB_SAT_S _ _ _ => exact .row (in_4 32 rfl) (.alone)
  | VBINOP_X_I16_8_SUB_SAT_U _ _ _ => exact .row (in_4 33 rfl) (.alone)
  | VBINOP_X_I16_8_MUL _ _ _ => exact .row (in_4 34 rfl) (.alone)
  | VBINOP_X_I16_8_MIN_S _ _ _ => exact .row (in_4 35 rfl) (.alone)
  | VBINOP_X_I16_8_MIN_U _ _ _ => exact .row (in_4 36 rfl) (.alone)
  | VBINOP_X_I16_8_MAX_S _ _ _ => exact .row (in_4 37 rfl) (.alone)
  | VBINOP_X_I16_8_MAX_U _ _ _ => exact .row (in_4 38 rfl) (.alone)
  | VBINOP_X_I16_8_AVGR_U _ _ _ => exact .row (in_4 39 rfl) (.alone)
  | VBINOP_X_I16_8_Q15MULR_SAT_S _ _ _ => exact .row (in_4 40 rfl) (.alone)
  | VBINOP_X_I16_8_RELAXED_Q15MULR_S _ _ _ => exact .row (in_4 41 rfl) (.alone)
  | VBINOP_X_I32_4_ADD _ _ => exact .row (in_4 42 rfl) (.alone)
  | VBINOP_X_I32_4_SUB _ _ => exact .row (in_4 43 rfl) (.alone)
  | VBINOP_X_I32_4_MUL _ _ _ => exact .row (in_4 44 rfl) (.alone)
  | VBINOP_X_I32_4_MIN_S _ _ _ => exact .row (in_4 45 rfl) (.alone)
  | VBINOP_X_I32_4_MIN_U _ _ _ => exact .row (in_4 46 rfl) (.alone)
  | VBINOP_X_I32_4_MAX_S _ _ _ => exact .row (in_4 47 rfl) (.alone)
  | VBINOP_X_I32_4_MAX_U _ _ _ => exact .row (in_4 48 rfl) (.alone)
  | VBINOP_X_I64_2_ADD _ _ => exact .row (in_4 49 rfl) (.alone)
  | VBINOP_X_I64_2_SUB _ _ => exact .row (in_4 50 rfl) (.alone)
  | VBINOP_X_I64_2_MUL _ _ _ => exact .row (in_4 51 rfl) (.alone)
  | VBINOP_X_F32_4_ADD _ _ => exact .row (in_4 52 rfl) (.alone)
  | VBINOP_X_F32_4_SUB _ _ => exact .row (in_4 53 rfl) (.alone)
  | VBINOP_X_F32_4_MUL _ _ => exact .row (in_4 54 rfl) (.alone)
  | VBINOP_X_F32_4_DIV _ _ => exact .row (in_4 55 rfl) (.alone)
  | VBINOP_X_F32_4_MIN _ _ => exact .row (in_4 56 rfl) (.alone)
  | VBINOP_X_F32_4_MAX _ _ => exact .row (in_4 57 rfl) (.alone)
  | VBINOP_X_F32_4_PMIN _ _ => exact .row (in_4 58 rfl) (.alone)
  | VBINOP_X_F32_4_PMAX _ _ => exact .row (in_4 59 rfl) (.alone)
  | VBINOP_X_F32_4_RELAXED_MIN _ _ => exact .row (in_4 60 rfl) (.alone)
  | VBINOP_X_F32_4_RELAXED_MAX _ _ => exact .row (in_4 61 rfl) (.alone)
  | VBINOP_X_F64_2_ADD _ _ => exact .row (in_4 62 rfl) (.alone)
  | VBINOP_X_F64_2_SUB _ _ => exact .row (in_4 63 rfl) (.alone)
  | VBINOP_X_F64_2_MUL _ _ => exact .row (in_4 64 rfl) (.alone)
  | VBINOP_X_F64_2_DIV _ _ => exact .row (in_4 65 rfl) (.alone)
  | VBINOP_X_F64_2_MIN _ _ => exact .row (in_4 66 rfl) (.alone)
  | VBINOP_X_F64_2_MAX _ _ => exact .row (in_4 67 rfl) (.alone)
  | VBINOP_X_F64_2_PMIN _ _ => exact .row (in_4 68 rfl) (.alone)
  | VBINOP_X_F64_2_PMAX _ _ => exact .row (in_4 69 rfl) (.alone)
  | VBINOP_X_F64_2_RELAXED_MIN _ _ => exact .row (in_4 70 rfl) (.alone)
  | VBINOP_X_F64_2_RELAXED_MAX _ _ => exact .row (in_4 71 rfl) (.alone)
  | VVTERNOP_V128_BITSELECT => exact .row (in_4 72 rfl) (.alone)
  | VTERNOP_X_I8_16_RELAXED_LANESELECT _ _ => exact .row (in_4 73 rfl) (.alone)
  | VTERNOP_X_I16_8_RELAXED_LANESELECT _ _ => exact .row (in_4 74 rfl) (.alone)
  | VTERNOP_X_I32_4_RELAXED_LANESELECT _ _ => exact .row (in_4 75 rfl) (.alone)
  | VTERNOP_X_I64_2_RELAXED_LANESELECT _ _ => exact .row (in_4 76 rfl) (.alone)
  | VTERNOP_X_F32_4_RELAXED_MADD _ _ => exact .row (in_4 77 rfl) (.alone)
  | VTERNOP_X_F32_4_RELAXED_NMADD _ _ => exact .row (in_4 78 rfl) (.alone)
  | VTERNOP_X_F64_2_RELAXED_MADD _ _ => exact .row (in_4 79 rfl) (.alone)
  | VTERNOP_X_F64_2_RELAXED_NMADD _ _ => exact .row (in_4 80 rfl) (.alone)
  | VSHIFTOP_X_I8_16_SHL _ _ _ => exact .row (in_4 81 rfl) (.alone)
  | VSHIFTOP_X_I8_16_SHR_S _ _ _ => exact .row (in_4 82 rfl) (.alone)
  | VSHIFTOP_X_I8_16_SHR_U _ _ _ => exact .row (in_4 83 rfl) (.alone)
  | VSHIFTOP_X_I16_8_SHL _ _ _ => exact .row (in_4 84 rfl) (.alone)
  | VSHIFTOP_X_I16_8_SHR_S _ _ _ => exact .row (in_4 85 rfl) (.alone)
  | VSHIFTOP_X_I16_8_SHR_U _ _ _ => exact .row (in_4 86 rfl) (.alone)
  | VSHIFTOP_X_I32_4_SHL _ _ _ => exact .row (in_4 87 rfl) (.alone)
  | VSHIFTOP_X_I32_4_SHR_S _ _ _ => exact .row (in_4 88 rfl) (.alone)
  | VSHIFTOP_X_I32_4_SHR_U _ _ _ => exact .row (in_4 89 rfl) (.alone)
  | VSHIFTOP_X_I64_2_SHL _ _ _ => exact .row (in_4 90 rfl) (.alone)
  | VSHIFTOP_X_I64_2_SHR_S _ _ _ => exact .row (in_4 91 rfl) (.alone)
  | VSHIFTOP_X_I64_2_SHR_U _ _ _ => exact .row (in_4 92 rfl) (.alone)
  | VBITMASK_X_I8_16 _ _ _ => exact .row (in_4 93 rfl) (.alone)
  | VBITMASK_X_I16_8 _ _ _ => exact .row (in_4 94 rfl) (.alone)
  | VBITMASK_X_I32_4 _ _ _ => exact .row (in_4 95 rfl) (.alone)
  | VBITMASK_X_I64_2 _ _ _ => exact .row (in_4 96 rfl) (.alone)
  | VNARROW_X_I8_16_X_I16_8_S _ _ _ _ _ _ _ => exact .row (in_4 97 rfl) (.alone)
  | VNARROW_X_I8_16_X_I16_8_U _ _ _ _ _ _ _ => exact .row (in_4 98 rfl) (.alone)
  | VNARROW_X_I16_8_X_I32_4_S _ _ _ _ _ _ _ => exact .row (in_4 99 rfl) (.alone)
  | VNARROW_X_I16_8_X_I32_4_U _ _ _ _ _ _ _ => exact .row (in_5 0 rfl) (.alone)
  | VCVTOP_X_I16_8_X_I8_16_EXTEND_LOW_S _ _ _ _ _ => exact .row (in_5 1 rfl) (.alone)
  | VCVTOP_X_I16_8_X_I8_16_EXTEND_LOW_U _ _ _ _ _ => exact .row (in_5 2 rfl) (.alone)
  | VCVTOP_X_I16_8_X_I8_16_EXTEND_HIGH_S _ _ _ _ _ => exact .row (in_5 3 rfl) (.alone)
  | VCVTOP_X_I16_8_X_I8_16_EXTEND_HIGH_U _ _ _ _ _ => exact .row (in_5 4 rfl) (.alone)
  | VCVTOP_X_I32_4_X_I16_8_EXTEND_LOW_S _ _ _ _ _ => exact .row (in_5 5 rfl) (.alone)
  | VCVTOP_X_I32_4_X_I16_8_EXTEND_LOW_U _ _ _ _ _ => exact .row (in_5 6 rfl) (.alone)
  | VCVTOP_X_I32_4_X_I16_8_EXTEND_HIGH_S _ _ _ _ _ => exact .row (in_5 7 rfl) (.alone)
  | VCVTOP_X_I32_4_X_I16_8_EXTEND_HIGH_U _ _ _ _ _ => exact .row (in_5 8 rfl) (.alone)
  | VCVTOP_X_I32_4_X_F32_4_TRUNC_SAT_S _ _ _ _ => exact .row (in_5 9 rfl) (.alone)
  | VCVTOP_X_I32_4_X_F32_4_TRUNC_SAT_U _ _ _ _ => exact .row (in_5 10 rfl) (.alone)
  | VCVTOP_X_I32_4_X_F64_2_TRUNC_SAT_S_ZERO _ _ _ _ _ => exact .row (in_5 11 rfl) (.alone)
  | VCVTOP_X_I32_4_X_F64_2_TRUNC_SAT_U_ZERO _ _ _ _ _ => exact .row (in_5 12 rfl) (.alone)
  | VCVTOP_X_I32_4_X_F32_4_RELAXED_TRUNC_S _ _ _ _ => exact .row (in_5 13 rfl) (.alone)
  | VCVTOP_X_I32_4_X_F32_4_RELAXED_TRUNC_U _ _ _ _ => exact .row (in_5 14 rfl) (.alone)
  | VCVTOP_X_I32_4_X_F64_2_RELAXED_TRUNC_S_ZERO _ _ _ _ _ => exact .row (in_5 15 rfl) (.alone)
  | VCVTOP_X_I32_4_X_F64_2_RELAXED_TRUNC_U_ZERO _ _ _ _ _ => exact .row (in_5 16 rfl) (.alone)
  | VCVTOP_X_I64_2_X_I32_4_EXTEND_LOW_S _ _ _ _ _ => exact .row (in_5 17 rfl) (.alone)
  | VCVTOP_X_I64_2_X_I32_4_EXTEND_LOW_U _ _ _ _ _ => exact .row (in_5 18 rfl) (.alone)
  | VCVTOP_X_I64_2_X_I32_4_EXTEND_HIGH_S _ _ _ _ _ => exact .row (in_5 19 rfl) (.alone)
  | VCVTOP_X_I64_2_X_I32_4_EXTEND_HIGH_U _ _ _ _ _ => exact .row (in_5 20 rfl) (.alone)
  | VCVTOP_X_F32_4_X_F64_2_DEMOTE_ZERO _ _ _ _ _ => exact .row (in_5 21 rfl) (.alone)
  | VCVTOP_X_F32_4_X_I32_4_CONVERT_S _ _ _ _ => exact .row (in_5 22 rfl) (.alone)
  | VCVTOP_X_F32_4_X_I32_4_CONVERT_U _ _ _ _ => exact .row (in_5 23 rfl) (.alone)
  | VCVTOP_X_F64_2_X_F32_4_PROMOTE_LOW _ _ _ _ _ => exact .row (in_5 24 rfl) (.alone)
  | VCVTOP_X_F64_2_X_I32_4_CONVERT_LOW_S _ _ _ _ _ => exact .row (in_5 25 rfl) (.alone)
  | VCVTOP_X_F64_2_X_I32_4_CONVERT_LOW_U _ _ _ _ _ => exact .row (in_5 26 rfl) (.alone)
  | VEXTUNOP_X_I16_8_X_I8_16_EXTADD_PAIRWISE_S _ _ _ _ _ _ _ => exact .row (in_5 27 rfl) (.alone)
  | VEXTUNOP_X_I16_8_X_I8_16_EXTADD_PAIRWISE_U _ _ _ _ _ _ _ => exact .row (in_5 28 rfl) (.alone)
  | VEXTUNOP_X_I32_4_X_I16_8_EXTADD_PAIRWISE_S _ _ _ _ _ _ _ => exact .row (in_5 29 rfl) (.alone)
  | VEXTUNOP_X_I32_4_X_I16_8_EXTADD_PAIRWISE_U _ _ _ _ _ _ _ => exact .row (in_5 30 rfl) (.alone)
  | VEXTBINOP_X_I16_8_X_I8_16_EXTMUL_LOW_S _ _ _ _ _ _ _ => exact .row (in_5 31 rfl) (.alone)
  | VEXTBINOP_X_I16_8_X_I8_16_EXTMUL_LOW_U _ _ _ _ _ _ _ => exact .row (in_5 32 rfl) (.alone)
  | VEXTBINOP_X_I16_8_X_I8_16_EXTMUL_HIGH_S _ _ _ _ _ _ _ => exact .row (in_5 33 rfl) (.alone)
  | VEXTBINOP_X_I16_8_X_I8_16_EXTMUL_HIGH_U _ _ _ _ _ _ _ => exact .row (in_5 34 rfl) (.alone)
  | VEXTBINOP_X_I16_8_X_I8_16_RELAXED_DOT_S _ _ _ _ _ _ _ => exact .row (in_5 35 rfl) (.alone)
  | VEXTBINOP_X_I32_4_X_I16_8_EXTMUL_LOW_S _ _ _ _ _ _ _ => exact .row (in_5 36 rfl) (.alone)
  | VEXTBINOP_X_I32_4_X_I16_8_EXTMUL_LOW_U _ _ _ _ _ _ _ => exact .row (in_5 37 rfl) (.alone)
  | VEXTBINOP_X_I32_4_X_I16_8_EXTMUL_HIGH_S _ _ _ _ _ _ _ => exact .row (in_5 38 rfl) (.alone)
  | VEXTBINOP_X_I32_4_X_I16_8_EXTMUL_HIGH_U _ _ _ _ _ _ _ => exact .row (in_5 39 rfl) (.alone)
  | VEXTBINOP_X_I32_4_X_I16_8_DOT_S _ _ _ _ _ _ _ => exact .row (in_5 40 rfl) (.alone)
  | VEXTBINOP_X_I64_2_X_I32_4_EXTMUL_LOW_S _ _ _ _ _ _ _ => exact .row (in_5 41 rfl) (.alone)
  | VEXTBINOP_X_I64_2_X_I32_4_EXTMUL_LOW_U _ _ _ _ _ _ _ => exact .row (in_5 42 rfl) (.alone)
  | VEXTBINOP_X_I64_2_X_I32_4_EXTMUL_HIGH_S _ _ _ _ _ _ _ => exact .row (in_5 43 rfl) (.alone)
  | VEXTBINOP_X_I64_2_X_I32_4_EXTMUL_HIGH_U _ _ _ _ _ _ _ => exact .row (in_5 44 rfl) (.alone)
  | VEXTTERNOP_X_I32_4_X_I8_16_RELAXED_DOT_ADD_S _ _ _ _ _ _ _ => exact .row (in_5 45 rfl) (.alone)
  | abbrev_call_indirect g_1 g_2 ih => exact .hand (hand_abbrev_call_indirect g_1 ih)
  | abbrev_return_call_indirect g_1 g_2 ih => exact .hand (hand_abbrev_return_call_indirect g_1 ih)
  | abbrev_table_get g_1 ih => exact without_index (in_0 20 rfl) rfl ih
  | abbrev_table_set g_1 ih => exact without_index (in_0 21 rfl) rfl ih
  | abbrev_table_size g_1 ih => exact without_index (in_0 22 rfl) rfl ih
  | abbrev_table_grow g_1 ih => exact without_index (in_0 23 rfl) rfl ih
  | abbrev_table_fill g_1 ih => exact without_index (in_0 24 rfl) rfl ih
  | abbrev_table_copy g_1 ih => exact without_indices (in_0 25 rfl) rfl ih
  | abbrev_table_init g_1 g_2 ih => exact without_first (in_0 26 rfl) rfl (by decide) g_1 ih
  | abbrev_i32_load g_1 g_2 ih => exact without_memory (in_0 28 rfl) ih
  | abbrev_i64_load g_1 g_2 ih => exact without_memory (in_0 29 rfl) ih
  | abbrev_f32_load g_1 g_2 ih => exact without_memory (in_0 30 rfl) ih
  | abbrev_f64_load g_1 g_2 ih => exact without_memory (in_0 31 rfl) ih
  | abbrev_i32_load8_s g_1 g_2 ih => exact without_memory (in_0 32 rfl) ih
  | abbrev_i32_load8_u g_1 g_2 ih => exact without_memory (in_0 33 rfl) ih
  | abbrev_i32_load16_s g_1 g_2 ih => exact without_memory (in_0 34 rfl) ih
  | abbrev_i32_load16_u g_1 g_2 ih => exact without_memory (in_0 35 rfl) ih
  | abbrev_i64_load8_s g_1 g_2 ih => exact without_memory (in_0 36 rfl) ih
  | abbrev_i64_load8_u g_1 g_2 ih => exact without_memory (in_0 37 rfl) ih
  | abbrev_i64_load16_s g_1 g_2 ih => exact without_memory (in_0 38 rfl) ih
  | abbrev_i64_load16_u g_1 g_2 ih => exact without_memory (in_0 39 rfl) ih
  | abbrev_i64_load32_s g_1 g_2 ih => exact without_memory (in_0 40 rfl) ih
  | abbrev_i64_load32_u g_1 g_2 ih => exact without_memory (in_0 41 rfl) ih
  | abbrev_v128_load g_1 g_2 ih => exact without_memory (in_0 42 rfl) ih
  | abbrev_v128_load8x8_s g_1 g_2 ih => exact without_memory (in_0 43 rfl) ih
  | abbrev_v128_load8x8_u g_1 g_2 ih => exact without_memory (in_0 44 rfl) ih
  | abbrev_v128_load16x4_s g_1 g_2 ih => exact without_memory (in_0 45 rfl) ih
  | abbrev_v128_load16x4_u g_1 g_2 ih => exact without_memory (in_0 46 rfl) ih
  | abbrev_v128_load32x2_s g_1 g_2 ih => exact without_memory (in_0 47 rfl) ih
  | abbrev_v128_load32x2_u g_1 g_2 ih => exact without_memory (in_0 48 rfl) ih
  | abbrev_v128_load8_splat g_1 g_2 ih => exact without_memory (in_0 49 rfl) ih
  | abbrev_v128_load16_splat g_1 g_2 ih => exact without_memory (in_0 50 rfl) ih
  | abbrev_v128_load32_splat g_1 g_2 ih => exact without_memory (in_0 51 rfl) ih
  | abbrev_v128_load64_splat g_1 g_2 ih => exact without_memory (in_0 52 rfl) ih
  | abbrev_v128_load32_zero g_1 g_2 ih => exact without_memory (in_0 53 rfl) ih
  | abbrev_v128_load64_zero g_1 g_2 ih => exact without_memory (in_0 54 rfl) ih
  | abbrev_v128_load8_lane g_1 g_2 g_3 ih => exact without_memory_lane (in_0 55 rfl) g_1 g_2 ih
  | abbrev_v128_load16_lane g_1 g_2 g_3 ih => exact without_memory_lane (in_0 56 rfl) g_1 g_2 ih
  | abbrev_v128_load32_lane g_1 g_2 g_3 ih => exact without_memory_lane (in_0 57 rfl) g_1 g_2 ih
  | abbrev_v128_load64_lane g_1 g_2 g_3 ih => exact without_memory_lane (in_0 58 rfl) g_1 g_2 ih
  | abbrev_i32_store g_1 g_2 ih => exact without_memory (in_0 59 rfl) ih
  | abbrev_i64_store g_1 g_2 ih => exact without_memory (in_0 60 rfl) ih
  | abbrev_f32_store g_1 g_2 ih => exact without_memory (in_0 61 rfl) ih
  | abbrev_f64_store g_1 g_2 ih => exact without_memory (in_0 62 rfl) ih
  | abbrev_i32_store8 g_1 g_2 ih => exact without_memory (in_0 63 rfl) ih
  | abbrev_i32_store16 g_1 g_2 ih => exact without_memory (in_0 64 rfl) ih
  | abbrev_i64_store8 g_1 g_2 ih => exact without_memory (in_0 65 rfl) ih
  | abbrev_i64_store16 g_1 g_2 ih => exact without_memory (in_0 66 rfl) ih
  | abbrev_i64_store32 g_1 g_2 ih => exact without_memory (in_0 67 rfl) ih
  | abbrev_v128_store g_1 g_2 ih => exact without_memory (in_0 68 rfl) ih
  | abbrev_v128_store8_lane g_1 g_2 g_3 ih => exact without_memory_lane (in_0 69 rfl) g_1 g_2 ih
  | abbrev_v128_store16_lane g_1 g_2 g_3 ih => exact without_memory_lane (in_0 70 rfl) g_1 g_2 ih
  | abbrev_v128_store32_lane g_1 g_2 g_3 ih => exact without_memory_lane (in_0 71 rfl) g_1 g_2 ih
  | abbrev_v128_store64_lane g_1 g_2 g_3 ih => exact without_memory_lane (in_0 72 rfl) g_1 g_2 ih
  | abbrev_memory_size g_1 ih => exact without_index (in_0 73 rfl) rfl ih
  | abbrev_memory_grow g_1 ih => exact without_index (in_0 74 rfl) rfl ih
  | abbrev_memory_fill g_1 ih => exact without_index (in_0 75 rfl) rfl ih
  | abbrev_memory_copy g_1 ih => exact without_indices (in_0 76 rfl) rfl ih
  | abbrev_memory_init g_1 g_2 ih => exact without_first (in_0 77 rfl) rfl (by decide) g_1 ih
  | abbrev_memory_atomic_notify g_1 g_2 ih => exact without_memory (in_0 78 rfl) ih
  | abbrev_memory_atomic_wait32 g_1 g_2 ih => exact without_memory (in_0 79 rfl) ih
  | abbrev_memory_atomic_wait64 g_1 g_2 ih => exact without_memory (in_0 80 rfl) ih
  | abbrev_i32_atomic_load g_1 g_2 ih => exact without_memory (in_0 82 rfl) ih
  | abbrev_i64_atomic_load g_1 g_2 ih => exact without_memory (in_0 83 rfl) ih
  | abbrev_i32_atomic_load8_u g_1 g_2 ih => exact without_memory (in_0 84 rfl) ih
  | abbrev_i32_atomic_load16_u g_1 g_2 ih => exact without_memory (in_0 85 rfl) ih
  | abbrev_i64_atomic_load8_u g_1 g_2 ih => exact without_memory (in_0 86 rfl) ih
  | abbrev_i64_atomic_load16_u g_1 g_2 ih => exact without_memory (in_0 87 rfl) ih
  | abbrev_i64_atomic_load32_u g_1 g_2 ih => exact without_memory (in_0 88 rfl) ih
  | abbrev_i32_atomic_store g_1 g_2 ih => exact without_memory (in_0 89 rfl) ih
  | abbrev_i64_atomic_store g_1 g_2 ih => exact without_memory (in_0 90 rfl) ih
  | abbrev_i32_atomic_store8 g_1 g_2 ih => exact without_memory (in_0 91 rfl) ih
  | abbrev_i32_atomic_store16 g_1 g_2 ih => exact without_memory (in_0 92 rfl) ih
  | abbrev_i64_atomic_store8 g_1 g_2 ih => exact without_memory (in_0 93 rfl) ih
  | abbrev_i64_atomic_store16 g_1 g_2 ih => exact without_memory (in_0 94 rfl) ih
  | abbrev_i64_atomic_store32 g_1 g_2 ih => exact without_memory (in_0 95 rfl) ih
  | abbrev_i32_atomic_rmw_add g_1 g_2 ih => exact without_memory (in_0 96 rfl) ih
  | abbrev_i64_atomic_rmw_add g_1 g_2 ih => exact without_memory (in_0 97 rfl) ih
  | abbrev_i32_atomic_rmw8_add_u g_1 g_2 ih => exact without_memory (in_0 98 rfl) ih
  | abbrev_i32_atomic_rmw16_add_u g_1 g_2 ih => exact without_memory (in_0 99 rfl) ih
  | abbrev_i64_atomic_rmw8_add_u g_1 g_2 ih => exact without_memory (in_1 0 rfl) ih
  | abbrev_i64_atomic_rmw16_add_u g_1 g_2 ih => exact without_memory (in_1 1 rfl) ih
  | abbrev_i64_atomic_rmw32_add_u g_1 g_2 ih => exact without_memory (in_1 2 rfl) ih
  | abbrev_i32_atomic_rmw_sub g_1 g_2 ih => exact without_memory (in_1 3 rfl) ih
  | abbrev_i64_atomic_rmw_sub g_1 g_2 ih => exact without_memory (in_1 4 rfl) ih
  | abbrev_i32_atomic_rmw8_sub_u g_1 g_2 ih => exact without_memory (in_1 5 rfl) ih
  | abbrev_i32_atomic_rmw16_sub_u g_1 g_2 ih => exact without_memory (in_1 6 rfl) ih
  | abbrev_i64_atomic_rmw8_sub_u g_1 g_2 ih => exact without_memory (in_1 7 rfl) ih
  | abbrev_i64_atomic_rmw16_sub_u g_1 g_2 ih => exact without_memory (in_1 8 rfl) ih
  | abbrev_i64_atomic_rmw32_sub_u g_1 g_2 ih => exact without_memory (in_1 9 rfl) ih
  | abbrev_i32_atomic_rmw_and g_1 g_2 ih => exact without_memory (in_1 10 rfl) ih
  | abbrev_i64_atomic_rmw_and g_1 g_2 ih => exact without_memory (in_1 11 rfl) ih
  | abbrev_i32_atomic_rmw8_and_u g_1 g_2 ih => exact without_memory (in_1 12 rfl) ih
  | abbrev_i32_atomic_rmw16_and_u g_1 g_2 ih => exact without_memory (in_1 13 rfl) ih
  | abbrev_i64_atomic_rmw8_and_u g_1 g_2 ih => exact without_memory (in_1 14 rfl) ih
  | abbrev_i64_atomic_rmw16_and_u g_1 g_2 ih => exact without_memory (in_1 15 rfl) ih
  | abbrev_i64_atomic_rmw32_and_u g_1 g_2 ih => exact without_memory (in_1 16 rfl) ih
  | abbrev_i32_atomic_rmw_or g_1 g_2 ih => exact without_memory (in_1 17 rfl) ih
  | abbrev_i64_atomic_rmw_or g_1 g_2 ih => exact without_memory (in_1 18 rfl) ih
  | abbrev_i32_atomic_rmw8_or_u g_1 g_2 ih => exact without_memory (in_1 19 rfl) ih
  | abbrev_i32_atomic_rmw16_or_u g_1 g_2 ih => exact without_memory (in_1 20 rfl) ih
  | abbrev_i64_atomic_rmw8_or_u g_1 g_2 ih => exact without_memory (in_1 21 rfl) ih
  | abbrev_i64_atomic_rmw16_or_u g_1 g_2 ih => exact without_memory (in_1 22 rfl) ih
  | abbrev_i64_atomic_rmw32_or_u g_1 g_2 ih => exact without_memory (in_1 23 rfl) ih
  | abbrev_i32_atomic_rmw_xor g_1 g_2 ih => exact without_memory (in_1 24 rfl) ih
  | abbrev_i64_atomic_rmw_xor g_1 g_2 ih => exact without_memory (in_1 25 rfl) ih
  | abbrev_i32_atomic_rmw8_xor_u g_1 g_2 ih => exact without_memory (in_1 26 rfl) ih
  | abbrev_i32_atomic_rmw16_xor_u g_1 g_2 ih => exact without_memory (in_1 27 rfl) ih
  | abbrev_i64_atomic_rmw8_xor_u g_1 g_2 ih => exact without_memory (in_1 28 rfl) ih
  | abbrev_i64_atomic_rmw16_xor_u g_1 g_2 ih => exact without_memory (in_1 29 rfl) ih
  | abbrev_i64_atomic_rmw32_xor_u g_1 g_2 ih => exact without_memory (in_1 30 rfl) ih
  | abbrev_i32_atomic_rmw_xchg g_1 g_2 ih => exact without_memory (in_1 31 rfl) ih
  | abbrev_i64_atomic_rmw_xchg g_1 g_2 ih => exact without_memory (in_1 32 rfl) ih
  | abbrev_i32_atomic_rmw8_xchg_u g_1 g_2 ih => exact without_memory (in_1 33 rfl) ih
  | abbrev_i32_atomic_rmw16_xchg_u g_1 g_2 ih => exact without_memory (in_1 34 rfl) ih
  | abbrev_i64_atomic_rmw8_xchg_u g_1 g_2 ih => exact without_memory (in_1 35 rfl) ih
  | abbrev_i64_atomic_rmw16_xchg_u g_1 g_2 ih => exact without_memory (in_1 36 rfl) ih
  | abbrev_i64_atomic_rmw32_xchg_u g_1 g_2 ih => exact without_memory (in_1 37 rfl) ih
  | abbrev_i32_atomic_rmw_cmpxchg g_1 g_2 ih => exact without_memory (in_1 38 rfl) ih
  | abbrev_i64_atomic_rmw_cmpxchg g_1 g_2 ih => exact without_memory (in_1 39 rfl) ih
  | abbrev_i32_atomic_rmw8_cmpxchg_u g_1 g_2 ih => exact without_memory (in_1 40 rfl) ih
  | abbrev_i32_atomic_rmw16_cmpxchg_u g_1 g_2 ih => exact without_memory (in_1 41 rfl) ih
  | abbrev_i64_atomic_rmw8_cmpxchg_u g_1 g_2 ih => exact without_memory (in_1 42 rfl) ih
  | abbrev_i64_atomic_rmw16_cmpxchg_u g_1 g_2 ih => exact without_memory (in_1 43 rfl) ih
  | abbrev_i64_atomic_rmw32_cmpxchg_u g_1 g_2 ih => exact without_memory (in_1 44 rfl) ih

end Wasm.Text
