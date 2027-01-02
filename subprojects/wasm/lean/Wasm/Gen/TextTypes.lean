import Wasm.Gen.TextValues

/-!
Generated from `specification/wasm-latest/6.2-text.types.spectec` of the WebAssembly specification. Do not edit.
-/

set_option linter.unusedVariables false

namespace Wasm

/-- `Tnumtype` -/
inductive Spec.Tnumtype : List String → NumType → Prop where
  | I32 :
      Spec.Tnumtype ["i32"] NumType.I32
  | I64 :
      Spec.Tnumtype ["i64"] NumType.I64
  | F32 :
      Spec.Tnumtype ["f32"] NumType.F32
  | F64 :
      Spec.Tnumtype ["f64"] NumType.F64

/-- `Tvectype` -/
inductive Spec.Tvectype : List String → VecType → Prop where
  | mk :
      Spec.Tvectype ["v128"] VecType.V128

/-- `Tabsheaptype` -/
inductive Spec.Tabsheaptype : List String → HeapType → Prop where
  | ANY :
      Spec.Tabsheaptype ["any"] HeapType.ANY
  | EQ :
      Spec.Tabsheaptype ["eq"] HeapType.EQ
  | I31 :
      Spec.Tabsheaptype ["i31"] HeapType.I31
  | STRUCT :
      Spec.Tabsheaptype ["struct"] HeapType.STRUCT
  | ARRAY :
      Spec.Tabsheaptype ["array"] HeapType.ARRAY
  | NONE :
      Spec.Tabsheaptype ["none"] HeapType.NONE
  | FUNC :
      Spec.Tabsheaptype ["func"] HeapType.FUNC
  | NOFUNC :
      Spec.Tabsheaptype ["nofunc"] HeapType.NOFUNC
  | EXN :
      Spec.Tabsheaptype ["exn"] HeapType.EXN
  | NOEXN :
      Spec.Tabsheaptype ["noexn"] HeapType.NOEXN
  | EXTERN :
      Spec.Tabsheaptype ["extern"] HeapType.EXTERN
  | NOEXTERN :
      Spec.Tabsheaptype ["noextern"] HeapType.NOEXTERN

/-- `Theaptype_` -/
inductive Spec.Theaptype_ : (I : IdCtxt) → List String → HeapType → Prop where
  | absheaptype {I : IdCtxt} {ht : HeapType} {bs : List String} :
      Spec.Tabsheaptype bs ht →
      Spec.Theaptype_ I bs ht
  | IDX {I : IdCtxt} {x : Idx} {bs : List String} :
      Spec.Ttypeidx_ I bs x →
      Spec.Theaptype_ I bs (HeapType.IDX x)

/-- `Tnull` -/
inductive Spec.Tnull : List String → Null → Prop where
  | mk :
      Spec.Tnull ["null"] Null.NULL

/-- `Treftype_` -/
inductive Spec.Treftype_ : (I : IdCtxt) → List String → RefType → Prop where
  | mk {I : IdCtxt} {null? : Option Null} {ht : HeapType} {bs? : Option (List String)} {bs_1 : List String} :
      null?.isSome = bs?.isSome →
      (∀ null bs, (null, bs) ∈ zip? null? bs? → Spec.Tnull bs null) →
      Spec.Theaptype_ I bs_1 ht →
      Spec.Treftype_ I (["(", "ref"] ++ bs?.getD [] ++ bs_1 ++ [")"]) (RefType.REF null? ht)
  | abbrev_anyref {I : IdCtxt} {reftype : RefType} :
      Spec.Treftype_ I ["(", "ref", "null", "any", ")"] reftype →
      Spec.Treftype_ I ["anyref"] reftype
  | abbrev_eqref {I : IdCtxt} {reftype : RefType} :
      Spec.Treftype_ I ["(", "ref", "null", "eq", ")"] reftype →
      Spec.Treftype_ I ["eqref"] reftype
  | abbrev_i31ref {I : IdCtxt} {reftype : RefType} :
      Spec.Treftype_ I ["(", "ref", "null", "i31", ")"] reftype →
      Spec.Treftype_ I ["i31ref"] reftype
  | abbrev_structref {I : IdCtxt} {reftype : RefType} :
      Spec.Treftype_ I ["(", "ref", "null", "struct", ")"] reftype →
      Spec.Treftype_ I ["structref"] reftype
  | abbrev_arrayref {I : IdCtxt} {reftype : RefType} :
      Spec.Treftype_ I ["(", "ref", "null", "array", ")"] reftype →
      Spec.Treftype_ I ["arrayref"] reftype
  | abbrev_nullref {I : IdCtxt} {reftype : RefType} :
      Spec.Treftype_ I ["(", "ref", "null", "none", ")"] reftype →
      Spec.Treftype_ I ["nullref"] reftype
  | abbrev_funcref {I : IdCtxt} {reftype : RefType} :
      Spec.Treftype_ I ["(", "ref", "null", "func", ")"] reftype →
      Spec.Treftype_ I ["funcref"] reftype
  | abbrev_nullfuncref {I : IdCtxt} {reftype : RefType} :
      Spec.Treftype_ I ["(", "ref", "null", "nofunc", ")"] reftype →
      Spec.Treftype_ I ["nullfuncref"] reftype
  | abbrev_exnref {I : IdCtxt} {reftype : RefType} :
      Spec.Treftype_ I ["(", "ref", "null", "exn", ")"] reftype →
      Spec.Treftype_ I ["exnref"] reftype
  | abbrev_nullexnref {I : IdCtxt} {reftype : RefType} :
      Spec.Treftype_ I ["(", "ref", "null", "noexn", ")"] reftype →
      Spec.Treftype_ I ["nullexnref"] reftype
  | abbrev_externref {I : IdCtxt} {reftype : RefType} :
      Spec.Treftype_ I ["(", "ref", "null", "extern", ")"] reftype →
      Spec.Treftype_ I ["externref"] reftype
  | abbrev_nullexternref {I : IdCtxt} {reftype : RefType} :
      Spec.Treftype_ I ["(", "ref", "null", "noextern", ")"] reftype →
      Spec.Treftype_ I ["nullexternref"] reftype

/-- `Tvaltype_` -/
inductive Spec.Tvaltype_ : (I : IdCtxt) → List String → ValType → Prop where
  | numtype {I : IdCtxt} {nt : NumType} {bs : List String} :
      Spec.Tnumtype bs nt →
      Spec.Tvaltype_ I bs nt.toValType
  | vectype {I : IdCtxt} {vt : VecType} {bs : List String} :
      Spec.Tvectype bs vt →
      Spec.Tvaltype_ I bs vt.toValType
  | reftype {I : IdCtxt} {rt : RefType} {bs : List String} :
      Spec.Treftype_ I bs rt →
      Spec.Tvaltype_ I bs rt.toValType

/-- `Tpacktype` -/
inductive Spec.Tpacktype : List String → PackType → Prop where
  | I8 :
      Spec.Tpacktype ["i8"] PackType.I8
  | I16 :
      Spec.Tpacktype ["i16"] PackType.I16

/-- `Tstoragetype_` -/
inductive Spec.Tstoragetype_ : (I : IdCtxt) → List String → StorageType → Prop where
  | valtype {I : IdCtxt} {t : ValType} {bs : List String} :
      Spec.Tvaltype_ I bs t →
      Spec.Tstoragetype_ I bs t.toStorageType
  | packtype {I : IdCtxt} {pt : PackType} {bs : List String} :
      Spec.Tpacktype bs pt →
      Spec.Tstoragetype_ I bs pt.toStorageType

/-- `Tfieldtype_` -/
inductive Spec.Tfieldtype_ : (I : IdCtxt) → List String → FieldType → Prop where
  | storagetype {I : IdCtxt} {zt : StorageType} {bs : List String} :
      Spec.Tstoragetype_ I bs zt →
      Spec.Tfieldtype_ I bs (FieldType.mk none zt)
  | MUT {I : IdCtxt} {zt : StorageType} {bs : List String} :
      Spec.Tstoragetype_ I bs zt →
      Spec.Tfieldtype_ I (["(", "mut"] ++ bs ++ [")"]) (FieldType.mk (some Mut.MUT) zt)

mutual
/-- `Tfield_` -/
inductive Spec.Tfield_ : (I : IdCtxt) → List String → FieldType × (Option Name) → Prop where
  | mk {I : IdCtxt} {ft : FieldType} {id? : Option Name} {bs? : Option (List String)} {bs_1 : List String} :
      id?.isSome = bs?.isSome →
      (∀ name bs, (name, bs) ∈ zip? id? bs? → Lexeme Spec.Tid bs name) →
      Spec.Tfieldtype_ I bs_1 ft →
      Spec.Tfield_ I (["(", "field"] ++ bs?.getD [] ++ bs_1 ++ [")"]) (ft, id?)

/-- Any number of `Tfield_`, some of which can be written as one. -/
inductive Spec.Tfield_.many : (I : IdCtxt) → List String → List (FieldType × (Option Name)) → Prop where
  | nil {I : IdCtxt} :
      Spec.Tfield_.many I [] []
  | cons {I : IdCtxt} {first rest : List String} {value : FieldType × (Option Name)} {values : List (FieldType × (Option Name))} :
      Spec.Tfield_ I first value →
      Spec.Tfield_.many I rest values →
      Spec.Tfield_.many I (first ++ rest) ([value] ++ values)
  | abbrev_field {I : IdCtxt} {bss : List (List String)} {fieldtypes : List FieldType}
      {vs : List (FieldType × (Option Name))} {rest : List String} :
      bss.length = fieldtypes.length →
      (∀ bs fieldtype, (bs, fieldtype) ∈ List.zip bss fieldtypes → Spec.Tfieldtype_ I bs fieldtype) →
      Spec.Tfield_.many I ((bss.map fun bs_1 => ["(", "field"] ++ bs_1 ++ [")"]).flatten ++ rest) vs →
      Spec.Tfield_.many I (["(", "field"] ++ bss.flatten ++ [")"] ++ rest) vs
end

mutual
/-- `Tparam_` -/
inductive Spec.Tparam_ : (I : IdCtxt) → List String → ValType × (Option Name) → Prop where
  | mk {I : IdCtxt} {t : ValType} {id? : Option Name} {bs? : Option (List String)} {bs_1 : List String} :
      id?.isSome = bs?.isSome →
      (∀ name bs, (name, bs) ∈ zip? id? bs? → Lexeme Spec.Tid bs name) →
      Spec.Tvaltype_ I bs_1 t →
      Spec.Tparam_ I (["(", "param"] ++ bs?.getD [] ++ bs_1 ++ [")"]) (t, id?)

/-- Any number of `Tparam_`, some of which can be written as one. -/
inductive Spec.Tparam_.many : (I : IdCtxt) → List String → List (ValType × (Option Name)) → Prop where
  | nil {I : IdCtxt} :
      Spec.Tparam_.many I [] []
  | cons {I : IdCtxt} {first rest : List String} {value : ValType × (Option Name)} {values : List (ValType × (Option Name))} :
      Spec.Tparam_ I first value →
      Spec.Tparam_.many I rest values →
      Spec.Tparam_.many I (first ++ rest) ([value] ++ values)
  | abbrev_param {I : IdCtxt} {bss : List (List String)} {valtypes : List ValType} {vs : List (ValType × (Option Name))}
      {rest : List String} :
      bss.length = valtypes.length →
      (∀ bs valtype, (bs, valtype) ∈ List.zip bss valtypes → Spec.Tvaltype_ I bs valtype) →
      Spec.Tparam_.many I ((bss.map fun bs_1 => ["(", "param"] ++ bs_1 ++ [")"]).flatten ++ rest) vs →
      Spec.Tparam_.many I (["(", "param"] ++ bss.flatten ++ [")"] ++ rest) vs
end

mutual
/-- `Tresult_` -/
inductive Spec.Tresult_ : (I : IdCtxt) → List String → ValType → Prop where
  | mk {I : IdCtxt} {t : ValType} {bs : List String} :
      Spec.Tvaltype_ I bs t →
      Spec.Tresult_ I (["(", "result"] ++ bs ++ [")"]) t

/-- Any number of `Tresult_`, some of which can be written as one. -/
inductive Spec.Tresult_.many : (I : IdCtxt) → List String → List ValType → Prop where
  | nil {I : IdCtxt} :
      Spec.Tresult_.many I [] []
  | cons {I : IdCtxt} {first rest : List String} {value : ValType} {values : List ValType} :
      Spec.Tresult_ I first value →
      Spec.Tresult_.many I rest values →
      Spec.Tresult_.many I (first ++ rest) ([value] ++ values)
  | abbrev_result {I : IdCtxt} {bss : List (List String)} {valtypes valtypes_1 : List ValType} {rest : List String} :
      bss.length = valtypes.length →
      (∀ bs valtype, (bs, valtype) ∈ List.zip bss valtypes → Spec.Tvaltype_ I bs valtype) →
      Spec.Tresult_.many I ((bss.map fun bs_1 => ["(", "result"] ++ bs_1 ++ [")"]).flatten ++ rest) valtypes_1 →
      Spec.Tresult_.many I (["(", "result"] ++ bss.flatten ++ [")"] ++ rest) valtypes_1
end

/-- `Tcomptype_` -/
inductive Spec.Tcomptype_ : (I : IdCtxt) → List String → CompType × IdCtxt → Prop where
  | STRUCT {I : IdCtxt} {fts : List FieldType} {id?s : List (Option Name)} {bs : List String} :
      fts.length = id?s.length →
      Spec.Tfield_.many I bs ((List.zip fts id?s).map fun (ft, id?) => (ft, id?)) →
      ((List.zip fts id?s).map fun (ft, id?) => (ft, id?)).length < 2 ^ 32 →
      Spec.Tcomptype_ I (["(", "struct"] ++ bs ++ [")"]) (CompType.STRUCT fts, { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := [], LABELS := [], FIELDS := [id?s], TYPEDEFS := [] : IdCtxt })
  | ARRAY {I : IdCtxt} {ft : FieldType} {bs : List String} :
      Spec.Tfieldtype_ I bs ft →
      Spec.Tcomptype_ I (["(", "array"] ++ bs ++ [")"]) (CompType.ARRAY ft, { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := [], LABELS := [], FIELDS := [[some []]], TYPEDEFS := [] : IdCtxt })
  | FUNC {I : IdCtxt} {t_1s t_2s : List ValType} {id?s : List (Option Name)} {bs bs_1 : List String} :
      id?s.length = t_1s.length →
      Spec.Tparam_.many I bs ((List.zip id?s t_1s).map fun (id?, t_1) => (t_1, id?)) →
      ((List.zip id?s t_1s).map fun (id?, t_1) => (t_1, id?)).length < 2 ^ 32 →
      Spec.Tresult_.many I bs_1 t_2s →
      t_2s.length < 2 ^ 32 →
      Spec.Tcomptype_ I (["(", "func"] ++ bs ++ bs_1 ++ [")"]) (CompType.FUNC t_1s t_2s, { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := [], LABELS := [], FIELDS := [[some []]], TYPEDEFS := [] : IdCtxt })

/-- `Tfinal` -/
inductive Spec.Tfinal : List String → Final → Prop where
  | mk :
      Spec.Tfinal ["final"] Final.FINAL

/-- `Tsubtype_` -/
inductive Spec.Tsubtype_ : (I : IdCtxt) → List String → SubType × IdCtxt → Prop where
  | mk {I : IdCtxt} {fin? : Option Final} {xs : List Idx} {ct : CompType} {I' : IdCtxt} {bs? : Option (List String)}
      {bs_1 bs_2 : List String} :
      fin?.isSome = bs?.isSome →
      (∀ final_ bs, (final_, bs) ∈ zip? fin? bs? → Spec.Tfinal bs final_) →
      Spec.Tlist (Spec.Ttypeidx_ I) bs_1 xs →
      Spec.Tcomptype_ I bs_2 (ct, I') →
      Spec.Tsubtype_ I (["(", "sub"] ++ bs?.getD [] ++ bs_1 ++ bs_2 ++ [")"]) (SubType.SUB fin? (xs.map TypeUse.IDX) ct, I')
  | abbrev_comptype {I : IdCtxt} {bs : List String} {v : CompType × IdCtxt} {v_1 : SubType × IdCtxt} :
      Spec.Tcomptype_ I bs v →
      Spec.Tsubtype_ I (["(", "sub", "final"] ++ bs ++ [")"]) v_1 →
      Spec.Tsubtype_ I bs v_1

/-- `Ttypedef_` -/
inductive Spec.Ttypedef_ : (I : IdCtxt) → List String → SubType × IdCtxt → Prop where
  | mk {I : IdCtxt} {st : SubType} {I' : IdCtxt} {id? : Option Name} {bs? : Option (List String)} {bs_1 : List String} :
      id?.isSome = bs?.isSome →
      (∀ name bs, (name, bs) ∈ zip? id? bs? → Lexeme Spec.Tid bs name) →
      Spec.Tsubtype_ I bs_1 (st, I') →
      Spec.Ttypedef_ I (["(", "type"] ++ bs?.getD [] ++ bs_1 ++ [")"]) (st, { I' with TYPES := I'.TYPES ++ [id?] })

/-- `Trectype_` -/
inductive Spec.Trectype_ : (I : IdCtxt) → List String → RecType × IdCtxt → Prop where
  | mk {I : IdCtxt} {sts : List SubType} {I's : List IdCtxt} {bs : List String} :
      I's.length = sts.length →
      Spec.Tlist (Spec.Ttypedef_ I) bs ((List.zip I's sts).map fun (I', st) => (st, I')) →
      Spec.Trectype_ I (["(", "rec"] ++ bs ++ [")"]) (RecType.REC sts, Spec.concat_idctxt I's)
  | abbrev_typedef {I : IdCtxt} {bs : List String} {v : SubType × IdCtxt} {v_1 : RecType × IdCtxt} :
      Spec.Ttypedef_ I bs v →
      Spec.Trectype_ I (["(", "rec"] ++ bs ++ [")"]) v_1 →
      Spec.Trectype_ I bs v_1

/-- `Taddrtype` -/
inductive Spec.Taddrtype : List String → AddrType → Prop where
  | I32 :
      Spec.Taddrtype ["i32"] AddrType.I32
  | I64 :
      Spec.Taddrtype ["i64"] AddrType.I64
  | abbrev {addrtype : AddrType} :
      Spec.Taddrtype ["i32"] addrtype →
      Spec.Taddrtype [] addrtype

/-- `Tlimits` -/
inductive Spec.Tlimits : List String → Limits → Prop where
  | u64 {n : uN 64} {bs : List String} :
      Lexeme Spec.Tu64 bs n →
      Spec.Tlimits bs (Limits.mk n none)
  | u64_2 {n m : uN 64} {bs bs_1 : List String} :
      Lexeme Spec.Tu64 bs n →
      Lexeme Spec.Tu64 bs_1 m →
      Spec.Tlimits (bs ++ bs_1) (Limits.mk n (some m))

/-- `Ttypeuse_` -/
inductive Spec.Ttypeuse_ : (I : IdCtxt) → List String → TypeIdx × IdCtxt → Prop where
  | result {I : IdCtxt} {x : Idx} {I' : IdCtxt} {sts : List SubType} {i : Nat} {final? : Option Final}
      {yys : List TypeUse} {t_1s t_2s : List ValType} {bs bs_1 bs_2 : List String} :
      Spec.Ttypeidx_ I bs x →
      Spec.Tparam_.many I bs_1 [] →
      Spec.Tresult_.many I bs_2 [] →
      I.TYPEDEFS[x.toNat]? = some (some (DefType.DEF (RecType.REC sts) i)) →
      sts[i]? = some (SubType.SUB final? yys (CompType.FUNC t_1s t_2s)) →
      I' = { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := List.replicate t_1s.length none, LABELS := [], FIELDS := [], TYPEDEFS := [] : IdCtxt } →
      Spec.Ttypeuse_ I (["(", "type"] ++ bs ++ [")"] ++ bs_1 ++ bs_2) (x, I')
  | result_2 {I : IdCtxt} {x : Idx} {I' : IdCtxt} {id?s : List (Option Name)} {t_1s t_2s : List ValType}
      {sts : List SubType} {i : Nat} {final? : Option Final} {yys : List TypeUse} {bs bs_1 bs_2 : List String} :
      Spec.Ttypeidx_ I bs x →
      id?s.length = t_1s.length →
      Spec.Tparam_.many I bs_1 ((List.zip id?s t_1s).map fun (id?, t_1) => (t_1, id?)) →
      Spec.Tresult_.many I bs_2 t_2s →
      I.TYPEDEFS[x.toNat]? = some (some (DefType.DEF (RecType.REC sts) i)) →
      sts[i]? = some (SubType.SUB final? yys (CompType.FUNC t_1s t_2s)) →
      I' = { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := id?s, LABELS := [], FIELDS := [], TYPEDEFS := [] : IdCtxt } →
      Spec.Ttypeuse_ I (["(", "type"] ++ bs ++ [")"] ++ bs_1 ++ bs_2) (x, I')
  | result_3 {I : IdCtxt} {x : Idx} {bs bs_1 bs_2 : List String} :
      Spec.Ttypeidx_ I bs x →
      Spec.Tparam_.many I bs_1 [] →
      Spec.Tresult_.many I bs_2 [] →
      x.toNat ≥ I.TYPEDEFS.length →
      Spec.Ttypeuse_ I (["(", "type"] ++ bs ++ [")"] ++ bs_1 ++ bs_2) (x, { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := [], LABELS := [], FIELDS := [], TYPEDEFS := [] : IdCtxt })
  | result_4 {I : IdCtxt} {x : Idx} {sts : List SubType} {i : Nat} {final? : Option Final} {yys : List TypeUse}
      {fts : List FieldType} {bs bs_1 bs_2 : List String} :
      Spec.Ttypeidx_ I bs x →
      Spec.Tparam_.many I bs_1 [] →
      Spec.Tresult_.many I bs_2 [] →
      I.TYPEDEFS[x.toNat]? = some (some (DefType.DEF (RecType.REC sts) i)) →
      sts[i]? = some (SubType.SUB final? yys (CompType.STRUCT fts)) →
      Spec.Ttypeuse_ I (["(", "type"] ++ bs ++ [")"] ++ bs_1 ++ bs_2) (x, { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := [], LABELS := [], FIELDS := [], TYPEDEFS := [] : IdCtxt })
  | result_5 {I : IdCtxt} {x : Idx} {sts : List SubType} {i : Nat} {final? : Option Final} {yys : List TypeUse}
      {ft : FieldType} {bs bs_1 bs_2 : List String} :
      Spec.Ttypeidx_ I bs x →
      Spec.Tparam_.many I bs_1 [] →
      Spec.Tresult_.many I bs_2 [] →
      I.TYPEDEFS[x.toNat]? = some (some (DefType.DEF (RecType.REC sts) i)) →
      sts[i]? = some (SubType.SUB final? yys (CompType.ARRAY ft)) →
      Spec.Ttypeuse_ I (["(", "type"] ++ bs ++ [")"] ++ bs_1 ++ bs_2) (x, { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := [], LABELS := [], FIELDS := [], TYPEDEFS := [] : IdCtxt })
  | abbrev_param {I : IdCtxt} {id?s : List (Option Name)} {t_1s t_2s : List ValType} {x : Idx}
      {bs bs_1 bs_2 : List String} {v : TypeIdx × IdCtxt} :
      id?s.length = t_1s.length →
      Spec.Tparam_.many I bs ((List.zip id?s t_1s).map fun (id?, t_1) => (t_1, id?)) →
      Spec.Tresult_.many I bs_1 t_2s →
      I.TYPEDEFS[x.toNat]? = some (some (DefType.DEF (RecType.REC [SubType.SUB (some Final.FINAL) [] (CompType.FUNC t_1s t_2s)]) 0)) →
      (∀ i < x.toNat, ∃ deftype?_1 ∈ I.TYPEDEFS[i]?, deftype?_1 ≠ some (DefType.DEF (RecType.REC [SubType.SUB (some Final.FINAL) [] (CompType.FUNC t_1s t_2s)]) 0)) →
      Spec.Ttypeidx_ I bs_2 x →
      Spec.Ttypeuse_ I (["(", "type"] ++ bs_2 ++ [")"] ++ bs ++ bs_1) v →
      Spec.Ttypeuse_ I (bs ++ bs_1) v

/-- `Ttagtype_` -/
inductive Spec.Ttagtype_ : (I : IdCtxt) → List String → TagType → Prop where
  | mk {I : IdCtxt} {x : Idx} {I' : IdCtxt} {bs : List String} :
      Spec.Ttypeuse_ I bs (x, I') →
      Spec.Ttagtype_ I bs (TypeUse.IDX x)

/-- `Tglobaltype_` -/
inductive Spec.Tglobaltype_ : (I : IdCtxt) → List String → GlobalType → Prop where
  | valtype {I : IdCtxt} {t : ValType} {bs : List String} :
      Spec.Tvaltype_ I bs t →
      Spec.Tglobaltype_ I bs (GlobalType.mk none t)
  | MUT {I : IdCtxt} {t : ValType} {bs : List String} :
      Spec.Tvaltype_ I bs t →
      Spec.Tglobaltype_ I (["(", "mut"] ++ bs ++ [")"]) (GlobalType.mk (some Mut.MUT) t)

/-- `Tmemtype_` -/
inductive Spec.Tmemtype_ : (I : IdCtxt) → List String → MemType → Prop where
  | PAGE {I : IdCtxt} {at_ : AddrType} {lim : Limits} {bs bs_1 : List String} :
      Spec.Taddrtype bs at_ →
      Spec.Tlimits bs_1 lim →
      Spec.Tmemtype_ I (bs ++ bs_1) (MemType.PAGE at_ lim none)
  | PAGE_SHARED {I : IdCtxt} {at_ : AddrType} {lim : Limits} {bs bs_1 : List String} :
      Spec.Taddrtype bs at_ →
      Spec.Tlimits bs_1 lim →
      Spec.Tmemtype_ I (bs ++ bs_1 ++ ["shared"]) (MemType.PAGE at_ lim (some Share.SHARED))

/-- `Ttabletype_` -/
inductive Spec.Ttabletype_ : (I : IdCtxt) → List String → TableType → Prop where
  | mk {I : IdCtxt} {at_ : AddrType} {lim : Limits} {rt : RefType} {bs bs_1 bs_2 : List String} :
      Spec.Taddrtype bs at_ →
      Spec.Tlimits bs_1 lim →
      Spec.Treftype_ I bs_2 rt →
      Spec.Ttabletype_ I (bs ++ bs_1 ++ bs_2) (TableType.mk at_ lim rt)

/-- `Texterntype_` -/
inductive Spec.Texterntype_ : (I : IdCtxt) → List String → ExternType × IdCtxt → Prop where
  | TAG {I : IdCtxt} {jt : TagType} {id? : Option Name} {bs? : Option (List String)} {bs_1 : List String} :
      id?.isSome = bs?.isSome →
      (∀ name bs, (name, bs) ∈ zip? id? bs? → Lexeme Spec.Tid bs name) →
      Spec.Ttagtype_ I bs_1 jt →
      Spec.Texterntype_ I (["(", "tag"] ++ bs?.getD [] ++ bs_1 ++ [")"]) (ExternType.TAG jt, { TYPES := [], TAGS := [id?], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := [], LABELS := [], FIELDS := [], TYPEDEFS := [] : IdCtxt })
  | GLOBAL {I : IdCtxt} {gt : GlobalType} {id? : Option Name} {bs? : Option (List String)} {bs_1 : List String} :
      id?.isSome = bs?.isSome →
      (∀ name bs, (name, bs) ∈ zip? id? bs? → Lexeme Spec.Tid bs name) →
      Spec.Tglobaltype_ I bs_1 gt →
      Spec.Texterntype_ I (["(", "global"] ++ bs?.getD [] ++ bs_1 ++ [")"]) (ExternType.GLOBAL gt, { TYPES := [], TAGS := [], GLOBALS := [id?], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := [], LABELS := [], FIELDS := [], TYPEDEFS := [] : IdCtxt })
  | MEM {I : IdCtxt} {mt : MemType} {id? : Option Name} {bs? : Option (List String)} {bs_1 : List String} :
      id?.isSome = bs?.isSome →
      (∀ name bs, (name, bs) ∈ zip? id? bs? → Lexeme Spec.Tid bs name) →
      Spec.Tmemtype_ I bs_1 mt →
      Spec.Texterntype_ I (["(", "memory"] ++ bs?.getD [] ++ bs_1 ++ [")"]) (ExternType.MEM mt, { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [id?], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := [], LABELS := [], FIELDS := [], TYPEDEFS := [] : IdCtxt })
  | TABLE {I : IdCtxt} {tt : TableType} {id? : Option Name} {bs? : Option (List String)} {bs_1 : List String} :
      id?.isSome = bs?.isSome →
      (∀ name bs, (name, bs) ∈ zip? id? bs? → Lexeme Spec.Tid bs name) →
      Spec.Ttabletype_ I bs_1 tt →
      Spec.Texterntype_ I (["(", "table"] ++ bs?.getD [] ++ bs_1 ++ [")"]) (ExternType.TABLE tt, { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [id?], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := [], LABELS := [], FIELDS := [], TYPEDEFS := [] : IdCtxt })
  | FUNC_IDX {I : IdCtxt} {x : Idx} {id? : Option Name} {I' : IdCtxt} {bs? : Option (List String)} {bs_1 : List String} :
      id?.isSome = bs?.isSome →
      (∀ name bs, (name, bs) ∈ zip? id? bs? → Lexeme Spec.Tid bs name) →
      Spec.Ttypeuse_ I bs_1 (x, I') →
      Spec.Texterntype_ I (["(", "func"] ++ bs?.getD [] ++ bs_1 ++ [")"]) (ExternType.FUNC (TypeUse.IDX x), { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [id?], DATAS := [], ELEMS := [], LOCALS := [], LABELS := [], FIELDS := [], TYPEDEFS := [] : IdCtxt })

end Wasm
