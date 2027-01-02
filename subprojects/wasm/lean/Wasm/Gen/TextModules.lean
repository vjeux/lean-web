import Wasm.Gen.TextInstructions

/-!
Generated from `specification/wasm-latest/6.4-text.modules.spectec` of the WebAssembly specification. Do not edit.
-/

set_option linter.unusedVariables false

namespace Wasm

/-- Something before `clause_2` applies. -/
inductive Spec.has_functype.before_clause_2 : IdCtxt → TypeIdx → Prop where
  | clause_1 {I : IdCtxt} {x : Idx} {sts : List SubType} {i : Nat} {final? : Option Final} {yys : List TypeUse}
      {t_1s t_2s : List ValType} :
      I.TYPEDEFS[x.toNat]? = some (some (DefType.DEF (RecType.REC sts) i)) →
      sts[i]? = some (SubType.SUB final? yys (CompType.FUNC t_1s t_2s)) →
      Spec.has_functype.before_clause_2 I x

/-- `$has_functype = …` -/
inductive Spec.has_functype : IdCtxt → TypeIdx → Bool → Prop where
  | clause_1 {I : IdCtxt} {x : Idx} {sts : List SubType} {i : Nat} {final? : Option Final} {yys : List TypeUse}
      {t_1s t_2s : List ValType} :
      I.TYPEDEFS[x.toNat]? = some (some (DefType.DEF (RecType.REC sts) i)) →
      sts[i]? = some (SubType.SUB final? yys (CompType.FUNC t_1s t_2s)) →
      Spec.has_functype I x true
  | clause_2 {I : IdCtxt} {x : Idx} :
      ¬ Spec.has_functype.before_clause_2 I x →
      Spec.has_functype I x false

/-- `decl` -/
inductive Decl : Type where
  | TYPE (rectype : RecType)
  | IMPORT (name : Name) (name_2 : Name) (externtype : ExternType)
  | TAG (tagtype : TagType)
  | GLOBAL (globaltype : GlobalType) (expr : Expr)
  | MEMORY (memtype : MemType)
  | TABLE (tabletype : TableType) (expr : Expr)
  | FUNC (typeidx : TypeIdx) (locals : List Local) (expr : Expr)
  | DATA (bytes : List Byte) (datamode : DataMode)
  | ELEM (reftype : RefType) (exprs : List Expr) (elemmode : ElemMode)
  | START (funcidx : FuncIdx)
  | EXPORT (name : Name) (externidx : ExternIdx)

def TypeDef.toDecl : TypeDef → Decl
  | TypeDef.TYPE rectype => Decl.TYPE rectype

def Import.toDecl : Import → Decl
  | Import.IMPORT name name_2 externtype => Decl.IMPORT name name_2 externtype

def Tag.toDecl : Tag → Decl
  | Tag.TAG tagtype => Decl.TAG tagtype

def Global.toDecl : Global → Decl
  | Global.GLOBAL globaltype expr => Decl.GLOBAL globaltype expr

def Mem.toDecl : Mem → Decl
  | Mem.MEMORY memtype => Decl.MEMORY memtype

def Table.toDecl : Table → Decl
  | Table.TABLE tabletype expr => Decl.TABLE tabletype expr

def Func.toDecl : Func → Decl
  | Func.FUNC typeidx locals expr => Decl.FUNC typeidx locals expr

def Data.toDecl : Data → Decl
  | Data.DATA bytes datamode => Decl.DATA bytes datamode

def Elem.toDecl : Elem → Decl
  | Elem.ELEM reftype exprs elemmode => Decl.ELEM reftype exprs elemmode

def Start.toDecl : Start → Decl
  | Start.START funcidx => Decl.START funcidx

def Export.toDecl : Export → Decl
  | Export.EXPORT name externidx => Decl.EXPORT name externidx

def Spec.typesd : List Decl → List TypeDef
  | [] => []
  | (Decl.TYPE rectype_type) :: decl's => [TypeDef.TYPE rectype_type] ++ Spec.typesd decl's
  | decl :: decl's => Spec.typesd decl's
termination_by structural x => x

def Spec.importsd : List Decl → List Import
  | [] => []
  | (Decl.IMPORT name_import name_2_import externtype_import) :: decl's => [Import.IMPORT name_import name_2_import externtype_import] ++ Spec.importsd decl's
  | decl :: decl's => Spec.importsd decl's
termination_by structural x => x

def Spec.tagsd : List Decl → List Tag
  | [] => []
  | (Decl.TAG tagtype_tag) :: decl's => [Tag.TAG tagtype_tag] ++ Spec.tagsd decl's
  | decl :: decl's => Spec.tagsd decl's
termination_by structural x => x

def Spec.globalsd : List Decl → List Global
  | [] => []
  | (Decl.GLOBAL globaltype_global expr_global) :: decl's => [Global.GLOBAL globaltype_global expr_global] ++ Spec.globalsd decl's
  | decl :: decl's => Spec.globalsd decl's
termination_by structural x => x

def Spec.memsd : List Decl → List Mem
  | [] => []
  | (Decl.MEMORY memtype_mem) :: decl's => [Mem.MEMORY memtype_mem] ++ Spec.memsd decl's
  | decl :: decl's => Spec.memsd decl's
termination_by structural x => x

def Spec.tablesd : List Decl → List Table
  | [] => []
  | (Decl.TABLE tabletype_table expr_table) :: decl's => [Table.TABLE tabletype_table expr_table] ++ Spec.tablesd decl's
  | decl :: decl's => Spec.tablesd decl's
termination_by structural x => x

def Spec.funcsd : List Decl → List Func
  | [] => []
  | (Decl.FUNC typeidx_func locals_func expr_func) :: decl's => [Func.FUNC typeidx_func locals_func expr_func] ++ Spec.funcsd decl's
  | decl :: decl's => Spec.funcsd decl's
termination_by structural x => x

def Spec.datasd : List Decl → List Data
  | [] => []
  | (Decl.DATA bytes_data datamode_data) :: decl's => [Data.DATA bytes_data datamode_data] ++ Spec.datasd decl's
  | decl :: decl's => Spec.datasd decl's
termination_by structural x => x

def Spec.elemsd : List Decl → List Elem
  | [] => []
  | (Decl.ELEM reftype_elem exprs_elem elemmode_elem) :: decl's => [Elem.ELEM reftype_elem exprs_elem elemmode_elem] ++ Spec.elemsd decl's
  | decl :: decl's => Spec.elemsd decl's
termination_by structural x => x

def Spec.startsd : List Decl → List Start
  | [] => []
  | (Decl.START funcidx_start) :: decl's => [Start.START funcidx_start] ++ Spec.startsd decl's
  | decl :: decl's => Spec.startsd decl's
termination_by structural x => x

def Spec.exportsd : List Decl → List Export
  | [] => []
  | (Decl.EXPORT name_export externidx_export) :: decl's => [Export.EXPORT name_export externidx_export] ++ Spec.exportsd decl's
  | decl :: decl's => Spec.exportsd decl's
termination_by structural x => x

def Spec.ordered : List Decl → Bool
  | (Decl.IMPORT name_import name_2_import externtype_import) :: decls =>
    if Spec.importsd ((Decl.IMPORT name_import name_2_import externtype_import) :: decls) = [] then true
    else Spec.ordered decls
  | (Decl.TYPE rectype_type) :: decls =>
    if Spec.importsd ((Decl.TYPE rectype_type) :: decls) = [] then true
    else Spec.ordered decls
  | (Decl.DATA bytes_data datamode_data) :: decls =>
    if Spec.importsd ((Decl.DATA bytes_data datamode_data) :: decls) = [] then true
    else Spec.ordered decls
  | (Decl.ELEM reftype_elem exprs_elem elemmode_elem) :: decls =>
    if Spec.importsd ((Decl.ELEM reftype_elem exprs_elem elemmode_elem) :: decls) = [] then true
    else Spec.ordered decls
  | (Decl.START funcidx_start) :: decls =>
    if Spec.importsd ((Decl.START funcidx_start) :: decls) = [] then true
    else Spec.ordered decls
  | (Decl.EXPORT name_export externidx_export) :: decls =>
    if Spec.importsd ((Decl.EXPORT name_export externidx_export) :: decls) = [] then true
    else Spec.ordered decls
  | decls =>
    if Spec.importsd decls = [] then true
    else false
termination_by structural x => x

/-- `Ttype_` -/
inductive Spec.Ttype_ : (I : IdCtxt) → List String → TypeDef × IdCtxt → Prop where
  | mk {I : IdCtxt} {qt : RecType} {I' I'' : IdCtxt} {n : Nat} {sts : List SubType} {bs : List String} :
      Spec.Trectype_ I bs (qt, I') →
      sts.length = n →
      qt = RecType.REC sts →
      I'' = { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := [], LABELS := [], FIELDS := [], TYPEDEFS := (List.range n).map fun i => some (DefType.DEF qt i) : IdCtxt } →
      Spec.Ttype_ I bs (TypeDef.TYPE qt, I' ++ I'')

/-- `Ttag_` -/
inductive Spec.Ttag_ : (I : IdCtxt) → List String → Tag × IdCtxt → Prop where
  | mk {I : IdCtxt} {jt : TagType} {id? : Option Name} {bs? : Option (List String)} {bs_1 : List String} :
      id?.isSome = bs?.isSome →
      (∀ name bs, (name, bs) ∈ zip? id? bs? → Lexeme Spec.Tid bs name) →
      Spec.Ttagtype_ I bs_1 jt →
      Spec.Ttag_ I (["(", "tag"] ++ bs?.getD [] ++ bs_1 ++ [")"]) (Tag.TAG jt, { TYPES := [], TAGS := [id?], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := [], LABELS := [], FIELDS := [], TYPEDEFS := [] : IdCtxt })

/-- `Tglobal_` -/
inductive Spec.Tglobal_ : (I : IdCtxt) → List String → Global × IdCtxt → Prop where
  | mk {I : IdCtxt} {gt : GlobalType} {e : Expr} {id? : Option Name} {bs? : Option (List String)}
      {bs_1 bs_2 : List String} :
      id?.isSome = bs?.isSome →
      (∀ name bs, (name, bs) ∈ zip? id? bs? → Lexeme Spec.Tid bs name) →
      Spec.Tglobaltype_ I bs_1 gt →
      Spec.Texpr_ I bs_2 e →
      Spec.Tglobal_ I (["(", "global"] ++ bs?.getD [] ++ bs_1 ++ bs_2 ++ [")"]) (Global.GLOBAL gt e, { TYPES := [], TAGS := [], GLOBALS := [id?], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := [], LABELS := [], FIELDS := [], TYPEDEFS := [] : IdCtxt })

/-- `Tmem_` -/
inductive Spec.Tmem_ : (I : IdCtxt) → List String → Mem × IdCtxt → Prop where
  | mk {I : IdCtxt} {mt : MemType} {id? : Option Name} {bs? : Option (List String)} {bs_1 : List String} :
      id?.isSome = bs?.isSome →
      (∀ name bs, (name, bs) ∈ zip? id? bs? → Lexeme Spec.Tid bs name) →
      Spec.Tmemtype_ I bs_1 mt →
      Spec.Tmem_ I (["(", "memory"] ++ bs?.getD [] ++ bs_1 ++ [")"]) (Mem.MEMORY mt, { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [id?], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := [], LABELS := [], FIELDS := [], TYPEDEFS := [] : IdCtxt })

/-- `Ttable_` -/
inductive Spec.Ttable_ : (I : IdCtxt) → List String → Table × IdCtxt → Prop where
  | mk {I : IdCtxt} {tt : TableType} {e : Expr} {id? : Option Name} {bs? : Option (List String)}
      {bs_1 bs_2 : List String} :
      id?.isSome = bs?.isSome →
      (∀ name bs, (name, bs) ∈ zip? id? bs? → Lexeme Spec.Tid bs name) →
      Spec.Ttabletype_ I bs_1 tt →
      Spec.Texpr_ I bs_2 e →
      Spec.Ttable_ I (["(", "table"] ++ bs?.getD [] ++ bs_1 ++ bs_2 ++ [")"]) (Table.TABLE tt e, { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [id?], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := [], LABELS := [], FIELDS := [], TYPEDEFS := [] : IdCtxt })
  | abbrev_table {I : IdCtxt} {tt : TableType} {ht : HeapType} {at_ : AddrType} {lim : Limits}
      {bs? : Option (List String)} {name? : Option Name} {bs_1 : List String} {null? : Option Null} {bs_3 : List String}
      {v : Table × IdCtxt} :
      bs?.isSome = name?.isSome →
      (∀ bs name, (bs, name) ∈ zip? bs? name? → Lexeme Spec.Tid bs name) →
      Spec.Ttabletype_ I bs_1 tt →
      tt = TableType.mk at_ lim (RefType.REF null? ht) →
      Spec.Theaptype_ I bs_3 ht →
      Spec.Ttable_ I (["(", "table"] ++ bs?.getD [] ++ bs_1 ++ ["(", "ref.null"] ++ bs_3 ++ [")", ")"]) v →
      Spec.Ttable_ I (["(", "table"] ++ bs?.getD [] ++ bs_1 ++ [")"]) v

mutual
/-- `Tlocal_` -/
inductive Spec.Tlocal_ : (I : IdCtxt) → List String → (List Local) × IdCtxt → Prop where
  | mk {I : IdCtxt} {t : ValType} {id? : Option Name} {bs? : Option (List String)} {bs_1 : List String} :
      id?.isSome = bs?.isSome →
      (∀ name bs, (name, bs) ∈ zip? id? bs? → Lexeme Spec.Tid bs name) →
      Spec.Tvaltype_ I bs_1 t →
      Spec.Tlocal_ I (["(", "local"] ++ bs?.getD [] ++ bs_1 ++ [")"]) ([Local.LOCAL t], { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := [id?], LABELS := [], FIELDS := [], TYPEDEFS := [] : IdCtxt })

/-- Any number of `Tlocal_`, some of which can be written as one. -/
inductive Spec.Tlocal_.many : (I : IdCtxt) → List String → List ((List Local) × IdCtxt) → Prop where
  | nil {I : IdCtxt} :
      Spec.Tlocal_.many I [] []
  | cons {I : IdCtxt} {first rest : List String} {value : (List Local) × IdCtxt} {values : List ((List Local) × IdCtxt)} :
      Spec.Tlocal_ I first value →
      Spec.Tlocal_.many I rest values →
      Spec.Tlocal_.many I (first ++ rest) ([value] ++ values)
  | abbrev_local {I : IdCtxt} {bss : List (List String)} {valtypes : List ValType} {vs : List ((List Local) × IdCtxt)}
      {rest : List String} :
      bss.length = valtypes.length →
      (∀ bs valtype, (bs, valtype) ∈ List.zip bss valtypes → Spec.Tvaltype_ I bs valtype) →
      Spec.Tlocal_.many I ((bss.map fun bs_1 => ["(", "local"] ++ bs_1 ++ [")"]).flatten ++ rest) vs →
      Spec.Tlocal_.many I (["(", "local"] ++ bss.flatten ++ [")"] ++ rest) vs
end

/-- `Tfunc_` -/
inductive Spec.Tfunc_ : (I : IdCtxt) → List String → Func × IdCtxt → Prop where
  | mk {I : IdCtxt} {x : Idx} {locss : List (List Local)} {e : Expr} {id? : Option Name} {I_1 : IdCtxt}
      {I_2s : List IdCtxt} {I' : IdCtxt} {bs? : Option (List String)} {bs_1 bs_2 bs_3 : List String} {b : Bool} :
      id?.isSome = bs?.isSome →
      (∀ name bs, (name, bs) ∈ zip? id? bs? → Lexeme Spec.Tid bs name) →
      Spec.Ttypeuse_ I bs_1 (x, I_1) →
      I_2s.length = locss.length →
      Spec.Tlocal_.many I bs_2 ((List.zip I_2s locss).map fun (I_2, locs) => (locs, I_2)) →
      Spec.Texpr_ I' bs_3 e →
      I' = I ++ I_1 ++ Spec.concat_idctxt I_2s →
      Spec.Idctxt_ok I' →
      Spec.has_functype I x b →
      Spec.concatopt_ (Spec.concat_idctxt I_2s).LOCALS = [] ∨ b = true →
      Spec.Tfunc_ I (["(", "func"] ++ bs?.getD [] ++ bs_1 ++ bs_2 ++ bs_3 ++ [")"]) (Func.FUNC x (Spec.concat_ locss) e, { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [id?], DATAS := [], ELEMS := [], LOCALS := [], LABELS := [], FIELDS := [], TYPEDEFS := [] : IdCtxt })

/-- `Tdatastring` -/
inductive Spec.Tdatastring : List String → List Byte → Prop where
  | mk {bss : List (List Byte)} {bss_1 : List (List String)} :
      bss.length = bss_1.length →
      (∀ bytes bs, (bytes, bs) ∈ List.zip bss bss_1 → Lexeme Spec.Tstring bs bytes) →
      Spec.Tdatastring bss_1.flatten (Spec.concat_ bss)

/-- `Tmemuse_` -/
inductive Spec.Tmemuse_ : (I : IdCtxt) → List String → MemIdx → Prop where
  | mk {I : IdCtxt} {x : Idx} {bs : List String} :
      Spec.Tmemidx_ I bs x →
      Spec.Tmemuse_ I (["(", "memory"] ++ bs ++ [")"]) x
  | abbrev {I : IdCtxt} {memidx : MemIdx} :
      Spec.Tmemuse_ I ["(", "memory", "0", ")"] memidx →
      Spec.Tmemuse_ I [] memidx

/-- `Toffsetexpr_` -/
inductive Spec.Toffsetexpr_ : (I : IdCtxt) → List String → Expr → Prop where
  | mk {I : IdCtxt} {e : Expr} {bs : List String} :
      Spec.Texpr_ I bs e →
      Spec.Toffsetexpr_ I (["(", "offset"] ++ bs ++ [")"]) e
  | abbrev_foldedinstr {I : IdCtxt} {bs : List String} {instrs : List Instr} {expr : Expr} :
      Spec.Tfoldedinstr_ I bs instrs →
      Spec.Toffsetexpr_ I (["(", "offset"] ++ bs ++ [")"]) expr →
      Spec.Toffsetexpr_ I bs expr

/-- `Tdata_` -/
inductive Spec.Tdata_ : (I : IdCtxt) → List String → Data × IdCtxt → Prop where
  | DATA_PASSIVE {I : IdCtxt} {bs : List Byte} {id? : Option Name} {bs_1? : Option (List String)} {bs_2 : List String} :
      id?.isSome = bs_1?.isSome →
      (∀ name bs_1, (name, bs_1) ∈ zip? id? bs_1? → Lexeme Spec.Tid bs_1 name) →
      Spec.Tdatastring bs_2 bs →
      Spec.Tdata_ I (["(", "data"] ++ bs_1?.getD [] ++ bs_2 ++ [")"]) (Data.DATA bs DataMode.PASSIVE, { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [id?], ELEMS := [], LOCALS := [], LABELS := [], FIELDS := [], TYPEDEFS := [] : IdCtxt })
  | DATA_ACTIVE {I : IdCtxt} {bs : List Byte} {x : Idx} {e : Expr} {id? : Option Name} {bs_1? : Option (List String)}
      {bs_2 bs_3 bs_4 : List String} :
      id?.isSome = bs_1?.isSome →
      (∀ name bs_1, (name, bs_1) ∈ zip? id? bs_1? → Lexeme Spec.Tid bs_1 name) →
      Spec.Tmemuse_ I bs_2 x →
      Spec.Toffsetexpr_ I bs_3 e →
      Spec.Tdatastring bs_4 bs →
      Spec.Tdata_ I (["(", "data"] ++ bs_1?.getD [] ++ bs_2 ++ bs_3 ++ bs_4 ++ [")"]) (Data.DATA bs (DataMode.ACTIVE x e), { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [id?], ELEMS := [], LOCALS := [], LABELS := [], FIELDS := [], TYPEDEFS := [] : IdCtxt })

/-- `Telemexpr_` -/
inductive Spec.Telemexpr_ : (I : IdCtxt) → List String → Expr → Prop where
  | mk {I : IdCtxt} {e : Expr} {bs : List String} :
      Spec.Texpr_ I bs e →
      Spec.Telemexpr_ I (["(", "item"] ++ bs ++ [")"]) e
  | abbrev_foldedinstr {I : IdCtxt} {bs : List String} {instrs : List Instr} {expr : Expr} :
      Spec.Tfoldedinstr_ I bs instrs →
      Spec.Telemexpr_ I (["(", "item"] ++ bs ++ [")"]) expr →
      Spec.Telemexpr_ I bs expr

/-- `Telemlist_` -/
inductive Spec.Telemlist_ : (I : IdCtxt) → List String → RefType × (List Expr) → Prop where
  | mk {I : IdCtxt} {rt : RefType} {es : List Expr} {bs bs_1 : List String} :
      Spec.Treftype_ I bs rt →
      Spec.Tlist (Spec.Telemexpr_ I) bs_1 es →
      Spec.Telemlist_ I (bs ++ bs_1) (rt, es)
  | abbrev_func {I : IdCtxt} {xs : List Idx} {bss : List (List String)} {v : RefType × (List Expr)} :
      xs.length = bss.length →
      (∀ funcidx bs, (funcidx, bs) ∈ List.zip xs bss → Spec.Tfuncidx_ I bs funcidx) →
      Spec.Telemlist_ I (["(", "ref", "func", ")"] ++ (bss.map fun bs_1 => ["(", "ref.func"] ++ bs_1 ++ [")"]).flatten) v →
      Spec.Telemlist_ I (["func"] ++ bss.flatten) v

/-- `Ttableuse_` -/
inductive Spec.Ttableuse_ : (I : IdCtxt) → List String → TableIdx → Prop where
  | mk {I : IdCtxt} {x : Idx} {bs : List String} :
      Spec.Ttableidx_ I bs x →
      Spec.Ttableuse_ I (["(", "table"] ++ bs ++ [")"]) x
  | abbrev {I : IdCtxt} {tableidx : TableIdx} :
      Spec.Ttableuse_ I ["(", "table", "0", ")"] tableidx →
      Spec.Ttableuse_ I [] tableidx

/-- `Telem_` -/
inductive Spec.Telem_ : (I : IdCtxt) → List String → Elem × IdCtxt → Prop where
  | ELEM_PASSIVE {I : IdCtxt} {rt : RefType} {es : List Expr} {id? : Option Name} {bs? : Option (List String)}
      {bs_1 : List String} :
      id?.isSome = bs?.isSome →
      (∀ name bs, (name, bs) ∈ zip? id? bs? → Lexeme Spec.Tid bs name) →
      Spec.Telemlist_ I bs_1 (rt, es) →
      Spec.Telem_ I (["(", "elem"] ++ bs?.getD [] ++ bs_1 ++ [")"]) (Elem.ELEM rt es ElemMode.PASSIVE, { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [id?], LOCALS := [], LABELS := [], FIELDS := [], TYPEDEFS := [] : IdCtxt })
  | ELEM_ACTIVE {I : IdCtxt} {rt : RefType} {es : List Expr} {x : Idx} {e' : Expr} {id? : Option Name}
      {bs? : Option (List String)} {bs_1 bs_2 bs_3 : List String} :
      id?.isSome = bs?.isSome →
      (∀ name bs, (name, bs) ∈ zip? id? bs? → Lexeme Spec.Tid bs name) →
      Spec.Ttableuse_ I bs_1 x →
      Spec.Toffsetexpr_ I bs_2 e' →
      Spec.Telemlist_ I bs_3 (rt, es) →
      Spec.Telem_ I (["(", "elem"] ++ bs?.getD [] ++ bs_1 ++ bs_2 ++ bs_3 ++ [")"]) (Elem.ELEM rt es (ElemMode.ACTIVE x e'), { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [id?], LOCALS := [], LABELS := [], FIELDS := [], TYPEDEFS := [] : IdCtxt })
  | ELEM_DECLARE {I : IdCtxt} {rt : RefType} {es : List Expr} {id? : Option Name} {bs? : Option (List String)}
      {bs_1 : List String} :
      id?.isSome = bs?.isSome →
      (∀ name bs, (name, bs) ∈ zip? id? bs? → Lexeme Spec.Tid bs name) →
      Spec.Telemlist_ I bs_1 (rt, es) →
      Spec.Telem_ I (["(", "elem"] ++ bs?.getD [] ++ ["declare"] ++ bs_1 ++ [")"]) (Elem.ELEM rt es ElemMode.DECLARE, { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [id?], LOCALS := [], LABELS := [], FIELDS := [], TYPEDEFS := [] : IdCtxt })
  | abbrev_elem {I : IdCtxt} {bs? : Option (List String)} {name? : Option Name} {bs_1 : List String} {expr : Expr}
      {bs_2 : List String} {funcidxs : List FuncIdx} {v : Elem × IdCtxt} :
      bs?.isSome = name?.isSome →
      (∀ bs name, (bs, name) ∈ zip? bs? name? → Lexeme Spec.Tid bs name) →
      Spec.Toffsetexpr_ I bs_1 expr →
      Spec.Tlist (Spec.Tfuncidx_ I) bs_2 funcidxs →
      Spec.Telem_ I (["(", "elem"] ++ bs?.getD [] ++ bs_1 ++ ["func"] ++ bs_2 ++ [")"]) v →
      Spec.Telem_ I (["(", "elem"] ++ bs?.getD [] ++ bs_1 ++ bs_2 ++ [")"]) v

/-- `Tstart_` -/
inductive Spec.Tstart_ : (I : IdCtxt) → List String → Start × IdCtxt → Prop where
  | mk {I : IdCtxt} {x : Idx} {bs : List String} :
      Spec.Tfuncidx_ I bs x →
      Spec.Tstart_ I (["(", "start"] ++ bs ++ [")"]) (Start.START x, { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := [], LABELS := [], FIELDS := [], TYPEDEFS := [] : IdCtxt })

/-- `Timport_` -/
inductive Spec.Timport_ : (I : IdCtxt) → List String → Import × IdCtxt → Prop where
  | mk {I : IdCtxt} {nm_1 nm_2 : Name} {xt : ExternType} {I' : IdCtxt} {bs bs_1 bs_2 : List String} :
      Lexeme Spec.Tname bs nm_1 →
      Lexeme Spec.Tname bs_1 nm_2 →
      Spec.Texterntype_ I bs_2 (xt, I') →
      Spec.Timport_ I (["(", "import"] ++ bs ++ bs_1 ++ bs_2 ++ [")"]) (Import.IMPORT nm_1 nm_2 xt, I')
  | abbrev_tag {I : IdCtxt} {bs? : Option (List String)} {name? : Option Name} {bs_1s : List (List String)}
      {name_1s : List Name} {bs_2 : List String} {tagtype : TagType} {v : Import × IdCtxt} :
      bs?.isSome = name?.isSome →
      (∀ bs name, (bs, name) ∈ zip? bs? name? → Lexeme Spec.Tid bs name) →
      bs_1s.length = 2 →
      bs_1s.length = name_1s.length →
      (∀ bs_1 name_1, (bs_1, name_1) ∈ List.zip bs_1s name_1s → Lexeme Spec.Tname bs_1 name_1) →
      Spec.Ttagtype_ I bs_2 tagtype →
      Spec.Timport_ I (["(", "import"] ++ bs_1s.flatten ++ ["(", "tag"] ++ bs?.getD [] ++ bs_2 ++ [")", ")"]) v →
      Spec.Timport_ I (["(", "tag"] ++ bs?.getD [] ++ ["(", "import"] ++ bs_1s.flatten ++ [")"] ++ bs_2 ++ [")"]) v
  | abbrev_global {I : IdCtxt} {bs? : Option (List String)} {name? : Option Name} {bs_1s : List (List String)}
      {name_1s : List Name} {bs_2 : List String} {globaltype : GlobalType} {v : Import × IdCtxt} :
      bs?.isSome = name?.isSome →
      (∀ bs name, (bs, name) ∈ zip? bs? name? → Lexeme Spec.Tid bs name) →
      bs_1s.length = 2 →
      bs_1s.length = name_1s.length →
      (∀ bs_1 name_1, (bs_1, name_1) ∈ List.zip bs_1s name_1s → Lexeme Spec.Tname bs_1 name_1) →
      Spec.Tglobaltype_ I bs_2 globaltype →
      Spec.Timport_ I (["(", "import"] ++ bs_1s.flatten ++ ["(", "global"] ++ bs?.getD [] ++ bs_2 ++ [")", ")"]) v →
      Spec.Timport_ I (["(", "global"] ++ bs?.getD [] ++ ["(", "import"] ++ bs_1s.flatten ++ [")"] ++ bs_2 ++ [")"]) v
  | abbrev_memory {I : IdCtxt} {bs? : Option (List String)} {name? : Option Name} {bs_1s : List (List String)}
      {name_1s : List Name} {bs_2 : List String} {memtype : MemType} {v : Import × IdCtxt} :
      bs?.isSome = name?.isSome →
      (∀ bs name, (bs, name) ∈ zip? bs? name? → Lexeme Spec.Tid bs name) →
      bs_1s.length = 2 →
      bs_1s.length = name_1s.length →
      (∀ bs_1 name_1, (bs_1, name_1) ∈ List.zip bs_1s name_1s → Lexeme Spec.Tname bs_1 name_1) →
      Spec.Tmemtype_ I bs_2 memtype →
      Spec.Timport_ I (["(", "import"] ++ bs_1s.flatten ++ ["(", "memory"] ++ bs?.getD [] ++ bs_2 ++ [")", ")"]) v →
      Spec.Timport_ I (["(", "memory"] ++ bs?.getD [] ++ ["(", "import"] ++ bs_1s.flatten ++ [")"] ++ bs_2 ++ [")"]) v
  | abbrev_table {I : IdCtxt} {bs? : Option (List String)} {name? : Option Name} {bs_1s : List (List String)}
      {name_1s : List Name} {bs_2 : List String} {tabletype : TableType} {v : Import × IdCtxt} :
      bs?.isSome = name?.isSome →
      (∀ bs name, (bs, name) ∈ zip? bs? name? → Lexeme Spec.Tid bs name) →
      bs_1s.length = 2 →
      bs_1s.length = name_1s.length →
      (∀ bs_1 name_1, (bs_1, name_1) ∈ List.zip bs_1s name_1s → Lexeme Spec.Tname bs_1 name_1) →
      Spec.Ttabletype_ I bs_2 tabletype →
      Spec.Timport_ I (["(", "import"] ++ bs_1s.flatten ++ ["(", "table"] ++ bs?.getD [] ++ bs_2 ++ [")", ")"]) v →
      Spec.Timport_ I (["(", "table"] ++ bs?.getD [] ++ ["(", "import"] ++ bs_1s.flatten ++ [")"] ++ bs_2 ++ [")"]) v
  | abbrev_func {I : IdCtxt} {bs? : Option (List String)} {name? : Option Name} {bs_1s : List (List String)}
      {name_1s : List Name} {bs_2 : List String} {v : TypeIdx × IdCtxt} {v_1 : Import × IdCtxt} :
      bs?.isSome = name?.isSome →
      (∀ bs name, (bs, name) ∈ zip? bs? name? → Lexeme Spec.Tid bs name) →
      bs_1s.length = 2 →
      bs_1s.length = name_1s.length →
      (∀ bs_1 name_1, (bs_1, name_1) ∈ List.zip bs_1s name_1s → Lexeme Spec.Tname bs_1 name_1) →
      Spec.Ttypeuse_ I bs_2 v →
      Spec.Timport_ I (["(", "import"] ++ bs_1s.flatten ++ ["(", "func"] ++ bs?.getD [] ++ bs_2 ++ [")", ")"]) v_1 →
      Spec.Timport_ I (["(", "func"] ++ bs?.getD [] ++ ["(", "import"] ++ bs_1s.flatten ++ [")"] ++ bs_2 ++ [")"]) v_1

/-- `Texport_` -/
inductive Spec.Texport_ : (I : IdCtxt) → List String → Export × IdCtxt → Prop where
  | mk {I : IdCtxt} {nm : Name} {xx : ExternIdx} {bs bs_1 : List String} :
      Lexeme Spec.Tname bs nm →
      Spec.Texternidx_ I bs_1 xx →
      Spec.Texport_ I (["(", "export"] ++ bs ++ bs_1 ++ [")"]) (Export.EXPORT nm xx, { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := [], LABELS := [], FIELDS := [], TYPEDEFS := [] : IdCtxt })

/-- `Texportdots` -/
inductive Spec.Texportdots : List String → Prop where
  | mk {bs : List String} {name : Name} :
      Lexeme Spec.Tname bs name →
      Spec.Texportdots (["(", "export"] ++ bs ++ [")"])

/-- `Timportdots` -/
inductive Spec.Timportdots : List String → Prop where
  | mk {bs : List String} {name : Name} {bs_1 : List String} {name_1 : Name} :
      Lexeme Spec.Tname bs name →
      Lexeme Spec.Tname bs_1 name_1 →
      Spec.Timportdots (["(", "import"] ++ bs ++ bs_1 ++ [")"])

/-- `Texporttagdots_` -/
inductive Spec.Texporttagdots_ : (I : IdCtxt) → List String → Prop where
  | tagtype {I : IdCtxt} {bss : List (List String)} {bs_1 : List String} {tagtype : TagType} :
      (∀ bs ∈ bss, Spec.Texportdots bs) →
      Spec.Ttagtype_ I bs_1 tagtype →
      Spec.Texporttagdots_ I (bss.flatten ++ bs_1)
  | tagtype_2 {I : IdCtxt} {bss : List (List String)} {bs_1 bs_2 : List String} {tagtype : TagType} :
      (∀ bs ∈ bss, Spec.Texportdots bs) →
      Spec.Timportdots bs_1 →
      Spec.Ttagtype_ I bs_2 tagtype →
      Spec.Texporttagdots_ I (bss.flatten ++ bs_1 ++ bs_2)

/-- `Texportglobaldots_` -/
inductive Spec.Texportglobaldots_ : (I : IdCtxt) → List String → Prop where
  | expr {I : IdCtxt} {bss : List (List String)} {bs_1 : List String} {globaltype : GlobalType} {bs_2 : List String}
      {expr : Expr} :
      (∀ bs ∈ bss, Spec.Texportdots bs) →
      Spec.Tglobaltype_ I bs_1 globaltype →
      Spec.Texpr_ I bs_2 expr →
      Spec.Texportglobaldots_ I (bss.flatten ++ bs_1 ++ bs_2)
  | globaltype {I : IdCtxt} {bss : List (List String)} {bs_1 bs_2 : List String} {globaltype : GlobalType} :
      (∀ bs ∈ bss, Spec.Texportdots bs) →
      Spec.Timportdots bs_1 →
      Spec.Tglobaltype_ I bs_2 globaltype →
      Spec.Texportglobaldots_ I (bss.flatten ++ bs_1 ++ bs_2)

/-- `Texportmemdots_` -/
inductive Spec.Texportmemdots_ : (I : IdCtxt) → List String → Prop where
  | memtype {I : IdCtxt} {bss : List (List String)} {bs_1 : List String} {memtype : MemType} :
      (∀ bs ∈ bss, Spec.Texportdots bs) →
      Spec.Tmemtype_ I bs_1 memtype →
      Spec.Texportmemdots_ I (bss.flatten ++ bs_1)
  | datastring {I : IdCtxt} {bss : List (List String)} {bs_1? : Option (List String)} {addrtype? : Option AddrType}
      {bs_2 : List String} {bytes : List Byte} :
      (∀ bs ∈ bss, Spec.Texportdots bs) →
      bs_1?.isSome = addrtype?.isSome →
      (∀ bs_1 addrtype, (bs_1, addrtype) ∈ zip? bs_1? addrtype? → Spec.Taddrtype bs_1 addrtype) →
      Spec.Tdatastring bs_2 bytes →
      Spec.Texportmemdots_ I (bss.flatten ++ bs_1?.getD [] ++ ["(", "data"] ++ bs_2 ++ [")"])
  | memtype_2 {I : IdCtxt} {bss : List (List String)} {bs_1 bs_2 : List String} {memtype : MemType} :
      (∀ bs ∈ bss, Spec.Texportdots bs) →
      Spec.Timportdots bs_1 →
      Spec.Tmemtype_ I bs_2 memtype →
      Spec.Texportmemdots_ I (bss.flatten ++ bs_1 ++ bs_2)

/-- `Texporttabledots_` -/
inductive Spec.Texporttabledots_ : (I : IdCtxt) → List String → Prop where
  | expr {I : IdCtxt} {bss : List (List String)} {bs_1 : List String} {tabletype : TableType}
      {bs_2? : Option (List String)} {expr? : Option Expr} :
      (∀ bs ∈ bss, Spec.Texportdots bs) →
      Spec.Ttabletype_ I bs_1 tabletype →
      bs_2?.isSome = expr?.isSome →
      (∀ bs_2 expr, (bs_2, expr) ∈ zip? bs_2? expr? → Spec.Texpr_ I bs_2 expr) →
      Spec.Texporttabledots_ I (bss.flatten ++ bs_1 ++ bs_2?.getD [])
  | list {I : IdCtxt} {bss : List (List String)} {bs_1? : Option (List String)} {addrtype? : Option AddrType}
      {bs_2 : List String} {reftype : RefType} {bs_3 : List String} {exprs : List Expr} :
      (∀ bs ∈ bss, Spec.Texportdots bs) →
      bs_1?.isSome = addrtype?.isSome →
      (∀ bs_1 addrtype, (bs_1, addrtype) ∈ zip? bs_1? addrtype? → Spec.Taddrtype bs_1 addrtype) →
      Spec.Treftype_ I bs_2 reftype →
      Spec.Tlist (Spec.Telemexpr_ I) bs_3 exprs →
      Spec.Texporttabledots_ I (bss.flatten ++ bs_1?.getD [] ++ bs_2 ++ ["(", "elem"] ++ bs_3 ++ [")"])
  | funcidx {I : IdCtxt} {bss : List (List String)} {bs_1? : Option (List String)} {addrtype? : Option AddrType}
      {bs_2 : List String} {reftype : RefType} {bs_3s : List (List String)} {funcidxs : List FuncIdx} :
      (∀ bs ∈ bss, Spec.Texportdots bs) →
      bs_1?.isSome = addrtype?.isSome →
      (∀ bs_1 addrtype, (bs_1, addrtype) ∈ zip? bs_1? addrtype? → Spec.Taddrtype bs_1 addrtype) →
      Spec.Treftype_ I bs_2 reftype →
      bs_3s ≠ [] →
      bs_3s.length = funcidxs.length →
      (∀ bs_3 funcidx, (bs_3, funcidx) ∈ List.zip bs_3s funcidxs → Spec.Tfuncidx_ I bs_3 funcidx) →
      Spec.Texporttabledots_ I (bss.flatten ++ bs_1?.getD [] ++ bs_2 ++ ["(", "elem"] ++ bs_3s.flatten ++ [")"])
  | tabletype {I : IdCtxt} {bss : List (List String)} {bs_1 bs_2 : List String} {tabletype : TableType} :
      (∀ bs ∈ bss, Spec.Texportdots bs) →
      Spec.Timportdots bs_1 →
      Spec.Ttabletype_ I bs_2 tabletype →
      Spec.Texporttabledots_ I (bss.flatten ++ bs_1 ++ bs_2)

/-- `Texportfuncdots_` -/
inductive Spec.Texportfuncdots_ : (I : IdCtxt) → List String → Prop where
  | expr {I I' : IdCtxt} {bss : List (List String)} {bs_1 : List String} {v : TypeIdx × IdCtxt}
      {vs : List ((List Local) × IdCtxt)} {bs_2 bs_3 : List String} {expr : Expr} :
      (∀ bs ∈ bss, Spec.Texportdots bs) →
      Spec.Ttypeuse_ I bs_1 v →
      Spec.Tlocal_.many I bs_2 vs →
      Spec.Texpr_ I' bs_3 expr →
      Spec.Texportfuncdots_ I (bss.flatten ++ bs_1 ++ bs_2 ++ bs_3)
  | typeuse {I : IdCtxt} {bss : List (List String)} {bs_1 bs_2 : List String} {v : TypeIdx × IdCtxt} :
      (∀ bs ∈ bss, Spec.Texportdots bs) →
      Spec.Timportdots bs_1 →
      Spec.Ttypeuse_ I bs_2 v →
      Spec.Texportfuncdots_ I (bss.flatten ++ bs_1 ++ bs_2)

/-- `Tdecl_` -/
inductive Spec.Tdecl_ : (I : IdCtxt) → List String → Decl × IdCtxt → Prop where
  | type {I : IdCtxt} {v : TypeDef × IdCtxt} {bs : List String} :
      Spec.Ttype_ I bs v →
      Spec.Tdecl_ I bs (v.1.toDecl, v.2)
  | import_ {I : IdCtxt} {v : Import × IdCtxt} {bs : List String} :
      Spec.Timport_ I bs v →
      Spec.Tdecl_ I bs (v.1.toDecl, v.2)
  | tag {I : IdCtxt} {v : Tag × IdCtxt} {bs : List String} :
      Spec.Ttag_ I bs v →
      Spec.Tdecl_ I bs (v.1.toDecl, v.2)
  | global_ {I : IdCtxt} {v : Global × IdCtxt} {bs : List String} :
      Spec.Tglobal_ I bs v →
      Spec.Tdecl_ I bs (v.1.toDecl, v.2)
  | mem {I : IdCtxt} {v : Mem × IdCtxt} {bs : List String} :
      Spec.Tmem_ I bs v →
      Spec.Tdecl_ I bs (v.1.toDecl, v.2)
  | table {I : IdCtxt} {v : Table × IdCtxt} {bs : List String} :
      Spec.Ttable_ I bs v →
      Spec.Tdecl_ I bs (v.1.toDecl, v.2)
  | func {I : IdCtxt} {v : Func × IdCtxt} {bs : List String} :
      Spec.Tfunc_ I bs v →
      Spec.Tdecl_ I bs (v.1.toDecl, v.2)
  | data {I : IdCtxt} {v : Data × IdCtxt} {bs : List String} :
      Spec.Tdata_ I bs v →
      Spec.Tdecl_ I bs (v.1.toDecl, v.2)
  | elem {I : IdCtxt} {v : Elem × IdCtxt} {bs : List String} :
      Spec.Telem_ I bs v →
      Spec.Tdecl_ I bs (v.1.toDecl, v.2)
  | start {I : IdCtxt} {v : Start × IdCtxt} {bs : List String} :
      Spec.Tstart_ I bs v →
      Spec.Tdecl_ I bs (v.1.toDecl, v.2)
  | export_ {I : IdCtxt} {v : Export × IdCtxt} {bs : List String} :
      Spec.Texport_ I bs v →
      Spec.Tdecl_ I bs (v.1.toDecl, v.2)

mutual
/-- `Texporttag_` -/
inductive Spec.Texporttag_ : (I : IdCtxt) → (J : IdCtxt) → List String → List (Decl × IdCtxt) → Prop where
  | abbrev_tag {I J : IdCtxt} {x : Idx} {bs? : Option (List String)} {name? : Option Name} {bs_1 : List String}
      {name_1 : Name} {bs_2 bs_3 : List String} {vs : List (Decl × IdCtxt)} :
      bs?.isSome = name?.isSome →
      (∀ bs name, (bs, name) ∈ zip? bs? name? → Lexeme Spec.Tid bs name) →
      Lexeme Spec.Tname bs_1 name_1 →
      Spec.Texporttagdots_ I bs_2 →
      x.toNat = J.TAGS.length →
      Lexeme Spec.Tu32 bs_3 x →
      Spec.Tdecldots_ I J (["(", "export"] ++ bs_1 ++ ["(", "tag"] ++ bs_3 ++ [")", ")", "(", "tag"] ++ bs?.getD [] ++ bs_2 ++ [")"]) vs →
      Spec.Texporttag_ I J (["(", "tag"] ++ bs?.getD [] ++ ["(", "export"] ++ bs_1 ++ [")"] ++ bs_2 ++ [")"]) vs

/-- `Texportglobal_` -/
inductive Spec.Texportglobal_ : (I : IdCtxt) → (J : IdCtxt) → List String → List (Decl × IdCtxt) → Prop where
  | abbrev_global {I J : IdCtxt} {x : Idx} {bs? : Option (List String)} {name? : Option Name} {bs_1 : List String}
      {name_1 : Name} {bs_2 bs_3 : List String} {vs : List (Decl × IdCtxt)} :
      bs?.isSome = name?.isSome →
      (∀ bs name, (bs, name) ∈ zip? bs? name? → Lexeme Spec.Tid bs name) →
      Lexeme Spec.Tname bs_1 name_1 →
      Spec.Texportglobaldots_ I bs_2 →
      x.toNat = J.GLOBALS.length →
      Lexeme Spec.Tu32 bs_3 x →
      Spec.Tdecldots_ I J (["(", "export"] ++ bs_1 ++ ["(", "global"] ++ bs_3 ++ [")", ")", "(", "global"] ++ bs?.getD [] ++ bs_2 ++ [")"]) vs →
      Spec.Texportglobal_ I J (["(", "global"] ++ bs?.getD [] ++ ["(", "export"] ++ bs_1 ++ [")"] ++ bs_2 ++ [")"]) vs

/-- `Texportmem_` -/
inductive Spec.Texportmem_ : (I : IdCtxt) → (J : IdCtxt) → List String → List (Decl × IdCtxt) → Prop where
  | abbrev_memory {I J : IdCtxt} {x : Idx} {bs? : Option (List String)} {name? : Option Name} {bs_1 : List String}
      {name_1 : Name} {bs_2 bs_3 : List String} {vs : List (Decl × IdCtxt)} :
      bs?.isSome = name?.isSome →
      (∀ bs name, (bs, name) ∈ zip? bs? name? → Lexeme Spec.Tid bs name) →
      Lexeme Spec.Tname bs_1 name_1 →
      Spec.Texportmemdots_ I bs_2 →
      x.toNat = J.MEMS.length →
      Lexeme Spec.Tu32 bs_3 x →
      Spec.Tdecldots_ I J (["(", "export"] ++ bs_1 ++ ["(", "memory"] ++ bs_3 ++ [")", ")", "(", "memory"] ++ bs?.getD [] ++ bs_2 ++ [")"]) vs →
      Spec.Texportmem_ I J (["(", "memory"] ++ bs?.getD [] ++ ["(", "export"] ++ bs_1 ++ [")"] ++ bs_2 ++ [")"]) vs

/-- `Texporttable_` -/
inductive Spec.Texporttable_ : (I : IdCtxt) → (J : IdCtxt) → List String → List (Decl × IdCtxt) → Prop where
  | abbrev_table {I J : IdCtxt} {x : Idx} {bs? : Option (List String)} {name? : Option Name} {bs_1 : List String}
      {name_1 : Name} {bs_2 bs_3 : List String} {vs : List (Decl × IdCtxt)} :
      bs?.isSome = name?.isSome →
      (∀ bs name, (bs, name) ∈ zip? bs? name? → Lexeme Spec.Tid bs name) →
      Lexeme Spec.Tname bs_1 name_1 →
      Spec.Texporttabledots_ I bs_2 →
      x.toNat = J.TABLES.length →
      Lexeme Spec.Tu32 bs_3 x →
      Spec.Tdecldots_ I J (["(", "export"] ++ bs_1 ++ ["(", "table"] ++ bs_3 ++ [")", ")", "(", "table"] ++ bs?.getD [] ++ bs_2 ++ [")"]) vs →
      Spec.Texporttable_ I J (["(", "table"] ++ bs?.getD [] ++ ["(", "export"] ++ bs_1 ++ [")"] ++ bs_2 ++ [")"]) vs

/-- `Texportfunc_` -/
inductive Spec.Texportfunc_ : (I : IdCtxt) → (J : IdCtxt) → List String → List (Decl × IdCtxt) → Prop where
  | abbrev_func {I J : IdCtxt} {x : Idx} {bs? : Option (List String)} {name? : Option Name} {bs_1 : List String}
      {name_1 : Name} {bs_2 bs_3 : List String} {vs : List (Decl × IdCtxt)} :
      bs?.isSome = name?.isSome →
      (∀ bs name, (bs, name) ∈ zip? bs? name? → Lexeme Spec.Tid bs name) →
      Lexeme Spec.Tname bs_1 name_1 →
      Spec.Texportfuncdots_ I bs_2 →
      x.toNat = J.FUNCS.length →
      Lexeme Spec.Tu32 bs_3 x →
      Spec.Tdecldots_ I J (["(", "export"] ++ bs_1 ++ ["(", "func"] ++ bs_3 ++ [")", ")", "(", "func"] ++ bs?.getD [] ++ bs_2 ++ [")"]) vs →
      Spec.Texportfunc_ I J (["(", "func"] ++ bs?.getD [] ++ ["(", "export"] ++ bs_1 ++ [")"] ++ bs_2 ++ [")"]) vs

/-- `Tdatamem_` -/
inductive Spec.Tdatamem_ : (I : IdCtxt) → (J : IdCtxt) → List String → List (Decl × IdCtxt) → Prop where
  | abbrev_memory {I J : IdCtxt} {at_ : AddrType} {bs : List Byte} {n : uN 64} {x : Idx} {bs_1? : Option (List String)}
      {name? : Option Name} {bs_2 bs_3 bs_5 bs_6 : List String} {vs : List (Decl × IdCtxt)} :
      bs_1?.isSome = name?.isSome →
      (∀ bs_1 name, (bs_1, name) ∈ zip? bs_1? name? → Lexeme Spec.Tid bs_1 name) →
      Spec.Taddrtype bs_2 at_ →
      Spec.Tdatastring bs_3 bs →
      x.toNat = J.MEMS.length →
      at_ = AddrType.I32 →
      64 * Spec.Ki ≠ 0 →
      (n.toNat : Int) = Spec.ceilz ((bs.length : Rat) / ((64 * Spec.Ki : Nat) : Rat)) →
      Lexeme Spec.Tu64 bs_5 n →
      Lexeme Spec.Tu32 bs_6 x →
      Spec.Tdecldots_ I J (["(", "memory"] ++ bs_1?.getD [] ++ bs_2 ++ bs_5 ++ bs_5 ++ [")", "(", "data", "(", "memory"] ++ bs_6 ++ [")", "(", "i32.const", "0", ")"] ++ bs_3 ++ [")"]) vs →
      Spec.Tdatamem_ I J (["(", "memory"] ++ bs_1?.getD [] ++ bs_2 ++ ["(", "data"] ++ bs_3 ++ [")", ")"]) vs
  | abbrev_memory_2 {I J : IdCtxt} {at_ : AddrType} {bs : List Byte} {n : uN 64} {x : Idx} {bs_1? : Option (List String)}
      {name? : Option Name} {bs_2 bs_3 bs_5 bs_6 : List String} {vs : List (Decl × IdCtxt)} :
      bs_1?.isSome = name?.isSome →
      (∀ bs_1 name, (bs_1, name) ∈ zip? bs_1? name? → Lexeme Spec.Tid bs_1 name) →
      Spec.Taddrtype bs_2 at_ →
      Spec.Tdatastring bs_3 bs →
      x.toNat = J.MEMS.length →
      at_ = AddrType.I64 →
      64 * Spec.Ki ≠ 0 →
      (n.toNat : Int) = Spec.ceilz ((bs.length : Rat) / ((64 * Spec.Ki : Nat) : Rat)) →
      Lexeme Spec.Tu64 bs_5 n →
      Lexeme Spec.Tu32 bs_6 x →
      Spec.Tdecldots_ I J (["(", "memory"] ++ bs_1?.getD [] ++ bs_2 ++ bs_5 ++ bs_5 ++ [")", "(", "data", "(", "memory"] ++ bs_6 ++ [")", "(", "i64.const", "0", ")"] ++ bs_3 ++ [")"]) vs →
      Spec.Tdatamem_ I J (["(", "memory"] ++ bs_1?.getD [] ++ bs_2 ++ ["(", "data"] ++ bs_3 ++ [")", ")"]) vs

/-- `Telemtable_` -/
inductive Spec.Telemtable_ : (I : IdCtxt) → (J : IdCtxt) → List String → List (Decl × IdCtxt) → Prop where
  | abbrev_table {I J : IdCtxt} {at_ : AddrType} {es : List Expr} {n : uN 64} {x : Idx} {bs? : Option (List String)}
      {name? : Option Name} {bs_1 bs_2 : List String} {reftype : RefType} {bs_3 bs_5 bs_6 : List String}
      {vs : List (Decl × IdCtxt)} :
      bs?.isSome = name?.isSome →
      (∀ bs name, (bs, name) ∈ zip? bs? name? → Lexeme Spec.Tid bs name) →
      Spec.Taddrtype bs_1 at_ →
      Spec.Treftype_ I bs_2 reftype →
      Spec.Tlist (Spec.Telemexpr_ I) bs_3 es →
      x.toNat = J.TABLES.length →
      at_ = AddrType.I32 →
      n.toNat = es.length →
      Lexeme Spec.Tu64 bs_5 n →
      Lexeme Spec.Tu32 bs_6 x →
      Spec.Tdecldots_ I J (["(", "table"] ++ bs?.getD [] ++ bs_1 ++ bs_5 ++ bs_5 ++ bs_2 ++ [")", "(", "elem", "(", "table"] ++ bs_6 ++ [")", "(", "i32.const", "0", ")"] ++ bs_2 ++ bs_3 ++ [")"]) vs →
      Spec.Telemtable_ I J (["(", "table"] ++ bs?.getD [] ++ bs_1 ++ bs_2 ++ ["(", "elem"] ++ bs_3 ++ [")", ")"]) vs
  | abbrev_table_2 {I J : IdCtxt} {at_ : AddrType} {es : List Expr} {n : uN 64} {x : Idx} {bs? : Option (List String)}
      {name? : Option Name} {bs_1 bs_2 : List String} {reftype : RefType} {bs_3 bs_5 bs_6 : List String}
      {vs : List (Decl × IdCtxt)} :
      bs?.isSome = name?.isSome →
      (∀ bs name, (bs, name) ∈ zip? bs? name? → Lexeme Spec.Tid bs name) →
      Spec.Taddrtype bs_1 at_ →
      Spec.Treftype_ I bs_2 reftype →
      Spec.Tlist (Spec.Telemexpr_ I) bs_3 es →
      x.toNat = J.TABLES.length →
      at_ = AddrType.I64 →
      n.toNat = es.length →
      Lexeme Spec.Tu64 bs_5 n →
      Lexeme Spec.Tu32 bs_6 x →
      Spec.Tdecldots_ I J (["(", "table"] ++ bs?.getD [] ++ bs_1 ++ bs_5 ++ bs_5 ++ bs_2 ++ [")", "(", "elem", "(", "table"] ++ bs_6 ++ [")", "(", "i64.const", "0", ")"] ++ bs_2 ++ bs_3 ++ [")"]) vs →
      Spec.Telemtable_ I J (["(", "table"] ++ bs?.getD [] ++ bs_1 ++ bs_2 ++ ["(", "elem"] ++ bs_3 ++ [")", ")"]) vs
  | abbrev_table_3 {I J : IdCtxt} {at_ : AddrType} {ys : List Idx} {n : uN 64} {x : Idx} {bs? : Option (List String)}
      {name? : Option Name} {bs_1 bs_2 : List String} {reftype : RefType} {bs_3s : List (List String)}
      {bs_5 bs_6 : List String} {vs : List (Decl × IdCtxt)} :
      bs?.isSome = name?.isSome →
      (∀ bs name, (bs, name) ∈ zip? bs? name? → Lexeme Spec.Tid bs name) →
      Spec.Taddrtype bs_1 at_ →
      Spec.Treftype_ I bs_2 reftype →
      ys ≠ [] →
      ys.length = bs_3s.length →
      (∀ funcidx bs_3, (funcidx, bs_3) ∈ List.zip ys bs_3s → Spec.Tfuncidx_ I bs_3 funcidx) →
      x.toNat = J.TABLES.length →
      at_ = AddrType.I32 →
      n.toNat = ys.length →
      Lexeme Spec.Tu64 bs_5 n →
      Lexeme Spec.Tu32 bs_6 x →
      Spec.Tdecldots_ I J (["(", "table"] ++ bs?.getD [] ++ bs_1 ++ bs_5 ++ bs_5 ++ bs_2 ++ [")", "(", "elem", "(", "table"] ++ bs_6 ++ [")", "(", "i32.const", "0", ")"] ++ bs_2 ++ (bs_3s.map fun bs_7 => ["(", "ref.func"] ++ bs_7 ++ [")"]).flatten ++ [")"]) vs →
      Spec.Telemtable_ I J (["(", "table"] ++ bs?.getD [] ++ bs_1 ++ bs_2 ++ ["(", "elem"] ++ bs_3s.flatten ++ [")", ")"]) vs
  | abbrev_table_4 {I J : IdCtxt} {at_ : AddrType} {ys : List Idx} {n : uN 64} {x : Idx} {bs? : Option (List String)}
      {name? : Option Name} {bs_1 bs_2 : List String} {reftype : RefType} {bs_3s : List (List String)}
      {bs_5 bs_6 : List String} {vs : List (Decl × IdCtxt)} :
      bs?.isSome = name?.isSome →
      (∀ bs name, (bs, name) ∈ zip? bs? name? → Lexeme Spec.Tid bs name) →
      Spec.Taddrtype bs_1 at_ →
      Spec.Treftype_ I bs_2 reftype →
      ys ≠ [] →
      ys.length = bs_3s.length →
      (∀ funcidx bs_3, (funcidx, bs_3) ∈ List.zip ys bs_3s → Spec.Tfuncidx_ I bs_3 funcidx) →
      x.toNat = J.TABLES.length →
      at_ = AddrType.I64 →
      n.toNat = ys.length →
      Lexeme Spec.Tu64 bs_5 n →
      Lexeme Spec.Tu32 bs_6 x →
      Spec.Tdecldots_ I J (["(", "table"] ++ bs?.getD [] ++ bs_1 ++ bs_5 ++ bs_5 ++ bs_2 ++ [")", "(", "elem", "(", "table"] ++ bs_6 ++ [")", "(", "i64.const", "0", ")"] ++ bs_2 ++ (bs_3s.map fun bs_7 => ["(", "ref.func"] ++ bs_7 ++ [")"]).flatten ++ [")"]) vs →
      Spec.Telemtable_ I J (["(", "table"] ++ bs?.getD [] ++ bs_1 ++ bs_2 ++ ["(", "elem"] ++ bs_3s.flatten ++ [")", ")"]) vs

/-- `Timports_` -/
inductive Spec.Timports_ : (I : IdCtxt) → (J : IdCtxt) → List String → List (Decl × IdCtxt) → Prop where

/-- Any number of `Timports_`, some of which can be written as one. -/
inductive Spec.Timports_.many : (I : IdCtxt) → (J : IdCtxt) → List String → List (List (Decl × IdCtxt)) → Prop where
  | nil {I : IdCtxt} {J : IdCtxt} :
      Spec.Timports_.many I J [] []
  | cons {I : IdCtxt} {J : IdCtxt} {first rest : List String} {value : List (Decl × IdCtxt)} {values : List (List (Decl × IdCtxt))} :
      Spec.Timports_ I J first value →
      Spec.Timports_.many I J rest values →
      Spec.Timports_.many I J (first ++ rest) ([value] ++ values)
  | abbrev_import {I J : IdCtxt} {nm_1 : Name} {nm_2s : List Name} {bs : List String} {bs_1s bs_2s : List (List String)}
      {vs : List (ExternType × IdCtxt)} {vss : List (List (Decl × IdCtxt))} {rest : List String} :
      Lexeme Spec.Tname bs nm_1 →
      nm_2s.length = bs_1s.length →
      nm_2s.length = bs_2s.length →
      nm_2s.length = vs.length →
      (∀ nm_2 bs_1, (nm_2, bs_1) ∈ List.zip nm_2s bs_1s → Lexeme Spec.Tname bs_1 nm_2) →
      (∀ bs_2 v, (bs_2, v) ∈ List.zip bs_2s vs → Spec.Texterntype_ I bs_2 v) →
      Spec.Timports_.many I J (((List.zip bs_1s bs_2s).map fun (bs_3, bs_4) => ["(", "import"] ++ bs ++ bs_3 ++ bs_4 ++ [")"]).flatten ++ rest) vss →
      Spec.Timports_.many I J (["(", "import"] ++ bs ++ ((List.zip bs_1s bs_2s).map fun (bs_1, bs_2) => ["(", "item"] ++ bs_1 ++ bs_2 ++ [")"]).flatten ++ [")"] ++ rest) vss
  | abbrev_import_2 {I J : IdCtxt} {nm_1 : Name} {nm_2s : List Name} {bs : List String} {bs_1s : List (List String)}
      {bs_2 : List String} {v : ExternType × IdCtxt} {vss : List (List (Decl × IdCtxt))} {rest : List String} :
      Lexeme Spec.Tname bs nm_1 →
      nm_2s.length = bs_1s.length →
      (∀ nm_2 bs_1, (nm_2, bs_1) ∈ List.zip nm_2s bs_1s → Lexeme Spec.Tname bs_1 nm_2) →
      Spec.Texterntype_ I bs_2 v →
      Spec.Timports_.many I J ((bs_1s.map fun bs_3 => ["(", "import"] ++ bs ++ bs_3 ++ bs_2 ++ [")"]).flatten ++ rest) vss →
      Spec.Timports_.many I J (["(", "import"] ++ bs ++ (bs_1s.map fun bs_1 => ["(", "item"] ++ bs_1 ++ [")"]).flatten ++ bs_2 ++ [")"] ++ rest) vss

/-- `Tdecldots_` -/
inductive Spec.Tdecldots_ : (I : IdCtxt) → (J : IdCtxt) → List String → List (Decl × IdCtxt) → Prop where
  | mk {I J : IdCtxt} :
      Spec.Tdecldots_ I J [] []
  | decldots {I J : IdCtxt} {decl_1 : Decl} {I_1 : IdCtxt} {I_2s : List IdCtxt} {decl_2s : List Decl}
      {bs bs_1 : List String} :
      Spec.Tdecl_ I bs (decl_1, I_1) →
      I_2s.length = decl_2s.length →
      Spec.Tdecldots_ I (J ++ I_1) bs_1 ((List.zip I_2s decl_2s).map fun (I_2, decl_2) => (decl_2, I_2)) →
      Spec.Tdecldots_ I J (bs ++ bs_1) ([(decl_1, I_1)] ++ ((List.zip I_2s decl_2s).map fun (I_2_1, decl_2_1) => (decl_2_1, I_2_1)))
  | decldots_2 {I J : IdCtxt} {I_1s : List IdCtxt} {decl_1s : List Decl} {I_2s : List IdCtxt} {decl_2s : List Decl}
      {bs bs_1 : List String} :
      I_1s.length = decl_1s.length →
      Spec.Texporttag_ I J bs ((List.zip I_1s decl_1s).map fun (I_1, decl_1) => (decl_1, I_1)) →
      I_2s.length = decl_2s.length →
      Spec.Tdecldots_ I (J ++ Spec.concat_idctxt I_1s) bs_1 ((List.zip I_2s decl_2s).map fun (I_2, decl_2) => (decl_2, I_2)) →
      Spec.Tdecldots_ I J (bs ++ bs_1) (((List.zip I_1s decl_1s).map fun (I_1_1, decl_1_1) => (decl_1_1, I_1_1)) ++ ((List.zip I_2s decl_2s).map fun (I_2_1, decl_2_1) => (decl_2_1, I_2_1)))
  | decldots_3 {I J : IdCtxt} {I_1s : List IdCtxt} {decl_1s : List Decl} {I_2s : List IdCtxt} {decl_2s : List Decl}
      {bs bs_1 : List String} :
      I_1s.length = decl_1s.length →
      Spec.Texportglobal_ I J bs ((List.zip I_1s decl_1s).map fun (I_1, decl_1) => (decl_1, I_1)) →
      I_2s.length = decl_2s.length →
      Spec.Tdecldots_ I (J ++ Spec.concat_idctxt I_1s) bs_1 ((List.zip I_2s decl_2s).map fun (I_2, decl_2) => (decl_2, I_2)) →
      Spec.Tdecldots_ I J (bs ++ bs_1) (((List.zip I_1s decl_1s).map fun (I_1_1, decl_1_1) => (decl_1_1, I_1_1)) ++ ((List.zip I_2s decl_2s).map fun (I_2_1, decl_2_1) => (decl_2_1, I_2_1)))
  | decldots_4 {I J : IdCtxt} {I_1s : List IdCtxt} {decl_1s : List Decl} {I_2s : List IdCtxt} {decl_2s : List Decl}
      {bs bs_1 : List String} :
      I_1s.length = decl_1s.length →
      Spec.Texportmem_ I J bs ((List.zip I_1s decl_1s).map fun (I_1, decl_1) => (decl_1, I_1)) →
      I_2s.length = decl_2s.length →
      Spec.Tdecldots_ I (J ++ Spec.concat_idctxt I_1s) bs_1 ((List.zip I_2s decl_2s).map fun (I_2, decl_2) => (decl_2, I_2)) →
      Spec.Tdecldots_ I J (bs ++ bs_1) (((List.zip I_1s decl_1s).map fun (I_1_1, decl_1_1) => (decl_1_1, I_1_1)) ++ ((List.zip I_2s decl_2s).map fun (I_2_1, decl_2_1) => (decl_2_1, I_2_1)))
  | decldots_5 {I J : IdCtxt} {I_1s : List IdCtxt} {decl_1s : List Decl} {I_2s : List IdCtxt} {decl_2s : List Decl}
      {bs bs_1 : List String} :
      I_1s.length = decl_1s.length →
      Spec.Texporttable_ I J bs ((List.zip I_1s decl_1s).map fun (I_1, decl_1) => (decl_1, I_1)) →
      I_2s.length = decl_2s.length →
      Spec.Tdecldots_ I (J ++ Spec.concat_idctxt I_1s) bs_1 ((List.zip I_2s decl_2s).map fun (I_2, decl_2) => (decl_2, I_2)) →
      Spec.Tdecldots_ I J (bs ++ bs_1) (((List.zip I_1s decl_1s).map fun (I_1_1, decl_1_1) => (decl_1_1, I_1_1)) ++ ((List.zip I_2s decl_2s).map fun (I_2_1, decl_2_1) => (decl_2_1, I_2_1)))
  | decldots_6 {I J : IdCtxt} {I_1s : List IdCtxt} {decl_1s : List Decl} {I_2s : List IdCtxt} {decl_2s : List Decl}
      {bs bs_1 : List String} :
      I_1s.length = decl_1s.length →
      Spec.Texportfunc_ I J bs ((List.zip I_1s decl_1s).map fun (I_1, decl_1) => (decl_1, I_1)) →
      I_2s.length = decl_2s.length →
      Spec.Tdecldots_ I (J ++ Spec.concat_idctxt I_1s) bs_1 ((List.zip I_2s decl_2s).map fun (I_2, decl_2) => (decl_2, I_2)) →
      Spec.Tdecldots_ I J (bs ++ bs_1) (((List.zip I_1s decl_1s).map fun (I_1_1, decl_1_1) => (decl_1_1, I_1_1)) ++ ((List.zip I_2s decl_2s).map fun (I_2_1, decl_2_1) => (decl_2_1, I_2_1)))
  | decldots_7 {I J : IdCtxt} {I_1s : List IdCtxt} {decl_1s : List Decl} {I_2s : List IdCtxt} {decl_2s : List Decl}
      {bs bs_1 : List String} :
      I_1s.length = decl_1s.length →
      Spec.Tdatamem_ I J bs ((List.zip I_1s decl_1s).map fun (I_1, decl_1) => (decl_1, I_1)) →
      I_2s.length = decl_2s.length →
      Spec.Tdecldots_ I (J ++ Spec.concat_idctxt I_1s) bs_1 ((List.zip I_2s decl_2s).map fun (I_2, decl_2) => (decl_2, I_2)) →
      Spec.Tdecldots_ I J (bs ++ bs_1) (((List.zip I_1s decl_1s).map fun (I_1_1, decl_1_1) => (decl_1_1, I_1_1)) ++ ((List.zip I_2s decl_2s).map fun (I_2_1, decl_2_1) => (decl_2_1, I_2_1)))
  | decldots_8 {I J : IdCtxt} {I_1s : List IdCtxt} {decl_1s : List Decl} {I_2s : List IdCtxt} {decl_2s : List Decl}
      {bs bs_1 : List String} :
      I_1s.length = decl_1s.length →
      Spec.Telemtable_ I J bs ((List.zip I_1s decl_1s).map fun (I_1, decl_1) => (decl_1, I_1)) →
      I_2s.length = decl_2s.length →
      Spec.Tdecldots_ I (J ++ Spec.concat_idctxt I_1s) bs_1 ((List.zip I_2s decl_2s).map fun (I_2, decl_2) => (decl_2, I_2)) →
      Spec.Tdecldots_ I J (bs ++ bs_1) (((List.zip I_1s decl_1s).map fun (I_1_1, decl_1_1) => (decl_1_1, I_1_1)) ++ ((List.zip I_2s decl_2s).map fun (I_2_1, decl_2_1) => (decl_2_1, I_2_1)))
  | decldots_9 {I J : IdCtxt} {I_1s : List IdCtxt} {decl_1s : List Decl} {I_2s : List IdCtxt} {decl_2s : List Decl}
      {bs bs_1 : List String} :
      I_1s.length = decl_1s.length →
      Spec.Timports_ I J bs ((List.zip I_1s decl_1s).map fun (I_1, decl_1) => (decl_1, I_1)) →
      I_2s.length = decl_2s.length →
      Spec.Tdecldots_ I (J ++ Spec.concat_idctxt I_1s) bs_1 ((List.zip I_2s decl_2s).map fun (I_2, decl_2) => (decl_2, I_2)) →
      Spec.Tdecldots_ I J (bs ++ bs_1) (((List.zip I_1s decl_1s).map fun (I_1_1, decl_1_1) => (decl_1_1, I_1_1)) ++ ((List.zip I_2s decl_2s).map fun (I_2_1, decl_2_1) => (decl_2_1, I_2_1)))
end

/-- `Tmodule` -/
inductive Spec.Tmodule : List String → Module → Prop where
  | mk {types : List TypeDef} {imports : List Import} {tags : List Tag} {globals : List Global} {mems : List Mem}
      {tables : List Table} {funcs : List Func} {datas : List Data} {elems : List Elem} {start? : Option Start}
      {exports : List Export} {Is : List IdCtxt} {decls : List Decl} {I' : IdCtxt} {bs? : Option (List String)}
      {name? : Option Name} {bs_1 : List String} :
      bs?.isSome = name?.isSome →
      (∀ bs name, (bs, name) ∈ zip? bs? name? → Lexeme Spec.Tid bs name) →
      Is.length = decls.length →
      Spec.Tdecldots_ I' { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := [], LABELS := [], FIELDS := [], TYPEDEFS := [] : IdCtxt } bs_1 ((List.zip Is decls).map fun (I, decl) => (decl, I)) →
      I' = Spec.concat_idctxt Is →
      Spec.Idctxt_ok I' →
      types = Spec.typesd decls →
      imports = Spec.importsd decls →
      tags = Spec.tagsd decls →
      globals = Spec.globalsd decls →
      mems = Spec.memsd decls →
      tables = Spec.tablesd decls →
      funcs = Spec.funcsd decls →
      datas = Spec.datasd decls →
      elems = Spec.elemsd decls →
      start?.toList = Spec.startsd decls →
      exports = Spec.exportsd decls →
      Spec.ordered decls = true →
      Spec.Tmodule (["(", "module"] ++ bs?.getD [] ++ bs_1 ++ [")"]) (Module.MODULE types imports tags globals mems tables funcs datas elems start? exports)
  | abbrev_decldots {I : IdCtxt} {bs : List String} {vs : List (Decl × IdCtxt)} {module_ : Module} :
      Spec.Tdecldots_ I { TYPES := [], TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := [], LABELS := [], FIELDS := [], TYPEDEFS := [] : IdCtxt } bs vs →
      Spec.Tmodule (["(", "module"] ++ bs ++ [")"]) module_ →
      Spec.Tmodule bs module_

end Wasm
