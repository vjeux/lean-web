import Wasm.Gen.ExecutionModules

/-!
# Matching of types

Types are compared once they are closed: an index of a type stands for its definition, in which the indices before it stand for theirs. Then two defined types are the same if they are equal,
and what matches what is found from their supertypes, whatever context they come from (spec 016 FR9).
-/

namespace Wasm.Types

/-- The composite type that a defined type stands for. -/
def expand (dt : DefType) : Option CompType := (Spec.unrolldt dt).map fun | .SUB _ _ ct => ct

/-! ## Closed types -/

/-- A heap type with the definitions `ts` for its indices. -/
def closeHeap (ts : Array DefType) : HeapType → Option HeapType
  | .IDX x => ts[x.toNat]?.map DefType.toHeapType
  | .DEF rt i => (Spec.subst_all_deftype ⟨rt, i⟩ (ts.toList.map DefType.toTypeUse)).map DefType.toHeapType
  | ht => some ht

def closeRef (ts : Array DefType) (rt : RefType) : Option RefType := (closeHeap ts rt.heaptype).map (.REF rt.null?)

def closeVal (ts : Array DefType) : ValType → Option ValType
  | .REF null? ht => (closeHeap ts ht).map (.REF null?)
  | t => some t

def closeStorage (ts : Array DefType) : StorageType → Option StorageType
  | .REF null? ht => (closeHeap ts ht).map (.REF null?)
  | t => some t

def closeField (ts : Array DefType) : FieldType → Option FieldType
  | .mk m zt => (closeStorage ts zt).map (.mk m)

def closeComp (ts : Array DefType) : CompType → Option CompType
  | .STRUCT fts => (fts.mapM (closeField ts)).map .STRUCT
  | .ARRAY ft => (closeField ts ft).map .ARRAY
  | .FUNC t_1s t_2s => do some (.FUNC (← t_1s.mapM (closeVal ts)) (← t_2s.mapM (closeVal ts)))

/-- The defined type of a type use. -/
def closeUse (ts : Array DefType) : TypeUse → Option DefType
  | .IDX x => ts[x.toNat]?
  | .DEF rt i => Spec.subst_all_deftype ⟨rt, i⟩ (ts.toList.map DefType.toTypeUse)
  | .REC _ => none

def closeGlobal (ts : Array DefType) (gt : GlobalType) : Option GlobalType := (closeVal ts gt.valtype).map (.mk gt.mut?)

def closeTable (ts : Array DefType) (tt : TableType) : Option TableType := (closeRef ts tt.reftype).map (.mk tt.addrtype tt.limits)

def closeExtern (ts : Array DefType) : ExternType → Option ExternType
  | .TAG tu => (closeUse ts tu).map fun dt => .TAG dt.toTypeUse
  | .GLOBAL gt => (closeGlobal ts gt).map .GLOBAL
  | .MEM mt => some (.MEM mt)
  | .TABLE tt => (closeTable ts tt).map .TABLE
  | .FUNC tu => (closeUse ts tu).map fun dt => .FUNC dt.toTypeUse

/-- The definitions of a recursive type behind those that are there, closed. -/
def addType (ts : Array DefType) (rt : RecType) : Option (Array DefType) := do
  let dts ← Spec.rolldt (BitVec.ofNat 32 ts.size) rt
  let dts ← Spec.subst_all_deftypes dts (ts.toList.map DefType.toTypeUse)
  some (ts ++ dts.toArray)

/-! ## Matching -/

/-- The definitions of the supertypes of a defined type. -/
def supers (dt : DefType) : List DefType := match Spec.unrolldt dt with
  | some (.SUB _ tus _) => tus.filterMap fun
    | .DEF rt i => some ⟨rt, i⟩
    | _ => none
  | none => []

/-- Whether a defined type is another one or has it as a supertype, in at most so many steps. -/
def matchesDefIn : (steps : Nat) → DefType → DefType → Bool
  | 0, a, b => a == b
  | n + 1, a, b => a == b || (supers a).any (matchesDefIn n · b)

/-- No chain of supertypes is longer. -/
def longest : Nat := 2 ^ 32

def matchesDef (a b : DefType) : Bool := matchesDefIn longest a b

/-- Whether a closed heap type is one of these three, or below them. -/
def isAny : HeapType → Bool
  | .ANY | .EQ | .I31 | .STRUCT | .ARRAY | .NONE => true
  | .DEF rt i => match expand ⟨rt, i⟩ with
    | some (.STRUCT _) | some (.ARRAY _) => true
    | _ => false
  | _ => false

def isFunc : HeapType → Bool
  | .FUNC | .NOFUNC => true
  | .DEF rt i => match expand ⟨rt, i⟩ with
    | some (.FUNC _ _) => true
    | _ => false
  | _ => false

/-- `Heaptype_sub` of closed types. -/
def matchesHeap : HeapType → HeapType → Bool
  | .BOT, _ => true
  | .NONE, b => isAny b
  | .NOFUNC, b => isFunc b
  | .NOEXN, b => b == .EXN || b == .NOEXN
  | .NOEXTERN, b => b == .EXTERN || b == .NOEXTERN
  | .DEF rt i, .DEF rt' i' => matchesDef ⟨rt, i⟩ ⟨rt', i'⟩
  | .DEF rt i, b => match expand ⟨rt, i⟩ with
    | some (.STRUCT _) => b == .STRUCT || b == .EQ || b == .ANY
    | some (.ARRAY _) => b == .ARRAY || b == .EQ || b == .ANY
    | some (.FUNC _ _) => b == .FUNC
    | none => false
  | .I31, b => b == .I31 || b == .EQ || b == .ANY
  | .STRUCT, b => b == .STRUCT || b == .EQ || b == .ANY
  | .ARRAY, b => b == .ARRAY || b == .EQ || b == .ANY
  | .EQ, b => b == .EQ || b == .ANY
  | a, b => a == b

def matchesRef (a b : RefType) : Bool := (a.null?.isNone || b.null?.isSome) && matchesHeap a.heaptype b.heaptype

def matchesVal : ValType → ValType → Bool
  | .BOT, _ => true
  | .REF n ht, .REF n' ht' => matchesRef (.REF n ht) (.REF n' ht')
  | a, b => a == b

def matchesAll (as bs : List ValType) : Bool := as.length == bs.length && (as.zip bs).all fun (a, b) => matchesVal a b

def matchesStorage : StorageType → StorageType → Bool
  | .BOT, .I8 | .BOT, .I16 => false
  | .BOT, _ => true
  | .REF n ht, .REF n' ht' => matchesRef (.REF n ht) (.REF n' ht')
  | a, b => a == b

def matchesField : FieldType → FieldType → Bool
  | .mk none a, .mk none b => matchesStorage a b
  | .mk (some _) a, .mk (some _) b => matchesStorage a b && matchesStorage b a
  | _, _ => false

def matchesComp : CompType → CompType → Bool
  | .STRUCT as, .STRUCT bs => bs.length ≤ as.length && (as.zip bs).all fun (a, b) => matchesField a b
  | .ARRAY a, .ARRAY b => matchesField a b
  | .FUNC a_1s a_2s, .FUNC b_1s b_2s => matchesAll b_1s a_1s && matchesAll a_2s b_2s
  | _, _ => false

def matchesLimits (a b : Limits) : Bool :=
  b.u64.toNat ≤ a.u64.toNat && match a.u64?, b.u64? with
    | _, none => true
    | some m, some n => m.toNat ≤ n.toNat
    | none, some _ => false

def matchesGlobal (a b : GlobalType) : Bool := match a.mut?, b.mut? with
  | none, none => matchesVal a.valtype b.valtype
  | some _, some _ => matchesVal a.valtype b.valtype && matchesVal b.valtype a.valtype
  | _, _ => false

/-- `Externtype_sub` of closed types. -/
def matchesExtern : ExternType → ExternType → Bool
  | .TAG a, .TAG b => match Spec.as_deftype a, Spec.as_deftype b with
    | some a, some b => matchesDef a b && matchesDef b a
    | _, _ => false
  | .GLOBAL a, .GLOBAL b => matchesGlobal a b
  | .MEM a, .MEM b => a.addrtype == b.addrtype && matchesLimits a.limits b.limits && a.share? == b.share?
  | .TABLE a, .TABLE b => a.addrtype == b.addrtype && matchesLimits a.limits b.limits && matchesRef a.reftype b.reftype && matchesRef b.reftype a.reftype
  | .FUNC a, .FUNC b => match Spec.as_deftype a, Spec.as_deftype b with
    | some a, some b => matchesDef a b
    | _, _ => false
  | _, _ => false

end Wasm.Types
