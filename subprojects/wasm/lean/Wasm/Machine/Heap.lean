import Wasm.Machine.Memories
import Wasm.Machine.Room

/-!
# The instructions on references, structures and arrays

Fields that an array does not have are told apart from elements and bytes that a segment does not have (spec 016 FR11).
-/

namespace Wasm.Machine

namespace Config

/-- The fields of the structure type `x`. -/
def fields? (c : Config) (x : Idx) : Option (List FieldType) := match c.frame.home.shapes[x.toNat]? with
  | some (.STRUCT fts) => some fts
  | _ => none

/-- The type of what the array type `x` has. -/
def element? (c : Config) (x : Idx) : Option StorageType := match c.frame.home.shapes[x.toNat]? with
  | some (.ARRAY (.mk _ zt)) => some zt
  | _ => none

def newStruct (c : Config) (x : Idx) (fields : Array FieldVal) (vs : List Val) : Option Next := do
  let dt ← c.frame.home.types[x.toNat]?
  let a := c.store.structs.size
  some (.step ((c.mapStructs (·.push ⟨dt, fields⟩)).put (.REF_STRUCT_ADDR a :: vs)))

def newArray (c : Config) (x : Idx) (fields : Array FieldVal) (vs : List Val) : Option Next := do
  let dt ← c.frame.home.types[x.toNat]?
  let a := c.store.arrays.size
  some (.step ((c.mapArrays (·.push ⟨dt, fields⟩)).put (.REF_ARRAY_ADDR a :: vs)))

/-- With the fields of an array from `i` on changed to these. -/
def withFields (c : Config) (a i : Nat) (part : Array FieldVal) : Config := c.mapArrays (·.modify a fun ⟨type, fields⟩ => ⟨type, putEach fields i part⟩)

def withField (c : Config) (a i : Nat) (f : FieldVal) : Config := c.mapArrays (·.modify a fun ⟨type, fields⟩ => ⟨type, fields.set! i f⟩)

def arrayLength (c : Config) (a : Nat) : Option Nat := c.store.arrays[a]?.map (·.fields.size)

end Config

/-- The fields that a storage type of this kind has, which are packed or not. -/
def hasKind : StorageType → FieldVal → Bool
  | .I8, .PACK .I8 _ | .I16, .PACK .I16 _ => true
  | .I8, _ | .I16, _ | _, .PACK .. => false
  | _, _ => true

def isPacked : StorageType → Bool
  | .I8 | .I16 => true
  | _ => false

/-- The default value of a field. -/
def defaultField (zt : StorageType) : Option FieldVal := do Spec.packfield_ zt (← (← Spec.default_ (Spec.unpack zt)))

/-- The value that some bytes are in an array of this type, where a field is got from them. -/
def valueAt (bytes : ByteArray) (i : Nat) (zt : StorageType) : Option Val := (fieldAt bytes i zt).bind fun
  | .PACK .I8 n => some (i32 n.toNat)
  | .PACK .I16 n => some (i32 n.toNat)
  | .CONST nt n => some (.CONST nt n)
  | .VCONST vt n => some (.VCONST vt n)
  | _ => none

/-- `n` fields of this type that the bytes from `j` on are. -/
def fieldsAt (bytes : ByteArray) (j n : Nat) (zt : StorageType) (size : Nat) : Option (Array FieldVal) := go n j (Array.emptyWithCapacity n)
where
  go : Nat → Nat → Array FieldVal → Option (Array FieldVal)
    | 0, _, fs => some fs
    | n + 1, j, fs => match fieldAt bytes j zt with
      | some f => go n (j + size) (fs.push f)
      | none => none

/-! ## Operands -/

/-- An integer of 32 bits. -/
@[inline] def int? : Val → Option Nat
  | .CONST .I32 n => some n.toNat
  | _ => none

/-- A structure, or null. -/
@[inline] def struct? : Val → Option (Option StructAddr)
  | .REF_NULL_ADDR => some none
  | .REF_STRUCT_ADDR a => some (some a)
  | _ => none

/-- An array, or null. -/
@[inline] def array? : Val → Option (Option ArrayAddr)
  | .REF_NULL_ADDR => some none
  | .REF_ARRAY_ADDR a => some (some a)
  | _ => none

/-! ## Structures -/

def structNew (c : Config) (x : Idx) (vals : List Val) : Option Next := do
  let fts ← c.fields? x
  let (taken, vs) ← split fts.length vals
  c.newStruct x (← (fts.zip taken.reverse).mapM fun (.mk _ zt, v) => Spec.packfield_ zt v).toArray vs

def structNewDefault (c : Config) (x : Idx) (vs : List Val) : Option Next := do c.newStruct x (← (← c.fields? x).mapM fun (.mk _ zt) => defaultField zt).toArray vs

def structGet (c : Config) (sx? : Option Sx) (x : Idx) (i : Nat) : List Val → Option Next
  | r :: vs => do
    match ← struct? r with
    | none => c.trap .nullStructure
    | some a => do
      let .mk _ zt ← (← c.fields? x)[i]?
      some (.step (c.put ((← Spec.unpackfield_ zt sx? (← (← c.store.structs[a]?).fields[i]?)) :: vs)))
  | _ => none

def structSet (c : Config) (x : Idx) (i : Nat) : List Val → Option Next
  | v :: r :: vs => do
    match ← struct? r with
    | none => c.trap .nullStructure
    | some a => do
      let .mk _ zt ← (← c.fields? x)[i]?
      let f ← Spec.packfield_ zt v
      if i < (← c.store.structs[a]?.map (·.fields.size)) then some (.step ((c.put vs).mapStructs (·.modify a fun ⟨type, fields⟩ => ⟨type, fields.set! i f⟩))) else none
  | _ => none

/-! ## New arrays -/

def arrayNewFixed (c : Config) (x : Idx) (n : Nat) (vals : List Val) : Option Next := do
  let (taken, vs) ← split n vals
  let zt ← c.element? x
  c.newArray x (← taken.reverse.mapM (Spec.packfield_ zt)).toArray vs

/-- So many fields that are all the same. None of them has to be there if there is none. -/
def copies (n : Nat) : Option FieldVal → Option (Array FieldVal)
  | some f => some (Array.replicate n f)
  | none => if n = 0 then some #[] else none

def arrayNew (c : Config) (x : Idx) : List Val → Option Next
  | n :: v :: vs => do
    let n ← int? n
    let zt ← c.element? x
    c.newArray x (← copies n (Spec.packfield_ zt v)) vs
  | _ => none

def arrayNewDefault (c : Config) (x : Idx) : List Val → Option Next
  | n :: vs => do
    let n ← int? n
    c.newArray x (Array.replicate n (← defaultField (← c.element? x))) vs
  | _ => none

def arrayNewData (c : Config) (x y : Idx) : List Val → Option Next
  | n :: j :: vs => do
    let n ← int? n
    let j ← int? j
    let data ← c.store.datas[← c.frame.home.datas[y.toNat]?]?
    let zt ← c.element? x
    let size := (← Spec.zsize zt) / 8
    if j + n * size > data.size then c.trap .dataBounds else c.newArray x (← fieldsAt data j n zt size) vs
  | _ => none

def arrayNewElem (c : Config) (x y : Idx) : List Val → Option Next
  | n :: j :: vs => do
    let n ← int? n
    let j ← int? j
    let elem := (← c.store.elems[← c.frame.home.elems[y.toNat]?]?).refs
    if j + n > elem.size then c.trap .elemBounds
    else do
      let zt ← c.element? x
      if isPacked zt ∧ n ≠ 0 then none else c.newArray x ((elem.extract j (j + n)).map Ref.toFieldVal) vs
  | _ => none

/-! ## Fields of arrays -/

def arrayGet (c : Config) (sx? : Option Sx) (x : Idx) : List Val → Option Next
  | i :: r :: vs => do
    let i ← int? i
    match ← array? r with
    | none => c.trap .nullArray
    | some a => do match (← c.store.arrays[a]?).fields[i]? with
      | some f => do some (.step (c.put ((← Spec.unpackfield_ (← c.element? x) sx? f) :: vs)))
      | none => c.trap .arrayBounds
  | _ => none

def arraySet (c : Config) (x : Idx) : List Val → Option Next
  | v :: i :: r :: vs => do
    let i ← int? i
    match ← array? r with
    | none => c.trap .nullArray
    | some a => do
      if i < (← c.arrayLength a) then do some (.step ((c.put vs).withField a i (← Spec.packfield_ (← c.element? x) v)))
      else c.trap .arrayBounds
  | _ => none

def arrayLen (c : Config) : List Val → Option Next
  | r :: vs => do
    match ← array? r with
    | none => c.trap .nullArray
    | some a => do
      let n ← c.arrayLength a
      if n < reach .I32 then some (.step (c.put (i32 n :: vs))) else none
  | _ => none

/-! ## Many fields

As for memories and tables: one field, as a rule does it, or all of them where the rules come to the same end. -/

def fillFieldsOne (c : Config) (x : Idx) : List Val → Option Next
  | n :: w :: i :: r :: vs => do
    let n ← int? n
    let i ← int? i
    match ← array? r with
    | none => c.trap .nullArray
    | some a =>
      if (c.arrayLength a).any (i + n > ·) then c.trap .arrayBounds
      else if n = 0 then some (.step (c.put vs))
      else if i + 1 < reach .I32 then some (.step (c.go (w :: i32 i :: r :: vs) [.ARRAY_SET x, r.toInstr, following .I32 i, w.toInstr, (i32 (n - 1)).toInstr, .ARRAY_FILL x]))
      else none
  | _ => none

/-- The array, the place, the field and how many there are. -/
def fillFields (c : Config) (x : Idx) : List Val → Option (Nat × Nat × FieldVal × Nat × List Val)
  | n :: w :: i :: .REF_ARRAY_ADDR a :: vs => do
    let n ← int? n
    let i ← int? i
    let size ← c.arrayLength a
    let f ← Spec.packfield_ (← c.element? x) w
    if i + n ≤ size ∧ i + n < reach .I32 then some (a, i, f, n, vs) else none
  | _ => none

/-- The type of the fields that are read says how a packed one is extended. -/
def copyFieldsOne (c : Config) (x_1 x_2 : Idx) : List Val → Option Next
  | n :: i_2 :: r_2 :: i_1 :: r_1 :: vs => do
    let n ← int? n
    let i_2 ← int? i_2
    let i_1 ← int? i_1
    if (r_1 = .REF_NULL_ADDR ∧ isRef r_2) ∨ (r_2 = .REF_NULL_ADDR ∧ isRef r_1) then c.trap .nullArray
    else do
      let a_1 ← (← array? r_1)
      let a_2 ← (← array? r_2)
      if (c.arrayLength a_1).any (i_1 + n > ·) ∨ (c.arrayLength a_2).any (i_2 + n > ·) then c.trap .arrayBounds
      else if n = 0 then some (.step (c.put vs))
      else do
        let sx? := Spec.sx (← c.element? x_2)
        if i_1 ≤ i_2 then
          if i_1 + 1 < reach .I32 ∧ i_2 + 1 < reach .I32 then
            some (.step (c.go (i32 i_2 :: r_2 :: i32 i_1 :: r_1 :: vs)
              [.ARRAY_GET sx? x_2, .ARRAY_SET x_1, r_1.toInstr, following .I32 i_1, r_2.toInstr, following .I32 i_2, (i32 (n - 1)).toInstr, .ARRAY_COPY x_1 x_2]))
          else none
        else if i_1 + n ≤ reach .I32 ∧ i_2 + n ≤ reach .I32 then
          some (.step (c.go (i32 (i_2 + n - 1) :: r_2 :: i32 (i_1 + n - 1) :: r_1 :: vs)
            [.ARRAY_GET sx? x_2, .ARRAY_SET x_1, r_1.toInstr, (i32 i_1).toInstr, r_2.toInstr, (i32 i_2).toInstr, (i32 (n - 1)).toInstr, .ARRAY_COPY x_1 x_2]))
        else none
  | _ => none

/-- The array, the place and the fields. They are what both types have, so that getting one and setting it changes nothing of it. -/
def copyFields (c : Config) (x_1 x_2 : Idx) : List Val → Option (Nat × Nat × Array FieldVal × List Val)
  | n :: i_2 :: .REF_ARRAY_ADDR a_2 :: i_1 :: .REF_ARRAY_ADDR a_1 :: vs => do
    let n ← int? n
    let i_2 ← int? i_2
    let i_1 ← int? i_1
    let size_1 ← c.arrayLength a_1
    let size_2 ← c.arrayLength a_2
    let zt_1 ← c.element? x_1
    let zt_2 ← c.element? x_2
    let part := (← c.store.arrays[a_2]?).fields.extract i_2 (i_2 + n)
    if (i_1 + n ≤ size_1 ∧ i_2 + n ≤ size_2) ∧ (i_1 + n < reach .I32 ∧ i_2 + n < reach .I32) ∧ part.all fun f => hasKind zt_1 f && hasKind zt_2 f then some (a_1, i_1, part, vs) else none
  | _ => none

def initElemOne (c : Config) (x y : Idx) : List Val → Option Next
  | n :: j :: i :: r :: vs => do
    let n ← int? n
    let j ← int? j
    let i ← int? i
    match ← array? r with
    | none => c.trap .nullArray
    | some a =>
      if (c.arrayLength a).any (i + n > ·) then c.trap .arrayBounds
      else if (elem? c y).any fun (_, size) => j + n > size then c.trap .elemBounds
      else if n = 0 then some (.step (c.put vs))
      else if i + 1 < reach .I32 ∧ j + 1 < reach .I32 then do
        let ref ← (← c.store.elems[← c.frame.home.elems[y.toNat]?]?).refs[j]?
        some (.step (c.go (ref.toVal :: i32 i :: r :: vs) [.ARRAY_SET x, r.toInstr, following .I32 i, following .I32 j, (i32 (n - 1)).toInstr, .ARRAY_INIT_ELEM x y]))
      else none
  | _ => none

def initElem (c : Config) (x y : Idx) : List Val → Option (Nat × Nat × Array FieldVal × List Val)
  | n :: j :: i :: .REF_ARRAY_ADDR a :: vs => do
    let n ← int? n
    let j ← int? j
    let i ← int? i
    let size ← c.arrayLength a
    let zt ← c.element? x
    let elem ← c.store.elems[← c.frame.home.elems[y.toNat]?]?
    if (i + n ≤ size ∧ j + n ≤ elem.refs.size) ∧ (i + n < reach .I32 ∧ j + n < reach .I32) ∧ ¬isPacked zt then some (a, i, (elem.refs.extract j (j + n)).map Ref.toFieldVal, vs) else none
  | _ => none

/-- How many bytes of a data segment one field takes. -/
def fieldBytes (c : Config) (x : Idx) : Option Nat := do some ((← Spec.zsize (← c.element? x)) / 8)

def initDataOne (c : Config) (x y : Idx) : List Val → Option Next
  | n :: j :: i :: r :: vs => do
    let n ← int? n
    let j ← int? j
    let i ← int? i
    match ← array? r with
    | none => c.trap .nullArray
    | some a =>
      if (c.arrayLength a).any (i + n > ·) then c.trap .arrayBounds
      else if (fieldBytes c x).any fun w => (data? c y).any fun (_, size) => j + n * w > size then c.trap .dataBounds
      else if n = 0 then some (.step (c.put vs))
      else do
        let zt ← c.element? x
        let w ← fieldBytes c x
        let data ← c.store.datas[← c.frame.home.datas[y.toNat]?]?
        if j + w ≤ data.size ∧ i + 1 < reach .I32 ∧ j + w < reach .I32 then do
          some (.step (c.go ((← valueAt data j zt) :: i32 i :: r :: vs) [.ARRAY_SET x, r.toInstr, following .I32 i, (i32 (j + w)).toInstr, (i32 (n - 1)).toInstr, .ARRAY_INIT_DATA x y]))
        else none
  | _ => none

def initData (c : Config) (x y : Idx) : List Val → Option (Nat × Nat × Array FieldVal × List Val)
  | n :: j :: i :: .REF_ARRAY_ADDR a :: vs => do
    let n ← int? n
    let j ← int? j
    let i ← int? i
    let size ← c.arrayLength a
    let zt ← c.element? x
    let w ← fieldBytes c x
    let data ← c.store.datas[← c.frame.home.datas[y.toNat]?]?
    if (i + n ≤ size ∧ j + n * w ≤ data.size) ∧ i + n < reach .I32 ∧ j + n * w < reach .I32 then do some (a, i, ← fieldsAt data j n zt w, vs) else none
  | _ => none

/-- The fields from `i` on, in the array `a`. -/
def writeFields (c : Config) : Nat × Nat × Array FieldVal × List Val → Option Next
  | (a, i, part, vs) => some (.step ((c.put vs).withFields a i part))

/-- The instructions on references, structures and arrays. -/
def heap (i : Instr) (c : Config) : Option Next := do
  let home := c.frame.home
  match i, c.frame.vals with
  | .REF_NULL _, vs => some (.step (c.put (.REF_NULL_ADDR :: vs)))
  | .REF_FUNC x, vs => do some (.step (c.put (.REF_FUNC_ADDR (← home.funcs[x.toNat]?) :: vs)))
  | .REF_IS_NULL, v :: vs => if isRef v then some (.step (c.put (bool (v == .REF_NULL_ADDR) :: vs))) else none
  | .REF_AS_NON_NULL, v :: _ => if v = .REF_NULL_ADDR then c.trap .nullReference else if isRef v then some (.step c) else none
  | .REF_EQ, v_2 :: v_1 :: vs => if isRef v_1 && isRef v_2 then some (.step (c.put (bool (v_1 == v_2) :: vs))) else none
  | .REF_TEST rt, v :: vs => do some (.step (c.put (bool (c.isOf (← ref? v) rt) :: vs)))
  | .REF_CAST rt, v :: _ => do if c.isOf (← ref? v) rt then some (.step c) else c.trap .cast
  | .REF_I31, .CONST .I32 n :: vs => some (.step (c.put (.REF_I31_NUM (Spec.wrap__ 32 31 n) :: vs)))
  | .I31_GET _, .REF_NULL_ADDR :: _ => c.trap .nullI31
  | .I31_GET sx, .REF_I31_NUM n :: vs => some (.step (c.put (i32 (extendNat 31 32 sx n.toNat) :: vs)))
  | .EXTERN_CONVERT_ANY, .REF_NULL_ADDR :: _ => some (.step c)
  | .EXTERN_CONVERT_ANY, v :: vs => do some (.step (c.put (.REF_EXTERN (← ref? v) :: vs)))
  | .ANY_CONVERT_EXTERN, .REF_NULL_ADDR :: _ => some (.step c)
  | .ANY_CONVERT_EXTERN, .REF_EXTERN r :: vs => some (.step (c.put (r.toVal :: vs)))
  | .STRUCT_NEW x, vals => structNew c x vals
  | .STRUCT_NEW_DEFAULT x, vals => structNewDefault c x vals
  | .STRUCT_GET sx? x i, vals => structGet c sx? x i.toNat vals
  | .STRUCT_SET x i, vals => structSet c x i.toNat vals
  | .ARRAY_NEW x, vals => arrayNew c x vals
  | .ARRAY_NEW_DEFAULT x, vals => arrayNewDefault c x vals
  | .ARRAY_NEW_FIXED x n, vals => arrayNewFixed c x n.toNat vals
  | .ARRAY_NEW_DATA x y, vals => arrayNewData c x y vals
  | .ARRAY_NEW_ELEM x y, vals => arrayNewElem c x y vals
  | .ARRAY_GET sx? x, vals => arrayGet c sx? x vals
  | .ARRAY_SET x, vals => arraySet c x vals
  | .ARRAY_LEN, vals => arrayLen c vals
  | .ARRAY_FILL x, vals => match fillFields c x vals with
    | some (a, i, f, n, vs) => writeFields c (a, i, Array.replicate n f, vs)
    | none => fillFieldsOne c x vals
  | .ARRAY_COPY x_1 x_2, vals => match copyFields c x_1 x_2 vals with
    | some all => writeFields c all
    | none => copyFieldsOne c x_1 x_2 vals
  | .ARRAY_INIT_DATA x y, vals => match initData c x y vals with
    | some all => writeFields c all
    | none => initDataOne c x y vals
  | .ARRAY_INIT_ELEM x y, vals => match initElem c x y vals with
    | some all => writeFields c all
    | none => initElemOne c x y vals
  | _, _ => none

end Wasm.Machine
