import Wasm.Machine.Memories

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
def withFields (c : Config) (a i : Nat) (part : Array FieldVal) : Config :=
  c.mapArrays (·.modify a fun ⟨type, fields⟩ => ⟨type, (part.foldl (init := (fields, i)) fun (fs, i) f => (fs.set! i f, i + 1)).1⟩)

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

/-- `n` fields of this type that the bytes from `j` on are. -/
def fieldsAt (bytes : ByteArray) (j n : Nat) (zt : StorageType) (size : Nat) : Option (Array FieldVal) :=
  n.foldM (init := Array.emptyWithCapacity n) fun k _ fs => (fieldAt bytes (j + k * size) zt).map fs.push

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
  | .STRUCT_NEW x, vs => do
    let fts ← c.fields? x
    let fields ← (fts.zip (vs.take fts.length).reverse).mapM fun (.mk _ zt, v) => Spec.packfield_ zt v
    if fields.length = fts.length then c.newStruct x fields.toArray (vs.drop fts.length) else none
  | .STRUCT_NEW_DEFAULT x, vs => do c.newStruct x (← (← c.fields? x).mapM fun (.mk _ zt) => defaultField zt).toArray vs
  | .STRUCT_GET _ _ _, .REF_NULL_ADDR :: _ => c.trap .nullStructure
  | .STRUCT_GET sx? x i, .REF_STRUCT_ADDR a :: vs => do
    let .mk _ zt ← (← c.fields? x)[i.toNat]?
    some (.step (c.put ((← Spec.unpackfield_ zt sx? (← (← c.store.structs[a]?).fields[i.toNat]?)) :: vs)))
  | .STRUCT_SET _ _, _ :: .REF_NULL_ADDR :: _ => c.trap .nullStructure
  | .STRUCT_SET x i, v :: .REF_STRUCT_ADDR a :: vs => do
    let .mk _ zt ← (← c.fields? x)[i.toNat]?
    let f ← Spec.packfield_ zt v
    if i.toNat < (← c.store.structs[a]?.map (·.fields.size)) then some (.step ((c.put vs).mapStructs (·.modify a fun ⟨type, fields⟩ => ⟨type, fields.set! i.toNat f⟩))) else none
  | .ARRAY_NEW x, .CONST .I32 n :: v :: vs => do c.newArray x (Array.replicate n.toNat (← Spec.packfield_ (← c.element? x) v)) vs
  | .ARRAY_NEW_DEFAULT x, .CONST .I32 n :: vs => do c.newArray x (Array.replicate n.toNat (← defaultField (← c.element? x))) vs
  | .ARRAY_NEW_FIXED x n, vs => do
    let zt ← c.element? x
    let fields ← (vs.take n.toNat).reverse.mapM (Spec.packfield_ zt)
    if fields.length = n.toNat then c.newArray x fields.toArray (vs.drop n.toNat) else none
  | .ARRAY_NEW_DATA x y, .CONST .I32 n :: .CONST .I32 j :: vs => do
    let data ← c.store.datas[← home.datas[y.toNat]?]?
    let zt ← c.element? x
    let size := (← Spec.zsize zt) / 8
    if j.toNat + n.toNat * size > data.size then c.trap .dataBounds else c.newArray x (← fieldsAt data j.toNat n.toNat zt size) vs
  | .ARRAY_NEW_ELEM x y, .CONST .I32 n :: .CONST .I32 j :: vs => do
    let elem := (← c.store.elems[← home.elems[y.toNat]?]?).refs
    if j.toNat + n.toNat > elem.size then c.trap .elemBounds else if isPacked (← c.element? x) then none else c.newArray x ((elem.extract j.toNat (j.toNat + n.toNat)).map Ref.toFieldVal) vs
  | .ARRAY_GET _ _, _ :: .REF_NULL_ADDR :: _ => c.trap .nullArray
  | .ARRAY_GET sx? x, .CONST .I32 i :: .REF_ARRAY_ADDR a :: vs => do
    match (← c.store.arrays[a]?).fields[i.toNat]? with
    | some f => some (.step (c.put ((← Spec.unpackfield_ (← c.element? x) sx? f) :: vs)))
    | none => c.trap .arrayBounds
  | .ARRAY_SET _, _ :: _ :: .REF_NULL_ADDR :: _ => c.trap .nullArray
  | .ARRAY_SET x, v :: .CONST .I32 i :: .REF_ARRAY_ADDR a :: vs => do
    let f ← Spec.packfield_ (← c.element? x) v
    if i.toNat < (← c.arrayLength a) then some (.step ((c.put vs).withFields a i.toNat #[f])) else c.trap .arrayBounds
  | .ARRAY_LEN, .REF_NULL_ADDR :: _ => c.trap .nullArray
  | .ARRAY_LEN, .REF_ARRAY_ADDR a :: vs => do some (.step (c.put (i32 (← c.arrayLength a) :: vs)))
  | .ARRAY_FILL _, _ :: _ :: _ :: .REF_NULL_ADDR :: _ => c.trap .nullArray
  | .ARRAY_FILL x, .CONST .I32 n :: v :: .CONST .I32 i :: .REF_ARRAY_ADDR a :: vs => do
    let f ← Spec.packfield_ (← c.element? x) v
    if i.toNat + n.toNat > (← c.arrayLength a) then c.trap .arrayBounds else some (.step ((c.put vs).withFields a i.toNat (Array.replicate n.toNat f)))
  | .ARRAY_COPY _ _, _ :: _ :: .REF_NULL_ADDR :: _ => c.trap .nullArray
  | .ARRAY_COPY _ _, _ :: _ :: _ :: _ :: .REF_NULL_ADDR :: _ => c.trap .nullArray
  | .ARRAY_COPY x_1 x_2, .CONST .I32 n :: .CONST .I32 i_2 :: .REF_ARRAY_ADDR a_2 :: .CONST .I32 i_1 :: .REF_ARRAY_ADDR a_1 :: vs => do
    if i_1.toNat + n.toNat > (← c.arrayLength a_1) ∨ i_2.toNat + n.toNat > (← c.arrayLength a_2) then c.trap .arrayBounds
    else do
      let part := (← c.store.arrays[a_2]?).fields.extract i_2.toNat (i_2.toNat + n.toNat)
      let zt_1 ← c.element? x_1
      let zt_2 ← c.element? x_2
      -- The fields are what both types have, so that getting one and setting it changes nothing of it.
      if part.all fun f => hasKind zt_1 f && hasKind zt_2 f then some (.step ((c.put vs).withFields a_1 i_1.toNat part)) else none
  | .ARRAY_INIT_DATA _ _, _ :: _ :: _ :: .REF_NULL_ADDR :: _ => c.trap .nullArray
  | .ARRAY_INIT_DATA x y, .CONST .I32 n :: .CONST .I32 j :: .CONST .I32 i :: .REF_ARRAY_ADDR a :: vs => do
    let data ← c.store.datas[← home.datas[y.toNat]?]?
    let zt ← c.element? x
    let size := (← Spec.zsize zt) / 8
    if i.toNat + n.toNat > (← c.arrayLength a) then c.trap .arrayBounds
    else if j.toNat + n.toNat * size > data.size then c.trap .dataBounds
    else some (.step ((c.put vs).withFields a i.toNat (← fieldsAt data j.toNat n.toNat zt size)))
  | .ARRAY_INIT_ELEM _ _, _ :: _ :: _ :: .REF_NULL_ADDR :: _ => c.trap .nullArray
  | .ARRAY_INIT_ELEM x y, .CONST .I32 n :: .CONST .I32 j :: .CONST .I32 i :: .REF_ARRAY_ADDR a :: vs => do
    let elem := (← c.store.elems[← home.elems[y.toNat]?]?).refs
    if i.toNat + n.toNat > (← c.arrayLength a) then c.trap .arrayBounds
    else if j.toNat + n.toNat > elem.size then c.trap .elemBounds
    else if isPacked (← c.element? x) then none
    else some (.step ((c.put vs).withFields a i.toNat ((elem.extract j.toNat (j.toNat + n.toNat)).map Ref.toFieldVal)))
  | _, _ => none

end Wasm.Machine
