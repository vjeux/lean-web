import Shaders.Glsl.Check

/-!
# The rules of the language: declarations and statements

What GLSL ES 3.00 asks of declarations (§4.1 to §4.8), functions (§6.1) and statements (§6.2 to §6.4). The units are those of GLSL ES 3.00.
-/

namespace Shaders.Glsl

/-! ## Qualifiers -/

/-- The qualifiers of a declaration by what they are for. Their order is that of the grammar [4.7/1 to 4; 4.6.1/8], and each is there once. -/
structure Qualified where
  layout : Option (List (String × Option Nat)) := none
  isInvariant : Bool := false
  /-- `smooth` or `flat`. -/
  interpolation : Option Bool := none
  storage : Option Qualifier := none
deriving Inhabited

/-- [4.3.9/3; 4.6.1/6, 7] -/
def qualified (place : Nat) (all : List Qualifier) : Check Qualified := all.foldlM (init := {}) fun q one => match one with
  | .layout ids => if q.layout.isSome then fail place "two layouts" else return { q with layout := some ids }
  | .invariant => return { q with isInvariant := true }
  | .smooth => if q.interpolation.isSome then fail place "two interpolation qualifiers" else return { q with interpolation := some false }
  | .flat => if q.interpolation.isSome then fail place "two interpolation qualifiers" else return { q with interpolation := some true }
  -- One storage qualifier at most [4.3/1].
  | other => if q.storage.isSome then fail place "two storage qualifiers" else return { q with storage := some other }

/-- A layout for uniform blocks [4.3.8.3/4]: each identifier in turn goes over what was there before [4.3.8.3/10, 17, 19, 22, 28, 35, 37, 39]. For a member only the order of matrices [4.3.8.3/31, 32];
in all browsers a location does nothing there (`DIFFERENCES.md`). [4.3.8/14 to 16; 4.3.8.3/40, 42, 43, 45 to 48] -/
def blockLayout (place : Nat) (isMember : Bool) (before : BlockLayout) (ids : List (String × Option Nat)) : Check BlockLayout := ids.foldlM (init := before) fun l (name, value) => do
  if isMember ∧ name = "location" ∧ value.isSome then return l
  if value.isSome then fail place s!"{name} has no number behind it"
  match name, isMember with
  | "row_major", _ => return { l with isRowMajor := true }
  | "column_major", _ => return { l with isRowMajor := false }
  | "shared", false => return { l with packing := .shared }
  | "packed", false => return { l with packing := .packed }
  | "std140", false => return { l with packing := .std140 }
  -- Capital letters count [4.3.8/17; 10.3/49].
  | name, _ => fail place s!"{name} is no layout here"

/-- The location of an input of a vertex shader or an output of a fragment shader: `location = n`, once [4.3.8.1/2 to 5; 4.3.8.2/6 to 9]. For an input all browsers take several, of which the last one
counts (`DIFFERENCES.md`). -/
def locationOf (place : Nat) (isInput : Bool) (ids : List (String × Option Nat)) : Check Nat := do
  let all ← ids.mapM fun
    | ("location", some n) => pure n
    | (name, _) => fail place s!"{name} is no layout here"
  match all.getLast? with
  | some n => if all.length > 1 ∧ !isInput then fail place "two locations" else return n
  | none => fail place "the layout has no location"

/-! ## Variables of the outermost scope -/

/-- Whether any type in another one is as `is` says. -/
private def has (s : Env) (t : Ty) (is : Ty → Bool) : Bool := (s.structures.all t).any is

/-- What a shader takes from the stage before it or gives to the one behind it: no truth values and nothing opaque [4.3.4/12 to 14, 28 to 30; 4.3.6/10 to 12, 21 to 23; 10.3/38], and by the stage and the direction
no more of arrays and structures than the text has. -/
def checkLinked (place : Nat) (t : Ty) (isInput : Bool) (isFlat : Bool) : Check Unit := do
  let s ← get
  if has s t Ty.isBoolean then fail place "a truth value does not go through the pipeline"
  if has s t Ty.isOpaque then fail place "a sampler does not go through the pipeline"
  match s.stage, isInput with
  -- [4.3.4/15, 16; 10.3/39]. Of a structure without a name for a variable no browser asks it (docs/open-points.md).
  | .vertex, true => if t.isArray ∨ t.isStruct then fail place "an attribute is no array and no structure"
  -- [4.3.6/24, 25; 10.3/48]
  | .fragment, false =>
    let of := match t with | .array of _ => of | t => t
    if (match of with | .mat .. | .struct .. => true | _ => false) then fail place "an output is no matrix and no structure"
  -- Between the stages no array of structures, and no array or structure in a structure [4.3.4/31 to 34; 4.3.6/13 to 16].
  | _, _ =>
    let fields (n : Nat) : List Field := ((s.structures[n]?).map (·.2)).getD []
    let inner : List Ty := match t with
      | .array of _ => if of.isStruct then [t] else []
      | .struct n _ => ((fields n).map (·.type)).filter fun t => t.isArray || t.isStruct
      | _ => []
    if !inner.isEmpty then fail place "this type does not go from one stage to the next"
    -- Integers only without interpolation [4.3.4/35; 4.3.6/16; 10.3/45, 46].
    if has s t Ty.isIntegral ∧ !isFlat then fail place "an integer is flat"

/-- What a declaration outside of all functions makes of a name, by its qualifiers [4.3/2 to 24]. Without a name the same errors of qualifiers are found as with one [4.8/1, 4, 5]. Which others, the text
doesn't say: in all browsers not that of a sampler, of a structure at the ends of the pipeline, of a location beyond the last one and of a constant without a value (docs/open-points.md). [4.1.7/8;
4.1.7.1/4; 4.3.2/1, 4, 9; 4.3.4/1, 3, 9, 27; 4.3.5/6; 4.3.6/1, 3, 9, 19; 4.3.8/5, 6] -/
def globalOf (place : Nat) (q : Qualified) (name : String) (t : Ty) (p : Option Precision) (initializer : Option Typed) : Check GlobalVariable := do
  let s ← get
  let es300 : Bool := s.version = .es300
  let storage ← match q.storage with
    | none => pure Storage.plain
    | some .const => pure .const
    | some .uniform => pure .uniform
    | some .in | some .centroidIn => pure .input
    | some .out | some .centroidOut => pure .output
    -- `inout` is for parameters [4.3.6/7].
    | some _ => fail place "this qualifier is for other declarations"
  let isCentroid : Bool := q.storage = some .centroidIn ∨ q.storage = some .centroidOut
  let isBetween : Bool := storage = .input ∧ s.stage = .fragment ∨ storage = .output ∧ s.stage = .vertex
  -- Interpolation is for what goes from the vertices to the fragments [4.3/10, 14, 15; 4.3.4/10; 4.3.6/20].
  if (q.interpolation.isSome ∨ isCentroid) ∧ !isBetween then fail place "nothing is interpolated here"
  -- [4.6.1/9; 10.3/28; 12.23/12, 20, 24, 26]
  if q.isInvariant ∧ storage ≠ .output then fail place "only an output is invariant"
  -- Opaque types are for uniforms and parameters [4.1.7/3; 4.1.8/31, 32].
  let isOpen : Bool := name.isEmpty ∧ (s.hasOpaque t ∨ t.isStruct ∧ !isBetween)
  if storage ≠ .uniform ∧ storage ≠ .input ∧ storage ≠ .output ∧ s.hasOpaque t ∧ !isOpen then fail place "a sampler is a uniform"
  if storage = .input ∧ !isOpen then checkLinked place t true (q.interpolation = some true)
  if storage = .output ∧ !isOpen then checkLinked place t false (q.interpolation = some true)
  let location ← match q.layout with
    | none => pure none
    | some ids =>
      -- [4.3.8/7; 4.3.8.1/1, 13; 4.3.8.2/1, 2, 5; 4.3.8.3/1; 10.3/50]
      if storage = .input ∧ s.stage = .vertex ∨ storage = .output ∧ s.stage = .fragment then pure (some (← locationOf place (storage = .input) ids))
      else fail place "no layout is for this"
  -- A location that no attribute has is refused here, as in all browsers; by the text the program is not linked [4.3.4/21].
  let hasName : Bool := !name.isEmpty
  if hasName ∧ storage = .input ∧ s.stage = .vertex ∧ location.any (fun n => (s.limits.lookup "gl_MaxVertexAttribs").getD 16 ≤ n) then fail place "there are fewer locations"
  -- The locations of the outputs are below the number of draw buffers [4.3.8.2/4, 26, 27; 10.4/4].
  if hasName ∧ storage = .output ∧ s.stage = .fragment then
    let count := match t with | .array _ n => n | _ => 1
    if (location.getD 0 + count : Nat) > ((s.limits.lookup "gl_MaxDrawBuffers").getD 4).toNat then fail place "there are fewer draw buffers"
  -- Only what is no interface has an initializer [4.3/22; 10.3/40 to 42], and it is a constant expression [4.3/23; 4.3.2/10; 10.3/11].
  if initializer.isSome ∧ storage ≠ .plain ∧ storage ≠ .const then fail place "this has no initializer"
  let isKnown (e : Typed) : Bool := e.value?.isSome || e.isMixed && match e.term with | .constant .. => true | _ => false
  if es300 ∧ !initializer.all isKnown then fail place "the initializer of a global variable is constant"
  -- Of a constant it's a constant expression in all browsers too, and so no sequence [12.43/7].
  if storage = .const ∧ initializer.any (·.value?.isNone) then fail place "the initializer of a constant is constant"
  -- [4.3.2/5; 10.3/25]
  if storage = .const ∧ initializer.isNone ∧ hasName then fail place "a constant has an initializer"
  return { name, storage, type := t, precision := p, interpolation := { isFlat := q.interpolation = some true, isCentroid }, location, isInvariant := q.isInvariant, initializer := initializer.map (·.term), place }

/-- Whether a name can be written to: no constants [4.3.2/2], no inputs [4.3.4/5; 2.2/3] and no uniforms [4.3.5/2]. [4.3.6/4] -/
def Storage.isWritable : Storage → Bool
  | .plain | .output => true
  | _ => false

/-! ## Declarations -/

/-- The type of a name with its brackets and its initializer: without a size it is that of the initializer [4.1.9/23 to 26; 12.22/13], and otherwise there has to be one [4.1.9/31; 10.3/14; 12.22/8, 14]. -/
def variableType (place : Nat) (t : Ty) (array : Option (Option Expr)) (initializer : Option Typed) : Check Ty := do
  let t ← arrayOf mostNested place t array
  -- [4.1.1/3]
  if t = .void then fail place "a variable is void"
  let given : Option Ty := initializer.map (·.type)
  match t, given with
  | .array of 0, some (.array other n) => if of = other then return .array of n else fail place "the initializer has another type"
  | .array _ 0, _ => fail place "an array has no size"
  -- [GLSL ES 3.00: 4/9, 10; 4.1.2/7]
  | t, some u => if t = u then return t else fail place "the initializer has another type"
  | t, none => return t

/-- The parameters of a function [6.1/9, 24 to 27; 6.1.1/20 to 32]. [4.1.7/7] -/
def parameterOf (p : ParameterExpr) : Check (Option String × Parameter) := do
  let (t, precision) ← typeOf mostNested true p.type
  -- The grammar has it, and it is an error all the same [12.10/6].
  if let .struct .. := p.type.base then fail p.place "a structure is declared among parameters"
  let t ← arrayOf mostNested p.place t p.array
  -- [4.1.9/6; 6.1/12]
  if t matches .array _ 0 then fail p.place "an array has no size"
  let isConst := p.qualifiers.contains .const
  let others := p.qualifiers.filter (· ≠ .const)
  let passing ← match others with
    | [] | [.in] => pure Passing.in
    | [.out] => pure .out
    | [.inout] => pure .inout
    | _ => fail p.place "this qualifier is not for a parameter"
  -- [6.1.1/30]
  if isConst ∧ passing ≠ .in then fail p.place "a constant is not written to"
  -- [4.1.7/5, 6]. By the text that goes for structures with a sampler in them too [4.1.8/31, 32], and no browser refuses these here (`DIFFERENCES.md`).
  if passing ≠ .in ∧ t.isSampler then fail p.place "a sampler is not written to"
  if t = .void then fail p.place "a parameter is void"
  return (p.name, { passing, isConst, type := t, precision })

/-- Declare a function, or find the one that is there [4.2.3/2, 6, 7, 13; 6.1/17, 28 to 30, 36, 37; 10.3/18, 33, 34; 12.5/29, 30; 12.6/19, 20]. [4.2.3/18, 20, 23; 4.5.3/28; 6.1/11, 14, 15, 33] -/
def functionOf (f : FunctionExpr) (isDefinition : Bool) : Check (Function × List (Option String)) := do
  -- Only a precision is in front of its type [6.1/24; 6.1.1/19; 4.3/19].
  if !f.qualifiers.isEmpty then fail f.place "a function has no qualifiers"
  let (returns, precision) ← typeOf mostNested true f.returns
  if returns matches .array _ 0 then fail f.place "an array has no size"
  if (← get).hasOpaque returns then fail f.place "a function gives no sampler"
  -- `(void)` is the same as `()` [6.1/27; 4.1.1/3].
  let written := match f.parameters with
    | [{ qualifiers := [], type := .mk none (.keyword .VOID) none _, name := none, array := none, .. }] => []
    | all => all
  let all : List (Option String × Parameter) ← written.mapM parameterOf
  let parameters : List Parameter := all.map (·.2)
  let signature : Signature := (f.name, parameters.map (·.type))
  let s ← get
  -- `main` has no parameters and gives nothing [6.1/38 to 41, 44; 10.3/24; 12.8/2].
  if f.name = "main" ∧ (!parameters.isEmpty ∨ returns ≠ .void) then fail f.place "main has no parameters and returns nothing"
  let inner := s.scopes.headD {}
  match inner.names.lookup f.name with
  | some .function => pure ()
  | _ => declare f.place f.name .function
  let s ← get
  let new : Function := { signature, parameters, returns, precision, isDefined := isDefinition }
  let found : Option Function := s.functions.find? (·.signature = signature)
  match found with
  | none => set { s with functions := new :: s.functions }
  | some old =>
    -- The same once more: what it returns and all qualifiers are the same too, and only one has a body. That precisions can differ is as in all browsers, and by the text they can't (`DIFFERENCES.md`).
    let isOther : Bool := old.returns ≠ returns || (old.parameters.map fun p => (p.passing, p.isConst)) ≠ parameters.map fun p => (p.passing, p.isConst)
    if isOther then fail f.place s!"{f.name} is declared otherwise already"
    if old.isDefined ∧ isDefinition then fail f.place s!"{f.name} has two definitions"
    let all : List Function := s.functions.map fun (g : Function) => if g.signature = signature then { new with isDefined := old.isDefined || isDefinition } else g
    set { s with functions := all }
  return (new, all.map (·.1))

/-- The names of the types that `precision` can be for [4.5.4/2, 4, 5]. -/
private def isForPrecision : Ty → Bool
  | .scalar .float | .scalar .int | .sampler .. => true
  | _ => false

/-- A new number for a variable of a function. -/
def fresh : Check Nat := modifyGet fun s => (s.next, { s with next := s.next + 1 })

/-- A variable that a function declares [4.3/16; 10.3/35 to 37]. Its name can be seen behind its initializer [4.2.2/20; 12.27/15; 12.27/14]. [4.2.2/22, 26] -/
def localOf (q : Qualified) (t : Ty) (p : Option Precision) (d : Declared) : Check Command := do
  if q.layout.isSome ∨ q.isInvariant ∨ q.interpolation.isSome then fail d.place "this qualifier is for the outermost scope"
  let isConst ← match q.storage with
    | none => pure false
    | some .const => pure true
    | some _ => fail d.place "this qualifier is for the outermost scope"
  let value ← d.initializer.mapM (expr mostNested)
  let t ← variableType d.place t d.array value
  if (← get).hasOpaque t then fail d.place "a sampler is a uniform"
  let n ← fresh
  match isConst, value with
  | true, none => fail d.place "a constant has an initializer"
  | true, some e => match e.value? with
    | some v =>
      let v := storedValue p t v
      if let some e := d.initializer then noteConstant (.local n) p e
      declare d.place d.name (.variable (.local n) t p false (some v) false)
      return .block []
    | none => fail d.place "the initializer of a constant is constant"
  | false, value => do
    let value := value.map fun e => (e.toward p).term
    declare d.place d.name (.variable (.local n) t p true none false)
    return .declare n t p value

/-- What a declaration does, in a function and outside of any. [4.1.8/17; 4.3.7/20, 22, 23, 42 to 44, 55; 4.3.8.3/15, 16; 4.5.4/3] -/
def declaration (d : Declaration) : Check (List Command) := do
  let isOutermost := (← get).isOutermost
  match d with
  | .prototype f =>
    -- [4.2.4/3, 4; 12.7/5]
    if !isOutermost then fail f.place "a function is declared in another one"
    let _ ← functionOf f false
    return []
  | .precision p t place =>
    let (type, _) ← typeOf mostNested false t
    if !isForPrecision type ∨ t.precision.isSome ∨ t.array.isSome then fail place "precision is for float, int and samplers"
    modify fun s => { s with scopes := match s.scopes with
      | inner :: outer => { inner with precisions := (type, p) :: inner.precisions } :: outer
      | [] => [] }
    return []
  | .invariant names place =>
    if !isOutermost then fail place "invariant is for the outermost scope"
    -- By the text several names can be there [4.6.1/12], and the output is not used before [4.6.1/13]. All browsers want one name, and take it behind a use (`DIFFERENCES.md`).
    if names.length > 1 then fail place "invariant has one name"
    for (name, place) in names do
      let s ← get
      -- Of an output that is declared already [4.6.1/2, 5, 9 to 11].
      let some v := s.variables.find? (·.name = name) | fail place s!"{name} is not declared"
      if v.storage ≠ .output then fail place "only an output is invariant"
      let all : List GlobalVariable := s.variables.map fun (v : GlobalVariable) => if v.name = name then { v with isInvariant := true } else v
      set { s with variables := all }
    return []
  | .qualifiers all place =>
    let q ← qualified place all
    if !isOutermost then fail place "this is for the outermost scope"
    -- The layout of the blocks that follow [4.3.8/3, 4; 4.3.8.3/8 to 14].
    if q.storage ≠ some .uniform ∨ q.isInvariant ∨ q.interpolation.isSome then fail place "only uniform blocks have a default layout"
    let l ← blockLayout place false (← get).layout (q.layout.getD [])
    modify fun s => { s with layout := l }
    return []
  | .variables qualifiers type names place =>
    let q ← qualified place qualifiers
    -- Without a name there can be an array of `void` in all browsers, as there can be `void` itself (`DIFFERENCES.md`).
    let type ← match names, type with
      | [], .mk precision (.keyword .VOID) (some (some size)) at_ => do let _ ← sizeOf mostNested at_ size; pure (.mk precision (.keyword .VOID) none at_)
      | _, type => pure type
    let (t, p) ← typeOf mostNested true type
    if names.isEmpty then
      if t matches .array _ 0 then fail place "an array has no size"
      -- Without a name the qualifiers are checked as with one [4.8/1, 4, 5]. A structure needs no more.
      if !(type.base matches .struct .. ∧ qualifiers.isEmpty) then
        if isOutermost then let _ ← globalOf place q "" t p none
        else if q.storage.isSome ∧ q.storage ≠ some .const then fail place "this qualifier is for the outermost scope"
      return []
    if isOutermost then
      for d in names do
        let value ← d.initializer.mapM (expr mostNested)
        let t ← variableType d.place t d.array value
        let v ← globalOf d.place q d.name t p (value.map (·.toward p))
        -- A constant is a value from here on [4.3.3/3].
        let known := if v.storage = .const then (value.bind Typed.value?).map (storedValue p t) else none
        if let (true, some e) := (known.isSome, d.initializer) then noteConstant (.global d.name) p e
        let isOutputArray : Bool := v.storage = .output ∧ (← get).stage = .fragment ∧ t.isArray
        declare d.place d.name (.variable (.global d.name) t p v.storage.isWritable known isOutputArray)
        modify fun s => { s with variables := s.variables ++ [v] }
      return []
    else names.mapM (localOf q t p)
  | .block qualifiers name members own array place =>
    if !isOutermost then fail place "a block is for the outermost scope"
    let q ← qualified place qualifiers
    -- [4.3.7/4, 5]
    if q.storage ≠ some .uniform ∨ q.isInvariant ∨ q.interpolation.isSome then fail place "only uniforms have blocks"
    let layout ← blockLayout place false (← get).layout (q.layout.getD [])
    let fields ← membersOf mostNested members
    let all ← fields.mapM fun (f, qualifiers) => do
      -- `uniform` may be there again [4.3.7/24 to 26], and a layout [4.3.7/14; 4.3.8.3/7, 18].
      let q ← qualified place qualifiers
      if q.isInvariant ∨ q.interpolation.isSome ∨ q.storage.any (· ≠ .uniform) then fail place s!"{f.name} is no uniform"
      -- [4.3.7/21]
      if (← get).hasOpaque f.type then fail place "a sampler is in no block"
      let l ← blockLayout place true layout (q.layout.getD [])
      return (f, l.isRowMajor)
    let count ← array.mapM (sizeOf mostNested place)
    -- The name of a block is there once [4.3.7/33, 34; 1.1.2/1].
    declare place name .block
    match own with
    | some own => declare place own (.instance_ name count)
    | none =>
      -- The names of its members are of the outermost scope [4.3.7/38].
      for (f, _) in all do declare place f.name (.variable (.member name f.name) f.type f.precision false none false)
    modify fun s => { s with blocks := s.blocks ++ [{ name, members := all, layout, instance_ := own, count, place }] }
    return []

/-! ## Statements (§6) -/

/-- Where a statement is: in how many loops and switches, and whether labels can be there [6.2/21, 24; 6.4/6, 10]. -/
structure Around where
  isInLoop : Bool := false
  isInSwitch : Bool := false
  /-- Of a statement right inside of a `switch`: the type of its selector. -/
  selector : Option Ty := none
  returns : Ty

/-- A value that a condition is. -/
private def conditionOf (place : Nat) (e : Typed) : Check Term := do
  -- [4.1.2/8; 6.2/11, 12; 6.3/20]
  if e.type ≠ .scalar .bool then fail place "a condition is a truth value"
  return e.term

mutual
/-- [4.2.2/11; 6.1/5 to 8, 20, 22; 6.2/13; 6.3/23] -/
def statement (around : Around) : (fuel : Nat) → Stmt → Check (List Command)
  | 0, _ => fail 0 "limit: nesting"
  | fuel + 1, s => match s with
    | .declare d => declaration d
    | .expression none _ => return []
    | .expression (some e) _ => do return [.expression (← expr mostNested e).term]
    -- [4.2.2/4]
    | .block isScope body _ =>
      let all := statements { around with selector := none } fuel body
      do return [.block (← if isScope then inScope all else all)]
    -- Each of the two statements has a scope of its own [4.2.2/14 to 19].
    | .if c yes no place => do
      let c ← conditionOf place (← expr mostNested c)
      let around := { around with selector := none }
      let yes ← inScope (statement around fuel yes)
      let no ← no.mapM fun no => inScope (statement around fuel no)
      return [.if c yes (no.getD [])]
    | .switch e body place => do
      let e ← expr mostNested e
      -- [6.2/14, 23; 10.3/47]
      if !e.type.isScalarIntegral then fail place "a switch is for integers"
      let body' ← inScope (statements { around with isInSwitch := true, selector := some e.type } fuel body)
      let values := body'.filterMap fun | .case v => some v | _ => none
      -- No statement before the first label [6.2/21], and one behind the last one [6.2/20]. A declaration is a statement too.
      match body with
      | [] => pure ()
      | first :: _ =>
        if !(first matches .case ..) then fail place "a statement stands before the first label"
        if (body.getLast?.any fun | .case .. => true | _ => false) then fail place "nothing stands behind the last label"
      -- [6.2/18]
      if values.eraseDups.length ≠ values.length then fail place "a label is there twice"
      return [.switch e.term body']
    | .case value place => do
      -- Only right inside of a switch [6.2/24].
      let some t := around.selector | fail place "a label outside of a switch"
      match value with
      | none => return [.case none]
      | some e =>
        let e ← expr mostNested e
        -- A constant expression [6.2/6, 15] of the same type as the selector [6.2/22].
        match e.integer? with
        | some n => if e.type ≠ t then fail place "a label has another type than the switch" else return [.case (some n)]
        | none => fail place "a label is a constant integer"
    -- The names of the head and those of the body are in one scope [4.2.2/3, 10; 6.3/11, 15 to 17, 22].
    | .while c body _ => inScope do
      let c ← condition c
      let body ← statement { around with isInLoop := true, isInSwitch := false, selector := none } fuel body
      return [.loop false c none body]
    -- The body of `do` has a scope of its own, where the condition is not [4.2.2/12, 13].
    | .doWhile body c place => do
      let body ← inScope (statement { around with isInLoop := true, isInSwitch := false, selector := none } fuel body)
      let c ← conditionOf place (← expr mostNested c)
      return [.loop true ([], c) none body]
    | .for first c after body _ => inScope do
      let first ← statement { around with selector := none } fuel first
      let c ← match c with
        | some c => condition c
        | none => pure ([], .constant (.scalar .bool) (.scalar .bool (.ofBool true)))
      let after ← after.mapM fun e => do return (← expr mostNested e).term
      let body ← statement { around with isInLoop := true, isInSwitch := false, selector := none } fuel body
      return first ++ [.loop false c after body]
    | .continue place => if around.isInLoop then return [.continue] else fail place "continue is for loops"
    | .break place => if around.isInLoop ∨ around.isInSwitch then return [.break] else fail place "break is for loops and switches"
    -- [6.4/4, 13; 10.3/30; 12.34/1]
    | .discard place => do if (← get).stage = .fragment then return [.discard] else fail place "discard is for fragment shaders"
    | .return none place => if around.returns = .void then return [.return none] else fail place "a value has to be returned"
    | .return (some e) place => do
      -- Not even what is void from a function that is [6.1/21, 23; 10.3/31].
      if around.returns = .void then fail place "nothing is returned here"
      let e ← expr mostNested e
      if e.type ≠ around.returns then fail place "what is returned has another type"
      modify fun s => { s with hasReturned := true }
      let s ← get
      let p := (s.functions.find? fun f => some f.signature = s.current).bind (·.precision)
      return [.return (some (e.toward p).term)]

def statements (around : Around) : (fuel : Nat) → List Stmt → Check (List Command)
  | 0, _ => fail 0 "limit: nesting"
  | _, [] => return []
  | fuel + 1, s :: rest => do return (← statement around fuel s) ++ (← statements around fuel rest)

/-- The condition of a loop, which can declare a variable [6.3/21]. -/
def condition (c : ConditionExpr) : Check (List Command × Term) := match c with
  | .expression e => do return ([], ← conditionOf (placeOf e) (← expr mostNested e))
  | .variable qualifiers type name initializer place => do
    let q ← qualified place qualifiers
    let (t, p) ← typeOf mostNested true type
    if t ≠ .scalar .bool then fail place "a condition is a truth value"
    let command ← localOf q t p { name, initializer := some initializer, place }
    return ([command], ← conditionOf place (← expr mostNested (.name name place)))
where
  placeOf : Expr → Nat
    | .name _ n | .int _ _ n | .float _ _ n | .bool _ n | .index _ _ n | .field _ _ n | .method _ _ _ n | .call _ _ n | .construct _ _ n | .unary _ _ n | .binary _ _ _ n | .assign _ _ _ n | .choose _ _ _ n
    | .comma _ _ n => n
end

end Shaders.Glsl
