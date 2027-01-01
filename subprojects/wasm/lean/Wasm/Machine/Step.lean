import Wasm.Machine.Heap

/-!
# A step of the machine

One step does the next instruction of the innermost block of the innermost function. A branch leaves the blocks up to its label, a return the function, and an exception goes out block by block until a handler has a
clause for it. A tail call takes the place of its frame, so a run of them needs no more room than one (spec 016 FR11, FR14).
-/

namespace Wasm.Machine

/-- The types of a block, as numbers of parameters and results. -/
def blockShape (home : Instance) : BlockType → Option (Nat × Nat)
  | .RESULT t? => some (0, if t?.isSome then 1 else 0)
  | .IDX x => match home.shapes[x.toNat]? with
    | some (.FUNC t_1s t_2s) => some (t_1s.length, t_2s.length)
    | _ => none

/-- Into a block whose label takes `arity` values, with `params` values of the stack in it. -/
def enter (c : Config) (params arity : Nat) (again body : List Instr) (handler : Handler := .none) : Option Next := do
  let f := c.frame
  let (taken, below) ← split params f.vals
  some (.step { c with frame := { f with blocks := ⟨arity, again, below, f.code, handler⟩ :: f.blocks, vals := taken, code := body } })

/-- Back to the function that called this one, with these values on its stack. The outermost one has nowhere to go back to. -/
def leave (c : Config) (results : List Val) : Option Next :=
  match c.callers with
  | [] => none
  | f :: callers => some (.step { c with frame := { f with vals := results ++ f.vals }, callers := callers, depth := c.depth - 1 })

/-- So many values for a way out of these blocks, and what is left. All values in them go along on it, so where the innermost block has too few, those below it are taken. -/
def taking (n : Nat) (vals : List Val) (left : List Block) : Option (List Val × List Val) :=
  match split n vals with
  | some taken => some taken
  | none => split n (vals ++ left.flatMap (·.below))

/-- To the label `l`. The label behind the last one is the function itself. -/
def goTo (c : Config) (l : Nat) : Option Next := do
  let f := c.frame
  match f.blocks.drop l with
  | b :: blocks => do
    let (taken, _) ← taking b.arity f.vals (f.blocks.take l)
    some (.step { c with frame := { f with blocks := blocks, vals := taken ++ b.below, code := b.again ++ b.rest } })
  | [] => if l = f.blocks.length then do leave c (← taking f.arity f.vals f.blocks).1 else none

/-- The same, if the profile allows so many labels and values to be dropped. -/
def branch (P : Profile) (c : Config) (l : Nat) : Option Next := match P.dropping c l with
  | some (d, most) => some (.done c.store (.exhausted d most))
  | none => goTo c l

/-- A call of the function at an address, whose arguments are on the stack. `tail` is a call in the place of the function that makes it. -/
def call (P : Profile) (c : Config) (a : FuncAddr) (vals : List Val) (tail : Bool) : Option Next := do
  let f ← c.store.funcs[a]?
  let (arguments, below) ← if tail then taking f.params vals c.frame.blocks else split f.params vals
  match f.code with
  | .HOSTFUNC name =>
    if tail then match c.callers with
      | [] => none
      -- A tail call to the host is one from the caller: the function is gone.
      | g :: callers => some (.host name arguments.reverse { c with frame := g, callers := callers, depth := c.depth - 1 })
    else some (.host name arguments.reverse (c.put below))
  | .FUNC _ locals body =>
    let home ← c.store.instances[f.home]?
    let more ← locals.mapM fun l => Spec.default_ l.valtype
    let frame : Frame := { arity := f.results, locals := arguments.reverse.toArray.map some ++ more.toArray, home := home, code := body }
    if tail then if c.callers.isEmpty then none else some (.step { c with frame := frame })
    else match P.frames.filter (· < c.depth + 1) with
      | some most => some (.done c.store (.exhausted .frames most))
      | none => some (.step { c with frame := frame, callers := { c.frame with vals := below } :: c.callers, depth := c.depth + 1 })

/-- A call in the place of the function that makes it, of the function on top of these values. It is one out of a function, also of null. -/
def tailCall (P : Profile) (c : Config) : List Val → Option Next
  | .REF_NULL_ADDR :: _ => if c.callers.isEmpty then none else c.trap .nullFunction
  | .REF_FUNC_ADDR a :: vs => call P c a vs true
  | _ => none

/-- The fields of an exception that has the tag `x`. -/
def fieldsIf (tags : Array TagAddr) (e : Option Exn) (x : TagIdx) : Option (List Val) := do
  let e ← e
  let t ← tags[x.toNat]?
  if e.tag = t then some e.fields else none

/-- The clause of a handler that takes an exception: its label, and what a branch there takes along. -/
def clauseFor (tags : Array TagAddr) (a : ExnAddr) (e : Option Exn) : List Catch → Option (Nat × List Val)
  | [] => none
  | .CATCH x l :: cs => match fieldsIf tags e x with
    | some vs => some (l.toNat, vs.reverse)
    | none => clauseFor tags a e cs
  | .CATCH_REF x l :: cs => match fieldsIf tags e x with
    | some vs => some (l.toNat, .REF_EXN_ADDR a :: vs.reverse)
    | none => clauseFor tags a e cs
  | .CATCH_ALL l :: _ => some (l.toNat, [])
  | .CATCH_ALL_REF l :: _ => some (l.toNat, [.REF_EXN_ADDR a])

/-- The clause of a legacy `try` that takes an exception: the values that it begins with, and its instructions. -/
def legacyFor (tags : Array TagAddr) (e : Option Exn) : List Clause → Option (List Val × List Instr)
  | [] => none
  | .CATCH x body :: cs => match fieldsIf tags e x with
    | some vs => some (vs.reverse, body)
    | none => legacyFor tags e cs
  | .CATCH_ALL body :: _ => some ([], body)

/-- Out of the innermost block or function with an exception, or to the clause of its handler. The label of a clause of a `try_table` is one outside of the block. A clause of a legacy `try` runs inside of the
block, whose handler from then on is the exception that was caught; and `delegate` leaves so many blocks more. -/
def throwing (c : Config) (a : ExnAddr) : Option Next :=
  let f := c.frame
  match f.blocks with
  | b :: blocks => match b.handler with
    | .none | .caught _ => on blocks
    | .table cs => caughtBy cs b blocks
    | .legacy cs => match legacyFor f.home.tags c.store.exns[a]? cs with
      | some (vals, body) => some (.step { c with frame := { f with blocks := { b with handler := .caught a } :: blocks, vals := vals, code := body } })
      | none => on blocks
    | .delegate l =>
      if l.toNat = 0 then on blocks else match blocks.drop (l.toNat - 1) with
      | b' :: blocks' => match b'.handler with
        -- The clauses of a `try_table` are outside of its label.
        | .table cs => caughtBy cs b' blocks'
        | _ => on blocks'
      -- One more label is that of the function, out of which the exception goes.
      | [] => if l.toNat = blocks.length + 1 then out else none
  | [] => match c.callers with
    | [] => some (.done c.store (.exception a))
    | _ => out
where
  /-- On its way in these blocks. -/
  on (blocks : List Block) : Option Next := some (.step { c with frame := { c.frame with blocks := blocks, vals := [], code := [.REF_EXN_ADDR a, .THROW_REF] } })
  /-- At the clauses of the block `b`, which is in these. -/
  caughtBy (cs : List Catch) (b : Block) (blocks : List Block) : Option Next := match clauseFor c.frame.home.tags a c.store.exns[a]? cs with
    | some (l, vals) => goTo { c with frame := { c.frame with blocks := blocks, vals := vals ++ b.below, code := b.rest } } l
    | none => on blocks
  out : Option Next := match c.callers with
    | [] => none
    | g :: callers => some (.step { c with frame := { g with vals := [], code := [.REF_EXN_ADDR a, .THROW_REF] }, callers := callers, depth := c.depth - 1 })

/-- The address of a tag, and how many fields an exception with it has. -/
def tagShape (c : Config) (x : Idx) : Option (TagAddr × Nat) := do
  let a ← c.frame.home.tags[x.toNat]?
  match Types.expand (← c.store.tags[a]?) with
  | some (.FUNC ts []) => some (a, ts.length)
  | _ => none

/-- With one exception more. -/
def Config.withExn (c : Config) (e : Exn) : Config := { c with store := { c.store with exns := c.store.exns.push e } }

/-- What an instruction does that only computes. -/
def compute (P : Profile) (i : Instr) (c : Config) : Option Next := do
  let (out, vs) ← numeric P.choices i c.frame.vals
  match out with
  | .error why => c.trap why
  | .ok r => if r.count = 1 then do some (.step (c.put ((← r.get 0) :: vs))) else some (.ask (r.map fun v => c.put (v :: vs)))

/-- The entry of a table that is called: it has to be a function of this type. -/
def callee (c : Config) (x : Idx) (tu : TypeUse) (v : Val) : Option (Except Trap FuncAddr) := do
  let (a, _) ← c.table? x
  let i ← nat? v
  match (← c.store.tables[a]?).refs[i]? with
  | none => some (.error (.undefinedElement i))
  | some .REF_NULL_ADDR => some (.error (.uninitializedElement i))
  | some r =>
    if c.isOf r (.REF (some .NULL) tu.toHeapType) then match r with
      | .REF_FUNC_ADDR a => some (.ok a)
      | _ => none
    else some (.error .signature)

/-- Whether a null that is called is of the type of the call. -/
def nullIs (c : Config) (tu : TypeUse) : Bool := c.isOf .REF_NULL_ADDR (.REF (some .NULL) tu.toHeapType)

/-- Which function has the rules of an instruction. -/
inductive Family where
  | memory | table | heap | atomic | other

def family : Instr → Family
  | .ATOMIC_LOAD .. | .ATOMIC_STORE .. | .ATOMIC_RMW .. | .ATOMIC_CMPXCHG .. | .MEMORY_NOTIFY .. | .MEMORY_WAIT .. | .ATOMIC_FENCE => .atomic
  | .LOAD .. | .STORE .. | .VLOAD .. | .VLOAD_LANE .. | .VSTORE .. | .VSTORE_LANE .. | .MEMORY_SIZE _ | .MEMORY_GROW _ | .MEMORY_FILL _ | .MEMORY_COPY .. | .MEMORY_INIT .. | .DATA_DROP _ => .memory
  | .TABLE_GET _ | .TABLE_SET _ | .TABLE_SIZE _ | .TABLE_GROW _ | .TABLE_FILL _ | .TABLE_COPY .. | .TABLE_INIT .. | .ELEM_DROP _ => .table
  | .REF_NULL _ | .REF_FUNC _ | .REF_IS_NULL | .REF_AS_NON_NULL | .REF_EQ | .REF_TEST _ | .REF_CAST _ | .REF_I31 | .I31_GET _ | .EXTERN_CONVERT_ANY | .ANY_CONVERT_EXTERN | .STRUCT_NEW _ | .STRUCT_NEW_DEFAULT _
  | .STRUCT_GET .. | .STRUCT_SET .. | .ARRAY_NEW _ | .ARRAY_NEW_DEFAULT _ | .ARRAY_NEW_FIXED .. | .ARRAY_NEW_DATA .. | .ARRAY_NEW_ELEM .. | .ARRAY_GET .. | .ARRAY_SET _ | .ARRAY_LEN | .ARRAY_FILL _ | .ARRAY_COPY ..
  | .ARRAY_INIT_DATA .. | .ARRAY_INIT_ELEM .. => .heap
  | _ => .other

/-- What the instruction `i` does, once it is taken from the code. -/
def exec (P : Profile) (i : Instr) (c : Config) : Option Next := do
  let f := c.frame
  match i, f.vals with
  | .NOP, _ => some (.step c)
  | .UNREACHABLE, _ => c.trap .unreachable
  | .DROP, _ :: vs => some (.step (c.put vs))
  | .SELECT _, .CONST .I32 n :: v_2 :: v_1 :: vs => some (.step (c.put ((if n.toNat ≠ 0 then v_1 else v_2) :: vs)))
  | .BLOCK bt body, _ => do let (m, n) ← blockShape f.home bt; enter c m n [] body
  | .LOOP bt body, _ => do let (m, _) ← blockShape f.home bt; enter c m m [.LOOP bt body] body
  | .IF_ELSE bt first second, .CONST .I32 n :: vs => do let (m, k) ← blockShape f.home bt; enter (c.put vs) m k [] (if n.toNat ≠ 0 then first else second)
  | .TRY_TABLE bt cs body, _ => do let (m, n) ← blockShape f.home bt; enter c m n [] body (.table cs)
  | .TRY bt body cs, _ => do let (m, n) ← blockShape f.home bt; enter c m n [] body (.legacy cs)
  | .TRY_DELEGATE bt body l, _ => do let (m, n) ← blockShape f.home bt; enter c m n [] body (.delegate l)
  | .BR l, _ => branch P c l.toNat
  | .BR_IF l, .CONST .I32 n :: vs => if n.toNat ≠ 0 then branch P (c.put vs) l.toNat else some (.step (c.put vs))
  | .BR_TABLE ls l, .CONST .I32 n :: vs => branch P (c.put vs) ((ls[n.toNat]?).getD l).toNat
  | .BR_ON_NULL l, v :: vs => if v = .REF_NULL_ADDR then branch P (c.put vs) l.toNat else some (.step c)
  | .BR_ON_NON_NULL l, v :: vs => if v = .REF_NULL_ADDR then some (.step (c.put vs)) else branch P c l.toNat
  | .BR_ON_CAST l _ rt, v :: _ => do if c.isOf (← ref? v) rt then branch P c l.toNat else some (.step c)
  | .BR_ON_CAST_FAIL l _ rt, v :: _ => do if c.isOf (← ref? v) rt then some (.step c) else branch P c l.toNat
  | .RETURN, vs => do leave c (← taking f.arity vs f.blocks).1
  | .CALL x, vs => do call P c (← f.home.funcs[x.toNat]?) vs false
  | .RETURN_CALL x, vs => do call P c (← f.home.funcs[x.toNat]?) vs true
  | .CALL_REF _, .REF_NULL_ADDR :: _ => c.trap .nullFunction
  | .CALL_REF _, .REF_FUNC_ADDR a :: vs => call P c a vs false
  -- It leaves every block with all their values, so where the innermost one has none, the function is one of those below.
  | .RETURN_CALL_REF _, [] => tailCall P { c with frame := { f with blocks := [] } } (f.blocks.flatMap (·.below))
  | .RETURN_CALL_REF _, vs => tailCall P c vs
  | .CALL_INDIRECT x tu, v :: vs => do match ← callee c x tu v with
    | .ok a => call P c a vs false
    | .error why => c.trap why
  | .RETURN_CALL_INDIRECT x tu, v :: vs => do match ← callee c x tu v with
    | .ok a => call P c a vs true
    | .error (.uninitializedElement i) => if c.callers.isEmpty && nullIs c tu then none else c.trap (.uninitializedElement i)
    | .error why => c.trap why
  | .THROW x, vs => do
    let (tag, n) ← tagShape c x
    let (fields, _) ← split n vs
    throwing (c.withExn ⟨tag, fields.reverse⟩) c.store.exns.size
  | .THROW_REF, .REF_NULL_ADDR :: _ => c.trap .nullException
  | .THROW_REF, .REF_EXN_ADDR a :: _ => throwing c a
  | .RETHROW l, _ => do match (← f.blocks[l.toNat]?).handler with
    | .caught a => throwing c a
    | _ => none
  | .WIDEOP nt op, v_4 :: v_3 :: v_2 :: v_1 :: vs => do
    let (low, high) ← Spec.wideop__ nt op (← num? nt v_1) (← num? nt v_2) (← num? nt v_3) (← num? nt v_4)
    some (.step (c.put (.CONST nt high :: .CONST nt low :: vs)))
  | .EXTWIDEOP nt op, v_2 :: v_1 :: vs => do
    let (low, high) ← Spec.extwideop__ nt op (← num? nt v_1) (← num? nt v_2)
    some (.step (c.put (.CONST nt high :: .CONST nt low :: vs)))
  -- An address is a value. An exception on its way, the call of a function from outside and a rule that goes on with the next field have some in the code.
  | .REF_EXN_ADDR a, vs => some (.step (c.put (.REF_EXN_ADDR a :: vs)))
  | .REF_FUNC_ADDR a, vs => some (.step (c.put (.REF_FUNC_ADDR a :: vs)))
  | .REF_NULL_ADDR, vs => some (.step (c.put (.REF_NULL_ADDR :: vs)))
  | .REF_I31_NUM n, vs => some (.step (c.put (.REF_I31_NUM n :: vs)))
  | .REF_STRUCT_ADDR a, vs => some (.step (c.put (.REF_STRUCT_ADDR a :: vs)))
  | .REF_ARRAY_ADDR a, vs => some (.step (c.put (.REF_ARRAY_ADDR a :: vs)))
  | .REF_HOST_ADDR a, vs => some (.step (c.put (.REF_HOST_ADDR a :: vs)))
  | .REF_EXTERN r, vs => some (.step (c.put (.REF_EXTERN r :: vs)))
  | .LOCAL_GET x, vs => do some (.step (c.put ((← (← f.locals[x.toNat]?)) :: vs)))
  | .LOCAL_SET x, v :: vs => if x.toNat < f.locals.size then some (.step { c with frame := { f with vals := vs, locals := f.locals.set! x.toNat (some v) } }) else none
  | .LOCAL_TEE x, v :: vs => if x.toNat < f.locals.size then some (.step { c with frame := { f with vals := v :: vs, locals := f.locals.set! x.toNat (some v) } }) else none
  | .GLOBAL_GET x, vs => do some (.step (c.put ((← c.store.globals[← f.home.globals[x.toNat]?]?).VALUE :: vs)))
  | .GLOBAL_SET x, v :: vs => do
    let a ← f.home.globals[x.toNat]?
    if a < c.store.globals.size then some (.step ((c.put vs).mapGlobals (·.modify a fun ⟨type, _⟩ => ⟨type, v⟩))) else none
  | i, _ => match family i with
    | .memory => memory P i c
    | .table => tables P i c
    | .heap => heap i c
    | .atomic => atomics i c
    | .other => compute P i c

/-- The keyword of an instruction that no rule applies to. -/
def nameOf : Instr → String
  | .LOAD .. => "load" | .STORE .. => "store" | .CALL _ => "call" | .CALL_REF _ => "call_ref" | .CALL_INDIRECT .. => "call_indirect" | .BR _ => "br" | .BLOCK .. => "block"
  | .CONST .. => "const" | .UNOP .. => "unop" | .BINOP .. => "binop" | .TESTOP .. => "testop" | .RELOP .. => "relop" | .CVTOP .. => "cvtop" | .LOCAL_GET _ => "local.get" | .THROW _ => "throw"
  | .VCVTOP .. => "vcvtop" | .VBINOP .. => "vbinop" | .VUNOP .. => "vunop" | .VTERNOP .. => "vternop" | .VRELOP .. => "vrelop" | .VEXTRACT_LANE .. => "extract_lane" | .VREPLACE_LANE .. => "replace_lane"
  | .VSWIZZLOP .. => "vswizzlop" | .VSHIFTOP .. => "vshiftop" | .VEXTTERNOP .. => "vextternop" | .VEXTBINOP .. => "vextbinop" | .VEXTUNOP .. => "vextunop" | .VNARROW .. => "vnarrow" | .VSPLAT _ => "splat"
  | _ => "an instruction"

/-- What the next instruction does, or the end of a block or of a function. -/
def advance (P : Profile) (c : Config) : Next :=
  let f := c.frame
  match f.code with
  | i :: code => match exec P i { c with frame := { f with code := code } } with
    | some n => n
    | none => .stuck (nameOf i)
  | [] => match f.blocks with
    | b :: blocks => .step { c with frame := { f with blocks := blocks, vals := f.vals ++ b.below, code := b.rest } }
    | [] => if c.callers.isEmpty then .done c.store (.values f.vals.reverse)
      else if f.vals.length = f.arity then (leave c f.vals).getD (.stuck "the end of a function") else .stuck "the end of a function"

/-- What comes next (spec 016 FR14): a run ends where there is more of something than its profile allows. -/
def next (P : Profile) (c : Config) : Next := match P.over c with
  | some (d, most) => .done c.store (.exhausted d most)
  | none => advance P c

end Wasm.Machine
