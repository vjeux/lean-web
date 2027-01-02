import Wasm.Gen.ExecutionValues

/-!
# The document's validation algorithm

`appendix/algorithm.rst` sketches how a sequence of opcodes is checked in one pass, "in typed pseudo code whose semantics is intended to be self-explanatory". Each function is here under its name, with its lines behind a
bar, and a test holds these to the page: each is there, and none of the page's is missing. Three of its cases do not say what the typing rules do, and follow the rules here (`docs/spec-issues/wasm-validation-algorithm.md`). The rules themselves are `Spec.Instr_ok`, and
`is_the_rules` in `Validation/Opcodes.lean` proves that this finds exactly what they derive (spec 016 FR16).

The types of the pseudo code are those of the language: "These representations assume that all types have been closed by substituting all type indices … with their respective defined types."

    | type num_type = I32 | I64 | F32 | F64
    | type vec_type = V128
    | type heap_type =
    | Any | Eq | I31 | Struct | Array | None |
    | Func | Nofunc | Exn | Noexn | Extern | Noextern | Bot |
    | Def(def : def_type)
    | type ref_type = Ref(heap : heap_type, null : bool)
    | type val_type = num_type | vec_type | ref_type | Bot
    | type pack_type = I8 | I16
    | type field_type = Field(val : val_type | pack_type, mut : bool)
    | type struct_type = Struct(fields : list(field_type))
    | type array_type = Array(fields : field_type)
    | type func_type = Func(params : list(val_type), results : list(val_type))
    | type comp_type = struct_type | array_type | func_type
    | type sub_type = Sub(super : list(def_type), body : comp_type, final : bool)
    | type rec_type = Rec(types : list(sub_type))
    | type def_type = Def(rec : rec_type, proj : int32)

`num_type` is `NumType`, `vec_type` is `VecType`, `heap_type` is `HeapType`, `ref_type` is `RefType`, `val_type` is `ValType`, `pack_type` is `PackType`, `field_type` is `FieldType`, the types of structures, arrays and functions are
`CompType`, `sub_type` is `SubType`, `rec_type` is `RecType`, and `def_type` is `DefType`.
-/

namespace Wasm.Algorithm

/-! ## Types -/

/--
    | func is_num(t : val_type) : bool =
    | return t = I32 || t = I64 || t = F32 || t = F64 || t = Bot
-/
def is_num (t : ValType) : Bool := t = .I32 || t = .I64 || t = .F32 || t = .F64 || t = .BOT

/--
    | func is_vec(t : val_type) : bool =
    | return t = V128 || t = Bot
-/
def is_vec (t : ValType) : Bool := t = .V128 || t = .BOT

/--
    | func is_ref(t : val_type) : bool =
    | return not (is_num t || is_vec t) || t = Bot
-/
def is_ref (t : ValType) : Bool := !(is_num t || is_vec t) || t = .BOT

/--
    | func unpack_field(t : field_type) : val_type =
    | if (t.val = I8 || t.val = I16) return I32
    | return t.val
-/
def unpack_field : FieldType → ValType
  | .mk _ t => Spec.unpack t

/-- In the document's graphs "all recursive types are effectively infinitely unrolled", which `$unrolldt` does by one step.

    | func expand_def(t : def_type) : comp_type =
    | return t.rec.types[t.proj].body
-/
def expand_def (t : DefType) : Option CompType := (Spec.unrolldt t).map fun | .SUB _ _ body => body

/-- "We further assume that validation and subtyping checks are defined on value types".

    | func validate_val_type(t : val_type)
    | func validate_ref_type(t : ref_type)
    | func matches_val(t1 : val_type, t2 : val_type) : bool
    | func matches_ref(t1 : val_type, t2 : val_type) : bool
-/
structure Checks where
  validate_val_type : ValType → Bool
  validate_ref_type : RefType → Bool
  matches_val : ValType → ValType → Bool
  matches_ref : ValType → ValType → Bool

/-- What these checks have to say of the types that validation has: what the rules do under a context whose types are closed. -/
structure Checks.Right (c : Checks) (C : Context) (Has : ValType → Prop) : Prop where
  val : ∀ t, Has t → (c.validate_val_type t = true ↔ Spec.Valtype_ok C t)
  ref : ∀ t, Has t.toValType → (c.validate_ref_type t = true ↔ Spec.Reftype_ok C t)
  vals : ∀ t_1 t_2, Has t_1 → Has t_2 → (c.matches_val t_1 t_2 = true ↔ Spec.Valtype_sub C t_1 t_2)
  refs : ∀ t_1 t_2, Has t_1 → Has t_2 → (c.matches_ref t_1 t_2 = true ↔ Spec.Valtype_sub C t_1 t_2)

/--     | func is_func(t : comp_type) : bool -/
def is_func : CompType → Bool | .FUNC _ _ => true | _ => false

/--     | func is_struct(t : comp_type) : bool -/
def is_struct : CompType → Bool | .STRUCT _ => true | _ => false

/--     | func is_array(t : comp_type) : bool -/
def is_array : CompType → Bool | .ARRAY _ => true | _ => false

/-- `t.params`, of a function type. -/
def params : CompType → List ValType | .FUNC ts _ => ts | _ => []

/-- `t.results`, of a function type. -/
def results : CompType → List ValType | .FUNC _ us => us | _ => []

/-- `field.mut` -/
def is_mut : FieldType → Bool | .mk mut? _ => mut?.isSome

/-- `t.fields`, of a structure type. -/
def fields : CompType → List FieldType | .STRUCT fts => fts | _ => []

/-- "Finally, the following function computes the least precise supertype of a given heap type (its corresponding top type)". It has none for `Bot`, which "CannotOccurInSource".

    | func top_heap_type(t : heap_type) : heap_type =
    | switch (t)
    | case (Any | Eq | I31 | Struct | Array | None)
    | return Any
    | case (Func | Nofunc)
    | return Func
    | case (Extern | Noextern)
    | return Extern
    | case (Exn | Noexn)
    | return Exn
    | case (Def(dt))
    | switch (dt.rec.types[dt.proj].body)
    | case (Struct(_) | Array(_))
    | return Any
    | case (Func(_))
    | return Func
    | case (Bot)
    | raise CannotOccurInSource
-/
def top_heap_type : HeapType → Option HeapType
  | .ANY | .EQ | .I31 | .STRUCT | .ARRAY | .NONE => some .ANY
  | .FUNC | .NOFUNC => some .FUNC
  | .EXTERN | .NOEXTERN => some .EXTERN
  | .EXN | .NOEXN => some .EXN
  | .DEF rt n => (expand_def ⟨rt, n⟩).map fun t => if is_struct t || is_array t then .ANY else .FUNC
  | .BOT | .IDX _ | .REC _ => none

/-! ## Context and stacks -/

/-- The opcode that a control frame comes from. `func` is the "implicit outermost label that corresponds to an implicit block frame", and `catch_` the frame that `try_table` pushes for a moment. -/
inductive Origin where
  | block | loop | if_ | else_ | try_table | catch_ | func
deriving DecidableEq

/-- "For each entered block, the control stack records a *control frame* with the originating opcode, the types on the top of the operand stack at the start and end of the block …, the height of the operand stack at the start
of the block …, the height of the initialization stack at the start of the block …, and a flag recording whether the remainder of the block is unreachable".

    | type ctrl_frame = {
    | opcode : opcode
    | start_types : list(val_type)
    | end_types : list(val_type)
    | val_height : nat
    | init_height : nat
    | unreachable : bool
    | }
-/
structure CtrlFrame where
  opcode : Origin
  start_types : List ValType
  end_types : List ValType
  val_height : Nat
  init_height : Nat
  unreachable : Bool

/-- The global variables of the algorithm: "it is maintained in a set of global variables", and "these stacks are simply maintained as global variables". The first of a stack is its top: "`ctrls[0]` accesses the element pushed
last". The document does not declare `tags`, which its cases for `throw` and `try_table` use: a tag has its function type
here, as a function has.

    | var return_types : list(val_type)
    | var types : array(def_type)
    | var locals : array(val_type)
    | var locals_init : array(bool)
    | var globals : array(global_type)
    | var funcs : array(func_type)
    | var tables : array(table_type)
    | var mems : array(mem_type)
    | type val_stack = stack(val_type)
    | type init_stack = stack(u32)
    | type ctrl_stack = stack(ctrl_frame)
    | var vals : val_stack
    | var inits : init_stack
    | var ctrls : ctrl_stack
-/
structure State where
  return_types : List ValType
  types : List DefType
  locals : List ValType
  locals_init : List Bool
  globals : List GlobalType
  funcs : List CompType
  tables : List TableType
  mems : List MemType
  tags : List CompType
  vals : List ValType
  inits : List Nat
  ctrls : List CtrlFrame

/-- A check: it changes the variables, or finds that the module is not valid. -/
abbrev Check := StateT State (Except Unit)

/-- `error_if(…)` -/
def error_if (b : Bool) : Check Unit := if b then throw () else pure ()

/-- What has to be there. -/
def given {α : Type} : Option α → Check α
  | some a => pure a
  | none => throw ()

/-- "It is an invariant of the validation algorithm that there always is at least one frame on the control stack when validating an instruction, and hence, `ctrls[0]` is always defined." -/
def top : Check CtrlFrame := do given (← get).ctrls.head?

/-- "Pushing an operand value simply pushes the respective type to the value stack."

    | func push_val(type : val_type) =
    | vals.push(type)
-/
def push_val (type : ValType) : Check Unit := modify fun s => { s with vals := type :: s.vals }

/-- "Popping an operand value checks that the value stack does not underflow the current block and then removes one type. But first, a special case is handled where the block contains no known values, but has been marked as
unreachable. […] In that case, the `Bot` type is returned".

    | func pop_val() : val_type =
    | if (vals.size() = ctrls[0].val_height && ctrls[0].unreachable) return Bot
    | error_if(vals.size() = ctrls[0].val_height)
    | return vals.pop()
-/
def pop_val : Check ValType := do
  let frame ← top
  let s ← get
  if s.vals.length = frame.val_height && frame.unreachable then return .BOT
  error_if (s.vals.length = frame.val_height)
  let t ← given s.vals.head?
  set { s with vals := s.vals.tail }
  return t

/-- "A second function for popping an operand value takes an expected type, which the actual operand type is checked against. […] The function returns the actual type popped from the stack."

    | func pop_val(expect : val_type) : val_type =
    | let actual = pop_val()
    | error_if(not matches_val(actual, expect))
    | return actual
-/
def pop_val_of (c : Checks) (expect : ValType) : Check ValType := do
  let actual ← pop_val
  error_if (!c.matches_val actual expect)
  return actual

/--
    | func pop_ref() : ref_type =
    | let actual = pop_val()
    | error_if(not is_ref(actual))
    | if (actual = Bot) return Ref(Bot, false)
    | return actual
-/
def pop_ref : Check RefType := do
  let actual ← pop_val
  error_if (!is_ref actual)
  match actual with
  | .REF null? ht => return .REF null? ht
  | _ => return .REF none .BOT

/--     | func push_vals(types : list(val_type)) = foreach (t in types) push_val(t) -/
def push_vals (types : List ValType) : Check Unit := types.forM push_val

/--
    | func pop_vals(types : list(val_type)) : list(val_type) =
    | var popped := []
    | foreach (t in reverse(types)) popped.prepend(pop_val(t))
    | return popped
-/
def pop_vals (c : Checks) (types : List ValType) : Check (List ValType) := do return (← types.reverse.mapM (pop_val_of c)).reverse

/-- "Getting a local verifies that it is known to be initialized."

    | func get_local(idx : u32) =
    | error_if(not locals_init[idx])
-/
def get_local (idx : Nat) : Check Unit := do error_if (!(← given (← get).locals_init[idx]?))

/-- "When a local is set that was not set already, then its initialization status is updated and the change is recorded in the initialization stack."

    | func set_local(idx : u32) =
    | if (not locals_init[idx])
    | inits.push(idx)
    | locals_init[idx] := true
-/
def set_local (idx : Nat) : Check Unit := do
  let s ← get
  if !(← given s.locals_init[idx]?) then set { s with inits := idx :: s.inits, locals_init := s.locals_init.set idx true }

/-- "Thus, the initialization status of all locals can be reset to a previous state by denoting a specific height in the initialization stack."

    | func reset_locals(height : nat) =
    | while (inits.size() > height)
    | locals_init[inits.pop()] := false
-/
def reset_locals (height : Nat) : Check Unit := modify fun s =>
  { s with inits := s.inits.drop (s.inits.length - height), locals_init := (s.inits.take (s.inits.length - height)).foldl (fun init idx => init.set idx false) s.locals_init }

/-- "Pushing a control frame takes the types of the label and result values. It allocates a new frame record recording them along with the current height of the operand stack and marks the block as reachable."

    | func push_ctrl(opcode : opcode, in : list(val_type), out : list(val_type)) =
    | let frame = ctrl_frame(opcode, in, out, vals.size(), inits.size(), false)
    | ctrls.push(frame)
    | push_vals(in)
-/
def push_ctrl (opcode : Origin) (in_ out : List ValType) : Check Unit := do
  modify fun s => { s with ctrls := ⟨opcode, in_, out, s.vals.length, s.inits.length, false⟩ :: s.ctrls }
  push_vals in_

/-- "Popping a frame first checks that the control stack is not empty. It then verifies that the operand stack contains the right types of values expected at the end of the exited block and pops them off the operand stack.
Afterwards, it checks that the stack has shrunk back to its initial height. Finally, it undoes all changes to the initialization status of locals that happened inside the block."

    | func pop_ctrl() : ctrl_frame =
    | error_if(ctrls.is_empty())
    | let frame = ctrls[0]
    | pop_vals(frame.end_types)
    | error_if(vals.size() =/= frame.val_height)
    | reset_locals(frame.init_height)
    | ctrls.pop()
    | return frame
-/
def pop_ctrl (c : Checks) : Check CtrlFrame := do
  let frame ← top
  let _ ← pop_vals c frame.end_types
  error_if ((← get).vals.length ≠ frame.val_height)
  reset_locals frame.init_height
  modify fun s => { s with ctrls := s.ctrls.tail }
  return frame

/-- "The type of the label associated with a control frame is either that of the stack at the start or the end of the frame, determined by the opcode that it originates from."

    | func label_types(frame : ctrl_frame) : list(val_types) =
    | return (if (frame.opcode = loop) frame.start_types else frame.end_types)
-/
def label_types (frame : CtrlFrame) : List ValType := if frame.opcode = .loop then frame.start_types else frame.end_types

/-- `label_types(ctrls[n])`, after `error_if(n >= ctrls.size())`. -/
def label (n : Nat) : Check (List ValType) := do return label_types (← given (← get).ctrls[n]?)

/-- "Finally, the current frame can be marked as unreachable. In that case, all existing operand types are purged from the value stack".

    | func unreachable() =
    | vals.resize(ctrls[0].val_height)
    | ctrls[0].unreachable := true
-/
def unreachable : Check Unit := do
  let frame ← top
  modify fun s => { s with vals := s.vals.drop (s.vals.length - frame.val_height), ctrls := { frame with unreachable := true } :: s.ctrls.tail }

/-! ## Validation of opcode sequences -/

/-- A clause of a `try_table`. -/
inductive Handler where
  | catch_ (x label : Nat)
  | catch_ref (x label : Nat)
  | catch_all (label : Nat)
  | catch_all_ref (label : Nat)

def Handler.label : Handler → Nat
  | .catch_ _ l | .catch_ref _ l | .catch_all l | .catch_all_ref l => l

/-- "The following function shows the validation of a number of representative instructions that manipulate the stack. Other instructions are checked in a similar manner." A block has the types that its block type stands for. -/
inductive Opcode where
  | i32_add | drop | select | select_t (t : ValType) | ref_is_null | ref_as_non_null | ref_test (rt : RefType) | local_get (x : Nat) | local_set (x : Nat) | unreachable
  | block (t1s t2s : List ValType) | loop (t1s t2s : List ValType) | if_ (t1s t2s : List ValType) | end_ | else_ | br (n : Nat) | br_if (n : Nat) | br_table (ns : List Nat) (m : Nat) | br_on_null (n : Nat)
  | br_on_cast (n : Nat) (rt1 rt2 : RefType) | return_ | call_ref (x : Nat) | return_call_ref (x : Nat) | struct_new (x : Nat) | struct_set (x n : Nat) | throw_ (x : Nat)
  | try_table (t1s t2s : List ValType) (handlers : List Handler)

/-- `Ref(Def(types[x]), null)` -/
def refTo (dt : DefType) (null? : Option Null) : ValType := .REF null? (.DEF dt.rectype dt.n)

/-- The parameters of the tag `x`: `tags[x].type.params`. -/
def tagParams (x : Nat) : Check (List ValType) := do return params (← given (← get).tags[x]?)

/-- `diff_ref_type`, which is `$diffrt` in the chapter on validation. -/
def diff_ref_type : RefType → RefType → RefType := Spec.diffrt

/--
    | func validate(opcode) =
    | switch (opcode)
    | case (i32.add)
    | pop_val(I32)
    | pop_val(I32)
    | push_val(I32)
    | case (drop)
    | pop_val()
    | case (select)
    | pop_val(I32)
    | let t1 = pop_val()
    | let t2 = pop_val()
    | error_if(not (is_num(t1) && is_num(t2) || is_vec(t1) && is_vec(t2)))
    | error_if(t1 =/= t2 && t1 =/= Bot && t2 =/= Bot)
    | push_val(if (t1 = Bot) t2 else t1)
    | case (select t)
    | pop_val(I32)
    | pop_val(t)
    | pop_val(t)
    | push_val(t)
    | case (ref.is_null)
    | pop_ref()
    | push_val(I32)
    | case (ref.as_non_null)
    | let rt = pop_ref()
    | push_val(Ref(rt.heap, false))
    | case (ref.test rt)
    | validate_ref_type(rt)
    | pop_val(Ref(top_heap_type(rt.heap), true))
    | push_val(I32)
    | case (local.get x)
    | get_local(x)
    | push_val(locals[x])
    | case (local.set x)
    | pop_val(locals[x])
    | set_local(x)
    | case (unreachable)
    | unreachable()
    | case (block t1*->t2*)
    | pop_vals([t1*])
    | push_ctrl(block, [t1*], [t2*])
    | case (loop t1*->t2*)
    | pop_vals([t1*])
    | push_ctrl(loop, [t1*], [t2*])
    | case (if t1*->t2*)
    | pop_val(I32)
    | pop_vals([t1*])
    | push_ctrl(if, [t1*], [t2*])
    | case (end)
    | let frame = pop_ctrl()
    | push_vals(frame.end_types)
    | case (else)
    | let frame = pop_ctrl()
    | error_if(frame.opcode =/= if)
    | push_ctrl(else, frame.start_types, frame.end_types)
    | case (br n)
    | error_if(n >= ctrls.size())
    | pop_vals(label_types(ctrls[n]))
    | unreachable()
    | case (br_if n)
    | error_if(n >= ctrls.size())
    | pop_val(I32)
    | pop_vals(label_types(ctrls[n]))
    | push_vals(label_types(ctrls[n]))
    | case (br_table n* m)
    | pop_val(I32)
    | error_if(m >= ctrls.size())
    | let arity = label_types(ctrls[m]).size()
    | foreach (n in n*)
    | error_if(n >= ctrls.size())
    | error_if(label_types(ctrls[n]).size() =/= arity)
    | push_vals(pop_vals(label_types(ctrls[n])))
    | pop_vals(label_types(ctrls[m]))
    | unreachable()
    | case (br_on_null n)
    | error_if(n >= ctrls.size())
    | let rt = pop_ref()
    | pop_vals(label_types(ctrls[n]))
    | push_vals(label_types(ctrls[n]))
    | push_val(Ref(rt.heap, false))
    | case (br_on_cast n rt1 rt2)
    | validate_ref_type(rt1)
    | validate_ref_type(rt2)
    | pop_val(rt1)
    | push_val(rt2)
    | pop_vals(label_types(ctrls[n]))
    | push_vals(label_types(ctrls[n]))
    | pop_val(rt2)
    | push_val(diff_ref_type(rt2, rt1))
    | case (return)
    | pop_vals(return_types)
    | unreachable()
    | case (call_ref x)
    | let t = expand_def(types[x])
    | error_if(not is_func(t))
    | pop_val(Ref(Def(types[x]), true))
    | pop_vals(t.params)
    | push_vals(t.results)
    | case (return_call_ref x)
    | let t = expand_def(types[x])
    | error_if(not is_func(t))
    | pop_val(Ref(Def(types[x]), true))
    | pop_vals(t.params)
    | error_if(t.results.len() =/= return_types.len())
    | push_vals(t.results)
    | pop_vals(return_types)
    | unreachable()
    | case (struct.new x)
    | let t = expand_def(types[x])
    | error_if(not is_struct(t))
    | for (ti in reverse(t.fields))
    | pop_val(unpack_field(ti))
    | push_val(Ref(Def(types[x]), false))
    | case (struct.set x n)
    | let t = expand_def(types[x])
    | error_if(not is_struct(t) || n >= t.fields.len())
    | let field = t.fields[n]
    | error_if(not field.mut)
    | pop_val(unpack_field(field))
    | pop_val(Ref(Def(types[x]), true))
    | case (throw x)
    | pop_vals(tags[x].type.params)
    | unreachable()
    | case (try_table t1*->t2* handler*)
    | pop_vals([t1*])
    | foreach (handler in handler*)
    | error_if(handler.label >= ctrls.size())
    | push_ctrl(catch, [], label_types(ctrls[handler.label]))
    | switch (handler.clause)
    | case (catch x)
    | push_vals(tags[x].type.params)
    | case (catch_ref x)
    | push_vals(tags[x].type.params)
    | push_val(Exnref)
    | case (catch_all)
    | skip
    | case (catch_all_ref)
    | push_val(Exnref)
    | pop_ctrl()
    | push_ctrl(try_table, [t1*], [t2*])
-/
def validate (c : Checks) : Opcode → Check Unit
  -- case (i32.add) pop_val(I32) pop_val(I32) push_val(I32)
  | .i32_add => do let _ ← pop_val_of c .I32; let _ ← pop_val_of c .I32; push_val .I32
  -- case (drop) pop_val()
  | .drop => do let _ ← pop_val
  -- case (select) … error_if(t1 =/= t2 && t1 =/= Bot && t2 =/= Bot) push_val(if (t1 = Bot) t2 else t1)
  | .select => do
    let _ ← pop_val_of c .I32
    let t1 ← pop_val
    let t2 ← pop_val
    error_if (!(is_num t1 && is_num t2 || is_vec t1 && is_vec t2))
    error_if (t1 ≠ t2 && t1 ≠ .BOT && t2 ≠ .BOT)
    push_val (if t1 = .BOT then t2 else t1)
  -- case (select t) pop_val(I32) pop_val(t) pop_val(t) push_val(t)
  | .select_t t => do let _ ← pop_val_of c .I32; let _ ← pop_val_of c t; let _ ← pop_val_of c t; push_val t
  -- case (ref.is_null) pop_ref() push_val(I32)
  | .ref_is_null => do let _ ← pop_ref; push_val .I32
  -- case (ref.as_non_null) let rt = pop_ref() push_val(Ref(rt.heap, false))
  | .ref_as_non_null => do push_val (.REF none (← pop_ref).heaptype)
  -- case (ref.test rt) validate_ref_type(rt) pop_val(Ref(top_heap_type(rt.heap), true)) push_val(I32)
  | .ref_test rt => do
    error_if (!c.validate_ref_type rt)
    let _ ← pop_val_of c (.REF (some .NULL) (← given (top_heap_type rt.heaptype)))
    push_val .I32
  -- case (local.get x) get_local(x) push_val(locals[x])
  | .local_get x => do get_local x; push_val (← given (← get).locals[x]?)
  -- case (local.set x) pop_val(locals[x]) set_local(x)
  | .local_set x => do let _ ← pop_val_of c (← given (← get).locals[x]?); set_local x
  -- case (unreachable) unreachable()
  | .unreachable => unreachable
  -- case (block t1*->t2*) pop_vals([t1*]) push_ctrl(block, [t1*], [t2*])
  | .block t1s t2s => do let _ ← pop_vals c t1s; push_ctrl .block t1s t2s
  | .loop t1s t2s => do let _ ← pop_vals c t1s; push_ctrl .loop t1s t2s
  | .if_ t1s t2s => do let _ ← pop_val_of c .I32; let _ ← pop_vals c t1s; push_ctrl .if_ t1s t2s
  -- case (end) let frame = pop_ctrl() push_vals(frame.end_types). An `if` without `else` has an empty one, which the document leaves out.
  | .end_ => do
    let frame ← pop_ctrl c
    if frame.opcode = .if_ then
      push_ctrl .else_ frame.start_types frame.end_types
      let _ ← pop_ctrl c
    push_vals frame.end_types
  -- case (else) let frame = pop_ctrl() error_if(frame.opcode =/= if) push_ctrl(else, frame.start_types, frame.end_types)
  | .else_ => do
    let frame ← pop_ctrl c
    error_if (frame.opcode ≠ .if_)
    push_ctrl .else_ frame.start_types frame.end_types
  -- case (br n) error_if(n >= ctrls.size()) pop_vals(label_types(ctrls[n])) unreachable()
  | .br n => do let _ ← pop_vals c (← label n); unreachable
  -- case (br_if n) … pop_val(I32) pop_vals(label_types(ctrls[n])) push_vals(label_types(ctrls[n]))
  | .br_if n => do let ts ← label n; let _ ← pop_val_of c .I32; let _ ← pop_vals c ts; push_vals ts
  -- case (br_table n* m) … foreach (n in n*) … push_vals(pop_vals(label_types(ctrls[n]))) pop_vals(label_types(ctrls[m])) unreachable()
  | .br_table ns m => do
    let _ ← pop_val_of c .I32
    let arity := (← label m).length
    ns.forM fun n => do
      let ts ← label n
      error_if (ts.length ≠ arity)
      push_vals (← pop_vals c ts)
    let _ ← pop_vals c (← label m)
    unreachable
  -- case (br_on_null n) … let rt = pop_ref() pop_vals(label_types(ctrls[n])) push_vals(label_types(ctrls[n])) push_val(Ref(rt.heap, false))
  | .br_on_null n => do
    let ts ← label n
    let rt ← pop_ref
    let _ ← pop_vals c ts
    push_vals ts
    push_val (.REF none rt.heaptype)
  -- case (br_on_cast n rt1 rt2). The rule has `t* rt_1 -> t* (rt_1 \ rt_2)` for a label `t* rt` with `rt_2 <: rt_1` and `rt_2 <: rt`; the document takes `rt_2` back from the label's types.
  | .br_on_cast n rt1 rt2 => do
    let ts ← label n
    error_if (!c.validate_ref_type rt1)
    error_if (!c.validate_ref_type rt2)
    error_if (!c.matches_ref rt2.toValType rt1.toValType)
    error_if ts.isEmpty
    let _ ← pop_val_of c rt1.toValType
    push_val rt2.toValType
    let _ ← pop_vals c ts
    push_vals ts.dropLast
    push_val (diff_ref_type rt1 rt2).toValType
  -- case (return) pop_vals(return_types) unreachable()
  | .return_ => do let _ ← pop_vals c (← get).return_types; unreachable
  -- case (call_ref x) let t = expand_def(types[x]) error_if(not is_func(t)) pop_val(Ref(Def(types[x]), true)) pop_vals(t.params) push_vals(t.results)
  | .call_ref x => do
    let dt ← given (← get).types[x]?
    let t ← given (expand_def dt)
    error_if (!is_func t)
    let _ ← pop_val_of c (refTo dt (some .NULL))
    let _ ← pop_vals c (params t)
    push_vals (results t)
  -- case (return_call_ref x) … error_if(t.results.len() =/= return_types.len()) push_vals(t.results) pop_vals(return_types) unreachable()
  | .return_call_ref x => do
    let dt ← given (← get).types[x]?
    let t ← given (expand_def dt)
    error_if (!is_func t)
    let _ ← pop_val_of c (refTo dt (some .NULL))
    let _ ← pop_vals c (params t)
    error_if ((results t).length ≠ (← get).return_types.length)
    push_vals (results t)
    let _ ← pop_vals c (← get).return_types
    unreachable
  -- case (struct.new x) … for (ti in reverse(t.fields)) pop_val(unpack_field(ti)) push_val(Ref(Def(types[x]), false))
  | .struct_new x => do
    let dt ← given (← get).types[x]?
    let t ← given (expand_def dt)
    error_if (!is_struct t)
    let _ ← pop_vals c ((fields t).map unpack_field)
    push_val (refTo dt none)
  -- case (struct.set x n) … error_if(not field.mut) pop_val(unpack_field(field)) pop_val(Ref(Def(types[x]), true))
  | .struct_set x n => do
    let dt ← given (← get).types[x]?
    let t ← given (expand_def dt)
    error_if (!is_struct t)
    let field ← given (fields t)[n]?
    error_if (!is_mut field)
    let _ ← pop_val_of c (unpack_field field)
    let _ ← pop_val_of c (refTo dt (some .NULL))
  -- case (throw x) pop_vals(tags[x].type.params) unreachable()
  | .throw_ x => do let _ ← pop_vals c (← tagParams x); unreachable
  -- case (try_table t1*->t2* handler*). A handler that hands on a reference gives `(ref exn)`, which is never null (`Catch_ok`); `Exnref` can be.
  | .try_table t1s t2s handlers => do
    let _ ← pop_vals c t1s
    handlers.forM fun handler => do
      push_ctrl .catch_ [] (← label handler.label)
      match handler with
      | .catch_ x _ => push_vals (← tagParams x)
      | .catch_ref x _ => do push_vals (← tagParams x); push_val (.REF none .EXN)
      | .catch_all _ => pure ()
      | .catch_all_ref _ => push_val (.REF none .EXN)
      let _ ← pop_ctrl c
    push_ctrl .try_table t1s t2s

/-- "The algorithm is expressed over the flat sequence of opcodes as occurring in the binary format, and performs only a single pass over it." -/
def validateAll (c : Checks) : List Opcode → Check Unit
  | [] => pure ()
  | op :: ops => do validate c op; validateAll c ops

end Wasm.Algorithm
