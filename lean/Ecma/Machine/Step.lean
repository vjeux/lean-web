import Ecma.Machine.Act
import Ecma.Machine.ByKey
import Ecma.Machine.Config
import Ecma.Machine.Shortcut

/-!
# One step

`Machine.step` runs one instruction of the innermost activation (spec 011 FR5). It is a total function
without loops: an instruction evaluates its expressions (by structural recursion on them) and gives the
next configuration, a request for a choice, a result or a stop.

A call puts a new activation on top; a return takes one off and puts the value in the caller's local.
The machine reaches its host only when it calls an algorithm the program declares without steps
(spec 011 FR12).
-/

namespace Ecma.Machine

open Notation

variable {M : Model} {H : HostOps M}

/-- A fault at a step of an algorithm, as the reason a run stops. -/
def Fault.stop (alg : AlgId) (step : StepPath) : Fault → Stop
  | .stuck why => .stuck alg step why
  | .unsupported what => .unsupported what
  | .limit which => .limit which

/-! ## What a call runs -/

/-- An algorithm to run and its arguments. `lenient` when it is the behaviour of a built-in function:
missing arguments are *undefined* and extra ones are ignored (§18). -/
structure Target (M : Model) where
  alg : AlgId
  args : List (Value M)
  lenient : Bool := false

/-- The algorithm that defines a method for a schema: its own, or that of the closest schema above it
that has one (§5.2.2, §9.1). `fuel` bounds the depth of the hierarchy. -/
def schemaMethod (P : Program) (m : Name) : (fuel : Nat) → (schema : Name) → Option AlgId
  | 0, _ => none
  | fuel + 1, k => match P.schemas.find? k with
    | none => none
    | some s => match Ecma.find? m s.methods with
      | some a => some a
      | none => match s.parent with
        | some p => schemaMethod P m fuel p
        | none => none

/-- Whether the steps of a closure are the behaviour of a built-in function and refer to its *this* value or
NewTarget. -/
def isBehaviour (P : Program) (a : AlgId) : Bool :=
  match P.def? a with
  | some (.proc p) => match p.kind with
    | .builtin => true
    | .operation => false
  | _ => false

/-- The arguments of steps that a closure holds, when they are the behaviour of a built-in function: the
*this* value and NewTarget too, if the steps refer to them. -/
def behaviourArgs (P : Program) (a : AlgId) (this newTarget : Value M) (args : List (Value M)) :
    List (Value M) :=
  match isBehaviour P a with
  | true => this :: newTarget :: args
  | false => args

/-- The target of a call that doesn't name it. -/
def notNamed (t : Target M) : Except Fault (Target M) :=
  match isOnlyNamed t.alg with
  | true => .error (.stuck t.alg)
  | false => .ok t

theorem notNamed_eq {t : Target M} (h : isOnlyNamed t.alg = false) : notNamed t = .ok t := by unfold notNamed; rw [h]

theorem notNamed_ok {t t' : Target M} (h : notNamed t = .ok t') : t' = t ∧ isOnlyNamed t.alg = false := by
  unfold notNamed at h
  split at h
  · cases h
  · next hn => cases h; exact ⟨rfl, hn⟩

/-- The same when it may not be an internal method either that is only found as that of its object. -/
def notOfItsObject (t : Target M) : Except Fault (Target M) :=
  match isOfItsObject t.alg with
  | true => .error (.stuck t.alg)
  | false => notNamed t

/-- The target of a call of an internal method of an object. -/
def ofItsObject (m : Name) (t : Target M) : Except Fault (Target M) :=
  match Nat.beq m n%"DefineOwnProperty" || Nat.beq m n%"PreventExtensions" with
  | true => notNamed t
  | false => notOfItsObject t

theorem notOfItsObject_eq {t : Target M} (h : isOnlyNamed t.alg = false) (h' : isOfItsObject t.alg = false) : notOfItsObject t = .ok t := by unfold notOfItsObject; rw [h']; exact notNamed_eq h

theorem notOfItsObject_ok {t t' : Target M} (h : notOfItsObject t = .ok t') : t' = t ∧ isOnlyNamed t.alg = false ∧ isOfItsObject t.alg = false := by
  unfold notOfItsObject at h
  split at h
  · cases h
  · next hn => exact ⟨(notNamed_ok h).1, (notNamed_ok h).2, hn⟩

/-- Whether an internal method may be found as the one of this name. -/
def isFoundAs (m : Name) (a : AlgId) : Bool := Nat.beq m n%"DefineOwnProperty" || Nat.beq m n%"PreventExtensions" || !isOfItsObject a

theorem ofItsObject_eq {m : Name} {t : Target M} (h : isOnlyNamed t.alg = false) (h' : isFoundAs m t.alg = true) : ofItsObject m t = .ok t := by
  unfold ofItsObject
  unfold isFoundAs at h'
  rw [Bool.or_eq_true, Bool.not_eq_true'] at h'
  split
  · exact notNamed_eq h
  · next hm => exact notOfItsObject_eq h (h'.resolve_left (by rw [hm]; exact nofun))

theorem ofItsObject_ok {m : Name} {t t' : Target M} (h : ofItsObject m t = .ok t') : t' = t ∧ isOnlyNamed t.alg = false ∧ (isOfItsObject t.alg = true → m = n%"DefineOwnProperty" ∨ m = n%"PreventExtensions") := by
  unfold ofItsObject at h
  split at h
  · next hm =>
    rw [Bool.or_eq_true] at hm
    exact ⟨(notNamed_ok h).1, (notNamed_ok h).2, fun _ => hm.imp Nat.eq_of_beq_eq_true Nat.eq_of_beq_eq_true⟩
  · have := notOfItsObject_ok h; exact ⟨this.1, this.2.1, fun e => absurd e (by rw [this.2.2]; exact nofun)⟩

/-- What a rule of a syntax-directed operation runs for a node. The evaluation of a function in a block can be
replaced (Annex B.3.2). -/
def ruleTarget (σ : M.Store) (op : Name) (t : Ref) (args : List (Value M)) (r : Rule) (n : ParseNode) : Target M :=
  let target : Target M := ⟨r.proc, .node t n :: kidArgs t n.kids r.kids ++ args, false⟩
  match Nat.beq op n%"Evaluation" with
  | true => match M.field σ t (evaluationOf n) with
    | .closure a captured => match isOnlyNamed a || isOfItsObject a with
      | true => target
      | false => ⟨a, captured, false⟩
    | _ => target
  | false => target

/-- The algorithm a call instruction runs, and with which arguments. -/
def resolve (E : Env M) (σ : M.Store) : Callee → List (Value M) → Except Fault (Target M)
  | .alg a, args => .ok ⟨a, args, false⟩
  | .method m, .record r :: args => match M.kind σ r with
    | some k => match schemaMethod E.prog m 8 k with
      | some a => notOfItsObject ⟨a, .record r :: args, false⟩
      | none => .error (.unsupported m)
    | none => .error (.stuck m)
  | .internalMethod m, .obj r :: args => match internalMethodOf E σ r m with
    | .alg a => ofItsObject m ⟨a, .obj r :: args, false⟩
    | .closure a caps => notOfItsObject ⟨a, caps ++ .obj r :: args, false⟩
    | _ => .error (.stuck m)
  | .value, .closure a caps :: args => match isBehaviour E.prog a with
    -- The *this* value and NewTarget come from [[Call]] and [[Construct]] (§10.3).
    | true => .error (.stuck a)
    | false => notOfItsObject ⟨a, caps ++ args, false⟩
  | .value, .alg a :: args => notOfItsObject ⟨a, args, false⟩
  | .sdo op, .node t n :: args => match E.prog.sdos.find? op with
    | some table => match findRule table n with
      | some (r, n) => .ok (ruleTarget σ op t args r n)
      | none => .error (.unsupported op)
    | none => .error (.unsupported op)
  | .builtin, [.obj f, this, .list l, newTarget] => match M.field σ f n%"Behaviour" with
    | .alg a => notOfItsObject ⟨a, this :: newTarget :: M.elems σ l, true⟩
    | .closure a caps => notOfItsObject ⟨a, caps ++ behaviourArgs E.prog a this newTarget (M.elems σ l), true⟩
    | _ => .error (.stuck n%"Behaviour")
  | _, _ => .error (.stuck n%"callee")

/-! ## Returning -/

/-- The frames after a value is returned to the local `dst` of the innermost activation among them;
`none` when there is none: the main algorithm returned. A `resumed` mark is passed: what the frames above
it computed is what the resumed computation returns (§9.4). -/
def deliver : List (Frame M.toSorts) → (dst : Nat) → Value M → Option (List (Frame M.toSorts))
  | [], _, _ => none
  | .alg id pc L d :: fs, dst, v => some (.alg id pc (setLocal L dst v) d :: fs)
  | .resumed _ d :: fs, _, v => deliver fs d v

/-- The frames above the closest `resumed` mark, in front of `above`, the mark, and the frames below it. -/
def split : List (Frame M.toSorts) → (above : List (Frame M.toSorts)) →
    Option (List (Frame M.toSorts) × Ref × Nat × List (Frame M.toSorts))
  | [], _ => none
  | .resumed c d :: fs, above => some (above.reverse, c, d, fs)
  | f :: fs, above => split fs (f :: above)

/-- Whether an execution context is the running one (§9.4). -/
def isRunningContext (cx : List Ref) (c : Ref) : Bool :=
  match cx with
  | top :: _ => Nat.beq top c
  | [] => false

/-- The limit that a function call goes over, if it does (spec 011 FR8): the execution context stack is full, and the callee would add to it, or
there are more arguments than a call can have. The List of them comes after the function and the *this* value, or after the constructor. -/
def tooMuch (σ : M.Store) (cx : List Ref) : Callee → List (Value M) → Option Name
  | .internalMethod m, args => match Nat.beq m n%"Call", Nat.beq m n%"Construct", Nat.ble M.limits.callDepth (Act.contextDepth σ cx), args with
    | false, false, _, _ => none
    | _, _, true, _ => some n%"call depth"
    | true, _, false, [_, _, .list l] | false, true, false, [_, .list l, _] => match Nat.blt M.limits.arguments (M.length σ l) with
      | true => some n%"arguments"
      | false => none
    | _, _, false, _ => none
  | _, _ => none

/-! ## Limits that a program sees

Where an implementation has not enough of something, the program often gets an error that it can catch (spec 011 FR8). The standard says
nothing about it, so its steps don't either: the step that reaches the limit is in some algorithm, and the error is what the innermost
algorithm around it returns that is declared to return a Completion Record. For a call that goes over a limit, that is the callee.

The text also says of many operations that they never return an abrupt completion, with `!`. Such an error is an exception to that, and goes
on through the `!`. So its Completion Record has the limit as [[Target]], which is ~empty~ in every throw completion of the text (§6.2.4.2):
a program that catches the error gets its [[Value]] alone. -/

/-- The throw completion with an error that a limit is the reason for. -/
def thrownAt (which : Name) (e : Value M) : Value M := .completion n%"throw" e (.enum which)

/-- The limit that is the reason for a completion, if one is. -/
def limitOf (t : Name) (target : Value M) : Option Name :=
  match Nat.beq t n%"throw", target with
  | true, .enum which => match Nat.beq which n%"empty" with
    | true => none
    | false => some which
  | _, _ => none

/-- What a call from a step of `alg` gives when it goes over a limit. -/
def callError (E : Env M) (which : Name) (alg : AlgId) (σ : M.Store) : Res M (Value M) :=
  match M.limits.error? which alg with
  | some error => Prim.errorWith E error (.enum which) σ
  | none => .fail (.limit which) σ

/-- The activation that returns an error at a limit: the frames below it, and the local there that gets what it returns. -/
def thrower (P : Program) : List (Frame M.toSorts) → Option (List (Frame M.toSorts) × Nat)
  | .alg a _ _ d :: fs => match P.def? a with
    | some (.proc q) => match q.onLimit with
      | .throws => some (fs, d)
      | .passes => thrower P fs
      | .stops => none
    | _ => none
  | _ => none

/-- The error of the implementation at a limit, new, with the frames and the local that get it; `none` where the run stops. -/
def limitError (P : Program) (which : Name) (c : Config M H) : Option (Value M × M.Store × List (Frame M.toSorts) × Nat) :=
  match c.frames with
  | .alg a _ _ _ :: _ => match M.limits.error? which a, thrower P c.frames with
    | some error, some (fs, d) => match Prim.errorWith ⟨P, fs, c.context, c.agent⟩ error (.enum which) c.store with
      | .ok e σ => some (thrownAt which e, σ, fs, d)
      | .fail _ _ => none
    | _, _ => none
  | _ => none

/-! ## The step

The innermost activation is `(alg, pc, L, dst)`, above the frames `fs`; `cx`, `ag`, `σ`, `h` and `k` are the
rest of the configuration, with this step counted; `p` is the step of the text the instruction comes from.
They are arguments of their own rather than one `Config`, so that no part of the new configuration refers to
the old one: the kernel would unfold all configurations behind it (spec 011 FR14), and compiled code could
not change the store in place. -/

section
variable (alg : AlgId) (pc : Nat) (L : Locals M) (dst : Nat) (fs : List (Frame M.toSorts))
  (cx : List Ref) (ag : Ref) (h : H.State) (k : Nat) (p : StepPath)

/-- The run cannot go on from this instruction. -/
def stopHere (why : Fault) (σ : M.Store) : StepResult M H :=
  .stop (why.stop alg p) ⟨.alg alg pc L dst :: fs, cx, ag, σ, h, k⟩

/-- Go on with the next instruction, when the store or the context stack changed. -/
@[inline] def goOn (cx : List Ref) (σ : M.Store) : StepResult M H :=
  .next ⟨.alg alg (pc + 1) L dst :: fs, cx, ag, σ, h, k⟩

/-- Go on with the next instruction, with a value in the local `d`. -/
@[inline] def goOnWith (d : Nat) (v : Value M) (σ : M.Store) : StepResult M H :=
  .next ⟨.alg alg (pc + 1) (setLocal L d v) dst :: fs, cx, ag, σ, h, k⟩

/-- Return a value to the caller. -/
@[inline] def returnValue (v : Value M) (σ : M.Store) : StepResult M H :=
  match deliver fs dst v with
  | some fs => .next ⟨fs, cx, ag, σ, h, k⟩
  | none => .done v ⟨[], cx, ag, σ, h, k⟩

/-- `eval` -/
@[inline] def putIn (d : Nat) : Res M (Value M) → StepResult M H
  | .ok v σ => goOnWith alg pc L dst fs cx ag h k d v σ
  | .fail why σ => stopHere alg pc L dst fs cx ag h k p why σ

/-- `setField`. An internal slot must be there: "internal slots are allocated as part of the process of creating an object, Symbol, or Private Name
and may not be dynamically added" (§6.1.7.2). A Record can get a field that it didn't have. -/
@[inline] def putInField (f : Name) : Res M (List (Value M)) → StepResult M H
  | .ok [.record r, v] σ => goOn alg pc L dst fs ag h k cx (M.setField σ r f v)
  | .ok [.obj r, v] σ => match isThere (M.field σ r f) with
    | true => goOn alg pc L dst fs ag h k cx (M.setField σ r f v)
    | false => stopHere alg pc L dst fs cx ag h k p (.stuck f) σ
  | .ok _ σ => stopHere alg pc L dst fs cx ag h k p (.stuck f) σ
  | .fail why σ => stopHere alg pc L dst fs cx ag h k p why σ

/-- `setElem` -/
def putInList : Res M (List (Value M)) → StepResult M H
  | .ok [l, .math (.int (.ofNat n)), v] σ => match elements? l with
    | some r => match Nat.blt n (M.length σ r) with
      | true => goOn alg pc L dst fs ag h k cx (M.setElem σ r n v)
      | false => stopHere alg pc L dst fs cx ag h k p (.stuck n%"List index") σ
    | none => stopHere alg pc L dst fs cx ag h k p (.stuck n%"not a List") σ
  | .ok _ σ => stopHere alg pc L dst fs cx ag h k p (.stuck n%"not a List") σ
  | .fail why σ => stopHere alg pc L dst fs cx ag h k p why σ

/-- `act`, when the step primitive is done. -/
@[inline] def acted : Acted M → StepResult M H
  | .ok σ cx => goOn alg pc L dst fs ag h k cx σ
  | .fail why σ => stopHere alg pc L dst fs cx ag h k p why σ

/-- `act` -/
@[inline] def actOn (a : Action) (E : Env M) : Res M (List (Value M)) → StepResult M H
  | .ok vs σ => acted alg pc L dst fs cx ag h k p (Act.run a E vs σ cx)
  | .fail why σ => stopHere alg pc L dst fs cx ag h k p why σ

/-- Start an algorithm that has steps, when its arguments are bound; its result goes to the local `d`. -/
@[inline] def started (q : Proc) (d : Nat) : Res M (List (Value M)) → StepResult M H
  | .ok vs σ =>
    .next ⟨.alg q.id 0 (initialLocals vs q.size) d :: .alg alg (pc + 1) L dst :: fs, cx, ag, σ, h, k⟩
  | .fail why σ => stopHere alg pc L dst fs cx ag h k p why σ

/-- What the algorithm returns for these values of its parameters, when that is known without its steps (`Shortcut.answer`), and the store after it.
Without an answer the store is as it was. -/
def Proc.known (q : Proc) (P : Program) (cx : List Ref) (ag : Ref) (vs : List (Value M)) (σ : M.Store) : Option (Value M) × M.Store :=
  match q.shortcut with
  | none => (none, σ)
  | some s => s.answer P cx ag vs σ

/-- Start an algorithm that has steps, unless its result is known: then this step puts it in the local `d`. -/
@[inline] def asked (P : Program) (q : Proc) (d : Nat) : Res M (List (Value M)) → StepResult M H
  | .ok vs σ => match q.known P cx ag vs σ with
    | (none, σ) => started alg pc L dst fs cx ag h k p q d (.ok vs σ)
    | (some v, σ) => goOnWith alg pc L dst fs cx ag h k d v σ
  | .fail why σ => stopHere alg pc L dst fs cx ag h k p why σ

/-- What `asked` gives: the next configuration, or a stop where the arguments did not fit. -/
theorem asked_cases (P : Program) (q : Proc) (d : Nat) (r : Res M (List (Value M))) :
    (∃ c, asked alg pc L dst fs cx ag h k p P q d r = .next c) ∨
      ∃ why σ, r = .fail why σ ∧ asked alg pc L dst fs cx ag h k p P q d r = stopHere alg pc L dst fs cx ag h k p why σ := by
  cases r with
  | ok vs σ =>
    unfold asked
    simp only
    split
    · exact .inl ⟨_, rfl⟩
    · exact .inl ⟨_, rfl⟩
  | fail why σ => exact .inr ⟨why, σ, rfl, rfl⟩

/-- The configuration before this step, from the store and the host's state it had. -/
def before (σ₀ : M.Store) (h₀ : H.State) : Config M H :=
  ⟨.alg alg pc L dst :: fs, cx, ag, σ₀, h₀, k - 1⟩

/-- What a host-defined operation answers. `σ₀` and `h₀` are the store and the host's state before this
step. -/
def answered (P : Program) (d : Nat) (σ₀ : M.Store) (h₀ : H.State) :
    HostAnswer M H.State H.Choice → StepResult M H
  | .value v σ h => goOnWith alg pc L dst fs cx ag h k d v σ
  | .call a args σ h => match P.def? a with
    | some (.proc q) => started alg pc L dst fs cx ag h k p q d (bindArgs false q.params args σ)
    | some .host => stopHere alg pc L dst fs cx ag h k p (.stuck a) σ
    | none => stopHere alg pc L dst fs cx ag h k p (.unsupported a) σ
  | .choose answer => .needs (before alg pc L dst fs cx ag k σ₀ h₀) fun x => match answer x with
    | some (v, σ, h) => some ⟨.alg alg (pc + 1) (setLocal L d v) dst :: fs, cx, ag, σ, h, k⟩
    | none => none
  | .stop why => .stop why (before alg pc L dst fs cx ag k σ₀ h₀)

/-- Run the target of a call. -/
@[inline] def enter (P : Program) (H : HostOps M) (h : H.State) (d : Nat) (σ₀ σ : M.Store) :
    Except Fault (Target M) → StepResult M H
  | .ok t => match P.def? t.alg with
    | some (.proc q) =>
      asked alg pc L dst fs cx ag h k p P q d (bindArgs t.lenient q.params t.args σ)
    | some .host => answered alg pc L dst fs cx ag k p P d σ₀ h (H.op t.alg t.args k σ h)
    | none => stopHere alg pc L dst fs cx ag h k p (.unsupported t.alg) σ
  | .error why => stopHere alg pc L dst fs cx ag h k p why σ

/-- The error of a function call that goes over a limit (spec 011 FR8), as the result of the call. -/
def refused (which : Name) (d : Nat) : Res M (Value M) → StepResult M H
  | .ok e σ => goOnWith alg pc L dst fs cx ag h k d (thrownAt which e) σ
  | .fail why σ => stopHere alg pc L dst fs cx ag h k p why σ

/-- `call` -/
def callWith (E : Env M) (H : HostOps M) (h : H.State) (d : Nat) (f : Callee) (σ₀ : M.Store) :
    Res M (List (Value M)) → StepResult M H
  | .ok vs σ => match tooMuch σ cx f vs with
    | some which => refused alg pc L dst fs cx ag h k p which d (callError E which alg σ)
    | none => enter alg pc L dst fs cx ag k p E.prog H h d σ₀ σ (resolve E σ f vs)
  | .fail why σ => stopHere alg pc L dst fs cx ag h k p why σ

/-- `ret` -/
@[inline] def returned : Res M (Value M) → StepResult M H
  | .ok v σ => returnValue dst fs cx ag h k v σ
  | .fail why σ => stopHere alg pc L dst fs cx ag h k p why σ

/-- `?` (§5.2.4.3) -/
@[inline] def unwrapped (d : Nat) : Res M (Value M) → StepResult M H
  | .ok (.completion t v w) σ => match Nat.beq t n%"normal" with
    | true => goOnWith alg pc L dst fs cx ag h k d v σ
    | false => returnValue dst fs cx ag h k (.completion t v w) σ
  | .ok _ σ => stopHere alg pc L dst fs cx ag h k p (.stuck n%"not a Completion Record") σ
  | .fail why σ => stopHere alg pc L dst fs cx ag h k p why σ

/-- An assertion of the text does not hold. -/
def assertionFailed (σ : M.Store) : StepResult M H :=
  .stop (.assertionFailed alg p) ⟨.alg alg pc L dst :: fs, cx, ag, σ, h, k⟩

/-- `!` (§5.2.4.3). A completion that is abrupt because of a limit has reached that limit, for this step too. -/
def normalOnly (d : Nat) : Res M (Value M) → StepResult M H
  | .ok (.completion t v target) σ => match Nat.beq t n%"normal", limitOf t target with
    | true, _ => goOnWith alg pc L dst fs cx ag h k d v σ
    | false, some which => stopHere alg pc L dst fs cx ag h k p (.limit which) σ
    | false, none => assertionFailed alg pc L dst fs cx ag h k p σ
  | .ok _ σ => stopHere alg pc L dst fs cx ag h k p (.stuck n%"not a Completion Record") σ
  | .fail why σ => stopHere alg pc L dst fs cx ag h k p why σ

/-- The activations of a resumed context on top of a mark, and the activation that resumed it below the
mark. -/
def runContext (c : Ref) (d : Nat) (σ : M.Store) : Option (List (Frame M.toSorts)) → StepResult M H
  | some above => .next ⟨above ++ .resumed c d :: .alg alg (pc + 1) L dst :: fs, cx, ag,
      M.setSuspended σ c [], h, k⟩
  | none => stopHere alg pc L dst fs cx ag h k p (.stuck n%"code evaluation state") σ

/-- `resume` (§27.5.3.3): the code evaluation state of the context goes on, with the value as the result of
the operation that suspended it. A state without a mark at its top has not started yet: nothing in it waits
for a value. -/
def resumeWith (d : Nat) : Res M (List (Value M)) → StepResult M H
  | .ok [.record c, v] σ => match M.suspended σ c with
    | .resumed _ d' :: above => runContext alg pc L dst fs cx ag h k p c d σ (deliver above d' v)
    | .alg a pc' L' d' :: above =>
      runContext alg pc L dst fs cx ag h k p c d σ (some (.alg a pc' L' d' :: above))
    | [] => runContext alg pc L dst fs cx ag h k p c d σ none
  | .ok _ σ => stopHere alg pc L dst fs cx ag h k p (.stuck n%"argument types") σ
  | .fail why σ => stopHere alg pc L dst fs cx ag h k p why σ

/-- `suspend` (§27.5.3.7): the activations since the context was resumed become its code evaluation state,
with a mark for the local that waits, and the activation that resumed it gets the value. The context that is
resumed is the running one: the step before restored it. -/
def suspendWith (d : Nat) : Res M (List (Value M)) → StepResult M H
  | .ok [.record caller, v, .record c] σ => match isRunningContext cx caller, split fs [] with
    | true, some (above, c', d', below) => match Nat.beq c c' with
      | true => returnValue d' below cx ag h k v
          (M.setSuspended σ c (.resumed c d :: .alg alg (pc + 1) L dst :: above))
      | false => stopHere alg pc L dst fs cx ag h k p (.stuck n%"execution context") σ
    | _, _ => stopHere alg pc L dst fs cx ag h k p (.stuck n%"execution context") σ
  | .ok _ σ => stopHere alg pc L dst fs cx ag h k p (.stuck n%"argument types") σ
  | .fail why σ => stopHere alg pc L dst fs cx ag h k p why σ

/-- `branch` -/
@[inline] def branchOn (skip : Nat) : Res M Bool → StepResult M H
  | .ok true σ => goOn alg pc L dst fs ag h k cx σ
  | .ok false σ => .next ⟨.alg alg (pc + 1 + skip) L dst :: fs, cx, ag, σ, h, k⟩
  | .fail why σ => stopHere alg pc L dst fs cx ag h k p why σ

/-- `next` -/
def nextOf (x r skip : Nat) (σ : M.Store) (rest : Value M) : StepResult M H :=
  match rest.visit with
  | some (some (v, rest)) => goOnWith alg pc (setLocal L r rest) dst fs cx ag h k x v σ
  | some none => .next ⟨.alg alg (pc + 1 + skip) L dst :: fs, cx, ag, σ, h, k⟩
  | none => stopHere alg pc L dst fs cx ag h k p (.stuck n%"not a List") σ

/-- `nextSuch` -/
def nextFound (skip : Nat) : Res M (Sought × Locals M) → StepResult M H
  | .ok (.found, L) σ => .next ⟨.alg alg (pc + 1) L dst :: fs, cx, ag, σ, h, k⟩
  | .ok (.nothing, L) σ => .next ⟨.alg alg (pc + 1 + skip) L dst :: fs, cx, ag, σ, h, k⟩
  | .ok (.more, L) σ => .next ⟨.alg alg pc L dst :: fs, cx, ag, σ, h, k⟩
  | .fail why σ => stopHere alg pc L dst fs cx ag h k p why σ

/-- `first` -/
def firstFound (skip : Nat) : Res M (Bool × Locals M) → StepResult M H
  | .ok (true, L) σ => .next ⟨.alg alg (pc + 1) L dst :: fs, cx, ag, σ, h, k⟩
  | .ok (false, L) σ => .next ⟨.alg alg (pc + 1 + skip) L dst :: fs, cx, ag, σ, h, k⟩
  | .fail why σ => stopHere alg pc L dst fs cx ag h k p why σ

/-- `search` -/
def searched (what : Search) (d x : Nat) : Res M (Option (Value M)) → StepResult M H
  | .ok found σ => match what.answer found with
    | some v => goOnWith alg pc (setFound L x found) dst fs cx ag h k d v σ
    | none => assertionFailed alg pc L dst fs cx ag h k p σ
  | .fail why σ => stopHere alg pc L dst fs cx ag h k p why σ

/-- `assert` -/
@[inline] def assertThat : Res M Bool → StepResult M H
  | .ok true σ => goOn alg pc L dst fs ag h k cx σ
  | .ok false σ => assertionFailed alg pc L dst fs cx ag h k p σ
  | .fail why σ => stopHere alg pc L dst fs cx ag h k p why σ

/-- Run one instruction. -/
def exec (H : HostOps M) (h : H.State) (E : Env M) (σ : M.Store) : Instr → StepResult M H
  | .eval d e => putIn alg pc L dst fs cx ag h k p d (eval E L e σ)
  | .setField r f e => putInField alg pc L dst fs cx ag h k p f (evalAll E L [r, e] σ)
  | .setElem l i e => putInList alg pc L dst fs cx ag h k p (evalAll E L [l, i, e] σ)
  | .act a args => actOn alg pc L dst fs cx ag h k p a E (evalArgs E L args σ)
  | .call d f args => callWith alg pc L dst fs cx ag k p E H h d f σ (evalArgs E L args σ)
  | .ret e => returned alg pc L dst fs cx ag h k p (eval E L e σ)
  | .returnIfAbrupt d e => unwrapped alg pc L dst fs cx ag h k p d (eval E L e σ)
  | .mustBeNormal d e => normalOnly alg pc L dst fs cx ag h k p d (eval E L e σ)
  | .jump skip => .next ⟨.alg alg (pc + 1 + skip) L dst :: fs, cx, ag, σ, h, k⟩
  | .loop back => .next ⟨.alg alg (pc - back) L dst :: fs, cx, ag, σ, h, k⟩
  | .branch t skip => branchOn alg pc L dst fs cx ag h k p skip (test E L t σ)
  | .next x r skip => nextOf alg pc L dst fs cx ag h k p x r skip σ (local? L r)
  | .nextSuch x r c skip => nextFound alg pc L dst fs cx ag h k p skip (seekNext E c x r mostInAStep L σ)
  | .first x r xs c skip => firstFound alg pc L dst fs cx ag h k p skip (lookForFirst E L x r xs c σ)
  | .search what d x xs c => searched alg pc L dst fs cx ag h k p what d x (lookFor E L what x xs c σ)
  | .assert t => assertThat alg pc L dst fs cx ag h k p (test E L t σ)
  | .resume d c v => resumeWith alg pc L dst fs cx ag h k p d (evalAll E L [c, v] σ)
  | .suspend d r v c => suspendWith alg pc L dst fs cx ag h k p d (evalAll E L [r, v, c] σ)
  | .unsupported what => stopHere alg pc L dst fs cx ag h k p (.unsupported what) σ

end

/-- What a step gives when a stop at a limit is a throw, where the implementation has an error for it. `k` is the number of steps with
this one. -/
@[inline] def seenByProgram (P : Program) (k : Nat) : StepResult M H → StepResult M H
  | .stop (.limit which) c => match limitError P which c with
    | some (e, σ, fs, d) => returnValue d fs c.context c.agent c.host k e σ
    | none => .stop (.limit which) c
  | r => r

/-- The instruction at a position of an algorithm. -/
@[inline] def fetch (P : Program) (alg : AlgId) (pc : Nat) : Option Line :=
  match P.def? alg with
  | some (.proc p) => item? p.code pc
  | _ => none

/-- Run the instruction the innermost activation is at. -/
@[inline] def runLine (P : Program) (H : HostOps M) (alg : AlgId) (pc : Nat) (L : Locals M) (dst : Nat)
    (fs : List (Frame M.toSorts)) (cx : List Ref) (ag : Ref) (σ : M.Store) (h : H.State) (k : Nat) :
    Option Line → StepResult M H
  | some ⟨p, i⟩ => seenByProgram P (k + 1) (exec alg pc L dst fs cx ag (k + 1) p H h ⟨P, fs, cx, ag⟩ σ i)
  | none => .stop (.stuck alg 0 n%"no instruction") ⟨.alg alg pc L dst :: fs, cx, ag, σ, h, k⟩

/-- One step of the machine (spec 011 FR5). -/
@[inline] def step (P : Program) (H : HostOps M) (c : Config M H) : StepResult M H :=
  match c with
  | ⟨.alg alg pc L dst :: fs, cx, ag, σ, h, k⟩ =>
    runLine P H alg pc L dst fs cx ag σ h k (fetch P alg pc)
  | ⟨fs, cx, ag, σ, h, k⟩ => .stop (.stuck 0 0 n%"nothing to run") ⟨fs, cx, ag, σ, h, k⟩

end Ecma.Machine
