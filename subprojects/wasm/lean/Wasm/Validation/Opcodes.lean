import Wasm.Algorithm
import Wasm.Validation.Correct

/-!
# The document's algorithm and the one that runs

`appendix/algorithm.rst` checks a flat sequence of opcodes with three stacks, and validation here goes through blocks with a stack for each. `Shows` says that the variables of the one have what the other has, and `is_the_rules` that
the algorithm accepts the opcodes of an expression, of the instructions that the document shows, exactly where the rules derive it (spec 016 FR16).
-/

namespace Wasm.Algorithm

open Wasm.Types
open Validation (V Invalid Stack instr instrs)

variable {α β : Type}

/-! ## What validation does, without its reasons -/

theorem toOption_bind {ε : Type} (x : Except ε α) (f : α → Except ε β) : (x >>= f).toOption = x.toOption.bind fun a => (f a).toOption := by cases x <;> rfl

/-- The type on top, which has to match this one, and the stack without it. -/
def popOf? (t : ValType) (st : Stack) : Option (ValType × Stack) := st.top.toOption.bind fun p => if matchesVal p.1 t then some p else none

def take? (st : Stack) (ts : List ValType) : Option Stack := (st.take ts).toOption

theorem matchesAll_append {as as' bs bs' : List ValType} (l : as.length = bs.length) : matchesAll (as ++ as') (bs ++ bs') = (matchesAll as bs && matchesAll as' bs') := by
  unfold matchesAll
  rw [List.length_append, List.length_append, List.zip_append l, List.all_append, l]
  have same : (bs.length + as'.length == bs.length + bs'.length) = (as'.length == bs'.length) := by
    rw [Bool.eq_iff_iff]; simp
  rw [same, beq_self_eq_true, Bool.true_and, Bool.and_left_comm]

theorem matchesAll_length {as bs : List ValType} (h : matchesAll as bs = true) : as.length = bs.length := by
  unfold matchesAll at h; simp at h; exact h.1

theorem take?_eq (st : Stack) (ts : List ValType) : take? st ts =
    if (ts.length - (st.vals.take ts.length).length = 0 ∨ st.unreachable = true) ∧ matchesAll (st.vals.take ts.length).reverse (ts.drop (ts.length - (st.vals.take ts.length).length)) = true then
      some { st with vals := st.vals.drop ts.length } else none := by
  unfold take? Stack.take
  simp only [List.length_reverse]
  split <;> rfl

theorem take?_nil (st : Stack) : take? st [] = some st := by rw [take?_eq]; simp [matchesAll]

/-- Types are taken from the top one by one. -/
theorem take?_snoc (st : Stack) (ts : List ValType) (t : ValType) : take? st (ts ++ [t]) = (popOf? t st).bind fun p => take? p.2 ts := by
  unfold popOf? Stack.top
  rw [take?_eq]
  cases v : st.vals with
  | nil =>
    by_cases u : st.unreachable = true
    · simp [u, take?_eq, matchesAll, matchesVal, Except.toOption, v]
    · simp [u, Except.toOption]
  | cons x xs =>
    have few : ts.length - (xs.take ts.length).length ≤ ts.length := Nat.sub_le _ _
    have same : ts.length + 1 - ((xs.take ts.length).length + 1) = ts.length - (xs.take ts.length).length := by omega
    have size : (ts ++ [t]).length = ts.length + 1 := by simp
    rw [size, List.take_succ_cons, List.length_cons, same, List.reverse_cons, List.drop_succ_cons, List.drop_append_of_le_length few, matchesAll_append (by simp; omega)]
    simp only [Except.toOption, Option.bind_some]
    have one : matchesAll [x] [t] = matchesVal x t := by simp [matchesAll]
    rw [one]
    by_cases m : matchesVal x t = true
    · simp [m, take?_eq]
    · simp [m]

/-! ## The variables and the stack -/

/-- The frames, with another flag in the one on top. -/
def flagged (u : Bool) : List CtrlFrame → List CtrlFrame
  | [] => []
  | f :: fs => { f with unreachable := u } :: fs

/-- The locals without these. -/
def undo (new : List Nat) (init : List Bool) : List Bool := new.foldl (fun init idx => init.set idx false) init

/-- The variables have what validation has: the context, the stack `st` of the innermost block, and below it the types on those around it. -/
structure Shows (K : Validation.Context) (s : State) (st : Stack) (below : List ValType) : Prop where
  return_types : K.results = some s.return_types
  types : s.types = K.types.toList
  locals : s.locals = K.locals.toList
  globals : s.globals = K.globals.toList
  funcs : s.funcs = K.funcs.toList.map fun f => .FUNC f.2.1 f.2.2
  tables : s.tables = K.tables.toList
  mems : s.mems = K.mems.toList
  tags : s.tags = K.tags.toList.map fun ts => .FUNC ts []
  labels : K.labels = s.ctrls.map label_types
  frame : ∃ f fs, s.ctrls = f :: fs ∧ f.val_height = below.length ∧ f.unreachable = st.unreachable
  vals : s.vals = st.vals ++ below
  inits : s.locals_init = st.inits.toList
  size : st.inits.size = K.locals.size
  shapes : ∀ x : Nat, K.types[x]?.bind expand = K.shapes[x]?
  sizes : K.shapes.size = K.types.size

/-- What is done in a block keeps what was there before it: the frames but for a flag, and the locals that are set are on the stack of those. -/
def Later (s₀ s : State) : Prop :=
  ∃ u new, s = { s₀ with vals := s.vals, locals_init := s.locals_init, inits := new ++ s₀.inits, ctrls := flagged u s₀.ctrls } ∧ undo new s.locals_init = s₀.locals_init

theorem undo_append (a b : List Nat) (init : List Bool) : undo (a ++ b) init = undo b (undo a init) := List.foldl_append ..

theorem flagged_twice (u v : Bool) (fs : List CtrlFrame) : flagged v (flagged u fs) = flagged v fs := by cases fs <;> rfl

theorem flagged_labels (u : Bool) (fs : List CtrlFrame) : (flagged u fs).map label_types = fs.map label_types := by cases fs <;> rfl

theorem Later.trans {a b c : State} (h : Later a b) (k : Later b c) : Later a c := by
  obtain ⟨u, new, e, r⟩ := h
  obtain ⟨v, new', e', r'⟩ := k
  refine ⟨v, new' ++ new, ?_, by rw [undo_append, r', r]⟩
  rw [e']
  rw [e]
  simp [flagged_twice]

/-- What comes of a check, and of a step of validation: both fail, or both give the same, and the variables have the stack. -/
inductive Agree (K : Validation.Context) (s₀ : State) (below : List ValType) : Except Unit (α × State) → Option (α × Stack) → Prop where
  | fail : Agree K s₀ below (.error ()) none
  | ok {a : α} {s : State} {st : Stack} : Shows K s st below → Later s₀ s → Agree K s₀ below (.ok (a, s)) (some (a, st))

variable {K : Validation.Context} {s s₀ : State} {st : Stack} {below : List ValType}

theorem run_bind (x : Check α) (f : α → Check β) (s : State) : (x >>= f) s = (x s).bind fun p => f p.1 p.2 := rfl

theorem Agree.bind {x : Check α} {f : α → Check β} {v : Option (α × Stack)} {g : α × Stack → Option (β × Stack)} (h : Agree K s₀ below (x s₀) v)
    (k : ∀ a s st, Shows K s st below → Agree K s below (f a s) (g (a, st))) : Agree K s₀ below ((x >>= f) s₀) (v.bind g) := by
  rw [run_bind]
  generalize x s₀ = r at h
  cases h with
  | fail => exact .fail
  | @ok a s st h l =>
    have := k a s st h
    show Agree K s₀ below (f a s) (g (a, st))
    generalize f a s = r at this
    generalize g (a, st) = o at this
    cases this with
    | fail => exact .fail
    | ok h' l' => exact .ok h' (l.trans l')

/-- The frame is there, so a state with other values, locals and flag has them. -/
theorem Shows.frame_top (h : Shows K s st below) : ∃ f fs, s.ctrls = f :: fs ∧ f.val_height = below.length ∧ f.unreachable = st.unreachable ∧ s.ctrls.head? = some f := by
  obtain ⟨f, fs, e, a, b⟩ := h.frame; exact ⟨f, fs, e, a, b, by rw [e]; rfl⟩

theorem flagged_same {u : Bool} {fs : List CtrlFrame} (h : ∃ f gs, fs = f :: gs ∧ f.unreachable = u) : flagged u fs = fs := by obtain ⟨f, gs, rfl, rfl⟩ := h; rfl

theorem later_vals (h : Shows K s st below) (vs : List ValType) : Later s { s with vals := vs } := by
  obtain ⟨f, fs, e, _, _⟩ := h.frame
  exact ⟨f.unreachable, [], by rw [flagged_same ⟨f, fs, e, rfl⟩]; rfl, rfl⟩

theorem Shows.vals_ (h : Shows K s st below) (vs : List ValType) : Shows K { s with vals := vs ++ below } { st with vals := vs } below := { h with vals := rfl }

/-- The same variables with other values on the stack of the block. -/
theorem agree_vals (h : Shows K s st below) (a : α) (vs : List ValType) : Agree K s below (.ok (a, { s with vals := vs ++ below })) (some (a, { st with vals := vs })) := .ok (h.vals_ vs) (later_vals h _)

/-- Nothing is changed. -/
theorem agree_same (h : Shows K s st below) (a : α) : Agree K s below (.ok (a, s)) (some (a, st)) := by
  have := agree_vals h a st.vals
  rwa [← h.vals] at this

theorem agree_pure (h : Shows K s st below) (a : α) : Agree K s below ((pure a : Check α) s) (some (a, st)) := agree_same h a

theorem agree_given (h : Shows K s st below) (o : Option α) : Agree K s below (given o s) (o.map (·, st)) := by
  cases o with
  | none => exact .fail
  | some a => exact agree_same h a

theorem agree_error (h : Shows K s st below) (b : Bool) : Agree K s below (error_if b s) (if b then none else some ((), st)) := by
  cases b with
  | true => exact .fail
  | false => exact agree_same h ()

/-- What is read from the variables. -/
theorem agree_get {f : State → Check β} {o : Option (β × Stack)} (k : Agree K s below (f s s) o) : Agree K s below ((get >>= f) s) o := k

/-! ## Values -/

/-- spec 016 FR16: **popping a value** takes the type on top, `Bot` where the block has none and what is left of it is unreachable. -/
theorem agree_pop (h : Shows K s st below) : Agree K s below (pop_val s) st.top.toOption := by
  obtain ⟨f, fs, e, height, u, t⟩ := h.frame_top
  unfold pop_val top
  rw [run_bind, run_bind]
  simp only [get, getThe, MonadStateOf.get, StateT.get, pure, Except.pure, Except.bind, t, given, StateT.pure, height, u, run_bind]
  unfold Stack.top
  cases v : st.vals with
  | nil =>
    have len : s.vals.length = below.length := by rw [h.vals, v, List.nil_append]
    by_cases w : st.unreachable = true
    · simp only [len, w, decide_true, Bool.and_self, ite_true]
      exact agree_same h _
    · simp only [len, w, decide_true, Bool.and_false, Bool.false_eq_true, ite_false]
      exact .fail
  | cons x xs =>
    have e' : s.vals = x :: (xs ++ below) := by rw [h.vals, v]; rfl
    have len : ¬(xs.length + below.length + 1 = below.length) := by omega
    simp only [e', List.length_cons, List.length_append, len, decide_false, Bool.false_and, Bool.false_eq_true, ite_false, error_if, List.head?_cons, List.tail_cons]
    exact agree_vals h x xs

/-- Two steps of validation that say the same. -/
theorem Agree.to {r : Except Unit (α × State)} {a b : Option (α × Stack)} (h : Agree K s₀ below r a) (e : a = b) : Agree K s₀ below r b := e ▸ h

/-- spec 016 FR16: and one of a type that is expected. -/
theorem agree_pop_of {c : Checks} (right : c.matches_val = matchesVal) (h : Shows K s st below) (t : ValType) : Agree K s below (pop_val_of c t s) (popOf? t st) := by
  refine (Agree.bind (g := fun p => (if !matchesVal p.1 t then none else some ((), p.2)).bind fun q => some (p.1, q.2)) (agree_pop h) fun a s' st' h' => ?_).to ?_
  · rw [right]
    exact Agree.bind (agree_error h' _) fun _ _ _ h'' => agree_pure h'' a
  · unfold popOf?
    cases st.top with
    | error _ => rfl
    | ok p => simp only [Except.toOption, Option.bind_some]; cases matchesVal p.1 t <;> rfl

/-- spec 016 FR16: a reference on top; "if (actual = Bot) return Ref(Bot, false)". -/
theorem agree_pop_ref (h : Shows K s st below) : Agree K s below (pop_ref s) st.topRef.toOption := by
  unfold pop_ref
  refine (Agree.bind (g := fun p => match p.1 with | .REF n ht => some (.REF n ht, p.2) | .BOT => some (.REF none .BOT, p.2) | _ => none) (agree_pop h) fun a s' st' h' => ?_).to ?_
  · cases a with
    | REF n ht => exact agree_pure h' _
    | BOT => exact agree_pure h' _
    | _ => exact .fail
  · unfold Stack.topRef
    cases st.top with
    | error _ => rfl
    | ok p => obtain ⟨t, st'⟩ := p; cases t <;> rfl

/-- spec 016 FR16: **pushing a value** puts its type on top. -/
theorem agree_push (h : Shows K s st below) (t : ValType) : Agree K s below (push_val t s) (some ((), st.give [t])) := by
  have := agree_vals h () (t :: st.vals)
  rwa [List.cons_append, ← h.vals] at this

theorem give_cons (st : Stack) (t : ValType) (ts : List ValType) : st.give (t :: ts) = (st.give [t]).give ts := rfl

theorem agree_push_vals : ∀ (ts : List ValType) {s : State} {st : Stack}, Shows K s st below → Agree K s below (push_vals ts s) (some ((), st.give ts))
  | [], _, _, h => agree_same h ()
  | t :: ts, s, _, h => (Agree.bind (g := fun p => some ((), p.2.give ts)) (agree_push h t) fun _ _ _ h' => agree_push_vals ts h' : Agree K s below ((push_val t >>= fun _ => push_vals ts) s) _)

/-- The types that are taken for some that are expected, from the last one on. -/
def popAll? : List ValType → Stack → Option (List ValType × Stack)
  | [], st => some ([], st)
  | t :: ts, st => (popOf? t st).bind fun p => (popAll? ts p.2).map fun q => (p.1 :: q.1, q.2)

theorem agree_pops {c : Checks} (right : c.matches_val = matchesVal) : ∀ (ts : List ValType) {s : State} {st : Stack}, Shows K s st below → Agree K s below (ts.mapM (pop_val_of c) s) (popAll? ts st)
  | [], _, _, h => agree_same h []
  | t :: ts, s, st, h => by
    rw [List.mapM_cons]
    refine (Agree.bind (agree_pop_of right h t) (g := fun p => (popAll? ts p.2).bind fun q => some (p.1 :: q.1, q.2)) fun a _ _ h' => Agree.bind (agree_pops right ts h') fun _ _ _ h'' => agree_pure h'' _).to ?_
    show _ = (popOf? t st).bind fun p => (popAll? ts p.2).map fun q => (p.1 :: q.1, q.2)
    exact Option.bind_congr fun p _ => by generalize popAll? ts p.2 = o; cases o <;> rfl

theorem popAll?_reverse : ∀ (rs : List ValType) (st : Stack), (popAll? rs st).map (·.2) = take? st rs.reverse
  | [], st => (take?_nil st).symm
  | t :: rs, st => by
    rw [List.reverse_cons, take?_snoc, popAll?, Option.map_bind]
    refine Option.bind_congr fun p _ => ?_
    rw [← popAll?_reverse rs p.2, Function.comp_apply, Option.map_map]; rfl

theorem popAll?_eq (ts : List ValType) (st : Stack) : (popAll? ts.reverse st).map (·.2) = take? st ts := by rw [popAll?_reverse, List.reverse_reverse]

/-- spec 016 FR16: **popping some values** takes operands for all of these types. Only where what was popped is used again does it matter what that was. -/
theorem agree_pop_vals {c : Checks} (right : c.matches_val = matchesVal) (h : Shows K s st below) (ts : List ValType) {f : List ValType → Check β} {g : Stack → Option (β × Stack)}
    (k : ∀ us s' st', Shows K s' st' below → Agree K s' below (f us s') (g st')) : Agree K s below ((pop_vals c ts >>= f) s) ((take? st ts).bind g) := by
  rw [← popAll?_eq, Option.bind_map]
  unfold pop_vals
  rw [bind_assoc]
  refine Agree.bind (agree_pops right ts.reverse h) fun us s' st' h' => ?_
  exact Agree.bind (g := fun p => g p.2) (agree_pure h' us.reverse) fun _ _ _ h'' => k _ _ _ h''

/-! ## Labels, and code that nothing reaches -/

theorem agree_label (h : Shows K s st below) (n : Nat) : Agree K s below (label n s) (K.labels[n]?.map (·, st)) := by
  refine (Agree.bind (g := fun p => some (label_types p.1, p.2)) (agree_given h s.ctrls[n]?) fun f _ _ h' => agree_pure h' _ : Agree K s below ((given s.ctrls[n]? >>= fun f => pure (label_types f)) s) _).to ?_
  rw [h.labels, List.getElem?_map]
  cases s.ctrls[n]? <;> rfl

/-- spec 016 FR16: **the rest of the block is unreachable.** "All existing operand types are purged from the value stack", which are those of the block. -/
theorem agree_unreachable (h : Shows K s st below) : Agree K s below (unreachable s) (some ((), st.cut)) := by
  obtain ⟨f, fs, e, height, u, t⟩ := h.frame_top
  have run : unreachable s = .ok ((), { s with vals := s.vals.drop (s.vals.length - f.val_height), ctrls := { f with unreachable := true } :: s.ctrls.tail }) := by
    unfold unreachable top
    rw [run_bind, run_bind]
    simp only [get, getThe, MonadStateOf.get, StateT.get, pure, Except.pure, Except.bind, t, given, StateT.pure]; rfl
  have vals : s.vals.drop (s.vals.length - f.val_height) = below := by rw [h.vals, height, List.length_append, Nat.add_sub_cancel, List.drop_left]
  have ctrls : ({ f with unreachable := true } : CtrlFrame) :: s.ctrls.tail = flagged true s.ctrls := by rw [e]; rfl
  rw [run, vals, ctrls]
  refine .ok { h with vals := rfl, labels := by rw [flagged_labels]; exact h.labels, frame := ?_ } ⟨true, [], rfl, rfl⟩
  rw [e]; exact ⟨_, fs, rfl, height, rfl⟩

/-! ## Entering a block and leaving it -/

/-- The variables behind `push_ctrl`. -/
abbrev entered (s : State) (op : Origin) (ts us : List ValType) : State := { s with vals := ts.reverse ++ s.vals, ctrls := ⟨op, ts, us, s.vals.length, s.inits.length, false⟩ :: s.ctrls }

theorem push_vals_run : ∀ (ts : List ValType) (s : State), push_vals ts s = .ok ((), { s with vals := ts.reverse ++ s.vals })
  | [], _ => rfl
  | t :: ts, s => by
    show push_vals ts { s with vals := t :: s.vals } = _
    rw [push_vals_run ts]; simp

/-- Values that are pushed stand on the stack. -/
theorem pushed (h : Shows K s st below) (ts : List ValType) : Shows K { s with vals := ts.reverse ++ s.vals } (st.give ts) below ∧ Later s { s with vals := ts.reverse ++ s.vals } := by
  have := agree_push_vals ts h
  rw [push_vals_run] at this
  cases this with | ok h l => exact ⟨h, l⟩

theorem push_ctrl_run (op : Origin) (ts us : List ValType) (s : State) : push_ctrl op ts us s = .ok ((), entered s op ts us) := push_vals_run ts _

/-- The context in a block: its label is there. -/
abbrev inside (K : Validation.Context) (op : Origin) (ts us : List ValType) : Validation.Context := { K with labels := (if op = .loop then ts else us) :: K.labels }

/-- The stack that a block begins with. -/
abbrev fresh (ts : List ValType) (st : Stack) : Stack := { vals := ts.reverse, inits := st.inits }

theorem Shows.enter (h : Shows K s st below) (op : Origin) (ts us : List ValType) : Shows (inside K op ts us) (entered s op ts us) (fresh ts st) (st.vals ++ below) :=
  { h with
    labels := by rw [List.map_cons, ← h.labels]; rfl
    frame := ⟨_, _, rfl, by rw [h.vals], rfl⟩
    vals := by show ts.reverse ++ s.vals = _; rw [h.vals] }

theorem finish?_eq (st : Stack) (ts : List ValType) : (st.finish ts).toOption = (take? st ts).bind fun st => if st.vals.isEmpty then some () else none := by
  unfold Stack.finish take?
  rw [toOption_bind]
  exact Option.bind_congr fun st _ => by cases st.vals.isEmpty <;> rfl

/-- spec 016 FR16: **a block ends** where its results are on the stack and nothing else of it. What comes behind it has the variables from before the block. -/
theorem pop_ctrl_eq {c : Checks} (right : c.matches_val = matchesVal) {s s' : State} {op : Origin} {ts us : List ValType} {K : Validation.Context} {st : Stack} (h : Shows K s' st s.vals) (l : Later (entered s op ts us) s') :
    ∃ u, pop_ctrl c s' = if (st.finish us).toOption.isSome then .ok (⟨op, ts, us, s.vals.length, s.inits.length, u⟩, s) else .error () := by
  obtain ⟨u, new, e, undone⟩ := l
  refine ⟨u, ?_⟩
  have ctrls : s'.ctrls = ⟨op, ts, us, s.vals.length, s.inits.length, u⟩ :: s.ctrls := by rw [e]; rfl
  have t : s'.ctrls.head? = some ⟨op, ts, us, s.vals.length, s.inits.length, u⟩ := by rw [ctrls]; rfl
  rw [finish?_eq]
  -- What is behind the results.
  let rest : Check CtrlFrame := get >>= fun s₁ => error_if (s₁.vals.length ≠ s.vals.length) >>= fun _ => reset_locals s.inits.length >>= fun _ => (modify fun s => { s with ctrls := s.ctrls.tail }) >>= fun _ =>
      pure ⟨op, ts, us, s.vals.length, s.inits.length, u⟩
  have run : pop_ctrl c s' = (pop_vals c us >>= fun _ => rest) s' := by
    unfold pop_ctrl top
    simp only [bind_assoc]
    rw [run_bind]
    simp only [get, getThe, MonadStateOf.get, StateT.get, pure, Except.pure, Except.bind, run_bind, t, given, StateT.pure]
    rfl
  rw [run, run_bind]
  have popped := agree_pops right us.reverse h
  have shown : pop_vals c us s' = (us.reverse.mapM (pop_val_of c) s').bind fun p => .ok (p.1.reverse, p.2) := rfl
  rw [shown, ← popAll?_eq, Option.bind_map]
  generalize us.reverse.mapM (pop_val_of c) s' = r at popped
  generalize popAll? us.reverse st = o at popped
  cases popped with
  | fail => rfl
  | @ok a s₁ st₁ h₁ l₁ =>
    show rest s₁ = if (if st₁.vals.isEmpty then some () else none).isSome then _ else _
    -- The frame, and the locals that were set in the block, are as they were.
    obtain ⟨v, more, e₁, undone₁⟩ := l₁
    have inits₁ : s₁.inits = (more ++ new) ++ s.inits := by rw [e₁, e, List.append_assoc]
    have undone₂ : undo (more ++ new) s₁.locals_init = s.locals_init := by rw [undo_append, undone₁]; exact undone
    have ctrls₁ : s₁.ctrls.tail = s.ctrls := by rw [e₁]; show (flagged v s'.ctrls).tail = _; rw [ctrls]; rfl
    have vals₁ : s₁.vals = st₁.vals ++ s.vals := h₁.vals
    cases w : st₁.vals with
    | cons x xs =>
      have : ¬s₁.vals.length = s.vals.length := by rw [vals₁, w]; simp; omega
      show (error_if (decide (s₁.vals.length ≠ s.vals.length)) s₁).bind _ = _
      rw [decide_eq_true this]; rfl
    | nil =>
      have back : { s₁ with inits := s₁.inits.drop (s₁.inits.length - s.inits.length), locals_init := undo (s₁.inits.take (s₁.inits.length - s.inits.length)) s₁.locals_init, ctrls := s₁.ctrls.tail } = s := by
        have n : s₁.inits.length - s.inits.length = (more ++ new).length := by rw [inits₁, List.length_append]; omega
        rw [n, inits₁, List.drop_left, List.take_left, undone₂, ctrls₁, vals₁, w, List.nil_append]
        rw [e₁, e]
      show (error_if (decide (s₁.vals.length ≠ s.vals.length)) s₁).bind _ = _
      rw [decide_eq_false (by rw [vals₁, w]; simp)]
      show Except.ok (_, { s₁ with inits := _, locals_init := _, ctrls := _ }) = _
      exact congrArg (fun s => Except.ok (_, s)) back

/-- What comes behind a block has the variables from before it. -/
theorem agree_leave (h : Shows K s st below) {op : Origin} {ts us : List ValType} {K' : Validation.Context} {s' : State} {st' : Stack} {c : Checks} (right : c.matches_val = matchesVal) (h' : Shows K' s' st' (st.vals ++ below))
    (l : Later (entered s op ts us) s') {f : CtrlFrame → Check β} {g : Option (β × Stack)} (k : ∀ u, Agree K s below (f ⟨op, ts, us, s.vals.length, s.inits.length, u⟩ s) g) :
    Agree K s below ((pop_ctrl c >>= f) s') ((st'.finish us).toOption.bind fun _ => g) := by
  obtain ⟨u, e⟩ := pop_ctrl_eq right (h.vals ▸ h') l
  rw [run_bind, e]
  cases (st'.finish us).toOption with
  | none => exact .fail
  | some _ => exact k u

/-! ## The instructions that the document shows -/

/-- The checks that validation has. A type is closed when it is found valid, so what is asked of it has been asked. -/
def checks : Checks := ⟨fun _ => true, fun _ => true, matchesVal, matchesVal⟩

/-- spec 016 FR16: the algorithm assumes that there are checks of types, and these say what the rules say. -/
theorem checks_right {C : Wasm.Context} {cs : List DefType} (r : Validation.Ready C cs) : Checks.Right ⟨fun _ => true, fun _ => true, matchesVal, matchesVal⟩ C (Validation.ClosedVal C cs) where
  val t h := ⟨fun _ => Validation.ClosedVal.ok h, fun _ => rfl⟩
  ref t h := ⟨fun _ => by obtain ⟨n, ht⟩ := t; exact .mk (Validation.Closed.ok h), fun _ => rfl⟩
  vals _ _ h k := Validation.matches_iff r h k
  refs _ _ h k := Validation.matches_iff r h k

/-- The opcode of an instruction that the document shows, with its heap types closed. Blocks have several (`Opcodes`). -/
def opcode? (K : Validation.Context) : Instr → Option Opcode
  | .BINOP .I32 (op : BinOp.Inn .I32) => if op = .ADD then some .i32_add else none
  | .DROP => some .drop
  | .SELECT none => some .select
  | .SELECT (some [t]) => (closeVal K.types t).map .select_t
  | .REF_IS_NULL => some .ref_is_null
  | .REF_AS_NON_NULL => some .ref_as_non_null
  | .REF_TEST rt => (closeRef K.types rt).map .ref_test
  | .LOCAL_GET x => some (.local_get x.toNat)
  | .LOCAL_SET x => some (.local_set x.toNat)
  | .UNREACHABLE => some .unreachable
  | .BR l => some (.br l.toNat)
  | .BR_IF l => some (.br_if l.toNat)
  | .BR_TABLE ls l => some (.br_table (ls.map (·.toNat)) l.toNat)
  | .BR_ON_NULL l => some (.br_on_null l.toNat)
  | .BR_ON_CAST l rt_1 rt_2 => (closeRef K.types rt_1).bind fun rt_1 => (closeRef K.types rt_2).map fun rt_2 => .br_on_cast l.toNat rt_1 rt_2
  | .RETURN => some .return_
  | .CALL_REF tu => some (.call_ref (Validation.useIndex tu).toNat)
  | .RETURN_CALL_REF tu => some (.return_call_ref (Validation.useIndex tu).toNat)
  | .STRUCT_NEW x => some (.struct_new x.toNat)
  | .STRUCT_SET x i => some (.struct_set x.toNat i.toNat)
  | .THROW x => some (.throw_ x.toNat)
  | _ => none

/-- What a step of validation gives, without its reason. -/
abbrev step? (K : Validation.Context) (i : Instr) (st : Stack) : Option (Unit × Stack) := (instr K i st).toOption.map fun st => ((), st)

/-- The algorithm says of an opcode what validation says of its instruction. -/
def Same (i : Instr) : Prop := ∀ {K : Validation.Context} {s : State} {st : Stack} {below : List ValType} {op : Opcode}, Validation.Written i → Shows K s st below → opcode? K i = some op → Agree K s below (validate checks op s) (step? K i st)

theorem look? {what : String} {xs : Array α} {x : Idx} : (Validation.look what xs x).toOption = xs[x.toNat]? := by unfold Validation.look; cases xs[x.toNat]? <;> rfl

theorem step?_take {i : Instr} {st : Stack} {ts us : List ValType} (run : instr K i st = (st.take ts >>= fun st => pure (st.give us))) : step? K i st = (take? st ts).bind fun st => some ((), st.give us) := by
  unfold step? take?
  rw [run, toOption_bind, Option.map_bind]
  exact Option.bind_congr fun _ _ => rfl

theorem take?_append (st : Stack) (ts us : List ValType) : take? st (ts ++ us) = (take? st us).bind fun st => take? st ts := by
  have all : ∀ (rs : List ValType) (st : Stack), take? st (ts ++ rs.reverse) = (take? st rs.reverse).bind fun st => take? st ts := by
    intro rs
    induction rs with
    | nil => intro st; rw [List.reverse_nil, take?_nil, List.append_nil]; rfl
    | cons t rs ih =>
      intro st
      rw [List.reverse_cons, ← List.append_assoc, take?_snoc, take?_snoc, Option.bind_assoc]
      exact Option.bind_congr fun p _ => ih p.2
  simpa using all us.reverse st

/-- Behind a branch nothing of the stack is left, whatever was taken before. -/
theorem take?_cut {st st' : Stack} {ts : List ValType} (h : take? st ts = some st') : st'.cut = st.cut := by
  rw [take?_eq] at h
  split at h
  · cases h; rfl
  · cases h

/-- An error that is asked for before the rest. -/
theorem agree_unless (b : Bool) {f : Unit → Check β} {g : Option (β × Stack)} (k : b = false → Agree K s below (f () s) g) : Agree K s below ((error_if b >>= f) s) (if b then none else g) := by
  cases b with
  | true => exact .fail
  | false => exact k rfl

/-- What has to be there. -/
theorem agree_there (o : Option α) {f : α → Check β} {g : α → Option (β × Stack)} (k : ∀ a, o = some a → Agree K s below (f a s) (g a)) : Agree K s below ((given o >>= f) s) (o.bind g) := by
  cases o with
  | none => exact .fail
  | some a => exact k a rfl

/-- One value is taken. -/
theorem agree_take_one (h : Shows K s st below) (t : ValType) {f : ValType → Check β} {g : Stack → Option (β × Stack)} (k : ∀ u s' st', Shows K s' st' below → Agree K s' below (f u s') (g st')) :
    Agree K s below ((pop_val_of checks t >>= f) s) ((take? st [t]).bind g) := by
  refine (Agree.bind (g := fun p => g p.2) (agree_pop_of (c := checks) rfl h t) fun u _ _ h' => k u _ _ h').to ?_
  rw [show [t] = [] ++ [t] from rfl, take?_snoc, Option.bind_assoc]
  exact Option.bind_congr fun p _ => by rw [take?_nil]; rfl

/-! ### One by one -/

theorem same_drop : Same .DROP := by
  intro K s st below op _ h e
  cases e
  refine (Agree.bind (g := fun p => some ((), p.2)) (agree_pop h) fun _ _ _ h' => agree_pure h' ()).to ?_
  show _ = ((st.top >>= fun p => pure p.2).toOption).map _
  rw [toOption_bind, Option.map_bind]
  exact Option.bind_congr fun _ _ => rfl

theorem same_unreachable : Same .UNREACHABLE := by
  intro K s st below op _ h e
  cases e; exact agree_unreachable h

theorem same_add : Same (.BINOP .I32 (BinOp.Inn.ADD : BinOp.Inn .I32)) := by
  intro K s st below op _ h e
  cases e
  refine (agree_take_one h .I32 (g := fun st => (take? st [.I32]).bind fun st => some ((), st.give [.I32])) fun _ _ _ h' => agree_take_one h' .I32 fun _ _ _ h'' => agree_push h'' .I32).to ?_
  rw [step?_take (ts := [.I32, .I32]) (us := [.I32]) rfl, show [ValType.I32, .I32] = [.I32] ++ [.I32] from rfl, take?_append, Option.bind_assoc]

theorem valtype_of {t t' : ValType} (e : closeVal K.types t = some t') : Validation.valtype K t = .ok t' := by
  unfold Validation.valtype Validation.heaptype
  cases t with
  | REF n ht =>
    obtain ⟨ht', e', rfl⟩ := Option.map_eq_some_iff.mp (show (closeHeap K.types ht).map (ValType.REF n) = some t' from e)
    simp only [e']; rfl
  | _ => cases e; rfl

theorem reftype_of {rt rt' : RefType} (e : closeRef K.types rt = some rt') : Validation.reftype K rt = .ok rt' := by
  obtain ⟨ht', e', rfl⟩ := Option.map_eq_some_iff.mp (show (closeHeap K.types rt.heaptype).map (RefType.REF rt.null?) = some rt' from e)
  unfold Validation.reftype Validation.heaptype
  simp only [e']; rfl

theorem same_select_t (t : ValType) : Same (.SELECT (some [t])) := by
  intro K s st below op _ h e
  obtain ⟨t', e', rfl⟩ := Option.map_eq_some_iff.mp e
  refine (agree_take_one h .I32 (g := fun st => (take? st [t']).bind fun st => (take? st [t']).bind fun st => some ((), st.give [t'])) fun _ _ _ h' => agree_take_one h' t' fun _ _ _ h'' => agree_take_one h'' t' fun _ _ _ h₃ => agree_push h₃ t').to ?_
  have run : instr K (.SELECT (some [t])) st = (st.take [t', t', .I32] >>= fun st => pure (st.give [t'])) := by
    show (Validation.valtype K t >>= fun t => st.take [t, t, .I32] >>= fun st => pure (st.give [t])) = _
    rw [valtype_of e']; rfl
  rw [step?_take run, show [t', t', ValType.I32] = [t'] ++ ([t'] ++ [.I32]) from rfl, take?_append, take?_append, Option.bind_assoc, Option.bind_assoc]

theorem toOption_if {p : Prop} [Decidable p] (a : α) (why : Invalid) : (if p then pure a else throw why : V α).toOption = if p then some a else none := by split <;> rfl

/-- What `select` leaves of two values. -/
def chosen (t1 t2 : ValType) (st : Stack) : Option Stack :=
  if is_num t1 && is_num t2 || is_vec t1 && is_vec t2 then if t1 ≠ t2 && t1 ≠ .BOT && t2 ≠ .BOT then none else some (st.give [if t1 = .BOT then t2 else t1]) else none

theorem chosen_eq (t1 t2 : ValType) (st : Stack) : chosen t1 t2 st =
    if (match t2 with | .REF _ _ => false | _ => true) = true ∧ (match t1 with | .REF _ _ => false | _ => true) = true ∧ (t2 = t1 ∨ t2 = .BOT ∨ t1 = .BOT) then some (st.give [if t2 = .BOT then t1 else t2]) else none := by
  cases t1 <;> cases t2 <;> simp [chosen, is_num, is_vec]

theorem same_select : Same (.SELECT none) := by
  intro K s st below op _ h e
  cases e
  refine (agree_take_one h .I32 (g := fun st => st.top.toOption.bind fun p => p.2.top.toOption.bind fun q => (chosen p.1 q.1 q.2).map fun st => ((), st)) fun _ _ _ h' => Agree.bind (g := fun p => p.2.top.toOption.bind fun q =>
    (chosen p.1 q.1 q.2).map fun st => ((), st)) (agree_pop h') fun t1 _ _ h₂ => Agree.bind (g := fun q => (chosen t1 q.1 q.2).map fun st => ((), st)) (agree_pop h₂) fun t2 _ st' h₃ => ?_).to ?_
  · refine (agree_unless _ (g := if t1 ≠ t2 && t1 ≠ .BOT && t2 ≠ .BOT then none else some ((), st'.give [if t1 = .BOT then t2 else t1])) fun _ => agree_unless _ fun _ => agree_push h₃ _).to ?_
    unfold chosen
    cases is_num t1 && is_num t2 || is_vec t1 && is_vec t2 with
    | false => rfl
    | true => simp only [Bool.not_true, Bool.false_eq_true, ite_false, ite_true]; split <;> rfl
  · show _ = ((st.take [.I32] >>= fun st => st.top >>= fun p => p.2.top >>= fun q => _).toOption).map _
    simp only [toOption_bind, Option.map_bind]
    refine Option.bind_congr fun st₁ _ => ?_
    simp only [Function.comp_apply, Option.map_bind]
    refine Option.bind_congr fun p _ => ?_
    simp only [Function.comp_apply, Option.map_bind]
    refine Option.bind_congr fun q _ => ?_
    rw [chosen_eq]
    simp only [Function.comp_apply]
    refine congrArg (Option.map _) ?_
    exact (toOption_if _ _).symm

theorem same_ref_is_null : Same .REF_IS_NULL := by
  intro K s st below op _ h e
  cases e
  refine (Agree.bind (g := fun p => some ((), p.2.give [.I32])) (agree_pop_ref h) fun _ _ _ h' => agree_push h' .I32).to ?_
  show _ = ((st.topRef >>= fun p => pure (p.2.give [.I32])).toOption).map _
  rw [toOption_bind, Option.map_bind]
  exact Option.bind_congr fun _ _ => rfl

theorem same_ref_as_non_null : Same .REF_AS_NON_NULL := by
  intro K s st below op _ h e
  cases e
  refine (Agree.bind (g := fun p => some ((), p.2.give [.REF none p.1.heaptype])) (agree_pop_ref h) fun _ _ _ h' => agree_push h' _).to ?_
  show _ = ((st.topRef >>= fun p => pure (p.2.give [.REF none p.1.heaptype])).toOption).map _
  rw [toOption_bind, Option.map_bind]
  exact Option.bind_congr fun _ _ => rfl

/-- The top of a type's hierarchy is found in the same way, if it has one. -/
theorem top_heap_type_eq {ht t : HeapType} (e : top_heap_type ht = some t) : Validation.topOf ht = t := by
  cases ht with
  | DEF rt n =>
    obtain ⟨ct, e', rfl⟩ := Option.map_eq_some_iff.mp (show (expand ⟨rt, n⟩).map (fun t => if is_struct t || is_array t then HeapType.ANY else HeapType.FUNC) = some t from e)
    cases ct <;> simp [Validation.topOf, isAny, isFunc, e', is_struct, is_array]
  | _ => cases e <;> rfl

/-- A step of validation in parts: the first one, and what comes behind it. -/
theorem step?_bind {i : Instr} {st : Stack} {x : V α} {f : α → V Stack} (run : instr K i st = (x >>= f)) : step? K i st = x.toOption.bind fun a => (f a).toOption.map fun st => ((), st) := by
  unfold step?; rw [run, toOption_bind, Option.map_bind]; rfl

theorem same_local_get (x : LocalIdx) : Same (.LOCAL_GET x) := by
  intro K s st below op _ h e
  cases e
  show Agree K s below ((get_local x.toNat >>= fun _ => get >>= fun s => given s.locals[x.toNat]? >>= push_val) s) _
  rw [step?_bind (x := Validation.look "local" K.locals x) (f := fun t => if (st.inits[x.toNat]?).getD false then pure (st.give [t]) else throw (.uninitialized x.toNat)) rfl, look?]
  have both : st.inits[x.toNat]? = none ↔ K.locals[x.toNat]? = none := by rw [Array.getElem?_eq_none_iff, Array.getElem?_eq_none_iff, h.size]
  refine (Agree.bind (g := fun p => (K.locals[x.toNat]?).bind fun t => some ((), p.2.give [t])) (v := (st.inits[x.toNat]?).bind fun b => if !b then none else some ((), st)) ?_ fun _ s' st' h' => agree_get ?_).to ?_
  · refine (agree_there (s := s) s.locals_init[x.toNat]? (g := fun b => if !b then none else some ((), st)) (f := fun b => error_if (!b)) fun b _ => agree_error h _ : Agree K s below ((given s.locals_init[x.toNat]? >>= fun b => error_if (!b)) s) _).to ?_
    rw [h.inits, Array.getElem?_toList]
  · refine (agree_there s'.locals[x.toNat]? (g := fun t => some ((), st'.give [t])) fun t _ => agree_push h' t).to ?_
    rw [h'.locals, Array.getElem?_toList]
  · cases i : st.inits[x.toNat]? with
    | none => rw [both.mp i]; rfl
    | some b => cases l : K.locals[x.toNat]? with
      | none => rw [both.mpr l] at i; cases i
      | some t => cases b <;> rfl

theorem set_same {xs : List Bool} {i : Nat} {b : Bool} (e : xs[i]? = some b) : (xs.set i true).set i b = xs := by
  apply List.ext_getElem?
  intro j
  by_cases same : i = j
  · subst same
    have l := (List.getElem?_eq_some_iff.mp e).1
    rw [List.getElem?_set_self (by simpa using l), e]
  · rw [List.getElem?_set_ne same, List.getElem?_set_ne same]

theorem same_local_set (x : LocalIdx) : Same (.LOCAL_SET x) := by
  intro K s st below op _ h e
  cases e
  show Agree K s below ((get >>= fun s => given s.locals[x.toNat]? >>= fun t => pop_val_of checks t >>= fun _ => set_local x.toNat) s) _
  have run : instr K (.LOCAL_SET x) st = (Validation.look "local" K.locals x >>= fun t => st.take [t] >>= fun st => pure { st with inits := st.inits.setIfInBounds x.toNat true }) := by
    show (Validation.setLocal K x st >>= fun p => pure p.2) = _
    unfold Validation.setLocal
    simp only [bind_assoc]; rfl
  rw [step?_bind run, look?]
  refine agree_get ((agree_there s.locals[x.toNat]? (g := fun t => (take? st [t]).bind fun st => some ((), { st with inits := st.inits.setIfInBounds x.toNat true })) fun t there => agree_take_one h t fun _ s' st' h' => ?_).to ?_)
  · -- The local is there, so it has a place among those that are set.
    have l : x.toNat < K.locals.size := by rw [h.locals, Array.getElem?_toList] at there; exact (Array.getElem?_eq_some_iff.mp there).1
    have l' : x.toNat < st'.inits.size := by rw [h'.size]; exact l
    have e : s'.locals_init[x.toNat]? = some st'.inits[x.toNat] := by rw [h'.inits, Array.getElem?_toList]; exact Array.getElem?_eq_getElem l'
    have marked : s'.locals_init.set x.toNat true = (st'.inits.setIfInBounds x.toNat true).toList := by rw [h'.inits, Array.toList_setIfInBounds]
    unfold set_local
    rw [run_bind]
    simp only [get, getThe, MonadStateOf.get, StateT.get, pure, Except.pure, Except.bind, run_bind, e, given, StateT.pure]
    obtain ⟨f, fs, fr⟩ : ∃ f fs, s'.ctrls = f :: fs := ⟨_, _, h'.frame.choose_spec.choose_spec.1⟩
    cases b : st'.inits[x.toNat] with
    | true =>
      have same : st'.inits.setIfInBounds x.toNat true = st'.inits := by
        apply Array.ext_getElem?
        intro j
        rw [Array.getElem?_setIfInBounds]
        split
        · next e => subst e; rw [Array.getElem?_eq_getElem l', b]
        · rfl
      rw [same]; exact agree_same h' ()
    | false =>
      refine .ok (s := { s' with inits := x.toNat :: s'.inits, locals_init := s'.locals_init.set x.toNat true }) { h' with inits := marked, size := by simp [h'.size] } ⟨f.unreachable, [x.toNat], by rw [flagged_same ⟨f, fs, fr, rfl⟩]; rfl, ?_⟩
      show (s'.locals_init.set x.toNat true).set x.toNat false = _
      exact set_same (by rw [e, b])
  · rw [h.locals, Array.getElem?_toList]
    exact Option.bind_congr fun t _ => by rw [toOption_bind, Option.map_bind]; rfl

theorem label? {l : LabelIdx} : (Validation.label K l).toOption = K.labels[l.toNat]? := by unfold Validation.label; cases K.labels[l.toNat]? <;> rfl

/-- The label of an opcode, and what is done with its types. -/
theorem agree_with_label (h : Shows K s st below) (n : Nat) {f : List ValType → Check β} {g : List ValType → Option (β × Stack)} (k : ∀ ts, K.labels[n]? = some ts → Agree K s below (f ts s) (g ts)) :
    Agree K s below ((label n >>= f) s) ((K.labels[n]?).bind g) := by
  have run : label n s = match K.labels[n]? with | some ts => .ok (ts, s) | none => .error () := by
    show (given s.ctrls[n]? s).bind _ = _
    rw [h.labels, List.getElem?_map]
    cases s.ctrls[n]? <;> rfl
  rw [run_bind, run]
  cases e : K.labels[n]? with
  | none => exact .fail
  | some ts => exact k ts e

theorem same_br (l : LabelIdx) : Same (.BR l) := by
  intro K s st below op _ h e
  cases e
  show Agree K s below ((label l.toNat >>= fun ts => pop_vals checks ts >>= fun _ => unreachable) s) _
  rw [step?_bind (x := Validation.label K l) (f := fun ts => st.take ts >>= fun _ => pure st.cut) rfl, label?]
  refine agree_with_label h _ fun ts _ => (agree_pop_vals rfl h ts (g := fun st => some ((), st.cut)) fun _ _ _ h' => agree_unreachable h').to ?_
  rw [toOption_bind, Option.map_bind]
  exact Option.bind_congr fun st' e => by rw [take?_cut e]; rfl

theorem same_br_if (l : LabelIdx) : Same (.BR_IF l) := by
  intro K s st below op _ h e
  cases e
  show Agree K s below ((label l.toNat >>= fun ts => pop_val_of checks .I32 >>= fun _ => pop_vals checks ts >>= fun _ => push_vals ts) s) _
  rw [step?_bind (x := Validation.label K l) (f := fun ts => st.take (ts ++ [.I32]) >>= fun st => pure (st.give ts)) rfl, label?]
  refine agree_with_label h _ fun ts _ => (agree_take_one h .I32 (g := fun st => (take? st ts).bind fun st => some ((), st.give ts)) fun _ _ _ h' => agree_pop_vals rfl h' ts fun _ _ _ h'' => agree_push_vals ts h'').to ?_
  rw [toOption_bind, Option.map_bind]
  show _ = (take? st (ts ++ [.I32])).bind _
  rw [take?_append, Option.bind_assoc]; rfl

theorem same_br_on_null (l : LabelIdx) : Same (.BR_ON_NULL l) := by
  intro K s st below op _ h e
  cases e
  show Agree K s below ((label l.toNat >>= fun ts => pop_ref >>= fun rt => pop_vals checks ts >>= fun _ => push_vals ts >>= fun _ => push_val (.REF none rt.heaptype)) s) _
  rw [step?_bind (x := Validation.label K l) (f := fun ts => st.topRef >>= fun p => p.2.take ts >>= fun st => pure (st.give (ts ++ [.REF none p.1.heaptype]))) rfl, label?]
  refine agree_with_label h _ fun ts _ => (Agree.bind (g := fun p => (take? p.2 ts).bind fun st => some ((), (st.give ts).give [.REF none p.1.heaptype])) (agree_pop_ref h) fun rt _ _ h' => agree_pop_vals rfl h' ts fun _ _ st' h'' =>
    (Agree.bind (g := fun p => some ((), p.2.give [.REF none rt.heaptype])) (agree_push_vals ts h'') fun _ _ _ h₃ => agree_push h₃ _)).to ?_
  rw [toOption_bind, Option.map_bind]
  refine Option.bind_congr fun p _ => ?_
  rw [Function.comp_apply, toOption_bind, Option.map_bind]
  refine Option.bind_congr fun st' _ => ?_
  have : (st'.give ts).give [.REF none p.1.heaptype] = st'.give (ts ++ [.REF none p.1.heaptype]) := by simp [Stack.give, List.reverseAux_eq]
  rw [this]; rfl

theorem same_return : Same .RETURN := by
  intro K s st below op _ h e
  cases e
  show Agree K s below ((get >>= fun s => pop_vals checks s.return_types >>= fun _ => unreachable) s) _
  have run : instr K .RETURN st = (st.take s.return_types >>= fun _ => pure st.cut) := by
    show (match K.results with | some ts => _ | none => _) = _
    rw [h.return_types]
  rw [step?_bind run]
  refine agree_get ((agree_pop_vals rfl h s.return_types (g := fun st => some ((), st.cut)) fun _ _ _ h' => agree_unreachable h').to ?_)
  exact Option.bind_congr fun st' e => by rw [take?_cut e]; rfl

/-- spec 016 FR16: a module's shapes are what its types expand to. -/
theorem shape_eq (h : Shows K s st below) {x : Nat} {dt : DefType} (e : s.types[x]? = some dt) : expand_def dt = K.shapes[x]? := by
  have := h.shapes x
  rw [h.types, Array.getElem?_toList] at e
  rwa [e] at this

theorem types? (h : Shows K s st below) (x : Nat) : s.types[x]? = K.types[x]? := by rw [h.types, Array.getElem?_toList]

/-- A type `x` that the context has, and what it expands to. -/
theorem agree_with_type (h : Shows K s st below) (x : Nat) {f : DefType → CompType → Check β} {g : DefType → CompType → Option (β × Stack)}
    (k : ∀ dt ct, K.types[x]? = some dt → K.shapes[x]? = some ct → Agree K s below (f dt ct s) (g dt ct)) :
    Agree K s below ((get >>= fun s => given s.types[x]? >>= fun dt => given (expand_def dt) >>= fun ct => f dt ct) s) ((K.shapes[x]?).bind fun ct => (K.types[x]?).bind fun dt => g dt ct) := by
  refine agree_get ((agree_there s.types[x]? (g := fun dt => (K.shapes[x]?).bind fun ct => g dt ct) fun dt e => ?_).to ?_)
  · rw [shape_eq h e]
    exact agree_there _ fun ct e' => k dt ct (by rw [← types? h, e]) e'
  · rw [types? h]
    cases K.types[x]? <;> cases K.shapes[x]? <;> rfl

theorem take?_two (st : Stack) (ts : List ValType) (t : ValType) : (take? st [t]).bind (fun st => take? st ts) = take? st (ts ++ [t]) := (take?_append st ts [t]).symm

theorem functype? {x : Idx} : (Validation.functype K x).toOption = (K.shapes[x.toNat]?).bind fun | .FUNC ts us => some (ts, us) | _ => none := by
  unfold Validation.functype
  rw [toOption_bind, look?]
  exact Option.bind_congr fun ct _ => by cases ct <;> rfl

theorem structtype? {x : Idx} : (Validation.structtype K x).toOption = (K.shapes[x.toNat]?).bind fun | .STRUCT fts => some fts | _ => none := by
  unfold Validation.structtype
  rw [toOption_bind, look?]
  exact Option.bind_congr fun ct _ => by cases ct <;> rfl

theorem refTo? {x : Idx} {n : Option Null} : (Validation.refTo K x n).toOption = (K.types[x.toNat]?).map fun dt => refTo dt n := by
  unfold Validation.refTo
  rw [toOption_bind, look?]
  cases K.types[x.toNat]? <;> rfl

theorem same_call_ref (tu : TypeUse) : Same (.CALL_REF tu) := by
  intro K s st below op _ h e
  cases e
  let x := Validation.useIndex tu
  show Agree K s below ((get >>= fun s => given s.types[x.toNat]? >>= fun dt => given (expand_def dt) >>= fun t => error_if (!is_func t) >>= fun _ => pop_val_of checks (refTo dt (some .NULL)) >>= fun _ =>
    pop_vals checks (params t) >>= fun _ => push_vals (results t)) s) _
  have run : instr K (.CALL_REF tu) st = ((Validation.functype K x >>= fun p => Validation.refTo K x (some .NULL) >>= fun t => pure (p.1 ++ [t], p.2)) >>= fun p => st.take p.1 >>= fun st => pure (st.give p.2)) := rfl
  rw [step?_bind run]
  refine (agree_with_type h x.toNat (g := fun dt ct => if !is_func ct then none else (take? st [refTo dt (some .NULL)]).bind fun st => (take? st (params ct)).bind fun st => some ((), st.give (results ct))) fun dt ct _ _ =>
    agree_unless _ fun _ => agree_take_one h _ fun _ _ _ h' => agree_pop_vals rfl h' _ fun _ _ _ h'' => agree_push_vals _ h'').to ?_
  rw [toOption_bind, functype?, Option.bind_assoc, Option.bind_assoc]
  refine Option.bind_congr fun ct _ => ?_
  cases ct with
  | FUNC ts us =>
    simp only [Option.bind_some, toOption_bind, refTo?]
    cases K.types[x.toNat]? with
    | none => rfl
    | some dt =>
      simp only [Option.bind_some, Option.map_some, is_func, Bool.not_true, Bool.false_eq_true, ite_false, params, results]
      show _ = ((take? st (ts ++ [refTo dt (some .NULL)])).bind _).map _
      rw [take?_append, Option.map_bind, Option.bind_assoc]; rfl
  | _ => cases K.types[x.toNat]? <;> rfl

theorem same_struct_new (x : TypeIdx) : Same (.STRUCT_NEW x) := by
  intro K s st below op _ h e
  cases e
  show Agree K s below ((get >>= fun s => given s.types[x.toNat]? >>= fun dt => given (expand_def dt) >>= fun t => error_if (!is_struct t) >>= fun _ => pop_vals checks ((fields t).map unpack_field) >>= fun _ => push_val (refTo dt none)) s) _
  have run : instr K (.STRUCT_NEW x) st = ((Validation.structtype K x >>= fun fts => Validation.refTo K x none >>= fun t => pure (fts.map (fun | .mk _ zt => Spec.unpack zt), [t])) >>= fun p => st.take p.1 >>= fun st => pure (st.give p.2)) := rfl
  rw [step?_bind run]
  refine (agree_with_type h x.toNat (g := fun dt ct => if !is_struct ct then none else (take? st ((fields ct).map unpack_field)).bind fun st => some ((), st.give [refTo dt none])) fun dt ct _ _ =>
    agree_unless _ fun _ => agree_pop_vals rfl h _ fun _ _ _ h' => agree_push h' _).to ?_
  rw [toOption_bind, structtype?, Option.bind_assoc, Option.bind_assoc]
  refine Option.bind_congr fun ct _ => ?_
  cases ct with
  | STRUCT fts =>
    simp only [Option.bind_some, toOption_bind, refTo?]
    cases K.types[x.toNat]? with
    | none => rfl
    | some dt =>
      simp only [Option.bind_some, Option.map_some, is_struct, Bool.not_true, Bool.false_eq_true, ite_false, fields]
      have same : fts.map unpack_field = fts.map (fun | .mk _ zt => Spec.unpack zt) := List.map_congr_left fun ft _ => by cases ft; rfl
      rw [same]
      show _ = ((take? st _).bind _).map _
      rw [Option.map_bind]; rfl
  | _ => cases K.types[x.toNat]? <;> rfl

theorem same_struct_set (x : TypeIdx) (i : FieldIdx) : Same (.STRUCT_SET x i) := by
  intro K s st below op _ h e
  cases e
  show Agree K s below ((get >>= fun s => given s.types[x.toNat]? >>= fun dt => given (expand_def dt) >>= fun t => error_if (!is_struct t) >>= fun _ => given (fields t)[i.toNat]? >>= fun field => error_if (!is_mut field) >>= fun _ =>
    pop_val_of checks (unpack_field field) >>= fun _ => pop_val_of checks (refTo dt (some .NULL)) >>= fun _ => pure ()) s) _
  have run : instr K (.STRUCT_SET x i) st = ((Validation.structtype K x >>= fun fts => match fts[i.toNat]? with
      | some (.mk (some _) zt) => Validation.refTo K x (some .NULL) >>= fun t => pure ([t, Spec.unpack zt], [])
      | some _ => throw (.immutable "field")
      | none => throw (.unknown "field" i.toNat)) >>= fun p => st.take p.1 >>= fun st => pure (st.give p.2)) := rfl
  rw [step?_bind run]
  refine (agree_with_type h x.toNat (g := fun dt ct => if !is_struct ct then none else ((fields ct)[i.toNat]?).bind fun field => if !is_mut field then none else
    (take? st [unpack_field field]).bind fun st => (take? st [refTo dt (some .NULL)]).bind fun st => some ((), st)) fun dt ct _ _ =>
    agree_unless _ fun _ => agree_there _ fun field _ => agree_unless _ fun _ => agree_take_one h _ fun _ _ _ h' => agree_take_one h' _ fun _ _ _ h'' => agree_pure h'' ()).to ?_
  rw [toOption_bind, structtype?, Option.bind_assoc, Option.bind_assoc]
  refine Option.bind_congr fun ct _ => ?_
  cases ct with
  | STRUCT fts =>
    simp only [Option.bind_some, fields, is_struct, Bool.not_true, Bool.false_eq_true, ite_false]
    cases fts[i.toNat]? with
    | none => cases K.types[x.toNat]? <;> rfl
    | some ft =>
      obtain ⟨m, zt⟩ := ft
      cases m with
      | none => cases K.types[x.toNat]? <;> rfl
      | some m =>
        simp only [Option.bind_some, toOption_bind, refTo?]
        cases K.types[x.toNat]? with
        | none => rfl
        | some dt =>
          simp only [Option.bind_some, Option.map_some, is_mut, Option.isSome_some, Bool.not_true, Bool.false_eq_true, ite_false, unpack_field]
          show _ = ((take? st [refTo dt (some .NULL), Spec.unpack zt]).bind _).map _
          rw [show [refTo dt (some .NULL), Spec.unpack zt] = [refTo dt (some .NULL)] ++ [Spec.unpack zt] from rfl, take?_append, Option.map_bind, Option.bind_assoc]; rfl
  | _ => cases K.types[x.toNat]? <;> rfl

theorem tags? (h : Shows K s st below) (x : Nat) : s.tags[x]? = (K.tags[x]?).map fun ts => .FUNC ts [] := by rw [h.tags, List.getElem?_map, Array.getElem?_toList]

theorem tagParams_run (h : Shows K s st below) (x : Nat) : tagParams x s = match K.tags[x]? with | some ts => .ok (ts, s) | none => .error () := by
  show (given s.tags[x]? s).bind _ = _
  rw [tags? h]
  cases K.tags[x]? <;> rfl

/-- The parameters of a tag. -/
theorem agree_with_tag (h : Shows K s st below) (x : Nat) {f : List ValType → Check β} {g : List ValType → Option (β × Stack)} (k : ∀ ts, K.tags[x]? = some ts → Agree K s below (f ts s) (g ts)) :
    Agree K s below ((tagParams x >>= f) s) ((K.tags[x]?).bind g) := by
  rw [run_bind, tagParams_run h]
  cases e : K.tags[x]? with
  | none => exact .fail
  | some ts => exact k ts e

theorem same_throw (x : TagIdx) : Same (.THROW x) := by
  intro K s st below op _ h e
  cases e
  show Agree K s below ((tagParams x.toNat >>= fun ts => pop_vals checks ts >>= fun _ => unreachable) s) _
  rw [step?_bind (x := Validation.look "tag" K.tags x) (f := fun ts => st.take ts >>= fun _ => pure st.cut) rfl, look?]
  refine agree_with_tag h _ fun ts _ => (agree_pop_vals rfl h ts (g := fun st => some ((), st.cut)) fun _ _ _ h' => agree_unreachable h').to ?_
  rw [toOption_bind, Option.map_bind]
  exact Option.bind_congr fun st' e => by rw [take?_cut e]; rfl

/-- Each type of a module has a top: nobody writes `Bot`, and a definition expands to one of the three composite types. -/
theorem top_heap_type_of (h : Shows K s st below) {ht ht' : HeapType} (w : Validation.WrittenHeap ht) (e : closeHeap K.types ht = some ht') : top_heap_type ht' = some (Validation.topOf ht') := by
  cases ht with
  | BOT => exact absurd rfl w.2
  | IDX x =>
    obtain ⟨⟨rt, n⟩, there, rfl⟩ := Option.map_eq_some_iff.mp e
    have l : x.toNat < K.shapes.size := by rw [h.sizes]; exact (Array.getElem?_eq_some_iff.mp there).1
    have ex : expand ⟨rt, n⟩ = some K.shapes[x.toNat] := by
      have := h.shapes x.toNat
      rw [there, Array.getElem?_eq_getElem l] at this; exact this
    show (expand ⟨rt, n⟩).map (fun t => if is_struct t || is_array t then HeapType.ANY else HeapType.FUNC) = some (Validation.topOf (.DEF rt n))
    unfold Validation.topOf isAny isFunc
    simp only [ex]
    cases K.shapes[x.toNat] <;> rfl
  | DEF rt n | REC n => rcases w.1 with a | ⟨_, a⟩ <;> cases a
  | _ => cases e; rfl

theorem same_ref_test (rt : RefType) : Same (.REF_TEST rt) := by
  intro K s st below op w h e
  obtain ⟨rt', e', rfl⟩ := Option.map_eq_some_iff.mp e
  have run : instr K (.REF_TEST rt) st = (st.take [.REF (some .NULL) (Validation.topOf rt'.heaptype)] >>= fun st => pure (st.give [.I32])) := by
    show ((Validation.reftype K rt >>= fun rt => pure ([ValType.REF (some .NULL) (Validation.topOf rt.heaptype)], [ValType.I32])) >>= fun p => st.take p.1 >>= fun st => pure (st.give p.2)) = _
    rw [reftype_of e']; rfl
  rw [step?_take run]
  obtain ⟨ht', close, rfl⟩ := Option.map_eq_some_iff.mp (show (closeHeap K.types rt.heaptype).map (RefType.REF rt.null?) = some rt' from e')
  show Agree K s below ((given (top_heap_type ht') >>= fun t => pop_val_of checks (.REF (some .NULL) t) >>= fun _ => push_val .I32) s) _
  rw [top_heap_type_of h w close]
  exact agree_take_one h _ fun _ _ _ h' => agree_push h' _

/-! ### What is put on the stack and taken from it again -/

/-- Values of these types are there, and then values of those are taken. -/
theorem take?_give (st : Stack) {us ts : List ValType} (l : us.length = ts.length) : take? (st.give us) ts = if matchesAll us ts then some st else none := by
  have e : (st.give us).vals = us.reverse ++ st.vals := by simp [Stack.give, List.reverseAux_eq]
  have t : (us.reverse ++ st.vals).take ts.length = us.reverse := List.take_left' (by simpa using l)
  have d : (us.reverse ++ st.vals).drop ts.length = st.vals := List.drop_left' (by simpa using l)
  rw [take?_eq, e, t, d, List.length_reverse, l, Nat.sub_self, List.drop_zero, List.reverse_reverse]
  simp only [true_or, true_and]
  cases st; rfl

theorem operands_succ_cons (st : Stack) (n : Nat) (x : ValType) (xs : List ValType) (v : st.vals = x :: xs) : st.operands (n + 1) = Stack.operands { st with vals := xs } n ++ [x] := by
  unfold Stack.operands
  rw [v]
  have : n + 1 - (xs.take n).length - 1 = n - (xs.take n).length := by omega
  simp [Nat.succ_sub_succ]

/-- What is popped is what is on the stack, with `Bot` for what nobody knows. -/
theorem popAll?_values : ∀ (rs : List ValType) (st : Stack), popAll? rs st = (take? st rs.reverse).map fun st' => ((st.operands rs.length).reverse, st')
  | [], st => by rw [List.reverse_nil, take?_nil]; simp [popAll?, Stack.operands]
  | t :: rs, st => by
    rw [List.reverse_cons, take?_snoc, popAll?, Option.map_bind]
    refine Option.bind_congr fun p e => ?_
    rw [popAll?_values rs p.2, Option.map_map, Function.comp_apply]
    have same : p.1 :: (p.2.operands rs.length).reverse = (st.operands (rs.length + 1)).reverse := by
      unfold popOf? Stack.top at e
      cases v : st.vals with
      | nil =>
        rw [v] at e
        by_cases u : st.unreachable = true
        · simp only [u, ite_true, Except.toOption, Option.bind_some, matchesVal, Option.some.injEq] at e
          subst e
          simp [Stack.operands, v, ← List.replicate_succ, List.replicate_succ']
        · simp only [u, Bool.false_eq_true, ite_false, Except.toOption, Option.bind_none] at e; cases e
      | cons x xs =>
        rw [v] at e
        simp only [Except.toOption, Option.bind_some] at e
        split at e
        · cases e
          rw [operands_succ_cons st _ x xs v, List.reverse_append]; rfl
        · cases e
    rw [List.length_cons, ← same]; rfl

theorem agree_pop_known (h : Shows K s st below) (ts : List ValType) {f : List ValType → Check β} {g : Stack → Option (β × Stack)}
    (k : ∀ s' st', take? st ts = some st' → Shows K s' st' below → Agree K s' below (f (st.operands ts.length) s') (g st')) : Agree K s below ((pop_vals checks ts >>= f) s) ((take? st ts).bind g) := by
  have popped := agree_pops (c := checks) rfl ts.reverse h
  have shown : (pop_vals checks ts >>= f) s = ((ts.reverse.mapM (pop_val_of checks) s).bind fun p => f p.1.reverse p.2) := by
    rw [run_bind]; show ((ts.reverse.mapM (pop_val_of checks) s).bind fun p => .ok (p.1.reverse, p.2)).bind _ = _
    cases ts.reverse.mapM (pop_val_of checks) s <;> rfl
  rw [popAll?_values, List.reverse_reverse, List.length_reverse] at popped
  rw [shown]
  generalize ts.reverse.mapM (pop_val_of checks) s = r at popped
  cases e : take? st ts with
  | none => rw [e] at popped; cases popped; exact .fail
  | some st' =>
    rw [e] at popped
    cases popped with
    | ok h' l =>
      have := k _ st' e h'
      show Agree K s below (f (st.operands ts.length).reverse.reverse _) (g st')
      rw [List.reverse_reverse]
      generalize f (st.operands ts.length) _ = r at this
      generalize g st' = o at this
      cases this with
      | fail => exact .fail
      | ok h'' l' => exact .ok h'' (l.trans l')

theorem same_return_call_ref (tu : TypeUse) : Same (.RETURN_CALL_REF tu) := by
  intro K s st below op _ h e
  cases e
  let x := Validation.useIndex tu
  show Agree K s below ((get >>= fun s => given s.types[x.toNat]? >>= fun dt => given (expand_def dt) >>= fun t => error_if (!is_func t) >>= fun _ => pop_val_of checks (refTo dt (some .NULL)) >>= fun _ =>
    pop_vals checks (params t) >>= fun _ => get >>= fun s => error_if ((results t).length ≠ s.return_types.length) >>= fun _ => push_vals (results t) >>= fun _ => get >>= fun s => pop_vals checks s.return_types >>= fun _ => unreachable) s) _
  have run : instr K (.RETURN_CALL_REF tu) st = ((Validation.functype K x >>= fun p => Validation.refTo K x (some .NULL) >>= fun t => pure (p.1 ++ [t], p.2)) >>= fun p => Validation.tail K p.2 >>= fun _ => st.take p.1 >>= fun _ => pure st.cut) := rfl
  rw [step?_bind run]
  refine (agree_with_type h x.toNat (g := fun dt ct => if !is_func ct then none else (take? st [refTo dt (some .NULL)]).bind fun st => (take? st (params ct)).bind fun st =>
    if matchesAll (results ct) s.return_types then some ((), st.cut) else none) fun dt ct _ _ =>
    agree_unless _ fun _ => agree_take_one h _ fun _ _ _ h' => agree_pop_vals rfl h' _ fun _ s₂ st₂ h'' => agree_get ?_).to ?_
  · have same : s₂.return_types = s.return_types := Option.some.inj (h''.return_types.symm.trans h.return_types)
    rw [← same]
    refine (agree_unless _ (g := (take? (st₂.give (results ct)) s₂.return_types).bind fun _ => some ((), st₂.cut)) fun l => ?_).to ?_
    · refine (Agree.bind (g := fun p => (take? p.2 s₂.return_types).bind fun st => some ((), st.cut)) (agree_push_vals (results ct) h'') fun _ s₃ st₃ h₃ => agree_get ?_).to ?_
      · have same' : s₃.return_types = s₂.return_types := Option.some.inj (h₃.return_types.symm.trans h''.return_types)
        rw [same']
        exact agree_pop_vals rfl h₃ _ fun _ _ _ h₄ => agree_unreachable h₄
      · exact (Option.bind_congr fun st' e => by rw [take?_cut e]; rfl : ((take? (st₂.give (results ct)) s₂.return_types).bind fun st => some ((), st.cut)) = (take? (st₂.give (results ct)) s₂.return_types).bind fun _ => some ((), st₂.cut))
    · by_cases l : (results ct).length = s₂.return_types.length
      · rw [take?_give st₂ l]
        simp only [l, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false]
        split <;> rfl
      · have no : matchesAll (results ct) s₂.return_types = false := Bool.eq_false_iff.mpr fun m => l (matchesAll_length m)
        simp [l, no]
  · rw [toOption_bind, functype?, Option.bind_assoc, Option.bind_assoc]
    refine Option.bind_congr fun ct _ => ?_
    cases ct with
    | FUNC ts us =>
      simp only [Option.bind_some, toOption_bind, refTo?]
      cases K.types[x.toNat]? with
      | none => rfl
      | some dt =>
        have tail_ : (Validation.tail K us).toOption = if matchesAll us s.return_types then some () else none := by
          unfold Validation.tail; rw [h.return_types]; exact toOption_if _ _
        simp only [Option.bind_some, Option.map_some, is_func, Bool.not_true, Bool.false_eq_true, ite_false, params, results]
        show _ = ((Validation.tail K us).toOption.bind fun _ => (take? st (ts ++ [refTo dt (some .NULL)])).bind fun _ => some st.cut).map _
        rw [tail_, take?_append]
        by_cases m : matchesAll us s.return_types = true
        · simp only [m, ite_true, Option.bind_some, Option.bind_assoc, Option.map_bind]
          refine Option.bind_congr fun st₁ e₁ => ?_
          rw [Function.comp_apply, Option.map_bind]
          exact Option.bind_congr fun st₂ e₂ => by rw [take?_cut e₂, take?_cut e₁]; rfl
        · simp only [m, Bool.false_eq_true, ite_false, Option.bind_none, Option.map_none]
          cases take? st [refTo dt (some .NULL)] with
          | none => rfl
          | some st₁ => show ((take? st₁ ts).bind fun _ => none) = none; cases take? st₁ ts <;> rfl
    | _ => cases K.types[x.toNat]? <;> rfl

/-! ### Labels that take the same values -/

theorem matchesAll_bots : ∀ ts : List ValType, matchesAll (List.replicate ts.length .BOT) ts = true
  | [] => rfl
  | t :: ts => by
    rw [List.length_cons, List.replicate_succ, show ValType.BOT :: List.replicate ts.length .BOT = [.BOT] ++ List.replicate ts.length .BOT from rfl, show t :: ts = [t] ++ ts from rfl, matchesAll_append (as := [ValType.BOT]) (bs := [t]) rfl, matchesAll_bots ts]; rfl

theorem operands_length (st : Stack) (n : Nat) : (st.operands n).length = n := by unfold Stack.operands; simp; omega

theorem matches_operands (st : Stack) (us : List ValType) : matchesAll (st.operands us.length) us = matchesAll (st.vals.take us.length).reverse (us.drop (us.length - (st.vals.take us.length).length)) := by
  unfold Stack.operands
  rw [List.length_reverse]
  generalize e : us.length - (st.vals.take us.length).length = k
  have few : k ≤ us.length := by omega
  have parts : matchesAll (List.replicate k .BOT ++ (st.vals.take us.length).reverse) us = matchesAll (List.replicate k .BOT ++ (st.vals.take us.length).reverse) (us.take k ++ us.drop k) := by rw [List.take_append_drop]
  have bots : List.replicate k ValType.BOT = List.replicate (us.take k).length .BOT := by rw [List.length_take, Nat.min_eq_left few]
  rw [parts, matchesAll_append (by simp; omega), bots, matchesAll_bots, Bool.true_and]

/-- Stacks from which the same lists of `n` types can be taken. -/
structure Alike (n : Nat) (st st' : Stack) : Prop where
  inits : st'.inits = st.inits
  takes : ∀ us, us.length = n → (take? st' us).isSome = (take? st us).isSome

theorem take?_inits {st st₁ : Stack} {ts : List ValType} (h : take? st ts = some st₁) : st₁.inits = st.inits := by
  rw [take?_eq] at h
  split at h
  · cases h; rfl
  · cases h

/-- What was popped is pushed again: for other types of the same number nothing has changed. -/
theorem alike_back {st st₁ : Stack} {ts : List ValType} (h : take? st ts = some st₁) : Alike ts.length st (st₁.give (st.operands ts.length)) where
  inits := take?_inits (st₁ := st₁) h
  takes us l := by
    have room : ts.length - (st.vals.take ts.length).length = 0 ∨ st.unreachable = true := by
      rw [take?_eq] at h
      split at h
      · next yes => exact yes.1
      · cases h
    have same := matches_operands st us
    rw [l] at same
    rw [take?_give _ ((operands_length ..).trans l.symm), same, take?_eq st us, l]
    by_cases m : matchesAll (st.vals.take ts.length).reverse (us.drop (ts.length - (st.vals.take ts.length).length)) = true
    · simp only [m, room, ite_true, and_self, Option.isSome_some]
    · simp only [m, Bool.false_eq_true, ite_false, and_false]

theorem Alike.trans {n : Nat} {a b c : Stack} (h : Alike n a b) (k : Alike n b c) : Alike n a c := ⟨k.inits.trans h.inits, fun us l => (k.takes us l).trans (h.takes us l)⟩

/-- A label that takes `n` values, which are there. -/
def fine (K : Validation.Context) (n : Nat) (st : Stack) (l : LabelIdx) : Bool := match K.labels[l.toNat]? with
  | some us => us.length == n && (take? st us).isSome
  | none => false

theorem Agree.later {r : Except Unit (α × State)} {o : Option (α × Stack)} (l : Later s₀ s) (h : Agree K s below r o) : Agree K s₀ below r o := by
  cases h with
  | fail => exact .fail
  | ok h' l' => exact .ok h' (l.trans l')

/-- "push_vals(pop_vals(label_types(ctrls[n])))" -/
def back (arity n : Nat) : Check Unit := label n >>= fun ts => error_if (ts.length ≠ arity) >>= fun _ => pop_vals checks ts >>= fun us => push_vals us

theorem agree_back (h : Shows K s st below) (n : Nat) (l : LabelIdx) :
    Agree K s below (back n l.toNat s) ((K.labels[l.toNat]?).bind fun us => if us.length = n then (take? st us).bind fun st₁ => some ((), st₁.give (st.operands us.length)) else none) := by
  refine (agree_with_label h _ (g := fun us => if decide (us.length ≠ n) then none else (take? st us).bind fun st₁ => some ((), st₁.give (st.operands us.length))) fun us _ =>
    agree_unless _ fun _ => agree_pop_known h us fun _ _ _ h' => agree_push_vals _ h').to ?_
  exact Option.bind_congr fun us _ => by by_cases e : us.length = n <;> simp [e]

theorem fine_eq {n : Nat} {st₀ : Stack} (a : Alike n st₀ st) (l : LabelIdx) :
    fine K n st₀ l = ((K.labels[l.toNat]?).bind fun us => if us.length = n then (take? st us).bind fun st₁ => some ((), st₁.give (st.operands us.length)) else none).isSome := by
  unfold fine
  cases K.labels[l.toNat]? with
  | none => rfl
  | some us =>
    by_cases e : us.length = n
    · simp only [Option.bind_some, e, beq_self_eq_true, Bool.true_and, ite_true, ← a.takes us e]
      cases take? st us <;> rfl
    · simp [e]

/-- The labels of a table, one after the other. -/
theorem agree_backs {n : Nat} {st₀ : Stack} : ∀ (ls : List LabelIdx) {s : State} {st : Stack}, Shows K s st below → Alike n st₀ st →
    if ls.all (fine K n st₀) = true then ∃ st', Alike n st₀ st' ∧ Agree K s below ((ls.map (·.toNat)).forM (back n) s) (some ((), st')) else Agree K s below ((ls.map (·.toNat)).forM (back n) s) none
  | [], s, st, h, a => by rw [ite_eq_left (by rfl)]; exact ⟨st, a, agree_same h ()⟩
  | l :: ls, s, st, h, a => by
    have first := agree_back h n l
    have run : ((l :: ls).map (·.toNat)).forM (back n) s = (back n l.toNat s).bind fun p => (ls.map (·.toNat)).forM (back n) p.2 := rfl
    rw [run, List.all_cons, fine_eq a l]
    generalize back n l.toNat s = r at first
    cases e : ((K.labels[l.toNat]?).bind fun us => if us.length = n then (take? st us).bind fun st₁ => some ((), st₁.give (st.operands us.length)) else none) with
    | none => rw [e] at first; cases first; exact .fail
    | some p =>
      obtain ⟨⟨⟩, st₁⟩ := p
      rw [e] at first
      obtain ⟨us, _, e⟩ := Option.bind_eq_some_iff.mp e
      split at e
      · next len =>
        obtain ⟨st₂, taken, e'⟩ := Option.bind_eq_some_iff.mp e
        cases e'
        cases first with
        | ok h' l' =>
          have rest := agree_backs ls h' (a.trans (len ▸ alike_back taken))
          simp only [Option.isSome_some, Bool.true_and]
          by_cases all : ls.all (fine K n st₀) = true
          · rw [ite_eq_left all] at rest ⊢
            obtain ⟨st', a', g⟩ := rest
            exact ⟨st', a', g.later l'⟩
          · rw [ite_eq_right all] at rest ⊢
            exact rest.later l'
      · cases e

theorem forM_fine (K : Validation.Context) (n : Nat) (st : Stack) (why : List ValType → Invalid) : ∀ ls : List LabelIdx,
    (ls.forM fun l => Validation.label K l >>= fun us => if us.length ≠ n then throw (why us) else st.take us >>= fun _ => pure () : V Unit).toOption = if ls.all (fine K n st) then some () else none
  | [] => rfl
  | l :: ls => by
    show (((Validation.label K l >>= fun us => if us.length ≠ n then throw (why us) else st.take us >>= fun _ => pure ()) >>= fun _ => ls.forM _ : V Unit)).toOption = _
    rw [toOption_bind, forM_fine K n st why ls, toOption_bind, label?, List.all_cons]
    unfold fine
    cases K.labels[l.toNat]? with
    | none => rfl
    | some us =>
      by_cases e : us.length = n
      · simp only [Option.bind_some, e, ne_eq, not_true_eq_false, ite_false, toOption_bind, beq_self_eq_true, Bool.true_and]
        show (((take? st us).bind fun _ => some ()).bind fun _ => _) = _
        cases take? st us <;> rfl
      · simp [e, Except.toOption]

theorem take?_some {st : Stack} {ts : List ValType} (h : (take? st ts).isSome = true) : ∃ st', take? st ts = some st' := Option.isSome_iff_exists.mp h

theorem same_br_table (ls : List LabelIdx) (l : LabelIdx) : Same (.BR_TABLE ls l) := by
  intro K s st below op _ h e
  cases e
  show Agree K s below ((pop_val_of checks .I32 >>= fun _ => label l.toNat >>= fun ts => (ls.map (·.toNat)).forM (back ts.length) >>= fun _ => label l.toNat >>= fun ts => pop_vals checks ts >>= fun _ => unreachable) s) _
  rw [step?_bind (x := Validation.label K l) (f := fun ts => st.take [.I32] >>= fun st => ((l :: ls).forM fun l => Validation.label K l >>= fun us =>
      if us.length ≠ ts.length then throw (Invalid.mismatch s!"labels take {Validation.listText ts} and {Validation.listText us}") else st.take us >>= fun _ => pure ()) >>= fun _ => pure st.cut) rfl, label?]
  refine (agree_take_one h .I32 (g := fun st₁ => (K.labels[l.toNat]?).bind fun ts => if (l :: ls).all (fine K ts.length st₁) then some ((), st₁.cut) else none) fun _ s₁ st₁ h₁ => agree_with_label h₁ _ fun ts here => ?_).to ?_
  · have same : fine K ts.length st₁ l = (take? st₁ ts).isSome := by unfold fine; rw [here]; simp
    have all := agree_backs (K := K) ls h₁ ⟨rfl, fun _ _ => rfl⟩ (n := ts.length)
    rw [List.all_cons, same, run_bind]
    by_cases each : ls.all (fine K ts.length st₁) = true
    · rw [ite_eq_left each] at all
      obtain ⟨st₂, a, g⟩ := all
      rw [each, Bool.and_true]
      generalize (ls.map (·.toNat)).forM (back ts.length) s₁ = r at g
      cases g with
      | @ok _ s₂ _ h₂ l₂ =>
        show Agree K s₁ below ((label l.toNat >>= fun ts => pop_vals checks ts >>= fun _ => unreachable) s₂) _
        refine ((agree_with_label h₂ l.toNat fun ts' _ => agree_pop_vals rfl h₂ ts' (g := fun st => some ((), st.cut)) fun _ _ _ h₃ => agree_unreachable h₃).later l₂).to ?_
        rw [here, Option.bind_some, ← a.takes ts rfl]
        cases e : take? st₂ ts with
        | none => rfl
        | some st₃ =>
          rw [Option.bind_some, take?_cut e]
          have : st₂.cut = st₁.cut := by simp [Stack.cut, a.inits]
          rw [this]; rfl
    · rw [ite_eq_right each] at all
      have each : ls.all (fine K ts.length st₁) = false := by simpa using each
      rw [each, Bool.and_false]
      generalize (ls.map (·.toNat)).forM (back ts.length) s₁ = r at all
      cases all; exact .fail
  · have turn : (take? st [.I32]).bind (fun st₁ => (K.labels[l.toNat]?).bind fun ts => if (l :: ls).all (fine K ts.length st₁) then some ((), st₁.cut) else none) =
        (K.labels[l.toNat]?).bind fun ts => (take? st [.I32]).bind fun st₁ => if (l :: ls).all (fine K ts.length st₁) then some ((), st₁.cut) else none := by
      cases take? st [.I32] <;> cases K.labels[l.toNat]? <;> rfl
    rw [turn]
    refine Option.bind_congr fun ts _ => ?_
    rw [toOption_bind, Option.map_bind]
    refine Option.bind_congr fun st₁ _ => ?_
    rw [Function.comp_apply, toOption_bind, forM_fine]
    split <;> rfl

/-! ### `br_on_cast` -/

theorem matchesVal_ref (a b : RefType) : matchesVal a.toValType b.toValType = matchesRef a b := by cases a; cases b; rfl

theorem same_br_on_cast (l : LabelIdx) (rt_1 rt_2 : RefType) : Same (.BR_ON_CAST l rt_1 rt_2) := by
  intro K s st below op _ h e
  obtain ⟨rt1, e₁, e⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨rt2, e₂, rfl⟩ := Option.map_eq_some_iff.mp e
  show Agree K s below ((label l.toNat >>= fun ts => error_if false >>= fun _ => error_if false >>= fun _ => error_if (!matchesVal rt2.toValType rt1.toValType) >>= fun _ => error_if ts.isEmpty >>= fun _ =>
    pop_val_of checks rt1.toValType >>= fun _ => push_val rt2.toValType >>= fun _ => pop_vals checks ts >>= fun _ => push_vals ts.dropLast >>= fun _ => push_val (diff_ref_type rt1 rt2).toValType) s) _
  have i_eq : instr K (.BR_ON_CAST l rt_1 rt_2) st = (Validation.refLabel K l "br_on_cast" >>= fun p => Validation.reftype K rt_1 >>= fun rt_1 => Validation.reftype K rt_2 >>= fun rt_2 =>
      (if ¬matchesRef rt_2 rt_1 then throw (.mismatch "cast to a type that is not below the one before") else pure ()) >>= fun _ => (if ¬matchesRef rt_2 p.2 then throw (.mismatch "label takes another type") else pure ()) >>= fun _ =>
      st.take (p.1 ++ [rt_1.toValType]) >>= fun st => pure (st.give (p.1 ++ [(Spec.diffrt rt_1 rt_2).toValType]))) := by
    show (Validation.refLabel K l "br_on_cast" >>= fun p => _) = _
    refine congrArg (Validation.refLabel K l "br_on_cast" >>= ·) (funext fun p => ?_)
    refine congrArg (Validation.reftype K rt_1 >>= ·) (funext fun rt_1 => ?_)
    refine congrArg (Validation.reftype K rt_2 >>= ·) (funext fun rt_2 => ?_)
    by_cases m : matchesRef rt_2 rt_1 = true <;> by_cases m' : matchesRef rt_2 p.2 = true <;> simp [m, m'] <;> rfl
  have i_eq : instr K (.BR_ON_CAST l rt_1 rt_2) st = (Validation.label K l >>= fun ts => (match ts.reverse with | .REF n ht :: ts => pure (ts.reverse, RefType.REF n ht) | _ => throw (.mismatch "br_on_cast needs a label that takes a reference")) >>= fun p =>
      (if ¬matchesRef rt2 rt1 then throw (.mismatch "cast to a type that is not below the one before") else pure ()) >>= fun _ => (if ¬matchesRef rt2 p.2 then throw (.mismatch "label takes another type") else pure ()) >>= fun _ =>
      st.take (p.1 ++ [rt1.toValType]) >>= fun st => pure (st.give (p.1 ++ [(Spec.diffrt rt1 rt2).toValType]))) := by
    rw [i_eq, reftype_of e₁, reftype_of e₂]
    unfold Validation.refLabel
    rw [bind_assoc]; rfl
  rw [step?_bind i_eq, label?]
  refine agree_with_label h _ fun ts _ => ?_
  -- With `rt1` on top, `rt2` is put in its place, and the label takes that and the others.
  let end_ : Option (Unit × Stack) := (take? st [rt1.toValType]).bind fun st₁ => (take? (st₁.give [rt2.toValType]) ts).bind fun st₂ => some ((), (st₂.give ts.dropLast).give [(diff_ref_type rt1 rt2).toValType])
  let rest : Check Unit := pop_val_of checks rt1.toValType >>= fun _ => push_val rt2.toValType >>= fun _ => pop_vals checks ts >>= fun _ => push_vals ts.dropLast >>= fun _ => push_val (diff_ref_type rt1 rt2).toValType
  have body : Agree K s below (rest s) end_ := agree_take_one h _ fun _ _ st₁ h₁ =>
    (Agree.bind (g := fun p => (take? p.2 ts).bind fun st₂ => some ((), (st₂.give ts.dropLast).give [(diff_ref_type rt1 rt2).toValType])) (agree_push h₁ rt2.toValType) fun _ _ _ h₂ => agree_pop_vals rfl h₂ ts fun _ _ st₂ h₃ =>
      (Agree.bind (g := fun p => some ((), p.2.give [(diff_ref_type rt1 rt2).toValType])) (agree_push_vals ts.dropLast h₃) fun _ _ _ h₄ => agree_push h₄ _))
  have some_types : Agree K s below ((error_if ts.isEmpty >>= fun _ => rest) s) (if ts.isEmpty then none else end_) := agree_unless _ fun _ => body
  have all : Agree K s below ((error_if (!matchesVal rt2.toValType rt1.toValType) >>= fun _ => error_if ts.isEmpty >>= fun _ => rest) s) (if !matchesVal rt2.toValType rt1.toValType then none else if ts.isEmpty then none else end_) :=
    agree_unless _ fun _ => some_types
  refine (show Agree K s below _ _ from all).to ?_
  simp only [end_]
  rcases List.eq_nil_or_concat ts with rfl | ⟨us, t, rfl⟩
  · show (if !matchesVal rt2.toValType rt1.toValType then none else none) = none
    split <;> rfl
  · rw [List.concat_eq_append]
    have cut : (us ++ [t]).dropLast = us := by simp
    have some_ : (us ++ [t]).isEmpty = false := by simp
    rw [cut, some_, matchesVal_ref, toOption_bind]
    have turned : (us ++ [t]).reverse = t :: us.reverse := by simp
    rw [turned]
    -- What the label takes last is `rt2`, if that matches.
    have last (st₁ : Stack) : take? (st₁.give [rt2.toValType]) (us ++ [t]) = if matchesVal rt2.toValType t then take? st₁ us else none := by
      rw [take?_append, take?_give (us := [rt2.toValType]) (ts := [t]) st₁ rfl]
      have one : matchesAll [rt2.toValType] [t] = matchesVal rt2.toValType t := by simp [matchesAll]
      rw [one]; split <;> rfl
    simp only [last]
    cases t with
    | REF n ht =>
      have as_ref : matchesVal rt2.toValType (.REF n ht) = matchesRef rt2 (.REF n ht) := matchesVal_ref rt2 (.REF n ht)
      simp only [as_ref, pure, Except.pure, Except.toOption, Option.bind_some, List.reverse_reverse]
      by_cases m : matchesRef rt2 rt1 = true
      · by_cases m' : matchesRef rt2 (.REF n ht) = true
        · simp only [m, m', not_true_eq_false, ite_false, ite_true, Bool.not_true, Bool.false_eq_true]
          show _ = ((st.take (us ++ [rt1.toValType]) >>= fun st => pure (st.give (us ++ [(Spec.diffrt rt1 rt2).toValType])) : V Stack).toOption).map _
          rw [toOption_bind, show (st.take (us ++ [rt1.toValType])).toOption = take? st (us ++ [rt1.toValType]) from rfl, take?_append, Option.map_bind, Option.bind_assoc]
          refine Option.bind_congr fun st₁ _ => ?_
          refine Option.bind_congr fun st₂ _ => ?_
          have : (st₂.give us).give [(diff_ref_type rt1 rt2).toValType] = st₂.give (us ++ [(Spec.diffrt rt1 rt2).toValType]) := by simp [Stack.give, List.reverseAux_eq, diff_ref_type]
          rw [this]; rfl
        · simp only [m, m', Bool.false_eq_true, not_true_eq_false, not_false_eq_true, ite_false, ite_true, Bool.not_true]
          show ((take? st _).bind fun _ => (none : Option Stack).bind _) = none
          cases take? st [rt1.toValType] <;> rfl
      · simp only [m, Bool.false_eq_true, not_false_eq_true, ite_true, Bool.not_false]; rfl
    | _ =>
      -- No reference matches one of these.
      have no : (if !matchesVal rt2.toValType rt1.toValType then none else (take? st [rt1.toValType]).bind fun _ => (none : Option (Unit × Stack))) = none := by
        split
        · rfl
        · cases take? st [rt1.toValType] <;> rfl
      obtain ⟨n, ht⟩ := rt2
      exact no

/-! ### All of them -/

/-- spec 016 FR16: **every instruction that the document shows** is checked by the document's algorithm as validation checks it, and so as the rules say. -/
theorem same (i : Instr) : Same i := by
  intro K s st below op w h e
  cases i with
  | UNREACHABLE => exact same_unreachable w h e
  | DROP => exact same_drop w h e
  | SELECT ts => match ts with
    | none => exact same_select w h e
    | some [t] => exact same_select_t t w h e
    | some [] => cases e
    | some (_ :: _ :: _) => cases e
  | BINOP nt o => cases nt with
    | I32 =>
      have : o = (BinOp.Inn.ADD : BinOp.Inn .I32) := by
        by_cases m : o = (BinOp.Inn.ADD : BinOp.Inn .I32)
        · exact m
        · rw [show opcode? K (.BINOP .I32 o) = (if o = (BinOp.Inn.ADD : BinOp.Inn .I32) then some .i32_add else none) from rfl, ite_eq_right m] at e; cases e
      subst this; exact same_add w h e
    | _ => cases e
  | REF_IS_NULL => exact same_ref_is_null w h e
  | REF_AS_NON_NULL => exact same_ref_as_non_null w h e
  | REF_TEST rt => exact same_ref_test rt w h e
  | LOCAL_GET x => exact same_local_get x w h e
  | LOCAL_SET x => exact same_local_set x w h e
  | BR l => exact same_br l w h e
  | BR_IF l => exact same_br_if l w h e
  | BR_TABLE ls l => exact same_br_table ls l w h e
  | BR_ON_NULL l => exact same_br_on_null l w h e
  | BR_ON_CAST l a b => exact same_br_on_cast l a b w h e
  | RETURN => exact same_return w h e
  | CALL_REF tu => exact same_call_ref tu w h e
  | RETURN_CALL_REF tu => exact same_return_call_ref tu w h e
  | STRUCT_NEW x => exact same_struct_new x w h e
  | STRUCT_SET x i => exact same_struct_set x i w h e
  | THROW x => exact same_throw x w h e
  | _ => cases e

/-! ## Blocks

The binary format has a block as an opcode with its type, its instructions, and the opcode `end`. -/

/-- A clause of a `try_table` with its indices. -/
def handler : Catch → Handler
  | .CATCH x l => .catch_ x.toNat l.toNat
  | .CATCH_REF x l => .catch_ref x.toNat l.toNat
  | .CATCH_ALL l => .catch_all l.toNat
  | .CATCH_ALL_REF l => .catch_all_ref l.toNat

/-- The parameters and results of a block, with the types of an index looked up. -/
def typeOfBlock (K : Validation.Context) (bt : BlockType) : Option (List ValType × List ValType) := (Validation.blocktype K bt).toOption

mutual
/-- The opcodes of an instruction, if the document shows all of them. -/
def flat (K : Validation.Context) : Instr → Option (List Opcode)
  | .BLOCK bt is => (typeOfBlock K bt).bind fun (ts, us) => (flats { K with labels := us :: K.labels } is).map fun ops => .block ts us :: ops ++ [.end_]
  | .LOOP bt is => (typeOfBlock K bt).bind fun (ts, us) => (flats { K with labels := ts :: K.labels } is).map fun ops => .loop ts us :: ops ++ [.end_]
  | .IF_ELSE bt is is' => (typeOfBlock K bt).bind fun (ts, us) => (flats { K with labels := us :: K.labels } is).bind fun ops => (flats { K with labels := us :: K.labels } is').map fun ops' =>
      .if_ ts us :: ops ++ (if is'.isEmpty then [.end_] else .else_ :: ops' ++ [.end_])
  | .TRY_TABLE bt cs is => (typeOfBlock K bt).bind fun (ts, us) => (flats { K with labels := us :: K.labels } is).map fun ops => .try_table ts us (cs.map handler) :: ops ++ [.end_]
  | i => (opcode? K i).map fun op => [op]
termination_by structural i => i

/-- Those of several. -/
def flats (K : Validation.Context) : List Instr → Option (List Opcode)
  | [] => some []
  | i :: is => (flat K i).bind fun ops => (flats K is).map fun ops' => ops ++ ops'
termination_by structural is => is
end

theorem validateAll_append (c : Checks) : ∀ (ops ops' : List Opcode) (s : State), validateAll c (ops ++ ops') s = (validateAll c ops s).bind fun p => validateAll c ops' p.2
  | [], _, _ => rfl
  | op :: ops, ops', s => by
    show (validate c op s).bind (fun p => validateAll c (ops ++ ops') p.2) = ((validate c op s).bind fun p => validateAll c ops p.2).bind _
    cases validate c op s with
    | error _ => rfl
    | ok p => exact validateAll_append c ops ops' p.2

/-- What the opcodes of an instruction do is what validation does with it. -/
def SameFlat (i : Instr) : Prop := ∀ ⦃K : Validation.Context⦄ ⦃s : State⦄ ⦃st : Stack⦄ ⦃below : List ValType⦄ ⦃ops : List Opcode⦄, Validation.Written i → Shows K s st below → flat K i = some ops →
  Agree K s below (validateAll checks ops s) (step? K i st)

/-- The same of a sequence. -/
def SameFlats (is : List Instr) : Prop := ∀ ⦃K : Validation.Context⦄ ⦃s : State⦄ ⦃st : Stack⦄ ⦃below : List ValType⦄ ⦃ops : List Opcode⦄, (∀ i ∈ is, Validation.Written i) → Shows K s st below → flats K is = some ops →
  Agree K s below (validateAll checks ops s) ((instrs K is st).toOption.map fun st => ((), st))

theorem Agree.then {r : Except Unit (Unit × State)} {o : Option (Unit × Stack)} {f : State → Except Unit (β × State)} {g : Stack → Option (β × Stack)} (h : Agree K s₀ below r o)
    (k : ∀ s st, Shows K s st below → Agree K s below (f s) (g st)) : Agree K s₀ below (r.bind fun p => f p.2) (o.bind fun p => g p.2) := by
  cases h with
  | fail => exact .fail
  | ok h' l => exact (k _ _ h').later l

theorem same_flats : ∀ {is : List Instr}, (∀ i ∈ is, SameFlat i) → SameFlats is
  | [], _, K, s, st, below, ops, _, h, e => by cases e; exact agree_same h ()
  | i :: is, each, K, s, st, below, ops, w, h, e => by
    obtain ⟨ops₁, e₁, e⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨ops₂, e₂, rfl⟩ := Option.map_eq_some_iff.mp e
    rw [validateAll_append]
    refine (Agree.then (each i (by simp) (w i (by simp)) h e₁) (g := fun st => (instrs K is st).toOption.map fun st => ((), st)) fun s' st' h' => same_flats (fun i m => each i (by simp [m])) (fun i m => w i (by simp [m])) h' e₂).to ?_
    show ((instr K i st).toOption.map _).bind _ = ((instr K i st >>= fun st => instrs K is st).toOption).map _
    rw [toOption_bind, Option.map_bind]
    cases (instr K i st).toOption <;> rfl

/-- The instructions of a block: they are entered with its parameters, and the block is left with its results. What comes of it is validation's `own`. -/
theorem agree_own (h : Shows K s st below) (op : Origin) {ts us : List ValType} {is : List Instr} {ops : List Opcode} (each : ∀ i ∈ is, SameFlat i) (w : ∀ i ∈ is, Validation.Written i)
    (e : flats (inside K op ts us) is = some ops) {f : CtrlFrame → Check β} {g : Option (β × Stack)} (k : ∀ u, Agree K s below (f ⟨op, ts, us, s.vals.length, s.inits.length, u⟩ s) g) :
    Agree K s below ((validateAll checks ops (entered s op ts us)).bind fun p => (pop_ctrl checks >>= f) p.2) ((Validation.own (inside K op ts us) is ts us st.inits).toOption.bind fun _ => g) := by
  have run := same_flats each w (h.enter op ts us) e
  unfold Validation.own
  rw [toOption_bind]
  generalize validateAll checks ops (entered s op ts us) = r at run
  generalize hx : (instrs (inside K op ts us) is (fresh ts st)).toOption = x at run
  cases x with
  | none => cases run; exact .fail
  | some st' =>
    cases run with
    | ok h' l => exact agree_leave h rfl h' l k

theorem typeOfBlock_step {i : Instr} {bt : BlockType} {ts us : List ValType} {st : Stack} {f : List ValType × List ValType → V Stack} (run : instr K i st = (Validation.blocktype K bt >>= f)) (e : typeOfBlock K bt = some (ts, us)) :
    step? K i st = (f (ts, us)).toOption.map fun st => ((), st) := by
  rw [step?_bind run, show (Validation.blocktype K bt).toOption = some (ts, us) from e]; rfl

/-- What `end` does, where an `if` without `else` has an empty one. -/
theorem end_run (s : State) : validateAll checks [.end_] s = (pop_ctrl checks >>= fun frame => (if frame.opcode = .if_ then push_ctrl .else_ frame.start_types frame.end_types >>= fun _ => pop_ctrl checks >>= fun _ => push_vals frame.end_types
    else push_vals frame.end_types) >>= fun _ => pure ()) s := by
  show ((pop_ctrl checks >>= fun frame => _) s).bind _ = _
  rw [run_bind, run_bind]
  cases pop_ctrl checks s with
  | error _ => rfl
  | ok p =>
    obtain ⟨frame, s₁⟩ := p
    show Except.bind (Except.bind (Except.ok (frame, s₁)) _) _ = _
    by_cases c : frame.opcode = .if_
    · simp only [Except.bind, c, ite_true]
      show (((push_ctrl .else_ frame.start_types frame.end_types >>= fun _ => pop_ctrl checks >>= fun _ => push_vals frame.end_types) s₁).bind _) = _
      rw [run_bind]; rfl
    · simp only [Except.bind, c, ite_false]; rfl

/-- spec 016 FR16: a block is checked with a frame of its own: its instructions, and its `end`. -/
theorem agree_block (h : Shows K s st below) {op : Origin} (no_if : op ≠ .if_) {ts us : List ValType} {is : List Instr} {ops : List Opcode} (each : ∀ i ∈ is, SameFlat i) (w : ∀ i ∈ is, Validation.Written i)
    (e : flats (inside K op ts us) is = some ops) : Agree K s below (validateAll checks (ops ++ [.end_]) (entered s op ts us)) ((Validation.own (inside K op ts us) is ts us st.inits).toOption.bind fun _ => some ((), st.give us)) := by
  rw [validateAll_append]
  simp only [end_run]
  refine agree_own h op each w e fun u => ?_
  rw [ite_eq_right no_if]
  exact Agree.bind (g := fun p => some ((), p.2)) (agree_push_vals us h) fun _ _ _ h' => agree_pure h' ()

theorem agree_enter (h : Shows K s st below) (op : Origin) (ts us : List ValType) {ops : List Opcode} {g : Stack → Option (Unit × Stack)} (k : ∀ s' st', Shows K s' st' below → Agree K s' below (validateAll checks ops (entered s' op ts us)) (g st')) :
    Agree K s below ((pop_vals checks ts >>= fun _ => push_ctrl op ts us >>= fun _ => validateAll checks ops) s) ((take? st ts).bind g) := by
  refine agree_pop_vals rfl h ts fun _ s' st' h' => ?_
  rw [run_bind, push_ctrl_run]
  exact k s' st' h'

theorem first_opcode {op : Opcode} {x : Check α} {f : α → Check Unit} {ops : List Opcode} (e : validate checks op = (x >>= f)) (s : State) : validateAll checks (op :: ops) s = (x >>= fun a => f a >>= fun _ => validateAll checks ops) s := by
  show (validate checks op s).bind _ = _
  rw [e, run_bind, run_bind]
  cases x s <;> rfl

/-- What a block is in validation: the types that it takes, the check of what is in it, and the types that it gives. -/
theorem step?_block {i : Instr} {bt : BlockType} {ts us more : List ValType} {st : Stack} {x : Stack → V Unit} (b : typeOfBlock K bt = some (ts, us))
    (run : instr K i st = (Validation.blocktype K bt >>= fun p => if p = (ts, us) then st.take (ts ++ more) >>= fun st => x st >>= fun _ => pure (st.give us) else throw .arity)) :
    step? K i st = (take? st (ts ++ more)).bind fun st => (x st).toOption.bind fun _ => some ((), st.give us) := by
  rw [typeOfBlock_step run b, ite_eq_left rfl, toOption_bind, Option.map_bind]
  refine Option.bind_congr fun st' _ => ?_
  rw [Function.comp_apply, toOption_bind, Option.map_bind]
  cases (x st').toOption <;> rfl

theorem at_type {bt : BlockType} {ts us : List ValType} {f : List ValType × List ValType → V Stack} {y : V Stack} (b : typeOfBlock K bt = some (ts, us)) (e : f (ts, us) = y) :
    (Validation.blocktype K bt >>= f) = (Validation.blocktype K bt >>= fun p => if p = (ts, us) then y else throw .arity) := by
  unfold typeOfBlock at b
  cases h : Validation.blocktype K bt with
  | error _ => rw [h] at b; cases b
  | ok p =>
    rw [h] at b
    obtain rfl : p = (ts, us) := Option.some.inj b
    show f (ts, us) = if (ts, us) = (ts, us) then y else _
    rw [ite_eq_left rfl, e]

theorem same_block {bt : BlockType} {is : List Instr} (each : ∀ i ∈ is, SameFlat i) : SameFlat (.BLOCK bt is) := by
  intro K s st below ops w h e
  obtain ⟨⟨ts, us⟩, b, e⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨ops, e', rfl⟩ := Option.map_eq_some_iff.mp e
  rw [List.cons_append, first_opcode (x := pop_vals checks ts) (f := fun _ => push_ctrl .block ts us) rfl, step?_block (more := []) (x := fun st => Validation.own (inside K .block ts us) is ts us st.inits) b
    (at_type b (by rw [List.append_nil]; simp only [Validation.own, bind_assoc]; rfl)), List.append_nil]
  exact agree_enter h .block ts us fun s' st' h' => agree_block h' (by decide) each (Validation.allWritten_iff.mp w.2) e'

theorem same_loop {bt : BlockType} {is : List Instr} (each : ∀ i ∈ is, SameFlat i) : SameFlat (.LOOP bt is) := by
  intro K s st below ops w h e
  obtain ⟨⟨ts, us⟩, b, e⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨ops, e', rfl⟩ := Option.map_eq_some_iff.mp e
  rw [List.cons_append, first_opcode (x := pop_vals checks ts) (f := fun _ => push_ctrl .loop ts us) rfl, step?_block (more := []) (x := fun st => Validation.own (inside K .loop ts us) is ts us st.inits) b
    (at_type b (by rw [List.append_nil]; simp only [Validation.own, bind_assoc]; rfl)), List.append_nil]
  exact agree_enter h .loop ts us fun s' st' h' => agree_block h' (by decide) each (Validation.allWritten_iff.mp w.2) e'

/-! ### `if` and `else` -/

/-- An empty branch: what the block takes is what it gives. -/
theorem own_empty (K : Validation.Context) (ts us : List ValType) (inits : Array Bool) : Validation.own K [] ts us inits = Stack.finish { vals := ts.reverse, inits := inits } us := rfl

theorem same_if {bt : BlockType} {is is' : List Instr} (each : ∀ i ∈ is, SameFlat i) (each' : ∀ i ∈ is', SameFlat i) : SameFlat (.IF_ELSE bt is is') := by
  intro K s st below ops w h e
  obtain ⟨⟨ts, us⟩, b, e⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨ops, e₁, e⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨ops', e₂, rfl⟩ := Option.map_eq_some_iff.mp e
  have i_eq : instr K (.IF_ELSE bt is is') st = (Validation.blocktype K bt >>= fun p => if p = (ts, us) then st.take (ts ++ [.I32]) >>= fun st =>
      (Validation.own (inside K .if_ ts us) is ts us st.inits >>= fun _ => Validation.own (inside K .else_ ts us) is' ts us st.inits) >>= fun _ => pure (st.give us) else throw .arity) :=
    at_type b (by simp only [Validation.own, bind_assoc]; rfl)
  rw [List.cons_append, first_opcode (x := pop_val_of checks .I32) (f := fun _ => pop_vals checks ts >>= fun _ => push_ctrl .if_ ts us) rfl, step?_block b i_eq, take?_append, Option.bind_assoc]
  refine agree_take_one h .I32 fun _ s₁ st₁ h₁ => ?_
  rw [bind_assoc]
  refine agree_enter h₁ .if_ ts us fun s₂ st₂ h₂ => ?_
  rw [validateAll_append, toOption_bind, Option.bind_assoc]
  have second : ∀ u, Agree K s₂ below ((fun frame : CtrlFrame => push_ctrl .else_ frame.start_types frame.end_types >>= fun _ => validateAll checks ((if is'.isEmpty then [] else ops') ++ [.end_])) ⟨.if_, ts, us, s₂.vals.length, s₂.inits.length, u⟩ s₂)
      ((Validation.own (inside K .else_ ts us) is' ts us st₂.inits).toOption.bind fun _ => some ((), st₂.give us)) := by
    intro u
    show Agree K s₂ below ((push_ctrl .else_ ts us >>= fun _ => validateAll checks ((if is'.isEmpty then [] else ops') ++ [.end_])) s₂) _
    rw [run_bind, push_ctrl_run]
    have e₂' : flats (inside K .else_ ts us) is' = some (if is'.isEmpty then [] else ops') := by
      cases is' with
      | nil => rfl
      | cons _ _ => exact e₂
    exact agree_block h₂ (by decide) each' (Validation.allWritten_iff.mp w.2.2) e₂'
  cases is' with
  | nil =>
    -- The `end` of an `if` is that of an empty `else`, too.
    simp only [List.isEmpty_nil, ite_true, end_run]
    refine agree_own h₂ .if_ each (Validation.allWritten_iff.mp w.2.1) e₁ fun u => ?_
    have := second u
    show Agree K s₂ below (((push_ctrl .else_ ts us >>= fun _ => pop_ctrl checks >>= fun _ => push_vals us) >>= fun _ => pure ()) s₂) _
    -- An empty `else` that ends is popped with its own results.
    have same : ((push_ctrl .else_ ts us >>= fun _ => pop_ctrl checks >>= fun _ => push_vals us) >>= fun _ => pure ()) s₂ = (push_ctrl .else_ ts us >>= fun _ => validateAll checks [.end_]) s₂ := by
      rw [run_bind, run_bind, run_bind, push_ctrl_run]
      show (((pop_ctrl checks >>= fun _ => push_vals us) (entered s₂ .else_ ts us)).bind _) = validateAll checks [.end_] (entered s₂ .else_ ts us)
      obtain ⟨u', left⟩ := pop_ctrl_eq (c := checks) rfl (h₂.vals ▸ h₂.enter .else_ ts us) ⟨false, [], rfl, rfl⟩
      rw [end_run, run_bind, run_bind, left]
      split
      · show ((push_vals us s₂).bind _) = ((push_vals us >>= fun _ => pure ()) s₂)
        rw [run_bind]
      · rfl
    rw [same]; exact this
  | cons i is' =>
    have run (s' : State) : validateAll checks (.else_ :: ops' ++ [.end_]) s' = (pop_ctrl checks >>= fun frame => error_if (frame.opcode ≠ .if_) >>= fun _ => push_ctrl .else_ frame.start_types frame.end_types >>= fun _ => validateAll checks (ops' ++ [.end_])) s' := by
      rw [List.cons_append, first_opcode (x := pop_ctrl checks) (f := fun frame => error_if (frame.opcode ≠ .if_) >>= fun _ => push_ctrl .else_ frame.start_types frame.end_types) rfl]
      simp only [bind_assoc]
    simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false, run]
    exact agree_own h₂ .if_ each (Validation.allWritten_iff.mp w.2.1) e₁ fun u => second u

/-! ### `try_table` -/

/-- What a clause puts on the stack. -/
def handed (K : Validation.Context) : Catch → Option (List ValType)
  | .CATCH x _ => K.tags[x.toNat]?
  | .CATCH_REF x _ => (K.tags[x.toNat]?).map (· ++ [.REF none .EXN])
  | .CATCH_ALL _ => some []
  | .CATCH_ALL_REF _ => some [.REF none .EXN]

def labelOf : Catch → LabelIdx
  | .CATCH _ l | .CATCH_REF _ l | .CATCH_ALL l | .CATCH_ALL_REF l => l

theorem catching? (c : Catch) : (Validation.catching K c).toOption = (handed K c).bind fun ts => (K.labels[(labelOf c).toNat]?).bind fun us => if matchesAll ts us then some () else none := by
  have rest (ts : List ValType) (l : LabelIdx) (why : List ValType → Invalid) : (Validation.label K l >>= fun us => if matchesAll ts us then pure () else throw (why us) : V Unit).toOption = (K.labels[l.toNat]?).bind fun us => if matchesAll ts us then some () else none := by
    rw [toOption_bind, label?]
    exact Option.bind_congr fun us _ => toOption_if _ _
  cases c with
  | CATCH x l =>
    show (Validation.look "tag" K.tags x >>= fun ts => Validation.label K l >>= fun us => if matchesAll ts us then pure () else throw (.mismatch s!"the clause gives {Validation.listText ts}, and its label takes {Validation.listText us}") : V Unit).toOption = _
    rw [toOption_bind, look?]
    exact Option.bind_congr fun ts _ => rest ts l _
  | CATCH_REF x l =>
    show (Validation.look "tag" K.tags x >>= fun ts => Validation.label K l >>= fun us => if matchesAll (ts ++ [.REF none .EXN]) us then pure () else
      throw (.mismatch s!"the clause gives {Validation.listText (ts ++ [.REF none .EXN])}, and its label takes {Validation.listText us}") : V Unit).toOption = _
    rw [toOption_bind, look?, handed, Option.bind_map]
    exact Option.bind_congr fun ts _ => rest (ts ++ [.REF none .EXN]) l _
  | CATCH_ALL l => exact rest [] l _
  | CATCH_ALL_REF l => exact rest [.REF none .EXN] l _

/-- The check of a clause in the algorithm. -/
def check_handler (handler : Handler) : Check Unit := label handler.label >>= fun us => push_ctrl .catch_ [] us >>= fun _ => (match handler with
    | .catch_ x _ => tagParams x >>= push_vals
    | .catch_ref x _ => tagParams x >>= fun ts => push_vals ts >>= fun _ => push_val (.REF none .EXN)
    | .catch_all _ => pure ()
    | .catch_all_ref _ => push_val (.REF none .EXN)) >>= fun _ => pop_ctrl checks >>= fun _ => pure ()

/-- spec 016 FR16: **a clause of a `try_table`** is checked with a frame for its label, on which it puts what it hands on. -/
theorem agree_handler (h : Shows K s st below) (c : Catch) : Agree K s below (check_handler (handler c) s) ((Validation.catching K c).toOption.map fun _ => ((), st)) := by
  have label_eq : (handler c).label = (labelOf c).toNat := by cases c <;> rfl
  rw [catching?]
  have turn : ((handed K c).bind fun ts => (K.labels[(labelOf c).toNat]?).bind fun us => if matchesAll ts us then some () else none).map (fun _ => ((), st)) =
      (K.labels[(labelOf c).toNat]?).bind fun us => (handed K c).bind fun ts => if matchesAll ts us then some ((), st) else none := by
    cases handed K c with
    | none => cases K.labels[(labelOf c).toNat]? <;> rfl
    | some ts => cases K.labels[(labelOf c).toNat]? with
      | none => rfl
      | some us => simp only [Option.bind_some]; split <;> rfl
  rw [turn]
  unfold check_handler
  rw [label_eq]
  refine agree_with_label h _ fun us _ => ?_
  rw [run_bind, push_ctrl_run]
  have h' := h.enter .catch_ [] us
  have same : Later (entered s .catch_ [] us) (entered s .catch_ [] us) := ⟨false, [], rfl, rfl⟩
  -- Leaving the frame with these types on its stack.
  have leave : ∀ (ts : List ValType) {s' : State} {st' : Stack}, Shows (inside K .catch_ [] us) s' st' (st.vals ++ below) → Later (entered s .catch_ [] us) s' → st' = (fresh [] st).give ts →
      Agree K s below ((pop_ctrl checks >>= fun _ => pure ()) s') (if matchesAll ts us then some ((), st) else none) := by
    intro ts s' st' h'' l e
    subst e
    refine (agree_leave h (c := checks) rfl h'' l (f := fun _ => pure ()) fun _ => agree_pure h ()).to ?_
    rw [finish?_eq]
    by_cases len : ts.length = us.length
    · rw [take?_give _ len]; split <;> rfl
    · have no : matchesAll ts us = false := Bool.eq_false_iff.mpr fun m => len (matchesAll_length m)
      rw [no]
      rw [take?_eq]
      have vals : ((fresh [] st).give ts).vals = ts.reverse := by simp [Stack.give, List.reverseAux_eq]
      rw [vals]
      by_cases few : ts.length < us.length
      · have : ¬(us.length - (ts.reverse.take us.length).length = 0 ∨ ((fresh [] st).give ts).unreachable = true) := by simp [Stack.give]; omega
        simp only [this, false_and, ite_false]; rfl
      · have some_left : (ts.reverse.drop us.length).isEmpty = false := by simp; omega
        split
        · simp only [Option.bind_some, some_left]; rfl
        · rfl
  cases c with
  | CATCH x l =>
    show Agree K s below (((tagParams x.toNat >>= push_vals) >>= fun _ => pop_ctrl checks >>= fun _ => pure ()) (entered s .catch_ [] us)) ((K.tags[x.toNat]?).bind _)
    rw [bind_assoc, run_bind, tagParams_run h']
    show Agree K s below ((match K.tags[x.toNat]? with | some ts => _ | none => _ : Except Unit (List ValType × State)).bind _) _
    cases K.tags[x.toNat]? with
    | none => exact .fail
    | some ts =>
      show Agree K s below ((push_vals ts >>= fun _ => pop_ctrl checks >>= fun _ => pure ()) (entered s .catch_ [] us)) _
      rw [run_bind, push_vals_run]
      exact leave ts (pushed h' ts).1 (pushed h' ts).2 rfl
  | CATCH_REF x l =>
    show Agree K s below (((tagParams x.toNat >>= fun ts => push_vals ts >>= fun _ => push_val (.REF none .EXN)) >>= fun _ => pop_ctrl checks >>= fun _ => pure ()) (entered s .catch_ [] us)) (((K.tags[x.toNat]?).map _).bind _)
    rw [bind_assoc, run_bind, tagParams_run h']
    show Agree K s below ((match K.tags[x.toNat]? with | some ts => _ | none => _ : Except Unit (List ValType × State)).bind _) _
    cases K.tags[x.toNat]? with
    | none => exact .fail
    | some ts =>
      have both : (push_vals ts >>= fun _ => push_val (.REF none .EXN)) (entered s .catch_ [] us) = push_vals (ts ++ [.REF none .EXN]) (entered s .catch_ [] us) := by
        rw [run_bind, push_vals_run, push_vals_run, List.reverse_append]; rfl
      show Agree K s below (((push_vals ts >>= fun _ => push_val (.REF none .EXN)) >>= fun _ => pop_ctrl checks >>= fun _ => pure ()) (entered s .catch_ [] us)) _
      rw [run_bind, both, push_vals_run]
      exact leave (ts ++ [.REF none .EXN]) (pushed h' _).1 (pushed h' _).2 rfl
  | CATCH_ALL l => exact leave [] h' same rfl
  | CATCH_ALL_REF l => exact leave [.REF none .EXN] (pushed h' [.REF none .EXN]).1 (pushed h' [.REF none .EXN]).2 rfl

theorem agree_handlers : ∀ (cs : List Catch) {s : State}, Shows K s st below → Agree K s below ((cs.map handler).forM check_handler s) ((cs.forM (Validation.catching K) : V Unit).toOption.map fun _ => ((), st))
  | [], _, h => agree_same h ()
  | c :: cs, s, h => by
    show Agree K s below ((check_handler (handler c) >>= fun _ => (cs.map handler).forM check_handler) s) ((Validation.catching K c >>= fun _ => cs.forM (Validation.catching K) : V Unit).toOption.map _)
    have first := agree_handler h c
    rw [run_bind, toOption_bind, Option.map_bind]
    generalize check_handler (handler c) s = r at first
    cases e : (Validation.catching K c).toOption with
    | none => rw [e] at first; cases first; exact .fail
    | some _ =>
      rw [e] at first
      cases first with
      | ok h' l => exact (agree_handlers cs h').later l

theorem same_try_table {bt : BlockType} {cs : List Catch} {is : List Instr} (each : ∀ i ∈ is, SameFlat i) : SameFlat (.TRY_TABLE bt cs is) := by
  intro K s st below ops w h e
  obtain ⟨⟨ts, us⟩, b, e⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨ops, e', rfl⟩ := Option.map_eq_some_iff.mp e
  have checked : validate checks (.try_table ts us (cs.map handler)) = (pop_vals checks ts >>= fun _ => (cs.map handler).forM check_handler >>= fun _ => push_ctrl .try_table ts us) := by
    show (pop_vals checks ts >>= fun _ => (cs.map handler).forM _ >>= fun _ => push_ctrl .try_table ts us) = _
    have one : ∀ c : Catch, (label (handler c).label >>= fun us => push_ctrl .catch_ [] us >>= fun _ => _ : Check Unit) = check_handler (handler c) := fun c => rfl
    refine congrArg (pop_vals checks ts >>= ·) (funext fun _ => ?_)
    refine congrArg (fun f => (cs.map handler).forM f >>= fun _ => push_ctrl .try_table ts us) (funext fun c => ?_)
    cases c <;> simp only [check_handler, bind_assoc] <;> rfl
  rw [List.cons_append, first_opcode checked, step?_block (more := []) (x := fun st => cs.forM (Validation.catching K) >>= fun _ => Validation.own (inside K .try_table ts us) is ts us st.inits) b
    (at_type b (by rw [List.append_nil]; simp only [Validation.own, bind_assoc]; rfl)), List.append_nil]
  refine agree_pop_vals rfl h ts fun _ s' st' h' => ?_
  rw [bind_assoc, toOption_bind, Option.bind_assoc]
  have first := agree_handlers cs h'
  rw [run_bind]
  generalize (cs.map handler).forM check_handler s' = r at first
  cases e : (cs.forM (Validation.catching K) : V Unit).toOption with
  | none => rw [e] at first; cases first; exact .fail
  | some _ =>
    rw [e] at first
    cases first with
    | @ok _ s₂ _ h₂ l =>
      show Agree K s' below ((push_ctrl .try_table ts us >>= fun _ => validateAll checks (ops ++ [.end_])) s₂) _
      rw [run_bind, push_ctrl_run]
      exact (agree_block (op := .try_table) (ts := ts) (us := us) h₂ (by decide) each (Validation.allWritten_iff.mp w.2) e').later l

/-! ## Whole expressions -/

/-- spec 016 FR16: **the opcodes of an instruction** are checked as validation checks it, however deep in blocks it is. -/
theorem same_flat (i : Instr) : SameFlat i := by
  have smaller {is : List Instr} (l : sizeOf is < sizeOf i) : ∀ j ∈ is, SameFlat j := fun j m => by
    have := List.sizeOf_lt_of_mem m
    exact same_flat j
  have single (one : ∀ K, flat K i = (opcode? K i).map fun op => [op]) : SameFlat i := by
    intro K s st below ops w h e
    rw [one] at e
    obtain ⟨op, e', rfl⟩ := Option.map_eq_some_iff.mp e
    refine (Agree.bind (g := fun p => some ((), p.2)) (same i w h e') fun _ _ _ h' => agree_pure h' () : Agree K s below ((validate checks op >>= fun _ => pure ()) s) _).to ?_
    unfold step?
    cases (instr K i st).toOption <;> rfl
  cases i with
  | BLOCK bt is => exact same_block (smaller (by simp; omega))
  | LOOP bt is => exact same_loop (smaller (by simp; omega))
  | IF_ELSE bt is is' => exact same_if (smaller (by simp; omega)) (smaller (by simp; omega))
  | TRY_TABLE bt c is => exact same_try_table (smaller (by simp; omega))
  | _ => exact single fun _ => rfl
termination_by sizeOf i
decreasing_by all_goals (first | omega | (simp; omega))

/-- The variables for an expression in this context: "every function has an implicit outermost label that corresponds to an implicit block frame", and its locals have a value or not. -/
def State.start (K : Validation.Context) (us : List ValType) (inits : Array Bool) : State where
  return_types := us
  types := K.types.toList
  locals := K.locals.toList
  locals_init := inits.toList
  globals := K.globals.toList
  funcs := K.funcs.toList.map fun f => .FUNC f.2.1 f.2.2
  tables := K.tables.toList
  mems := K.mems.toList
  tags := K.tags.toList.map fun ts => .FUNC ts []
  vals := []
  inits := []
  ctrls := [⟨.func, [], us, 0, 0, false⟩]

/-- The document's algorithm on the opcodes of an expression: all of them, and its `end`. -/
def accepts (ops : List Opcode) (s : State) : Bool := (validateAll checks (ops ++ [.end_]) s).toOption.isSome

end Wasm.Algorithm

namespace Wasm

open Algorithm Types Validation

variable {cs : List DefType}

/-- spec 016 FR16: **the document's validation algorithm finds what the rules derive.** In a context of the rules, and for the one that validation has for it, the algorithm accepts the opcodes of a function's expression, of the
instructions that the document shows, exactly if the rules derive that it has the function's results. -/
theorem Algorithm.is_the_rules {C : Wasm.Context} {K : Validation.Context} (s : Stands C cs K) {e : Expr} (w : AllWritten e) {us : List ValType} (gu : ∀ t ∈ us, Good C t) (labels : C.LABELS = [us]) (ret : C.RETURN = some us)
    {inits : Array Bool} (size : inits.size = C.LOCALS.length) (set : ∀ x : Nat, inits[x]? = some true ↔ ∃ t, C.LOCALS[x]? = some ⟨.SET, t⟩) {ops : List Opcode} (shown : flats K e = some ops) :
    accepts ops (State.start K (us.map (close cs)) inits) = true ↔ Spec.Expr_ok C e us := by
  rw [← expr_ok s w gu size set]
  let rs := us.map (close cs)
  let s₀ : State := State.start K rs inits
  have here : K.labels = [rs] := by rw [s.labels, labels]; rfl
  -- The variables of the algorithm have what validation begins with.
  have shows_ : Shows K s₀ { inits := inits } [] := {
    return_types := by rw [s.results, ret]; rfl
    types := rfl, locals := rfl, globals := rfl, funcs := rfl, tables := rfl, mems := rfl, tags := rfl
    labels := here
    frame := ⟨_, _, rfl, rfl, rfl⟩
    vals := rfl
    inits := rfl
    size := by rw [size, s.locals]; simp
    shapes := fun x => by
      have all := s.shapes x
      rw [s.types, List.getElem?_toArray, s.ready.closed.each, List.getElem?_map]
      cases t : C.TYPES[x]? with
      | none =>
        have : K.shapes[x]? = none := by rw [Array.getElem?_eq_none_iff, s.shapesSize]; exact List.getElem?_eq_none_iff.mp t
        rw [this]; rfl
      | some d =>
        obtain ⟨ct, ⟨un⟩, _, _, h⟩ := all d t
        rw [h]; exact (unroll_closed un).2
    sizes := by rw [s.shapesSize, s.types, List.size_toArray]; exact (congrArg List.length s.ready.closed.each).symm ▸ (by simp) }
  have run := same_flats (fun i _ => same_flat i) (allWritten_iff.mp w) shows_ shown
  -- The frame of the function is popped by the last `end`, and its results are left.
  let empty : State := { s₀ with ctrls := [] }
  have popped : ∀ {s' : State} {st' : Stack}, Shows K s' st' [] → Later s₀ s' → (validateAll checks [.end_] s').toOption.isSome = (st'.finish rs).toOption.isSome := by
    intro s' st' h' l
    have start : s₀ = entered empty .func [] rs := rfl
    obtain ⟨u, e⟩ := pop_ctrl_eq (c := checks) rfl (s := empty) (op := .func) (ts := []) (us := rs) h' (start ▸ l)
    rw [end_run, run_bind, e]
    split
    · next yes =>
      rw [yes]
      show ((push_vals rs >>= fun _ => pure ()) empty).toOption.isSome = true
      rw [run_bind, push_vals_run]; rfl
    · next no => rw [show (Except.error () : Except Unit _).bind _ = .error () from rfl]; simpa [Except.toOption] using no
  have whole : accepts ops s₀ = (expr K e rs inits).toOption.isSome := by
    unfold accepts
    rw [validateAll_append]
    show _ = ((instrs K e { inits := inits }) >>= fun st => st.finish rs : V Unit).toOption.isSome
    rw [toOption_bind]
    generalize validateAll checks ops s₀ = r at run
    cases h : (instrs K e { inits := inits }).toOption with
    | none => rw [h] at run; cases run; rfl
    | some st' =>
      rw [h] at run
      cases run with
      | ok h' l => exact popped h' l
  rw [whole]
  cases expr K e rs inits with
  | error _ => simp [Except.toOption]
  | ok _ => simp [Except.toOption]

end Wasm
