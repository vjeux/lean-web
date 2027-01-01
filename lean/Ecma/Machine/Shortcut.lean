import Ecma.Machine.Bind
import Ecma.Machine.JsonValue

/-!
# Answers that are known without the steps

Some algorithms are asked the same thing again and again, and take many steps to say it. For each of these a function here has the answer, for the
arguments that it knows of. A call asks it first (`Ecma.Machine.enter`), and goes through the steps of the text when it has none.

What such a function answers is what the steps return, for all arguments. The theorems about that run the steps of the text alone
(`Program.plain`): `EcmaEngine.ShortcutCorrect.answers_are_the_steps`.
-/

namespace Ecma.Machine

open Notation

variable {M : Model}

/-! ## The name that an identifier is

StringValue of an |IdentifierName| (§13.1.2): "the String value whose code units are the UTF-16 encoding of the code points" that IdentifierCodePoints
(§12.7.1.2) gives. A name can have escapes in it: `\u0061` and `\u{61}` are `a`. -/

/-- The alternatives of |HexDigit|, each with its MV (§12.9.3.1). -/
def digits : List (Name × Nat) :=
  [(n%"HexDigit.1", 0), (n%"HexDigit.2", 1), (n%"HexDigit.3", 2), (n%"HexDigit.4", 3), (n%"HexDigit.5", 4), (n%"HexDigit.6", 5),
    (n%"HexDigit.7", 6), (n%"HexDigit.8", 7), (n%"HexDigit.9", 8), (n%"HexDigit.10", 9), (n%"HexDigit.11", 10), (n%"HexDigit.12", 11),
    (n%"HexDigit.13", 12), (n%"HexDigit.14", 13), (n%"HexDigit.15", 14), (n%"HexDigit.16", 15), (n%"HexDigit.17", 10), (n%"HexDigit.18", 11),
    (n%"HexDigit.19", 12), (n%"HexDigit.20", 13), (n%"HexDigit.21", 14), (n%"HexDigit.22", 15)]

/-- MV of a |HexDigit| (§12.9.3.1). -/
def digitOf : ParseNode → Option Nat
  | .node _ alt .. => find? alt digits
  | _ => none

/-- MV of |HexDigits| or |CodePoint| (§12.9.3.1), when the digits behind it are worth `rest`, and `unit` is what one more in front of them counts. The last
digit is the outermost: `\u{61}` has the 1 beside the |HexDigits| that is the 6. -/
def hexOnto : (unit rest : Nat) → ParseNode → Option Nat
  | unit, rest, .node _ alt _ _ _ _ [k] _ => match Nat.beq alt n%"CodePoint.1" with
    | true => hexOnto unit rest k
    | false => match Nat.beq alt n%"HexDigits.1", digitOf k with
      | true, some d => some (d * unit + rest)
      | _, _ => none
  | unit, rest, .node _ alt _ _ _ _ [k, d] _ => match Nat.beq alt n%"HexDigits.2", digitOf d with
    | true, some d => hexOnto (unit * 16) (d * unit + rest) k
    | _, _ => none
  | _, _, _ => none

/-- The digits of |HexDigits| or |CodePoint|, in front of `behind`. -/
def hexDigitsOf : (behind : List Nat) → ParseNode → Option (List Nat)
  | behind, .node _ alt _ _ _ _ [k] _ => match Nat.beq alt n%"CodePoint.1" with
    | true => hexDigitsOf behind k
    | false => match Nat.beq alt n%"HexDigits.1", digitOf k with
      | true, some d => some (d :: behind)
      | _, _ => none
  | behind, .node _ alt _ _ _ _ [k, d] _ => match Nat.beq alt n%"HexDigits.2", digitOf d with
    | true, some d => hexDigitsOf (d :: behind) k
    | _, _ => none
  | _, _ => none

/-- The number that these digits have, when those before them have `n`. -/
def hexNumber (n : Nat) (ds : List Nat) : Nat := ds.foldl (fun n d => n * 16 + d) n

theorem hexNumber_last (ds : List Nat) (d : Nat) : hexNumber 0 (ds ++ [d]) = hexNumber 0 ds * 16 + d := by
  unfold hexNumber; rw [List.foldl_append]; rfl

theorem hexOnto_digits : ∀ (n : ParseNode) (behind : List Nat) (unit rest : Nat), (hexDigitsOf behind n = none ∧ hexOnto unit rest n = none) ∨
    ∃ ds, hexDigitsOf behind n = some (ds ++ behind) ∧ hexOnto unit rest n = some (hexNumber 0 ds * unit + rest)
  | .node i a p s x y [k] cs, behind, unit, rest => by
    unfold hexDigitsOf hexOnto
    split
    · exact hexOnto_digits k behind unit rest
    · split
      · next d _ _ => exact .inr ⟨[d], rfl, by rw [show hexNumber 0 [d] = d from Nat.zero_add d]⟩
      · exact .inl ⟨rfl, rfl⟩
  | .node i a p s x y [k, d] cs, behind, unit, rest => by
    unfold hexDigitsOf hexOnto
    split
    · next d _ _ =>
      rcases hexOnto_digits k (d :: behind) (unit * 16) (d * unit + rest) with h | ⟨ds, h₁, h₂⟩
      · exact .inl h
      · refine .inr ⟨ds ++ [d], by rw [h₁, List.append_assoc]; rfl, ?_⟩
        rw [h₂, hexNumber_last, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm 16 unit, Nat.add_assoc]
    · exact .inl ⟨rfl, rfl⟩
  | .absent, _, _, _ | .term _ _, _, _, _ | .node _ _ _ _ _ _ [] _, _, _, _ | .node _ _ _ _ _ _ (_ :: _ :: _ :: _) _, _, _, _ => .inl ⟨by unfold hexDigitsOf; rfl, by unfold hexOnto; rfl⟩

/-- `hexOnto`, from the first digit on: `unit` would be a number with as many digits as there are. -/
def hexOntoByDigits (unit rest : Nat) (n : ParseNode) : Option Nat := match hexDigitsOf [] n with
  | some ds => some (hexNumber 0 ds * unit + rest)
  | none => none

/-- spec 011 FR17: the loop is the definition. -/
@[csimp] theorem hexOnto_eq : @hexOnto = @hexOntoByDigits := by
  funext unit rest n
  unfold hexOntoByDigits
  rcases hexOnto_digits n [] unit rest with ⟨h₁, h₂⟩ | ⟨ds, h₁, h₂⟩
  · rw [h₁, h₂]
  · rw [h₁, h₂, List.append_nil]

/-- The digits without the zeros in front. -/
def withoutZeros : List Nat → List Nat
  | [] => []
  | d :: ds => match d with
    | 0 => withoutZeros ds
    | d + 1 => (d + 1) :: ds

theorem withoutZeros_eq : ∀ ds : List Nat, hexNumber 0 (withoutZeros ds) = hexNumber 0 ds
  | [] => rfl
  | 0 :: ds => by
    show hexNumber 0 (withoutZeros ds) = hexNumber 0 ds
    exact withoutZeros_eq ds
  | (_ + 1) :: _ => rfl

/-- The number that these digits have, when at most 1,024 are left without the zeros in front: each further digit takes as long as the number has digits, which the steps are a better place for. -/
def hexNumberOf (ds : List Nat) : Option Nat := match withoutZeros ds with
  | ds => match Nat.ble ds.length 1024 with
    | true => some (hexNumber 0 ds)
    | false => none

theorem hexNumberOf_eq {ds : List Nat} {v : Nat} (h : hexNumberOf ds = some v) : v = hexNumber 0 ds := by
  unfold hexNumberOf at h
  simp only at h
  split at h
  · cases h; exact withoutZeros_eq ds
  · cases h

/-- MV of |HexDigits| that are some |HexDigits| and a |HexDigit| (§12.9.3.1). -/
def hexOf (k d : ParseNode) : Option Nat := match digitOf d with
  | some d => match hexDigitsOf [d] k with
    | some ds => hexNumberOf ds
    | none => none
  | none => none

/-- MV of |Hex4Digits| (§12.9.3.1). -/
def fourOf : ParseNode → Option Nat
  | .node _ alt _ _ _ _ [a, b, c, d] _ => match Nat.beq alt n%"Hex4Digits.1", digitOf a, digitOf b, digitOf c, digitOf d with
    | true, some a, some b, some c, some d => some (4096 * a + 256 * b + 16 * c + d)
    | _, _, _, _, _ => none
  | _ => none

/-- The one code point that a part of a text is, if it is one. -/
def pointAt (text : M.Str) (start stop : Nat) : Option Nat :=
  match Nat.beq stop (start + 1) with
  | true => M.strUnit text start
  | false => match Prim.codePointsOf (M.strUnits (M.strSub text start stop)) with
    | [cp] => some cp
    | _ => none

/-- IdentifierCodePoint of a |UnicodeEscapeSequence| (§12.7.1.3). -/
def escapeOf : ParseNode → Option Nat
  | .node _ alt _ _ _ _ [.term _ _, .node i a p s x y ks cs] _ => match Nat.beq alt n%"UnicodeEscapeSequence.1" with
    | true => fourOf (.node i a p s x y ks cs)
    | false => none
  | .node _ alt _ _ _ _ [.term _ _, .node i a p s x y ks cs, .term _ _] _ => match Nat.beq alt n%"UnicodeEscapeSequence.2" with
    | true => hexOnto 1 0 (.node i a p s x y ks cs)
    | false => none
  | _ => none

/-- IdentifierCodePoint of an |IdentifierStart| or |IdentifierPart| (§12.7.1.3). -/
def pointOf (text : M.Str) : ParseNode → Option Nat
  | .node _ alt _ _ _ _ [.node _ _ _ _ start stop _ _] _ => match Nat.beq alt n%"IdentifierPart.1" || Nat.beq alt n%"IdentifierStart.1" with
    | true => pointAt text start stop
    | false => none
  | .node _ alt _ _ _ _ [.term _ _, .node i a p s x y ks cs] _ => match Nat.beq alt n%"IdentifierPart.2" || Nat.beq alt n%"IdentifierStart.2" with
    | true => escapeOf (.node i a p s x y ks cs)
    | false => none
  | _ => none

/-- IdentifierCodePoints of an |IdentifierName| (§12.7.1.2), in front of `rest`. -/
def pointsOnto (text : M.Str) : (rest : List Nat) → ParseNode → Option (List Nat)
  | rest, .node _ alt _ _ _ _ [c] _ => match Nat.beq alt n%"IdentifierName.1", pointOf text c with
    | true, some cp => some (cp :: rest)
    | _, _ => none
  | rest, .node _ alt _ _ _ _ [n, c] _ => match Nat.beq alt n%"IdentifierName.2", pointOf text c with
    | true, some cp => pointsOnto text (cp :: rest) n
    | _, _ => none
  | _, _ => none

/-- The String with these code points, if they are some and a String can have so many. One that has not even room for two code units has no names here. -/
def stringOfPoints (cps : List Nat) : Option M.Str :=
  let us := Prim.encode cps
  match Nat.ble 2 M.limits.stringLength && cps.all (Nat.ble · 0x10FFFF), Prim.tooLong M us.length with
  | true, none => some (M.strOfUnits us)
  | _, _ => none

/-- StringValue of an |IdentifierName|. `tree` is the record of the text that it is in. -/
def nameOf (σ : M.Store) (tree : Ref) (n : ParseNode) : Option M.Str :=
  match M.field σ tree n%"Text" with
  | .text s => match pointsOnto s [] n with
    | some cps => stringOfPoints cps
    | none => none
  | _ => none

/-- The same, of a value. -/
def nameOfNode (σ : M.Store) : Value M → Option (Value M)
  | .node t n => match nameOf σ t n with
    | some s => some (.str s)
    | none => none
  | _ => none

/-! ## Whether a call is in tail position

IsInTailPosition (§15.10.1) asks HasCallInTailPosition of the whole body of the function, for each call that runs in strict mode code. The rules of that
operation (§15.10.2) are of a few forms: "Return *false*", "Return HasCallInTailPosition of |Statement|", "If this is _call_, return *true*". So a function
here reads the form of each rule from the program and asks the children, without an activation for each node. It knows no alternative by name: a text that
changes a rule changes what is read, and a rule of another form has no answer. -/

/-- One question of a rule: an operation, the parameter that has the child, whether it is asked with the argument of the operation, and whether only when the
child is there. -/
structure Question where
  op : Name
  child : Nat
  passes : Bool := true
  optional : Bool := false

/-- What the steps of a rule say, for an operation that answers yes or no. -/
inductive Form where
  | says (b : Bool)
  /-- Whether the node is the argument. -/
  | isArgument
  /-- Whether one of these is so: the first one that is ends it. -/
  | any (questions : List Question)
  /-- `first`, or `second` unless `stop` is so of the child of `first`: a list of statements that can have declarations with `using`. -/
  | unless (first : Question) (stop : Name) (second : Question)
  /-- `op` of what the first child covers. -/
  | covered (nt op : Name)

/-- Where the values of a rule are: the node in the first local, `kids` children behind it, then the argument if there is one, then the others up to `size`. -/
structure Places where
  kids : Nat
  hasArgument : Bool
  size : Nat

/-- The local with the argument, or the first one without a value when there is no argument. -/
def Places.argument (p : Places) : Nat := p.kids + 1

/-- Whether a local has no value at the start. -/
def Places.isFree (p : Places) (t : Nat) : Bool :=
  Nat.blt t p.size && match p.hasArgument with
    | true => Nat.blt p.argument t
    | false => Nat.ble p.argument t

/-- The question that a call with these arguments is. -/
def Places.question (p : Places) (op : Name) : List Exp → Option Question
  | [.var x] => match Nat.ble 1 x && Nat.ble x p.kids with
    | true => some { op, child := x, passes := false }
    | false => none
  | [.var x, .var y] => match Nat.ble 1 x && Nat.ble x p.kids && Nat.beq y p.argument && p.hasArgument with
    | true => some { op, child := x }
    | false => none
  | _ => none

/-- The form of some steps. -/
def Places.form (p : Places) (code : List Instr) : Option Form :=
  match code with
  | [.ret (.lit (.bool b))] => some (.says b)
  | [.branch (.is (.var x) (.var y)) one, .ret (.lit (.bool true)), .ret (.lit (.bool false))] =>
    match Nat.beq x 0 && Nat.beq y p.argument && p.hasArgument && Nat.beq one 1 with
    | true => some .isArgument
    | false => none
  | [.call t (.sdo op) args, .ret (.var t')] => match p.question op args, p.isFree t && Nat.beq t' t with
    | some q, true => some (.any [q])
    | _, _ => none
  | [.branch (.isPresent (.var x)) two, .call t (.sdo op) args, .ret (.var t'), .ret (.lit (.bool false))] =>
    match p.question op args with
    | some q => match p.isFree t && Nat.beq t' t && Nat.beq x q.child && Nat.beq two 2 with
      | true => some (.any [{ q with optional := true }])
      | false => none
    | none => none
  | [.eval c (.prim .covered [.lit (.nonterminal nt), .var x]), .call t (.sdo op) [.var c', .var y], .ret (.var t')] =>
    match p.isFree c && p.isFree t && Nat.beq x 1 && Nat.ble 1 p.kids && Nat.beq c' c && Nat.beq y p.argument && p.hasArgument && Nat.beq t' t with
    | true => some (.covered nt op)
    | false => none
  | [.call t (.sdo op) args, .branch (.is (.var t') (.lit (.bool true))) one, .ret (.lit (.bool true)), .call u (.sdo op') args', .ret (.var u')] =>
    match p.question op args, p.question op' args', p.isFree t && p.isFree u && Nat.beq t' t && Nat.beq one 1 && Nat.beq u' u with
    | some q, some r, true => some (.any [q, r])
    | _, _, _ => none
  | [.call t (.sdo op) args, .branch (.is (.var t') (.lit (.bool true))) one, .ret (.lit (.bool true)), .call u (.sdo op') args',
      .branch (.is (.var u') (.lit (.bool true))) one', .ret (.lit (.bool true)), .ret (.lit (.bool false))] =>
    match p.question op args, p.question op' args', p.isFree t && p.isFree u && Nat.beq t' t && Nat.beq one 1 && Nat.beq u' u && Nat.beq one' 1 with
    | some q, some r, true => some (.any [q, r])
    | _, _, _ => none
  | [.call t (.sdo op) args, .branch (.is (.var t') (.lit (.bool true))) one, .ret (.lit (.bool true)), .call u (.sdo stop) [.var x],
      .branch (.is (.var u') (.lit (.bool true))) one', .ret (.lit (.bool false)), .call w (.sdo op') args', .ret (.var w')] =>
    match p.question op args, p.question op' args' with
    | some q, some r =>
      match p.isFree t && p.isFree u && p.isFree w && Nat.beq t' t && Nat.beq one 1 && Nat.beq u' u && Nat.beq one' 1 && Nat.beq w' w && Nat.beq x q.child with
      | true => some (.unless q stop r)
      | false => none
    | _, _ => none
  | [.eval s (.lit (.bool false)), .branch (.isPresent (.var x)) one₁, .call t (.sdo op) args, .branch (.is (.var t') (.lit (.bool true))) one₂,
      .ret (.lit (.bool true)), .call u (.sdo op') args', .branch (.is (.var u') (.lit (.bool true))) one₃, .ret (.lit (.bool true)),
      .branch (.isPresent (.var y)) one₄, .call w (.sdo op'') args'', .ret (.var w')] =>
    match p.question op args, p.question op' args', p.question op'' args'' with
    | some q, some r, some v =>
      match p.isFree s && Nat.beq t s && Nat.beq u s && Nat.beq w s && Nat.beq t' s && Nat.beq u' s && Nat.beq w' s && Nat.beq one₁ 1 && Nat.beq one₂ 1 &&
          Nat.beq one₃ 1 && Nat.beq one₄ 1 && Nat.beq x q.child && Nat.beq y v.child with
      | true => some (.any [{ q with optional := true }, r, { v with optional := true }])
      | false => none
    | _, _, _ => none
  | _ => none

/-- What the parameters of a rule with these places are. -/
def Places.params (p : Places) : List ParamMode :=
  .required :: (List.replicate p.kids .optional ++ match p.hasArgument with
    | true => [.required]
    | false => [])

/-- The form of the steps of a rule, when the machine would take them one by one. -/
def formOf (P : Program) (r : Rule) (hasArgument : Bool) : Option Form :=
  match P.def? r.proc with
  | some (.proc q) =>
    let p : Places := ⟨r.kids.length, hasArgument, q.size⟩
    match q.shortcut.isNone && q.params == p.params && Nat.beq q.id r.proc with
    | true => p.form (q.code.toList.map (·.instr))
    | false => none
  | _ => none

/-- The child that a question is about. -/
def Question.childOf (q : Question) (r : Rule) (kids : List ParseNode) : ParseNode := nth .absent kids (nth 0 r.kids (q.child - 1))

/-- The answer to a question about a node: no, when it is about a child that isn't there and may be missing. -/
def Question.answer (asks : Name → Bool → ParseNode → Option Bool) (r : Rule) (kids : List ParseNode) (q : Question) : Option Bool :=
  let n := q.childOf r kids
  match q.optional && !n.present with
  | true => some false
  | false => asks q.op q.passes n

/-- Whether one of some questions is answered with yes. -/
def anyIsSo (ask : Question → Option Bool) : List Question → Option Bool
  | [] => some false
  | q :: qs => match ask q with
    | some true => some true
    | some false => anyIsSo ask qs
    | none => none

/-- What is known of a list of statements: `op` is so of it, or it is not and `stop` is, or neither. -/
inductive OfList where
  | yes
  | stops
  | no

/-- `op` and `stop` of a node, one after the other. -/
def bothApart (asks : Name → Bool → ParseNode → Option Bool) (op stop : Name) (n : ParseNode) : Option OfList :=
  match asks op true n with
  | some true => some .yes
  | some false => match asks stop false n with
    | some true => some .stops
    | some false => some .no
    | none => none
  | none => none

/-- The two questions of a node whose rules go over the same list: that of `op` asks `stop` of the list in front of the last item, and that of `stop` asks it, too.
The first two are for `op`, the other one is about the last item for `stop`. -/
def sameList (P : Program) (op stop : Name) (a : Name) (kids : List ParseNode) : Option (Rule × Question × Question × Rule × Question) :=
  match P.sdos.find? op, P.sdos.find? stop with
  | some table, some table' => match ruleOf table a kids, ruleOf table' a kids with
    | some r, some r' => match formOf P r true, formOf P r' false with
      | some (.unless q stop' q'), some (.any [s, s']) =>
        match Nat.beq q.op op && q.passes && !q.optional && Nat.beq stop' stop && q'.passes && !q'.optional && Nat.beq s.op stop && !s.passes && !s.optional &&
            !s'.passes && !s'.optional && Nat.beq (nth 0 r.kids (q.child - 1)) (nth 0 r'.kids (s.child - 1)) with
        | true => some (r, q, q', r', s')
        | false => none
      | _, _ => none
    | _, _ => none
  | _, _ => none

/-- `op` and `stop` of a list of statements, in one go. Each of the two rules goes over the list in front of the last item, so it would take the square of the length to
ask one after the other for each part of the list. -/
def bothOfList (P : Program) (asks : Name → Bool → ParseNode → Option Bool) (op stop : Name) : (fuel : Nat) → ParseNode → Option OfList
  | 0, _ => none
  | fuel + 1, .node i a p s x y ks cs => match sameList P op stop a ks with
    | some (r, q, q', r', s') => match bothOfList P asks op stop fuel (q.childOf r ks) with
      | some .no => match asks q'.op true (q'.childOf r ks) with
        | some true => some .yes
        | some false => match asks s'.op false (s'.childOf r' ks) with
          | some true => some .stops
          | some false => some .no
          | none => none
        | none => none
      | some .stops => some .stops
      | some .yes => some .yes
      | none => none
    | none => bothApart asks op stop (.node i a p s x y ks cs)
  | _ + 1, _ => none

/-- What an operation that answers yes or no says of a node, if its rules have a form that is known. `is` is the number of the node that is the argument. -/
def saysOf (P : Program) (is : Nat) : (fuel : Nat) → (op : Name) → (hasArgument : Bool) → ParseNode → Option Bool
  | 0, _, _, _ => none
  | fuel + 1, op, hasArgument, n => match Nat.beq op n%"Evaluation", P.sdos.find? op with
    | false, some table => match findRule table n with
      | some (r, n) => match formOf P r hasArgument with
        | some (.says b) => some b
        | some .isArgument => some (Nat.beq n.id is)
        | some (.any qs) => anyIsSo (Question.answer (saysOf P is fuel) r n.kids) qs
        | some (.unless q stop q') => match q.passes && !q.optional with
          | true => match bothOfList P (saysOf P is fuel) q.op stop fuel (q.childOf r n.kids) with
            | some .yes => some true
            | some .stops => some false
            | some .no => q'.answer (saysOf P is fuel) r n.kids
            | none => none
          | false => none
        | some (.covered nt op) => match (nth .absent n.kids (nth 0 r.kids 0)).covered? nt with
          | some m => saysOf P is fuel op true m
          | none => none
        | none => none
      | none => none
    | _, _ => none

/-- How far down a tree is asked: further than any goes. -/
def deepest : Nat := 0x3FFFFFFFFFFFFFFF

/-- What a call in tail position is in. -/
def bodies : List Name := [n%"FunctionBody", n%"ConciseBody", n%"AsyncConciseBody"]

/-- Whether the closest node around is an instance of a nonterminal. -/
def isBodyOf (outer : List ParseNode) (nt : Name) : Bool :=
  match outer with
  | [] => false
  | m :: _ => m.isInstance nt

/-- IsInTailPosition of a call (§15.10.1). `t` is the record of the text that it is in. -/
def isInTailPosition (P : Program) (σ : M.Store) (t : Ref) (n : ParseNode) : Option Bool :=
  match n.strict with
  | false => some false
  | true => match Prim.around σ t n with
    | none => none
    | some ns => match ns.find? (·.isInstanceOfAny bodies) with
      | none => some false
      | some body => match Prim.around σ t body with
        | none => none
        | some outer =>
          match isBodyOf outer n%"GeneratorBody" || isBodyOf outer n%"AsyncFunctionBody" || isBodyOf outer n%"AsyncGeneratorBody" ||
              (body.as? n%"AsyncConciseBody").isSome with
          | true => some false
          | false => saysOf P n.id deepest n%"HasCallInTailPosition" true body

/-! ## How far it is from one date to another

CalendarDateUntil (Temporal, `sec-temporal-calendardateuntil`) counts years, months, weeks and days one by one, each time asking whether the date that
it comes to is past the other one. Between the first and the last day that there is are 200 million. How often it can go on follows from the two dates. -/

/-- A date of the ISO 8601 calendar; its month counts from 1. -/
structure IsoDate where
  year : Int
  month : Nat
  day : Nat
deriving DecidableEq, Repr

namespace IsoDate

/-- How many days its month has. -/
def daysInMonth (year : Int) (month : Nat) : Int :=
  match month with
  | 12 => 31
  | m => Calendar.daysBeforeMonth year m - Calendar.daysBeforeMonth year (m - 1)

/-- Whether there is this date, in a year with six digits. -/
def isValid (d : IsoDate) : Bool :=
  Nat.ble 1 d.month && Nat.ble d.month 12 && Nat.ble 1 d.day && decide ((d.day : Int) ≤ daysInMonth d.year d.month) && Nat.ble d.year.natAbs 999999

/-- The day that it is, counted from 1 January 1970. -/
def toDay (d : IsoDate) : Int := Calendar.monthStart d.year (d.month - 1) + d.day - 1

/-- Whether `a` comes before `b`: the same year, month and day do not. -/
def isBefore (a b : IsoDate) : Bool :=
  decide (a.year < b.year) || (a.year == b.year && (Nat.blt a.month b.month || (Nat.beq a.month b.month && Nat.blt a.day b.day)))

/-- Whether `a` is past `b` on the way forward, or on the way back. There need not be such a date as `a`, 30 February for example. -/
def isPast (forward : Bool) (a b : IsoDate) : Bool :=
  match forward with
  | true => b.isBefore a
  | false => a.isBefore b

/-- `n` forward, or back. -/
def signed (forward : Bool) (n : Nat) : Int :=
  match forward with
  | true => n
  | false => -n

/-- How often a step can be taken when it is `n` steps to a place that the last one may be past. -/
def stepsTo (n : Nat) (isPast : Bool) : Nat :=
  match isPast with
  | true => n - 1
  | false => n

/-- How many whole years it is from `a` to `b`. -/
def yearsTo (forward : Bool) (a b : IsoDate) : Nat := stepsTo (a.year - b.year).natAbs (isPast forward { a with year := b.year } b)

/-- The month that is `n` months after that of `a`, and its day, which it may not have. -/
def addMonths (a : IsoDate) (n : Int) : IsoDate :=
  let m := 12 * a.year + (a.month - 1 : Nat) + n
  { year := m / 12, month := (m % 12).toNat + 1, day := a.day }

/-- How many whole months it is from `a` to `b`. -/
def monthsTo (forward : Bool) (a b : IsoDate) : Nat :=
  stepsTo (12 * (a.year - b.year) + a.month - b.month).natAbs (isPast forward { b with day := a.day } b)

/-- The last day of the month in place of one that it doesn't have. -/
def constrain (d : IsoDate) : IsoDate := { d with day := Nat.min d.day (daysInMonth d.year d.month).toNat }

/-- `n`, if that unit is counted. -/
def ifCounted (is : Bool) (n : Nat) : Nat :=
  match is with
  | true => n
  | false => 0

/-- What is counted from one date to another: so many years, months, weeks and days, all forward or all back. -/
structure Count where
  forward : Bool
  years : Nat
  months : Nat
  weeks : Nat
  days : Nat
deriving DecidableEq, Repr

/-- The date that `a` becomes with the years and months of a count, on the last day of the month when that is shorter. -/
def moved (a : IsoDate) (forward : Bool) (years months : Nat) : IsoDate :=
  (addMonths { a with year := a.year + signed forward years } (signed forward months)).constrain

/-- The years, months, weeks and days from `a` to `b`, none larger than `unit`: as many of each as there are before the next one goes past `b`. -/
def countTo (unit : Name) (a b : IsoDate) : Count :=
  let forward := a.isBefore b
  let years := ifCounted (Nat.beq unit n%"year") (yearsTo forward a b)
  let months := ifCounted (Nat.beq unit n%"year" || Nat.beq unit n%"month") (monthsTo forward { a with year := a.year + signed forward years } b)
  let days := ((a.moved forward years months).toDay - b.toDay).natAbs
  let weeks := ifCounted (Nat.beq unit n%"week") (Nat.div days 7)
  { forward, years, months, weeks, days := Nat.sub days (Nat.mul 7 weeks) }

end IsoDate

/-- The fields of the Date Duration Record of a count. -/
def IsoDate.Count.fields (c : IsoDate.Count) : List (Name × Value M) :=
  let of (n : Nat) : Value M := .math (.int (IsoDate.signed c.forward n))
  [(n%"Years", of c.years), (n%"Months", of c.months), (n%"Weeks", of c.weeks), (n%"Days", of c.days)]

/-- The date that an ISO Date Record has, if there is one. -/
def dateIn (σ : M.Store) (r : Ref) : Option IsoDate :=
  match M.field σ r n%"Year", M.field σ r n%"Month", M.field σ r n%"Day" with
  | .math (.int y), .math (.int (.ofNat m)), .math (.int (.ofNat d)) => match (⟨y, m, d⟩ : IsoDate).isValid with
    | true => some ⟨y, m, d⟩
    | false => none
  | _, _, _ => none

/-! ## Variables

A name is looked for in one Environment Record after the other (§9.1.2.1), and what is found is a Reference Record, which GetValue and PutValue take apart again. A Declarative
Environment Record, and that of a function, answers from its own bindings (§9.1.1.1). The other kinds ask an object or another module, and their steps run. -/

/-- The kinds of Environment Records with the methods of declarative ones. -/
def isDeclarative (σ : M.Store) (r : Ref) : Bool :=
  match M.kind σ r with
  | some k => Nat.beq k n%"Declarative Environment Record" || Nat.beq k n%"Function Environment Record"
  | none => false

/-- The first Environment Record from `env` on that has a binding for the name, if all before it are declarative and it is, too. -/
def environmentOf (σ : M.Store) (name : M.Str) : (fuel : Nat) → (env : Value M) → Option Ref
  | 0, _ => none
  | fuel + 1, .record r => match isDeclarative σ r with
    | true => match M.binding σ r name with
      | some _ => some r
      | none => environmentOf σ name fuel (M.field σ r n%"OuterEnv")
    | false => none
  | _ + 1, _ => none

/-- The fields of a Reference Record to a variable. -/
def referenceTo (env : Ref) (name : M.Str) (strict : Bool) : List (Name × Value M) :=
  [(n%"Base", .record env), (n%"ReferencedName", .str name), (n%"Strict", .bool strict), (n%"ThisValue", .enum n%"empty")]

/-- A new Reference Record to the variable that a name is in `env`, as GetIdentifierReference returns it. -/
def newReference (σ : M.Store) (env : Value M) (name : M.Str) (strict : Bool) : Option (Value M) × M.Store :=
  match environmentOf σ name deepest env with
  | some r => match M.alloc σ n%"Reference Record" (referenceTo r name strict) with
    | (ref, σ) => (some (.normal (.record ref)), σ)
  | none => (none, σ)

/-- The name that an |Identifier| is: that of the |IdentifierName| in it. -/
def nameOfIdentifier (σ : M.Store) (t : Ref) : ParseNode → Option M.Str
  | .node _ a _ _ _ _ [n] _ => match Nat.beq a n%"Identifier.1" with
    | true => nameOf σ t n
    | false => none
  | _ => none

/-- The variable that a Reference Record is about, when that is in a declarative Environment Record: the record, the name and the binding. -/
def variableOf (σ : M.Store) (ref : Ref) : Option (Ref × M.Str × Binding M.toSorts) :=
  match M.kind σ ref, M.field σ ref n%"Base", M.field σ ref n%"ReferencedName", M.field σ ref n%"Strict" with
  | some k, .record env, .str n, .bool _ => match Nat.beq k n%"Reference Record" && isDeclarative σ env, M.binding σ env n with
    | true, some b => some (env, n, b)
    | _, _ => none
  | _, _, _, _ => none

/-! ## Properties

`o.x = v` and `a[i] = v` go from PutValue (§6.2.5.6) to the [[Set]] of the object (§10.1.9), which looks for the property there and on the objects above, and from there to its
[[DefineOwnProperty]] (§10.1.6), for which arrays have their own (§10.4.2.1). Where all these methods are the ordinary ones and there is no setter on the way, no code of the
program runs in between, and what is written is known before. -/

/-- Number::toString with the radix 10 (§6.1.6.1.20) of 0, and of a positive Number whose digits need no decimal point: an integer below 10^21. -/
def textOfNumber (x : M.Number) : Option M.Str :=
  match M.numIs x M.numNaN, isZero x with
  | false, true => some (M.strLit u%"0")
  | false, false => match M.numLt x M.numNegZero || M.numIs x (M.numOf .posInf), M.numDigits x 10 with
    | false, (.ofNat n, k, s) => match Nat.ble k n && Nat.ble n 21 with
      | true =>
        let us := Prim.digitUnits 10 s ++ List.replicate (n - k) 0x30
        match Prim.tooLong M us.length with
        | none => some (M.strOfUnits us)
        | some _ => none
      | false => none
    | _, _ => none
  | true, _ => none

/-- The key that ToPropertyKey (§7.1.19) makes of a value, and whether the value is another one. -/
def keyOf : Value M → Option (Key M.toSorts × Bool)
  | .num x => match textOfNumber x with
    | some s => some (.str s, true)
    | none => none
  | v => match v.key? with
    | some k => some (k, false)
    | none => none

/-- MV of a |DecimalDigit| (§12.9.3.1). -/
def decimalDigits : List (Name × Nat) :=
  [(n%"DecimalDigit.1", 0), (n%"DecimalDigit.2", 1), (n%"DecimalDigit.3", 2), (n%"DecimalDigit.4", 3), (n%"DecimalDigit.5", 4), (n%"DecimalDigit.6", 5),
    (n%"DecimalDigit.7", 6), (n%"DecimalDigit.8", 7), (n%"DecimalDigit.9", 8), (n%"DecimalDigit.10", 9)]

def decimalDigitOf : ParseNode → Option Nat
  | .node _ alt _ _ _ _ [.term _ _] [] => find? alt decimalDigits
  | _ => none

/-- MV of |DecimalDigits| without separators (§12.9.3.1). The last digit is the outermost one. -/
def decimalOf : ParseNode → Option Nat
  | .node _ alt _ _ _ _ [d] [] => match Nat.beq alt n%"DecimalDigits.1" with
    | true => decimalDigitOf d
    | false => none
  | .node _ alt _ _ _ _ [ds, d] [] => match Nat.beq alt n%"DecimalDigits.2", decimalOf ds, decimalDigitOf d with
    | true, some n, some m => some (n * 10 + m)
    | _, _, _ => none
  | _ => none

/-- The integer that a |StringNumericLiteral| of decimal digits alone is (§7.1.4.1.2). -/
def wholeOf : ParseNode → Option Nat
  | .node _ a _ _ _ _ [.absent, .node _ b _ _ _ _ [.node _ c _ _ _ _ [.node _ d _ _ _ _ [ds, .absent] []] []] [], .absent] [] =>
    match Nat.beq a n%"StringNumericLiteral.2" && Nat.beq b n%"StrNumericLiteral.1" && Nat.beq c n%"StrDecimalLiteral.1" && Nat.beq d n%"StrUnsignedDecimalLiteral.4" with
    | true => decimalOf ds
    | false => none
  | _ => none

/-- The array index that a String is, as ToUint32 finds it (§7.1.7): by the parser of the program. -/
def parsedIndex (P : Program) (s : M.Str) : Option Nat :=
  match Prim.arrayIndex? s, Nat.ble 64 M.limits.bigIntBits with
  | some _, true => match P.parser.parse n%"StringNumericLiteral" 0 false (M.strUnits s) with
    | .ok root => match wholeOf root with
      | some n => match Nat.blt n 4294967296 with
        | true => some n
        | false => none
      | none => none
    | .error _ => none
  | _, _ => none

/-- Whether an internal method of an object is the one of ordinary objects (§10.1): only another one is written down (`internalMethodOf`). -/
def hasOrdinary (σ : M.Store) (o : Ref) (method : Name) : Bool :=
  match M.field σ o method with
  | .absent => true
  | _ => false

/-- Whether a [[Set]] that has come to `o` from an object below, which has no property for the key, makes a new one there: from `o` on up there is none, or one that is a data
property and writable. -/
def isFreeAbove (σ : M.Store) (k : Key M.toSorts) : (fuel : Nat) → (o : Value M) → Bool
  | _, .null => true
  | fuel + 1, .obj o => match hasOrdinary σ o n%"Set" && hasOrdinary σ o n%"GetOwnProperty" with
    | true => match M.prop σ o k with
      | some (.data _ writable _ _) => writable
      | some (.accessor ..) => false
      | none => match hasOrdinary σ o n%"GetPrototypeOf" with
        | true => isFreeAbove σ k fuel (M.field σ o n%"Prototype")
        | false => false
    | false => false
  | _, _ => false

/-- The property that [[Set]] leaves on an object that is its own receiver (§10.1.9.2). -/
def propertySet (σ : M.Store) (o : Ref) (k : Key M.toSorts) (v : LanguageValue M.toSorts) : Option (Property M.toSorts) :=
  match M.kind σ o, hasOrdinary σ o n%"Set" && hasOrdinary σ o n%"GetOwnProperty" && hasOrdinary σ o n%"IsExtensible", M.field σ o n%"Extensible" with
  | some _, true, .bool extensible => match M.prop σ o k with
    | some (.data _ true e c) => some (.data v true e c)
    | some _ => none
    | none => match extensible && hasOrdinary σ o n%"GetPrototypeOf" && isFreeAbove σ k deepest (M.field σ o n%"Prototype") with
      | true => some (.data v true true true)
      | false => none
  | _, _, _ => none

/-- The key of the length of an array. -/
def lengthKey : Key M.toSorts := .str (M.strLit u%"length")

/-- "_index_ ≥ _length_", of two Numbers. -/
def reaches (index length : M.Number) : Bool := !(M.numIs index M.numNaN || M.numIs length M.numNaN) && !M.numLt index length

/-- The length that an array gets with an element at an index: none, when it is long enough, and `none` for the whole when it can't be written to. -/
def grown (index : Math) (length : M.Number) (writable enumerable : Bool) : Option (Option (Property M.toSorts)) :=
  match reaches (M.numOf index) length, writable with
  | false, _ => some none
  | true, true => some (some (.data (.num (M.numAdd (M.numOf index) (M.numOf (.int 1)))) true enumerable false))
  | true, false => none

/-- The same, when the `length` of the array is this property: every array has one with such a number. -/
def lengthWith (index : Math) : Property M.toSorts → Option (Option (Property M.toSorts))
  | .data ⟨.num length, _⟩ writable enumerable false => match Prim.intOfNum length with
    | some (.ofNat _) => grown index length writable enumerable
    | _ => none
  | _ => none

/-- The same, for the property of an array with the key `s` (§10.4.2.1): `length` itself is asked by the steps, and what is no array index leaves the length as it is. -/
def lengthAt (P : Program) (σ : M.Store) (o : Ref) (s : M.Str) : Option (Option (Property M.toSorts)) :=
  match M.strIs s (M.strLit u%"length"), Prim.arrayIndex? s with
  | true, _ => none
  | false, none => some none
  | false, some _ => match parsedIndex P s, M.prop σ o (lengthKey (M := M)) with
    | some n, some p => lengthWith (.int n) p
    | _, _ => none

/-- What [[DefineOwnProperty]] does to the `length` of an object when it defines another property: nothing for an ordinary object, and for an array what `lengthAt` says. -/
def lengthSet (P : Program) (σ : M.Store) (o : Ref) (k : Key M.toSorts) : Option (Option (Property M.toSorts)) :=
  match M.field σ o n%"DefineOwnProperty" with
  | .absent => some none
  | .alg a => match Nat.beq a n%"Array exotic object.[[DefineOwnProperty]]", k with
    | true, .str s => lengthAt P σ o s
    | true, .sym _ => some none
    | false, _ => none
  | _ => none

/-- The property written, and the length that comes with it. -/
def writeBoth (σ : M.Store) (o : Ref) (k : Key M.toSorts) (p : Property M.toSorts) : Option (Property M.toSorts) → M.Store
  | none => M.setProp σ o k p
  | some length => M.setProp (M.setProp σ o k p) o (lengthKey (M := M)) length

/-- What PutValue has to do for a reference to a property: the object, the key, whether that is still to be put into the reference, the property, and the length. -/
def propertyPut (P : Program) (σ : M.Store) (ref : Ref) (v : LanguageValue M.toSorts) :
    Option (Ref × Key M.toSorts × Bool × Property M.toSorts × Option (Property M.toSorts)) :=
  match M.kind σ ref, M.field σ ref n%"Base", keyOf (M.field σ ref n%"ReferencedName"), M.field σ ref n%"ThisValue" with
  | some kind, .obj o, some (k, isNew), .enum this => match Nat.beq kind n%"Reference Record" && Nat.beq this n%"empty" with
    | true => match propertySet σ o k v, lengthSet P σ o k with
      | some p, some length => some (o, k, isNew, p, length)
      | _, _ => none
    | false => none
  | _, _, _, _ => none

/-- The key that a reference has after it was asked for (§6.2.5.6, step 3.d). -/
def keepKey (σ : M.Store) (ref : Ref) (k : Key M.toSorts) : Bool → M.Store
  | true => M.setField σ ref n%"ReferencedName" k.val
  | false => σ

/-! ## The turns of a loop

What `for (let i = 0; i < n; i++)` asks for in each turn: whether one Number is less than another (§7.2.12), a sum (§6.1.6.1.7), and variables of its own (§14.7.4.4), a new Environment Record with
the values that the one before has. The steps make that Record in an order that a program can't see, but which address a new Record gets is a matter of the model, so the functions do what the steps do,
one after the other: then the store is the very same. -/

/-- IsLessThan (§7.2.12) of two Numbers. -/
def numbersLess (x y : M.Number) : Value M :=
  match M.numIs x M.numNaN || M.numIs y M.numNaN with
  | true => .undefined
  | false => .bool (M.numLt x y)

/-- The values that variables have in the Environment Record `r`. `none` when one has none there. -/
def valuesIn (σ : M.Store) (r : Ref) : List (Value M) → Option (List (M.Str × LanguageValue M.toSorts))
  | [] => some []
  | .str n :: ns => match M.binding σ r n, valuesIn σ r ns with
    | some (.direct v _ _ _), some bs => some ((n, v) :: bs)
    | _, _ => none
  | _ :: _ => none

/-- Whether none of these variables has the name `n`. -/
def isNew (n : M.Str) : List (M.Str × LanguageValue M.toSorts) → Bool
  | [] => true
  | (m, _) :: bs => match M.strIs m n with
    | true => false
    | false => isNew n bs

/-- Whether each name is there once: CreateMutableBinding asks for a new one. -/
def areNew : List (M.Str × LanguageValue M.toSorts) → Bool
  | [] => true
  | (n, _) :: bs => match isNew n bs with
    | true => areNew bs
    | false => false

/-- How many variables are copied in one step. Each two of their names are compared. -/
def mostCopied : Nat := 16

/-- Whether an Environment Record has a list of the resources that are to be disposed of: NewDeclarativeEnvironment has a line for it in the texts after ES2026. -/
def hasResources (P : Program) : Bool :=
  match P.def? n%"NewDeclarativeEnvironment" with
  | some (.proc q) => Nat.beq q.code.size 4
  | _ => false

/-- NewDeclarativeEnvironment (§9.1.2.2). -/
def newEnvironment (withResources : Bool) (σ : M.Store) (outer : Value M) : Ref × M.Store :=
  match M.alloc σ n%"Declarative Environment Record" [], withResources with
  | (r, σ), false => (r, M.setField σ r n%"OuterEnv" outer)
  | (r, σ), true => match M.alloc (M.setField σ r n%"OuterEnv" outer) n%"List" [] with
    | (l, σ) => (r, M.setField (M.setElems σ l []) r n%"DisposableResourceStack" (.list l))

/-- Variables with these values, made one after the other: CreateMutableBinding, and then InitializeBinding (§9.1.1.1). -/
def makeVariables (r : Ref) : List (M.Str × LanguageValue M.toSorts) → M.Store → M.Store
  | [], σ => σ
  | (n, v) :: bs, σ => makeVariables r bs (M.setBinding (M.setBinding σ r n (.uninitialized true false false)) r n (.direct v true false false))

/-- What the next turn of a loop begins with: the variables with their values, and the Environment Record around them. -/
def nextTurn (σ : M.Store) (context names : Ref) : Option (List (M.Str × LanguageValue M.toSorts) × Ref) :=
  match M.field σ context n%"LexicalEnvironment" with
  | .record last => match isDeclarative σ last && Nat.ble (M.length σ names) mostCopied with
    | true => match valuesIn σ last (M.elems σ names), M.field σ last n%"OuterEnv" with
      | some bs, .record outer => match areNew bs with
        | true => some (bs, outer)
        | false => none
      | _, _ => none
    | false => none
  | _ => none

/-- The execution context goes on with a new Environment Record that has these variables. -/
def startTurn (P : Program) (σ : M.Store) (context outer : Ref) (bs : List (M.Str × LanguageValue M.toSorts)) : M.Store :=
  match newEnvironment (hasResources P) σ (.record outer) with
  | (r, σ) => M.setField (makeVariables r bs σ) context n%"LexicalEnvironment" (.record r)

/-! ## The code points of a String

RegExpBuiltinExec (§22.2.7.2) makes a List of them for a pattern with `u` or `v`, and finds the place of the last one in the String again when it has a match. -/

/-- How long a String can be for one step to go over it: what a run may cost is counted in steps, and the longest Strings have hundreds of millions of code units. -/
def mostUnits : Nat := 33554432

/-- The code unit with which the code point number `count` begins, or the end of the String when there aren't so many (GetStringIndex, §22.2.7.5). `done` code units are before these. -/
def indexOfPoint : (count : Nat) → List Nat → (done : Nat) → Nat
  | 0, _, done => done
  | _ + 1, [], done => done
  | count + 1, u :: us, done => match us with
    | [] => done + 1
    | v :: vs => match Nat.beq (Nat.div u 1024) 54 && Nat.beq (Nat.div v 1024) 55 with
      | true => indexOfPoint count vs (done + 2)
      | false => indexOfPoint count (v :: vs) (done + 1)

/-! ## The arguments object of a function

A call of a function that is not strict and has simple parameters makes an object of the arguments, and beside it one with a getter and a setter for each parameter that got one, so that
`arguments[0]` and the parameter are the same variable (§10.4.4.7). The steps define the properties of these objects one by one. When the parameters are names alone, what is in the objects
in the end is known before. -/

/-- The name that a |BindingIdentifier| is (§8.2.1). -/
def nameOfBinding (σ : M.Store) (t : Ref) : ParseNode → Option M.Str
  | .node _ a _ _ _ _ [n] _ => match Nat.beq a n%"BindingIdentifier.1" with
    | true => nameOfIdentifier σ t n
    | false => none
  | _ => none

/-- BoundNames (§8.2.1) of |FormalParameters| that are names alone, without an initializer, in front of `rest`. -/
def parameterNames (σ : M.Store) (t : Ref) : (rest : List M.Str) → ParseNode → Option (List M.Str)
  | rest, .node _ a _ _ _ _ ks _ => match ks with
    | [] => match Nat.beq a n%"FormalParameters.1" with
      | true => some rest
      | false => none
    | [.node i a' p s x y ks' cs'] => match Nat.beq a n%"FormalParameters.3" || Nat.beq a n%"FormalParameterList.1" || Nat.beq a n%"FormalParameter.1" || Nat.beq a n%"BindingElement.1" with
      | true => parameterNames σ t rest (.node i a' p s x y ks' cs')
      | false => none
    | [.node i a' p s x y ks' cs', .absent] => match Nat.beq a n%"SingleNameBinding.1", nameOfBinding σ t (.node i a' p s x y ks' cs') with
      | true, some name => some (name :: rest)
      | _, _ => none
    | [.node i a' p s x y ks' cs', .term _ _] => match Nat.beq a n%"FormalParameters.4" with
      | true => parameterNames σ t rest (.node i a' p s x y ks' cs')
      | false => none
    | [l, .term _ _, m] => match Nat.beq a n%"FormalParameterList.2", parameterNames σ t rest m with
      | true, some rest => parameterNames σ t rest l
      | _, _ => none
    | _ => none
  | _, _ => none

/-- A text, if it's read as the index `i`. -/
def readAs (i : Nat) : Option M.Str → Option M.Str
  | some s => match Prim.arrayIndex? s with
    | some j => match Nat.beq i j with
      | true => some s
      | false => none
    | none => none
  | none => none

/-- The key that an index is (§6.1.7), when it is read as the same index again: so two of them have different keys. -/
def indexText (i : Nat) : Option M.Str := readAs i (textOfNumber (M := M) (M.numOf (.int i)))

/-- A property with a key and a value, in front of others, if there is one. -/
def argumentFor (v : LanguageValue M.toSorts) (ps : List (Key M.toSorts × Property M.toSorts)) : Option M.Str → Option (List (Key M.toSorts × Property M.toSorts))
  | some s => some ((.str s, .data v true true true) :: ps)
  | none => none

/-- The keys "0", "1" and so on, each with an argument: the properties of an array-like object from the index `i` on. -/
def argumentProps : (i : Nat) → List (Value M) → Option (List (Key M.toSorts × Property M.toSorts))
  | _, [] => some []
  | i, v :: vs => match v.language?, argumentProps (i + 1) vs with
    | some v, some ps => argumentFor v ps (indexText (M := M) i)
    | _, _ => none

/-- The names that have a parameter behind them that is not of the same name: the last one of each counts, and `behind` are those that come later. Each has its index; the last comes first. -/
def lastOnes (count : Nat) : (i : Nat) → List M.Str → List (Nat × M.Str)
  | _, [] => []
  | i, name :: names => match Nat.blt i count && !names.any (M.strIs name) with
    | true => lastOnes count (i + 1) names ++ [(i, name)]
    | false => lastOnes count (i + 1) names

/-- What the objects of CreateMappedArgumentsObject have in them. -/
structure Mapped (M : Model) where
  /-- The current Realm Record, and three of its intrinsic objects. -/
  realm : Ref
  objectPrototype : Ref
  functionPrototype : Ref
  /-- What [[Call]] of a built-in function object does. -/
  call : AlgId
  env : Ref
  /-- The properties of the arguments object. -/
  props : List (Key M.toSorts × Property M.toSorts)
  /-- The parameters that are mapped: the key of each, and its name. -/
  mapped : List (M.Str × M.Str)

/-- A key with its name in front of others, if there is one. -/
def keyFor (name : M.Str) (ks : List (M.Str × M.Str)) : Option M.Str → Option (List (M.Str × M.Str))
  | some k => some ((k, name) :: ks)
  | none => none

/-- The key of each parameter that is mapped. -/
def keysOfMapped : List (Nat × M.Str) → Option (List (M.Str × M.Str))
  | [] => some []
  | (i, name) :: rest => match keysOfMapped rest with
    | some ks => keyFor name ks (indexText (M := M) i)
    | none => none

/-- What CreateMappedArgumentsObject makes for these arguments, if that is known. -/
def mappedOf (P : Program) (context ag : Ref) (σ : M.Store) (func t : Ref) (formals : ParseNode) (values : List (Value M)) (env : Ref) : Option (Mapped M) :=
  match Nat.ble values.length mostInAStep with
  | true => match M.field σ context n%"Realm", M.field σ ag n%"Symbol.iterator", parameterNames σ t [] formals, argumentProps 0 values with
    | .record realm, .sym iterator, some names, some ps => match M.field σ realm n%"Intrinsics" with
      | .record intrinsics => match M.field σ intrinsics n%"Object.prototype", M.field σ intrinsics n%"Function.prototype", (M.field σ intrinsics n%"Array.prototype.values").language?,
          (P.objects.find? n%"built-in function object").bind (find? n%"Call"), keysOfMapped (lastOnes values.length 0 names) with
        | .obj op, .obj fp, some valuesOf, some call, some mapped => some {
            realm, objectPrototype := op, functionPrototype := fp, call, env, mapped
            props := ps ++ [(lengthKey (M := M), .data (.num (M.numOf (.int values.length))) true false true), (.sym iterator, .data valuesOf true false true),
              (.str (M.strLit u%"callee"), .data ⟨.obj func, rfl⟩ true false true)] }
        | _, _, _, _, _ => none
      | _ => none
    | _, _, _, _ => none
  | false => none

/-- The fields of a getter or setter that MakeArgGetter or MakeArgSetter makes, with the algorithm that is its behaviour. -/
def Mapped.accessorFields (x : Mapped M) (behaviour : AlgId) (name : M.Str) (elements : Ref) : List (Name × Value M) :=
  [(n%"Prototype", .obj x.functionPrototype), (n%"Extensible", .bool true), (n%"Realm", .record x.realm), (n%"InitialName", .str (M.strLit u%"")), (n%"Async", .bool false),
    (n%"Behaviour", .closure behaviour [.str name, .record x.env]), (n%"Call", .alg x.call), (n%"PrivateElements", .list elements)]

/-- Their own properties: a getter takes nothing, and a setter one value. -/
def accessorProps (count : Nat) : List (Key M.toSorts × Property M.toSorts) :=
  [(lengthKey (M := M), .data (.num (M.numOf (.int count))) false false true), (.str (M.strLit u%"name"), .data (.str (M.strLit u%"")) false false true)]

/-- A new getter or setter. -/
def Mapped.makeAccessor (x : Mapped M) (behaviour : AlgId) (count : Nat) (name : M.Str) (σ : M.Store) : Ref × M.Store :=
  match M.alloc σ n%"List" [] with
  | (elements, σ) => match M.alloc σ n%"Object" (x.accessorFields behaviour name elements) with
    | (f, σ) => (f, M.setProps σ f (accessorProps count))

/-- The properties of the [[ParameterMap]], each with a new getter and a new setter. -/
def Mapped.makeAccessors (x : Mapped M) : List (M.Str × M.Str) → M.Store → List (Key M.toSorts × Property M.toSorts) × M.Store
  | [], σ => ([], σ)
  | (k, name) :: rest, σ => match x.makeAccessor n%"MakeArgGetter#01" 0 name σ with
    | (g, σ) => match x.makeAccessor n%"MakeArgSetter#01" 1 name σ with
      | (s, σ) => match x.makeAccessors rest σ with
        | (ps, σ) => ((.str k, .accessor ⟨.obj g, rfl⟩ ⟨.obj s, rfl⟩ false true) :: ps, σ)

/-- The fields of the arguments object, with its [[ParameterMap]] (§10.4.4.7, steps 3 to 11). -/
def Mapped.fields (x : Mapped M) (map elements : Ref) : List (Name × Value M) :=
  [(n%"Prototype", .obj x.objectPrototype), (n%"Extensible", .bool true), (n%"ParameterMap", .obj map), (n%"PrivateElements", .list elements),
    (n%"GetOwnProperty", .alg n%"arguments exotic object.[[GetOwnProperty]]"), (n%"DefineOwnProperty", .alg n%"arguments exotic object.[[DefineOwnProperty]]"),
    (n%"Get", .alg n%"arguments exotic object.[[Get]]"), (n%"Set", .alg n%"arguments exotic object.[[Set]]"), (n%"Delete", .alg n%"arguments exotic object.[[Delete]]")]

/-- The arguments object, and the objects that it needs. -/
def Mapped.make (x : Mapped M) (σ : M.Store) : Ref × M.Store :=
  match x.makeAccessors x.mapped σ with
  | (ps, σ) => match M.alloc σ n%"List" [] with
    | (elements, σ) => match M.alloc σ n%"Object" [(n%"Prototype", .null), (n%"Extensible", .bool true), (n%"PrivateElements", .list elements)] with
      | (map, σ) => match M.alloc (M.setProps σ map ps) n%"List" [] with
        | (elements, σ) => match M.alloc σ n%"Object" (x.fields map elements) with
          | (o, σ) => (o, M.setProps σ o x.props)

/-! ## Asking -/

/-- What an algorithm with these arguments returns when the execution context stack is `cx` and the Agent Record is `ag`, if that is known, and the store after it. Without an answer
the store is as it was. -/
def Shortcut.answer (s : Shortcut) (P : Program) (cx : List Ref) (ag : Ref) (args : List (Value M)) (σ : M.Store) : Option (Value M) × M.Store :=
  match s with
  -- The rule for |Identifier| has the |IdentifierName| behind its own node.
  | .identifierName => match args with
    | [n] | [_, n] => (nameOfNode σ n, σ)
    | _ => (none, σ)
  | .tailPosition => match args with
    | [.node t n] => match isInTailPosition P σ t n with
      | some b => (some (.bool b), σ)
      | none => (none, σ)
    | _ => (none, σ)
  | .dateUntil => match args with
    | [.str calendar, .record one, .record two, .enum unit] =>
      match M.strIs calendar (M.strLit u%"iso8601") && Nat.ble 64 M.limits.bigIntBits && Nat.ble 3 M.limits.stringLength, dateIn σ one, dateIn σ two with
      | true, some a, some b => match M.alloc σ n%"Date Duration Record" (a.countTo unit b).fields with
        | (r, σ) => (some (.record r), σ)
      | _, _, _ => (none, σ)
    | _ => (none, σ)
  | .identifierReference => match args with
    | [env, .str name, .bool strict] => newReference σ env name strict
    | _ => (none, σ)
  -- The code is strict when the node is (IsStrict), and the names are looked for from the running execution context on (ResolveBinding, §9.4.2).
  | .evaluateIdentifier => match args, cx with
    | [.node _ n, .node t i], c :: _ => match nameOfIdentifier σ t i with
      | some name => newReference σ (M.field σ c n%"LexicalEnvironment") name n.strict
      | none => (none, σ)
    | _, _ => (none, σ)
  | .getValue => match args with
    | [.record ref] => match variableOf σ ref with
      | some (_, _, .direct v _ _ _) => (some (.normal v.val), σ)
      | _ => (none, σ)
    | [v] => match v.isLanguageValue with
      | true => (some (.normal v), σ)
      | false => (none, σ)
    | _ => (none, σ)
  | .putValue => match args with
    | [.record ref, w] => match variableOf σ ref, w.language? with
      | some (env, n, .direct _ true s d), some w => (some (.normal (.enum n%"unused")), M.setBinding σ env n (.direct w true s d))
      | none, some w => match propertyPut P σ ref w with
        | some (o, k, isNew, p, length) => (some (.normal (.enum n%"unused")), writeBoth (keepKey σ ref k isNew) o k p length)
        | none => (none, σ)
      | _, _ => (none, σ)
    | _ => (none, σ)
  | .setProperty => match args with
    | [.obj o, k, v, .obj receiver] => match Nat.beq o receiver, k.key?, v.language? with
      | true, some k, some v => match propertySet σ o k v, lengthSet P σ o k with
        | some p, some length => (some (.normal (.bool true)), writeBoth σ o k p length)
        | _, _ => (none, σ)
      | _, _, _ => (none, σ)
    | _ => (none, σ)
  | .less => match args with
    | [.num x, .num y, .bool _] => (some (.normal (numbersLess x y)), σ)
    | _ => (none, σ)
  | .numeric => match args with
    | [.num x] => (some (.normal (.num x)), σ)
    | _ => (none, σ)
  | .addNumbers => match args with
    | [.num x, .num y] => (some (.num (M.numAdd x y)), σ)
    | _ => (none, σ)
  | .copyVariables => match args, cx with
    | [.list names], context :: _ => match M.elems σ names with
      | [] => (some (.normal (.enum n%"unused")), σ)
      | _ :: _ => match nextTurn σ context names with
        | some (bs, outer) => (some (.normal (.enum n%"unused")), startTurn P σ context outer bs)
        | none => (none, σ)
    | _, _ => (none, σ)
  | .indexNumber => match args with
    | [.str s] => match parsedIndex P s with
      | some n => (some (.normal (.num (M.numOf (.int n)))), σ)
      | none => (none, σ)
    | _ => (none, σ)
  | .codePoints => match args with
    | [.str s] => match Nat.ble (M.strLength s) mostUnits with
      | true => match M.alloc σ n%"List" [] with
        | (r, σ) => (some (.list r), M.setElems σ r (Prim.nats (Prim.codePointsOf (M.strUnits s))))
      | false => (none, σ)
    | _ => (none, σ)
  | .stringIndex => match args with
    | [.str s, .math (.int (.ofNat n))] => match Nat.ble (M.strLength s) mostUnits with
      | true => (some (Prim.nat (indexOfPoint n (M.strUnits s) 0)), σ)
      | false => (none, σ)
    | _ => (none, σ)
  | .mappedArguments => match args, cx with
    | [.obj func, .node t n, .list r, .record env], context :: _ => match mappedOf P context ag σ func t n (M.elems σ r) env with
      | some x => match x.make σ with
        | (o, σ) => (some (.obj o), σ)
      | none => (none, σ)
    | _, _ => (none, σ)
  | .hexDigits => match args with
    | [_, .node _ k, .node _ d] => match hexOf k d with
      | some n => (some (Prim.nat n), σ)
      | none => (none, σ)
    | _ => (none, σ)
  | .jsonValue => match args, cx with
    | [.node t root], context :: _ => (shallowestValue P σ context t root, σ)
    | _, _ => (none, σ)

end Ecma.Machine
