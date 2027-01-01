import Ecma.Machine.Run
import Ecma.Machine.Trees

/-!
# Default definitions that walk a tree, in one go

ECMA-262 defines Contains, ContainsArguments and AllPrivateIdentifiersValid by default for every Parse Node: "For each child node _child_ of
this Parse Node, do": if the operation says so of _child_, return, and after the last one return the opposite (§8.5.1). Most of the steps of
parsing a program are these.

`run` takes them one by one. Compiled code goes over all nodes without a rule of their own at once, counts the steps, and goes on with the
configuration that the steps lead to. It also keeps the algorithm that it is in, for most steps stay there: `step` looks it up by its name each time. `run_eq` says that this is the same run, for every program, host, budget and stream of choices: the
same steps, frames and locals, the same store, and the same stop where one of the steps between cannot go on.
-/

namespace Ecma.Machine

open Notation

variable {M : Model} {H : HostOps M} {P : Program}

/-! ## What a walk is -/

/-- An algorithm that is a default definition of this kind: where its locals are, and what it does. The local 0 has the Parse Node. -/
structure Walk where
  /-- The operation. -/
  op : Name
  table : SdoTable := { rules := .leaf }
  size : Nat := 0
  /-- The local with the child, the one with the result of the call, and the one with the children to come. -/
  x : Nat
  t : Nat
  r : Nat
  /-- Whether the operation has a parameter, in the local 1. -/
  extra : Bool
  /-- Whether the steps ask first if the child is an instance of the parameter. -/
  sym : Bool
  /-- The result of a child that ends the loop. -/
  stop : Bool

/-- Where the steps ask whether the child is an instance of a nonterminal. The call comes next. -/
def Walk.isa (w : Walk) : Nat :=
  match w.sym with
  | true => 4
  | false => 2

def Walk.args (w : Walk) : List Exp :=
  .var w.x :: match w.extra with
    | true => [.var 1]
    | false => []

def Walk.params (w : Walk) : List ParamMode :=
  .required :: match w.extra with
    | true => [.required]
    | false => []

/-- What the steps of a walk are. -/
def Walk.instr (w : Walk) (i : Nat) : Option Instr :=
  if i = 0 then some (.eval w.r (.childNodes [.var 0]))
  else if i = 1 then some (.next w.x w.r (w.isa + 3))
  else if i = 2 ∧ w.sym = true then some (.branch (.pred .isInstanceOf [.var w.x, .var 1]) 1)
  else if i = w.isa then some (.branch (.isA (.var w.x) (.kind .nonterminalInstance)) 3)
  else if i = w.isa + 1 then some (.call w.t (.sdo w.op) w.args)
  else if i = w.isa + 2 then some (.branch (.is (.var w.t) (.lit (.bool w.stop))) 1)
  else if i = w.isa + 4 then some (.loop (w.isa + 3))
  else if i = w.isa + 5 then some (.ret (.lit (.bool !w.stop)))
  else none

/-- `a` is the default definition of an operation, and its steps are those of the walk `w`. -/
structure Walk.Of (w : Walk) (P : Program) (a : AlgId) : Prop where
  steps : ∀ i ins, w.instr i = some ins → ∃ p, fetch P a i = some ⟨p, ins⟩
  proc : ∃ q, P.def? a = some (.proc q) ∧ q.id = a ∧ q.size = w.size ∧ q.params = w.params ∧ q.shortcut = none
  table : P.sdos.find? w.op = some w.table
  otherwise : ∃ rule, w.table.otherwise = some rule ∧ rule.proc = a ∧ rule.kids = []
  notEvaluation : Nat.beq w.op n%"Evaluation" = false
  locals : (0 < w.x ∧ w.x < w.size) ∧ (0 < w.t ∧ w.t < w.size) ∧ (0 < w.r ∧ w.r < w.size) ∧
    w.x ≠ w.t ∧ w.x ≠ w.r ∧ w.t ≠ w.r ∧
    (w.extra = true → 1 < w.x ∧ 1 < w.t ∧ 1 < w.r) ∧ (w.sym = true → w.extra = true)

/-! ## Going over a tree -/

/-- Where a walk comes to, and in how many steps. -/
inductive Walked (M : Model) where
  /-- All children are gone over. The next step returns; these are the locals before it. -/
  | over (locals : Locals M) (steps : Nat)
  /-- Something else comes next, in these frames. -/
  | at (frames : List (Frame M.toSorts)) (steps : Nat)

/-- Whether the child is surely not what the operation looks for. -/
def Walk.passes (w : Walk) (σ : M.Store) (tree : Ref) (s : Value M) (c : ParseNode) : Bool :=
  match w.sym with
  | true => match isInstanceOfSymbol σ tree c s with
    | .ok false => true
    | _ => false
  | false => true

section
variable (w : Walk) (a : AlgId) (σ : M.Store) (limit : Nat)

/-- The arguments of the call for a child. `s` is the argument of the operation, if it has one. -/
def Walk.values (tree : Ref) (s : Value M) (c : ParseNode) : List (Value M) :=
  .node tree c :: match w.extra with
    | true => [s]
    | false => []

/-- The locals with the next child, before those in `cs`. -/
def Walk.taken (tree : Ref) (L : Locals M) (c : ParseNode) (cs : List ParseNode) : Locals M :=
  setLocal (setLocal L w.r (.rest (Prim.presentKids tree cs))) w.x (.node tree c)

/-! ### Only counting

A tree can be as deep as its text is long, and a walk that finds nothing in it leaves nothing but the number of its steps. -/

mutual
/-- How many steps a walk takes from the start of its activation for a node to where that returns, when nothing in the node stops it: no child is what the operation looks for, and none has a rule of its own. -/
def Walk.cost (tree : Ref) (s : Value M) : ParseNode → Option Nat
  | .node _ _ _ _ _ _ ks _ => match Walk.costs tree s ks with
    | some k => some (1 + k)
    | none => none
  | _ => none
/-- The same from where the loop over some children begins. -/
def Walk.costs (tree : Ref) (s : Value M) : List ParseNode → Option Nat
  | [] => some 1
  | c :: cs => match c with
    | .absent => Walk.costs tree s cs
    | .term u v => match w.passes σ tree s (.term u v) with
      | true => match Walk.costs tree s cs with
        | some k => some (w.isa / 2 + 2 + k)
        | none => none
      | false => none
    | .node i b p st x y ks us => match w.passes σ tree s (.node i b p st x y ks us), ruleOf w.table b ks with
      | true, none => match Walk.cost tree s (.node i b p st x y ks us), Walk.costs tree s cs with
        | some j, some k => some (w.isa / 2 + 2 + j + 3 + k)
        | _, _ => none
      | _, _ => none
end

/-- How much is left to count. -/
noncomputable def Walk.leftOver : List (List ParseNode) → Nat
  | [] => 0
  | cs :: more => 2 * sizeOf cs + Walk.leftOver more

/-- `k` and the steps for the children `cs` and for the lists of children in `more`, which are those that are left in the nodes around. -/
def Walk.costLoop (tree : Ref) (s : Value M) (k : Nat) (cs : List ParseNode) (more : List (List ParseNode)) : Option Nat :=
  match cs with
  | [] => match more with
    | [] => some (k + 1)
    | cs :: more => Walk.costLoop tree s (k + 1) cs more
  | .absent :: cs => Walk.costLoop tree s k cs more
  | .term u v :: cs => match w.passes σ tree s (.term u v) with
    | true => Walk.costLoop tree s (k + (w.isa / 2 + 2)) cs more
    | false => none
  | .node i b p st x y ks us :: cs => match w.passes σ tree s (.node i b p st x y ks us), ruleOf w.table b ks with
    | true, none => Walk.costLoop tree s (k + (w.isa / 2 + 6)) ks (cs :: more)
    | _, _ => none
termination_by 2 * sizeOf cs + Walk.leftOver more
decreasing_by all_goals simp only [Walk.leftOver, List.cons.sizeOf_spec, List.nil.sizeOf_spec, ParseNode.node.sizeOf_spec]; omega

/-- The steps for the lists of children that are left. -/
def Walk.costsMore (tree : Ref) (s : Value M) : List (List ParseNode) → Option Nat
  | [] => some 0
  | cs :: more => match w.costs σ tree s cs, Walk.costsMore tree s more with
    | some j, some k => some (j + k)
    | _, _ => none

/-- Two counts and `k`. -/
def Walk.sum (k : Nat) : Option Nat → Option Nat → Option Nat
  | some i, some j => some (k + i + j)
  | _, _ => none

theorem Walk.costLoop_eq (tree : Ref) (s : Value M) (k : Nat) (cs : List ParseNode) (more : List (List ParseNode)) :
    w.costLoop σ tree s k cs more = Walk.sum k (w.costs σ tree s cs) (w.costsMore σ tree s more) := by
  fun_induction Walk.costLoop w σ tree s k cs more with
  | case1 k => simp only [Walk.costs, Walk.costsMore, Walk.sum, Nat.add_zero]
  | case2 k cs more ih =>
    rw [ih, Walk.costsMore, Walk.costs]
    cases w.costs σ tree s cs <;> cases w.costsMore σ tree s more <;> simp only [Walk.sum, Option.some.injEq]
    omega
  | case3 k more cs ih => rw [ih, Walk.costs]
  | case4 k more u v cs hp ih =>
    rw [ih]
    conv => rhs; unfold Walk.costs
    simp only [hp]
    cases w.costs σ tree s cs <;> cases w.costsMore σ tree s more <;> simp only [Walk.sum, Option.some.injEq]
    omega
  | case5 k more u v cs hp =>
    conv => rhs; unfold Walk.costs
    simp only [hp, Walk.sum]
  | case6 k more i b p st x y ks us cs hp hr ih =>
    rw [ih]
    conv => rhs; unfold Walk.costs
    simp only [hp, hr, Walk.costsMore, Walk.cost]
    cases w.costs σ tree s ks <;> cases w.costs σ tree s cs <;> cases w.costsMore σ tree s more <;> simp only [Walk.sum, Option.some.injEq]
    omega
  | case7 k more i b p st x y ks us cs h =>
    conv => rhs; unfold Walk.costs
    simp only
    cases hp : w.passes σ tree s (.node i b p st x y ks us) with
    | false => rfl
    | true => cases hr : ruleOf w.table b ks with
      | none => exact absurd hr (h hp)
      | some _ => rfl

/-- `Walk.cost`, in a loop. -/
def Walk.costByLoop (tree : Ref) (s : Value M) : ParseNode → Option Nat
  | .node _ _ _ _ _ _ ks _ => w.costLoop σ tree s 1 ks []
  | _ => none

/-- spec 011 FR17: the loop is the definition. -/
@[csimp] theorem Walk.cost_eq : @Walk.cost = @Walk.costByLoop := by
  funext M w σ tree s c
  cases c with
  | node i b p st x y ks cs =>
    rw [Walk.costByLoop, Walk.costLoop_eq, Walk.cost, Walk.costsMore]
    cases w.costs σ tree s ks <;> rfl
  | _ => rfl

/-- `Walk.cost`, when it is to be tried and the steps end before the limit. -/
def counted (w : Walk) (σ : M.Store) (limit : Nat) (counts : Bool) (tree : Ref) (s : Value M) (k : Nat) (c : ParseNode) : Option Nat :=
  match counts with
  | true => match w.cost σ tree s c with
    | some j => match Nat.blt (k + j) limit with
      | true => some j
      | false => none
    | none => none
  | false => none

omit limit in
theorem counted_spec {limit : Nat} {w : Walk} {counts : Bool} {tree : Ref} {s : Value M} {k j : Nat} {c : ParseNode} (h : counted w σ limit counts tree s k c = some j) :
    w.cost σ tree s c = some j := by
  unfold counted at h
  split at h
  · split at h
    · next hc => split at h <;> cases h; exact hc
    · cases h
  · cases h

mutual
/-- Go over the children of a node, `k` steps after the start. The activation for it gives its result to the local `dst` of the frames
`below`. A walk stops where it has gone `d` levels down, so that it needs no more of the stack, and at the first child after `limit` steps, less than
ten later: neither changes what the run does. What is below these levels is only counted, when nothing in it stops the walk and `counts` says that nobody has tried that yet. -/
def Walk.visit (counts : Bool) (tree : Ref) (s : Value M) (dst : Nat) (below : List (Frame M.toSorts)) (d k : Nat) : ParseNode → Walked M
  | .node i b p st x y ks cs =>
    Walk.go counts tree s dst below d (setLocal (initialLocals (w.values tree s (.node i b p st x y ks cs)) w.size) w.r
      (.rest (Prim.presentKids tree ks))) (k + 1) ks
  | _ => .at [] 0
/-- Go over some children. -/
def Walk.go (counts : Bool) (tree : Ref) (s : Value M) (dst : Nat) (below : List (Frame M.toSorts)) (d : Nat) (L : Locals M) (k : Nat) :
    List ParseNode → Walked M
  | [] => match Nat.ble limit k with
    | true => .at (.alg a 1 L dst :: below) k
    | false => .over L (k + 1)
  | c :: cs => match Nat.ble limit k with
    | true => .at (.alg a 1 L dst :: below) k
    | false => match c with
      | .absent => Walk.go counts tree s dst below d L k cs
      | .term u v => match w.passes σ tree s (.term u v) with
        | true => Walk.go counts tree s dst below d (w.taken tree L (.term u v) cs) (k + w.isa / 2 + 2) cs
        | false => .at (.alg a 1 L dst :: below) k
      | .node i b p st x y ks us => match w.passes σ tree s (.node i b p st x y ks us) with
        | true => match ruleOf w.table b ks, d with
          | none, d + 1 =>
            let L := w.taken tree L (.node i b p st x y ks us) cs
            match Walk.visit counts tree s w.t (.alg a (w.isa + 2) L dst :: below) d (k + w.isa / 2 + 2) (.node i b p st x y ks us) with
            | .over _ k => Walk.go counts tree s dst below (d + 1) (setLocal L w.t (.bool !w.stop)) (k + 3) cs
            | .at frames k => .at frames k
          | none, 0 => match counted w σ limit counts tree s (k + w.isa / 2 + 2) (.node i b p st x y ks us) with
            | some j => Walk.go counts tree s dst below 0 (setLocal (w.taken tree L (.node i b p st x y ks us) cs) w.t (.bool !w.stop)) (k + w.isa / 2 + 2 + j + 3) cs
            | none => .at (.alg a (w.isa + 1) (w.taken tree L (.node i b p st x y ks us) cs) dst :: below) (k + w.isa / 2 + 1)
          | some _, _ => .at (.alg a (w.isa + 1) (w.taken tree L (.node i b p st x y ks us) cs) dst :: below) (k + w.isa / 2 + 1)
        | false => .at (.alg a 1 L dst :: below) k
end

/-- The Parse Nodes that a loop has still to visit, all of one tree. -/
def kidsOf : Value M → Option (Ref × List ParseNode)
  | .rest vs => nodesOf vs
  | _ => none
where
  nodesOf : List (Value M) → Option (Ref × List ParseNode)
    | [] => some (0, [])
    | [.node t n] => match n.present with
      | true => some (t, [n])
      | false => none
    | .node t n :: vs => match nodesOf vs with
      | some (t', ns) => match Nat.beq t t' && n.present with
        | true => some (t, n :: ns)
        | false => none
      | none => none
    | _ => none

/-- How many levels a walk goes down at once. -/
def Walk.depth : Nat := 1000

/-- After a walk is over: its activation returns, and that below it goes on with its own children, if it is one of the same walk. -/
def Walk.climb : (fs : List (Frame M.toSorts)) → (L : Locals M) → (dst k : Nat) → List (Frame M.toSorts) × Nat
  | .alg a' pc L' dst' :: fs, L, dst, k =>
    match Nat.beq a' a && Nat.beq pc (w.isa + 2) && Nat.beq dst w.t && Nat.beq L'.size w.size && Nat.blt k limit, kidsOf (local? L' w.r) with
    | true, some (tree, cs) =>
      match w.go a σ limit true tree (local? L' 1) dst' fs Walk.depth (setLocal L' w.t (.bool !w.stop)) (k + 3) cs with
      | .over L k => Walk.climb fs L dst' k
      | .at frames k => (frames, k)
    | _, _ => (.alg a (w.isa + 5) L dst :: .alg a' pc L' dst' :: fs, k)
  | fs, L, dst, k => (.alg a (w.isa + 5) L dst :: fs, k)

/-- The frames that a walk leads to when the activation of the walk `w` is innermost, with the children `cs` still to visit. -/
def Walk.on (counts : Bool) (tree : Ref) (s : Value M) (dst : Nat) (fs : List (Frame M.toSorts)) (L : Locals M) (k : Nat) (cs : List ParseNode) :
    List (Frame M.toSorts) × Nat :=
  match w.go a σ limit counts tree s dst fs Walk.depth L k cs with
  | .over L k => w.climb a σ limit fs L dst k
  | .at frames k => (frames, k)

end

/-- Whether the walk `w` has just called itself, `Walk.depth` levels below where it was tried to count its steps. -/
def Walk.isInside (w : Walk) (a : AlgId) : List (Frame M.toSorts) → Bool
  | .alg a' pc _ _ :: _ => Nat.beq a' a && Nat.beq pc (w.isa + 2)
  | _ => false

/-- Where the walk `w` leads when its activation is at its start, or a call has just returned in it. -/
def Walk.from (w : Walk) (limit : Nat) (σ : M.Store) (a : AlgId) (pc : Nat) (L : Locals M) (dst : Nat) (fs : List (Frame M.toSorts)) :
    Option (List (Frame M.toSorts) × Nat) :=
  match Nat.beq pc 0 with
  | true => match local? L 0 with
    | .node tree (.node _ _ _ _ _ _ ks _) => match Nat.beq L.size w.size with
      | false => none
      | true => some (w.on a σ limit (!w.isInside a fs) tree (local? L 1) dst fs (setLocal L w.r (.rest (Prim.presentKids tree ks))) 1 ks)
    | _ => none
  | false => match Nat.beq pc (w.isa + 2) && Nat.beq L.size w.size, local? L w.t, kidsOf (local? L w.r) with
    | true, .bool b, some (tree, cs) => match b == w.stop with
      | false => some (w.on a σ limit true tree (local? L 1) dst fs L 2 cs)
      | true => none
    | _, _, _ => none

/-- Where the walk leads that the innermost activation is at the start of, or in which a call has just returned. `runWith` keeps the walk that it is in, so this is for `EcmaEngine.WalkTest`, which has walks
that the steps refute. -/
def walked (ws : List (AlgId × Walk)) (limit : Nat) (σ : M.Store) : List (Frame M.toSorts) → Option (List (Frame M.toSorts) × Nat)
  | .alg a pc L dst :: fs => match find? a ws with
    | none => none
    | some w => w.from limit σ a pc L dst fs
  | _ => none

/-! ## Finding the walks of a program -/

/-- The walk that some steps are. -/
def Walk.read (code : List Instr) : Option Walk :=
  match code with
  | [.eval r (.childNodes [.var z]), .next x r₁ n, .branch (.isA (.var x₁) (.kind .nonterminalInstance)) three,
      .call t (.sdo op) args, .branch (.is (.var t₁) (.lit (.bool stop))) one, .ret (.lit (.bool _)), .loop back,
      .ret (.lit (.bool last))] =>
    match args with
    | [.var x₂] =>
      match Nat.beq z 0 && Nat.beq r₁ r && Nat.beq n 5 && Nat.beq x₁ x && Nat.beq three 3 && Nat.beq t₁ t && Nat.beq one 1 && Nat.beq back 5 &&
          Nat.beq x₂ x && last == !stop with
      | true => some { op, x, t, r, extra := false, sym := false, stop }
      | false => none
    | [.var x₂, .var y] =>
      match Nat.beq z 0 && Nat.beq r₁ r && Nat.beq n 5 && Nat.beq x₁ x && Nat.beq three 3 && Nat.beq t₁ t && Nat.beq one 1 && Nat.beq back 5 &&
          Nat.beq x₂ x && last == !stop && Nat.beq y 1 with
      | true => some { op, x, t, r, extra := true, sym := false, stop }
      | false => none
    | _ => none
  | [.eval r (.childNodes [.var z]), .next x r₁ n, .branch (.pred .isInstanceOf [.var x₃, .var y₁]) one₁, .ret _,
      .branch (.isA (.var x₁) (.kind .nonterminalInstance)) three, .call t (.sdo op) [.var x₂, .var y],
      .branch (.is (.var t₁) (.lit (.bool stop))) one, .ret (.lit (.bool _)), .loop back, .ret (.lit (.bool last))] =>
    match Nat.beq z 0 && Nat.beq r₁ r && Nat.beq n 7 && Nat.beq x₁ x && Nat.beq three 3 && Nat.beq t₁ t && Nat.beq one 1 && Nat.beq back 7 &&
        Nat.beq x₂ x && last == !stop && Nat.beq y 1 && Nat.beq x₃ x && Nat.beq y₁ 1 && Nat.beq one₁ 1 with
    | true => some { op, x, t, r, extra := true, sym := true, stop }
    | false => none
  | _ => none

/-- Whether the locals of a walk are there, and are different ones. -/
def Walk.isApart (w : Walk) (size : Nat) : Bool :=
  Nat.blt 0 w.x && Nat.blt w.x size && Nat.blt 0 w.t && Nat.blt w.t size && Nat.blt 0 w.r && Nat.blt w.r size &&
    !Nat.beq w.x w.t && !Nat.beq w.x w.r && !Nat.beq w.t w.r &&
    (!w.extra || (Nat.blt 1 w.x && Nat.blt 1 w.t && Nat.blt 1 w.r)) && (!w.sym || w.extra)

/-- Whether an algorithm has the parameters of a walk. -/
def Walk.takes (w : Walk) (params : List ParamMode) : Bool :=
  match params, w.extra with
  | [.required], false => true
  | [.required, .required], true => true
  | _, _ => false

/-- The walk that an algorithm is, if it is one: the default definition of the operation that it calls. -/
def walk? (P : Program) (a : AlgId) : Option Walk :=
  match P.def? a with
  | some (.proc q) => match Walk.read (q.code.toList.map (·.instr)) with
    | none => none
    | some w => match P.sdos.find? w.op with
      | none => none
      | some table => match table.otherwise with
        | none => none
        | some rule =>
          match Nat.beq rule.proc a && Nat.beq q.id a && rule.kids.isEmpty && !Nat.beq w.op n%"Evaluation" && w.isApart q.size &&
              w.takes q.params && q.shortcut.isNone with
          | true => some { w with table, size := q.size }
          | false => none
  | _ => none

/-- The walks of a program, each with its algorithm. -/
def walksOf (P : Program) : List (AlgId × Walk) :=
  P.sdos.toList.filterMap fun (_, table) => match table.otherwise with
    | some rule => match walk? P rule.proc with
      | some w => some (rule.proc, w)
      | none => none
    | none => none

/-! ## Running -/

/-- What becomes of a run after a step, and the texts that are kept then. -/
@[inline] def afterStep {τ : Type} (again : Config M H → List H.Choice → RunResult M H × τ) (trees : τ) (cs : List H.Choice) :
    StepResult M H → RunResult M H × τ
  | .next c' => again c' cs
  | .needs c k => match cs with
    | [] => (.needsChoice c, trees)
    | x :: cs => match k x with
      | some c' => again c' cs
      | none => (.stop .invalidChoice c cs, trees)
  | .done v c' => (.done v c' cs, trees)
  | .stop why c' => (.stop why c' cs, trees)

/-- The lines of an algorithm, when it has some. -/
def linesOf? (P : Program) (a : AlgId) : Option (Array Line) :=
  match P.def? a with
  | some (.proc q) => some q.code
  | _ => none

/-- An algorithm with its lines and the walk that it is, if it is one. A run keeps the one that it is in, for most steps stay there. -/
structure Kept (ws : List (AlgId × Walk)) (P : Program) where
  id : AlgId
  lines : Option (Array Line)
  walk : Option Walk
  lines_eq : linesOf? P id = lines
  walk_eq : find? id ws = walk

def keep (ws : List (AlgId × Walk)) (P : Program) (a : AlgId) : Kept ws P := ⟨a, linesOf? P a, find? a ws, rfl, rfl⟩

/-- What is kept, when it is this algorithm, and else what is found for it. -/
@[inline] def Kept.of {ws : List (AlgId × Walk)} {P : Program} (kept : Kept ws P) (a : AlgId) : { kept : Kept ws P // kept.id = a } :=
  match decEq kept.id a with
  | isTrue h => ⟨kept, h⟩
  | isFalse _ => ⟨keep ws P a, rfl⟩

/-- The line at a position. -/
@[inline] def Kept.line {ws : List (AlgId × Walk)} {P : Program} (kept : Kept ws P) (pc : Nat) : Option Line :=
  match kept.lines with
  | some ls => item? ls pc
  | none => none

/-- `run`, which takes the walks `ws` in one go, looks an algorithm up when it comes to another one, and parses no text again that it has in `trees`. `fuel` is at least the budget, and bounds how often it goes on.
A walk that the budget would cut may take up to `extra` steps more, for what it leaves when it's cut is an activation for each node that it is in; the number that comes with the result says how many it took. -/
def runWith (ws : List (AlgId × Walk)) (P : Program) (H : HostOps M) :
    (fuel budget extra : Nat) → (trees : Trees M P.parser) → (kept : Kept ws P) → (c : Config M H) → (cs : List H.Choice) → RunResult M H × Trees M P.parser × Nat
  | 0, _, _, trees, _, c, cs => (.outOfSteps c cs, trees, 0)
  | fuel + 1, budget, extra, trees, kept, c, cs => match budget with
    | 0 => (.outOfSteps c cs, trees, 0)
    | n + 1 => match c with
      | ⟨.alg a pc L dst :: fs, cx, ag, σ, h, k⟩ => match kept.of a with
        | ⟨kept, _⟩ => match kept.walk with
          | none => match kept.line pc with
            | some ⟨p, .eval d (.parse text goal)⟩ => match parseLine P H a pc L dst fs cx ag σ h k p d text goal trees with
              | (r, trees) => afterStep (runWith ws P H fuel n extra trees kept) (trees, 0) cs r
            | line => afterStep (runWith ws P H fuel n extra trees kept) (trees, 0) cs (runLine P H a pc L dst fs cx ag σ h k line)
          | some w => match w.from (n + extra - 20) σ a pc L dst fs with
            | some (frames, j + 1) => match Nat.ble j n with
              | true => runWith ws P H fuel (n - j) extra trees kept ⟨frames, cx, ag, σ, h, k + (j + 1)⟩ cs
              | false => match Nat.ble j (n + extra) with
                | true => (.outOfSteps ⟨frames, cx, ag, σ, h, k + (j + 1)⟩ cs, trees, j - n)
                | false => afterStep (runWith ws P H fuel n extra trees kept) (trees, 0) cs (runLine P H a pc L dst fs cx ag σ h k (kept.line pc))
            | _ => afterStep (runWith ws P H fuel n extra trees kept) (trees, 0) cs (runLine P H a pc L dst fs cx ag σ h k (kept.line pc))
      | c => afterStep (runWith ws P H fuel n extra trees kept) (trees, 0) cs (step P H c)

/-- `run` with the texts that were parsed before, and which these are then. A walk may take it up to `extra` steps past the budget: the last number says how many it took. -/
def runKeeping (budget extra : Nat) (P : Program) (H : HostOps M) (trees : Trees M P.parser) (c : Config M H) (cs : List H.Choice) :
    RunResult M H × Trees M P.parser × Nat :=
  let ws := walksOf P
  runWith ws P H budget budget extra trees (keep ws P 0) c cs

/-- `run`, as compiled code does it. -/
def runWalking (budget : Nat) (P : Program) (H : HostOps M) (c : Config M H) (cs : List H.Choice) : RunResult M H := (runKeeping budget 0 P H [] c cs).1

/-! ## The steps of a walk -/

/-- From the frames `fs` a run comes to the frames `fs'` in `k` steps, whatever its other parts are, and nothing else changes. -/
def Goes (P : Program) (H : HostOps M) (σ : M.Store) (k : Nat) (fs fs' : List (Frame M.toSorts)) : Prop :=
  ∀ cx ag h m n cs, run (k + n) P H ⟨fs, cx, ag, σ, h, m⟩ cs = run n P H ⟨fs', cx, ag, σ, h, m + k⟩ cs

variable {σ : M.Store}

theorem Goes.refl (fs : List (Frame M.toSorts)) : Goes P H σ 0 fs fs := fun cx ag h m n cs => by
  rw [Nat.zero_add, Nat.add_zero]

theorem Goes.trans {j k : Nat} {fs fs' fs'' : List (Frame M.toSorts)} (h₁ : Goes P H σ j fs fs') (h₂ : Goes P H σ k fs' fs'') :
    Goes P H σ (j + k) fs fs'' := fun cx ag h m n cs => by
  rw [Nat.add_assoc, h₁ cx ag h m, h₂ cx ag h (m + j), Nat.add_assoc]

/-- One step that goes on with other frames only. -/
theorem Goes.one {fs fs' : List (Frame M.toSorts)}
    (hs : ∀ cx ag h m, step P H ⟨fs, cx, ag, σ, h, m⟩ = .next ⟨fs', cx, ag, σ, h, m + 1⟩) : Goes P H σ 1 fs fs' := fun cx ag h m n cs => by
  rw [Nat.add_comm 1 n]
  simp only [run, hs]

/-! ### Locals -/

theorem length_pad : ∀ (vs : List (Value M)) (n : Nat), vs.length ≤ n → (initialLocals.pad vs n).length = n
  | [], n, _ => by simp [initialLocals.pad]
  | v :: vs, n, h => by
    have h : vs.length + 1 ≤ n := h
    show (initialLocals.pad vs (n - 1)).length + 1 = n
    rw [length_pad vs (n - 1) (by omega)]; omega

theorem size_initialLocals {vs : List (Value M)} {n : Nat} (h : vs.length ≤ n) : (initialLocals vs n).size = n := length_pad vs n h

theorem local?_first (v : Value M) (vs : List (Value M)) (n : Nat) : local? (initialLocals (v :: vs) n) 0 = v := rfl

theorem local?_second (v w : Value M) (vs : List (Value M)) (n : Nat) : local? (initialLocals (v :: w :: vs) n) 1 = w := rfl

/-! ### One instruction each -/

theorem Walk.instr_isa (w : Walk) : w.instr w.isa = some (.branch (.isA (.var w.x) (.kind .nonterminalInstance)) 3) := by
  unfold Walk.instr Walk.isa; cases w.sym <;> rfl
theorem Walk.instr_call (w : Walk) : w.instr (w.isa + 1) = some (.call w.t (.sdo w.op) w.args) := by
  unfold Walk.instr Walk.isa; cases w.sym <;> rfl
theorem Walk.instr_result (w : Walk) : w.instr (w.isa + 2) = some (.branch (.is (.var w.t) (.lit (.bool w.stop))) 1) := by
  unfold Walk.instr Walk.isa; cases w.sym <;> rfl
theorem Walk.instr_loop (w : Walk) : w.instr (w.isa + 4) = some (.loop (w.isa + 3)) := by
  unfold Walk.instr Walk.isa; cases w.sym <;> rfl
theorem Walk.instr_ret (w : Walk) : w.instr (w.isa + 5) = some (.ret (.lit (.bool !w.stop))) := by
  unfold Walk.instr Walk.isa; cases w.sym <;> rfl

section
variable {a : AlgId} {w : Walk} (hw : w.Of P a) {L : Locals M} {dst : Nat} {below : List (Frame M.toSorts)}
include hw

/-- The step that a walk takes at a position. -/
theorem Walk.Of.step {i : Nat} {ins : Instr} (hi : w.instr i = some ins) (cx : List Ref) (ag : Ref) (h : H.State) (m : Nat) :
    ∃ p, step P H ⟨.alg a i L dst :: below, cx, ag, σ, h, m⟩ =
      seenByProgram P (m + 1) (exec a i L dst below cx ag (m + 1) p H h ⟨P, below, cx, ag⟩ σ ins) := by
  obtain ⟨p, hp⟩ := hw.steps i ins hi
  exact ⟨p, by show runLine P H a i L dst below cx ag σ h m (fetch P a i) = _; rw [hp]; rfl⟩

theorem Walk.Of.start {tree : Ref} {n : ParseNode} (h0 : local? L 0 = .node tree n) :
    Goes P H σ 1 (.alg a 0 L dst :: below) (.alg a 1 (setLocal L w.r (.rest (Prim.presentKids tree n.kids))) dst :: below) :=
  .one fun cx ag h m => by
    obtain ⟨p, hp⟩ := hw.step (σ := σ) (L := L) (dst := dst) (below := below) (i := 0) rfl cx ag h m
    rw [hp]
    show seenByProgram P (m + 1) (putIn a 0 L dst below cx ag h (m + 1) p w.r (childNodesOf (.ok [local? L 0] σ))) = _
    rw [h0]
    rfl

theorem Walk.Of.next {v : Value M} {vs : List (Value M)} (hr : local? L w.r = .rest (v :: vs)) :
    Goes P H σ 1 (.alg a 1 L dst :: below) (.alg a 2 (setLocal (setLocal L w.r (.rest vs)) w.x v) dst :: below) :=
  .one fun cx ag h m => by
    obtain ⟨p, hp⟩ := hw.step (σ := σ) (L := L) (dst := dst) (below := below) (i := 1) rfl cx ag h m
    rw [hp]
    show seenByProgram P (m + 1) (nextOf a 1 L dst below cx ag h (m + 1) p w.x w.r (w.isa + 3) σ (local? L w.r)) = _
    rw [hr]
    rfl

theorem Walk.Of.last (hr : local? L w.r = .rest []) :
    Goes P H σ 1 (.alg a 1 L dst :: below) (.alg a (w.isa + 5) L dst :: below) :=
  .one fun cx ag h m => by
    obtain ⟨p, hp⟩ := hw.step (σ := σ) (L := L) (dst := dst) (below := below) (i := 1) rfl cx ag h m
    rw [hp]
    show seenByProgram P (m + 1) (nextOf a 1 L dst below cx ag h (m + 1) p w.x w.r (w.isa + 3) σ (local? L w.r)) = _
    rw [hr]
    show StepResult.next _ = _
    rw [show 1 + 1 + (w.isa + 3) = w.isa + 5 by omega]

/-- An instruction that goes on with other frames only is a step. -/
theorem Walk.Of.goes {i : Nat} {ins : Instr} {fs : List (Frame M.toSorts)} (hi : w.instr i = some ins)
    (he : ∀ cx ag h m p, exec a i L dst below cx ag (m + 1) p H h ⟨P, below, cx, ag⟩ σ ins = .next ⟨fs, cx, ag, σ, h, m + 1⟩) :
    Goes P H σ 1 (.alg a i L dst :: below) fs :=
  .one fun cx ag h m => by
    obtain ⟨p, hp⟩ := hw.step (σ := σ) (L := L) (dst := dst) (below := below) hi cx ag h m
    rw [hp, he]; rfl

/-- "if _child_ is an instance of _symbol_, return *true*", for a child that is none. -/
theorem Walk.Of.notSymbol {tree : Ref} {c : ParseNode} {s : Value M} (hx : local? L w.x = .node tree c) (h1 : w.extra = true → local? L 1 = s)
    (hp : w.passes σ tree s c = true) : Goes P H σ (w.isa / 2 - 1) (.alg a 2 L dst :: below) (.alg a w.isa L dst :: below) := by
  unfold Walk.passes at hp
  cases hs : w.sym with
  | false => rw [show w.isa = 2 by unfold Walk.isa; rw [hs]]; exact .refl _
  | true =>
    rw [hs] at hp
    rw [show w.isa = 4 by unfold Walk.isa; rw [hs]]
    have h1 := h1 (hw.locals.2.2.2.2.2.2.2 hs)
    have hq : isInstanceOfSymbol σ tree c s = .ok false := by
      generalize isInstanceOfSymbol σ tree c s = r at hp ⊢
      match r, hp with
      | .ok false, _ => rfl
    have hv : readLocal s σ = .ok s σ := by
      cases s <;> first | rfl | (unfold isInstanceOfSymbol at hq; cases hq)
    refine hw.goes (i := 2) (ins := .branch (.pred .isInstanceOf [.var w.x, .var 1]) 1) (by unfold Walk.instr; simp [hs]) fun cx ag h m p => ?_
    show branchOn a 2 L dst below cx ag h (m + 1) p 1 (aboutAll (fun vs σ => predicate ⟨P, below, cx, ag⟩ σ .isInstanceOf vs)
      (andThen (fun σ => andThen (fun σ => .ok [] σ) (readLocal (local? L 1) σ)) (readLocal (local? L w.x) σ))) = _
    rw [hx, h1]
    show branchOn a 2 L dst below cx ag h (m + 1) p 1 (aboutAll _ (prependTo _ (andThen _ (readLocal s σ)))) = _
    rw [hv]
    show branchOn a 2 L dst below cx ag h (m + 1) p 1 (Res.ofExcept σ (isInstanceOfSymbol σ tree c s)) = _
    rw [hq]; rfl

/-- "if _child_ is an instance of a nonterminal": it is a terminal, and the loop goes on. -/
theorem Walk.Of.terminal {tree : Ref} {u v : Nat} (hx : local? L w.x = .node tree (.term u v)) :
    Goes P H σ 2 (.alg a w.isa L dst :: below) (.alg a 1 L dst :: below) := by
  refine .trans (j := 1) (k := 1) (fs' := .alg a (w.isa + 4) L dst :: below) (hw.goes w.instr_isa fun cx ag h m p => ?_)
    (hw.goes w.instr_loop fun cx ag h m p => ?_)
  · show branchOn a w.isa L dst below cx ag h (m + 1) p 3 (about _ (readLocal (local? L w.x) σ)) = _
    rw [hx]
    show StepResult.next _ = _
    rw [show w.isa + 1 + 3 = w.isa + 4 by omega]
  · show StepResult.next _ = _
    rw [show w.isa + 4 - (w.isa + 3) = 1 by omega]

/-- "if _child_ is an instance of a nonterminal": it is. -/
theorem Walk.Of.nonterminal {tree : Ref} {i b p x y : Nat} {st : Bool} {ks cs : List ParseNode}
    (hx : local? L w.x = .node tree (.node i b p st x y ks cs)) :
    Goes P H σ 1 (.alg a w.isa L dst :: below) (.alg a (w.isa + 1) L dst :: below) := by
  refine hw.goes w.instr_isa fun cx ag h m p => ?_
  show branchOn a w.isa L dst below cx ag h (m + 1) p 3 (about _ (readLocal (local? L w.x) σ)) = _
  rw [hx]; rfl

/-- The operation of a child without a rule of its own is the same algorithm. -/
theorem Walk.Of.call {tree : Ref} {i b p x y : Nat} {st : Bool} {ks cs : List ParseNode} {s : Value M}
    (hx : local? L w.x = .node tree (.node i b p st x y ks cs)) (h1 : w.extra = true → local? L 1 = s) (hr : ruleOf w.table b ks = none) :
    Goes P H σ 1 (.alg a (w.isa + 1) L dst :: below)
      (.alg a 0 (initialLocals (w.values tree s (.node i b p st x y ks cs)) w.size) w.t :: .alg a (w.isa + 2) L dst :: below) := by
  refine hw.goes w.instr_call fun cx ag h m p' => ?_
  obtain ⟨q, hq, hid, hsize, hparams, hplain⟩ := hw.proc
  obtain ⟨rule, ho, hproc, hkids⟩ := hw.otherwise
  have hargs : evalArgs ⟨P, below, cx, ag⟩ L w.args σ = .ok (w.values tree s (.node i b p st x y ks cs)) σ := by
    unfold Walk.args Walk.values
    cases he : w.extra with
    | true =>
      show prependTo (local? L w.x) (prependTo (local? L 1) (.ok [] σ)) = _
      rw [hx, h1 he]; rfl
    | false =>
      show prependTo (local? L w.x) (.ok [] σ) = _
      rw [hx]; rfl
  show callWith a (w.isa + 1) L dst below cx ag (m + 1) p' ⟨P, below, cx, ag⟩ H h w.t (.sdo w.op) σ (evalArgs _ L w.args σ) = _
  rw [hargs]
  have hres : resolve ⟨P, below, cx, ag⟩ σ (.sdo w.op) (w.values tree s (.node i b p st x y ks cs)) =
      .ok ⟨a, w.values tree s (.node i b p st x y ks cs), false⟩ := by
    unfold Walk.values
    show (match P.sdos.find? w.op with
      | some table => match findRule table (.node i b p st x y ks cs) with
        | some (r, n) => Except.ok (ruleTarget σ w.op tree _ r n)
        | none => _
      | none => _) = _
    rw [hw.table]
    show (match findRule w.table (.node i b p st x y ks cs) with
      | some (r, n) => Except.ok (ruleTarget σ w.op tree _ r n)
      | none => _) = _
    have hf : findRule w.table (.node i b p st x y ks cs) = some (rule, .node i b p st x y ks cs) := by
      unfold findRule; rw [hr, ho]
    rw [hf]
    show Except.ok (ruleTarget ..) = _
    unfold ruleTarget
    rw [hw.notEvaluation, hproc, hkids]
    rfl
  show enter a (w.isa + 1) L dst below cx ag (m + 1) p' P H h w.t σ σ (resolve ⟨P, below, cx, ag⟩ σ (.sdo w.op) _) = _
  rw [hres]
  show (match P.def? a with
    | some (.proc q) => asked a (w.isa + 1) L dst below cx ag h (m + 1) p' P q w.t (bindArgs false q.params _ σ)
    | some .host => _
    | none => _) = _
  rw [hq]
  show asked a (w.isa + 1) L dst below cx ag h (m + 1) p' P q w.t (bindArgs false q.params _ σ) = _
  have hb : bindArgs false q.params (w.values tree s (.node i b p st x y ks cs)) σ = .ok (w.values tree s (.node i b p st x y ks cs)) σ := by
    rw [hparams]; unfold Walk.params Walk.values; cases w.extra <;> rfl
  rw [hb]
  simp only [asked, Proc.known, hplain]
  show StepResult.next _ = _
  rw [hid, hsize]

/-- The result of a child was not the one that ends the loop. -/
theorem Walk.Of.goOn {b : Bool} (ht : local? L w.t = .bool b) (hb : (b == w.stop) = false) :
    Goes P H σ 2 (.alg a (w.isa + 2) L dst :: below) (.alg a 1 L dst :: below) := by
  refine .trans (j := 1) (k := 1) (fs' := .alg a (w.isa + 4) L dst :: below) (hw.goes w.instr_result fun cx ag h m p => ?_)
    (hw.goes w.instr_loop fun cx ag h m p => ?_)
  · show branchOn a (w.isa + 2) L dst below cx ag h (m + 1) p 1 (aboutAll areSame (andThen _ (readLocal (local? L w.t) σ))) = _
    rw [ht]
    show branchOn a (w.isa + 2) L dst below cx ag h (m + 1) p 1 (.ok (b == w.stop) σ) = _
    rw [hb]
    show StepResult.next _ = _
    rw [show w.isa + 2 + 1 + 1 = w.isa + 4 by omega]
  · show StepResult.next _ = _
    rw [show w.isa + 4 - (w.isa + 3) = 1 by omega]

end

/-- After the last child a walk returns, and the loop below it goes on with its next child. -/
theorem Walk.Of.back {a : AlgId} {w : Walk} (hw : w.Of P a) {L L' : Locals M} {dst : Nat} {below : List (Frame M.toSorts)} (hs : L.size = w.size) :
    Goes P H σ 3 (.alg a (w.isa + 5) L' w.t :: .alg a (w.isa + 2) L dst :: below) (.alg a 1 (setLocal L w.t (.bool !w.stop)) dst :: below) := by
  refine .trans (j := 1) (k := 2) (fs' := .alg a (w.isa + 2) (setLocal L w.t (.bool !w.stop)) dst :: below)
    (hw.goes w.instr_ret fun cx ag h m p => rfl)
    (hw.goOn (local?_same _ (by rw [hs]; exact hw.locals.2.1.2)) (by cases w.stop <;> rfl))

/-! ## Walks are runs -/

/-- After `k` steps from the frames `fs`, a walk whose activation gives its result to `dst` comes to `r`. -/
def Walked.Is (P : Program) (H : HostOps M) (σ : M.Store) (a : AlgId) (w : Walk) (dst : Nat) (below : List (Frame M.toSorts)) (k : Nat)
    (fs : List (Frame M.toSorts)) : Walked M → Prop
  | .over L k' => ∃ j, k' = k + j ∧ Goes P H σ j fs (.alg a (w.isa + 5) L dst :: below)
  | .at frames k' => ∃ j, k' = k + j ∧ Goes P H σ j fs frames

theorem Walked.Is.after {a : AlgId} {w : Walk} {dst : Nat} {below : List (Frame M.toSorts)} {k i : Nat} {fs fs' : List (Frame M.toSorts)}
    {r : Walked M} (h : Goes P H σ i fs fs') (hr : r.Is P H σ a w dst below (k + i) fs') : r.Is P H σ a w dst below k fs := by
  cases r with
  | over L k' => obtain ⟨j, hj, hg⟩ := hr; exact ⟨i + j, by omega, h.trans hg⟩
  | «at» frames k' => obtain ⟨j, hj, hg⟩ := hr; exact ⟨i + j, by omega, h.trans hg⟩

section
variable {a : AlgId} {w : Walk} (hw : w.Of P a) (limit : Nat)
include hw

theorem Walk.Of.apart : w.x < w.size ∧ w.t < w.size ∧ w.r < w.size ∧ w.x ≠ w.t ∧ w.x ≠ w.r ∧ w.t ≠ w.r ∧
    (w.extra = true → w.x ≠ 1 ∧ w.t ≠ 1 ∧ w.r ≠ 1) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, _⟩ := hw.locals
  exact ⟨h1.2, h2.2, h3.2, h4, h5, h6, fun h => ⟨by have := h7 h; omega, by have := h7 h; omega, by have := h7 h; omega⟩⟩

theorem Walk.Of.size_values (tree : Ref) (s : Value M) (c : ParseNode) : (w.values tree s c).length ≤ w.size := by
  obtain ⟨h1, _, _, _, _, _, h7, _⟩ := hw.locals
  unfold Walk.values
  cases he : w.extra with
  | true => have := h7 he; show 2 ≤ _; omega
  | false => show 1 ≤ _; omega

/-- What a loop's locals have when the next child is in its local. -/
theorem Walk.Of.taken_spec {tree : Ref} {s : Value M} {L : Locals M} {c : ParseNode} {cs : List ParseNode} (hs : L.size = w.size)
    (h1 : w.extra = true → local? L 1 = s) :
    (w.taken tree L c cs).size = w.size ∧ local? (w.taken tree L c cs) w.x = .node tree c ∧
      local? (w.taken tree L c cs) w.r = .rest (Prim.presentKids tree cs) ∧ (w.extra = true → local? (w.taken tree L c cs) 1 = s) := by
  obtain ⟨hx, ht, hr, _, hxr, _, he⟩ := hw.apart
  unfold Walk.taken
  have hl : (setLocal L w.r (.rest (Prim.presentKids tree cs)) : Locals M).size = w.size := by rw [size_setLocal, hs]
  refine ⟨by rw [size_setLocal, hl], local?_same _ (by rw [hl]; exact hx), ?_, fun h => ?_⟩
  · rw [local?_other _ (by rw [hl]; exact hx) hxr, local?_same _ (by rw [hs]; exact hr)]
  · rw [local?_other _ (by rw [hl]; exact hx) (he h).1, local?_other _ (by rw [hs]; exact hr) (he h).2.2, h1 h]

omit limit in
mutual
/-- spec 011 FR19, FR5: as many steps as `Walk.cost` counts lead from the start of the activation for a node to where it returns, whatever is in its locals then. -/
theorem Walk.Of.cost_spec (tree : Ref) (s : Value M) : ∀ (c : ParseNode) (j : Nat) (dst : Nat) (below : List (Frame M.toSorts)), w.cost σ tree s c = some j →
    ∃ L', Goes P H σ j (.alg a 0 (initialLocals (w.values tree s c) w.size) dst :: below) (.alg a (w.isa + 5) L' dst :: below)
  | .node i b p st x y ks cs, j, dst, below, h => by
    obtain ⟨hx, ht, hr, _, _, _, he⟩ := hw.apart
    have hl := size_initialLocals (hw.size_values tree s (.node i b p st x y ks cs))
    have h1 : w.extra = true → local? (initialLocals (w.values tree s (.node i b p st x y ks cs)) w.size) 1 = s := fun h => by
      unfold Walk.values; rw [h]; rfl
    unfold Walk.cost at h
    split at h
    · next k hk =>
      cases h
      obtain ⟨L', hg⟩ := Walk.Of.costs_spec tree s ks k dst below
        (setLocal (initialLocals (w.values tree s (.node i b p st x y ks cs)) w.size) w.r (.rest (Prim.presentKids tree ks)))
        (by rw [size_setLocal, hl]) (local?_same _ (by rw [hl]; exact hr)) (fun h => by rw [local?_other _ (by rw [hl]; exact hr) (he h).2.2]; exact h1 h) hk
      exact ⟨L', (hw.start (n := .node i b p st x y ks cs) (by unfold Walk.values; rfl)).trans hg⟩
    · cases h
  | .absent, _, _, _, h => by unfold Walk.cost at h; cases h
  | .term _ _, _, _, _, h => by unfold Walk.cost at h; cases h
theorem Walk.Of.costs_spec (tree : Ref) (s : Value M) : ∀ (cs : List ParseNode) (j : Nat) (dst : Nat) (below : List (Frame M.toSorts)) (L : Locals M),
    L.size = w.size → local? L w.r = .rest (Prim.presentKids tree cs) → (w.extra = true → local? L 1 = s) → w.costs σ tree s cs = some j →
    ∃ L', Goes P H σ j (.alg a 1 L dst :: below) (.alg a (w.isa + 5) L' dst :: below)
  | [], j, dst, below, L, hs, hr, h1, h => by
    unfold Walk.costs at h
    cases h
    exact ⟨L, hw.last hr⟩
  | c :: cs, j, dst, below, L, hs, hr, h1, h => by
    unfold Walk.costs at h
    cases c with
    | absent => exact Walk.Of.costs_spec tree s cs j dst below L hs hr h1 h
    | term u v =>
      obtain ⟨hs', hx', hr', h1'⟩ := hw.taken_spec (c := .term u v) (cs := cs) (tree := tree) hs h1
      simp only at h
      split at h
      · next hp =>
        split at h
        · next k hk =>
          cases h
          have := (hw.next (σ := σ) (H := H) (dst := dst) (below := below) hr).trans ((hw.notSymbol (dst := dst) (below := below) hx' h1' hp).trans
            (hw.terminal hx'))
          rw [show 1 + (w.isa / 2 - 1 + 2) = w.isa / 2 + 2 by unfold Walk.isa; cases w.sym <;> rfl] at this
          obtain ⟨L', hg⟩ := Walk.Of.costs_spec tree s cs k dst below _ hs' hr' h1' hk
          exact ⟨L', this.trans hg⟩
        · cases h
      · cases h
    | node i b p st x y ks us =>
      obtain ⟨hs', hx', hr', h1'⟩ := hw.taken_spec (c := .node i b p st x y ks us) (cs := cs) (tree := tree) hs h1
      simp only at h
      split at h
      · next hp hrule =>
        split at h
        · next j' k hj hk =>
          cases h
          have to_call := (hw.next (σ := σ) (H := H) (dst := dst) (below := below) hr).trans
            ((hw.notSymbol (dst := dst) (below := below) hx' h1' hp).trans (hw.nonterminal hx'))
          rw [show 1 + (w.isa / 2 - 1 + 1) = w.isa / 2 + 1 by unfold Walk.isa; cases w.sym <;> rfl] at to_call
          obtain ⟨_, ht, _, _, _, htr, he⟩ := hw.apart
          obtain ⟨L₁, inside⟩ := Walk.Of.cost_spec tree s (.node i b p st x y ks us) j' w.t
            (.alg a (w.isa + 2) (w.taken tree L (.node i b p st x y ks us) cs) dst :: below) hj
          have back := ((to_call.trans (hw.call hx' h1' hrule)).trans inside).trans (hw.back hs')
          obtain ⟨L', hg⟩ := Walk.Of.costs_spec tree s cs k dst below (setLocal (w.taken tree L (.node i b p st x y ks us) cs) w.t (.bool !w.stop))
            (by rw [size_setLocal, hs']) (by rw [local?_other _ (by rw [hs']; exact ht) htr]; exact hr')
            (fun h => by rw [local?_other _ (by rw [hs']; exact ht) (he h).2.1]; exact h1' h) hk
          exact ⟨L', back.trans hg⟩
        · cases h
      · cases h
end

mutual
theorem Walk.Of.visit_spec (counts : Bool) (tree : Ref) (s : Value M) : ∀ (c : ParseNode) (dst : Nat) (below : List (Frame M.toSorts)) (d k : Nat),
    (∃ i b p st x y ks cs, c = .node i b p st x y ks cs) →
    (Walk.visit w a σ limit counts tree s dst below d k c).Is P H σ a w dst below k (.alg a 0 (initialLocals (w.values tree s c) w.size) dst :: below)
  | .node i b p st x y ks cs, dst, below, d, k, _ => by
    obtain ⟨hx, ht, hr, _, _, _, he⟩ := hw.apart
    have hl := size_initialLocals (hw.size_values tree s (.node i b p st x y ks cs))
    have h1 : w.extra = true → local? (initialLocals (w.values tree s (.node i b p st x y ks cs)) w.size) 1 = s := fun h => by
      unfold Walk.values; rw [h]; rfl
    unfold Walk.visit
    refine .after (hw.start (n := .node i b p st x y ks cs) (by unfold Walk.values; rfl)) ?_
    exact Walk.Of.go_spec counts tree s ks dst below d _ (k + 1) (by rw [size_setLocal, hl])
      (local?_same _ (by rw [hl]; exact hr)) (fun h => by rw [local?_other _ (by rw [hl]; exact hr) (he h).2.2]; exact h1 h)
  | .absent, _, _, _, _, h => by obtain ⟨_, _, _, _, _, _, _, _, h⟩ := h; cases h
  | .term _ _, _, _, _, _, h => by obtain ⟨_, _, _, _, _, _, _, _, h⟩ := h; cases h
theorem Walk.Of.go_spec (counts : Bool) (tree : Ref) (s : Value M) : ∀ (cs : List ParseNode) (dst : Nat) (below : List (Frame M.toSorts)) (d : Nat)
    (L : Locals M) (k : Nat), L.size = w.size → local? L w.r = .rest (Prim.presentKids tree cs) → (w.extra = true → local? L 1 = s) →
    (Walk.go w a σ limit counts tree s dst below d L k cs).Is P H σ a w dst below k (.alg a 1 L dst :: below)
  | [], dst, below, d, L, k, hs, hr, h1 => by
    unfold Walk.go
    split
    · exact ⟨0, rfl, .refl _⟩
    · exact ⟨1, rfl, hw.last hr⟩
  | c :: cs, dst, below, d, L, k, hs, hr, h1 => by
    unfold Walk.go
    split
    · exact ⟨0, rfl, .refl _⟩
    · cases c with
      | absent => exact Walk.Of.go_spec counts tree s cs dst below d L k hs hr h1
      | term u v =>
        obtain ⟨hs', hx', hr', h1'⟩ := hw.taken_spec (c := .term u v) (cs := cs) (tree := tree) hs h1
        simp only
        split
        · next hp =>
          have := (hw.next (σ := σ) (H := H) (dst := dst) (below := below) hr).trans ((hw.notSymbol (dst := dst) (below := below) hx' h1' hp).trans
            (hw.terminal hx'))
          rw [show 1 + (w.isa / 2 - 1 + 2) = w.isa / 2 + 2 by unfold Walk.isa; cases w.sym <;> rfl] at this
          refine .after this ?_
          rw [← Nat.add_assoc]; exact Walk.Of.go_spec counts tree s cs dst below d _ _ hs' hr' h1'
        · exact ⟨0, rfl, .refl _⟩
      | node i b p st x y ks us =>
        obtain ⟨hs', hx', hr', h1'⟩ := hw.taken_spec (c := .node i b p st x y ks us) (cs := cs) (tree := tree) hs h1
        simp only
        split
        · next hp =>
          have to_call := (hw.next (σ := σ) (H := H) (dst := dst) (below := below) hr).trans
            ((hw.notSymbol (dst := dst) (below := below) hx' h1' hp).trans (hw.nonterminal hx'))
          rw [show 1 + (w.isa / 2 - 1 + 1) = w.isa / 2 + 1 by unfold Walk.isa; cases w.sym <;> rfl] at to_call
          split
          · next d hrule =>
            have inside := Walk.Of.visit_spec counts tree s (.node i b p st x y ks us) w.t
              (.alg a (w.isa + 2) (w.taken tree L (.node i b p st x y ks us) cs) dst :: below) d (k + w.isa / 2 + 2) ⟨_, _, _, _, _, _, _, _, rfl⟩
            have to_inside := to_call.trans (hw.call hx' h1' hrule)
            split
            · next L' k' hv =>
              rw [hv] at inside
              obtain ⟨j, hj, hg⟩ := inside
              have back := (to_inside.trans hg).trans (hw.back hs')
              refine .after (i := w.isa / 2 + 1 + 1 + j + 3) back ?_
              rw [show k + (w.isa / 2 + 1 + 1 + j + 3) = k' + 3 by omega]
              obtain ⟨_, ht, _, _, _, htr, he⟩ := hw.apart
              exact Walk.Of.go_spec counts tree s cs dst below (d + 1) _ _ (by rw [size_setLocal, hs'])
                (by rw [local?_other _ (by rw [hs']; exact ht) htr]; exact hr')
                (fun h => by rw [local?_other _ (by rw [hs']; exact ht) (he h).2.1]; exact h1' h)
            · next frames k' hv =>
              rw [hv] at inside
              obtain ⟨j, hj, hg⟩ := inside
              exact ⟨w.isa / 2 + 1 + 1 + j, by omega, to_inside.trans hg⟩
          · next hrule =>
            split
            · next j hj =>
              obtain ⟨L₁, inside⟩ := hw.cost_spec (H := H) tree s _ j w.t (.alg a (w.isa + 2) (w.taken tree L (.node i b p st x y ks us) cs) dst :: below) (counted_spec σ hj)
              refine .after (i := w.isa / 2 + 1 + 1 + j + 3) (((to_call.trans (hw.call hx' h1' hrule)).trans inside).trans (hw.back hs')) ?_
              rw [show k + (w.isa / 2 + 1 + 1 + j + 3) = k + w.isa / 2 + 2 + j + 3 by omega]
              obtain ⟨_, ht, _, _, _, htr, he⟩ := hw.apart
              exact Walk.Of.go_spec counts tree s cs dst below 0 _ _ (by rw [size_setLocal, hs'])
                (by rw [local?_other _ (by rw [hs']; exact ht) htr]; exact hr')
                (fun h => by rw [local?_other _ (by rw [hs']; exact ht) (he h).2.1]; exact h1' h)
            · exact ⟨w.isa / 2 + 1, by omega, to_call⟩
          · exact ⟨w.isa / 2 + 1, by omega, to_call⟩
        · exact ⟨0, rfl, .refl _⟩
end

end

/-- The nodes that are read from what a loop has to visit are what it visits. -/
theorem kidsOf_spec {v : Value M} {tree : Ref} {cs : List ParseNode} (h : kidsOf v = some (tree, cs)) : v = .rest (Prim.presentKids tree cs) := by
  have : ∀ (vs : List (Value M)) (tree : Ref) (cs : List ParseNode), kidsOf.nodesOf vs = some (tree, cs) → vs = Prim.presentKids tree cs := by
    intro vs
    induction vs with
    | nil => intro tree cs h; cases h; rfl
    | cons v vs ih =>
      intro tree cs h
      unfold kidsOf.nodesOf at h
      split at h
      · cases ‹_ :: _ = []›
      · next t n he =>
        cases he
        split at h
        · next hp => cases h; simp only [Prim.presentKids, hp]
        · cases h
      · next t n vs' _ he =>
        cases he
        split at h
        · next t' ns hn =>
          split at h
          · next hp =>
            cases h
            rw [Bool.and_eq_true, Nat.beq_eq] at hp
            obtain ⟨rfl, hp⟩ := hp
            simp only [Prim.presentKids, hp]
            rw [ih _ _ hn]
          · cases h
        · cases h
      · cases h
  unfold kidsOf at h
  split at h
  · rw [this _ _ _ h]
  · cases h

section
variable {a : AlgId} {w : Walk} (hw : w.Of P a) (limit : Nat)
include hw

theorem Walk.Of.climb_spec : ∀ (fs : List (Frame M.toSorts)) (L : Locals M) (dst k : Nat),
    ∃ j, (w.climb a σ limit fs L dst k).2 = k + j ∧
      Goes P H σ j (.alg a (w.isa + 5) L dst :: fs) (w.climb a σ limit fs L dst k).1
  | [], L, dst, k => ⟨0, rfl, .refl _⟩
  | .resumed _ _ :: _, L, dst, k => ⟨0, rfl, .refl _⟩
  | .alg a' pc L' dst' :: fs, L, dst, k => by
    have ih := Walk.Of.climb_spec fs
    unfold Walk.climb
    split
    · next hb hk =>
      simp only [Bool.and_eq_true, Nat.beq_eq] at hb
      obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hs⟩, _⟩ := hb
      obtain ⟨_, ht, _, _, _, htr, he⟩ := hw.apart
      have hg := hw.go_spec (H := H) (σ := σ) limit true _ (local? L' 1) _ dst' fs Walk.depth (setLocal L' w.t (.bool !w.stop)) (k + 3)
        (by rw [size_setLocal, hs]) (by rw [local?_other _ (by rw [hs]; exact ht) htr]; exact kidsOf_spec hk)
        (fun h => local?_other _ (by rw [hs]; exact ht) (he h).2.1)
      have back := hw.back (σ := σ) (H := H) (L' := L) (dst := dst') (below := fs) hs
      split
      · next L'' k' hv =>
        rw [hv] at hg
        obtain ⟨j, hj, hg⟩ := hg
        obtain ⟨j', hj', hc⟩ := ih L'' dst' k'
        exact ⟨3 + j + j', by rw [hj']; omega, (back.trans hg).trans hc⟩
      · next frames k' hv =>
        rw [hv] at hg
        obtain ⟨j, hj, hg⟩ := hg
        exact ⟨3 + j, by show k' = _; omega, back.trans hg⟩
    · exact ⟨0, rfl, .refl _⟩

theorem Walk.Of.on_spec (counts : Bool) (tree : Ref) (s : Value M) (dst : Nat) (fs : List (Frame M.toSorts)) (L : Locals M) (k : Nat) (cs : List ParseNode)
    (hs : L.size = w.size) (hr : local? L w.r = .rest (Prim.presentKids tree cs)) (h1 : w.extra = true → local? L 1 = s) :
    ∃ j, (w.on a σ limit counts tree s dst fs L k cs).2 = k + j ∧ Goes P H σ j (.alg a 1 L dst :: fs) (w.on a σ limit counts tree s dst fs L k cs).1 := by
  have hg := hw.go_spec (H := H) (σ := σ) limit counts tree s cs dst fs Walk.depth L k hs hr h1
  unfold Walk.on
  split
  · next L' k' hv =>
    rw [hv] at hg
    obtain ⟨j, hj, hg⟩ := hg
    obtain ⟨j', hj', hc⟩ := hw.climb_spec (H := H) (σ := σ) limit fs L' dst k'
    exact ⟨j + j', by rw [hj']; omega, hg.trans hc⟩
  · next frames k' hv =>
    rw [hv] at hg
    obtain ⟨j, hj, hg⟩ := hg
    exact ⟨j, hj, hg⟩

end

/-- `Walk.from` is the steps that the machine takes from there. -/
theorem Walk.Of.from_spec {w : Walk} {a : AlgId} (hw : w.Of P a) {limit k pc dst : Nat} {L : Locals M} {fs fs' : List (Frame M.toSorts)}
    (h : w.from limit σ a pc L dst fs = some (fs', k)) : Goes P H σ k (.alg a pc L dst :: fs) fs' := by
  unfold Walk.from at h
  split at h
  · next hpc =>
    obtain rfl := Nat.eq_of_beq_eq_true hpc
    split at h
    case h_2 => cases h
    case h_1 tree i b p st x y ks cs h0 =>
      split at h
      · cases h
      · next hs =>
        have hs := Nat.eq_of_beq_eq_true hs
        obtain ⟨_, _, hr, _, _, _, he⟩ := hw.apart
        obtain ⟨j, hj, hg⟩ := hw.on_spec (H := H) (σ := σ) limit (!w.isInside a fs) tree (local? L 1) dst fs (setLocal L w.r (.rest (Prim.presentKids tree ks))) 1 ks
          (by rw [size_setLocal, hs]) (local?_same _ (by rw [hs]; exact hr)) (fun h => local?_other _ (by rw [hs]; exact hr) (he h).2.2)
        injection h with h
        rw [h] at hj hg
        simp only at hj hg
        rw [hj]
        exact (hw.start (n := .node i b p st x y ks cs) h0).trans hg
  · split at h
    case h_2 => cases h
    case h_1 b tree cs hb ht hk =>
      simp only [Bool.and_eq_true, Nat.beq_eq] at hb
      obtain ⟨rfl, hs⟩ := hb
      split at h
      · next hstop =>
        obtain ⟨j, hj, hg⟩ := hw.on_spec (H := H) (σ := σ) limit true tree (local? L 1) dst fs L 2 cs hs (kidsOf_spec hk) (fun _ => rfl)
        injection h with h
        rw [h] at hj hg
        simp only at hj hg
        rw [hj]
        exact (hw.goOn ht hstop).trans hg
      · cases h

/-- `walked` is the steps that the machine takes from there. -/
theorem walked_spec {ws : List (AlgId × Walk)} (hws : ∀ a w, find? a ws = some w → w.Of P a) {limit k : Nat} {fs fs' : List (Frame M.toSorts)}
    (h : walked ws limit σ fs = some (fs', k)) : Goes P H σ k fs fs' := by
  unfold walked at h
  split at h
  case h_2 => cases h
  case h_1 a pc L dst fs =>
    split at h
    · cases h
    · next w hw => exact (hws _ _ hw).from_spec h

/-! ## The walks of a program are walks -/

theorem mem_of_find? {α : Type} {f : Name} {v : α} : ∀ {l : List (Name × α)}, find? f l = some v → (f, v) ∈ l
  | [], h => by cases h
  | (g, w) :: l, h => by
    unfold find? at h
    split at h
    · next hg => cases h; rw [Nat.eq_of_beq_eq_true hg]; exact .head _
    · exact .tail _ (mem_of_find? h)

/-- The steps that are read as a walk are its steps. -/
theorem Walk.read_spec {code : List Instr} {w : Walk} (h : Walk.read code = some w) : ∀ i ins, w.instr i = some ins → code[i]? = some ins := by
  unfold Walk.read at h
  split at h
  · split at h
    · split at h
      · next hb =>
        cases h
        simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at hb
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hb
        intro i ins hi
        match i with
        | 0 | 1 | 2 | 3 | 4 | 6 | 7 => exact hi
        | 5 => cases hi
        | i + 8 => simp [Walk.instr, Walk.isa] at hi
      · cases h
    · split at h
      · next hb =>
        cases h
        simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at hb
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hb
        intro i ins hi
        match i with
        | 0 | 1 | 2 | 3 | 4 | 6 | 7 => exact hi
        | 5 => cases hi
        | i + 8 => simp [Walk.instr, Walk.isa] at hi
      · cases h
    · cases h
  · split at h
    · next hb =>
      cases h
      simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at hb
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hb
      intro i ins hi
      match i with
      | 0 | 1 | 2 | 4 | 5 | 6 | 8 | 9 => exact hi
      | 3 | 7 => cases hi
      | i + 10 => simp [Walk.instr, Walk.isa] at hi
    · cases h
  · cases h

theorem walk?_spec {a : AlgId} {w : Walk} (h : walk? P a = some w) : w.Of P a := by
  unfold walk? at h
  split at h
  case h_2 => cases h
  case h_1 q hq =>
    split at h
    · cases h
    · next w hread =>
      split at h
      · cases h
      · next table ht =>
        split at h
        · cases h
        · next rule ho =>
          split at h
          · next hb =>
            cases h
            simp only [Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true', List.isEmpty_iff] at hb
            obtain ⟨⟨⟨⟨⟨⟨hproc, hid⟩, hkids⟩, hop⟩, hap⟩, htakes⟩, hplain⟩ := hb
            refine ⟨fun i ins hi => ?_, ⟨q, hq, hid, rfl, ?_, Option.isNone_iff_eq_none.1 hplain⟩, ht, ⟨rule, ho, hproc, hkids⟩, hop, ?_⟩
            · have hi := Walk.read_spec hread i ins hi
              rw [List.getElem?_map, Option.map_eq_some_iff] at hi
              obtain ⟨⟨p, ins'⟩, hl, rfl⟩ := hi
              refine ⟨p, ?_⟩
              unfold fetch
              rw [hq]
              show nth? q.code.toList i = _
              rw [nth?_eq, hl]
            · unfold Walk.takes at htakes
              unfold Walk.params
              split at htakes
              · next h1 h2 => rw [h1]; simp only; rw [h2]
              · next h1 h2 => rw [h1]; simp only; rw [h2]
              · cases htakes
            · simp only [Walk.isApart, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true', Bool.or_eq_true, ← Bool.not_eq_true, Nat.beq_eq] at hap
              obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩ := hap
              exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩, h7, h8, h9, fun h => (h10.resolve_left fun h' => h' h).elim fun h => h.elim fun h h' h'' => ⟨h, h', h''⟩,
                fun h => h11.resolve_left fun h' => h' h⟩
          · cases h

theorem walksOf_spec {a : AlgId} {w : Walk} (h : find? a (walksOf P) = some w) : w.Of P a := by
  have h := mem_of_find? h
  unfold walksOf at h
  rw [List.mem_filterMap] at h
  obtain ⟨⟨op, table⟩, _, h⟩ := h
  simp only at h
  split at h
  · split at h
    · next hw => cases h; exact walk?_spec hw
    · cases h
  · cases h

/-! ## The same run -/

theorem Kept.line_eq {ws : List (AlgId × Walk)} {a : AlgId} (kept : { kept : Kept ws P // kept.id = a }) (pc : Nat) : kept.1.line pc = fetch P a pc := by
  obtain ⟨⟨_, _, _, hl, _⟩, rfl⟩ := kept
  simp only [Kept.line, ← hl, linesOf?, fetch]
  split <;> next h => split at h <;> simp_all

theorem runWith_eq {ws : List (AlgId × Walk)} (hws : ∀ a w, find? a ws = some w → w.Of P a) (extra : Nat) :
    ∀ (fuel budget : Nat) (trees : Trees M P.parser) (kept : Kept ws P) (c : Config M H) (cs : List H.Choice), budget ≤ fuel →
      (runWith ws P H fuel budget extra trees kept c cs).1 = run (budget + (runWith ws P H fuel budget extra trees kept c cs).2.2) P H c cs ∧
        (runWith ws P H fuel budget extra trees kept c cs).2.2 ≤ extra
  | 0, 0, _, _, _, _, _ => ⟨rfl, Nat.zero_le _⟩
  | fuel + 1, 0, _, _, _, _, _ => ⟨rfl, Nat.zero_le _⟩
  | fuel + 1, n + 1, trees, kept, c, cs, hb => by
    have ih := runWith_eq hws extra fuel
    have one (trees trees' : Trees M P.parser) (kept : Kept ws P) (r : StepResult M H) (hr : r = step P H c) :
        (afterStep (runWith ws P H fuel n extra trees kept) (trees', 0) cs r).1 =
          run (n + 1 + (afterStep (runWith ws P H fuel n extra trees kept) (trees', 0) cs r).2.2) P H c cs ∧
        (afterStep (runWith ws P H fuel n extra trees kept) (trees', 0) cs r).2.2 ≤ extra := by
      subst hr
      rw [Nat.add_right_comm]
      unfold afterStep run
      cases step P H c with
      | next c' => exact ih n trees kept c' cs (by omega)
      | needs c k => cases cs with
        | nil => exact ⟨rfl, Nat.zero_le _⟩
        | cons x cs =>
          simp only
          cases k x with
          | none => exact ⟨rfl, Nat.zero_le _⟩
          | some c' => exact ih n trees kept c' cs (by omega)
      | done v c' => exact ⟨rfl, Nat.zero_le _⟩
      | stop why c' => exact ⟨rfl, Nat.zero_le _⟩
    unfold runWith
    simp only
    split
    · next a pc L dst fs cx ag σ h k =>
      obtain ⟨kept', e⟩ := kept.of a
      have line : runLine P H a pc L dst fs cx ag σ h k (kept'.line pc) = step P H ⟨.alg a pc L dst :: fs, cx, ag, σ, h, k⟩ := by
        rw [Kept.line_eq ⟨kept', e⟩]; rfl
      simp only
      split
      · split
        · next hl => exact one _ _ _ _ ((parseLine_eq ..).trans (hl ▸ line))
        · exact one _ _ _ _ line
      · next w hw =>
        split
        · next frames j hj =>
          have hw : w.Of P a := hws a w (by rw [← hw, ← kept'.walk_eq, e])
          have walk := fun m => hw.from_spec (H := H) hj cx ag h k m cs
          split
          · next hn =>
            have hn : j ≤ n := by rwa [Nat.ble_eq] at hn
            obtain ⟨h₁, h₂⟩ := ih (n - j) trees kept' ⟨frames, cx, ag, σ, h, k + (j + 1)⟩ cs (by omega)
            refine ⟨?_, h₂⟩
            generalize (runWith ws P H fuel (n - j) extra trees kept' ⟨frames, cx, ag, σ, h, k + (j + 1)⟩ cs).2.2 = more at h₁ ⊢
            rw [h₁, ← walk, show j + 1 + (n - j + more) = n + 1 + more by omega]
          · next hn =>
            have hn : n < j := by rw [← Bool.not_eq_true, Nat.ble_eq] at hn; omega
            split
            · next hm =>
              have hm : j ≤ n + extra := by rwa [Nat.ble_eq] at hm
              refine ⟨?_, show j - n ≤ extra by omega⟩
              show _ = run (n + 1 + (j - n)) P H _ cs
              have := walk 0
              rw [show j + 1 + 0 = n + 1 + (j - n) by omega] at this
              exact this.symm
            · exact one _ _ _ _ line
        · exact one _ _ _ _ line
    · exact one _ _ _ _ rfl

/-- spec 011 FR19, FR5, spec 002 FR3: a run with texts that were parsed before is the run, whichever these are, with as many steps more as it says: at most `extra`. -/
theorem runKeeping_eq (budget extra : Nat) (P : Program) (H : HostOps M) (trees : Trees M P.parser) (c : Config M H) (cs : List H.Choice) :
    (runKeeping budget extra P H trees c cs).1 = run (budget + (runKeeping budget extra P H trees c cs).2.2) P H c cs ∧
      (runKeeping budget extra P H trees c cs).2.2 ≤ extra :=
  runWith_eq (fun _ _ => walksOf_spec) extra budget budget trees _ c cs (Nat.le_refl _)

/-- spec 011 FR5, spec 001 FR1, spec 002 FR3: compiled code takes the walks of a program in one go and keeps the algorithm that it is in, and its runs are those of the steps one by one, for
every program, host, configuration, budget and stream of choices. -/
@[csimp] theorem run_eq : @run = @runWalking := by
  funext M budget P H c cs
  obtain ⟨h₁, h₂⟩ := runKeeping_eq budget 0 P H [] c cs
  rw [Nat.le_zero.mp h₂, Nat.add_zero] at h₁
  exact h₁.symm

end Ecma.Machine

