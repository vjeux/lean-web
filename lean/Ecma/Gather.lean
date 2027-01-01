import Ecma.ParseNode

/-!
# What is gathered from a tree, in a loop

A Parse Node can be as deep as its text is long: |HexDigits| has |HexDigits| in it. The functions of `ParseNode` that gather nodes of a tree in front of others take a stack frame for each node that a node is in. The
code that runs keeps the nodes that are left in a list, the next one first, and what it has found in another (spec 011 FR17). `gather` is that loop for all of them: a function of this kind says which nodes it takes, and
which ones come next.
-/

namespace Ecma.ParseNode

variable {γ : Type}

/-- The nodes that are left, each with what the function knows of its place. -/
abbrev Left (γ : Type) := List (γ × ParseNode)

/-- How much is left. -/
noncomputable def weight : Left γ → Nat
  | [] => 0
  | x :: xs => sizeOf x.2 + 1 + weight xs

/-- Gather from the nodes that are left, in front of `rest`. `found` are those that were found, the last one first; `push` puts what comes next after a node in front of what is left. -/
def gather (takes : γ → ParseNode → Bool) (push : γ → ParseNode → Left γ → Left γ) (down : ∀ c n left, weight (push c n left) < weight ((c, n) :: left))
    (rest found : List ParseNode) (left : Left γ) : List ParseNode :=
  match left with
  | [] => found.reverseAux rest
  | (c, n) :: left => match takes c n with
    | true => gather takes push down rest (n :: found) (push c n left)
    | false => gather takes push down rest found (push c n left)
termination_by weight left
decreasing_by all_goals exact down c n left

/-- What a function gives for the nodes that are left, one after the other, in front of `rest`. -/
def all (F : γ → ParseNode → List ParseNode → List ParseNode) (rest : List ParseNode) : Left γ → List ParseNode
  | [] => rest
  | (c, n) :: left => F c n (all F rest left)

/-- The loop gives what the function gives that goes on as `takes` and `push` say. -/
theorem gather_eq {F : γ → ParseNode → List ParseNode → List ParseNode} {takes : γ → ParseNode → Bool} {push : γ → ParseNode → Left γ → Left γ}
    {down : ∀ c n left, weight (push c n left) < weight ((c, n) :: left)} {rest : List ParseNode}
    (h : ∀ c n left, F c n (all F rest left) = match takes c n with
      | true => n :: all F rest (push c n left)
      | false => all F rest (push c n left)) (found : List ParseNode) (left : Left γ) :
    gather takes push down rest found left = found.reverse ++ all F rest left := by
  fun_induction gather takes push down rest found left with
  | case1 found => rw [List.reverseAux_eq]; rfl
  | case2 found c n left ht ih => rw [ih, all, h, ht]; simp
  | case3 found c n left ht ih => rw [ih, all, h, ht]

/-- The children of a node, in front of what is left. Terminals have nothing to gather. -/
def pushAll (c : γ) : List ParseNode → Left γ → Left γ
  | [], left => left
  | k :: ks, left => match k with
    | node i a p s x y ks' cs' => (c, node i a p s x y ks' cs') :: pushAll c ks left
    | _ => pushAll c ks left

theorem weight_pushAll (c : γ) : ∀ (ks : List ParseNode) (left : Left γ), weight (pushAll c ks left) < sizeOf ks + weight left
  | [], left => by simp only [pushAll, List.nil.sizeOf_spec]; omega
  | k :: ks, left => by
    have := weight_pushAll c ks left
    cases k with
    | node => simp only [pushAll, weight, List.cons.sizeOf_spec]; omega
    | _ => simp only [pushAll, List.cons.sizeOf_spec]; omega

/-- `F` for the children of a node is `G` of their list. -/
theorem all_pushAll {F : γ → ParseNode → List ParseNode → List ParseNode} {G : γ → List ParseNode → List ParseNode → List ParseNode} (rest : List ParseNode)
    (nil : ∀ c r, G c [] r = r) (cons : ∀ c k ks r, G c (k :: ks) r = F c k (G c ks r)) (absent : ∀ c r, F c absent r = r) (term : ∀ c u v r, F c (term u v) r = r) (c : γ) :
    ∀ (ks : List ParseNode) (left : Left γ), all F rest (pushAll c ks left) = G c ks (all F rest left)
  | [], left => (nil ..).symm
  | k :: ks, left => by
    rw [cons, ← all_pushAll rest nil cons absent term c ks left]
    cases k with
    | absent => rw [absent]; rfl
    | term => rw [term]; rfl
    | node => rfl

/-! ## The outermost instances of a nonterminal -/

def isOf (nt : Name) : ParseNode → Bool
  | node _ a .. => Nat.beq (lhs 8 a) nt
  | _ => false

def itemsPush (nt : Name) (_ : Unit) (n : ParseNode) (left : Left Unit) : Left Unit := match n with
  | node _ a _ _ _ _ ks _ => match Nat.beq (lhs 8 a) nt with
    | true => left
    | false => pushAll () ks left
  | _ => left

theorem itemsPush_down (nt : Name) (c : Unit) (n : ParseNode) (left : Left Unit) : weight (itemsPush nt c n left) < weight ((c, n) :: left) := by
  cases n with
  | node i a p s x y ks cs =>
    have := weight_pushAll () ks left
    simp only [itemsPush, weight, node.sizeOf_spec]
    split <;> omega
  | _ => simp only [itemsPush, weight]; omega

/-- `items`, in a loop. -/
def itemsByLoop (nt : Name) (n : ParseNode) (rest : List ParseNode) : List ParseNode :=
  gather (fun _ => isOf nt) (itemsPush nt) (itemsPush_down nt) rest [] [((), n)]

theorem items_absent (nt : Name) (r : List ParseNode) : items nt absent r = r := by rw [items]; exact nofun
theorem items_term (nt : Name) (u v : Nat) (r : List ParseNode) : items nt (term u v) r = r := by rw [items]; exact nofun

/-- spec 011 FR17: the loop is the definition. -/
@[csimp] theorem items_eq : @items = @itemsByLoop := by
  funext nt n rest
  refine .trans rfl (gather_eq (F := fun _ => items nt) (fun c n left => ?_) [] [((), n)]).symm
  cases n with
  | absent => exact items_absent ..
  | term => exact items_term ..
  | node i a p s x y ks cs =>
    have below := all_pushAll (F := fun _ => items nt) (G := fun _ => itemsList nt) rest (fun _ _ => by rw [itemsList]) (fun _ _ _ _ => by rw [itemsList])
      (fun _ => items_absent nt) (fun _ => items_term nt) () ks left
    rw [items]
    simp only [isOf, itemsPush]
    cases Nat.beq (lhs 8 a) nt with
    | true => rfl
    | false => exact below.symm

/-! ## Every instance of a nonterminal -/

def instancesPush (_ : Unit) (n : ParseNode) (left : Left Unit) : Left Unit := match n with
  | node _ _ _ _ _ _ ks _ => pushAll () ks left
  | _ => left

theorem instancesPush_down (c : Unit) (n : ParseNode) (left : Left Unit) : weight (instancesPush c n left) < weight ((c, n) :: left) := by
  cases n with
  | node i a p s x y ks cs =>
    have := weight_pushAll () ks left
    simp only [instancesPush, weight, node.sizeOf_spec]
    omega
  | _ => simp only [instancesPush, weight]; omega

/-- `instances`, in a loop. -/
def instancesByLoop (nt : Name) (n : ParseNode) (rest : List ParseNode) : List ParseNode :=
  gather (fun _ => isOf nt) instancesPush instancesPush_down rest [] [((), n)]

theorem instances_absent (nt : Name) (r : List ParseNode) : instances nt absent r = r := by rw [instances]; exact nofun
theorem instances_term (nt : Name) (u v : Nat) (r : List ParseNode) : instances nt (term u v) r = r := by rw [instances]; exact nofun

/-- spec 011 FR17: the loop is the definition. -/
@[csimp] theorem instances_eq : @instances = @instancesByLoop := by
  funext nt n rest
  refine .trans rfl (gather_eq (F := fun _ => instances nt) (fun c n left => ?_) [] [((), n)]).symm
  cases n with
  | absent => exact instances_absent ..
  | term => exact instances_term ..
  | node i a p s x y ks cs =>
    have below := all_pushAll (F := fun _ => instances nt) (G := fun _ => instancesIn nt) rest (fun _ _ => by rw [instancesIn]) (fun _ _ _ _ => by rw [instancesIn])
      (fun _ => instances_absent nt) (fun _ => instances_term nt) () ks left
    rw [instances, ← below]
    simp only [isOf, instancesPush]
    cases Nat.beq (lhs 8 a) nt <;> rfl

/-! ## The nodes whose early error rules are asked -/

def earlyTakes (first : Bool) : ParseNode → Bool
  | node _ a .. => !(first && exceptAtFirst a)
  | _ => false

def earlyPush (first : Bool) (n : ParseNode) (left : Left Bool) : Left Bool := match n with
  | node _ _ _ _ _ _ ks cs => match cs with
    | [] => pushAll first ks left
    | c :: cs => match sameNodes ks c.kids with
      | true => (first, c) :: pushAll first cs left
      | false => pushAll true ks ((first, c) :: pushAll first cs left)
  | _ => left

theorem earlyPush_down (first : Bool) (n : ParseNode) (left : Left Bool) : weight (earlyPush first n left) < weight ((first, n) :: left) := by
  cases n with
  | node i a p s x y ks cs => cases cs with
    | nil =>
      have := weight_pushAll first ks left
      simp only [earlyPush, weight, node.sizeOf_spec]
      omega
    | cons c cs =>
      have h₁ := weight_pushAll first cs left
      have h₂ := weight_pushAll true ks ((first, c) :: pushAll first cs left)
      simp only [weight] at h₂
      simp only [earlyPush, weight, node.sizeOf_spec, List.cons.sizeOf_spec]
      cases sameNodes ks c.kids <;> simp only [weight] <;> omega
  | _ => simp only [earlyPush, weight]; omega

/-- `earlyErrorNodes`, in a loop. -/
def earlyErrorNodesByLoop (first : Bool) (n : ParseNode) (rest : List ParseNode) : List ParseNode :=
  gather earlyTakes earlyPush earlyPush_down rest [] [(first, n)]

theorem earlyErrorNodes_absent (first : Bool) (r : List ParseNode) : earlyErrorNodes first absent r = r := by rw [earlyErrorNodes]; exact nofun
theorem earlyErrorNodes_term (first : Bool) (u v : Nat) (r : List ParseNode) : earlyErrorNodes first (term u v) r = r := by rw [earlyErrorNodes]; exact nofun

theorem earlyErrorNodes_node (first : Bool) (i a p : Nat) (s : Bool) (x y : Nat) (ks cs r : List ParseNode) :
    earlyErrorNodes first (node i a p s x y ks cs) r = match earlyTakes first (node i a p s x y ks cs), cs with
      | true, [] => node i a p s x y ks cs :: earlyErrorNodesList first ks r
      | false, [] => earlyErrorNodesList first ks r
      | true, c :: cs' => node i a p s x y ks cs :: match sameNodes ks c.kids with
        | true => earlyErrorNodes first c (earlyErrorNodesList first cs' r)
        | false => earlyErrorNodesList true ks (earlyErrorNodes first c (earlyErrorNodesList first cs' r))
      | false, c :: cs' => match sameNodes ks c.kids with
        | true => earlyErrorNodes first c (earlyErrorNodesList first cs' r)
        | false => earlyErrorNodesList true ks (earlyErrorNodes first c (earlyErrorNodesList first cs' r)) := by
  cases cs <;> (conv => lhs; unfold earlyErrorNodes) <;> simp only [earlyTakes] <;> cases first && exceptAtFirst a <;> rfl

/-- spec 011 FR17: the loop is the definition. -/
@[csimp] theorem earlyErrorNodes_eq : @earlyErrorNodes = @earlyErrorNodesByLoop := by
  funext first n rest
  refine .trans rfl (gather_eq (F := earlyErrorNodes) (fun first n left => ?_) [] [(first, n)]).symm
  have below := all_pushAll (F := earlyErrorNodes) (G := earlyErrorNodesList) rest (fun _ _ => by rw [earlyErrorNodesList]) (fun _ _ _ _ => by rw [earlyErrorNodesList])
    earlyErrorNodes_absent earlyErrorNodes_term
  cases n with
  | absent => exact earlyErrorNodes_absent ..
  | term => exact earlyErrorNodes_term ..
  | node i a p s x y ks cs =>
    rw [earlyErrorNodes_node]
    cases cs with
    | nil => cases earlyTakes first (node i a p s x y ks []) <;> simp only [earlyPush, below]
    | cons c cs =>
      cases earlyTakes first (node i a p s x y ks (c :: cs)) <;> simp only [earlyPush] <;> cases sameNodes ks c.kids <;> simp only [below, all]

end Ecma.ParseNode
