import EcmaParse.Engine.Exact

/-!
# Cases for the engine

Small grammars, run in the kernel: left and right recursion, checks, symbols that match nothing, an
ambiguous grammar, and what may come next.
-/

namespace EcmaParse.Engine.Test

/-- Terminal `a` as an input element. -/
def tok (a : Nat) : Tok := ⟨[(a, .leaf 0 0 a)]⟩

/-- An outcome with decidable equality: how a parse of `goal` over the terminals `as` ends, with
the shape of its tree, as brackets around the terminals. -/
inductive Shape where
  | tree (s : List Nat) | incomplete | refused | ambiguous | limit | noGrammar
deriving DecidableEq

/-- The terminals of a tree, with 100 + the alternative before and 99 after each node, and 98 for an
absent symbol. -/
def shape : Raw → List Nat
  | .absent => [98]
  | .leaf _ _ a => [a]
  | .node alt _ kids => (100 + alt) :: shapes kids ++ [99]
where
  shapes : List Raw → List Nat
    | [] => []
    | r :: rs => shape r ++ shapes rs

def parse (C : Option CG) (goal : Nat) (as : List Nat)
    (zw : Nat → Nat → List Kid → Bool := fun _ _ _ => true) : Shape :=
  match C with
  | none => .noGrammar
  | some C => match St.init C [goal] (zw 0) with
    | .ok s => match St.feedAll C zw (as.map tok) s with
      | none => .refused
      | some (.ok s) => match s.result goal with
        | some t => .tree (shape t)
        | none => .incomplete
      | some .ambiguous => .ambiguous
      | some .limit => .limit
    | .ambiguous => .ambiguous
    | .limit => .limit

/-- `E : T | E 1 T` and `T : 2 | 3 E 4`: left recursion, and nesting. -/
def sums : Option CG := CG.build [
  ⟨0, 0, 0, [.n 1]⟩, ⟨0, 1, 0, [.n 0, .t 1, .n 1]⟩, ⟨1, 2, 0, [.t 2]⟩, ⟨1, 3, 0, [.t 3, .n 0, .t 4]⟩] 0

/-- spec 015 FR2: left recursion gives the left-nested tree. -/
example : parse sums 0 [2, 1, 2, 1, 2] = .tree
    [101, 101, 100, 102, 2, 99, 99, 1, 102, 2, 99, 99, 1, 102, 2, 99, 99] := by decide +kernel
/-- spec 015 FR3: input that the grammar does not derive has no tree. -/
example : parse sums 0 [2, 1] = .incomplete ∧ parse sums 0 [2, 2] = .refused ∧
    parse sums 0 [3, 2, 1, 2] = .incomplete := by decide +kernel

/-- `L : 5 L | 5 | 6 L | 6`, right-recursive, as a tail call or not. -/
def list (tail : Nat) : Option CG := CG.build [
  ⟨0, 0, 0, [.t 5, .n 0]⟩, ⟨0, 1, 0, [.t 5, .e .absent]⟩, ⟨0, 2, 0, [.t 6, .n 0]⟩, ⟨0, 3, 0, [.t 6]⟩] tail

/-- spec 015 FR2: a tail call gives the same tree. -/
example : parse (list 1) 0 [5, 6, 5] = .tree [100, 5, 102, 6, 101, 5, 98, 99, 99, 99] ∧
    parse (list 0) 0 [5, 6, 5] = parse (list 1) 0 [5, 6, 5] := by decide +kernel

/-- The number of items kept after `n` elements of the list grammar. -/
def kept (tail n : Nat) : Option Nat :=
  match list tail with
  | none => none
  | some C => match St.init C [0] fun _ _ => true with
    | .ok s => match St.feedAll C (fun _ _ _ => true) (List.replicate n (tok 5)) s with
      | some (.ok s) => some (s.cur.wait.length + s.cur.scan.length + s.cur.done.length)
      | _ => none
    | _ => none

/-- spec 015 FR4 (comments, strings and templates are right-recursive): with tail calls the number
of items does not grow with the length of the input, without them it does. -/
example : kept 1 40 = kept 1 4 ∧ kept 0 40 ≠ kept 0 4 := by decide +kernel

/-- The boundaries before the last one that are there after `n` elements of the list grammar, when `tidy` drops what it can, and what the
parse gives then after one more element. -/
def boundaries (tail n : Nat) : Option (List Nat × Bool) :=
  match list tail with
  | none => none
  | some C => match St.init C [0] fun _ _ => true with
    | .ok s => match St.feedAll C (fun _ _ _ => true) (List.replicate n (tok 5)) s with
      | some (.ok s) =>
        let t := St.tidy { s with next := 0 }
        let more : St → Option (List Nat) := fun s => match St.feedAll C (fun _ _ _ => true) [tok 6] s with
          | some (.ok s) => (s.result 0).map shape
          | _ => none
        some ((List.range n).filter fun j => (t.cols.get? j).isSome, more t == more s && (more s).isSome)
      | _ => none
    | _ => none

/-- spec 015 FR17: with tail calls an item goes back to the start only, and no other boundary is kept, whatever the length of the input. Without
them something waits at each one, and all are kept. The parse goes on as if nothing had been dropped. -/
example : boundaries 1 4 = some ([0], true) ∧ boundaries 1 40 = some ([0], true) ∧ boundaries 0 6 = some ([0, 1, 2, 3, 4, 5], true) := by
  decide +kernel

/-- `S : 1 L` with the `L` of `list`: a nonterminal that is not recursive ends with one that is. -/
def before : Option CG := CG.build [
  ⟨0, 0, 0, [.t 5, .n 0]⟩, ⟨0, 1, 0, [.t 5]⟩, ⟨0, 2, 0, [.t 6, .n 0]⟩, ⟨0, 3, 0, [.t 6]⟩, ⟨1, 4, 0, [.t 1, .n 0]⟩] 1

/-- The numbers of items that wait for something, and that read something, after `as`. -/
def items (C : Option CG) (goal : Nat) (as : List Nat) : Option (Nat × Nat) :=
  match C with
  | none => none
  | some C => match St.init C [goal] fun _ _ => true with
    | .ok s => match St.feedAll C (fun _ _ _ => true) (as.map tok) s with
      | some (.ok s) => some (s.cur.wait.length, s.cur.scan.length)
      | _ => none
    | _ => none

/-- spec 015 FR17: where a list may begin, only the production that asked for it is an item, and all of the list's are in `Col.mask`: `S : 1 L` is
no tail call. In the list `L : 5 L` is one, which takes an item for each production of the `L` that comes next, and no more after more of them. -/
example : items before 1 [1] = some (1, 0) ∧ items before 1 [1, 5] = some (0, 4) ∧ items before 1 [1, 5, 6, 5, 6] = some (0, 4) ∧
    parse before 1 [1, 5, 6] = .tree [104, 1, 100, 5, 103, 6, 99, 99, 99] := by decide +kernel

/-- spec 015 FR3: with two derivations the engine says so, and returns neither.
`S : S S | 7` over `7 7 7`. -/
example : parse (CG.build [⟨0, 0, 0, [.n 0, .n 0]⟩, ⟨0, 1, 0, [.t 7]⟩] 0) 0 [7, 7, 7] = .ambiguous ∧
    parse (CG.build [⟨0, 0, 0, [.n 0, .n 0]⟩, ⟨0, 1, 0, [.t 7]⟩] 0) 0 [7, 7] =
      .tree [100, 101, 7, 99, 101, 7, 99, 99] := by decide +kernel

/-- spec 015 FR1: a check holds or the production is out. `S : [0] 1 | 1 [1] 2`, where check 0
fails and check 1 looks at the last child. -/
example :
    let C := CG.build [⟨0, 0, 0, [.z 0, .t 1]⟩, ⟨0, 1, 0, [.t 1, .z 1, .t 2]⟩] 0
    let zw := fun (_ c : Nat) (kids : List Kid) => c == 1 && kids.length == 1
    parse C 0 [1] zw = .incomplete ∧ parse C 0 [1, 2] zw = .tree [101, 1, 2, 99] := by
  decide +kernel

/-- spec 015 FR3: a production that matches nothing is refused when the grammar is compiled. -/
example : (CG.build [⟨0, 0, 0, [.e .absent]⟩] 0).isNone = true := by decide +kernel

/-- The terminals below 8 that may come next after `as`. -/
def next (C : Option CG) (goal : Nat) (as : List Nat) : List Nat :=
  match C with
  | none => []
  | some C => match St.init C [goal] fun _ _ => true with
    | .ok s => match St.feedAll C (fun _ _ _ => true) (as.map tok) s with
      | some (.ok s) => (List.range 8).filter (s.permits C)
      | _ => []
    | _ => []

/-- spec 015 FR1, FR4: what may come next is known at every point; goal symbols and semicolon
insertion ask for it. -/
example : next sums 0 [] = [2, 3] ∧ next sums 0 [2] = [1] ∧ next sums 0 [3, 2] = [1, 4] := by
  decide +kernel

end EcmaParse.Engine.Test
