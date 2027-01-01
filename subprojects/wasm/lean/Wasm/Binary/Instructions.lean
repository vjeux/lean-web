import Wasm.Gen.Opcodes

/-!
# Decoding instructions

All instructions but blocks are read by their rows (`Wasm.Gen.Opcodes`). A block has instructions in it, so its reader calls that of instructions again,
with fewer bytes: how many are left is what the recursion goes by. The instructions of a block are read in a loop, and only a block in a
block takes a frame of the stack (spec 016 FR2).
-/

namespace Wasm.Binary

variable {α β : Type}

/-! ## Values up to a byte that says what follows them -/

/-- Values up to one of the bytes `stop`, and then what that byte says. -/
@[inline] def manyThen (r : Reader α) (stop : Byte → Bool) (f : List α → Byte → Reader β) : Reader β := fun a i =>
  match many r stop (a.size - i) [] a i with
  | .ok vs j => Reader.first (f vs) a j
  | .fail why place => .fail why place

theorem reads_manyThen {n : Nat} {r : Reader α} {G : List Byte → α → Prop} {stop : Byte → Bool} {f : List α → Byte → Reader β}
    {H : List α → Byte → List Byte → β → Prop} (hr : Reads n r G) (goes_on : Begins G fun b => !stop b)
    (hf : ∀ vs b, stop b = true → Reads (n - 1) (f vs b) (H vs b)) :
    Reads n (manyThen r stop f) fun bs w => ∃ vs bss b rest, bs = bss.flatten ++ b :: rest ∧ stop b = true ∧ Each G bss vs ∧ H vs b rest w := by
  intro a i hi low w j
  unfold manyThen
  constructor
  · intro h
    split at h
    · next vs m e =>
      obtain ⟨vs, bss, rfl, s, each, inside, stops⟩ := (many_ok hr goes_on _ [] a i m hi low (by omega) _).mp e
      unfold Reader.first at h
      rw [dite_eq_left inside] at h
      obtain ⟨rest, s', g⟩ := (hf _ _ stops a (m + 1) (by omega) (by have := s.le; omega) _ _).mp h
      exact ⟨_, Span.append.mpr ⟨m, s, Span.cons.mpr ⟨inside, rfl, s'⟩⟩, _, bss, _, rest, rfl, stops, each, g⟩
    · cases h
  · rintro ⟨_, all, vs, bss, b, rest, rfl, stops, each, g⟩
    obtain ⟨m, s, behind⟩ := Span.append.mp all
    obtain ⟨inside, rfl, s'⟩ := Span.cons.mp behind
    rw [(many_ok hr goes_on _ [] a i m hi low (by omega) vs).mpr ⟨vs, bss, by simp, s, each, inside, stops⟩]
    simp only [Reader.first]
    rw [dite_eq_left inside]
    exact (hf _ _ stops a (m + 1) (by omega) (by have := s.le; omega) _ _).mpr ⟨rest, s', g⟩

/-! ## Instructions -/

/-- The byte that ends instructions, and the one that ends the first ones of an `if`. -/
def isEnd (b : Byte) : Bool := b == 0x0B
def isElseOrEnd (b : Byte) : Bool := b == 0x05 || b == 0x0B

/-- The bytes that end the instructions of a clause of a legacy `try`, and those that end its first ones: there it can also be the byte of `delegate`. -/
def isClauseEnd (b : Byte) : Bool := b == 0x07 || b == 0x19 || b == 0x0B
def isTryEnd (b : Byte) : Bool := b == 0x18 || isClauseEnd b

/-- All of them. -/
def isStop (b : Byte) : Bool := isElseOrEnd b || isTryEnd b

/-- No instruction begins with one of them. -/
theorem instr_begins : Begins Spec.Binstr fun b => !isStop b := by
  intro bs v g
  cases g <;> exact ⟨_, _, rfl, rfl⟩

theorem instr_begins_no {p : Byte → Bool} (h : ∀ b, p b = true → isStop b = true) : Begins Spec.Binstr fun b => !p b := fun bs v g => by
  obtain ⟨b, rest, e, no⟩ := instr_begins bs v g
  refine ⟨b, rest, e, ?_⟩
  have no : (!isStop b) = true := no
  show (!p b) = true
  cases yes : p b with
  | false => rfl
  | true => rw [h b yes] at no; exact no

theorem else_stops (b : Byte) (h : isElseOrEnd b = true) : isStop b = true := by unfold isStop; rw [h]; rfl
theorem end_stops (b : Byte) (h : isEnd b = true) : isStop b = true := else_stops b (by unfold isElseOrEnd; rw [show (b == 0x0B) = true from h, Bool.or_true])
theorem try_stops (b : Byte) (h : isTryEnd b = true) : isStop b = true := by unfold isStop; rw [h, Bool.or_true]
theorem clause_stops (b : Byte) (h : isClauseEnd b = true) : isStop b = true := try_stops b (by unfold isTryEnd; rw [h, Bool.or_true])

/-- Instructions and the byte that ends them. -/
def body (r : Reader Instr) : Reader (List Instr) := manyThen r isEnd fun ins _ => .pure ins

/-- The bytes of a body. -/
def Body (bs : List Byte) (ins : List Instr) : Prop := ∃ bss, bs = bss.flatten ++ [0x0B] ∧ Each Spec.Binstr bss ins

theorem reads_body {n : Nat} {r : Reader Instr} (hr : Reads n r Spec.Binstr) : Reads n (body r) Body :=
  (reads_manyThen hr (instr_begins_no end_stops) fun _ _ _ => .pure _).congr fun bs ins => by
    constructor
    · rintro ⟨vs, bss, b, rest, rfl, stops, each, rfl, rfl⟩
      obtain rfl : b = 0x0B := by simpa [isEnd] using stops
      exact ⟨bss, rfl, each⟩
    · rintro ⟨bss, rfl, each⟩
      exact ⟨ins, bss, 0x0B, [], rfl, rfl, each, rfl, rfl⟩

/-- The two sides of an `if`, of which the second one can be missing. -/
def branches (r : Reader Instr) : Reader (List Instr × List Instr) :=
  manyThen r isElseOrEnd fun ins b => if b == 0x05 then .map (fun others => (ins, others)) (body r) else .pure (ins, [])

theorem reads_branches {n : Nat} {r : Reader Instr} (hr : Reads n r Spec.Binstr) :
    Reads n (branches r) fun bs p =>
      (∃ bss, bs = bss.flatten ++ [0x0B] ∧ Each Spec.Binstr bss p.1 ∧ p.2 = []) ∨
        ∃ bss rest, bs = bss.flatten ++ 0x05 :: rest ∧ Each Spec.Binstr bss p.1 ∧ Body rest p.2 := by
  refine (reads_manyThen (H := fun ins b rest p => if b == 0x05 then ∃ others, Body rest others ∧ p = (ins, others) else rest = [] ∧ p = (ins, [])) hr
    (instr_begins_no else_stops) fun ins b _ => ?_).congr fun bs p => ?_
  · by_cases h : (b == 0x05) = true
    · simp only [h, ite_true]; exact (reads_body (hr.mono (Nat.sub_le n 1))).map _
    · simp only [h, Bool.false_eq_true, ite_false]; exact .pure _
  · obtain ⟨ins, others⟩ := p
    constructor
    · rintro ⟨vs, bss, b, rest, rfl, stops, each, g⟩
      by_cases h : (b == 0x05) = true
      · obtain rfl : b = 0x05 := by simpa using h
        obtain ⟨others, g, e⟩ := (by simpa only [ite_true, beq_self_eq_true] using g : ∃ others', Body rest others' ∧ (ins, others) = (vs, others'))
        cases e
        exact .inr ⟨bss, rest, rfl, each, g⟩
      · obtain rfl : b = 0x0B := by simp_all [isElseOrEnd]
        obtain ⟨rfl, e⟩ := (show rest = [] ∧ (ins, others) = (vs, []) from g)
        cases e
        exact .inl ⟨bss, rfl, each, rfl⟩
    · rintro (⟨bss, rfl, each, rfl⟩ | ⟨bss, rest, rfl, each, g⟩)
      · exact ⟨ins, bss, 0x0B, [], rfl, rfl, each, rfl, rfl⟩
      · exact ⟨ins, bss, 0x05, rest, rfl, rfl, each, others, g, rfl⟩

/-! ### The clauses of a legacy `try` -/

/-- What stands behind the first instructions of a legacy `try`, unless it is `delegate`: the clauses and the byte that ends them. -/
inductive Clauses : List Byte → List Clause → Prop where
  | done : Clauses [0x0B] []
  | all {bss : List (List Byte)} {ins : List Instr} : Each Spec.Binstr bss ins → Clauses (0x19 :: (bss.flatten ++ [0x0B])) [.CATCH_ALL ins]
  | one {bs rest : List Byte} {bss : List (List Byte)} {x : TagIdx} {ins : List Instr} {cs : List Clause} :
      Spec.Btagidx bs x → Each Spec.Binstr bss ins → Clauses rest cs → Clauses (0x07 :: (bs ++ (bss.flatten ++ rest))) (.CATCH x ins :: cs)

theorem Clauses.begins {bs : List Byte} {cs : List Clause} (h : Clauses bs cs) : ∃ b rest, bs = b :: rest ∧ isClauseEnd b = true := by
  cases h <;> exact ⟨_, _, rfl, rfl⟩

/-- The clauses, by the byte that begins the first one. `k` is how many there can be at most, and `before` has those that are read, the last one first. -/
def clausesUpTo (r : Reader Instr) : (k : Nat) → (before : List Clause) → Byte → Reader (List Clause)
  | k, before, b =>
    if b == 0x0B then .pure before.reverse
    else if b == 0x19 then .map (fun ins => (.CATCH_ALL ins :: before).reverse) (body r)
    else match k with
      | 0 => .refuse .unexpectedEnd
      | k + 1 => .bind Btagidx.read fun x => manyThen r isClauseEnd fun ins b => clausesUpTo r k (.CATCH x ins :: before) b

theorem reads_clausesUpTo {r : Reader Instr} : ∀ (k n : Nat) (before : List Clause) (b : Byte), n ≤ k → isClauseEnd b = true → Reads n r Spec.Binstr →
    Reads n (clausesUpTo r k before b) fun bs cs => ∃ cs', cs = before.reverse ++ cs' ∧ Clauses (b :: bs) cs' := by
  intro k
  induction k with
  | zero =>
    intro n before b few stops hr
    have : b = 0x07 ∨ b = 0x19 ∨ b = 0x0B := by simpa [isClauseEnd, or_assoc] using stops
    unfold clausesUpTo
    rcases this with rfl | rfl | rfl
    · intro a i hi low v j
      refine ⟨nofun, ?_⟩
      rintro ⟨bs, s, _, _, g⟩
      have := s.le_size hi
      have := s.2
      cases g with
      | one _ _ rest =>
        obtain ⟨_, _, rfl, _⟩ := rest.begins
        simp only [List.length_append, List.length_cons] at *
        omega
    · refine ((reads_body hr).map _).congr fun bs cs => ⟨?_, ?_⟩
      · rintro ⟨ins, ⟨bss, rfl, each⟩, rfl⟩; exact ⟨[.CATCH_ALL ins], by simp, .all each⟩
      · rintro ⟨_, rfl, g⟩
        cases g with
        | all each => exact ⟨_, ⟨_, rfl, each⟩, by simp⟩
    · refine (Reads.pure _).congr fun bs cs => ⟨?_, ?_⟩
      · rintro ⟨rfl, rfl⟩; exact ⟨[], by simp, .done⟩
      · rintro ⟨_, rfl, g⟩
        cases g with
        | done => exact ⟨rfl, by simp⟩
  | succ k ih =>
    intro n before b few stops hr
    have : b = 0x07 ∨ b = 0x19 ∨ b = 0x0B := by simpa [isClauseEnd, or_assoc] using stops
    unfold clausesUpTo
    rcases this with rfl | rfl | rfl
    · refine ((Btagidx.reads n).bind fun x => reads_manyThen hr (instr_begins_no clause_stops) fun ins b stops =>
        ih (n - 1) (.CATCH x ins :: before) b (by omega) stops (hr.mono (Nat.sub_le n 1))).congr fun bs cs => ⟨?_, ?_⟩
      · rintro ⟨x, bs_1, _, rfl, g, ins, bss, b, rest, rfl, _, each, cs', rfl, more⟩
        exact ⟨.CATCH x ins :: cs', by simp, .one g each more⟩
      · rintro ⟨_, rfl, g⟩
        cases g with
        | one g each more =>
          obtain ⟨b, rest, rfl, stops⟩ := more.begins
          exact ⟨_, _, _, rfl, g, _, _, b, rest, rfl, stops, each, _, by simp, more⟩
    · refine ((reads_body hr).map _).congr fun bs cs => ⟨?_, ?_⟩
      · rintro ⟨ins, ⟨bss, rfl, each⟩, rfl⟩; exact ⟨[.CATCH_ALL ins], by simp, .all each⟩
      · rintro ⟨_, rfl, g⟩
        cases g with
        | all each => exact ⟨_, ⟨_, rfl, each⟩, by simp⟩
    · refine (Reads.pure _).congr fun bs cs => ⟨?_, ?_⟩
      · rintro ⟨rfl, rfl⟩; exact ⟨[], by simp, .done⟩
      · rintro ⟨_, rfl, g⟩
        cases g with
        | done => exact ⟨rfl, by simp⟩

/-- The clauses that name a tag, as the source has them: in four lists of one length. -/
structure Tagged (xs : List TagIdx) (inss : List (List Instr)) (bs_2s : List (List Byte)) (bs_3ss : List (List (List Byte))) : Prop where
  tags : inss.length = xs.length
  indices : inss.length = bs_2s.length
  bodies : inss.length = bs_3ss.length
  index : ∀ x bs_2, (x, bs_2) ∈ List.zip xs bs_2s → Spec.Btagidx bs_2 x
  same : ∀ ins bs_3s, (ins, bs_3s) ∈ List.zip inss bs_3ss → ins.length = bs_3s.length
  each : ∀ ins bs_3s, (ins, bs_3s) ∈ List.zip inss bs_3ss → ∀ in_ bs_3, (in_, bs_3) ∈ List.zip ins bs_3s → Spec.Binstr bs_3 in_

/-- Their bytes, and what they are. -/
abbrev taggedBytes (bs_2s : List (List Byte)) (bs_3ss : List (List (List Byte))) : List Byte :=
  ((List.zip bs_2s bs_3ss).map fun (bs_2, bs_3s) => [0x07] ++ bs_2 ++ bs_3s.flatten).flatten
abbrev taggedClauses (inss : List (List Instr)) (xs : List TagIdx) : List Clause := (List.zip inss xs).map fun (ins, x) => Clause.CATCH x ins

theorem clauses_of {tail : List Byte} {last : List Clause} (h : Clauses tail last) {xs : List TagIdx} {inss : List (List Instr)} {bs_2s : List (List Byte)}
    {bs_3ss : List (List (List Byte))} (t : Tagged xs inss bs_2s bs_3ss) : Clauses (taggedBytes bs_2s bs_3ss ++ tail) (taggedClauses inss xs ++ last) := by
  induction inss generalizing xs bs_2s bs_3ss with
  | nil =>
    obtain ⟨s_1, s_2, s_3, _, _, _⟩ := t
    obtain rfl := List.length_eq_zero_iff.mp s_2.symm
    simpa [taggedBytes, taggedClauses] using h
  | cons ins inss ih =>
    obtain ⟨s_1, s_2, s_3, index, same, each⟩ := t
    cases xs with
    | nil => simp at s_1
    | cons x xs => cases bs_2s with
      | nil => simp at s_2
      | cons bs_2 bs_2s => cases bs_3ss with
        | nil => simp at s_3
        | cons bs_3s bs_3ss =>
          have := ih (xs := xs) (bs_2s := bs_2s) (bs_3ss := bs_3ss) ⟨by simpa using s_1, by simpa using s_2, by simpa using s_3,
            fun x b m => index x b (by simp [m]), fun i b m => same i b (by simp [m]), fun i b m => each i b (by simp [m])⟩
          simpa [taggedBytes, taggedClauses] using Clauses.one (index x bs_2 (by simp)) ⟨same ins bs_3s (by simp), each ins bs_3s (by simp)⟩ this

/-- What stands behind the clauses that name a tag. -/
inductive Last : List Byte → List Clause → Prop where
  | done : Last [0x0B] []
  | all {bss : List (List Byte)} {ins : List Instr} : ins.length = bss.length → (∀ in_ bs, (in_, bs) ∈ List.zip ins bss → Spec.Binstr bs in_) →
      Last (0x19 :: (bss.flatten ++ [0x0B])) [.CATCH_ALL ins]

theorem Clauses.lists {bs : List Byte} {cs : List Clause} (h : Clauses bs cs) :
    ∃ xs inss bs_2s bs_3ss tail last, Tagged xs inss bs_2s bs_3ss ∧ Last tail last ∧ bs = taggedBytes bs_2s bs_3ss ++ tail ∧ cs = taggedClauses inss xs ++ last := by
  have none_ : Tagged [] [] [] [] := ⟨rfl, rfl, rfl, by simp, by simp, by simp⟩
  induction h with
  | done => exact ⟨[], [], [], [], _, _, none_, .done, by simp, by simp⟩
  | all each => exact ⟨[], [], [], [], _, _, none_, .all each.1 each.2, by simp, by simp⟩
  | @one bs rest bss x ins cs g each _ ih =>
    obtain ⟨xs, inss, bs_2s, bs_3ss, tail, last, t, l, rfl, rfl⟩ := ih
    refine ⟨x :: xs, ins :: inss, bs :: bs_2s, bss :: bs_3ss, tail, last, ⟨by simp [t.tags], by simp [t.indices], by simp [t.bodies], ?_, ?_, ?_⟩, l, by simp [taggedBytes], by simp [taggedClauses]⟩
    · intro y b m
      rw [List.zip_cons_cons, List.mem_cons] at m
      rcases m with m | m
      · cases m; exact g
      · exact t.index y b m
    · intro i b m
      rw [List.zip_cons_cons, List.mem_cons] at m
      rcases m with m | m
      · cases m; exact each.1
      · exact t.same i b m
    · intro i b m
      rw [List.zip_cons_cons, List.mem_cons] at m
      rcases m with m | m
      · cases m; exact each.2
      · exact t.each i b m

/-- What stands behind the type of a legacy `try`: its instructions, and then its clauses or the label that it delegates to. -/
def Tries (bs : List Byte) (f : BlockType → Instr) : Prop :=
  (∃ ins bss rest cs, bs = bss.flatten ++ rest ∧ Each Spec.Binstr bss ins ∧ Clauses rest cs ∧ f = fun bt => .TRY bt ins cs) ∨
    ∃ ins bss rest l, bs = bss.flatten ++ 0x18 :: rest ∧ Each Spec.Binstr bss ins ∧ Spec.Blabelidx rest l ∧ f = fun bt => .TRY_DELEGATE bt ins l

def triesUpTo (r : Reader Instr) (k : Nat) : Reader (BlockType → Instr) :=
  manyThen r isTryEnd fun ins b =>
    if b == 0x18 then .map (fun l bt => .TRY_DELEGATE bt ins l) Blabelidx.read else .map (fun cs bt => .TRY bt ins cs) (clausesUpTo r k [] b)

theorem reads_triesUpTo {n k : Nat} {r : Reader Instr} (hr : Reads n r Spec.Binstr) (few : n ≤ k) : Reads n (triesUpTo r k) Tries := by
  refine (reads_manyThen (H := fun ins b rest f => if b == 0x18 then ∃ l, Spec.Blabelidx rest l ∧ f = fun bt => .TRY_DELEGATE bt ins l
      else ∃ cs, Clauses (b :: rest) cs ∧ f = fun bt => .TRY bt ins cs) hr (instr_begins_no try_stops) fun ins b stops => ?_).congr fun bs f => ?_
  · by_cases h : (b == 0x18) = true
    · simp only [h, ite_true]; exact (Blabelidx.reads _).map _
    · simp only [h, Bool.false_eq_true, ite_false]
      have stops : isClauseEnd b = true := by unfold isTryEnd at stops; simpa [h] using stops
      refine ((reads_clausesUpTo k (n - 1) [] b (by omega) stops (hr.mono (Nat.sub_le n 1))).map _).congr fun bs f => ⟨?_, ?_⟩
      · rintro ⟨_, ⟨cs, rfl, g⟩, rfl⟩; exact ⟨_, g, rfl⟩
      · rintro ⟨cs, g, rfl⟩; exact ⟨_, ⟨cs, rfl, g⟩, rfl⟩
  · constructor
    · rintro ⟨ins, bss, b, rest, rfl, _, each, g⟩
      by_cases h : (b == 0x18) = true
      · obtain rfl : b = 0x18 := by simpa using h
        obtain ⟨l, g', rfl⟩ := (by simpa only [ite_true, beq_self_eq_true] using g : ∃ l, Spec.Blabelidx rest l ∧ f = fun bt => .TRY_DELEGATE bt ins l)
        exact .inr ⟨ins, bss, rest, l, rfl, each, g', rfl⟩
      · obtain ⟨cs, g', rfl⟩ := (by simpa only [h, Bool.false_eq_true, ite_false] using g : ∃ cs, Clauses (b :: rest) cs ∧ f = fun bt => .TRY bt ins cs)
        exact .inl ⟨ins, bss, _, cs, rfl, each, g', rfl⟩
    · rintro (⟨ins, bss, _, cs, rfl, each, g, rfl⟩ | ⟨ins, bss, rest, l, rfl, each, g, rfl⟩)
      · obtain ⟨b, rest, rfl, stops⟩ := g.begins
        have h : ¬(b == 0x18) = true := by
          intro h
          obtain rfl : b = 0x18 := by simpa using h
          revert stops; decide
        refine ⟨ins, bss, b, rest, rfl, by unfold isTryEnd; rw [stops, Bool.or_true], each, ?_⟩
        simp only [h, Bool.false_eq_true, ite_false]
        exact ⟨cs, g, rfl⟩
      · exact ⟨ins, bss, 0x18, rest, rfl, rfl, each, l, g, rfl⟩

/-- There are no more clauses than bytes. -/
def tries (r : Reader Instr) : Reader (BlockType → Instr) := fun a i => triesUpTo r (a.size - i) a i

theorem reads_tries {n : Nat} {r : Reader Instr} (hr : Reads n r Spec.Binstr) : Reads n (tries r) Tries := fun a i hi low v j =>
  reads_triesUpTo (hr.mono (by omega)) (Nat.le_refl (a.size - i)) a i hi (by omega) v j

/-- What stands behind the first byte of a block, where `r` reads the instructions in it. -/
def block (r : Reader Instr) (b : Byte) : Reader Instr :=
  if b == 0x02 then .map2 .BLOCK Bblocktype.read (body r)
  else if b == 0x03 then .map2 .LOOP Bblocktype.read (body r)
  else if b == 0x04 then .map2 (fun bt p => .IF_ELSE bt p.1 p.2) Bblocktype.read (branches r)
  else if b == 0x06 then .map2 (fun bt f => f bt) Bblocktype.read (tries r)
  else .map3 .TRY_TABLE Bblocktype.read (Blist Bcatch).read (body r)

/-- What is wrong with a byte that begins no instruction. -/
def noOpcode (b : Byte) : Malformed := if isElseOrEnd b then .endExpected else .illegalOpcode b none

/-- How each first byte goes on, made once: the rows are searched for none of a module's instructions. -/
def operandsOf : Array (Reader Instr) := .ofFn fun b : Fin 256 =>
  match opcodes.find? (·.first == UInt8.ofNat b) with
  | some row => row.rest.read
  | none => fun _ i => .fail (noOpcode (UInt8.ofNat b)) (i - 1)

/-- What stands behind the first byte of another instruction. -/
def operands (b : Byte) : Reader Instr := operandsOf[b.toNat]'(by simpa [operandsOf] using b.toNat_lt)

theorem operands_eq (b : Byte) : operands b = match opcodes.find? (·.first == b) with
    | some row => row.rest.read
    | none => fun _ i => .fail (noOpcode b) (i - 1) := by
  simp only [operands, operandsOf, Array.getElem_ofFn, UInt8.ofNat_toNat]

/-- An instruction, where at most `n` bytes are left. -/
def instr : (n : Nat) → Reader Instr
  | 0 => .refuse .unexpectedEnd
  | n + 1 => .first fun b => if isBlock b then block (instr n) b else operands b

theorem reads_block {n : Nat} {r : Reader Instr} (hr : Reads n r Spec.Binstr) {b : Byte} (h : isBlock b = true) :
    Reads n (block r b) fun bs v => Spec.Binstr (b :: bs) v := by
  have : b = 0x02 ∨ b = 0x03 ∨ b = 0x04 ∨ b = 0x06 ∨ b = 0x1F := by simpa [isBlock, or_assoc] using h
  rcases this with rfl | rfl | rfl | rfl | rfl
  · refine ((Bblocktype.reads n).map2 (reads_body hr) _).congr fun bs v => ⟨?_, fun g => ?_⟩
    · rintro ⟨bt, ins, bs_1, _, rfl, g, ⟨bss, rfl, same, each⟩, rfl⟩
      simpa using Spec.Binstr.BLOCK g same each
    · cases g with
      | BLOCK g same each => exact ⟨_, _, _, _, by simp, g, ⟨_, rfl, same, each⟩, rfl⟩
  · refine ((Bblocktype.reads n).map2 (reads_body hr) _).congr fun bs v => ⟨?_, fun g => ?_⟩
    · rintro ⟨bt, ins, bs_1, _, rfl, g, ⟨bss, rfl, same, each⟩, rfl⟩
      simpa using Spec.Binstr.LOOP g same each
    · cases g with
      | LOOP g same each => exact ⟨_, _, _, _, by simp, g, ⟨_, rfl, same, each⟩, rfl⟩
  · refine ((Bblocktype.reads n).map2 (reads_branches hr) _).congr fun bs v => ⟨?_, fun g => ?_⟩
    · rintro ⟨bt, ⟨ins, others⟩, bs_1, _, rfl, g, ⟨bss, rfl, ⟨same, each⟩, rfl⟩ | ⟨bss, _, rfl, ⟨same, each⟩, ⟨bss_2, rfl, same_2, each_2⟩⟩, rfl⟩
      · simpa using Spec.Binstr.IF_ELSE g same each
      · simpa using Spec.Binstr.IF_ELSE_2 g same each same_2 each_2
    · cases g with
      | IF_ELSE g same each => exact ⟨_, (_, []), _, _, by simp, g, .inl ⟨_, rfl, ⟨same, each⟩, rfl⟩, rfl⟩
      | IF_ELSE_2 g same each same_2 each_2 => exact ⟨_, (_, _), _, _, by simp, g, .inr ⟨_, _, rfl, ⟨same, each⟩, _, rfl, same_2, each_2⟩, rfl⟩
  · refine ((Bblocktype.reads n).map2 (reads_tries hr) _).congr fun bs v => ⟨?_, fun g => ?_⟩
    · rintro ⟨bt, _, bs_1, _, rfl, g, ⟨ins, bss, _, cs, rfl, ⟨same, each⟩, clauses, rfl⟩ | ⟨ins, bss, _, l, rfl, ⟨same, each⟩, g_2, rfl⟩, rfl⟩
      · obtain ⟨xs, inss, bs_2s, bs_3ss, tail, last, t, l, rfl, rfl⟩ := clauses.lists
        cases l with
        | done => simpa [taggedBytes, taggedClauses] using Spec.Binstr.TRY_CATCH g same each t.tags t.indices t.bodies t.index t.same t.each
        | all same_3 each_3 =>
          simpa [taggedBytes, taggedClauses] using Spec.Binstr.TRY_CATCH_CATCH_ALL g same each t.tags t.indices t.bodies t.index t.same t.each same_3 each_3
      · simpa using Spec.Binstr.TRY_DELEGATE g same each g_2
    · cases g with
      | TRY_CATCH g same each s_1 s_2 s_3 index same_2 each_2 =>
        exact ⟨_, _, _, _, by simp [taggedBytes], g, .inl ⟨_, _, _, _, rfl, ⟨same, each⟩, clauses_of .done ⟨s_1, s_2, s_3, index, same_2, each_2⟩, rfl⟩,
          by simp [taggedClauses]⟩
      | TRY_CATCH_CATCH_ALL g same each s_1 s_2 s_3 index same_2 each_2 same_3 each_3 =>
        exact ⟨_, _, _, _, by simp [taggedBytes], g, .inl ⟨_, _, _, _, rfl, ⟨same, each⟩, clauses_of (.all ⟨same_3, each_3⟩) ⟨s_1, s_2, s_3, index, same_2, each_2⟩, rfl⟩, rfl⟩
      | TRY_DELEGATE g same each g_2 => exact ⟨_, _, _, _, by simp, g, .inr ⟨_, _, _, _, rfl, ⟨same, each⟩, g_2, rfl⟩, rfl⟩
  · refine ((Bblocktype.reads n).map3 ((Blist Bcatch).reads n) (reads_body hr) _).congr fun bs v => ⟨?_, fun g => ?_⟩
    · rintro ⟨bt, cs, ins, bs_1, bs_2, _, rfl, g_1, g_2, ⟨bss, rfl, same, each⟩, rfl⟩
      simpa using Spec.Binstr.TRY_TABLE g_1 g_2 same each
    · cases g with
      | TRY_TABLE g_1 g_2 same each => exact ⟨_, _, _, _, _, _, by simp, g_1, g_2, ⟨_, rfl, same, each⟩, rfl⟩

theorem reads_operands (n : Nat) {b : Byte} (h : isBlock b = false) : Reads n (operands b) fun bs v => Spec.Binstr (b :: bs) v := by
  rw [operands_eq]
  split
  · next row found =>
    have e : row.first = b := by simpa using List.find?_some found
    refine (row.rest.reads n).congr fun bs v => ⟨fun g => e ▸ row.sound bs v g, fun g => ?_⟩
    obtain ⟨row', found', g⟩ := complete_opcodes g h
    cases found.symm.trans found'
    exact g
  · next none_ =>
    intro a i _ _ v j
    refine ⟨nofun, ?_⟩
    rintro ⟨bs, _, g⟩
    obtain ⟨row, found, _⟩ := complete_opcodes g h
    cases none_.symm.trans found

/-- spec 016 FR2: the reader of instructions accepts exactly what the grammar derives. -/
theorem reads_instr : ∀ n, Reads n (instr n) Spec.Binstr
  | 0 => by
    intro a i hi low v j
    refine ⟨nofun, ?_⟩
    rintro ⟨bs, s, g⟩
    obtain ⟨b, rest, rfl, _⟩ := instr_begins bs v g
    obtain ⟨inside, _⟩ := Span.cons.mp s
    omega
  | n + 1 => by
    refine (Reads.first (G := fun b bs v => Spec.Binstr (b :: bs) v) fun b => ?_).congr fun bs v => ⟨?_, fun g => ?_⟩
    · by_cases h : isBlock b = true
      · rw [ite_eq_left h]; exact reads_block (reads_instr n) h
      · rw [ite_eq_right h]; exact reads_operands n (by simpa using h)
    · rintro ⟨b, rest, rfl, g⟩; exact g
    · obtain ⟨b, rest, rfl, _⟩ := instr_begins bs v g
      exact ⟨b, rest, rfl, g⟩

/-- An expression: as many bytes as are left are enough for its blocks. -/
def expr : Reader Expr := fun a i => body (instr (a.size - i)) a i

/-- `Bexpr` -/
def Bexpr : Reading Expr :=
  ⟨expr, Spec.Bexpr, fun _ a i hi _ v j => (reads_body (reads_instr (a.size - i)) a i hi (by omega) v j).trans
    ⟨by rintro ⟨_, s, bss, rfl, same, each⟩; exact ⟨_, s, .mk same each⟩, by rintro ⟨_, s, ⟨same, each⟩⟩; exact ⟨_, s, _, rfl, same, each⟩⟩⟩

end Wasm.Binary
