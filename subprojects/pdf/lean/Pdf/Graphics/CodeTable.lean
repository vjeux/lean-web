/-!
# Codes in their order (ISO 32000-2, 9.7.5.2)

A predefined CMap has up to 18,000 runs of codes, and the list of a collection with its characters in Unicode has as many. Each is a text of
letters here: numbers in the base 26, each of which has a capital letter as its last digit. It says of every run how far behind the one before
it begins. So what is read of it is in order, whatever stands there, and can be looked up by halves.
-/

namespace Pdf

/-- Codes in a row whose values go up with them. -/
structure CodeRun where
  low : Nat
  count : Nat
  /-- The value of the first one. -/
  first : Nat
deriving Repr, DecidableEq, Inhabited

namespace CodeRun

def has (run : CodeRun) (code : Nat) : Bool := run.low ≤ code && code < run.low + run.count

def valueOf (run : CodeRun) (code : Nat) : Nat := run.first + (code - run.low)

end CodeRun

/-- Runs with the values of their codes. -/
structure CodeTable where
  runs : Array CodeRun := #[]
deriving Repr, Inhabited

namespace CodeTable

/-- The numbers of a text: small letters, and a capital one as the last digit of each. -/
def numbers (text : String) : List Nat :=
  (text.toList.foldl (init := ((0 : Nat), (#[] : Array Nat))) fun (number, done) c =>
    if c.isLower then (26 * number + (c.toNat - 'a'.toNat), done) else (0, done.push (26 * number + (c.toNat - 'A'.toNat)))).2.toList

/-- Runs of three numbers each: how far behind the last code of the one before it a run begins, how many codes it has, and the value of the
first one. -/
def runsOf : List Nat → (stop : Nat) → (done : Array CodeRun) → Array CodeRun
  | gap :: count :: first :: rest, stop, done => runsOf rest (stop + gap + count) (done.push ⟨stop + gap, count, first⟩)
  | _, _, done => done

def read (text : String) : CodeTable := ⟨runsOf (numbers text) 0 #[]⟩

/-- The first run from `low` on, and before `high`, that ends behind a code, or else `high`. -/
def search (table : CodeTable) (code low high : Nat) : Nat :=
  if low < high then
    let middle := (low + high) / 2
    let run := table.runs[middle]?.getD default
    if code < run.low + run.count then search table code low middle else search table code (middle + 1) high
  else low
termination_by high - low

/-- The value of a code. -/
def find? (table : CodeTable) (code : Nat) : Option Nat :=
  (table.runs[table.search code 0 table.runs.size]?).bind fun run => if run.has code then some (run.valueOf code) else none

/-! ## What is found -/

/-- Every run begins behind all codes of those before it. -/
def IsOrdered (table : CodeTable) : Prop :=
  ∀ (i j : Nat) (_ : i < j) (_ : j < table.runs.size), table.runs[i].low + table.runs[i].count ≤ table.runs[j].low

private theorem runsOf_isOrdered : ∀ (numbers : List Nat) (stop : Nat) (done : Array CodeRun), (⟨done⟩ : CodeTable).IsOrdered →
    (∀ (i : Nat) (_ : i < done.size), done[i].low + done[i].count ≤ stop) → (⟨runsOf numbers stop done⟩ : CodeTable).IsOrdered
  | gap :: count :: first :: rest, stop, done, ordered, before => by
    rw [runsOf]
    apply runsOf_isOrdered
    · intro i j less within
      simp only [Array.size_push] at within
      simp only [Array.getElem_push]
      by_cases last : j < done.size
      · have : i < done.size := by omega
        simpa [last, this] using ordered i j less last
      · have : i < done.size := by omega
        have := before i this
        simp [last, show i < done.size by omega]
        omega
    · intro i within
      simp only [Array.size_push] at within
      simp only [Array.getElem_push]
      by_cases last : i < done.size
      · have := before i last
        simp [last]
        omega
      · simp [last]
  | [], _, _, ordered, _ => by rw [runsOf]; exact ordered; all_goals simp
  | [_], _, _, ordered, _ => by rw [runsOf]; exact ordered; all_goals simp
  | [_, _], _, _, ordered, _ => by rw [runsOf]; exact ordered; all_goals simp

/-- spec 070 FR10: whatever a text says, what is read of it is in order. -/
theorem read_isOrdered (text : String) : (read text).IsOrdered :=
  runsOf_isOrdered _ _ _ (fun _ _ _ within => absurd within (by simp)) (fun _ within => absurd within (by simp))

private theorem search_splits {table : CodeTable} (ordered : table.IsOrdered) (code low high : Nat) (within : high ≤ table.runs.size)
    (inOrder : low ≤ high)
    (before : ∀ (i : Nat) (_ : i < table.runs.size), i < low → table.runs[i].low + table.runs[i].count ≤ code)
    (behind : ∀ (i : Nat) (_ : i < table.runs.size), high ≤ i → code < table.runs[i].low + table.runs[i].count) :
    ∀ (i : Nat) (_ : i < table.runs.size), (i < table.search code low high → table.runs[i].low + table.runs[i].count ≤ code)
      ∧ (table.search code low high ≤ i → code < table.runs[i].low + table.runs[i].count) := by
  rw [search]
  by_cases some : low < high
  · simp only [some, ↓reduceIte]
    have there : (low + high) / 2 < table.runs.size := by omega
    simp only [Array.getElem?_eq_getElem there, Option.getD_some]
    split
    · rename_i isBehind
      refine search_splits ordered code low ((low + high) / 2) (by omega) (by omega) before fun i hi from' => ?_
      rcases Nat.eq_or_lt_of_le from' with same | less
      · subst same; exact isBehind
      · have := ordered _ i less hi
        omega
    · rename_i isBefore
      refine search_splits ordered code ((low + high) / 2 + 1) high within (by omega) (fun i hi to' => ?_) behind
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ to') with same | less
      · subst same; omega
      · have := ordered i _ less there
        omega
  · simp only [some, ↓reduceIte]
    exact fun i hi => ⟨before i hi, fun from' => behind i hi (by omega)⟩
termination_by high - low

/-- spec 070 FR10: the search by halves finds just what the runs say: the value of a code in the run that has it. -/
theorem find_iff {table : CodeTable} (ordered : table.IsOrdered) (code value : Nat) :
    table.find? code = some value ↔ ∃ run ∈ table.runs, run.has code = true ∧ run.valueOf code = value := by
  have splits := search_splits ordered code 0 table.runs.size (Nat.le_refl _) (Nat.zero_le _) (by omega) (by omega)
  constructor
  · intro found
    rw [find?, Option.bind_eq_some_iff] at found
    obtain ⟨run, there, own⟩ := found
    by_cases has : run.has code = true
    · simp [has] at own
      exact ⟨run, Array.mem_of_getElem? there, has, own⟩
    · simp [has] at own
  · rintro ⟨run, there, has, own⟩
    obtain ⟨k, hk, same⟩ := Array.mem_iff_getElem.mp there
    have inside := has
    simp only [CodeRun.has, Bool.and_eq_true, decide_eq_true_eq] at inside
    have isFirst : table.search code 0 table.runs.size = k := by
      rcases Nat.lt_trichotomy (table.search code 0 table.runs.size) k with less | equal | greater
      · have one := (splits _ (Nat.lt_trans less hk)).2 (Nat.le_refl _)
        have two := ordered _ k less hk
        rw [same] at two
        omega
      · exact equal
      · have one := (splits k hk).1 greater
        rw [same] at one
        omega
    simp [find?, isFirst, Array.getElem?_eq_getElem hk, same, has, own]

end CodeTable

end Pdf
