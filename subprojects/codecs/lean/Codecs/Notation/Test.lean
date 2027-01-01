import Codecs.Notation.Lenient

/-!
# Tests of the evaluator

Small programs, as a text would write them, with what they leave (spec 068 FR21).
-/

namespace Codecs.Notation.Test

/-! ## Numbers -/

/-- spec 068 FR21: `/` cuts towards zero, `>>` rounds down, and what no text means gives no number. -/
theorem numbers_that_exist :
    quotient (-7) 2 = -3 ∧ quotient 7 0 = nothing ∧ remainder 7 3 = 1 ∧ remainder (-7) 3 = nothing ∧
    shiftRight (-7) 1 = -4 ∧ shiftRight 7 (-1) = nothing ∧ shiftLeft (-3) 2 = -12 ∧ shiftLeft 1 5000 = nothing := by
  decide +kernel

/-- The bit `i` of a number in two's complement. -/
def bit (a : Int) (i : Nat) : Bool := (a >>> i) % 2 = 1

/-- The numbers from -8 to 8. -/
def around : List Int := (List.range 17).map fun (n : Nat) => (n : Int) - 8

/-- spec 068 FR21: `&`, `|` and `^` are those of numbers in two's complement, below zero too. -/
theorem bits_of_signed_numbers :
    ∀ a ∈ around, ∀ b ∈ around, ∀ i ∈ List.range 6,
      bit (andBits a b) i = (bit a i && bit b i) ∧ bit (orBits a b) i = (bit a i || bit b i) ∧
      bit (xorBits a b) i = (bit a i != bit b i) := by
  decide +kernel

/-! ## Arrays -/

/-- spec 068 FR21: an array begins where it is first written, grows to both sides, and has nothing in between. -/
theorem arrays_grow :
    let a := ((Arr.empty.putNumber 2 5).putNumber (-1) 7).putNumber 0 6
    [-2, -1, 0, 1, 2].map a.number = [nothing, 7, 6, nothing, 5] ∧
    (Arr.every 3).number 9 = 3 ∧ ((Arr.every 3).putNumber 1 4).number 0 = 3 ∧ a.length = 4 := by
  decide +kernel

/-! ## Programs -/

/-- A function with no variables but shared ones and `locals`. -/
def routine (name : String) (body : List Stmt) (parameters : List Parameter := []) (locals : List Variable := [])
    (gives : Option Nat := none) (outputs : List String := []) : Routine :=
  { function := { name, «section» := "1", parameters := parameters.map (·.name), body }, parameters, locals, gives, outputs }

/-- The names of our programs: `A` and `B` are numbers, `S` is an array and `M` one of two levels. -/
def program (routines : List Routine) (forgets : Bool := false) : Program :=
  { routines, tables := [], constants := [{ name := "TWO", «section» := "1", value := .num 2 }]
    shared := [⟨"A", 0⟩, ⟨"B", 0⟩, ⟨"S", 1⟩, ⟨"M", 2⟩], forgets }

/-- How a run ends: `A`, `B`, the numbers of `S`, and what stopped it. -/
def ends (routines : List Routine) (isLenient : Bool := false) (input : ByteArray := .empty) (forgets : Bool := false) : Except String (Int × Int × List Int × String) := do
  let l ← (program routines forgets).link
  let l := if isLenient then l.lenient else l
  let s := l.call "f" [] { l.start with input }
  let why := match s.why with
    | .none => ""
    | .nothing f _ => s!"nothing in {f}"
    | .unsupported f => s!"no {f}"
    | .input => "input"
    | .refused f _ => s!"refused in {f}"
    | .limit what => what
  return ((l.number "A" s).getD nothing, (l.number "B" s).getD nothing, (l.array "S" s).allNumbers.2.1.toList, why)

/-- The run of one function with these statements. -/
def run (body : List Stmt) (locals : List Variable := []) (others : List Routine := []) (isLenient : Bool := false) (input : ByteArray := .empty) (forgets : Bool := false) :=
  ends (routine "f" body (locals := locals) :: others) isLenient input forgets

def Expr.is (a b : Expr) : Stmt := .assign a .is b
local infix:20 " ≔ " => Expr.is

def A : Expr := .name "A"
def B : Expr := .name "B"
def i : Expr := .name "i"
def S (at' : Expr) : Expr := .at (.name "S") at'

/-- What two results have in common when they are the same. -/
def gives (a : Except String (Int × Int × List Int × String)) (A B : Int) (S : List Int) (why : String := "") : Bool :=
  match a with
  | .ok own => own == (A, B, S, why)
  | .error _ => false

/-- What a program is refused for. -/
def refused (a : Except String (Int × Int × List Int × String)) (why : String) : Bool := match a with
  | .ok _ => false
  | .error own => own == why

/-- spec 068 FR21: `i++` in an index is done after the index is taken, and what stands to the left of a call is looked up before it. -/
def operands_are_done_in_order : Bool :=
  let other := routine "g" [A ≔ .num 9, .give (some (.num 1))] (gives := some 0)
  gives (run [i ≔ .num 0, S (.after i true) ≔ .num 5, S i ≔ .num 6, A ≔ i] [⟨"i", 0⟩]) 1 nothing [5, 6] &&
  gives (run [A ≔ .num 4, B ≔ .between .minus A (.call "g" [])] (others := [other])) 9 3 []
#guard operands_are_done_in_order

/-- spec 068 FR21: `&&`, `||` and `? :` call only what they need. -/
def what_is_not_needed_is_not_called : Bool :=
  let other := routine "g" [A ≔ .between .plus A (.num 1), .give (some (.num 1))] (gives := some 0)
  let call := Expr.call "g" []
  gives (run [A ≔ .num 0, B ≔ .between .and (.num 0) call, B ≔ .between .or (.num 7) call, B ≔ .choice (.num 1) (.num 5) call,
    B ≔ .between .and (.num 7) call] (others := [other])) 1 1 []
#guard what_is_not_needed_is_not_called

/-- spec 068 FR21: `break` leaves a loop before its last step, and `do` turns once before it asks. -/
def loops_end : Bool :=
  let body := Stmt.block [S i ≔ i, .branch (.between .eq i (.num 2)) .leave .skip]
  gives (run [.forLoop (i ≔ .num 0) (.between .lt i (.num 9)) (.step (.after i true)) body, A ≔ i] [⟨"i", 0⟩]) 2 nothing [0, 1, 2] &&
  gives (run [A ≔ .num 0, .doLoop (.assign A .plus (.num 1)) (.between .lt A (.num 0))]) 1 nothing []
#guard loops_end

/-- spec 068 FR21: an array that a function writes is that of whoever calls it, also when it is one of a larger array. A number is a copy. -/
def references_are_arrays_of_the_caller : Bool :=
  let body := [Expr.at (.name "a") (.num 0) ≔ .name "b", Expr.name "b" ≔ .num 0]
  let other := routine "g" body [{ name := "a", levels := 1, isReference := true }, { name := "b", levels := 0 }]
  gives (run [A ≔ .num 7, .step (.call "g" [.name "S", A]), .step (.call "g" [.at (.name "M") (.num 3), A]),
    B ≔ .at (.at (.name "M") (.num 3)) (.num 0)] (others := [other])) 7 7 [7]
#guard references_are_arrays_of_the_caller

/-- spec 068 FR21: a process leaves its outputs. One that nothing set stays nothing, and one that is merged changes only the places that it has. -/
def processes_leave_their_outputs : Bool :=
  let other := routine "p" [Expr.at (.name "a") (.num 1) ≔ .num 8] (locals := [⟨"a", 1⟩, ⟨"b", 0⟩]) (outputs := ["a", "b"])
  gives (run [S (.num 0) ≔ .num 1, S (.num 1) ≔ .num 2, .invoke "p" [] [⟨some "a", .name "S", true⟩, ⟨some "b", i, false⟩],
    A ≔ .there i, B ≔ .there (S (.num 1))] [⟨"i", 0⟩] [other]) 0 1 [1, 8]
#guard processes_leave_their_outputs

/-- spec 068 FR9, FR21: where a program says so, as H.264's does, a place of an array becomes nothing, by a step, or by an output that is nothing. In the others a run stops at such an output,
and such a step is refused. -/
def places_of_arrays_become_nothing : Bool :=
  let other := routine "p" [] (locals := [⟨"b", 0⟩]) (outputs := ["b"])
  let gets := [S (.num 0) ≔ .num 1, S (.num 1) ≔ .num 2, .invoke "p" [] [⟨some "b", S (.num 0), false⟩], A ≔ .there (S (.num 0)), B ≔ .there (S (.num 1))]
  let step := [S (.num 0) ≔ .num 1, .forget (S (.num 0)), A ≔ .there (S (.num 0))]
  gives (run gets (others := [other]) (forgets := true)) 0 1 [nothing, 2] && gives (run gets (others := [other])) nothing nothing [1, 2] "nothing in f" &&
  gives (run step (forgets := true)) 0 nothing [nothing] && refused (run step) "1 f: one number of an array is forgotten"
#guard places_of_arrays_become_nothing

/-- spec 068 FR16, FR21: the highest bit of a byte comes first, and a run that wants more bits than there are says so. -/
def bits_are_read_from_the_highest : Bool :=
  let body := [.step (.call "advance" [.num 7]), A ≔ .call "read_bit" [], B ≔ .call "read_bit" []]
  let passes (bits : Nat) := run [.step (.call "advance" [.num bits]), A ≔ .num 1] (input := ⟨#[1]⟩)
  gives (run body (input := ⟨#[1, 0x80]⟩)) 1 1 [] && gives (run body (input := ⟨#[1]⟩)) 1 nothing [] "input" &&
  gives (passes 8) 1 nothing [] && gives (passes 9) nothing nothing [] "input" &&
  -- One that reads ahead goes back, but not to before the first one.
  gives (run [B ≔ .call "read_bit" [], .step (.call "advance" [.before .minus (.num 1)]), A ≔ .call "read_bit" []] (input := ⟨#[0x80]⟩)) 1 1 [] &&
  gives (run [.step (.call "advance" [.before .minus (.num 1)]), A ≔ .num 1] (input := ⟨#[1]⟩)) nothing nothing [] "nothing in f"
#guard bits_are_read_from_the_highest

/-! ## What is not there -/

/-- spec 068 FR21: a strict run ends where something is stored that is not there, and a lenient one where it decides something. What is only looked up can
be nothing, and zero times nothing is zero. Every other end has its name too. -/
def a_run_ends_by_name : Bool :=
  let stores := [B ≔ .num 1, A ≔ .between .plus B i, B ≔ .num 2]
  let own := [⟨"i", 0⟩]
  gives (run stores own) nothing 1 [] "nothing in f" &&
  gives (run stores own (isLenient := true)) nothing 2 [] &&
  gives (run [.branch (.between .eq i (.num 0)) (A ≔ .num 1) (A ≔ .num 2)] own (isLenient := true)) nothing nothing [] "nothing in f" &&
  gives (run [S i ≔ .num 1, A ≔ .num 1] own (isLenient := true)) nothing nothing [] "nothing in f" &&
  gives (run [i ≔ B, A ≔ .between .times (.num 0) i] own) 0 nothing [] &&
  gives (run [A ≔ .between .over (.num 1) (.num 0)]) nothing nothing [] "nothing in f" &&
  gives (run [A ≔ .num 1, .forget A, B ≔ .there A]) nothing 0 [] &&
  gives (run [.require (.between .eq (.num 1) (.num 2)), A ≔ .num 1]) nothing nothing [] "refused in f" &&
  gives (run [.step (.call "h" [.num 1]), A ≔ .num 1]) nothing nothing [] "no h" &&
  gives (run [.step (.call "f" [])]) nothing nothing [] "functions that call each other" &&
  gives (run [S (.num (2 ^ 30)) ≔ .num 1]) nothing nothing [] "places of an array" &&
  gives (run [.at (.at (.name "M") (.before .minus (.num (2 ^ 30)))) (.num 0) ≔ .num 1]) nothing nothing [] "places of an array" &&
  gives (run [B ≔ .num 5, .step (.call "limit" [.num 5, B]), .step (.call "limit" [.num 6, B]), A ≔ .num 1]) nothing 5 [] "B"
#guard a_run_ends_by_name

/-! ## Names that do not fit -/

/-- spec 068 FR21: a program is refused before it runs when a name stands for nothing, or for something else than its place needs. -/
def names_that_do_not_fit_are_refused : Bool :=
  refused (run [A ≔ .name "x"]) "1 f: nobody says what x is" &&
  refused (run [A ≔ .name "S"]) "1 f: a number where an array has to be" &&
  refused (run [.at (.name "M") (.num 0) ≔ .num 1]) "1 f: a number is stored where an array is" &&
  refused (run [.name "M" ≔ .name "S"]) "1 f: an array is stored where one with other levels is" &&
  refused (run [.name "TWO" ≔ .num 3]) "1 f: a table or a constant is written" &&
  refused (run [S (.name "S") ≔ .num 3]) "1 f: an array where a number has to be" &&
  refused (run [.step (.call "f" [.num 1])]) "1 f: f takes 0 arguments" &&
  refused (run [.invoke "f" [] [⟨some "a", A, false⟩]]) "1 f: a process has no output a" &&
  refused (run [A ≔ .num 1] (others := [routine "f" []])) "f is there twice" &&
  refused (run [A ≔ i] [⟨"i", 0⟩, ⟨"i", 1⟩]) "f: two variables have one name"
#guard names_that_do_not_fit_are_refused

end Codecs.Notation.Test
