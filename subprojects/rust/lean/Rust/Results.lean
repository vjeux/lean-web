import Rust.Gen.Open

/-!
# What a check and a run come to (spec 073 FR3)

Rust leaves things open in five ways, and none of them ever stands for another:

1. what the target or the compiler says is a field of the profile (`ByTarget`);
2. what is unspecified is an answer from outside (`Unspecified`), and what holds of a program holds for every answer;
3. undefined behavior is an outcome of its own (`Undefined`), which has no value and behind which nothing goes on;
4. what nobody has decided is another one (`Undecided`), and is called neither allowed nor undefined;
5. what a compiler has to refuse is an answer of the check (`Refusal`), so a run never has it.

What isn't written here yet stops as `unsupported` with its rule. A panic is none of these: it's defined, and a run goes on with it.
-/

namespace Rust

/-- A place in a program: a file by its number, and how many characters stand in front of it there. -/
structure Place where
  file : Nat := 0
  offset : Nat
  deriving DecidableEq, Repr

/-- Why a compiler has to refuse a program: the rule that it breaks, by its name in the Reference or the FLS, and where it does. -/
structure Refusal where
  rule : String
  place : Place
  deriving DecidableEq, Repr

/-- What a check of a program comes to. -/
inductive Checked (α : Type) where
  | ok (value : α)
  | refused (why : Refusal)
  | undecided (what : Undecided) (place : Place)
  | unsupported (rule : String) (place : Place)
  deriving Repr

namespace Checked

def bind {α β : Type} : Checked α → (α → Checked β) → Checked β
  | .ok value, next => next value
  | .refused why, _ => .refused why
  | .undecided what place, _ => .undecided what place
  | .unsupported rule place, _ => .unsupported rule place

instance : Monad Checked where
  pure := .ok
  bind := bind

instance : LawfulMonad Checked := LawfulMonad.mk' _
  (id_map := fun x => by cases x <;> rfl)
  (pure_bind := fun _ _ => rfl)
  (bind_assoc := fun x _ _ => by cases x <;> rfl)

/-- Refuse a program by this rule. -/
def refuse {α : Type} (rule : String) (place : Place) : Checked α := .refused ⟨rule, place⟩

def toOption {α : Type} : Checked α → Option α
  | .ok value => some value
  | _ => none

/-- The rule by which a program is refused. -/
def rule? {α : Type} : Checked α → Option String
  | .refused why => some why.rule
  | _ => none

end Checked
end Rust
