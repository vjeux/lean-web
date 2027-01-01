/-!
# Editions

"The Rust editions are 2015, 2018, 2021 and 2024": a crate chooses one, and some rules of the Reference begin or end with one. They stand in the text in blocks of their own, `[!EDITION-2018]`.
-/

namespace Rust

inductive Edition where
  | e2015
  | e2018
  | e2021
  | e2024
  deriving DecidableEq, Repr, Inhabited

/-- The year of an edition. -/
def Edition.year : Edition → Nat
  | .e2015 => 2015
  | .e2018 => 2018
  | .e2021 => 2021
  | .e2024 => 2024

/-- Whether an edition is this one or a later one: "beginning in the 2018 edition". -/
def Edition.isFrom (edition : Edition) (first : Edition) : Bool := first.year ≤ edition.year

end Rust
