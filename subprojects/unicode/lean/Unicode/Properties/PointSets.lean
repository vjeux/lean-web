import Unicode.Gen.Editions
import Unicode.Sets

/-!
# Sets of code points

A set of code points is one number with a bit for each, which is made from the parts of a property's tree, as the sets of classes of `Unicode.Sets` are. So a statement about every code point of Unicode is a calculation with a few numbers.
-/

namespace Unicode.PointSets

open Database

/-- The code points of a version whose class has something, each as a bit. -/
def withClass (db : Database) (p : Nat → Bool) : Nat := db.classesTable.bits p

/-- The code points for which a table of the classes has one of some numbers, each as a bit. -/
def having (t : Table) (p : Nat → Bool) : Nat := reference.classesTable.within (t.bits p)

/-- A set is what the lookup says, for every code point: so what is proved of such sets is proved of the functions of the database. -/
theorem testBit_having {t : Table} (h : t.isShaped = true) (hr : reference.classesTable.isShaped = true) (p : Nat → Bool) (c : Nat) :
    (having t p).testBit c = (decide (c < 2 * reference.classesTable.half) && decide (reference.classesTable.get c < 2 * t.half) && p (t.get (reference.classesTable.get c))) := by
  rw [having, Table.testBit_within hr, Table.testBit_bits h, Bool.and_assoc]

/-- The code points with a binary property. -/
def havingOne (t : Table) : Nat := having t (Nat.beq · 1)

/-- The code points with one of some categories. -/
def havingCategory (values : List GeneralCategory) : Nat := having Gen.generalCategoryOfClass fun n => values.contains (GeneralCategory.ofNat n)

/-- Some code points, each as a bit. -/
def points (all : List Nat) : Nat := all.foldl (fun set c => Nat.lor set (Nat.shiftLeft 1 c)) 0

/-- All code points from one to another one. -/
def range (first last : Nat) : Nat := Nat.shiftLeft (Nat.sub (Nat.pow 2 (last + 1 - first)) 1) first

/-- Those of several ranges. -/
def ranges (all : List (Nat × Nat)) : Nat := all.foldl (fun set (first, last) => Nat.lor set (range first last)) 0

/-- What a set has and another one doesn't. -/
def less (a b : Nat) : Nat := Nat.xor a (Nat.land a b)

/-- The code points that are not assigned. -/
def free : Nat := havingCategory [.Cn]

end Unicode.PointSets
