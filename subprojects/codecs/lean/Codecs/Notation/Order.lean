import Codecs.Notation.Tree

/-!
# The order of operations

A text writes an expression as a row of signs, and where it has no parentheses an order says which operation is done first: H.264 has a table for it (5.8, Table 5-1), and AV1 and VP9 refer to that of C,
which is the same (AV1, 4.1). A tree says it by itself. So signs belong to one tree only when they are read by this order, and `isOrdered` asks a tree whether it is that one. The suite `codecs/notation`, which compares
signs, asks for both (spec 068 FR21).
-/

namespace Codecs.Notation

/-! A row of Table 5-1 is a number here, a higher one for a higher row. -/

/-- How far up an operation with two operands stands in H.264's Table 5-1, whose highest row is done first (5.8, units 2, 4 and 6). `^` is missing there, and has its place in C between `&` and `|`. -/
def Between.rank : Between → Nat
  | .times | .over | .mod | .real => 12
  | .plus | .minus => 11
  | .left | .right => 10
  | .lt | .le | .gt | .ge => 9
  | .eq | .ne => 8
  | .bitAnd => 7
  | .bitXor => 6
  | .bitOr => 5
  | .and => 4
  | .or => 3

/-- The same for what an expression does last. In the rows above those come a mark in front of an operand, and above it `x++`, with all that no operation can take apart. Below them come the choice and the
assignment. A power has a row of its own, and no tree has one: `2` to the power of `n` is `1 << ( n )` in parentheses, and another one a function. -/
def Expr.rank : Expr → Nat
  | .set .. => 1
  | .choice .. => 2
  | .between mark .. => mark.rank
  | .before .. => 14
  | _ => 15

mutual
/-- Whether all operations in an expression are done in the order that its signs have: what is done before another one stands higher, or in the same row to its left (H.264, 5.8, units 2 and 3), and everything else
is in parentheses, as an index and an argument are by themselves. A choice stands at the right end of another one only. [H.264: 5.8/2 to 4] -/
def Expr.isOrdered : Expr → Bool
  | .num _ | .decimal .. | .name _ => true
  | .at array index => 15 ≤ array.rank && array.isOrdered && index.isOrdered
  | .call _ all | .list all => Expr.areOrdered all
  | .paren inside | .every inside => inside.isOrdered
  | .before _ of => 14 ≤ of.rank && of.isOrdered
  | .between mark left right => mark.rank ≤ left.rank && mark.rank < right.rank && left.isOrdered && right.isOrdered
  | .after of _ | .there of => 15 ≤ of.rank && of.isOrdered
  | .choice condition yes no => 2 < condition.rank && 2 ≤ no.rank && condition.isOrdered && yes.isOrdered && no.isOrdered
  | .set to value => 15 ≤ to.rank && to.isOrdered && value.isOrdered
def Expr.areOrdered : List Expr → Bool
  | [] => true
  | one :: more => one.isOrdered && Expr.areOrdered more
end

mutual
/-- The same for all expressions of a statement. -/
def Stmt.isOrdered : Stmt → Bool
  | .skip | .leave | .give none => true
  | .read element how => element.isOrdered && how.all (·.isOrdered)
  | .assign to _ value | .copy to value => to.isOrdered && value.isOrdered
  | .step e | .give (some e) | .require e | .forget e => e.isOrdered
  | .block all | .said _ all => Stmt.areOrdered all
  | .branch c yes no => c.isOrdered && yes.isOrdered && no.isOrdered
  | .whileLoop c body | .doLoop body c => c.isOrdered && body.isOrdered
  | .forLoop first c next body => first.isOrdered && c.isOrdered && next.isOrdered && body.isOrdered
  | .invoke _ inputs outputs => Expr.areOrdered inputs && outputs.all (·.to.isOrdered)
def Stmt.areOrdered : List Stmt → Bool
  | [] => true
  | one :: more => one.isOrdered && Stmt.areOrdered more
end

/-- The same for the sizes of a table and what it holds. -/
def Table.isOrdered (own : Table) : Bool := Expr.areOrdered own.sizes && match own.values with
  | .written all => all.isOrdered
  | .numbers .. => true

end Codecs.Notation
