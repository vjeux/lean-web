import Codecs.Notation.Order
import Codecs.Notation.Signs

/-!
# Tests of the order of operations

The rows are those of ITU-T H.264's Table 5-1, in its order. Trees with the same signs are told apart by them (spec 068 FR21).
-/

namespace Codecs.Notation.OrderTest

def a : Expr := .name "a"
def b : Expr := .name "b"
def c : Expr := .name "c"

/-- The operations with two operands by the rows of the table, the highest row first. -/
def rows : List (List Between) := [[.times, .over, .real, .mod], [.plus, .minus], [.left, .right], [.lt, .le, .gt, .ge], [.eq, .ne], [.bitAnd], [.bitOr], [.and], [.or]]

/-- spec 068 FR21 (H.264, 5.8): of two operations without parentheses the one in the higher row is done first, and of one row the left one; each pair of them has two trees with the same signs, and one of these is refused. -/
def pairs_have_one_tree : Bool :=
  (rows.zipIdx.all fun (first, i) => rows.zipIdx.all fun (second, j) => first.all fun m => second.all fun n =>
    -- `a m b n c`, with the first operation done first, and with the second one.
    let (left, right) := (Expr.between n (.between m a b) c, Expr.between m a (.between n b c))
    left.signs [] == right.signs [] && left.isOrdered == decide (i ≤ j) && right.isOrdered == decide (j < i) &&
      (Expr.between n (.paren (.between m a b)) c).isOrdered && (Expr.between m a (.paren (.between n b c))).isOrdered)
#guard pairs_have_one_tree

/-- spec 068 FR21 (H.264, 5.8): a mark in front belongs to the operand alone, `++` to what stands before it, a choice to all in front of it, and what stands in an index or an argument has its own order. `^` stands between `&` and `|`,
as in C. -/
def other_operations_have_their_rows : Bool :=
  (Expr.between .times (.before .minus a) b).isOrdered && !(Expr.before .minus (.between .times a b)).isOrdered && (Expr.before .not (.before .not a)).isOrdered && (Expr.before .minus (.paren (.between .plus a b))).isOrdered &&
  (Expr.before .minus (.after a true)).isOrdered && !(Expr.after (.before .minus a) true).isOrdered && (Expr.after (.at a (.after b true)) false).isOrdered && !(Expr.at (.between .plus a b) c).isOrdered &&
  (Expr.choice (.between .or a b) c (.choice a b c)).isOrdered && !(Expr.choice (.choice a b c) a b).isOrdered && !(Expr.between .plus a (.choice a b c)).isOrdered && !(Expr.between .or (.choice a b c) c).isOrdered &&
  (Expr.set a (.choice a b c)).isOrdered && !(Expr.choice a b (.set a c)).isOrdered && (Expr.call "f" [.choice a b c, .at a (.between .or a b)]).isOrdered && !(Expr.call "f" [a, .between .times (.between .plus a b) c]).isOrdered &&
  (Expr.between .bitOr (.between .bitXor (.between .bitAnd a b) c) a).isOrdered && !(Expr.between .bitAnd (.between .bitXor a b) c).isOrdered && !(Expr.between .bitXor a (.between .bitOr b c)).isOrdered
#guard other_operations_have_their_rows

/-- spec 068 FR21: a statement is asked for every expression in it, wherever it stands, and a table for its sizes and what it holds. -/
def statements_are_asked_everywhere : Bool :=
  -- The same operations: a + b * c with the sum done first, and with the product done first.
  let wrong : Expr := .between .times (.between .plus a b) c
  let right : Expr := .between .plus a (.between .times b c)
  let all (e : Expr) : List Stmt := [.read a (some e), .read (.at a e) none, .assign (.at a e) .plus b, .assign a .is e, .step e, .block [.skip, .step e], .branch e .skip .skip, .branch a (.step e) .skip, .branch a .skip (.step e),
    .whileLoop e .skip, .whileLoop a (.step e), .doLoop .skip e, .doLoop (.step e) a, .forLoop (.step e) a .skip .skip, .forLoop .skip e .skip .skip, .forLoop .skip a (.step e) .skip, .forLoop .skip a .skip (.step e), .give (some e),
    .invoke "p" [a, e] [], .invoke "p" [] [{ name := none, to := e, merged := false }], .require e, .forget e, .copy a e, .copy e a, .said "1/1" [.skip, .step e]]
  (all wrong).all (!·.isOrdered) && Stmt.areOrdered (all right) && !Stmt.areOrdered (all (.paren wrong)) && Stmt.areOrdered [.leave, .skip, .give none] && !Stmt.areOrdered [.skip, .step wrong] &&
  ({ name := "T", «section» := "1", sizes := [a], values := .written (.list [b, c]) } : Table).isOrdered && !({ name := "T", «section» := "1", sizes := [wrong], values := .written b } : Table).isOrdered &&
  !({ name := "T", «section» := "1", sizes := [a], values := .written (.list [b, wrong]) } : Table).isOrdered && ({ name := "T", «section» := "1", sizes := [a], values := .numbers [1] 1 0 [1] } : Table).isOrdered
#guard statements_are_asked_everywhere

end Codecs.Notation.OrderTest
