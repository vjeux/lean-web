/- Written by `rust-texts gen`, and edited by nobody. -/

/-!
# The precedence of expressions (expr.precedence)
-/

namespace Rust.Grammar.Reference

/-- "The precedence of Rust operators and expressions is ordered as follows, going from strong to weak. Binary Operators at the same precedence level are grouped in the order
given by their associativity." Each row has the operators and expressions that it is about, by their signs where the table shows one and by the rules that it names, and how they
associate. -/
def precedence : List (List (String × String) × String) := [
  ([("", "expr.path")], ""),
  ([("", "expr.method")], ""),
  ([("", "expr.field")], "left to right"),
  ([("", "expr.call"), ("", "expr.array.index")], ""),
  ([("?", "expr.try")], ""),
  ([("-", "expr.negate"), ("!", "expr.negate"), ("*", "expr.deref"), ("", "expr.operator.borrow")], ""),
  ([("as", "expr.as")], "left to right"),
  ([("*", "expr.arith-logic"), ("/", "expr.arith-logic"), ("%", "expr.arith-logic")], "left to right"),
  ([("+", "expr.arith-logic"), ("-", "expr.arith-logic")], "left to right"),
  ([("<<", "expr.arith-logic"), (">>", "expr.arith-logic")], "left to right"),
  ([("&", "expr.arith-logic")], "left to right"),
  ([("^", "expr.arith-logic")], "left to right"),
  ([("|", "expr.arith-logic")], "left to right"),
  ([("==", "expr.cmp"), ("!=", "expr.cmp"), ("<", "expr.cmp"), (">", "expr.cmp"), ("<=", "expr.cmp"), (">=", "expr.cmp")], "Require parentheses"),
  ([("&&", "expr.bool-logic")], "left to right"),
  ([("||", "expr.bool-logic")], "left to right"),
  ([("..", "expr.range"), ("..=", "expr.range")], "Require parentheses"),
  ([("=", "expr.assign"), ("+=", "expr.compound-assign"), ("-=", "expr.compound-assign"), ("*=", "expr.compound-assign"), ("/=", "expr.compound-assign"), ("%=", "expr.compound-assign"), ("&=", "expr.compound-assign"), ("|=", "expr.compound-assign"), ("^=", "expr.compound-assign"), ("<<=", "expr.compound-assign"), (">>=", "expr.compound-assign")], "right to left"),
  ([("return", "expr.return"), ("break", "expr.loop.break"), ("", "expr.closure")], "")]

end Rust.Grammar.Reference
