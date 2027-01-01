import Ecma.Mutation

/-!
# Which changes there are of a small program

An algorithm, a rule and an early error, with each of their places; and what the program is with one of the changes (spec 004 FR13).
-/

namespace Ecma.MutationTest

open Notation Mutation

/-- "If _a_ is *undefined*, then return 0. Let _b_ be ? F(_a_, 1). NOTE. Return G(_b_, _b_) + _a_." -/
def ask : Alg where
  id := n%"Ask"
  clause := n%"sec-ask"
  params := [{ name := n%"a" }]
  body := .steps [
    .if_ 0x01 (.is (.var n%"a") (.lit .undefined)) [.return_ 0x0100 (.lit (.math 0 1))] [],
    .let_ 0x02 n%"b" (.returnIfAbrupt (.call n%"F" [.var n%"a", .lit (.math 1 1)])),
    .note 0x03,
    .return_ 0x04 (.prim .add [.call n%"G" [.var n%"b", .var n%"b"], .var n%"a"])]

/-- "It is a Syntax Error if IsBad(this node) is *true*." -/
def early : EarlyCase where
  clause := n%"sec-ask-early-errors"
  rules := [.syntaxErrorIf (.is (.call n%"IsBad" [.thisNode]) (.lit (.bool true)))]

def program : Program where
  algs := .ofEntries [(ask.id, ask)]
  earlyErrors := .ofEntries [(n%"X.1", [early]), (n%"Y.2", [early])]

/-- Each place as the record has it, and where a run has to have come to. -/
def shown (part : Part) : List (Change × StepPath × StepPath × String × String) := part.places.1.map fun x => (x.change, x.at, x.reached, x.was (), x.now ())

def algorithm : Part := .alg ask

/-! spec 004 FR13: the changes of an algorithm in the order of the text: a step left out, a constant, a condition, `!` for `?`, and the arguments of a call. A note is no place, nor are two arguments
that are the same, nor the sides of "is" and "+" where at most one of them calls anything. -/

#guard shown algorithm == [
    (.step, 0x01, 0x01, "If a is undefined, …", ""),
    (.neighbor, 0x01, 0x01, "undefined", "null"),
    (.condition, 0x01, 0x01, "a is undefined", "not (a is undefined)"),
    (.step, 0x0100, 0x0100, "Return 0.", ""),
    (.neighbor, 0x0100, 0x0100, "0", "1"),
    (.step, 0x02, 0x02, "Let b be ? F(a, 1).", ""),
    (.bang, 0x02, 0x02, "? F(a, 1)", "! F(a, 1)"),
    (.neighbor, 0x02, 0x02, "1", "0"),
    (.exchange, 0x02, 0x02, "F(a, 1)", "F(1, a)"),
    (.step, 0x04, 0x04, "Return add(G(b, b), a).", "")]

#guard algorithm.places.2.reverse == [.exchange, .step, .return_, .exchange, .exchange]

/-! spec 004 FR13: a rule for two alternatives is one place, which the runs of both come to. -/

#guard (parts program).map (fun part => (part.name, part.ids.length, part.places.1.map (·.change))) ==
    [("sec-ask Ask", 1, algorithm.places.1.map (·.change)), ("sec-ask-early-errors EarlyErrors@X.1#01", 2, [.early, .neighbor, .condition])]

/-- What a program says: the words of the steps of its algorithm, and of the early errors of each alternative. -/
def says (p : Program) : List String × List (List String) :=
  ((p.algs.find? n%"Ask").toList.flatMap fun a => match a.body with | .steps ds => textsOf ds | _ => [], p.earlyErrors.toList.map fun (_, cases) => cases.flatMap fun c => c.rules.map ruleText)
where
  textsOf (ds : List Step) : List String := ds.flatMap fun d => stepText d :: match d with | .if_ _ _ yes no => (yes ++ no).map stepText | _ => []

def saysWith (n : Nat) : Option (List String × List (List String)) := (mutateIn program (parts program) n).map (says ·.1)

/-! spec 004 FR13: a change is made where it stands in the list, and nowhere else: a step left out, `!` for `?`, two arguments exchanged, and an early error that neither alternative has any more. After the last one there
is none. -/

#guard says program == (["If a is undefined, …", "Return 0.", "Let b be ? F(a, 1).", "NOTE: …", "Return add(G(b, b), a)."], [["It is a Syntax Error if IsBad(this node) is true."], ["It is a Syntax Error if IsBad(this node) is true."]])
#guard (saysWith 5).map (·.1) == some ["If a is undefined, …", "Return 0.", "NOTE: …", "Return add(G(b, b), a)."]
#guard (saysWith 6).map (·.1) == some ["If a is undefined, …", "Return 0.", "Let b be ! F(a, 1).", "NOTE: …", "Return add(G(b, b), a)."]
#guard (saysWith 8).map (·.1) == some ["If a is undefined, …", "Return 0.", "Let b be ? F(1, a).", "NOTE: …", "Return add(G(b, b), a)."]
#guard (saysWith 10).map (·.2) == some [[], []]
#guard (saysWith 13).isNone

/-! spec 004 FR13: each of the thirteen says something else than the program and than every other one, and a walk without a number changes nothing. -/

#guard (List.range 13).all fun n => (saysWith n).any (· != says program)
#guard ((List.range 13).map saysWith).eraseDups.length == 13
#guard (parts program).all fun part => says (part.walk program {}).1 == says program

/-- "Set _x_ to 1. Return _x_.": the return can stand before the step before it, and a run has come to that when it's at the step. -/
def twoSteps : Part := .alg { id := n%"Two", clause := n%"sec-two", body := .steps [.set 0x01 (.var n%"x") (.lit (.math 1 1)), .return_ 0x02 (.var n%"x")] }

#guard (shown twoSteps).filter (·.1 == .return_) == [(.return_, 0x02, 0x01, "Set x to 1. Return x.", "Return x. Set x to 1.")]

/-- "If SameValue(_a_, _b_) is *true*, return SameValue(_a_, _b_)." and SameValue itself. -/
def withSameValue : Program where
  algs := .ofEntries [(n%"Ask", { ask with body := .steps [.return_ 0x01 (.call n%"SameValue" [.var n%"a", .var n%"a"])] }), (n%"SameValue", { ask with id := n%"SameValue", body := .steps [.return_ 0x01 (.lit (.bool true))] })]

/-! spec 004 FR13: lowering has an expression for a call of SameValue. For the changes of its steps the program calls it under another name, and that has the steps. -/

#guard says (bySteps withSameValue) == (["Return SameValue, by its steps(a, a)."], [])
#guard ((bySteps withSameValue).algs.find? n%"SameValue, by its steps").any fun a => match a.body with | .steps ds => ds.map stepText == ["Return true."] | _ => false
#guard (Lower.sameness? n%"SameValue").isSome && (Lower.sameness? n%"SameValue, by its steps").isNone

/-- `Return : `return` | `return` [no LineTerminator here] Expression[+In] ;`, `[+Default] `default` Name but not Word`. -/
def production : Production where
  nt := n%"Return"
  kind := .syntactic
  params := [n%"Default"]
  alternatives := [
    { id := n%"Return.1", guards := [], symbols := [.terminal [114]] },
    { id := n%"Return.2", guards := [], symbols := [.terminal [114], .noLineTerminator, .nonterminal n%"Expression" [⟨n%"In", .set⟩]] },
    { id := n%"Return.3", guards := [(true, n%"Default")], symbols := [.lookahead false [[.terminal [123]], [.terminal [108], .terminal [91]]], .opt (.butNot (.nonterminal n%"Name" []) [.nonterminal n%"Word" []])] }]

def productions : Program where
  productions := .ofEntries [(production.nt, production)]

/-! spec 004 FR13: each restriction of a production is a place, by its alternative: that no line ends here, what can't come next, what a symbol is not, and the parameter that an alternative asks for. -/

#guard (parts productions).map (fun part => (part.name, shown part)) == [("production Return", [
    (.production, 2, 2, "[no LineTerminator here]", ""),
    (.production, 3, 3, "[+Default]", ""),
    (.production, 3, 3, "[lookahead ∉ { `{`, `l` `[` }]", ""),
    (.production, 3, 3, "Name but not Word opt", "Name opt")])]

/-- "If _x_ is |ObjectLiteral|, it must cover an |AssignmentPattern|. It is a Syntax Error if IsBad(this node) is *true*." -/
def covering : Part := .early [n%"EarlyErrors@X.1#01"] { early with rules := .when (.isInstanceOf .thisNode [⟨n%"ObjectLiteral", []⟩]) (.mustCover .thisNode n%"AssignmentPattern") :: early.rules }

/-! spec 004 FR13: what a production says and what a node must cover is the parser's to do, with the condition for it; the other rules of the same clause are steps. -/

#guard (parts productions).all fun part => part.places.1.all (·.isOfParser)
#guard covering.places.1.map (fun x => (x.change, x.at, x.isOfParser)) == [(.early, 1, true), (.condition, 1, true), (.early, 2, false), (.neighbor, 2, false), (.condition, 2, false)]
#guard algorithm.places.1.all (!·.isOfParser)

/-! For each place there is what every text has that is read otherwise with the change: `r` before the line that must not end, and nothing that is certain for the others. Where a terminal stands right behind, it is there, and
what comes later need not be; a semicolon may be inserted. -/

def wordsOf (a : Alternative) : List (List (List Nat)) := (Part.production { production with alternatives := [a] }).places.1.map (·.words)

#guard production.alternatives.map wordsOf == [[], [[[114]]], [[], [], []]]
#guard wordsOf { id := 0, guards := [(true, n%"Default")], symbols := [.terminal [97], .noLineTerminator, .terminal [98], .terminal [99], .lookahead false [], .terminal [0x3B]] } == [[[97]], [[97], [98]], [[97], [98], [99]]]

/-- The right-hand sides with the change number `n`. -/
def rightHandSides (n : Nat) : Option (List (Nat × List String)) := (mutateIn productions (parts productions) n).map fun (p, _, _) =>
  p.productions.toList.flatMap fun (_, q) => q.alternatives.map fun a => (a.guards.length, a.symbols.map symbolText)

/-! spec 004 FR13: and the change takes out that one alone. -/

#guard rightHandSides 0 == some [(0, ["`r`"]), (0, ["`r`", "Expression[+In]"]), (1, ["[lookahead ∉ { `{`, `l` `[` }]", "Name but not Word opt"])]
#guard rightHandSides 1 == some [(0, ["`r`"]), (0, ["`r`", "[no LineTerminator here]", "Expression[+In]"]), (0, ["[lookahead ∉ { `{`, `l` `[` }]", "Name but not Word opt"])]
#guard rightHandSides 2 == some [(0, ["`r`"]), (0, ["`r`", "[no LineTerminator here]", "Expression[+In]"]), (1, ["Name but not Word opt"])]
#guard rightHandSides 3 == some [(0, ["`r`"]), (0, ["`r`", "[no LineTerminator here]", "Expression[+In]"]), (1, ["[lookahead ∉ { `{`, `l` `[` }]", "Name opt"])]
#guard rightHandSides 4 == none

/-! ## In the kernel -/

/-- The kinds of the places of a part, in their order, and the steps that they are in. -/
def kindsOf (part : Part) : List (Change × StepPath) := part.places.1.map fun x => (x.change, x.at)

/-- spec 004 FR13: the places of an algorithm are those of its text, in its order: here of `ask`, whose step 3 is a note. -/
theorem places_are_the_text's : kindsOf algorithm = [(.step, 0x01), (.neighbor, 0x01), (.condition, 0x01), (.step, 0x0100), (.neighbor, 0x0100), (.step, 0x02), (.bang, 0x02), (.neighbor, 0x02), (.exchange, 0x02), (.step, 0x04)] := by
  decide +kernel

/-- The steps of `Ask` with the change number `n`, by their places, and how many early error rules there are. -/
def stepsWith (n : Nat) : Option (List StepPath × List Nat) := (mutateIn program (parts program) n).map fun (p, _) =>
  ((p.algs.find? n%"Ask").toList.flatMap fun a => match a.body with | .steps ds => ds.map pathOf | _ => [], p.earlyErrors.toList.map fun (_, cases) => (cases.map (·.rules.length)).sum)

/-- spec 004 FR13: a change is made at its place and nowhere else: the first step is left out, or the second, or the rule for early errors of both alternatives; and behind the last place there is none. -/
theorem changes_are_made : stepsWith 0 = some ([2, 3, 4], [1, 1]) ∧ stepsWith 5 = some ([1, 3, 4], [1, 1]) ∧ stepsWith 6 = some ([1, 2, 3, 4], [1, 1]) ∧ stepsWith 10 = some ([1, 2, 3, 4], [0, 0]) ∧
    stepsWith 13 = none := by decide +kernel

end Ecma.MutationTest
