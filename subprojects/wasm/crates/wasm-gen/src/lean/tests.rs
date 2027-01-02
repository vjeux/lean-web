//! Small texts, and what they are in Lean. That the whole language compiles, and that its functions compute what the source's own
//! evaluator does, is checked by building `Wasm.Gen`.

use std::collections::BTreeSet;

use spectec::il::Name;

use super::Generated;
use crate::source::Source;

fn generate(text: &str) -> Generated {
    let source = Source::of(&[("1-test.spectec".to_string(), text.to_string())]);
    let source = source.unwrap_or_else(|e| panic!("{e}\n{text}"));
    let again = || Source::of(&[("1-test.spectec".to_string(), text.to_string())]);
    super::generate(&source, &again, false).unwrap_or_else(|e| panic!("{e:#}\n{text}"))
}

/// Checks that `text` is in Lean with each of these parts in it.
fn check(text: &str, parts: &[&str]) {
    let generated = generate(text);
    assert_eq!(generated.errors, Vec::<String>::new(), "{text}");
    let lean: String = generated.modules.into_iter().map(|(_, text)| text).collect();
    for part in parts {
        assert!(lean.contains(part.trim_matches('\n')), "{part}\nis not in\n{lean}");
    }
}

/// spec 016 FR1: a side condition is a part of the value that it is about; a family has a type for each argument.
#[test]
fn types_keep_their_side_conditions() {
    check(
        "
syntax t = | I32 | I64
syntax n = nat
syntax w(t)
syntax w(I32) = n -- if n < 10
syntax w(I64) = nat
",
        &[
            "
structure W.Only : Type where
  mk ::
  n : Nat
  h : W.Only.mk_ok n
",
            "
abbrev W.Only.mk_ok (n : Nat) : Prop :=
  n < 10
",
            "
@[reducible] def W : T → Type
  | T.I32 => W.Only
  | T.I64 => Nat
",
        ],
    );
}

/// spec 016 FR1: a clause applies where the ones before it do not, and where something is undefined there is no result: a place
/// that a sequence has not, a difference below 0, a quotient that is no number.
#[test]
fn functions_are_defined_where_their_clauses_are() {
    check(
        "
syntax n = nat
def $f(n, n*) : n
def $f(n, n_1 n'*) = n_1 -- if n < n_1
def $f(n, n_1 n'*) = $f(n, n'*) -- otherwise
def $place(n*, n) : n
def $place(n_1*, n) = n_1*[n]
def $half(n) : n
def $half(n) = $(n/2)
def $minus(n, n) : n
def $minus(n_1, n_2) = $(n_1 - n_2)
def $sum(n*) : n
def $sum(eps) = 0
def $sum(n_1 n*) = $(n_1 + $sum(n*))
",
        &[
            "
def Spec.f : Nat → List Nat → Option Nat
  | n, n_1 :: n's =>
    if n < n_1 then some n_1
    else Spec.f n n's
  | _, _ => none
",
            "
def Spec.place (n_1s : List Nat) (n : Nat) : Option Nat :=
  n_1s[n]?
",
            "
  if 2 ∣ n then some (n / 2)
  else none
",
            "
  if n_2 ≤ n_1 then some (n_1 - n_2)
  else none
",
            "
def Spec.sum : List Nat → Nat
  | [] => 0
  | n_1 :: ns => n_1 + Spec.sum ns
",
        ],
    );
}

/// spec 016 FR1: a function whose clauses do not say how to find the result is a relation between arguments and result.
#[test]
fn functions_that_only_say_what_holds_are_relations() {
    check(
        "
syntax n = nat
def $root(n) : n
def $root(n) = n' -- if n = $(n' * n')
",
        &["
inductive Spec.root : Nat → Nat → Prop where
  | clause_1 {n n' : Nat} :
      n = n' * n' →
      Spec.root n n'
"],
    );
}

/// spec 016 FR1: a rule is a constructor with its premises; one for each part of sequences needs them to be of one length; and
/// `otherwise` says that no rule before applies.
#[test]
fn rules_are_constructors() {
    check(
        "
syntax n = nat
syntax instr = | NOP | CONST n | IF instr* ELSE instr*
relation Less: |- n* : n*
rule Less: |- n_1* : n_2* -- (if n_1 < n_2)*
relation Step: instr* ~> instr*
rule Step/if: (CONST n) (IF instr_1* ELSE instr_2*) ~> instr_1* -- if n =/= 0
rule Step/else: (CONST n) (IF instr_1* ELSE instr_2*) ~> instr_2* -- otherwise
",
        &[
            "
inductive Spec.Less : List Nat → List Nat → Prop where
  | mk {n_1s n_2s : List Nat} :
      n_1s.length = n_2s.length →
      (∀ n_1 n_2, (n_1, n_2) ∈ List.zip n_1s n_2s → n_1 < n_2) →
      Spec.Less n_1s n_2s
",
            "
inductive Spec.Step.before_else_ : List Instr → Prop where
  | if_ {n : Nat} {instr_1s instr_2s : List Instr} :
      n ≠ 0 →
      Spec.Step.before_else_ [Instr.CONST n, Instr.IF_ELSE instr_1s instr_2s]
",
            "
  | else_ {n : Nat} {instr_1s instr_2s : List Instr} :
      ¬ Spec.Step.before_else_ [Instr.CONST n, Instr.IF_ELSE instr_1s instr_2s] →
      Spec.Step [Instr.CONST n, Instr.IF_ELSE instr_1s instr_2s] instr_2s
",
        ],
    );
}

/// spec 016 FR1, FR2: a production of the binary format says which bytes stand for which value.
#[test]
fn grammars_are_relations_of_bytes_and_values() {
    check(
        "
syntax N = nat
syntax n = nat
syntax el = nat
syntax byte = 0x00 | ... | 0xFF
syntax uN(N) = 0 | ... | $nat$(2^N-1)
grammar Bbyte : byte = 0x00 | ... | 0xFF
grammar BuN(N) : uN(N) =
  | n:Bbyte => n -- if $(n < 2^7) -- if $(n < 2^N)
  | n:Bbyte m:BuN(($(N-7))) => $(2^7 * m + (n - 2^7)) -- if $(n >= 2^7) -- if $(N > 7)
grammar Blist(grammar BX : el) : el* =
  | n:BuN(32) (el:BX)^n => el^n
",
        &[
            "
inductive Spec.Bbyte : List Byte → Byte → Prop where
  | mk {v : Byte} :
      Spec.Bbyte [v] v
",
            "
      7 ≤ N →
      Spec.Bbyte bs n →
      Spec.BuN (N - 7) bs_1 m →
      n.toNat ≥ 2 ^ 7 →
      N > 7 →
      Int.toNat? (((2 ^ 7 * m.toNat : Nat) : Int) + ((n.toNat : Int) - ((2 ^ 7 : Nat) : Int))) = some n_1 →
      uN.mk? N n_1 = some c →
      Spec.BuN N (bs ++ bs_1) c
",
            "
inductive Spec.Blist (BX : List Byte → El → Prop) : List Byte → List El → Prop where
  | mk {n : uN 32} {els : List El} {bs : List Byte} {bs_1s : List (List Byte)} :
      Spec.BuN 32 bs n →
      els.length = n.toNat →
      els.length = bs_1s.length →
      (∀ el bs_1, (el, bs_1) ∈ List.zip els bs_1s → BX bs_1 el) →
      Spec.Blist BX (bs ++ bs_1s.flatten) els
",
        ],
    );
}

/// spec 016 FR1: examples have the results of the source's evaluator, also where there is none.
#[test]
fn examples_have_the_evaluators_results() {
    let generated = generate("syntax n = nat\ndef $minus(n, n) : n\ndef $minus(n_1, n_2) = $(n_1 - n_2)");
    let (_, text) = generated.modules.last().unwrap();
    let mut results = [0, 0];
    for line in text.lines().filter_map(|l| l.strip_prefix("example : Spec.minus ")) {
        let words: Vec<&str> = line.split(' ').collect();
        let (a, b): (i32, i32) = (words[0].parse().unwrap(), words[1].parse().unwrap());
        let right = if a < b { "none".to_string() } else { format!("some {}", a - b) };
        assert!(line.contains(&format!("= {right} :=")), "{line}");
        results[usize::from(a < b)] += 1;
    }
    assert!(results[0] >= 5 && results[1] >= 2, "{text}");
    assert_eq!(generated.examples.not_seen, vec![]);
}

/// The arguments and the result of each example of a function.
fn examples(text: &str, function: &str) -> Vec<(String, String)> {
    let generated = generate(text);
    assert_eq!(generated.examples.not_seen, vec![], "{text}");
    let start = format!("example : Spec.{function} ");
    let lines = generated.modules.iter().flat_map(|(_, text)| text.lines());
    let calls = lines.filter_map(|l| l.strip_prefix(start.as_str())?.strip_suffix(" := by compute"));
    calls.filter_map(|l| l.split_once(" = ")).map(|(a, r)| (a.to_string(), r.to_string())).collect()
}

/// spec 016 FR1: a premise can define what the result is made of, with an equation or with a relation that says what it is.
#[test]
fn examples_compute_what_premises_define() {
    let source = "
syntax n = nat
relation Next: |- n : n
rule Next: |- n : n' -- if n' = $(n + 1)
def $twice(n) : n
def $twice(n) = $(2 * n') -- if n' = $(n + 1)
def $after(n) : n
def $after(n) = n'' -- Next: |- n : n' -- if n'' = $(n' + 1)
";
    let next = |f: fn(u32) -> u32| move |(a, r): &(String, String)| r.parse() == Ok(f(a.parse().unwrap()));
    let (twice, after) = (examples(source, "twice"), examples(source, "after"));
    assert!(twice.len() >= 3 && twice.iter().all(next(|n| 2 * (n + 1))), "{twice:?}");
    assert!(after.len() >= 3 && after.iter().all(next(|n| n + 2)), "{after:?}");
}

/// spec 016 FR1: a type that is one of Lean's own has to be defined as that is.
#[test]
fn own_types_are_what_the_source_says() {
    let language =
        |text: &str| super::language(&Source::of(&[("1-test.spectec".into(), text.into())]).unwrap());
    assert!(language("syntax byte = 0x00 | ... | 0xFF").is_ok());
    assert!(language("syntax byte = 0x00 | ... | 0x7F").is_err());
}

/// spec 016 FR1: where a premise is undefined the next clause is tried, as where it does not hold. The function is written so; its
/// clauses are there one by one, with the theorem that the first one that applies gives the result; and examples show both.
#[test]
fn undefined_premises_lead_to_the_next_clause() {
    let source = "
syntax n = nat
def $minus(n, n) : n
def $minus(n_1, n_2) = $(n_1 - n_2)
def $f(n) : n
def $f(n) = 1 -- if $minus(n, 5) > 2
def $f(n) = 2 -- otherwise
def $g(n) : n
def $g(n) = $f(n)
";
    check(
        source,
        &[
            "
def Spec.f (n : Nat) : Option Nat :=
  if ∃ n_1 ∈ Spec.minus n 5, n_1 > 2 then some 1
  else some 2
",
            "
def Spec.f_tried (n : Nat) : List (Tried Nat) :=
  [
    (match Spec.minus n 5 with | some n_1 => if n_1 > 2 then .taken (some 1) else .no | none => .undefined),
    .taken (some 2)]
",
            "
theorem Spec.f_eq_first (n : Nat) : Spec.f n = firstTaken (Spec.f_tried n) := by
  tried Spec.f Spec.f_tried
",
            "
def Spec.withUndefinedPremises : List (String × List String) :=
  [(\"f\", [\"g\"])]
",
        ],
    );
    let found = examples(source, "f");
    let right = |n: u32| if n > 7 { "some 1" } else { "some 2" };
    assert!(found.iter().all(|(n, r)| r == right(n.parse().unwrap())), "{found:?}");
    // `examples` checks that each thing that can become of a clause is in one: that 5 is more than n is, and that it is not.
    assert!(found.iter().any(|(n, _)| n.parse::<u32>().unwrap() < 5), "{found:?}");
}

/// spec 016 FR1: an `or` with an undefined side is undefined, so a rule with one needs both.
#[test]
fn both_sides_of_an_or_are_defined() {
    check(
        "
syntax n = nat
def $minus(n, n) : n
def $minus(n_1, n_2) = $(n_1 - n_2)
relation R: |- n : n
rule R: |- n_1 : n_2 -- if $minus(n_1, 1) = 0 \\/ $minus(n_2, 1) = 0
",
        &["
  | mk {n_1 n_2 n n_3 : Nat} :
      Spec.minus n_1 1 = some n →
      Spec.minus n_2 1 = some n_3 →
      n = 0 ∨ n_3 = 0 →
      Spec.R n_1 n_2
"],
    );
}

/// Rules like the source's, in its own words.
const RULES: &str = "
syntax N = nat
syntax n = nat
syntax el = nat
syntax byte = 0x00 | ... | 0xFF
syntax uN(N) = 0 | ... | $nat$(2^N-1)
syntax inn = | I32 | I64
syntax valtype = | I32 | I64 | F32 | V128
syntax instr = | CONST valtype n | SELECT | BR n | BR_IF n | BR_TABLE n* n | BLOCK instr* | IF instr* ELSE instr* | COPY n n | LOAD n | TRAP
syntax context = {TABLES valtype*, LABELS (valtype*)*}
var t : valtype
var C : context
def $bytes(n) : n*
def $bytes(n) = 0^n
relation Valtype_sub: context |- valtype : valtype
rule Valtype_sub: C |- t : t
relation Instr_ok: context |- instr : valtype* -> valtype*
rule Instr_ok/select-impl: C |- SELECT : t t I32 -> t -- Valtype_sub: C |- t : t' -- if t' = I32 \\/ t' = V128
rule Instr_ok/br_if: C |- BR_IF n : t* I32 -> t* -- if C.LABELS[n] = t*
rule Instr_ok/table.copy: C |- COPY n_1 n_2 : I32 I32 I32 -> eps -- if C.TABLES[n_1] = t_1 -- if C.TABLES[n_2] = t_2 -- Valtype_sub: C |- t_2 : t_1
relation Step: instr* ~> instr*
rule Step/if-true: (CONST I32 n) (IF instr_1* ELSE instr_2*) ~> (BLOCK instr_1*) -- if n =/= 0
rule Step/if-false: (CONST I32 n) (IF instr_1* ELSE instr_2*) ~> (BLOCK instr_2*) -- otherwise
rule Step/br_table-lt: (CONST I32 n) (BR_TABLE n_1* n') ~> (BR n_1*[n]) -- if n < |n_1*|
rule Step/br_table-ge: (CONST I32 n) (BR_TABLE n_1* n') ~> (BR n') -- if n >= |n_1*|
rule Step/load-oob: (CONST I32 n) (LOAD n_1) ~> TRAP -- if $(n + n_1 + n_1/8 > |$bytes(n)|)
relation Less: |- n : n
rule Less: |- n_1 : n_2 -- if n_1 < n_2
relation All: |- n* : n*
rule All: |- n_1* : n_2* -- (Less: |- n_1 : n_2)*
relation Below: |- n
rule Below: |- n_2 -- (Less: |- n_2 : i)^(i<n_2)
def $root(valtype, n) : n
def $root(inn, n) = n' -- if n = $(n' * n')
grammar Bbyte : byte = 0x00 | ... | 0xFF
grammar BuN(N) : uN(N) =
  | n:Bbyte => n -- if $(n < 2^7 /\\ n < 2^N)
  | n:Bbyte m:BuN(($(N-7))) => $(2^7 * m + (n - 2^7)) -- if $(n >= 2^7 /\\ N > 7)
grammar Blist(grammar BX : el) : el* =
  | n:BuN(32) (el:BX)^n => el^n
grammar Bdigit : byte = 0x30 | ... | 0x39
grammar Bpair : byte* = 0x01 (b:Bdigit)^2 => b^2
grammar Bsome : n = 0x02 (b:Bdigit)+ => 1
grammar Bcopies : byte* = b:Bdigit m:Bdigit => b^m
grammar Brows : (byte*)* = (0x03 (b:Bdigit)*)* => (b*)*
grammar Bthree : nat = a:Bbyte (0x41 | ... | 0x46) (0x41 | ... | 0x5A) => a
";

/// The language of `text`, and its definitions in Lean without the examples.
fn language(text: &str) -> (Source, super::exp::Lang, String) {
    let source = Source::of(&[("1-test.spectec".to_string(), text.to_string())]).unwrap();
    let mut lang = super::exp::Lang::new(&source).unwrap();
    let out = super::decl::written(&source, &mut lang).unwrap();
    assert_eq!(out.errors, Vec::<String>::new());
    (source, lang, out.modules.into_iter().map(|(_, text)| text).collect())
}

/// What is wrong with the definitions of `RULES` in Lean once `from` is `to`.
fn missing(from: &str, to: &str) -> String {
    let (source, lang, lean) = language(RULES);
    assert!(lean.contains(from), "{from}\nis not in\n{lean}");
    super::complete::missing(&source, &lang, &lean.replacen(from, to, 1)).join("\n")
}

/// spec 016 FR1, FR2: the generator stops at a rule or a production that says something else in its text than in the source, wherever
/// that is: a premise, a length, the end of a range, the place of a variable, a sign, or a whole rule.
#[test]
fn what_is_missing_is_found() {
    assert_eq!(missing("inductive", "inductive"), "");
    let each: &[(&str, &str, &str)] = &[
        // Whole definitions, rules and cases.
        ("inductive Spec.Less ", "inductive Spec.Fewer ", "Spec.Less is not there"),
        ("  | if_true ", "  -- ", "Spec.Step.before_if_false has nothing of line 22"),
        ("  | br_table_ge ", "  -- ", "Spec.Step has 4 constructors, and not 5"),
        ("  | clause_1_1 ", "  -- ", "Spec.root: no constructor for inn = I32"),
        ("  | clause_1_2 ", "  | clause_2 ", "Spec.root has clause_2, which is of no clause"),
        (
            "inductive Spec.Less : Nat → Nat →",
            "inductive Spec.Less : Nat → Int →",
            "Spec.Less is over Nat, Int, and not Nat, Nat",
        ),
        // A premise, an element, a proof that something is defined.
        (
            "      Spec.Valtype_sub C t t' →\n",
            "",
            "select_impl has nothing that says `Spec.Valtype_sub ( C , t , t' )`",
        ),
        ("      n_1 < n_2 →\n", "", "mk has nothing that says `( n_1 < n_2 )`"),
        ("[t, t, ValType.I32]", "[t, ValType.I32]", "select_impl has the conclusion"),
        ("      7 ≤ N →\n", "", "uN has nothing that says `( 7 ≤ N )`"),
        // Lengths, ranges and numbers.
        (
            "      els.length = bs_1s.length →\n",
            "",
            "nothing that says `( .length ( els ) = .length ( string ( BX , 2 ) ) )`",
        ),
        ("      els.length = n.toNat →\n", "", "nothing that says `( .length ( els ) = toNat ( n ) )`"),
        (
            "      n_1s.length = n_2s.length →\n",
            "",
            "nothing that says `( .length ( n_1s ) = .length ( n_2s ) )`",
        ),
        (".length = 2 →", ".length ≥ 2 →", "which the source does not say"),
        (" ≠ [] →", " = [] →", "nothing that says `( bs ≠ [ ] )`"),
        ("≤ 0x39", "≤ 0x38", "nothing that says `( v ≤ 57 )`"),
        ("      0x30 ≤ v →\n", "", "nothing that says `( 48 ≤ v )`"),
        ("[0x01]", "[0x02]", "mk has the conclusion"),
        // Two letters without a name are not the same one.
        ("[b, b_1]", "[b_1, b]", "mk has the conclusion"),
        ("[b, b_1]", "[b, b]", "mk has the conclusion"),
        ("0x41 ≤ b_1", "0x41 ≤ b", "nothing that says `( 65 ≤ «letter 2» )`"),
        ("b_1 ≤ 0x5A", "b ≤ 0x5A", "nothing that says `( «letter 2» ≤ 90 )`"),
        ("(List.replicate m.toNat b)", "(List.replicate b.toNat m)", "mk has the conclusion"),
        // `otherwise`, and for each element.
        (
            "      ¬ Spec.Step.before_if_false ",
            "      Spec.Step.before_if_false ",
            "if_false has nothing that says `( ¬ ",
        ),
        (
            "(n_1, n_2) ∈ List.zip n_1s n_2s",
            "(n_1, n_2) ∈ List.zip n_2s n_1s",
            "nothing that says for each of `zip ( n_1s , n_2s )`: `Spec.Less",
        ),
        (
            "(∀ i < n_2, Spec.Less n_2 i)",
            "(∀ i < n_2, Spec.Less i n_2)",
            "nothing that says for each of `range ( n_2 )`: `Spec.Less",
        ),
        // Six changes that Lean's types allow: without its subtype, the subtype the other way round, without the condition of the
        // branch, the other branch, and two comparisons that are off by one.
        (
            "t' = ValType.I32 ∨ t' = ValType.V128",
            "t' = ValType.I32 ∧ t' = ValType.V128",
            "nothing that says `( ( t' = ValType.I32 ) ∨ ( t' = ValType.V128 ) )`",
        ),
        (
            "      Spec.Valtype_sub C t_2 t_1 →",
            "      Spec.Valtype_sub C t_1 t_2 →",
            "nothing that says `Spec.Valtype_sub ( C , t_2 , t_1 )`",
        ),
        ("(ts ++ [ValType.I32]) ts", "ts ts", "br_if has the conclusion"),
        ("[Instr.BLOCK instr_1s]", "[Instr.BLOCK instr_2s]", "if_true has the conclusion"),
        ("n ≥ n_1s.length", "n > n_1s.length", "nothing that says `( n ≥ .length ( n_1s ) )`"),
        (" > (", " ≥ (", "load_oob has nothing that says"),
    ];
    let of = |(from, to, message): &(&str, &str, &str)| {
        let said = missing(from, to);
        (!said.contains(message)).then(|| format!("{from} -> {to}: {said}, and not {message}"))
    };
    assert_eq!(each.iter().filter_map(of).collect::<Vec<_>>(), Vec::<String>::new());
}

/// spec 016 FR1, FR2: no single change in the text of a rule or a production goes unseen, but for what only Lean's types ask for.
#[test]
fn every_single_change_is_found() {
    let (source, lang, lean) = language(RULES);
    let found = super::complete::noticed(&source, &lang, &lean);
    let missed: Vec<&String> =
        found.not.iter().filter(|(of, _)| *of != super::Of::Type).map(|(_, what)| what).collect();
    assert_eq!(missed, Vec::<&String>::new());
    // There are changes of every kind.
    assert!(found.of.len() == 8 && found.of.values().all(|(all, _)| *all >= 5), "{:?}", found.of);
}

/// spec 016 FR1, spec 002 FR15: several threads notice what one does, in the same order.
#[test]
fn threads_notice_the_same_changes() {
    let (one, lang, lean) = language(RULES);
    let alone = super::complete::noticed(&one, &lang, &lean);
    let together = super::complete::noticed_at_once(&|| Ok(language(RULES).0), &lean).unwrap();
    assert!(alone.constructors > 1 && !alone.not.is_empty());
    assert_eq!(
        (alone.constructors, alone.untouched, alone.of, alone.not),
        (together.constructors, together.untouched, together.of, together.not)
    );
}

/// A small text format: grammars of characters, and then of tokens. The names of the files say which are which, as in the source.
const CHARACTERS: &str = r#"
syntax n = nat
syntax el = nat
syntax char = U+0000 | ... | U+D7FF | U+E000 | ... | U+10FFFF
syntax op = | ADD | CONST n
grammar Tdigit : n = "0" => 0 | ... | "9" => 9
grammar Tnum : n = d:Tdigit => d | n:Tnum "_"? d:Tdigit => $(10*n + d)
grammar Tletter : char = "a" | ... | "z" | "$"
grammar Tdashes = ("-" | Tdigit)* "="+ (Tletter | "\"")
grammar Toptional : n = | eps => 0 | n:Tnum => n
"#;
const TOKENS: &str = r#"
grammar Tlist(grammar TX : el) : el* = (el:TX)* => el*  -- if |el*| < 9
grammar Top : op = | "add" => ADD | "const" n:Toptional => CONST n
grammar Tops : op* = (op:Top)* => op*
grammar Tfield : n = | "(" "field" n:Tnum ")" => n | "(" "field" Tnum* ")" == ("(" "field" Tnum ")")*
grammar Trecord : n* = | "(" "record" n*:Tlist(Tfield) ")" => n* | "record" n*:Tfield* n_1*:Tfield* == "(" "record" n_1*:Tfield* n*:Tfield* ")" -- if |n*| < |n_1*|
grammar Tif : op* = | "(" "if" op*:Tops ("else" op_1*:Tops)? ")" == op*:Tops "if" ("else" op_1*:Tops)? "end"
grammar Tnothing : n = | "none" => 0 | eps == "none"
"#;

fn text_format(tokens: &str) -> (Source, super::exp::Lang, super::Generated) {
    let files = [("6.0-a.spectec", CHARACTERS), ("6.2-b.spectec", tokens)];
    let source = Source::of(&files.map(|(name, text)| (name.to_string(), text.to_string()))).unwrap();
    let mut lang = super::exp::Lang::new(&source).unwrap();
    let out = super::decl::written(&source, &mut lang).unwrap();
    (source, lang, out)
}

/// spec 016 FR2: a grammar of the text format is a relation of characters, or of tokens, each of which a grammar of characters
/// derives; alternatives have a relation of their own; an equation says that one string stands for another, and one for several
/// phrases is about the sequence of them.
#[test]
fn text_grammars_are_relations_of_characters_and_tokens() {
    let (source, lang, out) = text_format(TOKENS);
    assert_eq!(out.errors, Vec::<String>::new());
    let lean: String = out.modules.into_iter().map(|(_, text)| text).collect();
    for part in [
        "
  | digit_2 {n d : Nat} {bs : List Char} {k : Nat} {bs_1 : List Char} :
      Spec.Tnum bs n →
      k ≤ 1 →
      Spec.Tdigit bs_1 d →
      Spec.Tnum (bs ++ (List.replicate k \"_\".toList).flatten ++ bs_1) (10 * n + d)
",
        "
      (∀ bs ∈ bss, Spec.Tdashes.or1 bs) →
      k ≠ 0 →
      Spec.Tdashes.or2 bs_1 →
      Spec.Tdashes (bss.flatten ++ (List.replicate k \"=\".toList).flatten ++ bs_1)
",
        "
  | case_2 :
      Spec.Tdashes.or2 \"\\\"\".toList
",
        "
  | CONST {n : Nat} {bs : List String} :
      Lexeme Spec.Toptional bs n →
      Spec.Top ([\"const\"] ++ bs) (Op.CONST n)
",
        "
  | cons {first rest : List String} {value : Nat} {values : List Nat} :
      Spec.Tfield first value →
      Spec.Tfield.many rest values →
      Spec.Tfield.many (first ++ rest) ([value] ++ values)
",
        "
      (∀ bs n, (bs, n) ∈ List.zip bss ns → Lexeme Spec.Tnum bs n) →
      Spec.Tfield.many ((bss.map fun bs_1 => [\"(\", \"field\"] ++ bs_1 ++ [\")\"]).flatten ++ rest) ns_1 →
      Spec.Tfield.many ([\"(\", \"field\"] ++ bss.flatten ++ [\")\"] ++ rest) ns_1
",
        "
      Spec.Trecord ([\"(\", \"record\"] ++ bs_1 ++ bs ++ [\")\"]) ns_1 →
      Spec.Trecord ([\"record\"] ++ bs ++ bs_1) ns_1
",
        "
  | abbrev {n : Nat} :
      Spec.Tnothing [\"none\"] n →
      Spec.Tnothing [] n
",
    ] {
        assert!(lean.contains(part.trim_matches('\n')), "{part}\nis not in\n{lean}");
    }
    assert_eq!(super::complete::missing(&source, &lang, &lean), Vec::<String>::new());
    // The comparison sees every change of one place in them.
    let found = super::complete::noticed(&source, &lang, &lean);
    let missed: Vec<&String> =
        found.not.iter().filter(|(of, _)| *of != super::Of::Type).map(|(_, what)| what).collect();
    assert_eq!((found.untouched, missed), (0, Vec::<&String>::new()));
}

/// An instruction alone, and the same with any number of types, which can be none.
const ONE_OR_ANY: &str = r#"
grammar Top_(m : n) : n = | "add" => 0 | "const" n:Tnum => n | "add" n_1:Tnum n_2*:Tnum* => m -- if n_1 < m -- otherwise
"#;

/// spec 016 FR2: a production that is for what none before it derives has a proposition that says so of those that can derive the same, by their first words, and
/// the comparison sees whether that proposition has each of them and nothing else.
#[test]
fn what_is_left_over_is_derived_by_none_before_it() {
    let (source, lang, out) = text_format(ONE_OR_ANY);
    assert_eq!(out.errors, Vec::<String>::new());
    let lean: String = out.modules.into_iter().map(|(_, text)| text).collect();
    let before = "
inductive Spec.Top_.before_num_2 : (m : Nat) → List String → Prop where
  | mk {m : Nat} :
      Spec.Top_.before_num_2 m [\"add\"]

";
    assert!(
        lean.contains(before.trim_start_matches('\n'))
            && lean.contains("      ¬ Spec.Top_.before_num_2 m ([\"add\"]"),
        "{lean}"
    );
    assert_eq!(super::complete::missing(&source, &lang, &lean), Vec::<String>::new());
    // A production that is not before it, or one that is missing, is seen.
    let other = lean
        .replace("      Spec.Top_.before_num_2 m [\"add\"]", "      Spec.Top_.before_num_2 m [\"const\"]");
    let none = lean.replace("  | mk {m : Nat} :\n      Spec.Top_.before_num_2 m [\"add\"]\n", "");
    for wrong in [other, none] {
        assert!(wrong != lean && !super::complete::missing(&source, &lang, &wrong).is_empty());
    }
}

/// Declarations, and an import of several things at once, which stands for as many declarations.
const IMPORTS: &str = r#"
syntax decl = | IMPORT n n
grammar Timport : decl = | "(" "import" n:Tnum m:Tnum ")" => IMPORT n m
grammar Timports_ : decl* = | "(" "import" n:Tnum ("(" "item" m:Tnum ")")* ")" == ("(" "import" n:Tnum m:Tnum ")")*

grammar Tdecldots_ : decl* = | eps => eps | decl:Timport decl'*:Tdecldots_ => decl decl'* | decl*:Timports_ decl'*:Tdecldots_ => decl* decl'*
"#;

/// spec 016 FR2: an equation whose right side another grammar derives is a rule of its own grammar, also where that side is repeated; and a grammar that
/// has no rule is refused.
#[test]
fn a_phrase_can_stand_for_several_of_another_grammar() {
    let (source, lang, out) = text_format(IMPORTS);
    assert_eq!(out.errors, Vec::<String>::new());
    let lean: String = out.modules.into_iter().map(|(_, text)| text).collect();
    let rule = "
      Spec.Tdecldots_ (bs_1s.map fun bs_2 => [\"(\", \"import\"] ++ bs ++ bs_2 ++ [\")\"]).flatten decls →
      Spec.Timports_ ([\"(\", \"import\"] ++ bs ++ (bs_1s.map fun bs_1 => [\"(\", \"item\"] ++ bs_1 ++ [\")\"]).flatten ++ [\")\"]) decls
";
    assert!(lean.contains(rule.trim_matches('\n')) && !lean.contains("Timports_.many"), "{lean}");
    assert_eq!(super::complete::missing(&source, &lang, &lean), Vec::<String>::new());
}

/// spec 016 FR2: what is on the right side of an equation is what the left side has: the generator stops at a symbol that is new
/// there, and at one that the left side has more than once with nothing that says which is meant.
#[test]
fn equations_only_use_what_the_left_side_has() {
    let stops = |tokens: &str| text_format(tokens).2.errors.join("\n");
    let ambiguous = "grammar Tpair : n = | \"pair\" n:Tnum n_1:Tnum => n | \"two\" n:Tnum n_1:Tnum == \"pair\" Tnum n_1:Tnum";
    assert!(stops(ambiguous).contains("which Tnum is meant"), "{}", stops(ambiguous));
    let new = "grammar Tpair : n = | \"pair\" n:Tnum => n | \"two\" == (\"pair\" Tnum)*";
    assert!(stops(new).contains("a new symbol for each on the right side"), "{}", stops(new));
    assert_eq!(stops(&ambiguous.replace("\"pair\" Tnum", "\"pair\" n:Tnum")), "");
}

/// spec 016 FR2: two texts of one production that can each be there again have a number of their own, and the comparison sees one in the
/// place of the other.
#[test]
fn repeated_texts_are_told_apart() {
    let text = "syntax char = U+0000 | ... | U+D7FF | U+E000 | ... | U+10FFFF
grammar Tstars : () = | \"*\"+ \"a\" \"*\"*";
    let source = Source::of(&[("6.0-a.spectec".to_string(), text.to_string())]).unwrap();
    let mut lang = super::exp::Lang::new(&source).unwrap();
    let out = super::decl::written(&source, &mut lang).unwrap();
    let lean: String = out.modules.into_iter().map(|(_, text)| text).collect();
    let stars = "      k ≠ 0 →
      Spec.Tstars ((List.replicate k \"*\".toList).flatten ++ \"a\".toList ++ (List.replicate k_1 \"*\".toList).flatten)
";
    assert!(lean.contains(stars), "{lean}");
    assert_eq!(super::complete::missing(&source, &lang, &lean), Vec::<String>::new());
    let other = lean.replace("k ≠ 0", "k_1 ≠ 0");
    assert_ne!(super::complete::missing(&source, &lang, &other), Vec::<String>::new());
}

/// spec 016 FR2: a declaration that stands for several is derived where the sequence of them is, which has such declarations in turn: the
/// two are one definition in Lean.
#[test]
fn declarations_stand_for_sequences() {
    let text = "grammar Tfunc_ : n = | \"func\" => 0
grammar Texportfunc_/abbrev : n* = | \"export\" \"func\" == \"func\" \"func\"
grammar Tdecldots_ : n* = | eps => eps | n:Tfunc_ n'*:Tdecldots_ => n n'* | n*:Texportfunc_ n'*:Tdecldots_ => n* n'*";
    let (source, lang, out) = text_format(text);
    assert_eq!(out.errors, Vec::<String>::new());
    let lean: String = out.modules.into_iter().map(|(_, text)| text).collect();
    let equation = "      Spec.Tdecldots_ [\"func\", \"func\"] ns →
      Spec.Texportfunc_ [\"export\", \"func\"] ns
";
    let together = lean.split("\nmutual\n").skip(1).filter_map(|s| s.split("\nend\n").next());
    let has = |block: &str| block.contains("inductive Spec.Tdecldots_ ") && block.contains(equation);
    assert!(together.into_iter().any(has), "{lean}");
    assert_eq!(super::complete::missing(&source, &lang, &lean), Vec::<String>::new());
}

/// spec 016 FR1: what the source says of a length is written or stops the generator, also where nothing in Lean would ask for it.
#[test]
fn lengths_are_written_or_refused() {
    let rule = |typ: &str, conclusion: &str| {
        format!("syntax n = nat\nrelation R: |- {typ}\nrule R: |- {conclusion}")
    };
    check(&rule("n*", "n+"), &["      ns ≠ [] →\n"]);
    check(&rule("(n*)*", "(n^2)*"), &["      (∀ xs ∈ nss, xs.length = 2) →\n"]);
    let first = "syntax n = nat\ndef $f(n*) : n\ndef $f(n+) = |n+|";
    check(first, &["      ns ≠ [] →\n      Spec.f ns ns.length\n"]);
    for (conclusion, lost) in [("((n+)*)*", "n+"), ("((n*)+)*", "n*{n <- `n*`}+"), ("((n^2)*)*", "n^2")] {
        let said = generate(&rule("((n*)*)*", conclusion)).errors.join("\n");
        assert!(
            said.contains(&format!("the length of {lost}")) && said.contains("under another iteration"),
            "{said}"
        );
    }
}

/// spec 016 FR1: what is computed from literals is a literal.
#[test]
fn literals_are_computed() {
    let text = "syntax n = nat\ndef $f(n) : n\ndef $f(n) = $(n + (3 + 2) * (7 - 4) + 6 / 2 + 2^4)";
    check(text, &["def Spec.f (n : Nat) : Nat :=\n  n + 15 + 3 + 16\n"]);
}

/// spec 016 FR1: a function without an example that has a result stops the generator.
#[test]
fn a_function_has_an_example_with_a_result() {
    let found = generate("syntax n = nat\ndef $f(n) : n\ndef $f(n) = $(n - (n + 1))").errors;
    assert!(found.contains(&"$f has no example with a result".to_string()), "{found:?}");
}

/// spec 016 FR1: a function whose examples would let a single mistake in one of its clauses pass stops the generator.
#[test]
fn a_mistake_that_no_example_finds_is_said() {
    let errors = |text: &str| generate(text).errors.join("\n");
    assert_eq!(errors("syntax n = nat\ndef $f(n, n) : n\ndef $f(n, m) = $(2 * n + m)"), "");
    // The order of the two makes no difference.
    let same = errors(
        "syntax n = nat\ndef $f(n, n) : n\ndef $f(n, m) = $g(n, m)\ndef $g(n, n) : n\ndef $g(n, m) = $(n + m)",
    );
    assert_eq!(
        same,
        "clause 1 of f: no example finds 1 mistakes, and not 0:\n    the other order in $g(n, m)"
    );
}

/// spec 016 FR1 (`wasm-conversions-in-sums`): a conversion to a smaller type that the generated Lean leaves out is in the list that has a
/// theorem for each, and a new one stops the generator.
#[test]
fn conversions_that_are_left_out_have_theorems() {
    use super::hand::larger;
    let known: Vec<String> = larger(&BTreeSet::new());
    assert!(known.len() > 20 && known.iter().all(|e| e.contains("is not left out any more")), "{known:?}");
    let new = (Name::from("BsN"), "(i : int <:> nat)".to_string());
    let errors = larger(&[new].into());
    let new = "BsN: no theorem says that this can stay a larger number: (i : int <:> nat)";
    assert_eq!((errors.len(), errors[0].as_str()), (known.len() + 1, new));
}

/// A binary format with these productions of instructions.
fn instructions(productions: &str) -> anyhow::Result<super::Generated> {
    let text = "
syntax n = nat
syntax N = nat
syntax byte = 0x00 | ... | 0xFF
syntax uN(N) = 0 | ... | $nat$(2^N-1)
syntax u32 = uN(32)
syntax instr = | NOP | GET u32 | COPY u32 u32 | ADD | FILL u32 | MOVE u32 u32 | LOOP instr* | WIDE u32 u32 u32
var x : u32
grammar Bbyte : byte = 0x00 | ... | 0xFF
grammar Bu32 : u32 = n:Bbyte => n
grammar Bidx : u32 = x:Bu32 => x
grammar Binstr : instr =
";
    super::decl::language(&Source::of(&[("1-test.spectec".to_string(), format!("{text}{productions}\n"))])?)
}

/// spec 016 FR2: the decoder has a row for each instruction, by its first byte, or by the number that follows it, with the readers of its
/// operands in their order. Blocks have none, and are named. Each production is a case of the theorem that none is missing, so Lean refuses
/// the module if one says something else than its row. The generator stops at a production that no row can have.
#[test]
fn instructions_have_rows() {
    let all = "  | 0x01 => NOP
  | 0x20 x:Bidx => GET x
  | 0x0E y:Bidx x:Bidx => COPY x y
  | 0x03 (in:Binstr)* 0x0B => LOOP in*
  | 0xFB 7:Bu32 => ADD
  | 0xFC 11:Bu32 x:Bidx => FILL x
  | 0xFD 300:Bu32 x_1:Bidx x_2:Bidx => MOVE x_1 x_2";
    let modules = instructions(all).unwrap().modules;
    let (_, lean) = modules.iter().find(|(name, _)| name == "Opcodes.lean").expect("a module with the rows");
    for part in [
        "def rows_FB : List (Numbered 0xFB) := [\n  .alone 7 fun g_0 => .ADD g_0]\n",
        "def rows_FC : List (Numbered 0xFC) := [\n  .one 11 Bidx fun g_0 g_1 => .FILL g_0 g_1]\n",
        "def rows_FD : List (Numbered 0xFD) := [\n  .two 300 Bidx Bidx fun g_0 g_1 g_2 => .MOVE g_0 g_1 g_2]\n",
        "def isBlock (b : Byte) : Bool := b == 0x03\n",
        "def opcodes : List Opcode := [\n  .byte 0x01 _ (.NOP),\n  .one 0x20 Bidx fun g_1 => .GET g_1,\n  .two 0x0E Bidx Bidx fun g_1 g_2 => .COPY g_1 g_2,\n",
        "  | NOP => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩\n",
        "  | COPY g_1 g_2 => exact ⟨_, rfl, ⟨_, _, _, _, rfl, g_1, g_2, rfl⟩⟩\n",
        "  | LOOP => cases h\n  | ADD => exact absurd rfl h_1\n  | FILL => exact absurd rfl h_2\n  | MOVE => exact absurd rfl h_3\n",
        "  | MOVE g_0 g_1 g_2 => exact Numbered.Complete.intro (List.append_assoc ..) g_0 rfl ⟨_, _, _, _, rfl, g_1, g_2, rfl⟩\n",
    ] {
        assert!(lean.contains(part), "{part}\nis not in\n{lean}");
    }
    for (production, why) in [
        ("  | 0x02 x_1:Bidx x_2:Bidx x_3:Bidx => WIDE x_1 x_2 x_3", "3 operands"),
        ("  | 0xFB => ADD", "a number behind 0xFB"),
        ("  | 0x05 7:Bu32 => ADD", "a number behind 0x05"),
        ("  | x:Bidx => GET x", "no first byte"),
    ] {
        let error = format!("{:#}", instructions(production).err().expect("no row can say it"));
        assert!(error.contains(why), "{production}: {error}");
    }
}

/// spec 016 FR2: the parser has a row for each plain instruction, by its keyword, with what follows it, and the instruction with its proofs. The
/// words of all grammars are there, too. The generator stops at a production that no row can have, and where a keyword that is read by hand is in none.
#[test]
fn keywords_have_rows() {
    use super::con::{Con, Item};
    let con = |premises: &[&str], proofs: &[(&str, &str)], conclusion: &str| {
        let mut items = vec![Item::Binder("I".into(), "IdCtxt".into())];
        items.extend(proofs.iter().map(|(name, prop)| Item::Proof((*name).into(), (*prop).into())));
        items.extend(premises.iter().map(|premise| Item::Premise((*premise).into())));
        Con { name: "OF_A_TEST".into(), items, conclusion: conclusion.into() }
    };
    let row = |premises: &[&str], proofs: &[(&str, &str)], conclusion: &str| {
        super::keywords::row(&con(premises, proofs, conclusion))
            .map(|row| row.unwrap_or_else(|| "by hand".into()))
    };
    let said = |premises: &[&str], conclusion: &str| row(premises, &[], conclusion).unwrap();
    assert_eq!(said(&[], "Spec.Tplaininstr_ I [\"nop\"] Instr.NOP"), "  (\"nop\", .alone (Instr.NOP))");
    assert_eq!(
        said(&["Spec.Tlabelidx_ I bs l"], "Spec.Tplaininstr_ I ([\"br\"] ++ bs) (Instr.BR l)"),
        "  (\"br\", .index .labelidx fun l => (Instr.BR l))"
    );
    // The operands keep the order in which they are written, whatever order the instruction has.
    assert_eq!(
        said(
            &["Spec.Ttableidx_ I bs x", "Spec.Telemidx_ I bs_1 y"],
            "Spec.Tplaininstr_ I ([\"init\"] ++ bs ++ bs_1) (Instr.INIT y x)"
        ),
        "  (\"init\", .indices .tableidx .elemidx fun x y => (Instr.INIT y x))"
    );
    assert_eq!(
        said(
            &["Spec.Ttypeidx_ I bs x", "Spec.Tfieldidx__ I x bs_1 i"],
            "Spec.Tplaininstr_ I ([\"get\"] ++ bs ++ bs_1) (Instr.GET x i)"
        ),
        "  (\"get\", .field fun x i => (Instr.GET x i))"
    );
    assert_eq!(
        row(
            &["Spec.Tmemidx_ I bs x", "Spec.Tmemarg_ 2 bs_1 ao", "Spec.Tlaneidx bs_2 i"],
            &[("h", "Sz.mk_ok 16"), ("h_1", "Instr.LOAD_ok h")],
            "Spec.Tplaininstr_ I ([\"load\"] ++ bs ++ bs_1 ++ bs_2) (Instr.LOAD (Sz.mk 16 h) h_1 x ao i)"
        )
        .unwrap(),
        "  (\"load\", .memoryLane 2 fun x ao i => (Instr.LOAD (Sz.mk 16 (by decide +kernel)) (by unfold Instr.LOAD_ok; decide +kernel) x ao i))"
    );
    assert_eq!(
        said(&["whatever it says"], "Spec.Tplaininstr_ I ([\"select\"] ++ bs) (Instr.SELECT ts?)"),
        "by hand"
    );
    let error =
        row(&["Spec.Tblocktype_ I bs bt"], &[], "Spec.Tplaininstr_ I ([\"new\"] ++ bs) (Instr.NEW bt)")
            .unwrap_err();
    assert!(error.to_string().contains("an operand that no row has"), "{error}");
    let words = ["then", "(", "br"].map(String::from).into();
    let error = super::keywords::module(&[con(&[], &[], "Spec.Tplaininstr_ I [\"nop\"] Instr.NOP")], &words)
        .unwrap_err();
    assert!(error.to_string().contains("no production has the keyword select"), "{error}");
}

/// spec 016 FR2: each production of the plain instructions, and each abbreviation, has a case of its own in the theorem that the parser's rows have all of them, and each row
/// one in the theorem that they have no other.
#[test]
fn every_plain_instruction_has_its_case() {
    use super::con::{Con, Item};
    let con = |name: &str, premises: &[&str], conclusion: &str| Con {
        name: name.into(),
        items: premises.iter().map(|premise| Item::Premise((*premise).into())).collect(),
        conclusion: format!("Spec.Tplaininstr_ I {conclusion}"),
    };
    let productions = [
        con("NOP", &[], "[\"nop\"] Instr.NOP"),
        con("BR", &["Spec.Tlabelidx_ I bs l"], "([\"br\"] ++ bs) (Instr.BR l)"),
        con("TABLE_GET", &["Spec.Ttableidx_ I bs x"], "([\"table.get\"] ++ bs) (Instr.TABLE_GET x)"),
        con(
            "TABLE_COPY",
            &["Spec.Ttableidx_ I bs x", "Spec.Ttableidx_ I bs_1 y"],
            "([\"table.copy\"] ++ bs ++ bs_1) (Instr.TABLE_COPY x y)",
        ),
        con(
            "TABLE_INIT",
            &["Spec.Ttableidx_ I bs x", "Spec.Telemidx_ I bs_1 y"],
            "([\"table.init\"] ++ bs ++ bs_1) (Instr.TABLE_INIT x y)",
        ),
        con(
            "LOAD",
            &["Spec.Tmemidx_ I bs x", "Spec.Tmemarg_ 4 bs_1 ao"],
            "([\"load\"] ++ bs ++ bs_1) (Instr.LOAD x ao)",
        ),
        con("REF_TEST", &["Spec.Treftype_ I bs rt"], "([\"ref.test\"] ++ bs) (Instr.REF_TEST rt)"),
    ];
    let short = [
        con("abbrev_get", &["Spec.Tplaininstr_ I [\"table.get\", \"0\"] instr"], "[\"table.get\"] instr"),
        con(
            "abbrev_copy",
            &["Spec.Tplaininstr_ I [\"table.copy\", \"0\", \"0\"] instr"],
            "[\"table.copy\"] instr",
        ),
        con(
            "abbrev_init",
            &["Spec.Telemidx_ I bs y", "Spec.Tplaininstr_ I ([\"table.init\", \"0\"] ++ bs) instr"],
            "([\"table.init\"] ++ bs) instr",
        ),
        con(
            "abbrev_load",
            &["Spec.Tmemarg_ 4 bs ao", "Spec.Tplaininstr_ I ([\"load\", \"0\"] ++ bs) instr"],
            "([\"load\"] ++ bs) instr",
        ),
    ];
    let lean = super::keywords::complete(&productions, &short).unwrap();
    for case in [
        // From the rows to the grammar.
        "  .cons (.alone .NOP) (\n  .cons (.index rfl .BR) (\n  .cons (.index_or_none .TABLE_GET .abbrev_get) (\n  .cons (.copy .TABLE_COPY .abbrev_copy) (\n  .cons (.init (by decide) .TABLE_INIT .abbrev_init) (\n  .cons (.memory .LOAD .abbrev_load) .nil)))))\n",
        // And the other way round.
        "  | NOP => exact .row (in_0 0 rfl) (.alone)\n",
        "  | BR g_1 => exact .row (in_0 1 rfl) (.index g_1)\n",
        "  | LOAD g_1 g_2 => exact .row (in_0 5 rfl) (.memory g_1 g_2)\n",
        "  | REF_TEST g_1 => exact .hand (hand_REF_TEST g_1)\n",
        "  | abbrev_get g_1 ih => exact without_index (in_0 2 rfl) rfl ih\n",
        "  | abbrev_copy g_1 ih => exact without_indices (in_0 3 rfl) rfl ih\n",
        "  | abbrev_init g_1 g_2 ih => exact without_first (in_0 4 rfl) rfl (by decide) g_1 ih\n",
        "  | abbrev_load g_1 g_2 ih => exact without_memory (in_0 5 rfl) ih\n",
    ] {
        assert!(lean.contains(case), "{case}\n{lean}");
    }
    // What stands for something else than an index that is left out has no form here.
    let wrong = super::keywords::complete(
        &productions,
        &[con("abbrev_nop", &["Spec.Tplaininstr_ I [\"nop\", \"0\"] instr"], "[\"nop\"] instr")],
    );
    assert!(wrong.unwrap_err().to_string().contains("is no abbreviation of an index"));
}
