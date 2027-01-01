import Rust.Syntax.Input

/-!
# The grammar on programs that `rustc` 1.101.0 was asked about

What has to be taken and what has to be refused is what `rustc` says, where syntax decides it. The pages `docs/spec-issues/rust-*.md` have what the texts say of these.
-/

namespace Rust.Syntax.Test

open Grammar Grammar.Reference Lexer

def taken (edition : Edition) (programs : List String) : List String :=
  let grammar := ready edition
  programs.filter fun text => (readFile grammar text.toUTF8).toOption.isNone

def refused (edition : Edition) (programs : List String) : List String :=
  let grammar := ready edition
  programs.filter fun text => (readFile grammar text.toUTF8).toOption.isSome

/-- An expression with parentheses around each that has more than one token. -/
def grouped (text : String) : Option String :=
  let grammar := ready .e2024
  match tokens .e2024 identifiers text.toList >>= wordsOf grammar.classes with
  | .ok words => (read grammar .Expression words).toOption.map show'
  | _ => none
where
  show' : Node → String
    | .leaf (.token own _ _) => own.text
    | .leaf _ => "?"
    | .node n parts =>
      let inside := " ".intercalate (showAll parts)
      if n == .Expression && (leaves parts).length > 1 then "(" ++ inside ++ ")" else inside
  showAll : List Node → List String
    | [] => []
    | part :: rest =>
      match show' part with
      | "" => showAll rest
      | own => own :: showAll rest

-- expr.precedence: how the operators group
#guard [("a + b * c", "(a + (b * c))"), ("a * b + c", "((a * b) + c)"), ("a - b - c", "((a - b) - c)"), ("a = b = c", "(a = (b = c))"), ("-a.b()", "(- (a . b ( )))"),
  ("-a?", "(- (a ?))"), ("!a == b", "((! a) == b)"), ("a as u8 as u16", "((a as u8) as u16)"), ("&a..b", "((& a) .. b)"), ("a && b || c && d", "((a && b) || (c && d))"),
  ("a | b ^ c & d << e", "(a | (b ^ (c & (d << e))))"), ("a == b && c != d", "((a == b) && (c != d))"), ("|x| a + b", "(| x | (a + b))"), ("return a + b", "(return (a + b))"),
  ("a || return b + c", "(a || (return (b + c)))"), ("a = b..c", "(a = (b .. c))"), ("x += y << 1", "(x += (y << 1))"), ("a + b as u8", "(a + (b as u8))"), ("a..=b", "(a ..= b)"),
  ("break 'a b + c", "(break 'a (b + c))"), ("if a { b } else { c } + d", "((if a { b } else { c }) + d)")].all fun (text, whole) => grouped text == some whole
-- expr.method, expr.field, expr.tuple-index: what stands behind an operand
#guard [("a.b.c(d)", "((a . b) . c ( d ))"), ("a.b(c)(d)[e]?", "((((a . b ( c )) ( d )) [ e ]) ?)"), ("a.0.1", "((a . 0) . 1)"), ("a.await?.b", "(((a . await) ?) . b)"),
  ("*a = b + 1", "((* a) = (b + 1))"), ("&&a", "(&& a)"), ("&raw const a.b", "(& raw const (a . b))"), ("- - a", "(- (- a))"), ("..b", "(.. b)")].all fun (text, whole) => grouped text == some whole

#guard taken .e2024 [
  "pub const A: u8 = b'\\xFF'; pub const B: &[u8] = b\"\\xFF\";",
  "pub const A: &core::ffi::CStr = c\"\\xC3\\xA6\";",
  "macro_rules! m { ($x:tt) => {} } m!(\"a\"b); m!('a'b); m!(1b); m!(1.0b);",
  "pub fn f(x: Vec<Vec<u8>>) {} pub fn g() { let x: Vec<Vec<u8>>= vec![]; let y: Vec<u8>= vec![]; }",
  "pub fn f(x: &&u8, y: &&mut u8) {}",
  "pub trait T { type A; } pub fn f<X: T>(x: <<X as T>::A as T>::A) where X::A: T {}",
  "pub fn f(x: Vec<<Vec<u8> as IntoIterator>::Item>) {}",
  "pub struct S<const N: i8>; pub fn f(x: S<-1>) {}",
  "pub fn f(x: &&u8) { let &&y = x; }",
  "#[derive(PartialEq)] pub struct S {} pub fn f(a: S) { if a == (S {}) {} }",
  "#[derive(PartialEq)] pub struct S {} pub fn g(s: S) -> bool { true } pub fn f() { if g(S {}) {} }",
  "#[derive(PartialEq)] pub struct S {} pub fn f(a: S) { match 1 { _ if a == S {} => {} _ => {} } }",
  "pub fn f() { for i in 0.. { break; } }",
  "pub fn f() -> Option<()> { { Some(1) }?; None }",
  "pub fn f() { let x = { 1 } + 1; }",
  "pub fn f(a: u8) -> u32 { a as u32 + 1 }",
  "pub fn f(a: std::ops::RangeTo<u8>) -> bool { a == ..2 }",
  "pub fn f(a: bool) -> bool { a || return false }",
  "pub fn f(a: i32) -> i32 { return a + 1 }",
  "pub fn f() { let x = 1; let g = true || { true }; let h = || true || false; }",
  "pub fn f(a: i32) { #[allow(unused)] a.count_ones(); }",
  "pub fn f(a: i32) -> u32 { match a { 1 => { 2i32 }.count_ones(), _ => 3 } }",
  "pub fn f(a: i32) -> i32 { match a { 1 => { 2 } -1 => 4, _ => 3 } }",
  "pub fn f() { if return { } { } }",
  "macro_rules! m { () => { 1i32 } } pub fn f() { m!{}.count_ones(); }",
  "macro_rules! m { () => { 1i32 } } pub fn f() { m!() - 1; }",
  "macro_rules! m { () => { 1i32 } } pub fn f() -> i32 { m!{} }",
  "pub struct S { g: fn() } pub fn f(s: S) { (s.g)(); }",
  "pub struct S(fn()); pub fn f(s: S) { s.0(); }",
  "pub fn f(s: ((u8, u8), u8)) -> u8 { s.0.1 }",
  "pub fn f(s: ((u8, u8), u8)) -> u8 { s.0. 1 }",
  "pub fn f() -> i32 { -1i32.abs() }",
  "pub fn f(x: Option<&u8>) -> Option<u8> { Some(*x?) }",
  "pub fn f() { let x = &1..&2; }",
  "pub fn f(x: bool) -> u8 { !x as u8 }",
  "pub fn f() { { 1i32 }.count_ones() + 1; }",
  "pub fn f() -> u32 { { 1i32 }.count_ones() + 1 }",
  "pub fn f(a: i32) -> u32 { match a { 1 => { 2i32 }.count_ones() + 1, _ => 3 } }",
  "pub fn f(a: i32) -> u32 { match a { 1 => if a == 1 { 1 } else { 2 } _ => 3 } }",
  "pub fn f() { #[allow(unused)] { 1 }; }",
  "pub fn f() { #[allow(unused)] { 1i32 }.count_ones(); }",
  "pub fn f() -> i32 { 'a: { break 'a 1 } }",
  "pub fn f(x: &mut i32) { unsafe { } *x = 1; }",
  "pub fn f(x: &mut i32) { match 1 { _ => {} } *x = 1; }",
  "pub fn f() { let g = |x: i32| { x } + 1; }",
  "pub fn f() { |x: i32| { x } + 1; }",
  "pub fn f() { const { 1i32 }.count_ones(); }",
  "pub fn f() { async { 1 } ; }",
  "pub fn f() { unsafe { } let x = 1; }",
  "pub fn f() { let x = loop { break 1 + 1 }; }",
  "pub fn f(x: *const u8) { let y = x as *const Vec<u8>; }",
  "pub fn f(x: &(dyn Fn() -> u8 + Send)) {}",
  "pub fn f() -> impl Fn() -> u8 + Send { || 1 }",
  "pub fn f(x: u8) -> u32 { x as u32 & 1 }",
  "pub fn f(x: bool) -> bool { x as bool && true }",
  "pub fn f(x: u8) -> u64 { x as u32 as u64 }",
  "pub const A: i32 = -1i32.pow(2);",
  "pub fn f() { 0..2.max(1); }",
  "pub fn f() { (..); .. ; }",
  "pub fn f() { ..2.max(1); }",
  "pub fn f(x: &mut i32) { *x += 1; *x = *x + 1; }",
  "pub fn f(mut a: (), mut b: i32) { a = b = 1; }",
  "pub fn f(mut a: std::ops::Range<i32>) { a = 1..2; }",
  "pub fn f(a: Option<bool>, b: bool) { if let Some(x) = a && b { } }",
  "pub fn f(a: bool) { if let _ = a == a { } }",
  "pub fn f() { match { 1 } { _ => {} } }",
  "pub fn f() { if { true } { } }",
  "pub fn f() { if (|| true)() { } if let _ = || { true } { } }",
  "pub fn f() -> impl Fn() -> i32 { return || 1; }",
  "pub fn f() { struct S {}; fn g() {}; ;; }",
  "pub fn f<>() {} pub struct S<>(u8); pub fn g(x: S<>) { f::<>(); }",
  "pub fn f(x: Vec::<u8>) {}",
  "pub fn f(x: &dyn Fn::(u8) -> u8) {}",
  "pub fn f() { let g = |(1 | _): u8| 1; }",
  "pub fn f(x: Option<u8>) { match x { Some(| 1 | 2) => {} _ => {} } }",
  "pub fn f(x: [u8; 2]) { match x { [(1..), _] => {} _ => {} } }",
  "pub fn f(x: &u8) { match x { &(0..=5) => {} _ => {} } }",
  "pub fn f(x: u8) { match x { y @ 1 | y @ 2 => {} _ => {} } }",
  "pub fn f(x: u8) { match x { y @ z @ 2 => {} _ => {} } }"] == []

#guard refused .e2024 [
  "pub const A: &core::ffi::CStr = c\"a\\0\";",
  "pub fn gen() {}",
  "pub fn f(x: i8) -> bool { x<-1 }",
  "pub trait T { fn f(&&self); }",
  "pub fn f() { { 1 } + 1; }",
  "pub fn f() { { 1 } == { 1 }; }",
  "pub fn f() { { 1 } as usize; }",
  "pub fn f() -> usize { { 1 } as usize }",
  "pub fn f() -> i32 { { 1 } + 1 }",
  "pub fn f() { let mut x = 1; { x } = 2; }",
  "pub fn f(a: u8, b: usize) -> bool { a as usize < b }",
  "pub fn f(a: u8, b: usize) -> usize { a as usize << b }",
  "pub fn f(a: u8) -> u32 { a as u32.count_ones() }",
  "pub fn f(a: u8) { a.. + 1; }",
  "pub fn f(a: bool) -> bool { a == a == a }",
  "pub fn f() { 1..2..3; }",
  "pub fn f() { ..2..3; }",
  "pub fn f(a: i32) -> i32 { match a { 1 => { 2 } - 1, _ => 3 } }",
  "pub fn f(s: ((u8, u8), u8)) -> u8 { s.0e0 }",
  "pub struct S { a: u8 } pub fn f(x: Option<u8>) { let Some(y) = { x } else { return }; }",
  "pub fn f(x: bool, y: bool) { let true = x || y else { return }; }",
  "pub fn f(a: i32) -> u32 { match a { 1 => if a == 1 { 1 } else { 2 } + 1, _ => 3 } }",
  "pub fn f(a: i32) -> u32 { match a { _ => { 1 } + 1 } }",
  "pub fn f() { const { 1 } + 1; }",
  "pub fn f() { async { 1 } let x = 1; }",
  "pub fn f(x: &dyn Fn() -> u8 + Send) {}",
  "pub fn f(x: u8) -> Option<u32> { Some(x as u32?) }",
  "pub fn f(x: u8) { x as u32[0]; }",
  "pub fn f(x: u8) { x as u32(0); }",
  "pub struct S { a: u8 } pub fn f() { if let S { a } = S { a: 1 } { } }",
  "pub fn f(a: Option<bool>, b: bool) { if let Some(x) = a || b { } }",
  "pub fn f() { if let _ = 1..2 { } }",
  "pub struct S {} pub fn f() { match S {} { _ => {} } }",
  "pub struct S {}; pub fn f() {};",
  "macro_rules! m { () => {} } pub m!();",
  "pub fn f(x: u8) { let | 1 | _ = x; }",
  "pub fn f(x: &u8) { match x { &0..=5 => {} _ => {} } }"] == []

#guard taken .e2021 [
  "pub fn gen() {}"] == []

/- What is only wrong where it's compiled is read (`docs/spec-issues/rust-what-is-not-compiled.md`): attributes in front of an operator, but not in front of `..`, and `...` from the 2021 edition on. -/
#guard taken .e2024 [
  "pub fn f(a: i32) { #[allow(unused)] a + 1; }"] == []
#guard refused .e2024 [
  "pub fn f(a: i32) { #[allow(unused)] ..a; }"] == []
#guard taken .e2021 [
  "pub fn f(x: u8) { match x { 0...5 => {} _ => {} } }"] == []

#guard taken .e2018 [
  "pub trait T {} pub fn f(x: &T) {}",
  "pub fn f(x: u8) { match x { 0...5 => {} _ => {} } }"] == []

#guard refused .e2018 [
  "pub trait T { fn f(u8); }"] == []

#guard taken .e2015 [
  "pub trait T { fn f(u8); }",
  "pub struct S { await: u8 } pub fn f(s: S) -> u8 { s.await }",
  "#[allow(non_camel_case_types)] pub struct dyn; pub fn f(x: dyn) {}"] == []

-- lex.token.literal.suffix.validity, lex.token.literal.suffix.parse
#guard refused .e2024 ["const A: u8 = 1b;", "fn f() { let x = \"a\"b; }"] == []
#guard (readFile (ready .e2024) "const A: u8 = 1b;".toUTF8).rule? == some "expr.literal.int.suffix"
#guard (readFile (ready .e2024) "m!(1b \"a\"b);".toUTF8).rule?.isNone
-- lex.token.delim
#guard ["fn f() { (] }", "fn f() {", "fn f() }"].all fun text => (readFile (ready .e2024) text.toUTF8).rule? == some "lex.token.delim"
-- comments.doc.attributes, comments.doc.inner-attributes: a doc comment is the attribute that it's equivalent to
#guard (tokens .e2024 identifiers "/// a \"b\"\\\n/*! c */".toList).toOption.map (fun all => (all.flatMap undocumented).map Token.text) ==
  some ["#", "[", "doc", "=", "\" a \\\"b\\\"\\\\\"", "]", "#", "!", "[", "doc", "=", "\" c \"", "]"]
#guard refused .e2024 ["fn f() { /// a\n }", "struct S { /// a\n }", "//! a\nfn f() {} //! b\n"] == []

/-- The type and the value of the literal that a text is, or the rule that it breaks. -/
def literal (text : String) : Except String (LiteralType × LiteralValue) :=
  match tokens .e2024 identifiers text.toList >>= fun all => match all with
    | [token] => literalOf token
    | _ => .ok none with
  | .ok (some own) => .ok own
  | .refused why => .error why.rule
  | _ => .error ""

def isLiteral (text : String) (own : LiteralType × LiteralValue) : Bool := (literal text).toOption == some own
def breaks (text : String) (rule : String) : Bool := match literal text with | .error own => own == rule | _ => false

-- expr.literal.*.type, expr.literal.int.suffix, expr.literal.float.suffix, expr.literal.bool
#guard isLiteral "'a'" (.char, .char 'a') && isLiteral "\"a\"" (.str, .str "a") && isLiteral "b'a'" (.int ⟨8, false⟩, .int 97) && isLiteral "br\"a\\b\"" (.bytes 3, .bytes [97, 92, 98])
#guard isLiteral "c\"a\"" (.cStr, .bytes [97, 0]) && isLiteral "true" (.bool, .bool true) && isLiteral "false" (.bool, .bool false)
#guard isLiteral "1" (.someInt, .int 1) && isLiteral "0xff_i64" (.int ⟨64, true⟩, .int 255) && isLiteral "1usize" (.int ⟨0, false⟩, .int 1)
#guard isLiteral "1.5" (.someFloat, .float 15 (-1)) && isLiteral "5f32" (.float 32, .float 5 0) && isLiteral "1e3_f64" (.float 64, .float 1 3)
-- expr.literal.*.no-suffix, lex.token.literal.suffix.parse, lex.token.literal.int.suffix
#guard breaks "'a'u8" "expr.literal.char.no-suffix" && breaks "\"a\"b" "expr.literal.string.no-suffix" && breaks "b'a'b" "expr.literal.byte-char.no-suffix"
#guard breaks "b\"a\"b" "expr.literal.byte-string.no-suffix" && breaks "c\"a\"b" "expr.literal.c-string.no-suffix"
#guard ["0invalidSuffix", "123AFB43", "0b010a", "0xAB_CD_EF_GH"].all fun text => breaks text "expr.literal.int.suffix"
#guard ["0b1f32", "0b1111_f32"].all fun text => breaks text "expr.literal.float.intro"
#guard ["2.0f80", "2e5f80", "2e5e6", "2.0e5e6", "1.3e10u64"].all fun text => breaks text "expr.literal.float.suffix"

end Rust.Syntax.Test
