//! C by its grammar: what the preprocessor gives, as trees. What it reads gives the same words and signs again, or it stops.

use std::collections::BTreeSet;

use anyhow::{Context as _, Result, bail, ensure};

use crate::tokens::{Kind, Place, Token};
use crate::tree::{
    Declaration, Declarator, Declared, Expr, Function, Initial, Item, Parameters, Printer, Statement,
    TypeName, Word,
};

/// Words of C that say of what kind something is, how long it stays and who sees it.
const PLAIN: [&str; 17] = [
    "void", "char", "short", "int", "long", "float", "double", "signed", "unsigned", "const", "volatile",
    "typedef", "extern", "static", "auto", "register", "inline",
];
/// Those of them after which a name is no type.
const OF_TYPES: [&str; 9] = ["void", "char", "short", "int", "long", "float", "double", "signed", "unsigned"];
/// The signs with two sides, those that bind least first.
const LEVELS: [&[&str]; 10] = [
    &["||"],
    &["&&"],
    &["|"],
    &["^"],
    &["&"],
    &["==", "!="],
    &["<", "<=", ">", ">="],
    &["<<", ">>"],
    &["+", "-"],
    &["*", "/", "%"],
];
const ASSIGNMENTS: [&str; 11] = ["=", "+=", "-=", "*=", "/=", "%=", "<<=", ">>=", "&=", "|=", "^="];

/// An item with the place where it begins and the one where it ends.
pub struct Read {
    pub item: Item,
    pub from: Place,
    pub to: Place,
}

/// All that a file has, with what it includes.
pub fn items(tokens: &[Token]) -> Result<Vec<Read>> {
    let mut own = Parser { tokens, at: 0, types: vec![BTreeSet::new()] };
    let mut all = Vec::new();
    while own.at < tokens.len() {
        let from = tokens[own.at].place.clone();
        let start = own.at;
        let item = own.item().with_context(|| own.here())?;
        let to = tokens[own.at - 1].place.clone();
        let mut printed = Printer::default();
        printed.item(&item);
        let read = tokens[start..own.at].iter().map(|token| token.text.as_str());
        ensure!(read.eq(printed.0.iter().map(String::as_str)), "{from}: it is not what was read of it");
        all.push(Read { item, from, to });
    }
    Ok(all)
}

/// The value of an expression of numbers alone.
pub fn constant(tokens: &[Token]) -> Result<i64> {
    let mut own = Parser { tokens, at: 0, types: vec![BTreeSet::new()] };
    let expr = own.choice()?;
    ensure!(own.at == tokens.len(), "more than an expression");
    value(&expr, &|_| None)
}

/// The value of an expression whose names a function knows.
pub fn value(expr: &Expr, known: &dyn Fn(&str) -> Option<i64>) -> Result<i64> {
    let own = |expr: &Expr| value(expr, known);
    Ok(match expr {
        Expr::Number(text) => number(text)?.0,
        Expr::Letter(text) => letter(text)?,
        Expr::Name(name) => known(name).with_context(|| format!("`{name}` is no constant"))?,
        Expr::Paren(inside) => own(inside)?,
        Expr::Before(sign, inside) => before(sign, own(inside)?)?,
        Expr::Choice(test, yes, no) => own(if own(test)? != 0 { yes } else { no })?,
        Expr::Binary(sign, left, right) => binary(sign, own(left)?, own(right)?)?,
        _ => bail!("no constant"),
    })
}

/// What a sign in front of a number makes of it.
pub fn before(sign: &str, a: i64) -> Result<i64> {
    Ok(match sign {
        "+" => a,
        "-" => a.wrapping_neg(),
        "~" => !a,
        "!" => i64::from(a == 0),
        _ => bail!("`{sign}` in a constant"),
    })
}

/// What a sign between two numbers makes of them.
pub fn binary(sign: &str, a: i64, b: i64) -> Result<i64> {
    ensure!(!(matches!(sign, "/" | "%") && b == 0), "a division by zero");
    Ok(match sign {
        "||" => i64::from(a != 0 || b != 0),
        "&&" => i64::from(a != 0 && b != 0),
        "|" => a | b,
        "^" => a ^ b,
        "&" => a & b,
        "==" => i64::from(a == b),
        "!=" => i64::from(a != b),
        "<" => i64::from(a < b),
        "<=" => i64::from(a <= b),
        ">" => i64::from(a > b),
        ">=" => i64::from(a >= b),
        "<<" => a.wrapping_shl(u32::try_from(b)?),
        ">>" => a.wrapping_shr(u32::try_from(b)?),
        "+" => a.wrapping_add(b),
        "-" => a.wrapping_sub(b),
        "*" => a.wrapping_mul(b),
        "/" => a.wrapping_div(b),
        "%" => a.wrapping_rem(b),
        _ => bail!("`{sign}` in a constant"),
    })
}

/// A number, and whether it is written as an unsigned one. One of 64 bits that has no sign is that with the same bits that has one.
pub fn number(text: &str) -> Result<(i64, bool)> {
    let digits = text.trim_end_matches(['u', 'U', 'l', 'L']);
    let is_unsigned = text[digits.len()..].contains(['u', 'U']);
    let read = match digits.strip_prefix("0x").or_else(|| digits.strip_prefix("0X")) {
        Some(digits) => u64::from_str_radix(digits, 16),
        None if digits.starts_with('0') => u64::from_str_radix(digits, 8),
        None => digits.parse(),
    };
    Ok((read.with_context(|| format!("`{text}` is no whole number"))? as i64, is_unsigned))
}

/// A number that is not whole by how it is written, and how many bytes it has: `1.5f`, `.5`, `1e-15f`.
pub fn real(text: &str) -> Option<Result<(f64, u32)>> {
    let is_hexadecimal = text.starts_with("0x") || text.starts_with("0X");
    if is_hexadecimal || !text.contains(['.', 'e', 'E']) {
        return None;
    }
    let digits = text.trim_end_matches(['f', 'F']);
    let own = || format!("`{text}` is no number");
    Some(if digits.len() < text.len() {
        digits.parse::<f32>().with_context(own).map(|own| (f64::from(own), 4))
    } else {
        digits.parse::<f64>().with_context(own).map(|own| (own, 8))
    })
}

/// `'a'`, `'\0'`
fn letter(text: &str) -> Result<i64> {
    let inside: Vec<char> = text.trim_matches('\'').chars().collect();
    match inside[..] {
        [one] if one.is_ascii() => Ok(i64::from(one as u8)),
        ['\\', '0'] => Ok(0),
        _ => bail!("{text} is not read"),
    }
}

struct Parser<'a> {
    tokens: &'a [Token],
    at: usize,
    /// The names that `typedef` has given, by the blocks that they are in.
    types: Vec<BTreeSet<String>>,
}

impl Parser<'_> {
    fn here(&self) -> String {
        let shown: Vec<&str> = self.tokens[self.at..].iter().take(8).map(|own| own.text.as_str()).collect();
        let place = self.tokens.get(self.at).or(self.tokens.last()).map(|own| own.place.to_string());
        format!("{}: at `{}`", place.unwrap_or_default(), shown.join(" "))
    }

    fn sign(&self, ahead: usize) -> &str {
        let own = self.tokens.get(self.at + ahead);
        own.filter(|own| own.kind != Kind::Quoted).map_or("", |own| &own.text)
    }

    fn is_next(&mut self, sign: &str) -> bool {
        let is_it = self.sign(0) == sign;
        self.at += usize::from(is_it);
        is_it
    }

    fn take(&mut self, sign: &str) -> Result<()> {
        ensure!(self.is_next(sign), "`{sign}` is missing");
        Ok(())
    }

    fn is_name(&self, ahead: usize) -> bool {
        self.tokens.get(self.at + ahead).is_some_and(|own| own.kind == Kind::Name)
    }

    fn name(&mut self) -> Result<String> {
        ensure!(self.is_name(0), "a name is missing");
        self.at += 1;
        Ok(self.tokens[self.at - 1].text.clone())
    }

    fn is_type_name(&self, name: &str) -> bool {
        self.types.iter().any(|own| own.contains(name))
    }

    /// Whether a declaration begins here, or a type in parentheses.
    fn is_type(&self, ahead: usize) -> bool {
        let word = self.sign(ahead);
        PLAIN.contains(&word) || ["struct", "union", "enum"].contains(&word) || self.is_type_name(word)
    }

    fn item(&mut self) -> Result<Item> {
        let words = self.words()?;
        if self.is_next(";") {
            return Ok(Item::Declare(Declaration { words, all: vec![] }));
        }
        let start = self.at;
        let declarator = self.declarator()?;
        if self.sign(0) == "{" && declarator.parameters().is_some() {
            return Ok(Item::Function(Function { words, declarator, body: self.block()? }));
        }
        self.at = start;
        Ok(Item::Declare(self.declared(words)?))
    }

    fn words(&mut self) -> Result<Vec<Word>> {
        let mut words = Vec::new();
        let mut has_type = false;
        loop {
            let word = self.sign(0).to_string();
            if PLAIN.contains(&&*word) {
                has_type |= OF_TYPES.contains(&&*word);
                self.at += 1;
                words.push(Word::Plain(word));
            } else if word == "struct" || word == "union" {
                self.at += 1;
                let name = if self.is_name(0) { Some(self.name()?) } else { None };
                let mut fields = None;
                if self.is_next("{") {
                    let mut all = Vec::new();
                    while !self.is_next("}") {
                        let words = self.words()?;
                        all.push(self.declared(words)?);
                    }
                    fields = Some(all);
                }
                has_type = true;
                words.push(Word::Record { is_union: word == "union", name, fields });
            } else if word == "enum" {
                self.at += 1;
                let name = if self.is_name(0) { Some(self.name()?) } else { None };
                let (mut values, mut ends_with_comma) = (None, false);
                if self.is_next("{") {
                    let mut all = Vec::new();
                    while !self.is_next("}") {
                        let name = self.name()?;
                        all.push((name, if self.is_next("=") { Some(self.choice()?) } else { None }));
                        ends_with_comma = self.is_next(",");
                        ensure!(ends_with_comma || self.sign(0) == "}", "a value without a comma");
                    }
                    values = Some(all);
                }
                has_type = true;
                words.push(Word::Enum { name, values, ends_with_comma });
            } else if !has_type && self.is_type_name(&word) {
                self.at += 1;
                has_type = true;
                words.push(Word::Named(word));
            } else {
                ensure!(has_type, "a type is missing");
                return Ok(words);
            }
        }
    }

    /// The names that are declared with these words, up to the semicolon.
    fn declared(&mut self, words: Vec<Word>) -> Result<Declaration> {
        let is_typedef = matches!(&words[..], [Word::Plain(first), ..] if first == "typedef");
        let mut all = Vec::new();
        while !self.is_next(";") {
            ensure!(all.is_empty() || self.is_next(","), "a comma is missing");
            let declarator = self.declarator()?;
            // From here on the name is what is declared here.
            let name = declarator.name().context("a name is missing")?.to_string();
            let own = self.types.last_mut().context("a block")?;
            if is_typedef {
                own.insert(name);
            } else if self.is_type_name(&name) {
                bail!("`{name}` is a type and something else");
            }
            let bits = if self.is_next(":") { Some(self.choice()?) } else { None };
            let value = if self.is_next("=") { Some(self.initial()?) } else { None };
            all.push(Declared { declarator, bits, value });
        }
        Ok(Declaration { words, all })
    }

    fn initial(&mut self) -> Result<Initial> {
        if !self.is_next("{") {
            return Ok(Initial::One(self.assignment()?));
        }
        let (mut all, mut ends_with_comma) = (Vec::new(), false);
        while !self.is_next("}") {
            all.push(self.initial()?);
            ends_with_comma = self.is_next(",");
            ensure!(ends_with_comma || self.sign(0) == "}", "a comma is missing");
        }
        Ok(Initial::All(all, ends_with_comma))
    }

    /// `*a[3]`: what stands behind a name binds more than what stands before it.
    fn declarator(&mut self) -> Result<Declarator> {
        if self.is_next("*") {
            let mut words = Vec::new();
            while ["const", "volatile"].contains(&self.sign(0)) {
                words.push(self.name()?);
            }
            return Ok(Declarator::Pointer(words, Box::new(self.declarator()?)));
        }
        let mut own = if self.sign(0) == "(" && !self.is_type(1) && self.sign(1) != ")" {
            self.at += 1;
            let inside = self.declarator()?;
            self.take(")")?;
            Declarator::Paren(Box::new(inside))
        } else if self.is_name(0) {
            Declarator::Name(self.name()?)
        } else {
            Declarator::Nothing
        };
        loop {
            own = if self.is_next("[") {
                let size = if self.sign(0) == "]" { None } else { Some(Box::new(self.choice()?)) };
                self.take("]")?;
                Declarator::Array(Box::new(own), size)
            } else if self.is_next("(") {
                let (mut all, mut has_dots) = (Vec::new(), false);
                while !self.is_next(")") {
                    ensure!(!has_dots && (all.is_empty() || self.is_next(",")), "a comma is missing");
                    has_dots = self.is_next("...");
                    if !has_dots {
                        all.push(self.type_name()?);
                    }
                }
                Declarator::Function(Box::new(own), Parameters { all, has_dots })
            } else {
                return Ok(own);
            };
        }
    }

    /// A type, with a name when it is a parameter.
    fn type_name(&mut self) -> Result<TypeName> {
        Ok(TypeName { words: self.words()?, declarator: self.declarator()? })
    }

    fn block(&mut self) -> Result<Vec<Statement>> {
        self.take("{")?;
        self.types.push(BTreeSet::new());
        let mut all = Vec::new();
        while !self.is_next("}") {
            all.push(self.statement()?);
        }
        self.types.pop();
        Ok(all)
    }

    fn test(&mut self) -> Result<Expr> {
        self.take("(")?;
        let own = self.expression()?;
        self.take(")")?;
        Ok(own)
    }

    fn statement(&mut self) -> Result<Statement> {
        let word = self.sign(0).to_string();
        if word == "{" {
            return Ok(Statement::Block(self.block()?));
        }
        if self.is_name(0) && self.sign(1) == ":" && word != "default" {
            self.at += 2;
            return Ok(Statement::Label(word, Box::new(self.statement()?)));
        }
        if self.is_type(0) {
            let words = self.words()?;
            return Ok(Statement::Declare(self.declared(words)?));
        }
        let words =
            ["if", "while", "do", "for", "switch", "case", "default", "goto", "break", "continue", "return"];
        self.at += usize::from(words.contains(&&*word) || word == ";");
        let own = match &*word {
            ";" => return Ok(Statement::Nothing),
            "if" => {
                let (test, yes) = (self.test()?, Box::new(self.statement()?));
                let no = if self.is_next("else") { Some(Box::new(self.statement()?)) } else { None };
                return Ok(Statement::If(test, yes, no));
            }
            "while" => return Ok(Statement::While(self.test()?, Box::new(self.statement()?))),
            "do" => {
                let body = Box::new(self.statement()?);
                self.take("while")?;
                Statement::DoWhile(body, self.test()?)
            }
            "for" => {
                self.take("(")?;
                let mut head = [None, None, None];
                for (own, end) in head.iter_mut().zip([";", ";", ")"]) {
                    if self.sign(0) != end {
                        *own = Some(self.expression()?);
                    }
                    self.take(end)?;
                }
                return Ok(Statement::For(head, Box::new(self.statement()?)));
            }
            "switch" => return Ok(Statement::Switch(self.test()?, Box::new(self.statement()?))),
            "case" | "default" => {
                let value = if word == "case" { Some(self.choice()?) } else { None };
                self.take(":")?;
                return Ok(Statement::Case(value, Box::new(self.statement()?)));
            }
            "goto" => Statement::Goto(self.name()?),
            "break" => Statement::Break,
            "continue" => Statement::Continue,
            "return" if self.sign(0) == ";" => Statement::Return(None),
            "return" => Statement::Return(Some(self.expression()?)),
            _ => Statement::Do(self.expression()?),
        };
        self.take(";")?;
        Ok(own)
    }

    fn expression(&mut self) -> Result<Expr> {
        let mut own = self.assignment()?;
        while self.is_next(",") {
            own = Expr::Comma(Box::new(own), Box::new(self.assignment()?));
        }
        Ok(own)
    }

    fn assignment(&mut self) -> Result<Expr> {
        let to = self.choice()?;
        let sign = self.sign(0).to_string();
        if !ASSIGNMENTS.contains(&&*sign) {
            return Ok(to);
        }
        self.at += 1;
        Ok(Expr::Assign(sign, Box::new(to), Box::new(self.assignment()?)))
    }

    fn choice(&mut self) -> Result<Expr> {
        let test = self.binary(0)?;
        if !self.is_next("?") {
            return Ok(test);
        }
        let yes = self.expression()?;
        self.take(":")?;
        Ok(Expr::Choice(Box::new(test), Box::new(yes), Box::new(self.choice()?)))
    }

    fn binary(&mut self, level: usize) -> Result<Expr> {
        let Some(signs) = LEVELS.get(level) else { return self.unary() };
        let mut left = self.binary(level + 1)?;
        while signs.contains(&self.sign(0)) {
            let sign = self.sign(0).to_string();
            self.at += 1;
            left = Expr::Binary(sign, Box::new(left), Box::new(self.binary(level + 1)?));
        }
        Ok(left)
    }

    fn unary(&mut self) -> Result<Expr> {
        let sign = self.sign(0).to_string();
        if ["++", "--", "&", "*", "+", "-", "~", "!"].contains(&&*sign) {
            self.at += 1;
            return Ok(Expr::Before(sign, Box::new(self.unary()?)));
        }
        if sign == "sizeof" {
            self.at += 1;
            if self.sign(0) == "(" && self.is_type(1) {
                self.at += 1;
                let own = self.type_name()?;
                self.take(")")?;
                return Ok(Expr::SizeOfType(own));
            }
            return Ok(Expr::SizeOf(Box::new(self.unary()?)));
        }
        if sign == "(" && self.is_type(1) {
            self.at += 1;
            let to = self.type_name()?;
            self.take(")")?;
            return Ok(Expr::Cast(to, Box::new(self.unary()?)));
        }
        if sign == "va_arg" {
            self.at += 1;
            self.take("(")?;
            let list = self.assignment()?;
            self.take(",")?;
            let of = self.type_name()?;
            self.take(")")?;
            return Ok(Expr::Next(Box::new(list), of));
        }
        let mut own = self.primary()?;
        loop {
            own = if self.is_next("[") {
                let index = self.expression()?;
                self.take("]")?;
                Expr::Index(Box::new(own), Box::new(index))
            } else if self.is_next("(") {
                let mut arguments = Vec::new();
                while !self.is_next(")") {
                    ensure!(arguments.is_empty() || self.is_next(","), "a comma is missing");
                    arguments.push(self.assignment()?);
                }
                Expr::Call(Box::new(own), arguments)
            } else if [".", "->"].contains(&self.sign(0)) {
                let is_arrow = self.sign(0) == "->";
                self.at += 1;
                Expr::Member(Box::new(own), is_arrow, self.name()?)
            } else if ["++", "--"].contains(&self.sign(0)) {
                self.at += 1;
                Expr::After(Box::new(own), self.tokens[self.at - 1].text.clone())
            } else {
                return Ok(own);
            };
        }
    }

    fn primary(&mut self) -> Result<Expr> {
        if self.is_next("(") {
            let inside = self.expression()?;
            self.take(")")?;
            return Ok(Expr::Paren(Box::new(inside)));
        }
        let own = self.tokens.get(self.at).context("it ends too early")?;
        self.at += 1;
        Ok(match own.kind {
            Kind::Name => Expr::Name(own.text.clone()),
            Kind::Number => Expr::Number(own.text.clone()),
            Kind::Quoted if own.text.starts_with('\'') => Expr::Letter(own.text.clone()),
            Kind::Quoted => {
                let mut all = vec![own.text.clone()];
                while let Some(next) = self
                    .tokens
                    .get(self.at)
                    .filter(|next| next.kind == Kind::Quoted && next.text.starts_with('"'))
                {
                    all.push(next.text.clone());
                    self.at += 1;
                }
                Expr::Text(all)
            }
            Kind::Sign => {
                self.at -= 1;
                bail!("an expression is missing")
            }
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::tokens;

    fn read(source: &str) -> Result<Vec<Read>> {
        items(&tokens::read("a.c", source)?)
    }

    /// spec 068 FR8: C is read by its grammar, and gives its own words again.
    #[test]
    fn programs_are_read_by_their_grammar() {
        let source = "typedef unsigned char table_t[4][3]; enum { A, B = 2, }; union u { struct { short x, y; } d; int raw; };\n\
            struct s { unsigned a : 4, b : 2; union u *u; int (*call)(void *, int n, ...); struct s *const next; };\n\
            static const int t[] = { 1, { 2, }, };\n\
            static union u *f(const table_t t, struct s *s, int n) {\n\
              unsigned i = (unsigned)n * sizeof(*s) + sizeof(struct s), *p = &i;\n\
              for (i = 0; i < 4; i++) { if (s->a & 1) continue; else break; }\n\
              do { --*p; } while (n-- > 0 && *p);\n\
              switch (n) { case A: case B + 1: n = i ? 1 : 2, n += 1; default: goto end; }\n\
              while (1) ; end: return n ? \"a\" \"b\" : (union u *)&s->u[1].d.x;\n\
            }";
        let all = read(source).unwrap();
        assert_eq!(all.len(), 6);
        assert_eq!((all[5].from.line, all[5].to.line), (4, 10));
        for wrong in [
            "int f() { return 1 }",
            "int a b;",
            "f(1);",
            "int f() { int; x = ; }",
            "enum { 1 };",
            "int a = {1 2};",
        ] {
            assert!(read(wrong).is_err(), "{wrong}");
        }
    }

    /// spec 068 FR8: what binds more is read first, and constants have values.
    #[test]
    fn constants_have_values() {
        let of = |source: &str| constant(&tokens::read("a.c", source).unwrap());
        for (source, value) in [
            ("1 + 2 * 3 - 4 - 1", 2),
            ("1 << 2 + 1", 8),
            ("(3 | 4) == 7 && !0", 1),
            ("0x10u + 010", 24),
            ("5 / 2 % 2 ? -1 : ~1", -2),
            ("'a' - '\\0'", 97),
        ] {
            assert_eq!(of(source).unwrap(), value, "{source}");
        }
        for wrong in ["1 / 0", "x", "1 2", "f(1)", "1.5"] {
            assert!(of(wrong).is_err(), "{wrong}");
        }
    }
}
