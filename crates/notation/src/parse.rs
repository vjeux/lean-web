//! Reading the notation: tokens to terms (`docs/notation.md`).
//!
//! The grammar needs no lookahead beyond a few tokens and has one reading for every text. In the
//! phrasebook's patterns, `$x` stands for any expression, condition, type or step, `$xs...` for a
//! whole list, and `[[$f]]`, `|$n|`, `~$e~`, `%$i%` for a name.

use anyhow::{Context, Result, bail, ensure};

use crate::lex::{Tok, tokens};
use crate::sorts::signature;
use crate::term::{SEVERAL, Term, UNTRANSCRIBED};

/// Words that can not be an alias: a condition can start with them, or they are values.
const RESERVED: &[&str] = &["not", "if", "is", "this", "NewTarget", "undefined", "null", "true", "false"];

/// Words that can follow an expression, so that the words after a name are not a schema's.
const FOLLOWERS: &[&str] =
    &["and", "or", "is", "then", "else", "has", "contains", "does", "satisfies", "derives", "with", "must"];

/// Words that end a type's name.
const TYPE_ENDS: &[&str] =
    &["and", "or", "then", "else", "except", "from", "for", "with", "satisfies", "skipping", "as", "default"];

/// Numeric comparisons: how they are written, and their name.
pub const COMPARISONS: &[(&str, &str)] =
    &[("<", "lt"), ("<=", "le"), (">", "gt"), (">=", "ge"), ("=", "eq"), ("!=", "ne")];

/// The kinds of completion a type can name.
pub const COMPLETIONS: &[&str] = &["normal", "throw", "return", "break", "continue", "abrupt"];

/// A reader of one line.
pub struct Parser {
    tokens: Vec<Tok>,
    at: usize,
    line: String,
}

/// A name, or `$x` where the name goes. A String value can start with a `$` of its own: `"$&"`.
fn word(text: &str) -> Term {
    match text.strip_prefix('$') {
        Some(name) if name.starts_with(|c: char| c.is_ascii_alphabetic()) => Term::Meta(name.to_string()),
        _ => Term::word(text),
    }
}

impl Parser {
    /// A reader of `line`.
    pub fn new(line: &str) -> Result<Parser> {
        let tokens = tokens(line).with_context(|| format!("in `{line}`"))?;
        Ok(Parser { tokens, at: 0, line: line.to_string() })
    }

    /// Fail unless everything was read.
    pub fn finish(&self) -> Result<()> {
        match self.peek() {
            None => Ok(()),
            Some(tok) => bail!("unexpected {tok:?} in `{}`", self.line),
        }
    }

    /// Whether everything was read.
    pub fn at_end(&self) -> bool {
        self.peek().is_none()
    }

    fn peek(&self) -> Option<&Tok> {
        self.tokens.get(self.at)
    }

    fn peek_at(&self, offset: usize) -> Option<&Tok> {
        self.tokens.get(self.at + offset)
    }

    fn next(&mut self) -> Result<Tok> {
        match self.tokens.get(self.at) {
            Some(tok) => {
                self.at += 1;
                Ok(tok.clone())
            }
            None => bail!("`{}` ends too early", self.line),
        }
    }

    fn is_symbol(&self, symbol: &str) -> bool {
        matches!(self.peek(), Some(Tok::Sym(s)) if *s == symbol)
    }

    /// Whether the next token is the word `name`.
    pub fn is_word(&self, name: &str) -> bool {
        matches!(self.peek(), Some(Tok::Name(n)) if n == name)
    }

    /// Read `symbol` if it is next.
    pub fn take_symbol(&mut self, symbol: &str) -> bool {
        let found = self.is_symbol(symbol);
        self.at += usize::from(found);
        found
    }

    /// Read the word `name` if it is next.
    pub fn take_word(&mut self, name: &str) -> bool {
        let found = self.is_word(name);
        self.at += usize::from(found);
        found
    }

    /// Read `symbol`, or fail.
    pub fn symbol(&mut self, symbol: &str) -> Result<()> {
        match self.take_symbol(symbol) {
            true => Ok(()),
            false => bail!("expected `{symbol}`, found {:?} in `{}`", self.peek(), self.line),
        }
    }

    /// Read the word `name`, or fail.
    pub fn keyword(&mut self, name: &str) -> Result<()> {
        match self.take_word(name) {
            true => Ok(()),
            false => bail!("expected `{name}`, found {:?} in `{}`", self.peek(), self.line),
        }
    }

    /// An alias: a name, or `$x`.
    pub fn alias(&mut self) -> Result<Term> {
        match self.next()? {
            Tok::Name(name) if !RESERVED.contains(&name.as_str()) => Ok(Term::word(name)),
            Tok::Meta(name) => Ok(Term::Meta(name)),
            tok => bail!("expected a name, found {tok:?} in `{}`", self.line),
        }
    }

    /// `[[F]]`
    fn field(&mut self) -> Result<Term> {
        match self.next()? {
            Tok::Field(name) => Ok(word(&name)),
            tok => bail!("expected a field, found {tok:?} in `{}`", self.line),
        }
    }

    /// Items separated by commas up to `close`, or `$xs...` for all of them.
    fn items(&mut self, close: &str, item: impl Fn(&mut Parser) -> Result<Term>) -> Result<Term> {
        if let (Some(Tok::Meta(name)), Some(Tok::Sym("..."))) = (self.peek(), self.peek_at(1)) {
            let name = name.clone();
            self.at += 2;
            self.symbol(close)?;
            return Ok(Term::Meta(name));
        }
        let mut items = Vec::new();
        if !self.take_symbol(close) {
            loop {
                items.push(item(self)?);
                if self.take_symbol(close) {
                    break;
                }
                self.symbol(",")?;
            }
        }
        Ok(Term::List(items))
    }

    /// A field with its value, or a place for both: `[[Key]]: k`, `$a`.
    fn init(&mut self) -> Result<Term> {
        if let (Some(Tok::Meta(name)), Some(Tok::Sym("," | "}"))) = (self.peek(), self.peek_at(1)) {
            let name = name.clone();
            self.at += 1;
            return Ok(Term::Meta(name));
        }
        let field = self.field()?;
        self.symbol(":")?;
        Ok(Term::node("init", vec![field, self.expr()?]))
    }

    /// A row of a table: `key => value`.
    fn entry(&mut self) -> Result<Term> {
        let key = self.expr()?;
        self.symbol("=>")?;
        Ok(Term::node("entry", vec![key, self.expr()?]))
    }

    /// Arguments after an opening parenthesis.
    fn arguments(&mut self) -> Result<Term> {
        self.items(")", Parser::expr)
    }

    /// An expression.
    pub fn expr(&mut self) -> Result<Term> {
        self.binary(&[("+", "add"), ("-", "sub")], |p| {
            p.binary(&[("*", "mul"), ("/", "div"), ("modulo", "modulo")], |p| {
                let base = p.prefix()?;
                match p.take_symbol("^") {
                    true => Ok(primitive("pow", vec![base, p.prefix()?])),
                    false => Ok(base),
                }
            })
        })
    }

    /// Operators of one precedence, read from the left.
    fn binary(
        &mut self,
        operators: &[(&str, &str)],
        operand: impl Fn(&mut Parser) -> Result<Term>,
    ) -> Result<Term> {
        let mut left = operand(self)?;
        'more: loop {
            for (symbol, name) in operators {
                if self.take_symbol(symbol) || self.take_word(symbol) {
                    left = primitive(name, vec![left, operand(self)?]);
                    continue 'more;
                }
            }
            return Ok(left);
        }
    }

    fn prefix(&mut self) -> Result<Term> {
        if self.take_symbol("?") {
            Ok(Term::node("try", vec![self.prefix()?]))
        } else if self.take_symbol("!") {
            Ok(Term::node("bang", vec![self.prefix()?]))
        } else if self.take_symbol("-") {
            Ok(primitive("neg", vec![self.prefix()?]))
        } else {
            self.postfix()
        }
    }

    fn postfix(&mut self) -> Result<Term> {
        let mut base = self.primary()?;
        loop {
            if self.take_symbol(".(") {
                base = Term::node("apply", vec![base, self.arguments()?]);
            } else if self.take_symbol("[") {
                let index = self.expr()?;
                self.symbol("]")?;
                base = Term::node("index", vec![base, index]);
            } else if self.take_symbol(".") {
                base = match self.next()? {
                    Tok::Field(name) => match self.take_symbol("(") {
                        true => Term::node("internal", vec![base, word(&name), self.arguments()?]),
                        false => Term::node("field", vec![base, word(&name)]),
                    },
                    Tok::Name(name) => {
                        self.symbol("(")?;
                        Term::node("method", vec![base, Term::word(name), self.arguments()?])
                    }
                    Tok::Meta(name) => {
                        self.symbol("(")?;
                        Term::node("method", vec![base, Term::Meta(name), self.arguments()?])
                    }
                    tok => bail!("expected a field or a method, found {tok:?} in `{}`", self.line),
                };
            } else {
                return Ok(base);
            }
        }
    }

    fn primary(&mut self) -> Result<Term> {
        let one = |name: &str, text: &str| Ok(Term::node(name, vec![word(text)]));
        match self.next()? {
            Tok::Math(text) => one("math", &text),
            Tok::Number(text) => one("number", &text),
            Tok::BigInt(text) => one("bigint", &text),
            Tok::Str(text) => one("string", &text),
            Tok::Enum(text) => one("enum", &text),
            Tok::Constant(name) if self.peek() == Some(&Tok::Sym("(")) => self.constructor(&name),
            Tok::Constant(text) => one("constant", &text),
            Tok::Intrinsic(text) => one("intrinsic", &text),
            Tok::Text(text) => one("text", &text),
            Tok::Field(text) => one("fieldname", &text),
            Tok::CodeUnit(number, name) => {
                Ok(Term::node("codeunit", vec![Term::word(number), Term::word(name)]))
            }
            Tok::CodePoint(number, name) => {
                Ok(Term::node("codepoint", vec![Term::word(number), Term::word(name)]))
            }
            Tok::Nonterminal(name) => {
                let ordinal = match self.peek() {
                    Some(Tok::Sym("^")) => {
                        self.at += 1;
                        match self.next()? {
                            Tok::Math(n) => n,
                            tok => bail!("expected an occurrence, found {tok:?} in `{}`", self.line),
                        }
                    }
                    _ => String::new(),
                };
                Ok(Term::node("child", vec![word(&name), Term::word(ordinal)]))
            }
            Tok::Prim(name) => {
                self.symbol("(")?;
                Ok(Term::node("prim", vec![Term::word(name), self.arguments()?]))
            }
            Tok::Meta(name) => {
                if self.take_symbol("(") {
                    Ok(Term::node("call", vec![Term::Meta(name), self.arguments()?]))
                } else if self.take_word("of") {
                    self.sdo(Term::Meta(name))
                } else {
                    Ok(Term::Meta(name))
                }
            }
            Tok::MetaAlias(name) => Ok(Term::node("var", vec![Term::Meta(name)])),
            Tok::Sym("(") => {
                let inner = self.expr()?;
                self.symbol(")")?;
                Ok(inner)
            }
            Tok::Sym("«") => {
                let items = self.items("»", Parser::expr)?;
                // `« » of "promises"`: what the standard says that the items of a new list are.
                if items.parts().is_empty()
                    && self.is_word("of")
                    && matches!(self.peek_at(1), Some(Tok::Str(_) | Tok::Meta(_)))
                {
                    self.at += 1;
                    let kind = match self.next()? {
                        Tok::Str(text) => word(&text),
                        Tok::Meta(name) => Term::Meta(name),
                        tok => bail!("expected words, found {tok:?} in `{}`", self.line),
                    };
                    return Ok(Term::node("listof", vec![kind]));
                }
                Ok(Term::node("list", vec![items]))
            }
            Tok::Name(name) => self.named(name),
            // In a fact about rules: the alternative that they are for.
            Tok::Alternative(text) => Ok(Term::node("alternative", vec![word(&text)])),
            tok => bail!("expected an expression, found {tok:?} in `{}`", self.line),
        }
    }

    /// A constructor inside a pattern, with a place for what the notation has no place for: `@var($i)` is an alias, where `$i`
    /// is any expression.
    fn constructor(&mut self, name: &str) -> Result<Term> {
        let sorts = signature(name).with_context(|| format!("no constructor `{name}`"))?;
        self.symbol("(")?;
        let mut args = Vec::new();
        for i in 0..sorts.len() {
            ensure!(i == 0 || self.take_symbol(","), "`{name}` has {} arguments", sorts.len());
            args.push(match self.next()? {
                Tok::Meta(place) => Term::Meta(place),
                tok => bail!("expected a place, found {tok:?} in `{}`", self.line),
            });
        }
        self.symbol(")")?;
        Ok(Term::node(name, args))
    }

    /// An expression that starts with a word.
    fn named(&mut self, name: String) -> Result<Term> {
        match name.as_str() {
            "undefined" | "null" | "true" | "false" => return Ok(Term::node(&name, vec![])),
            "NewTarget" => return Ok(Term::node("newtarget", vec![])),
            "thisNode" => return Ok(Term::node("node", vec![])),
            "symbol" => match self.peek() {
                Some(Tok::Nonterminal(nt)) => {
                    let symbol = Term::node("symbol", vec![word(nt)]);
                    self.at += 1;
                    return Ok(symbol);
                }
                Some(Tok::Text(text)) => {
                    let symbol = Term::node("terminal", vec![word(text)]);
                    self.at += 1;
                    return Ok(symbol);
                }
                // An alias of that name.
                _ => {}
            },
            "algorithm" if matches!(self.peek(), Some(Tok::Str(_))) => {
                if let Tok::Str(name) = self.next()? {
                    return Ok(Term::node("algorithm", vec![word(&name)]));
                }
            }
            "this" => {
                return match self.peek() {
                    Some(Tok::Nonterminal(nt)) => {
                        let node = Term::node("thisnode", vec![word(nt)]);
                        self.at += 1;
                        Ok(node)
                    }
                    _ => Ok(Term::node("this", vec![])),
                };
            }
            // `the r in rs satisfying (c)`, `all r in rs satisfying (c)`
            "the" | "all" if matches!(self.peek_at(1), Some(Tok::Name(n)) if n == "in") => {
                let alias = self.alias()?;
                self.keyword("in")?;
                let list = self.expr()?;
                self.keyword("satisfying")?;
                self.symbol("(")?;
                let condition = self.cond()?;
                self.symbol(")")?;
                let kind = if name == "the" { "find" } else { "filter" };
                return Ok(Term::node(kind, vec![alias, list, condition]));
            }
            "closure" if self.is_symbol("(") => return self.closure(false),
            // `rest()`: a closure with the steps after this one.
            "rest" if self.is_symbol("(") => {
                self.symbol("(")?;
                return Ok(Term::node("rest", vec![self.items(")", Parser::closure_param)?]));
            }
            // `restFrom("fetch")`, `restFrom(3, 6)`: a closure with the steps from the one with this label, or at this place, on.
            "restFrom" if self.is_symbol("(") => {
                self.symbol("(")?;
                return Ok(Term::node("restfrom", vec![self.items(")", Parser::expr)?]));
            }
            // `stepsOf(7)`: the steps under step 7, or the closure that it makes.
            "stepsOf" if self.is_symbol("(") => {
                self.symbol("(")?;
                return Ok(Term::node("stepsof", vec![self.items(")", Parser::expr)?]));
            }
            "steps" if self.is_symbol("(") => {
                self.symbol("(")?;
                // `steps(given x, y: s; t)`
                let params = match self.take_word("given") {
                    true => self.items(":", Parser::closure_param)?,
                    false => Term::List(vec![]),
                };
                let steps = match self.steps()? {
                    Term::Node("steps", mut parts) => parts.remove(0),
                    one => Term::List(vec![one]),
                };
                self.symbol(")")?;
                return Ok(inline(steps, params));
            }
            "new" if matches!(self.peek(), Some(Tok::Name(_))) => {
                let mut words = Vec::new();
                while let Some(Tok::Name(word)) = self.peek() {
                    words.push(word.clone());
                    self.at += 1;
                }
                self.symbol("{")?;
                let fields = self.items("}", Parser::init)?;
                return Ok(Term::node("new", vec![Term::word(words.join(" ")), fields]));
            }
            "job" if self.is_word("closure") => return self.closure(true),
            // `table (k => v, …)[x]`: what stands beside `x`.
            "table" if self.is_symbol("(") => {
                self.symbol("(")?;
                let rows = self.items(")", Parser::entry)?;
                self.symbol("[")?;
                let key = self.expr()?;
                self.symbol("]")?;
                return Ok(Term::node("lookup", vec![rows, key]));
            }
            _ => {}
        }
        if self.take_symbol("(") {
            return Ok(Term::node("call", vec![Term::word(name), self.arguments()?]));
        }
        if self.take_word("of") {
            return self.sdo(Term::word(name));
        }
        // A Record: the words of its schema, then its fields.
        let mut words = 0;
        loop {
            match (self.peek_at(words), self.peek_at(words + 1)) {
                (Some(Tok::Name(name)), _) if !FOLLOWERS.contains(&name.as_str()) => words += 1,
                // `Year-Week Record`
                (Some(Tok::Sym("-")), Some(Tok::Name(_))) => words += 2,
                _ => break,
            }
        }
        if matches!(self.peek_at(words), Some(Tok::Sym("{"))) {
            let mut schema = name;
            for _ in 0..words {
                match self.next()? {
                    Tok::Name(more) if schema.ends_with('-') => schema += &more,
                    Tok::Name(more) => schema = format!("{schema} {more}"),
                    Tok::Sym(joint) => schema += joint,
                    other => bail!("no part of a schema: {other:?}"),
                }
            }
            self.symbol("{")?;
            let fields = self.items("}", Parser::init)?;
            return Ok(Term::node("record", vec![Term::word(schema), fields]));
        }
        if RESERVED.contains(&name.as_str()) {
            bail!("`{name}` can not be an alias in `{}`", self.line);
        }
        Ok(Term::node("var", vec![Term::word(name)]))
    }

    /// What follows `Name of`.
    fn sdo(&mut self, name: Term) -> Result<Term> {
        let node = self.postfix()?;
        // `index of a style sheet { … }` would be an operation `index` of a Record `a style sheet`, which nobody means.
        ensure!(
            !node.is("record"),
            "the name of a Record can't have `of` in it, for that calls an operation, in `{}`",
            self.line
        );
        let arguments = match self.take_word("with") {
            true => {
                self.symbol("(")?;
                self.arguments()?
            }
            false => Term::List(vec![]),
        };
        Ok(Term::node("sdo", vec![name, node, arguments]))
    }

    /// `closure(_a_, rest _b_) captures (_c_)`; its steps are the lines under it.
    fn closure(&mut self, job: bool) -> Result<Term> {
        if job {
            self.keyword("closure")?;
        }
        self.symbol("(")?;
        let params = self.items(")", Parser::closure_param)?;
        let captures = match self.take_word("captures") {
            true => {
                self.symbol("(")?;
                self.items(")", Parser::alias)?
            }
            false => Term::List(vec![]),
        };
        Ok(Term::node(if job { "jobclosure" } else { "closure" }, vec![params, captures]))
    }

    fn closure_param(&mut self) -> Result<Term> {
        let mode = match self.peek() {
            Some(Tok::Name(n)) if matches!(n.as_str(), "optional" | "rest") => {
                let mode = n.clone();
                self.at += 1;
                mode
            }
            _ => "required".to_string(),
        };
        Ok(Term::node("param", vec![Term::word(mode), self.alias()?]))
    }

    /// A condition.
    pub fn cond(&mut self) -> Result<Term> {
        self.joined("or", |p| p.joined("and", Parser::single_cond))
    }

    /// `a and b and c`, as one list; or `$xs...` joined the same way.
    fn joined(&mut self, word: &str, item: impl Fn(&mut Parser) -> Result<Term>) -> Result<Term> {
        let first = item(self)?;
        if !self.is_word(word) {
            return Ok(first);
        }
        let mut items = vec![first];
        while self.take_word(word) {
            items.push(item(self)?);
        }
        Ok(Term::node(word, vec![Term::List(items)]))
    }

    fn single_cond(&mut self) -> Result<Term> {
        if self.take_word("not") {
            return Ok(not(self.single_cond()?));
        }
        // `@or($cs)` inside a pattern: conditions as many as the words have.
        if let (Some(Tok::Constant(name)), Some(Tok::Sym("("))) = (self.peek(), self.peek_at(1))
            && matches!(name.as_str(), "or" | "and")
        {
            let name = name.clone();
            self.at += 1;
            return self.constructor(&name);
        }
        if self.take_word("if") {
            let premise = self.cond()?;
            self.keyword("then")?;
            return Ok(Term::node("implies", vec![premise, self.cond()?]));
        }
        let exactly = self.is_word("exactly") && matches!(self.peek_at(3), Some(Tok::Name(n)) if n == "in");
        if exactly {
            // `exactly one x in xs satisfies (c)`
            self.at += 1;
        }
        for quantifier in ["some", "every", "one"] {
            if self.is_word(quantifier) && matches!(self.peek_at(2), Some(Tok::Name(n)) if n == "in") {
                self.at += 1;
                let alias = self.alias()?;
                self.keyword("in")?;
                let list = self.expr()?;
                self.keyword("satisfies")?;
                self.symbol("(")?;
                let condition = self.cond()?;
                self.symbol(")")?;
                return Ok(Term::node(quantifier, vec![alias, list, condition]));
            }
        }
        if self.is_symbol("(") {
            // A condition in parentheses, or an expression that starts with one.
            let start = self.at;
            self.at += 1;
            if let Ok(inner) = self.cond()
                && self.take_symbol(")")
                && self.ends_condition()
            {
                return Ok(inner);
            }
            self.at = start;
        }
        if let Some(Tok::Meta(name)) = self.peek() {
            let name = name.clone();
            self.at += 1;
            if self.ends_condition() {
                return Ok(Term::Meta(name));
            }
            self.at -= 1;
        }
        let subject = self.expr()?;
        self.relation(subject)
    }

    /// Whether a condition can end here.
    fn ends_condition(&self) -> bool {
        match self.peek() {
            None => true,
            Some(Tok::Name(n)) => matches!(n.as_str(), "and" | "or" | "then" | "do"),
            Some(Tok::Sym(s)) => matches!(*s, ")" | ":"),
            Some(_) => false,
        }
    }

    /// What a condition says about `subject`.
    fn relation(&mut self, subject: Term) -> Result<Term> {
        for (symbol, name) in COMPARISONS {
            if self.take_symbol(symbol) {
                return Ok(Term::node("compare", vec![Term::word(*name), subject, self.expr()?]));
            }
        }
        if self.take_word("is") {
            let negative = self.take_word("not");
            let condition = if self.take_word("present") {
                Term::node("present", vec![subject])
            } else if self.take_word("a") || self.take_word("an") {
                Term::node("isa", vec![subject, self.simple_type()?])
            } else if self.is_word("one") && matches!(self.peek_at(1), Some(Tok::Name(n)) if n == "of") {
                self.at += 2;
                self.symbol("(")?;
                Term::node("isoneof", vec![subject, self.arguments()?])
            } else {
                Term::node("is", vec![subject, self.expr()?])
            };
            return Ok(if negative { not(condition) } else { condition });
        }
        if self.take_word("has") {
            let negative = self.take_word("no");
            let condition = if self.take_word("field") {
                Term::node("hasfield", vec![subject, self.field()?])
            } else if self.take_word("slot") {
                Term::node("hasslot", vec![subject, self.field()?])
            } else {
                self.keyword("method")?;
                Term::node("hasmethod", vec![subject, self.field()?])
            };
            return Ok(if negative { not(condition) } else { condition });
        }
        if self.take_word("contains") {
            return Ok(Term::node("contains", vec![subject, self.expr()?]));
        }
        if self.take_word("does") {
            self.keyword("not")?;
            self.keyword("contain")?;
            return Ok(not(Term::node("contains", vec![subject, self.expr()?])));
        }
        if self.take_word("derives") {
            let mut alternatives = Vec::new();
            loop {
                match self.next()? {
                    Tok::Alternative(text) => alternatives.push(Term::word(text)),
                    Tok::Meta(name) => {
                        self.symbol("...")?;
                        return Ok(Term::node("derives", vec![subject, Term::Meta(name)]));
                    }
                    tok => bail!("expected `⟨…⟩`, found {tok:?} in `{}`", self.line),
                }
                if !self.take_symbol(",") {
                    return Ok(Term::node("derives", vec![subject, Term::List(alternatives)]));
                }
            }
        }
        match subject {
            Term::Node("prim", args) => Ok(Term::node("pred", args)),
            _ => bail!("expected a condition, found {:?} in `{}`", self.peek(), self.line),
        }
    }

    /// A type: one or more alternatives.
    pub fn ty(&mut self) -> Result<Term> {
        let first = self.simple_type()?;
        if !self.is_symbol("|") {
            return Ok(first);
        }
        let mut types = vec![first];
        while self.take_symbol("|") {
            types.push(self.simple_type()?);
        }
        // What a value is at first is said of all of them together, and behind the last one it would be lost.
        ensure!(
            !types.iter().any(|one| one.is("tdefault")),
            "a default for one of several types: put these in parentheses, `(a | b) default c`, in `{}`",
            self.line
        );
        Ok(Term::node("teither", vec![Term::List(types)]))
    }

    fn simple_type(&mut self) -> Result<Term> {
        let mut ty = self.base_type()?;
        loop {
            if self.take_word("except") {
                ty = Term::node("texcept", vec![ty, self.base_type()?]);
            } else if self.is_word("from") && matches!(self.peek_at(1), Some(Tok::Field(_) | Tok::Sym("[[")))
            {
                self.at += 1;
                ty = Term::node("tfrom", vec![ty, self.field()?]);
            } else if self.take_word("from") {
                let low = self.prefix()?;
                self.keyword("to")?;
                let kind = if self.take_word("below") { "tbelow" } else { "tinterval" };
                ty = Term::node(kind, vec![ty, low, self.prefix()?]);
            } else if self.take_word("default") {
                ty = Term::node("tdefault", vec![ty, self.prefix()?]);
            } else {
                return Ok(ty);
            }
        }
    }

    fn base_type(&mut self) -> Result<Term> {
        if self.take_symbol("(") {
            let inner = self.ty()?;
            self.symbol(")")?;
            return Ok(inner);
        }
        match self.peek() {
            Some(Tok::Nonterminal(name)) => {
                let ty = Term::node("tnode", vec![word(name)]);
                self.at += 1;
                return Ok(ty);
            }
            Some(Tok::Meta(name)) => {
                let ty = Term::Meta(name.clone());
                self.at += 1;
                return Ok(ty);
            }
            Some(Tok::Name(name)) => {
                let name = name.clone();
                if matches!(name.as_str(), "undefined" | "null" | "true" | "false") {
                    return Ok(Term::node("tvalue", vec![self.primary()?]));
                }
                if COMPLETIONS.contains(&name.as_str()) {
                    self.at += 1;
                    let content = match self.take_symbol("(") {
                        true => {
                            let content = self.ty()?;
                            self.symbol(")")?;
                            content
                        }
                        false => Term::node("tany", vec![]),
                    };
                    return Ok(Term::node("tcompletion", vec![Term::word(name), content]));
                }
                let of = |p: &Parser, at: usize| matches!(p.peek_at(at), Some(Tok::Name(n)) if n == "of");
                if name == "List" && of(self, 1) {
                    self.at += 2;
                    return Ok(Term::node("tlist", vec![self.base_type()?]));
                }
                // `one of #tableColumn(~table-…~, "Styles")`: one of the values that a table lists.
                if name == "one" && of(self, 1) {
                    self.at += 2;
                    return Ok(Term::node("tamong", vec![self.prefix()?]));
                }
                if name == "nonempty" && of(self, 2) {
                    self.at += 3;
                    return Ok(Term::node("tnonempty", vec![self.base_type()?]));
                }
                if name == "anything" {
                    self.at += 1;
                    return Ok(Term::node("tany", vec![]));
                }
                if name == "closure" && matches!(self.peek_at(1), Some(Tok::Sym("("))) {
                    self.at += 2;
                    let params = self.items(")", Parser::ty)?;
                    self.symbol(":")?;
                    return Ok(Term::node("tclosure", vec![params, self.base_type()?]));
                }
                if name == "Record" && matches!(self.peek_at(1), Some(Tok::Sym("{"))) {
                    self.at += 2;
                    let fields = self.items("}", |p| {
                        let field = p.field()?;
                        p.symbol(":")?;
                        Ok(Term::node("tfield", vec![field, p.ty()?]))
                    })?;
                    return Ok(Term::node("trecord", vec![fields]));
                }
                let mut words = Vec::new();
                while let Some(Tok::Name(more)) = self.peek()
                    && !TYPE_ENDS.contains(&more.as_str())
                {
                    words.push(more.clone());
                    self.at += 1;
                    // `Year-Week Record`, `Temporal.PlainDate`
                    while let (Some(Tok::Sym(joint @ ("-" | "."))), Some(Tok::Name(more))) =
                        (self.peek(), self.peek_at(1))
                    {
                        let last = words.last_mut().expect("just pushed");
                        *last += &format!("{joint}{more}");
                        self.at += 2;
                    }
                }
                if self.is_word("with") && matches!(self.peek_at(1), Some(Tok::Name(n)) if n == "slot") {
                    self.at += 2;
                    let slot = self.field()?;
                    return Ok(Term::node("tslot", vec![Term::word(words.join(" ")), slot]));
                }
                if words.is_empty() {
                    bail!("expected a type, found `{name}` in `{}`", self.line);
                }
                return Ok(Term::node("tname", vec![Term::word(words.join(" "))]));
            }
            _ => {}
        }
        Ok(Term::node("tvalue", vec![self.prefix()?]))
    }

    /// A parameter of a header: `_x_: T`, `optional _x_: T`, `rest _x_: T`; the type can be left out. What an optional one is
    /// when nothing is given can come after it: `optional _x_ = false`, “an optional boolean _x_ (default false)”.
    pub fn param(&mut self) -> Result<Term> {
        let Term::Node(_, mut parts) = self.closure_param()? else { unreachable!("a parameter is a node") };
        parts.push(match self.take_symbol(":") {
            true => self.ty()?,
            false => Term::node("tany", vec![]),
        });
        if self.take_symbol("=") {
            ensure!(
                parts[0].text() == "optional",
                "only an optional parameter has a default, in `{}`",
                self.line
            );
            parts.push(self.expr()?);
        }
        Ok(Term::node("param", parts))
    }

    /// The parameters of a header, after the opening parenthesis.
    pub fn params(&mut self) -> Result<Term> {
        self.items(")", Parser::param)
    }

    /// The step a line states, and whether steps follow under it.
    pub fn line(&mut self) -> Result<(Term, bool)> {
        let line = self.line_start()?;
        self.finish()?;
        Ok(line)
    }

    fn line_start(&mut self) -> Result<(Term, bool)> {
        for (name, block, inline) in [("if", "if", "ifthen"), ("else if", "elseif", "elseifthen")] {
            let mut words = name.split(' ');
            let first = words.next().expect("a keyword");
            let second = words.next();
            let next_is = |p: &Parser, w: &str| matches!(p.peek_at(1), Some(Tok::Name(n)) if n == w);
            if !self.is_word(first) || second.is_some_and(|w| !next_is(self, w)) {
                continue;
            }
            self.at += name.split(' ').count();
            if first == "if" && second.is_none() {
                // `if Op(x) throws e then`: the steps for an exception, which `e` holds.
                let start = self.at;
                if let Ok(call) = self.expr()
                    && self.take_word("throws")
                {
                    let alias = self.alias()?;
                    self.keyword("then")?;
                    return Ok((Term::node("ifthrows", vec![call, alias]), true));
                }
                self.at = start;
            }
            let condition = self.cond()?;
            self.keyword("then")?;
            if self.at_end() {
                return Ok((Term::node(block, vec![condition]), true));
            }
            // “If _c_, for each _x_ of _xs_:” has the steps of the loop under it.
            if self.is_word("for") {
                let (step, opens) = self.line_start()?;
                return Ok((Term::node(inline, vec![condition, step]), opens));
            }
            let step = self.steps()?;
            if self.take_word("and") {
                // `if c then s and then`: a step on the line, and more steps under it.
                self.keyword("then")?;
                let goes_on = if first == "if" { "ifgoeson" } else { "elseifgoeson" };
                return Ok((Term::node(goes_on, vec![condition, step]), true));
            }
            if self.take_word("else") {
                let whole = Term::node("ifthenelse", vec![condition, step, self.steps()?]);
                // “Otherwise, _x_ is the second. Return it if it is there, and if not, return _y_.”
                let line = if second.is_none() { whole } else { Term::node("elsedo", vec![whole]) };
                return Ok((line, false));
            }
            // “If _c_, then queue a task to run the following steps:” has the steps of the closure under it.
            let opens = closure_of(&step).is_some();
            return Ok((Term::node(inline, vec![condition, step]), opens));
        }
        if self.take_word("else") {
            if self.at_end() {
                return Ok((Term::node("else", vec![]), true));
            }
            if self.is_word("for") {
                let (step, opens) = self.line_start()?;
                return Ok((Term::node("elsedo", vec![step]), opens));
            }
            let step = self.steps()?;
            let opens = closure_of(&step).is_some();
            return Ok((Term::node("elsedo", vec![step]), opens));
        }
        if self.is_word("earlier") && matches!(self.peek_at(1), Some(Tok::Name(n)) if n == "set") {
            // `earlier set x = e`: what a paragraph behind some steps says of a value that one of them gave (`before.rs`).
            self.at += 1;
            return Ok((Term::node("earlier", vec![self.steps()?]), false));
        }
        if self.is_word("abort") && matches!(self.peek_at(1), Some(Tok::Name(n)) if n == "when") {
            // `abort when c`: the steps under it, with a test in front of each that ends them (Infra §3.7).
            self.at += 2;
            return Ok((Term::node("abortwhen", vec![self.cond()?]), true));
        }
        for (word, name) in [("while", "while"), ("until", "until")] {
            if self.take_word(word) {
                let condition = self.cond()?;
                if name == "while" && self.take_word("do") {
                    return Ok((Term::node("whiledo", vec![condition, self.steps()?]), false));
                }
                return Ok((Term::node(name, vec![condition]), true));
            }
        }
        // `by type of x in ~table-…~`, with a `case Boolean` under it for each row of the table.
        if self.is_word("by") && matches!(self.peek_at(1), Some(Tok::Name(n)) if n == "type") {
            self.at += 2;
            self.keyword("of")?;
            let of = self.expr()?;
            self.keyword("in")?;
            return Ok((Term::node("bytype", vec![of, self.expr()?]), true));
        }
        if self.is_word("case")
            && let (Some(Tok::Name(name)), None) = (self.peek_at(1), self.peek_at(2))
        {
            let case = Term::node("case", vec![word(name)]);
            self.at += 2;
            return Ok((case, true));
        }
        if self.is_word("landing") && self.peek_at(1).is_none() {
            // “Return: at this point _completion_ will be set …:” (Web IDL §3.11), with the steps from there on.
            self.at += 1;
            return Ok((Term::node("landing", vec![]), true));
        }
        if self.is_word("in") && matches!(self.peek_at(1), Some(Tok::Name(n)) if n == "one") {
            self.at += 2;
            self.keyword("step")?;
            return Ok((Term::node(SEVERAL, vec![]), true));
        }
        if self.is_word("in") && matches!(self.peek_at(1), Some(Tok::Name(n)) if n == "parts") {
            // A step that says nothing itself: “Switch on _x_:”, with the cases under it.
            self.at += 2;
            return Ok((Term::node("parts", vec![]), true));
        }
        if self.is_word("in") && matches!(self.peek_at(1), Some(Tok::Name(n)) if n == "any") {
            self.at += 2;
            self.keyword("order")?;
            return Ok((Term::node("anyorder", vec![]), true));
        }
        if self.is_word("repeat") && matches!(self.peek_at(1), Some(Tok::Name(n)) if n == "followed") {
            // `repeat followed by if c then break else s`: what is on the line happens after each round. A `continue` goes past it.
            self.at += 2;
            self.keyword("by")?;
            let (after, opens) = self.line_start()?;
            ensure!(!opens, "steps under what follows each round");
            return Ok((Term::node("repeatwith", vec![after]), true));
        }
        if self.is_word("repeat") && self.peek_at(1).is_none() {
            self.at += 1;
            return Ok((Term::node("repeat", vec![]), true));
        }
        if self.is_word("for") && matches!(self.peek_at(1), Some(Tok::Name(n)) if n == "each") {
            self.at += 2;
            // `for each tuple (a, b) in xs`: tuples of two, which are Lists and no entries of a map. `for each tuple in xs` is a loop whose item is called so.
            let is_tuple = matches!(self.peek_at(1), Some(Tok::Sym("("))) && self.take_word("tuple");
            if self.take_symbol("(") {
                // `for each (key, value) in map`
                let key = self.alias()?;
                self.symbol(",")?;
                let value = self.alias()?;
                if is_tuple || self.is_symbol(",") {
                    // `for each (a, b, c) in xs`: tuples of three or more, which no map has.
                    let mut names = vec![key, value];
                    while self.take_symbol(",") {
                        names.push(self.alias()?);
                    }
                    self.symbol(")")?;
                    self.keyword("in")?;
                    return Ok((Term::node("foreachtuple", vec![Term::List(names), self.expr()?]), true));
                }
                self.symbol(")")?;
                self.keyword("in")?;
                return Ok((Term::node("foreachpair", vec![key, value, self.expr()?]), true));
            }
            let alias = self.alias()?;
            self.keyword("in")?;
            let list = self.expr()?;
            if self.take_word("with") {
                // `for each x in xs with the next at i`: the place of the item after this one, which a step can move.
                for word in ["the", "next", "at"] {
                    self.keyword(word)?;
                }
                return Ok((Term::node("foreachat", vec![alias, list, self.alias()?]), true));
            }
            if self.take_word("satisfying") {
                self.symbol("(")?;
                let condition = self.cond()?;
                self.symbol(")")?;
                return Ok((Term::node("foreachif", vec![alias, list, condition]), true));
            }
            if self.take_word("do") {
                // “For each _x_ of _xs_, if …, then …”
                let step = match self.is_word("if") {
                    true => self.line_start()?.0,
                    false => self.steps()?,
                };
                // “perform the start an idle period algorithm for _win_ with the following step:” (HTML §8.1.7.3)
                let opens = closure_of(&step).is_some();
                return Ok((Term::node("foreachdo", vec![alias, list, step]), opens));
            }
            return Ok((Term::node("foreach", vec![alias, list]), true));
        }
        if self.is_word("catch") && matches!(self.peek_at(2), Some(Tok::Name(n)) if n == "of") {
            // `catch E of result`: what the steps above returned is the result, unless it is an exception.
            self.at += 1;
            let alias = self.alias()?;
            self.keyword("of")?;
            return Ok((Term::node("catch", vec![alias, self.alias()?]), true));
        }
        if self.is_word(UNTRANSCRIBED) && self.peek_at(1).is_none() {
            self.at += 1;
            return Ok((Term::node(UNTRANSCRIBED, vec![]), false));
        }
        let step = self.steps()?;
        if self.is_word("and")
            && matches!(self.peek_at(1), Some(Tok::Name(n)) if n == "then")
            && self.peek_at(2).is_none()
        {
            // `s and then`: what the line says comes first, and then the steps under it.
            self.at += 2;
            return Ok((Term::node("goeson", vec![step]), true));
        }
        let opens = closure_of(&step).is_some();
        Ok((step, opens))
    }

    /// An early error rule.
    fn error(&mut self) -> Result<Term> {
        if self.is_word("error") && matches!(self.peek_at(1), Some(Tok::Name(n)) if n == "if") {
            self.at += 2;
            return Ok(Term::node("error", vec![self.cond()?]));
        }
        if self.take_word("when") {
            let condition = self.cond()?;
            self.symbol(":")?;
            return Ok(Term::node("when", vec![condition, self.error()?]));
        }
        if let (Some(Tok::Meta(name)), None) = (self.peek(), self.peek_at(1)) {
            let name = name.clone();
            self.at += 1;
            return Ok(Term::Meta(name));
        }
        if self.is_word(UNTRANSCRIBED) && self.peek_at(1).is_none() {
            self.at += 1;
            return Ok(Term::node(UNTRANSCRIBED, vec![]));
        }
        if self.is_word("rules")
            && let Some(Tok::Alternative(_) | Tok::Meta(_)) = self.peek_at(2)
        {
            let alternative = match self.peek_at(2) {
                Some(Tok::Alternative(text)) => word(text),
                Some(Tok::Meta(name)) => Term::Meta(name.clone()),
                _ => bail!("an alternative expected in `{}`", self.line),
            };
            let rules = Term::node("rulesof", vec![alternative]);
            self.at += 1;
            self.keyword("of")?;
            self.at += 1;
            return Ok(rules);
        }
        let node = self.expr()?;
        self.keyword("must")?;
        self.keyword("cover")?;
        match self.next()? {
            Tok::Nonterminal(nt) => Ok(Term::node("mustcover", vec![node, word(&nt)])),
            tok => bail!("expected a nonterminal, found {tok:?} in `{}`", self.line),
        }
    }

    /// One simple step, or several separated by `;`.
    fn steps(&mut self) -> Result<Term> {
        // “If _a_ is _b_, then return equal if …, before if …”: an “if” in another one, whose “else” is its own.
        if self.is_word("if") {
            let (step, opens) = self.line_start()?;
            ensure!(!opens, "an “if” with steps under it on the line of another one");
            return Ok(step);
        }
        let first = self.step()?;
        if !self.is_symbol(";") {
            return Ok(first);
        }
        let mut steps = vec![first];
        while self.take_symbol(";") {
            // `if x is ~failure~ then return x; let (a, b) = x` has both steps under the condition: the second is for `else`.
            ensure!(
                !steps.last().is_some_and(leaves),
                "nothing runs after a step that leaves, in `{}`",
                self.line
            );
            // `let x = f(); if x is ~empty~ then return y`: an “if” can only be the last one.
            if self.is_word("if") {
                let (last, opens) = self.line_start()?;
                ensure!(!opens, "an “if” with steps under it after `;`");
                steps.push(last);
                break;
            }
            steps.push(self.step()?);
        }
        Ok(Term::node("steps", vec![Term::List(steps)]))
    }

    fn step(&mut self) -> Result<Term> {
        match self.next()? {
            Tok::Name(word) => match word.as_str() {
                "let" => {
                    if self.take_symbol("(") {
                        let names = self.items(")", Parser::alias)?;
                        self.symbol("=")?;
                        return Ok(Term::node("lets", vec![names, self.expr()?]));
                    }
                    let name = self.alias()?;
                    self.symbol("=")?;
                    let value = self.expr()?;
                    if self.take_word("or") {
                        // `let x = Op(y) or jump to "return" with completion`
                        self.keyword("jump")?;
                        self.keyword("to")?;
                        let label = match self.next()? {
                            Tok::Str(label) => Term::word(label),
                            tok => bail!("expected the label of a step, found {tok:?} in `{}`", self.line),
                        };
                        self.keyword("with")?;
                        return Ok(Term::node("letorjump", vec![name, value, self.alias()?, label]));
                    }
                    Ok(Term::node("let", vec![name, value]))
                }
                "set" => {
                    let target = self.postfix()?;
                    self.symbol("=")?;
                    Ok(Term::node("set", vec![target, self.expr()?]))
                }
                "return" => Ok(Term::node("return", vec![self.expr()?])),
                "perform" => Ok(Term::node("perform", vec![self.expr()?])),
                "assert" => match self.peek() {
                    Some(Tok::Str(text)) if self.peek_at(1).is_none() => {
                        let claim = Term::node("claim", vec![word_of_note(text)]);
                        self.at += 1;
                        Ok(claim)
                    }
                    _ => Ok(Term::node("assert", vec![self.cond()?])),
                },
                "throw" => Ok(Term::node("throw", vec![self.alias()?])),
                "jump" => {
                    self.keyword("to")?;
                    match self.next()? {
                        Tok::Str(label) => Ok(Term::node("jumpto", vec![Term::word(label)])),
                        tok => bail!("expected the label of a step, found {tok:?} in `{}`", self.line),
                    }
                }
                "break" | "continue" => Ok(Term::node(&word, vec![])),
                "note" => match self.next()? {
                    Tok::Str(text) => Ok(Term::node("note", vec![word_of_note(&text)])),
                    tok => bail!("expected the note's text, found {tok:?} in `{}`", self.line),
                },
                _ if self.take_symbol("(") => {
                    Ok(Term::node("expand", vec![Term::word(word), self.arguments()?]))
                }
                _ => bail!("no step starts with `{word}` in `{}`", self.line),
            },
            Tok::Prim(name) => {
                self.symbol("(")?;
                Ok(Term::node("act", vec![Term::word(name), self.arguments()?]))
            }
            Tok::Meta(name) if self.is_symbol("(") => {
                self.at += 1;
                Ok(Term::node("expand", vec![Term::Meta(name), self.arguments()?]))
            }
            Tok::Meta(name) => Ok(Term::Meta(name)),
            tok => bail!("expected a step, found {tok:?} in `{}`", self.line),
        }
    }
}

/// Whether nothing runs after a step, on the same line.
pub fn leaves(step: &Term) -> bool {
    matches!(step, Term::Node("return" | "throw" | "jumpto" | "break" | "continue", _))
}

/// The text of a note, with `\"` for `"` undone.
fn word_of_note(text: &str) -> Term {
    word(&text.replace("\\\"", "\""))
}

/// A primitive that gives a value.
pub fn primitive(name: &str, args: Vec<Term>) -> Term {
    Term::node("prim", vec![Term::word(name), Term::List(args)])
}

/// A negated condition.
fn not(condition: Term) -> Term {
    Term::node("not", vec![condition])
}

/// The closure at the end of a step, whose steps are the lines under it.
pub fn closure_of(term: &Term) -> Option<&Term> {
    match term {
        Term::Node("closure" | "jobclosure", _) => Some(term),
        Term::Node(_, parts) | Term::List(parts) => parts.iter().rev().find_map(closure_of),
        Term::Word(_) | Term::Meta(_) => None,
    }
}

/// A closure whose steps are on the line.
pub fn inline(steps: Term, params: Term) -> Term {
    Term::node("inline", vec![steps, Term::List(vec![]), params])
}

/// An expression, from text.
pub fn expr(text: &str) -> Result<Term> {
    let mut parser = Parser::new(text)?;
    let term = parser.expr()?;
    parser.finish()?;
    Ok(term)
}

/// A condition, from text.
pub fn cond(text: &str) -> Result<Term> {
    let mut parser = Parser::new(text)?;
    let term = parser.cond()?;
    parser.finish()?;
    Ok(term)
}

/// A type, from text.
pub fn ty(text: &str) -> Result<Term> {
    let mut parser = Parser::new(text)?;
    let term = parser.ty()?;
    parser.finish()?;
    Ok(term)
}

/// A kind of Abstract Closure, from text: `Matcher(MatchState, MatcherContinuation): MatchState | ~failure~`.
pub fn closure_kind(text: &str) -> Result<Term> {
    let (name, rest) = text.split_once('(').with_context(|| format!("no parameters in `{text}`"))?;
    let mut parser = Parser::new(rest)?;
    let params = parser.items(")", Parser::ty)?;
    parser.symbol(":")?;
    let term = Term::node("closurekind", vec![Term::word(name), params, parser.ty()?]);
    parser.finish()?;
    Ok(term)
}

/// A step, from the text of its line, and whether steps follow under it.
pub fn line(text: &str) -> Result<(Term, bool)> {
    Parser::new(text)?.line()
}

/// An early error rule, from text: `error if c`, `X must cover |N|`, `when c: rule`.
pub fn error(text: &str) -> Result<Term> {
    let mut parser = Parser::new(text)?;
    let term = parser.error()?;
    parser.finish()?;
    Ok(term)
}

/// A field of a Record with its value, from text: `[[F]]: _v_`.
pub fn field_init(text: &str) -> Result<Term> {
    let mut parser = Parser::new(text)?;
    let field = parser.field()?;
    parser.symbol(":")?;
    let term = Term::node("init", vec![field, parser.expr()?]);
    parser.finish()?;
    Ok(term)
}

/// A field of a Record type with its type, from text: `[[F]]: T`.
pub fn field_type(text: &str) -> Result<Term> {
    let mut parser = Parser::new(text)?;
    let field = parser.field()?;
    parser.symbol(":")?;
    let term = Term::node("tfield", vec![field, parser.ty()?]);
    parser.finish()?;
    Ok(term)
}

/// What is said about an object, a function or a property, from text: `prototype(%Object%)`.
pub fn fact(text: &str) -> Result<Term> {
    // `#has(~join-of-a-cycle~)`: only a profile with this correction has the property.
    if text.starts_with("#has(") {
        return cond(text);
    }
    let mut parser = Parser::new(text)?;
    let kind = match parser.next()? {
        Tok::Name(kind) => Term::word(kind),
        tok => bail!("expected what is said, found {tok:?} in `{text}`"),
    };
    parser.symbol("(")?;
    let term = Term::node("fact", vec![kind, parser.arguments()?]);
    parser.finish()?;
    Ok(term)
}

/// A row of a table, from text: `` `b` => 0x0008 ``, or more cells or one.
pub fn row(text: &str) -> Result<Term> {
    let mut parser = Parser::new(text)?;
    let mut cells = vec![parser.expr()?];
    while parser.take_symbol("=>") {
        cells.push(parser.expr()?);
    }
    parser.finish()?;
    Ok(Term::node("row", cells))
}

/// A member of a Record, an object or an interface, from text: `[[Value]] for ~field~, ~method~: language value`. Then the row of its
/// table: its name, and the cells behind it when it has some: `[[Era]]: String => "era"`.
pub fn member(text: &str) -> Result<(Term, Term)> {
    let mut parser = Parser::new(text)?;
    let name = parser.primary()?;
    let mut only = Vec::new();
    if parser.take_word("for") {
        only.push(parser.primary()?);
        while parser.take_symbol(",") {
            only.push(parser.primary()?);
        }
    }
    let of = match parser.take_symbol(":") {
        true => parser.ty()?,
        false => Term::node("tany", vec![]),
    };
    let mut cells = vec![name.clone()];
    while parser.take_symbol("=>") {
        cells.push(parser.expr()?);
    }
    parser.finish()?;
    Ok((Term::node("member", vec![name, of, Term::List(only)]), Term::node("row", cells)))
}

/// The headings of a table's columns, from text: `("Code Point", "Value")`, or nothing.
pub fn columns(text: &str) -> Result<Vec<String>> {
    let mut parser = Parser::new(text)?;
    if parser.at_end() {
        return Ok(vec![]);
    }
    parser.symbol("(")?;
    let columns = parser.arguments()?;
    parser.finish()?;
    let heading = |term: &Term| match term {
        Term::Node("string", parts) => Ok(parts[0].text().to_string()),
        _ => bail!("the heading of a column is a string: {text}"),
    };
    columns.parts().iter().map(heading).collect()
}

/// A row of a table under a step, from text: `` `b` => 0x0008 ``.
pub fn entry(text: &str) -> Result<Term> {
    let mut parser = Parser::new(text)?;
    let term = parser.entry()?;
    parser.finish()?;
    Ok(term)
}

/// A parameter of a header, from text.
pub fn param(text: &str) -> Result<Term> {
    let mut parser = Parser::new(text)?;
    let term = parser.param()?;
    parser.finish()?;
    Ok(term)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::print;

    /// spec 010 FR1 (`notation_parses_every_construct`), FR3: one case per construct of §5.2; the
    /// printed form of each is the text it came from.
    #[test]
    fn notation_parses_every_construct() {
        for text in [
            "x",
            "0 + 0x10FFFF - 1 * 2 / 3 modulo 4",
            "(a + b) * -1",
            "2 ^ 53 - 1",
            "2 ^ (k - 1)",
            "- x",
            "-0𝔽",
            "NaN𝔽",
            "0ℤ",
            "+∞",
            "\"length\"",
            "~normal~",
            "%Array.prototype%",
            "`typeof`",
            "[[Prototype]]",
            "<0x0020 SPACE>",
            "<U+0020 SPACE>",
            "undefined",
            "this",
            "NewTarget",
            "thisNode",
            "this |IfStatement|",
            "symbol |Script|",
            "symbol `super`",
            "algorithm \"Number::add\"",
            "symbol",
            "|Statement|",
            "|Statement|^2",
            "« »",
            "« a, \"b\" »",
            "Property Descriptor { [[Value]]: v, [[Writable]]: true }",
            "Record { [[Job]]: job }",
            "x.[[Field]].[[Value]]",
            "xs[i + 1]",
            "IsLooselyEqual(x, ! ToNumber(y))",
            "env.HasBinding(N)",
            "O.[[Get]](P, O)",
            "f.(a, b)",
            "BoundNames of |BindingList|",
            "Contains of |X| with (symbol |SuperCall|)",
            "? Evaluation of |Expression|",
            "(StringValue of |X|).[[A]]",
            "#listLength(xs)",
            "closure(x, optional y, rest zs) captures (a, b)",
            "job closure()",
            "the r in xs satisfying (r.[[Key]] is k)",
            "all r in xs satisfying (r.[[Key]] is k)",
            "table (`+` => algorithm \"Number::add\", `-` => x)[op]",
            // A place of a phrasebook, and the alias whose name is in one.
            "$x + _$x_",
        ] {
            assert_eq!(print::expr(&expr(text).unwrap()), text);
        }
        for text in [
            "x is undefined",
            "x is not undefined",
            "x is one of (0𝔽, 1𝔽)",
            "x is not one of (a, b)",
            "x is a Number",
            "x is not an Object",
            "x is an (Object | Symbol)",
            "x is a List of Strings",
            "a < b and b <= c or not (c > d and d >= e)",
            "a = b",
            "a != b",
            "x is present",
            "x has field [[Value]]",
            "x has no slot [[Call]]",
            "x has method [[Call]]",
            "xs contains x",
            "xs does not contain x",
            "some r in xs satisfies (r.[[Key]] is k)",
            "every r in xs satisfies (r is a String)",
            "exactly one r in xs satisfies (r is a String)",
            "|Statement| derives ⟨Statement : LabelledStatement⟩",
            "x derives ⟨A : `b`⟩, ⟨A : C⟩",
            "#isFinite(x)",
            "not #isFinite(x)",
            "if a is b then c is d",
            "(a is b or c is d) and e is f",
        ] {
            assert_eq!(print::cond(&cond(text).unwrap()), text);
        }
        for text in [
            "Boolean",
            "language value",
            "Property Descriptor | undefined",
            "List of one of #tableColumn(~table-hats~, \"Name\")",
            "normal(Boolean) | throw",
            "List of List of String",
            "nonempty List of SyntaxError object",
            "Record { [[Key]]: property key, [[Value]]: (Boolean | ~empty~) }",
            "Number except NaN𝔽",
            "integer from 0 to 59",
            "Object with slot [[StringData]]",
            "|CallExpression| | |MemberExpression|",
            "~unused~",
            "anything",
        ] {
            let printed = print::ty(&ty(text).unwrap());
            assert_eq!(
                printed.replace("(Boolean | ~empty~)", "Boolean | ~empty~"),
                text.replace("(Boolean | ~empty~)", "Boolean | ~empty~")
            );
            assert_eq!(ty(&printed).unwrap(), ty(text).unwrap());
        }
        for (text, opens) in [
            ("let x = e", false),
            ("let (n, k, s) = #shortestDigits(x, radix)", false),
            ("set x.[[F]] = e", false),
            ("return ? GetValue(ref)", false),
            ("throw TypeError", false),
            ("assert x is a Number", false),
            ("assert \"This can not be checked.\"", false),
            ("perform ! Foo(x)", false),
            ("#append(x, xs)", false),
            ("IfAbruptCloseIterator(value, iteratorRecord)", false),
            ("#suspend(ctx); #removeContext(ctx)", false),
            ("note \"This is \\\"it\\\".\"", false),
            ("if a is b then", true),
            ("if a is b then return x", false),
            ("if a is b then let x = 1 else let x = 2", false),
            ("else if a is b then", true),
            ("else if a is b then return x", false),
            ("else", true),
            ("else return x", false),
            ("let then = Completion(Get(resolution, \"then\"))", false),
            ("if has is true then return then", false),
            ("while i < n", true),
            ("while i < n do set i = i + 1", false),
            ("until i = n", true),
            ("repeat", true),
            ("in any order", true),
            ("if x is absent then continue", false),
            ("let y = Get(x, \"y\"); if y is undefined then return x", false),
            ("break", false),
            ("abort when x is null", true),
            ("untranscribed", false),
            ("for each x in xs", true),
            ("for each x in xs satisfying (x.[[removed]] is false)", true),
            ("for each k in #integersFromTo(1, n) do set xs[k] = undefined", false),
            ("for each (key, value) in map", true),
            ("if Call(f, x) throws e then", true),
            ("catch e of result", true),
            ("let x = Op(y) or jump to \"return\" with completion", false),
            ("set completion = x; jump to \"return\"", false),
            ("landing", true),
            ("if x is null then jump to \"row loop\"", false),
            ("if x is null then perform Later(closure())", true),
            ("else perform Later(closure())", true),
            ("else for each x in xs", true),
            ("else for each x in xs do perform Now(x)", false),
            ("if x is null then for each (k, v) in xs", true),
            ("perform InParallel(rest()); return x", false),
            ("if #threw(e) then set x = #exception()", false),
            ("let steps = closure(x) captures (y)", true),
        ] {
            let (term, block) = line(text).unwrap();
            assert_eq!(print::step(&term), text);
            assert_eq!(block, opens, "{text}");
        }
    }

    /// spec 010 FR1: a text with something left over, or a keyword for an alias, is refused.
    #[test]
    fn wrong_texts_are_refused() {
        for text in ["x y", "f(", "f(a,)", "is", "x.y", "« a", "[[A]] [[B]]", "#p", "not"] {
            assert!(expr(text).is_err(), "{text}");
        }
        for text in ["x", "x is", "x is a", "x and y", "x has [[F]]"] {
            assert!(cond(text).is_err(), "{text}");
        }
        for text in ["x = 1", "let x", "if a is b", "return", "x"] {
            assert!(line(text).is_err(), "{text}");
        }
    }

    /// spec 010 FR2: nothing stands behind a step that leaves, on the same line: it would never run. What is meant is said with `else`, which can
    /// stand behind the second condition too.
    #[test]
    fn nothing_stands_behind_a_step_that_leaves() {
        for text in [
            "return x; let y = x",
            "if x is ~failure~ then return ~failure~; let (a, b) = x",
            "throw TypeError; set x = y",
            "if x is null then set y = 1; continue; set y = 2",
            "jump to \"end\"; perform Op(x)",
            "for each x in xs do break; perform Op(x)",
        ] {
            let error = line(text).expect_err(text).to_string();
            assert!(error.contains("nothing runs after a step that leaves"), "{error}");
        }
        for text in [
            "if x is ~failure~ then return ~failure~ else let (a, b) = x",
            "else if #listLength(x) > 1 then return x[1] else return y",
            "let y = x; return y",
        ] {
            let (term, _) = line(text).unwrap_or_else(|e| panic!("{e:#}"));
            assert_eq!(print::step(&term), text);
        }
    }
}
