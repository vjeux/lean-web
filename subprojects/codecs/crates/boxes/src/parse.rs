//! From signs to classes.

use anyhow::{Context as _, Result, bail, ensure};

use crate::signs::{Placed, Sign, signs};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Expression {
    Number(u64),
    /// Characters between apostrophes, which are a number of as many bytes.
    Code(String),
    /// A field, a parameter or a counter.
    Name(String),
    /// A field of another class: `RegionTrackConfigBox.flags`.
    Member(Box<Expression>, String),
    At(Box<Expression>, Box<Expression>),
    /// Something that the text explains beside the language: `MoreDataInItem()`.
    Call(String, Vec<Expression>),
    Unary(&'static str, Box<Expression>),
    Binary(&'static str, Box<Expression>, Box<Expression>),
    Choice(Box<Expression>, Box<Expression>, Box<Expression>),
    /// `{ 1, 0, 0 }`
    List(Vec<Expression>),
    /// What the text says in words between braces: `{ default samplerate of media }`.
    Words(String),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Kind {
    /// `unsigned int(n)`; without a width it is a number of the class that no bits stand for.
    Unsigned(Option<Expression>),
    /// `int(n)` or `signed int(n)`
    Signed(Option<Expression>),
    /// `bit(n)`
    Bit(Option<Expression>),
    Float(Expression),
    /// `utf8string`, `string` and other texts that the class's own text explains.
    Text(String),
    /// A value of a class.
    Class(Call),
}

/// `width = 8`, or without the name.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Argument {
    pub name: Option<String>,
    pub value: Expression,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Call {
    pub class: String,
    pub arguments: Vec<Argument>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Parameter {
    pub name: String,
    pub kind: Option<Kind>,
    pub is_optional: bool,
    pub sizes: Vec<Option<Expression>>,
    pub value: Option<Expression>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Field {
    pub kind: Kind,
    pub name: Option<String>,
    /// One for each pair of brackets, empty where the values go on to the end.
    pub sizes: Vec<Option<Expression>>,
    /// Where in an array this one is: `sample_count[[i]]`.
    pub places: Vec<Expression>,
    pub value: Option<Expression>,
    /// `template`, `const`, `optional` and `aligned(8)`, as they stand there.
    pub words: Vec<String>,
    /// What stands behind it on its line, as `optional` or `to end of the box`.
    pub comment: Option<String>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Member {
    Field(Field),
    /// A number that no bits stand for: `field_size = ((flags & 1) + 1) * 16`.
    Set(String, Expression),
    If(Expression, Vec<Member>, Vec<Member>),
    For {
        start: Option<(String, Expression)>,
        goes_on: Option<Expression>,
        step: Option<(String, Expression)>,
        body: Vec<Member>,
    },
    While(Expression, Vec<Member>),
    /// The body comes at least once, and again as long as this is so, or to the end where nothing is said.
    Do(Vec<Member>, Option<Expression>),
    /// `{ … }[ sample_count ]`
    Repeat(Vec<Member>, Expression),
    Switch(Expression, Vec<(Option<Expression>, Vec<Member>)>),
    Break,
    /// `return 4;` in a function
    Return(Expression),
}

/// How a class can be told from others: `bit(8) tag = 0x03`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Tag {
    pub kind: Kind,
    pub name: Option<String>,
    pub first: Expression,
    /// `0x01..0xFF`
    pub last: Option<Expression>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Class {
    pub name: String,
    pub align: Option<u64>,
    pub is_abstract: bool,
    /// Whether its size stands before it (ISO/IEC 14496-1, 8.3.3), and the largest one.
    pub expandable: Option<Option<Expression>>,
    pub parameters: Vec<Parameter>,
    pub parent: Option<Call>,
    pub tag: Option<Tag>,
    pub body: Vec<Member>,
    pub line: usize,
}

/// What begins a class. ISO 21496-1 has `struct` for those that only others have: as in C++ it is the same.
const CLASS: [&str; 2] = ["class", "struct"];

/// Whether a piece has a class.
pub fn has_class(source: &str) -> bool {
    let begins = |own: &Placed| matches!(&own.sign, Sign::Name(name) if CLASS.contains(&&**name));
    signs(source)
        .is_ok_and(|all| all.windows(2).any(|two| begins(&two[0]) && matches!(two[1].sign, Sign::Name(_))))
        || source.split_whitespace().any(|word| word == "class")
}

/// A function that the classes of a piece call: a type, `function`, its name, its parameters, and members in braces.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Function {
    pub name: String,
    pub kind: Kind,
    pub parameters: Vec<Parameter>,
    pub body: Vec<Member>,
    pub line: usize,
}

/// What a piece has, in its order.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Item {
    Class(Box<Class>),
    Function(Function),
}

/// The classes and functions of a piece, which has nothing else.
pub fn read(source: &str) -> Result<Vec<Item>> {
    read_signs(signs(source)?)
}

/// The same from its signs, for a piece in which some of them are others than the text has.
pub fn read_signs(all: Vec<Placed>) -> Result<Vec<Item>> {
    let mut parser = Parser { all, at: 0 };
    let mut out = Vec::new();
    loop {
        parser.comments();
        while parser.is_mark(";") {
            parser.comments();
        }
        if parser.at == parser.all.len() {
            return Ok(out);
        }
        out.push(parser.item()?);
    }
}

const TEXTS: [&str; 8] =
    ["utf8string", "utf8list", "string", "base64string", "utfstring", "utf8text", "boxstring", "DOMString"];

struct Parser {
    all: Vec<Placed>,
    at: usize,
}

impl Parser {
    fn line(&self) -> usize {
        self.all.get(self.at).or(self.all.last()).map_or(0, |own| own.line)
    }

    fn comments(&mut self) -> Option<String> {
        let mut last = None;
        while let Some(Placed { sign: Sign::Comment(text), .. }) = self.all.get(self.at) {
            last = Some(text.clone());
            self.at += 1;
        }
        last
    }

    /// The sign so many behind this one, without comments.
    fn ahead(&self, count: usize) -> Option<&Sign> {
        self.all[self.at..]
            .iter()
            .map(|own| &own.sign)
            .filter(|sign| !matches!(sign, Sign::Comment(_)))
            .nth(count)
    }

    fn next(&mut self) -> Result<Sign> {
        self.comments();
        let own = self.all.get(self.at).context("the piece ends too early")?.sign.clone();
        self.at += 1;
        Ok(own)
    }

    /// Whether this mark is here, and then it is passed.
    fn is_mark(&mut self, mark: &str) -> bool {
        let is = matches!(self.ahead(0), Some(Sign::Mark(own)) if *own == mark);
        if is {
            self.comments();
            self.at += 1;
        }
        is
    }

    fn is_word(&mut self, word: &str) -> bool {
        let is = matches!(self.ahead(0), Some(Sign::Name(own)) if own == word);
        if is {
            self.comments();
            self.at += 1;
        }
        is
    }

    fn mark(&mut self, mark: &str) -> Result<()> {
        let line = self.line();
        ensure!(self.is_mark(mark), "line {line}: `{mark}` is missing before {:?}", self.ahead(0));
        Ok(())
    }

    fn name(&mut self) -> Result<String> {
        let line = self.line();
        match self.next()? {
            Sign::Name(own) => Ok(own),
            other => bail!("line {line}: a name is missing before {other:?}"),
        }
    }

    fn see_mark(&self, count: usize, mark: &str) -> bool {
        matches!(self.ahead(count), Some(Sign::Mark(own)) if *own == mark)
    }

    fn see_name(&self, count: usize) -> Option<&str> {
        match self.ahead(count) {
            Some(Sign::Name(own)) => Some(own),
            _ => None,
        }
    }

    fn item(&mut self) -> Result<Item> {
        let line = self.line();
        let is_function = self.all[self.at..]
            .iter()
            .take_while(|own| own.sign != Sign::Mark("{"))
            .any(|own| own.sign == Sign::Name("function".into()));
        if !is_function {
            return Ok(Item::Class(Box::new(self.class()?)));
        }
        let kind = self.kind()?.with_context(|| format!("line {line}: a function without a type"))?;
        ensure!(self.is_word("function"), "line {line}: no function begins here");
        let name = self.name()?;
        self.mark("(")?;
        let parameters = self.parameters()?;
        self.mark("{")?;
        let body = self.members().with_context(|| format!("function {name}"))?;
        Ok(Item::Function(Function { name, kind, parameters, body, line }))
    }

    fn class(&mut self) -> Result<Class> {
        let line = self.line();
        let (mut align, mut is_abstract, mut expandable) = (None, false, None);
        loop {
            if self.is_word("aligned") {
                self.mark("(")?;
                let Sign::Number(count) = self.next()? else { bail!("line {line}: `aligned` has no number") };
                align = Some(count);
                self.mark(")")?;
            } else if self.is_word("abstract") {
                is_abstract = true;
            } else if self.is_word("expandable") {
                expandable = Some(None);
                if self.is_mark("(") {
                    expandable = Some(Some(self.expression()?));
                    self.mark(")")?;
                }
            } else {
                break;
            }
        }
        let begins = CLASS.iter().any(|word| self.is_word(word));
        ensure!(begins, "line {}: no class begins here, but {:?}", self.line(), self.ahead(0));
        let name = self.name()?;
        let parameters = if self.is_mark("(") { self.parameters()? } else { vec![] };
        let parent = if self.is_word("extends") { Some(self.call()?) } else { None };
        let tag = if self.is_mark(":") {
            let kind = self.kind()?.with_context(|| format!("line {line}: a tag without a type"))?;
            let name = if self.see_name(0).is_some() { Some(self.name()?) } else { None };
            self.mark("=")?;
            let first = self.expression()?;
            let last = if self.is_mark(".") {
                self.mark(".")?;
                Some(self.expression()?)
            } else {
                None
            };
            Some(Tag { kind, name, first, last })
        } else {
            None
        };
        self.mark("{").with_context(|| format!("class {name}"))?;
        let body = self.members().with_context(|| format!("class {name}"))?;
        Ok(Class { name, align, is_abstract, expandable, parameters, parent, tag, body, line })
    }

    fn parameters(&mut self) -> Result<Vec<Parameter>> {
        let mut out = Vec::new();
        while !self.is_mark(")") {
            let is_optional = self.is_word("optional");
            let kind = if self.see_name(1).is_some() || self.see_mark(1, "(") { self.kind()? } else { None };
            let (mut sizes, _) = self.sizes()?;
            let name = self.name()?;
            sizes.extend(self.sizes()?.0);
            let value = if self.is_mark("=") { Some(self.expression()?) } else { None };
            out.push(Parameter { name, kind, is_optional, sizes, value });
            if !self.is_mark(",") {
                self.mark(")")?;
                break;
            }
        }
        Ok(out)
    }

    fn call(&mut self) -> Result<Call> {
        let class = self.name()?;
        let arguments = if self.is_mark("(") { self.arguments()? } else { vec![] };
        Ok(Call { class, arguments })
    }

    fn arguments(&mut self) -> Result<Vec<Argument>> {
        let mut out = Vec::new();
        while !self.is_mark(")") {
            let name = if self.see_name(0).is_some() && self.see_mark(1, "=") {
                let name = self.name()?;
                self.mark("=")?;
                Some(name)
            } else {
                None
            };
            out.push(Argument { name, value: self.expression()? });
            if !self.is_mark(",") {
                self.mark(")")?;
                break;
            }
        }
        Ok(out)
    }

    /// The type of a field, none where no type begins.
    fn kind(&mut self) -> Result<Option<Kind>> {
        let width = |parser: &mut Self| -> Result<Option<Expression>> {
            if !parser.is_mark("(") || parser.is_mark(")") {
                return Ok(None);
            }
            let own = parser.expression()?;
            parser.mark(")")?;
            Ok(Some(own))
        };
        let Some(word) = self.see_name(0).map(str::to_string) else { return Ok(None) };
        Ok(Some(match &*word {
            "unsigned" | "signed" => {
                self.name()?;
                let line = self.line();
                ensure!(self.is_word("int"), "line {line}: `{word}` without `int`");
                let width = width(self)?;
                if word == "signed" { Kind::Signed(width) } else { Kind::Unsigned(width) }
            }
            "int" => {
                self.name()?;
                Kind::Signed(width(self)?)
            }
            "uint" => {
                self.name()?;
                Kind::Unsigned(width(self)?)
            }
            "bit" => {
                self.name()?;
                Kind::Bit(width(self)?)
            }
            "float" if self.see_mark(1, "(") => {
                self.name()?;
                Kind::Float(width(self)?.context("a float without a width")?)
            }
            "double" => {
                self.name()?;
                Kind::Float(width(self)?.unwrap_or(Expression::Number(64)))
            }
            word if TEXTS.contains(&word) => Kind::Text(self.name()?),
            _ => return Ok(None),
        }))
    }

    /// `[2]`, `[]`, and places as `[[i]]`.
    fn sizes(&mut self) -> Result<(Vec<Option<Expression>>, Vec<Expression>)> {
        let (mut sizes, mut places) = (Vec::new(), Vec::new());
        while self.is_mark("[") {
            if self.is_mark("[") {
                places.push(self.expression()?);
                self.mark("]")?;
            } else if self.see_mark(0, "]") {
                sizes.push(None);
            } else {
                sizes.push(Some(self.expression()?));
            }
            self.mark("]")?;
        }
        Ok((sizes, places))
    }

    /// Members up to the brace that closes them, which is passed.
    fn members(&mut self) -> Result<Vec<Member>> {
        let mut out = Vec::new();
        while !self.is_mark("}") {
            self.member(&mut out)?;
        }
        Ok(out)
    }

    /// What a condition or a loop is about: a member, or some in braces.
    fn body(&mut self) -> Result<Vec<Member>> {
        if self.is_mark("{") {
            return self.members();
        }
        let mut out = Vec::new();
        self.member(&mut out)?;
        Ok(out)
    }

    fn member(&mut self, out: &mut Vec<Member>) -> Result<()> {
        if self.is_mark(";") {
            return Ok(());
        }
        if self.is_mark("{") {
            let body = self.members()?;
            if self.is_mark("[") {
                let count = self.expression()?;
                self.mark("]")?;
                out.push(Member::Repeat(body, count));
            } else {
                out.extend(body);
            }
            return Ok(());
        }
        if self.is_word("if") {
            self.mark("(")?;
            let condition = self.expression()?;
            self.mark(")")?;
            let then = self.body()?;
            let other = if self.is_word("else") { self.body()? } else { vec![] };
            out.push(Member::If(condition, then, other));
            return Ok(());
        }
        if self.is_word("for") {
            self.mark("(")?;
            // `for (int i=0; …`
            let _ = self.is_word("unsigned");
            let _ = self.is_word("int");
            let start = if self.is_mark(";") {
                None
            } else {
                let own = self.assignment()?;
                self.mark(";")?;
                Some(own)
            };
            let goes_on = if self.is_mark(";") {
                None
            } else {
                let own = self.expression()?;
                self.mark(";")?;
                Some(own)
            };
            let step = if self.see_mark(0, ")") { None } else { Some(self.assignment()?) };
            self.mark(")")?;
            let body = self.body()?;
            out.push(Member::For { start, goes_on, step, body });
            return Ok(());
        }
        if self.is_word("while") {
            self.mark("(")?;
            let condition = self.expression()?;
            self.mark(")")?;
            out.push(Member::While(condition, self.body()?));
            return Ok(());
        }
        if self.is_word("do") {
            let body = self.body()?;
            let condition = if self.is_word("while") {
                self.mark("(")?;
                let own = self.expression()?;
                self.mark(")")?;
                self.mark(";")?;
                Some(own)
            } else {
                None
            };
            out.push(Member::Do(body, condition));
            return Ok(());
        }
        if self.is_word("switch") {
            self.mark("(")?;
            let subject = self.expression()?;
            self.mark(")")?;
            self.mark("{")?;
            let mut cases = Vec::new();
            while !self.is_mark("}") {
                let case = if self.is_word("default") {
                    None
                } else {
                    ensure!(self.is_word("case"), "line {}: no case begins here", self.line());
                    Some(self.expression()?)
                };
                self.mark(":")?;
                let mut body = Vec::new();
                while !matches!(self.see_name(0), Some("case" | "default")) && !self.see_mark(0, "}") {
                    self.member(&mut body)?;
                }
                cases.push((case, body));
            }
            out.push(Member::Switch(subject, cases));
            return Ok(());
        }
        if self.is_word("return") {
            let own = self.expression()?;
            self.mark(";")?;
            out.push(Member::Return(own));
            return Ok(());
        }
        if self.is_word("break") {
            self.mark(";")?;
            out.push(Member::Break);
            return Ok(());
        }
        self.field(out)
    }

    /// `i = 0`, `i++`, `i += 2`
    fn assignment(&mut self) -> Result<(String, Expression)> {
        let line = self.line();
        let name = self.name()?;
        let own = || Box::new(Expression::Name(name.clone()));
        for (mark, sign) in [("++", "+"), ("--", "-")] {
            if self.is_mark(mark) {
                return Ok((name.clone(), Expression::Binary(sign, own(), Box::new(Expression::Number(1)))));
            }
        }
        for (mark, sign) in [("+=", "+"), ("-=", "-"), ("*=", "*"), ("/=", "/")] {
            if self.is_mark(mark) {
                let other = self.expression()?;
                return Ok((name.clone(), Expression::Binary(sign, own(), Box::new(other))));
            }
        }
        ensure!(self.is_mark("="), "line {line}: `{name}` is given nothing");
        Ok((name, self.expression()?))
    }

    fn field(&mut self, out: &mut Vec<Member>) -> Result<()> {
        let line = self.line();
        let mut words = Vec::new();
        while let Some(word) = self.see_name(0).map(str::to_string) {
            match &*word {
                "template" | "const" | "optional" | "computed" => {
                    self.name()?;
                    words.push(word);
                }
                "aligned" => {
                    self.name()?;
                    self.mark("(")?;
                    let Sign::Number(count) = self.next()? else {
                        bail!("line {line}: `aligned` has no number")
                    };
                    self.mark(")")?;
                    words.push(format!("aligned({count})"));
                }
                _ => break,
            }
        }
        let is_set = self.see_name(0).is_some()
            && ["=", "++", "--", "+=", "-=", "*=", "/="].iter().any(|mark| self.see_mark(1, mark));
        if is_set && words.is_empty() {
            let (name, value) = self.assignment()?;
            self.mark(";")?;
            out.push(Member::Set(name, value));
            return Ok(());
        }
        let kind = match self.kind()? {
            Some(kind) => kind,
            None => Kind::Class(self.call()?),
        };
        loop {
            let (mut sizes, mut places) = self.sizes()?;
            let name = if self.see_name(0).is_some() { Some(self.name()?) } else { None };
            let more = self.sizes()?;
            sizes.extend(more.0);
            places.extend(more.1);
            // `OriginalFormatBox original_format(fmt);`
            let mut kind = kind.clone();
            if let Kind::Class(call) = &mut kind
                && name.is_some()
                && self.is_mark("(")
            {
                call.arguments.extend(self.arguments()?);
            }
            let value = if self.is_mark("=") { Some(self.value()?) } else { None };
            let is_last = !self.is_mark(",");
            if is_last {
                self.mark(";").with_context(|| {
                    format!("line {line}: {}", name.as_deref().unwrap_or("a field without a name"))
                })?;
            }
            let comment = match self.all.get(self.at) {
                Some(Placed { sign: Sign::Comment(text), line: own })
                    if *own == self.all[self.at - 1].line =>
                {
                    Some(text.clone())
                }
                _ => None,
            };
            match (&kind, &name, &value) {
                // `int i;` and `unsigned int FieldLength = …;` are numbers without bits.
                (Kind::Unsigned(None) | Kind::Signed(None), Some(name), Some(value)) => {
                    out.push(Member::Set(name.clone(), value.clone()));
                }
                (Kind::Unsigned(None) | Kind::Signed(None), Some(name), None) => {
                    out.push(Member::Set(name.clone(), Expression::Number(0)));
                }
                _ => out.push(Member::Field(Field {
                    kind,
                    name,
                    sizes,
                    places,
                    value,
                    words: words.clone(),
                    comment,
                })),
            }
            if is_last {
                return Ok(());
            }
        }
    }

    /// What a field has always: an expression, or `{if track_is_audio 0x0100 else 0}`.
    fn value(&mut self) -> Result<Expression> {
        if self.see_mark(0, "{") && self.see_name(1) == Some("if") {
            self.mark("{")?;
            self.name()?;
            let condition = self.unary()?;
            let then = self.unary()?;
            let line = self.line();
            ensure!(self.is_word("else"), "line {line}: `if` without `else`");
            let other = self.unary()?;
            self.mark("}")?;
            return Ok(Expression::Choice(Box::new(condition), Box::new(then), Box::new(other)));
        }
        self.expression()
    }

    fn expression(&mut self) -> Result<Expression> {
        let condition = self.binary(0)?;
        if !self.is_mark("?") {
            return Ok(condition);
        }
        let then = self.expression()?;
        self.mark(":")?;
        let other = self.expression()?;
        Ok(Expression::Choice(Box::new(condition), Box::new(then), Box::new(other)))
    }

    /// From the ones that bind least, as in C.
    fn binary(&mut self, level: usize) -> Result<Expression> {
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
        let Some(marks) = LEVELS.get(level) else { return self.unary() };
        let mut left = self.binary(level + 1)?;
        while let Some(mark) = marks.iter().find(|mark| self.see_mark(0, mark)) {
            self.mark(mark)?;
            left = Expression::Binary(mark, Box::new(left), Box::new(self.binary(level + 1)?));
        }
        Ok(left)
    }

    fn unary(&mut self) -> Result<Expression> {
        for mark in ["-", "!"] {
            if self.is_mark(mark) {
                return Ok(Expression::Unary(mark, Box::new(self.unary()?)));
            }
        }
        let line = self.line();
        let mut own = match self.next()? {
            Sign::Number(own) => Expression::Number(own),
            Sign::Code(own) => Expression::Code(own),
            Sign::Text(own) => Expression::Code(own),
            Sign::Mark("(") => {
                let own = self.expression()?;
                self.mark(")")?;
                own
            }
            Sign::Mark("{") if self.see_name(0).is_some() && self.see_name(1).is_some() => {
                let mut words = Vec::new();
                while let Sign::Name(own) = self.next()? {
                    words.push(own);
                }
                Expression::Words(words.join(" "))
            }
            Sign::Mark("{") => {
                let mut all = Vec::new();
                while !self.is_mark("}") {
                    all.push(self.expression()?);
                    if !self.is_mark(",") {
                        self.mark("}")?;
                        break;
                    }
                }
                Expression::List(all)
            }
            Sign::Name(own) if self.see_mark(0, "(") => {
                self.mark("(")?;
                Expression::Call(own, self.arguments()?.into_iter().map(|own| own.value).collect())
            }
            Sign::Name(own) => Expression::Name(own),
            other => bail!("line {line}: no expression begins with {other:?}"),
        };
        loop {
            if self.see_mark(0, ".") && self.see_name(1).is_some() {
                self.mark(".")?;
                own = Expression::Member(Box::new(own), self.name()?);
            } else if self.is_mark("[") {
                let place = self.expression()?;
                self.mark("]")?;
                own = Expression::At(Box::new(own), Box::new(place));
            } else {
                return Ok(own);
            }
        }
    }
}
