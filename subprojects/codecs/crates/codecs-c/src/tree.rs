//! The grammar of C as trees, which give their words and signs again in the order of the text.

/// An expression, with the parentheses of the text.
#[derive(Clone, Debug, PartialEq)]
pub enum Expr {
    Name(String),
    Number(String),
    /// `'c'`
    Letter(String),
    /// `"one" " text"`
    Text(Vec<String>),
    Paren(Box<Expr>),
    Index(Box<Expr>, Box<Expr>),
    Call(Box<Expr>, Vec<Expr>),
    /// `a.b`, and `a->b` when it is an arrow.
    Member(Box<Expr>, bool, String),
    /// `a++`, `a--`
    After(Box<Expr>, String),
    /// `++a`, `--a`, `&a`, `*a`, `+a`, `-a`, `~a`, `!a`
    Before(String, Box<Expr>),
    SizeOf(Box<Expr>),
    SizeOfType(TypeName),
    /// `va_arg(list, int)`
    Next(Box<Expr>, TypeName),
    Cast(TypeName, Box<Expr>),
    Binary(String, Box<Expr>, Box<Expr>),
    Choice(Box<Expr>, Box<Expr>, Box<Expr>),
    /// `a = b`, `a += b`
    Assign(String, Box<Expr>, Box<Expr>),
    Comma(Box<Expr>, Box<Expr>),
}

/// A type without a name for what has it: `unsigned char *`.
#[derive(Clone, Debug, PartialEq)]
pub struct TypeName {
    pub words: Vec<Word>,
    pub declarator: Declarator,
}

/// What stands before the names that are declared.
#[derive(Clone, Debug, PartialEq)]
pub enum Word {
    /// `const`, `static`, `unsigned`, `typedef`
    Plain(String),
    /// A name that a `typedef` has given.
    Named(String),
    Record {
        is_union: bool,
        name: Option<String>,
        fields: Option<Vec<Declaration>>,
    },
    Enum {
        name: Option<String>,
        values: Option<Vec<(String, Option<Expr>)>>,
        /// Whether a comma stands behind the last of them.
        ends_with_comma: bool,
    },
}

/// What stands around a name: `*a[3]` is an array of three pointers.
#[derive(Clone, Debug, PartialEq)]
pub enum Declarator {
    /// The place of the name, where a type has none.
    Nothing,
    Name(String),
    /// With `const` and the like behind the star.
    Pointer(Vec<String>, Box<Declarator>),
    Array(Box<Declarator>, Option<Box<Expr>>),
    Function(Box<Declarator>, Parameters),
    Paren(Box<Declarator>),
}

impl Declarator {
    /// The name in it.
    pub fn name(&self) -> Option<&str> {
        match self {
            Declarator::Nothing => None,
            Declarator::Name(name) => Some(name),
            Declarator::Pointer(_, of)
            | Declarator::Array(of, _)
            | Declarator::Function(of, _)
            | Declarator::Paren(of) => of.name(),
        }
    }

    /// The parameters of the function that it declares.
    pub fn parameters(&self) -> Option<&Parameters> {
        match self {
            Declarator::Nothing | Declarator::Name(_) => None,
            Declarator::Function(of, own) if matches!(**of, Declarator::Name(_)) => Some(own),
            Declarator::Pointer(_, of)
            | Declarator::Array(of, _)
            | Declarator::Function(of, _)
            | Declarator::Paren(of) => of.parameters(),
        }
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct Parameters {
    pub all: Vec<TypeName>,
    /// `, ...`
    pub has_dots: bool,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Declaration {
    pub words: Vec<Word>,
    pub all: Vec<Declared>,
}

impl Declaration {
    pub fn has(&self, word: &str) -> bool {
        self.words.iter().any(|own| matches!(own, Word::Plain(text) if text == word))
    }

    /// The name of a record or of an enumeration that is defined here: its own, or what it is called behind it, or its first value.
    pub fn defines(&self) -> Option<&str> {
        self.words.iter().find_map(|own| {
            let (name, first) = match own {
                Word::Record { name, fields: Some(_), .. } => (name, None),
                Word::Enum { name, values: Some(values), .. } => {
                    (name, values.first().map(|(name, _)| &**name))
                }
                _ => return None,
            };
            let behind =
                self.all.iter().find_map(|own| own.declarator.name()).filter(|_| self.has("typedef"));
            name.as_deref().or(behind).or(first)
        })
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct Declared {
    pub declarator: Declarator,
    /// `unsigned a : 4`
    pub bits: Option<Expr>,
    pub value: Option<Initial>,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Initial {
    One(Expr),
    /// `{ 1, 2, }`, and whether a comma ends it.
    All(Vec<Initial>, bool),
}

#[derive(Clone, Debug, PartialEq)]
pub enum Statement {
    Declare(Declaration),
    Do(Expr),
    /// `;`
    Nothing,
    Block(Vec<Statement>),
    If(Expr, Box<Statement>, Option<Box<Statement>>),
    While(Expr, Box<Statement>),
    DoWhile(Box<Statement>, Expr),
    /// The three expressions of its head.
    For([Option<Expr>; 3], Box<Statement>),
    Switch(Expr, Box<Statement>),
    /// `case 3:`, and `default:` without a value; behind it the next statement.
    Case(Option<Expr>, Box<Statement>),
    Label(String, Box<Statement>),
    Goto(String),
    Break,
    Continue,
    Return(Option<Expr>),
}

/// A function with its body.
#[derive(Clone, Debug, PartialEq)]
pub struct Function {
    pub words: Vec<Word>,
    pub declarator: Declarator,
    pub body: Vec<Statement>,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Item {
    Declare(Declaration),
    Function(Function),
}

/// The words and signs of trees.
#[derive(Default)]
pub struct Printer(pub Vec<String>);

impl Printer {
    fn put(&mut self, texts: &[&str]) {
        self.0.extend(texts.iter().map(|text| text.to_string()));
    }

    fn list<T>(&mut self, all: &[T], print: impl Fn(&mut Self, &T)) {
        for (at, one) in all.iter().enumerate() {
            if at > 0 {
                self.put(&[","]);
            }
            print(self, one);
        }
    }

    fn expression(&mut self, expr: &Expr) {
        match expr {
            Expr::Name(text) | Expr::Number(text) | Expr::Letter(text) => self.put(&[text]),
            Expr::Text(all) => self.0.extend(all.iter().cloned()),
            Expr::Paren(own) => {
                self.put(&["("]);
                self.expression(own);
                self.put(&[")"]);
            }
            Expr::Index(own, index) => {
                self.expression(own);
                self.put(&["["]);
                self.expression(index);
                self.put(&["]"]);
            }
            Expr::Call(own, arguments) => {
                self.expression(own);
                self.put(&["("]);
                self.list(arguments, Self::expression);
                self.put(&[")"]);
            }
            Expr::Member(own, is_arrow, name) => {
                self.expression(own);
                self.put(&[if *is_arrow { "->" } else { "." }, name]);
            }
            Expr::After(own, sign) => {
                self.expression(own);
                self.put(&[sign]);
            }
            Expr::Before(sign, own) => {
                self.put(&[sign]);
                self.expression(own);
            }
            Expr::SizeOf(own) => {
                self.put(&["sizeof"]);
                self.expression(own);
            }
            Expr::SizeOfType(own) => {
                self.put(&["sizeof", "("]);
                self.type_name(own);
                self.put(&[")"]);
            }
            Expr::Next(list, of) => {
                self.put(&["va_arg", "("]);
                self.expression(list);
                self.put(&[","]);
                self.type_name(of);
                self.put(&[")"]);
            }
            Expr::Cast(to, own) => {
                self.put(&["("]);
                self.type_name(to);
                self.put(&[")"]);
                self.expression(own);
            }
            Expr::Binary(sign, left, right) | Expr::Assign(sign, left, right) => {
                self.expression(left);
                self.put(&[sign]);
                self.expression(right);
            }
            Expr::Choice(test, yes, no) => {
                self.expression(test);
                self.put(&["?"]);
                self.expression(yes);
                self.put(&[":"]);
                self.expression(no);
            }
            Expr::Comma(left, right) => {
                self.expression(left);
                self.put(&[","]);
                self.expression(right);
            }
        }
    }

    fn type_name(&mut self, own: &TypeName) {
        self.words(&own.words);
        self.declarator(&own.declarator);
    }

    fn words(&mut self, words: &[Word]) {
        for word in words {
            match word {
                Word::Plain(text) | Word::Named(text) => self.put(&[text]),
                Word::Record { is_union, name, fields } => {
                    self.put(&[if *is_union { "union" } else { "struct" }]);
                    self.0.extend(name.clone());
                    if let Some(fields) = fields {
                        self.put(&["{"]);
                        fields.iter().for_each(|own| self.declaration(own));
                        self.put(&["}"]);
                    }
                }
                Word::Enum { name, values, ends_with_comma } => {
                    self.put(&["enum"]);
                    self.0.extend(name.clone());
                    if let Some(values) = values {
                        self.put(&["{"]);
                        self.list(values, |out, (name, value)| {
                            out.put(&[name]);
                            if let Some(value) = value {
                                out.put(&["="]);
                                out.expression(value);
                            }
                        });
                        self.put(if *ends_with_comma { &[",", "}"] } else { &["}"] });
                    }
                }
            }
        }
    }

    fn declarator(&mut self, own: &Declarator) {
        match own {
            Declarator::Nothing => {}
            Declarator::Name(name) => self.put(&[name]),
            Declarator::Pointer(words, of) => {
                self.put(&["*"]);
                self.0.extend(words.iter().cloned());
                self.declarator(of);
            }
            Declarator::Array(of, size) => {
                self.declarator(of);
                self.put(&["["]);
                size.iter().for_each(|own| self.expression(own));
                self.put(&["]"]);
            }
            Declarator::Function(of, parameters) => {
                self.declarator(of);
                self.put(&["("]);
                self.list(&parameters.all, Self::type_name);
                self.put(if parameters.has_dots { &[",", "...", ")"] } else { &[")"] });
            }
            Declarator::Paren(of) => {
                self.put(&["("]);
                self.declarator(of);
                self.put(&[")"]);
            }
        }
    }

    fn initial(&mut self, own: &Initial) {
        match own {
            Initial::One(value) => self.expression(value),
            Initial::All(all, ends_with_comma) => {
                self.put(&["{"]);
                self.list(all, Self::initial);
                self.put(if *ends_with_comma { &[",", "}"] } else { &["}"] });
            }
        }
    }

    fn declaration(&mut self, own: &Declaration) {
        self.words(&own.words);
        self.list(&own.all, |out, declared| {
            out.declarator(&declared.declarator);
            if let Some(bits) = &declared.bits {
                out.put(&[":"]);
                out.expression(bits);
            }
            if let Some(value) = &declared.value {
                out.put(&["="]);
                out.initial(value);
            }
        });
        self.put(&[";"]);
    }

    /// An expression in the parentheses of a statement.
    fn test(&mut self, own: &Expr) {
        self.put(&["("]);
        self.expression(own);
        self.put(&[")"]);
    }

    fn statement(&mut self, statement: &Statement) {
        match statement {
            Statement::Declare(own) => self.declaration(own),
            Statement::Do(own) => {
                self.expression(own);
                self.put(&[";"]);
            }
            Statement::Nothing => self.put(&[";"]),
            Statement::Block(all) => {
                self.put(&["{"]);
                all.iter().for_each(|own| self.statement(own));
                self.put(&["}"]);
            }
            Statement::If(test, yes, no) => {
                self.put(&["if"]);
                self.test(test);
                self.statement(yes);
                if let Some(no) = no {
                    self.put(&["else"]);
                    self.statement(no);
                }
            }
            Statement::While(test, body) => {
                self.put(&["while"]);
                self.test(test);
                self.statement(body);
            }
            Statement::DoWhile(body, test) => {
                self.put(&["do"]);
                self.statement(body);
                self.put(&["while"]);
                self.test(test);
                self.put(&[";"]);
            }
            Statement::For([first, test, next], body) => {
                self.put(&["for", "("]);
                for (own, end) in [(first, ";"), (test, ";"), (next, ")")] {
                    own.iter().for_each(|own| self.expression(own));
                    self.put(&[end]);
                }
                self.statement(body);
            }
            Statement::Switch(of, body) => {
                self.put(&["switch"]);
                self.test(of);
                self.statement(body);
            }
            Statement::Case(value, next) => {
                match value {
                    Some(value) => {
                        self.put(&["case"]);
                        self.expression(value);
                    }
                    None => self.put(&["default"]),
                }
                self.put(&[":"]);
                self.statement(next);
            }
            Statement::Label(name, next) => {
                self.put(&[name, ":"]);
                self.statement(next);
            }
            Statement::Goto(name) => self.put(&["goto", name, ";"]),
            Statement::Break => self.put(&["break", ";"]),
            Statement::Continue => self.put(&["continue", ";"]),
            Statement::Return(value) => {
                self.put(&["return"]);
                value.iter().for_each(|own| self.expression(own));
                self.put(&[";"]);
            }
        }
    }

    pub fn item(&mut self, item: &Item) {
        match item {
            Item::Declare(own) => self.declaration(own),
            Item::Function(own) => {
                self.words(&own.words);
                self.declarator(&own.declarator);
                self.put(&["{"]);
                own.body.iter().for_each(|own| self.statement(own));
                self.put(&["}"]);
            }
        }
    }
}

impl Expr {
    /// Shows every expression in it, itself first.
    pub fn walk(&self, show: &mut dyn FnMut(&Expr)) {
        show(self);
        match self {
            Expr::Name(_) | Expr::Number(_) | Expr::Letter(_) | Expr::Text(_) | Expr::SizeOfType(_) => {}
            Expr::Paren(own)
            | Expr::Member(own, ..)
            | Expr::After(own, _)
            | Expr::Before(_, own)
            | Expr::SizeOf(own)
            | Expr::Next(own, _)
            | Expr::Cast(_, own) => own.walk(show),
            Expr::Index(left, right)
            | Expr::Binary(_, left, right)
            | Expr::Assign(_, left, right)
            | Expr::Comma(left, right) => {
                left.walk(show);
                right.walk(show);
            }
            Expr::Call(own, arguments) => {
                own.walk(show);
                arguments.iter().for_each(|own| own.walk(show));
            }
            Expr::Choice(test, yes, no) => [test, yes, no].into_iter().for_each(|own| own.walk(show)),
        }
    }
}

impl Initial {
    /// Shows every expression in it.
    pub fn walk(&self, show: &mut dyn FnMut(&Expr)) {
        match self {
            Initial::One(value) => value.walk(show),
            Initial::All(all, _) => all.iter().for_each(|own| own.walk(show)),
        }
    }
}

impl Statement {
    /// Shows every expression in it.
    pub fn walk(&self, show: &mut dyn FnMut(&Expr)) {
        match self {
            Statement::Nothing | Statement::Goto(_) | Statement::Break | Statement::Continue => {}
            Statement::Declare(own) => {
                own.all.iter().filter_map(|own| own.value.as_ref()).for_each(|own| own.walk(show));
            }
            Statement::Do(own) => own.walk(show),
            Statement::Block(all) => all.iter().for_each(|own| own.walk(show)),
            Statement::If(test, yes, no) => {
                test.walk(show);
                yes.walk(show);
                no.iter().for_each(|own| own.walk(show));
            }
            Statement::While(test, body) | Statement::DoWhile(body, test) | Statement::Switch(test, body) => {
                test.walk(show);
                body.walk(show);
            }
            Statement::For(head, body) => {
                head.iter().flatten().for_each(|own| own.walk(show));
                body.walk(show);
            }
            Statement::Case(value, next) => {
                value.iter().for_each(|own| own.walk(show));
                next.walk(show);
            }
            Statement::Label(_, next) => next.walk(show),
            Statement::Return(value) => value.iter().for_each(|own| own.walk(show)),
        }
    }
}
