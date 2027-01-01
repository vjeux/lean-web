//! What the source says, as a tree: types, expressions, statements and declarations of C++.
use std::rc::Rc;

use crate::token::{Place, Token};

/// A part of a name: `StreamPipe`, `SetProtoMethod<T>`.
#[derive(Clone, Debug, PartialEq)]
pub struct Part {
    pub ident: Rc<str>,
    pub args: Option<Vec<Argument>>,
}

/// A name with what it is in: `node::fs::BindingData`.
#[derive(Clone, Debug, PartialEq, Default)]
pub struct Name {
    /// Whether it starts with `::`.
    pub global: bool,
    pub parts: Vec<Part>,
}

/// An argument of a template.
#[derive(Clone, Debug, PartialEq)]
pub enum Argument {
    Type(Type),
    Expr(Expr),
}

#[derive(Clone, Debug, PartialEq)]
pub enum Type {
    Named(Name),
    Const(Box<Type>),
    Pointer(Box<Type>),
    Reference(Box<Type>),
    /// `T&&`
    Moved(Box<Type>),
    Array(Box<Type>, Option<Box<Expr>>),
    Function(Box<Type>, Vec<Param>),
    /// `T (C::*)`
    Member(Name, Box<Type>),
    Auto,
    Decltype(Box<Expr>),
    /// `T...`
    Pack(Box<Type>),
    /// What `decltype` was asked for.
    Known(Rc<crate::types::Ty>),
}

#[derive(Clone, Debug, PartialEq)]
pub struct Param {
    pub name: Option<Rc<str>>,
    pub ty: Type,
    pub default: Option<Expr>,
}

/// An expression, and where it is.
#[derive(Clone, Debug)]
pub struct Expr {
    pub kind: ExprKind,
    pub place: Place,
}

/// Two expressions are the same when they say the same.
impl PartialEq for Expr {
    fn eq(&self, other: &Expr) -> bool {
        self.kind == other.kind
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CastKind {
    /// `static_cast<T>(x)`
    Static,
    Reinterpret,
    Const,
    Dynamic,
    /// `(T) x`
    C,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Capture {
    /// `&` or `=`
    All(bool),
    This,
    /// `x`, `&x`, `x = e`
    Name(Rc<str>, bool, Option<Expr>),
}

#[derive(Clone, Debug, PartialEq)]
pub enum ExprKind {
    Int(i128, Rc<str>),
    Float(Rc<str>),
    Bool(bool),
    Char(i64),
    Str(Rc<[u8]>),
    Null,
    This,
    Name(Name),
    Unary(&'static str, Box<Expr>),
    /// `x++` and `x--`
    After(&'static str, Box<Expr>),
    Binary(&'static str, Box<Expr>, Box<Expr>),
    /// `x = y`, `x += y`
    Assign(&'static str, Box<Expr>, Box<Expr>),
    Conditional(Box<Expr>, Box<Expr>, Box<Expr>),
    Call(Box<Expr>, Vec<Expr>),
    /// `x.f`, or `x->f` when it is true.
    Member(Box<Expr>, bool, Name),
    /// `x->*f`
    MemberPointer(Box<Expr>, bool, Box<Expr>),
    Index(Box<Expr>, Box<Expr>),
    Cast(CastKind, Type, Box<Expr>),
    /// `T{…}`, and `T(…)` for a type that no call can have, such as `unsigned int`.
    Construct(Type, Vec<Expr>),
    New(Type, Vec<Expr>, Option<Box<Expr>>),
    /// `new (p) T(…)`
    PutAt(Vec<Expr>, Box<Expr>),
    Delete(bool, Box<Expr>),
    Lambda(Rc<Lambda>),
    /// `{a, b}`, each with its name where it says `.a = x`.
    List(Vec<(Option<Rc<str>>, Expr)>),
    SizeofType(Type),
    Sizeof(Box<Expr>),
    /// `x...`
    Expand(Box<Expr>),
    /// `(… op x)`
    Fold(&'static str, Box<Expr>),
    /// A type where an expression stands: the argument of a macro that stays.
    Type(Type),
}

#[derive(Clone, Debug, PartialEq)]
pub struct Lambda {
    pub captures: Vec<Capture>,
    pub params: Vec<Param>,
    pub ret: Option<Type>,
    pub body: Vec<Stmt>,
}

/// How a variable begins.
#[derive(Clone, Debug, PartialEq)]
pub enum Init {
    None,
    /// `= e`
    Value(Expr),
    /// `(a, b)`
    Args(Vec<Expr>),
    /// `{a, b}`
    List(Expr),
}

#[derive(Clone, Debug, PartialEq)]
pub struct Local {
    pub name: Rc<str>,
    /// The names of `auto [a, b]`.
    pub names: Vec<Rc<str>>,
    pub ty: Type,
    pub is_static: bool,
    pub init: Init,
}

/// A statement, and where it is.
#[derive(Clone, Debug)]
pub struct Stmt {
    pub kind: StmtKind,
    pub place: Place,
}

impl PartialEq for Stmt {
    fn eq(&self, other: &Stmt) -> bool {
        self.kind == other.kind
    }
}

#[derive(Clone, Debug, PartialEq)]
pub enum StmtKind {
    Decl(Vec<Local>),
    Expr(Expr),
    /// `if (init; condition)`; a condition that declares something is in `init`, and asks for that.
    If {
        is_constexpr: bool,
        init: Option<Box<Stmt>>,
        cond: Expr,
        yes: Box<Stmt>,
        no: Option<Box<Stmt>>,
    },
    While {
        cond: Expr,
        body: Box<Stmt>,
    },
    Do {
        body: Box<Stmt>,
        cond: Expr,
    },
    For {
        init: Option<Box<Stmt>>,
        cond: Option<Expr>,
        next: Option<Expr>,
        body: Box<Stmt>,
    },
    Each {
        local: Local,
        range: Expr,
        body: Box<Stmt>,
    },
    Switch {
        on: Expr,
        body: Box<Stmt>,
    },
    Case(Expr),
    Default,
    Break,
    Continue,
    Return(Option<Expr>),
    Block(Vec<Stmt>),
    Label(Rc<str>),
    Goto(Rc<str>),
    /// A declaration that says nothing about what is done: `using`, `static_assert`, a local class (which is read with the others).
    Nothing,
}

/// The text of a body, which is read when somebody asks for it.
#[derive(Clone, Debug)]
pub struct Body {
    pub tokens: Rc<Vec<Token>>,
    pub start: usize,
    pub end: usize,
}

#[derive(Clone, Debug)]
pub struct Function {
    /// The whole name: `node::fs::Access`.
    pub name: String,
    /// The class that it is a member of.
    pub class: Option<String>,
    /// The namespace that it is in, or that of its class.
    pub scope: String,
    /// The parameters of its template, without those of its class.
    pub template: Vec<TemplateParam>,
    /// What a definition outside of its class calls the arguments of that: `T` of `X<T>::f`.
    pub class_args: Vec<Argument>,
    pub params: Vec<Param>,
    pub variadic: bool,
    pub ret: Option<Type>,
    pub is_static: bool,
    pub is_virtual: bool,
    /// Whether only its file knows it: `static`, or in a namespace without a name.
    pub is_local: bool,
    pub kind: FunctionKind,
    /// What stands behind the parameters of a constructor.
    pub inits: Option<Body>,
    pub body: Option<Body>,
    /// `= default`, `= delete`, `= 0`
    pub marked: Option<&'static str>,
    pub place: Place,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FunctionKind {
    Plain,
    Constructor,
    Destructor,
    /// `operator==`, or a conversion.
    Operator,
}

#[derive(Clone, Debug, PartialEq)]
pub struct TemplateParam {
    pub name: Option<Rc<str>>,
    /// Its type, when it is a value; none for a type.
    pub ty: Option<Type>,
    pub is_pack: bool,
    pub default: Option<Argument>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Variable {
    pub name: String,
    pub scope: String,
    pub ty: Type,
    pub is_static: bool,
    pub is_local: bool,
    pub init: Init,
    pub place: Place,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Class {
    pub name: String,
    pub scope: String,
    pub template: Vec<TemplateParam>,
    pub bases: Vec<Type>,
    pub fields: Vec<Variable>,
    pub is_union: bool,
    pub place: Place,
}

#[derive(Clone, Debug)]
pub struct Enum {
    pub name: String,
    pub scope: String,
    /// Whether its names are only in it: `enum class`.
    pub is_class: bool,
    pub ty: Option<Type>,
    pub values: Vec<(Rc<str>, Option<Expr>, Place)>,
    pub place: Place,
}

impl Name {
    pub fn of(parts: &[&str]) -> Name {
        Name { global: false, parts: parts.iter().map(|p| Part { ident: (*p).into(), args: None }).collect() }
    }

    /// The name without the arguments of templates.
    pub fn plain(&self) -> String {
        self.parts.iter().map(|p| &*p.ident).collect::<Vec<_>>().join("::")
    }

    /// Its last part.
    pub fn last(&self) -> &str {
        self.parts.last().map_or("", |p| &p.ident)
    }

    pub fn args(&self) -> Option<&Vec<Argument>> {
        self.parts.last().and_then(|p| p.args.as_ref())
    }
}

/// The text of a list, with commas.
fn commas<T>(items: &[T], show: impl Fn(&T) -> String) -> String {
    items.iter().map(show).collect::<Vec<_>>().join(", ")
}

impl std::fmt::Display for Name {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        if self.global {
            f.write_str("::")?;
        }
        for (i, part) in self.parts.iter().enumerate() {
            if i > 0 {
                f.write_str("::")?;
            }
            f.write_str(&part.ident)?;
            if let Some(args) = &part.args {
                let show = |a: &Argument| match a {
                    Argument::Type(t) => t.to_string(),
                    Argument::Expr(e) => e.to_string(),
                };
                write!(f, "<{}>", commas(args, show))?;
            }
        }
        Ok(())
    }
}

impl std::fmt::Display for Type {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        match self {
            Type::Named(name) => write!(f, "{name}"),
            Type::Const(t) => write!(f, "const {t}"),
            Type::Pointer(t) => write!(f, "{t}*"),
            Type::Reference(t) => write!(f, "{t}&"),
            Type::Moved(t) => write!(f, "{t}&&"),
            Type::Array(t, None) => write!(f, "{t}[]"),
            Type::Array(t, Some(n)) => write!(f, "{t}[{n}]"),
            Type::Function(t, params) => write!(f, "{t}({})", commas(params, |p| p.ty.to_string())),
            Type::Member(class, t) => write!(f, "{t} {class}::*"),
            Type::Auto => f.write_str("auto"),
            Type::Decltype(e) => write!(f, "decltype({e})"),
            Type::Pack(t) => write!(f, "{t}..."),
            Type::Known(t) => write!(f, "{t}"),
        }
    }
}

impl std::fmt::Display for Expr {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        let args = |items: &[Expr]| commas(items, ToString::to_string);
        match &self.kind {
            ExprKind::Int(n, _) => write!(f, "{n}"),
            ExprKind::Float(t) => f.write_str(t),
            ExprKind::Bool(b) => write!(f, "{b}"),
            ExprKind::Char(c) => match u8::try_from(*c) {
                Ok(c) if c.is_ascii_graphic() || c == b' ' => write!(f, "'{}'", c as char),
                _ => write!(f, "'\\x{c:x}'"),
            },
            ExprKind::Str(s) => write!(f, "{:?}", String::from_utf8_lossy(s)),
            ExprKind::Null => f.write_str("nullptr"),
            ExprKind::This => f.write_str("this"),
            ExprKind::Name(name) => write!(f, "{name}"),
            ExprKind::Unary(op, e) => write!(f, "{op}{e}"),
            ExprKind::After(op, e) => write!(f, "{e}{op}"),
            ExprKind::Binary(op, a, b) => write!(f, "({a} {op} {b})"),
            ExprKind::Assign(op, a, b) => write!(f, "{a} {op} {b}"),
            ExprKind::Conditional(c, a, b) => write!(f, "({c} ? {a} : {b})"),
            ExprKind::Call(callee, items) => write!(f, "{callee}({})", args(items)),
            ExprKind::Member(e, arrow, name) => write!(f, "{e}{}{name}", if *arrow { "->" } else { "." }),
            ExprKind::MemberPointer(e, arrow, m) => {
                write!(f, "({e}{}{m})", if *arrow { "->*" } else { ".*" })
            }
            ExprKind::Index(e, i) => write!(f, "{e}[{i}]"),
            ExprKind::Cast(CastKind::C, t, e) => write!(f, "({t}) {e}"),
            ExprKind::Cast(kind, t, e) => {
                let word = match kind {
                    CastKind::Static => "static_cast",
                    CastKind::Reinterpret => "reinterpret_cast",
                    CastKind::Const => "const_cast",
                    _ => "dynamic_cast",
                };
                write!(f, "{word}<{t}>({e})")
            }
            ExprKind::Construct(t, items) => write!(f, "{t}{{{}}}", args(items)),
            ExprKind::New(t, items, None) => write!(f, "new {t}({})", args(items)),
            ExprKind::New(t, _, Some(n)) => write!(f, "new {t}[{n}]"),
            ExprKind::PutAt(at, e) => write!(f, "({}) {e}", args(at)),
            ExprKind::Delete(_, e) => write!(f, "delete {e}"),
            ExprKind::Lambda(l) => write!(f, "[…]({}) {{…}}", commas(&l.params, |p| p.ty.to_string())),
            ExprKind::List(items) => write!(
                f,
                "{{{}}}",
                commas(items, |(n, e)| match n {
                    Some(n) => format!(".{n} = {e}"),
                    None => e.to_string(),
                })
            ),
            ExprKind::SizeofType(t) => write!(f, "sizeof({t})"),
            ExprKind::Sizeof(e) => write!(f, "sizeof({e})"),
            ExprKind::Expand(e) => write!(f, "{e}..."),
            ExprKind::Fold(op, e) => write!(f, "(... {op} {e})"),
            ExprKind::Type(t) => write!(f, "{t}"),
        }
    }
}
