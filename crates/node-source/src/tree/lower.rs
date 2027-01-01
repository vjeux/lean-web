//! Makes a Lean function of each function of a program that clang has read. A number or a pointer whose address nobody asks for is a variable of Lean;
//! everything else is in the store. What isn't known here stops when it is reached, with its name.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::rc::Rc;

use anyhow::{Context, Result, bail};

use super::body::Body;
use super::hand::Hands;
use super::json::{Id, Node};
use super::lean::{Function, Step};
use super::program::{Part, Program, Ty};
use crate::owners::one_of_variants;

/// A variable that lives as long as the program: its place in the store.
#[derive(Clone)]
pub enum Global {
    Variable(Id, Ty),
    /// Whether a `static` of a function has begun.
    Guard,
    Text(Vec<u8>, usize),
}

/// A function that isn't lowered with this file, or a variable of others.
#[derive(Clone)]
pub struct Outside {
    /// Whether it is the place of a variable.
    pub is_variable: bool,
    /// Whether its last argument is the object with the words of `...`.
    pub is_variadic: bool,
    /// The linker's name of it.
    pub of: String,
    pub whole: String,
    /// Its type in C++, as clang writes it, with the class of its object before it: what a parameter of `types` is there.
    pub declared: String,
    pub types: Vec<&'static str>,
    pub ret: &'static str,
}

/// A function whose address is asked for.
#[derive(Clone)]
pub struct Pointed {
    /// The linker's name of it, or its name in Lean when this program made it.
    pub of: String,
    /// Its declaration in C++.
    pub id: Option<Id>,
    /// The types of what it takes and gives, for one that this program made.
    pub types: Vec<&'static str>,
    pub ret: &'static str,
}

/// A class that the object of a call can be of: its table, the function that it has, and the ways to the class that is called and to the one with the function.
type Arm = (usize, String, usize, Vec<usize>, Id);

/// What an object does for a virtual function that a class of it has: the function by its linker's name, its parameters and what it gives, the place of the table in an `object` of that class, and
/// for one table, by its number, the steps.
pub struct ArmOf {
    pub of: String,
    pub whole: String,
    /// Its type in C++, with its class.
    pub declared: String,
    pub params: Vec<(String, &'static str)>,
    pub ret: &'static str,
    pub at: String,
    pub table: Option<(usize, Vec<Step>)>,
}

pub struct Lowering<'t> {
    pub p: Program<'t>,
    /// Whether every function without a body is one of another file.
    pub is_whole: bool,
    /// By the number of a file, whether its functions are answered by somebody else.
    answered: HashMap<u32, bool>,
    /// The functions that are refused, by the linker's names (`owners::Whose::Refused`): what calls one asks outside for it, and nobody reads its steps.
    pub closed: BTreeSet<String>,
    /// Whether functions of others may come in as a parameter, and those that do.
    pub has_outside: bool,
    pub outside: BTreeMap<String, Outside>,
    pub names: HashMap<String, String>,
    taken: BTreeSet<String>,
    /// The names that another one had already, each with what it was to be.
    pub likes: HashMap<String, String>,
    /// Whether this is one file of a program whose files are joined behind this (`linked`): then what all files decide together is left to that.
    pub is_part: bool,
    /// What each object with a table does for a virtual function, for the linker.
    pub arms_of: Vec<ArmOf>,
    /// The variables whose `static` has begun when a guard says so, by the number of the guard.
    pub guards: HashMap<usize, Id>,
    left: Vec<(String, Id)>,
    pub done: Vec<Function>,
    /// Why a function stops, by its name in Lean.
    pub refused: BTreeMap<String, String>,
    pub globals: Vec<Global>,
    /// What variables have from the beginning, by their numbers.
    pub known: BTreeMap<usize, super::expr::Data>,
    global_of: HashMap<Id, usize>,
    text_of: HashMap<(Vec<u8>, usize), usize>,
    /// The tables of virtual functions: a class, and where in it the table stands.
    pub tables: Vec<(Id, Vec<usize>)>,
    pub virtuals: BTreeMap<String, (Id, Id)>,
    /// The functions whose address is asked for.
    pub pointed: Vec<Pointed>,
    pub by_pointer: BTreeMap<String, (Vec<&'static str>, &'static str)>,
    pub blanks: BTreeSet<Id>,
    blank_names: HashMap<Id, String>,
    /// The names of enumerations that the functions use: what they are in C++, their place, type and number.
    pub enumerators: BTreeMap<String, (String, String, &'static str, String)>,
    enumerator_names: HashMap<Id, String>,
    /// The constants of classes and namespaces, each a function without parameters.
    constants: HashMap<Id, String>,
    /// How many bytes of a class have something in them, up to the end of its last part.
    pub data: HashMap<Id, usize>,
    /// Where the parts of each class begin.
    starts: HashMap<Id, Vec<Option<usize>>>,
    /// The first bit of each bit field.
    bit_starts: HashMap<(Id, usize), usize>,
    /// The names of the places of fields: what each is in C++, and how many bytes it is behind the beginning.
    pub fields: BTreeMap<String, (String, usize)>,
    field_names: HashMap<(Id, usize), String>,
    layouts: HashMap<Id, std::result::Result<(usize, usize), String>>,
    empties: HashMap<Id, Vec<(usize, Id)>>,
    /// The classes whose size isn't sure, with the reason. Only `sizeof` asks for that.
    pub unsure: BTreeMap<Id, String>,
    /// C++'s library by hand, those of its functions that are used, and each class that is an element of a container.
    pub hands: Option<Rc<Hands>>,
    pub handed: BTreeSet<String>,
    /// Whether the calls that a pointer or an object decides come in as a parameter, and what they are then: their names with the types of their arguments and of what they give.
    pub has_through: bool,
    pub throughs: BTreeMap<String, (Vec<String>, String)>,
    pub elements: HashMap<Id, String>,
    /// The functions that end what is shared, by what they end.
    pub end_functions: HashMap<String, String>,
}

/// What a virtual call does with an object that is of no class which has the function.
pub const NONE_OF_ITS_OWN: &str = "undefined \"a virtual function of an object that has none\"";

/// The words of Lean that no name can be, and those of `Node.Cpp` that one would hide.
const KEYWORDS: &[&str] = &[
    "abbrev",
    "at",
    "attribute",
    "axiom",
    "bif",
    "binder_predicate",
    "break",
    "by",
    "by_elab",
    "calc",
    "catch",
    "class",
    "coinductive",
    "coinductive_fixpoint",
    "continue",
    "decreasing_by",
    "def",
    "deriving",
    "do",
    "elab",
    "elab_rules",
    "else",
    "end",
    "example",
    "exists",
    "export",
    "extends",
    "finally",
    "for",
    "forall",
    "from",
    "fun",
    "generalizing",
    "have",
    "hiding",
    "if",
    "import",
    "in",
    "include",
    "include_str",
    "inductive",
    "inductive_fixpoint",
    "infix",
    "infixl",
    "infixr",
    "initialize",
    "instance",
    "let",
    "local",
    "macro",
    "macro_rules",
    "match",
    "matches",
    "max_prec",
    "meta",
    "mod_cast",
    "mut",
    "mutual",
    "namespace",
    "no_index",
    "nofun",
    "nomatch",
    "noncomputable",
    "nonrec",
    "notation",
    "omit",
    "opaque",
    "open",
    "partial",
    "partial_fixpoint",
    "postfix",
    "prefix",
    "private",
    "protected",
    "public",
    "recall",
    "renaming",
    "repeat",
    "reprove",
    "return",
    "scoped",
    "seal",
    "section",
    "set_option",
    "show",
    "simproc",
    "sorry",
    "structure",
    "suffices",
    "syntax",
    "termination_by",
    "then",
    "theorem",
    "try",
    "unless",
    "unsafe",
    "unseal",
    "until",
    "using",
    "variable",
    "where",
    "while",
    "with",
    "without_expected_type",
    "universe",
    "throwError",
    "run_cmd",
    "run_meta",
    "this",
    "not",
    "and",
    "or",
    "Type",
    "Prop",
    "Sort",
    "true",
    "false",
    "pure",
    "none",
    "some",
    "read",
    "write",
    "load",
    "store",
    "free",
    "alloc",
    "stop",
    "missing",
    "undefined",
    "add",
    "sub",
    "mul",
    "cast",
    "copy",
    "module",
    "forward",
    "distance",
    "retype",
    "settle",
    "countOf",
    "drop",
    "exact",
    "before",
    "negate",
    "quotient",
    "remainder",
    "shiftLeft",
    "shiftRight",
    "isTrue",
    "inBits",
    "toInt",
    "ofInt",
    "copyCell",
    "allocRaw",
    "allocArray",
    "gather",
    "scatter",
    "least",
    "most",
    "zero",
    "round",
    "default",
];

/// A name of C++ as a word of Lean.
pub fn word(name: &str) -> String {
    let mut out = String::new();
    for c in name.chars() {
        let as_word = match c {
            '+' => "Plus",
            '-' => "Minus",
            '*' => "Star",
            '/' => "Slash",
            '=' => "Is",
            '<' => "Less",
            '>' => "More",
            '!' => "Not",
            '&' => "And",
            '|' => "Or",
            '^' => "Xor",
            '%' => "Mod",
            '~' => "end_",
            '[' => "At",
            ']' => "",
            '(' => "Call",
            ')' => "",
            c if c.is_ascii_alphanumeric() || c == '_' => {
                out.push(c);
                continue;
            }
            _ => "_",
        };
        out += as_word;
    }
    let out = if name.contains("(lambda") {
        "lambda".to_string()
    } else if name.contains("(unnamed") || name.contains("(anonymous") {
        "unnamed".to_string()
    } else {
        out
    };
    let out = out.trim_start_matches('_').to_string();
    if out.is_empty() || out.starts_with(|c: char| c.is_ascii_digit()) {
        return format!("n{out}");
    }
    if KEYWORDS.contains(&out.as_str()) { out + "_" } else { out }
}

impl<'t> Lowering<'t> {
    pub fn of(p: Program<'t>) -> Lowering<'t> {
        Lowering {
            p,
            is_whole: false,
            answered: HashMap::new(),
            closed: BTreeSet::new(),
            has_outside: false,
            outside: BTreeMap::new(),
            names: HashMap::new(),
            taken: BTreeSet::new(),
            likes: HashMap::new(),
            is_part: false,
            arms_of: Vec::new(),
            guards: HashMap::new(),
            left: Vec::new(),
            done: Vec::new(),
            refused: BTreeMap::new(),
            globals: Vec::new(),
            known: BTreeMap::new(),
            global_of: HashMap::new(),
            text_of: HashMap::new(),
            tables: Vec::new(),
            virtuals: BTreeMap::new(),
            pointed: Vec::new(),
            by_pointer: BTreeMap::new(),
            blanks: BTreeSet::new(),
            blank_names: HashMap::new(),
            enumerators: BTreeMap::new(),
            enumerator_names: HashMap::new(),
            constants: HashMap::new(),
            unsure: BTreeMap::new(),
            data: HashMap::new(),
            starts: HashMap::new(),
            bit_starts: HashMap::new(),
            fields: BTreeMap::new(),
            field_names: HashMap::new(),
            layouts: HashMap::new(),
            empties: HashMap::new(),
            hands: None,
            handed: BTreeSet::new(),
            has_through: false,
            throughs: BTreeMap::new(),
            elements: HashMap::new(),
            end_functions: HashMap::new(),
        }
    }

    pub fn free_name(&mut self, like: &str) -> String {
        let mut name = like.to_string();
        let mut n = 2;
        while !self.taken.insert(name.clone()) {
            name = format!("{like}_{n}");
            n += 1;
        }
        if name != like {
            self.likes.insert(name.clone(), like.to_string());
        }
        name
    }

    /// The number of a table of virtual functions as an address. Functions have numbers of their own, so in a file that is joined with others a table says that it is one.
    pub fn table_text(&self, i: usize) -> String {
        if self.is_part { format!("Ptr.table {i}") } else { format!("Ptr.code {i}") }
    }

    /// The words of a name with its classes: the last three.
    fn whole_name(&self, whole: &str) -> String {
        let parts: Vec<String> =
            split_scopes(whole).iter().filter(|w| !w.is_empty()).map(|w| word(w)).collect();
        parts[parts.len().saturating_sub(3)..].join(".")
    }

    /// The name of a number of an enumeration, as a definition.
    pub fn enumerator(&mut self, id: Id, ty: &Ty) -> Result<String> {
        if let Some(name) = self.enumerator_names.get(&id) {
            return Ok(name.clone());
        }
        let n = self.p.node(id);
        let up = self.p.node(self.p.parent[id as usize]);
        let of = self.p.qualified.get(&self.p.parent[id as usize]).cloned().unwrap_or_default();
        // The names of an enumeration without `class` are those of what is around it.
        let of = if up.say("scopedEnumTag").is_some() {
            of
        } else {
            of.rsplit_once("::").map_or(String::new(), |(s, _)| s.to_string())
        };
        let whole = if of.is_empty() { n.name.to_string() } else { format!("{of}::{}", n.name) };
        let value = super::expr::literal(&self.p.enumerated(id)?.to_string(), ty)?;
        let name = self.whole_name(&whole);
        let name = self.free_name(&if name.contains('.') { name } else { format!("k.{name}") });
        self.enumerators.insert(name.clone(), (whole, self.p.place(n), ty.lean(), value));
        self.enumerator_names.insert(id, name.clone());
        Ok(name)
    }

    /// The name of a constant that isn't in a function, whose value is worked out where somebody asks for it.
    pub fn constant(&mut self, id: Id, init: Id, ty: &Ty) -> Result<String> {
        if let Some(name) = self.constants.get(&id) {
            return Ok(name.clone());
        }
        let n = self.p.node(id);
        let up = self.p.around(self.p.parent[id as usize], |n| {
            super::program::is_class(n)
                || n.kind == "NamespaceDecl" && !n.name.is_empty() && !n.is("isInline")
        });
        let of = up.and_then(|u| self.p.qualified.get(&u).cloned()).unwrap_or_else(|| self.p.scope_of(id));
        let whole = if of.is_empty() { n.name.to_string() } else { format!("{of}::{}", n.name) };
        let mut body = Body::of(self, id);
        let v = body.whole(|b| {
            let v = b.value(init)?;
            b.emit(Step::Return(v));
            Ok(())
        });
        v?;
        let steps = body.take();
        let name = self.whole_name(&whole);
        let name = self.free_name(&if name.contains('.') { name } else { format!("k.{name}") });
        self.constants.insert(id, name.clone());
        let place = self.p.place(n);
        self.done.push(Function {
            name: name.clone(),
            of: whole,
            place,
            params: vec![],
            ret: ty.lean().to_string(),
            steps,
        });
        Ok(name)
    }

    /// The name in Lean of a function that has a body, which is lowered then.
    pub fn function(&mut self, decl: Id) -> Option<(String, Id)> {
        if let Some(found) = self.by_hand(decl) {
            return Some(found);
        }
        if self.is_closed(decl) {
            return self.outside(decl).map(|name| (name, decl));
        }
        let n = self.p.node(decl);
        let id = *self.p.defined.get(&*n.mangled)?;
        if let Some(name) = self.names.get(&*n.mangled) {
            return Some((name.clone(), id));
        }
        let name = self.name_of(id);
        self.names.insert(n.mangled.to_string(), name.clone());
        self.left.push((name.clone(), id));
        Some((name, id))
    }

    /// A name in Lean for a function of C++.
    pub fn name_of(&mut self, id: Id) -> String {
        let n = self.p.node(id);
        let whole = self.p.qualified.get(&id).cloned().unwrap_or_else(|| n.name.to_string());
        // A class whose name is that of a type here gets another one.
        let known =
            ["Ptr", "Cell", "Store", "Double", "Single", "Whole", "Scalar", "Stop", "Exit", "M", "Library"];
        let own = |w: &str| if known.contains(&w) { format!("{w}_") } else { w.to_string() };
        let mut parts: Vec<String> =
            split_scopes(&whole).iter().filter(|w| !w.is_empty()).map(|w| own(&word(w))).collect();
        // The class says its arguments, and a function that stands beside others of its name says its line.
        if let Ok(class) = self.p.parent_class(id)
            && parts.len() >= 2
        {
            let k = parts.len() - 2;
            for a in self.p.short_arguments(class) {
                parts[k] += &format!("_{a}");
            }
            if self.p.is_overloaded(class, &n.name) {
                parts[k + 1] += &format!("_{}", self.p.node(id).line);
            }
        }
        let keep = parts.len().saturating_sub(3);
        self.free_name(&parts[keep..].join("."))
    }

    /// What a function is called here, wherever it is from.
    pub fn named(&mut self, f: Id) -> Option<String> {
        if let Some(name) = self.outside(f).or_else(|| self.function(f).map(|g| g.0)) {
            return Some(name);
        }
        let whole = self.p.qualified.get(&f)?;
        let is_of_library = !whole.contains("::") || whole.starts_with("std::");
        let of = super::object::LIBRARY.iter().find(|(n, _)| is_of_library && *n == &*self.p.node(f).name)?;
        Some(format!("Library.{}", of.1))
    }

    /// Whether a function stands in a library that does what a standard says (`config::is_answered`).
    fn is_answered(&mut self, f: Id) -> bool {
        let at = self.p.defined.get(&*self.p.node(f).mangled).copied().unwrap_or(f);
        let file = self.p.node(at).file;
        if let Some(known) = self.answered.get(&file) {
            return *known;
        }
        let answered = crate::config::is_answered(super::json::short(&self.p.tree.files[file as usize]));
        self.answered.insert(file, answered);
        answered
    }

    /// Whether a function is refused.
    fn is_closed(&self, f: Id) -> bool {
        !self.closed.is_empty() && self.closed.contains(&one_of_variants(&self.p.node(f).mangled))
    }

    /// Whether nothing of a function with steps is made into Lean unless something here calls it: it stands in a library that does what a standard says, also where the compiler made it, or looks into the bytes of
    /// V8's own objects.
    pub fn is_elsewhere(&mut self, f: Id) -> bool {
        let is_v8 = self.p.qualified.get(&f).is_some_and(|whole| whole.starts_with("v8::"));
        self.is_answered(f) || is_v8 && self.is_raw(f)
    }

    /// The name of a function that isn't lowered with this file: one of V8's API, of a library that does what a standard says, or of another file of Node, or one that is refused. It comes in as a parameter.
    pub fn outside(&mut self, f: Id) -> Option<String> {
        if !self.has_outside || self.by_hand(f).is_some() {
            return None;
        }
        let n = self.p.node(f);
        let whole = self.p.qualified.get(&f)?.clone();
        let is_defined = self.p.defined.contains_key(&*n.mangled);
        // What V8's headers do themselves is read, unless they look into the bytes of V8's own objects; the rest of its API is V8's.
        let is_v8 = whole.starts_with("v8::");
        let is_library = !is_defined && super::object::LIBRARY.iter().any(|(of, _)| *of == &*n.name)
            || n.name.starts_with("__builtin_");
        // What the compiler makes by itself, such as a copy, it makes in each file that uses it: one without steps is called by nobody there.
        let is_by_itself = n.is("isImplicit") || n.say("explicitlyDefaulted") == Some("default");
        let is_closed = self.is_closed(f);
        let is_answered = !is_by_itself && self.is_answered(f);
        let is_outside = if is_answered || is_closed {
            true
        } else if is_v8 {
            !is_defined || self.is_raw(*self.p.defined.get(&*n.mangled).unwrap_or(&f))
        } else {
            !is_defined && !is_library && (whole.starts_with("node::") || self.is_whole)
        };
        if !is_outside || self.is_part && !is_closed && !is_v8 && !is_defined && is_by_itself {
            return None;
        }
        // One of a header is the same in every file, also when it is `static` there.
        let of = if is_answered { n.mangled.split('@').next().unwrap_or(&n.mangled) } else { &n.mangled };
        let (params, ret) = signature(self, f);
        let types: Vec<&'static str> = params.iter().map(|p| p.1).collect();
        let base: Vec<String> = split_scopes(&whole).iter().map(|w| word(w)).collect();
        let base = base.join("_");
        let mut name = base.clone();
        let mut k = 2;
        while self.outside.get(&name).is_some_and(|o| o.of != *of) {
            name = format!("{base}_{k}");
            k += 1;
        }
        self.outside.insert(
            name.clone(),
            Outside {
                is_variable: false,
                is_variadic: super::object::is_variadic(n),
                of: of.to_string(),
                whole,
                declared: declared(self, f),
                types,
                ret,
            },
        );
        Some(format!("outside.{name}"))
    }

    /// A variable that nobody defines here, such as `stderr`: where it is comes from outside.
    pub fn variable_of_others(&mut self, id: Id) -> Option<String> {
        let n = self.p.node(id);
        let is_elsewhere = n.say("storageClass") == Some("extern")
            && !n
                .inner
                .iter()
                .any(|i| self.p.node(*i).kind.ends_with("Expr") || self.p.node(*i).kind.ends_with("Literal"));
        if !(self.has_outside && self.is_whole && is_elsewhere) {
            return None;
        }
        let name = format!("place_of_{}", word(&n.name));
        self.outside.entry(name.clone()).or_insert_with(|| Outside {
            is_variable: true,
            is_variadic: false,
            of: if n.mangled.is_empty() { n.name.to_string() } else { n.mangled.to_string() },
            whole: n.name.to_string(),
            declared: String::new(),
            types: vec![],
            ret: "Ptr",
        });
        Some(format!("outside.{name}"))
    }

    /// Whether a function of V8's headers asks `v8::internal` for the bytes of an object, itself or through others of them.
    fn is_raw(&mut self, f: Id) -> bool {
        if let Some(known) = self.p.raw.get(&f) {
            return *known;
        }
        self.p.raw.insert(f, false);
        let mut left = vec![f];
        let mut named = Vec::new();
        while let Some(at) = left.pop() {
            let n = self.p.node(at);
            named.extend(self.p.referred(n, "referencedDecl"));
            named.extend(self.p.referred(n, "referencedMemberDecl"));
            left.extend(&n.inner);
        }
        named.retain(|d| super::program::is_function(self.p.node(*d)));
        let found = named.into_iter().any(|d| {
            let whole = self.p.qualified.get(&d).cloned().unwrap_or_default();
            let of = self.p.defined.get(&*self.p.node(d).mangled).copied();
            whole.starts_with("v8::internal::Internals")
                || whole.starts_with("v8::internal::HandleHelper")
                || whole.starts_with("v8::") && of.is_some_and(|d| self.is_raw(d))
        });
        self.p.raw.insert(f, found);
        found
    }

    /// The address of a function that this program made.
    pub fn code_of(&mut self, name: &str, types: Vec<&'static str>, ret: &'static str) -> String {
        let i = self.pointed.iter().position(|p| p.id.is_none() && p.of == name).unwrap_or_else(|| {
            self.pointed.push(Pointed { of: name.to_string(), id: None, types, ret });
            self.pointed.len() - 1
        });
        format!("(Ptr.code {i})")
    }

    /// What calls a function by its address, with arguments of these types.
    pub fn through(&mut self, types: Vec<&'static str>, ret: &'static str) -> String {
        let name = super::linked::by_pointer_named(&types, ret);
        self.by_pointer.insert(name.clone(), (types, ret));
        self.decided(name)
    }

    /// The name of a call that a pointer or an object decides, where it stands in a function.
    fn decided(&self, name: String) -> String {
        if self.has_through { format!("through.{name}") } else { name }
    }

    /// Such a call as a function of its own, which knows all functions that it can lead to.
    fn add_decided(
        &mut self,
        name: String,
        of: &str,
        params: Vec<(String, &'static str)>,
        ret: &'static str,
        steps: Vec<Step>,
    ) {
        if self.has_through {
            let types = params.iter().map(|p| p.1.to_string()).collect();
            self.throughs.insert(name.clone(), (types, ret.to_string()));
            self.add(format!("called.{name}"), of, params, ret, steps);
        } else {
            self.add(name, of, params, ret, steps);
        }
    }

    pub fn run(&mut self) {
        while let Some((name, id)) = self.left.pop() {
            let f = self.lowered(name, id);
            self.done.push(f);
        }
    }

    pub fn add(
        &mut self,
        name: String,
        of: &str,
        params: Vec<(String, &'static str)>,
        ret: &'static str,
        steps: Vec<Step>,
    ) {
        self.done.push(Function {
            name,
            of: of.to_string(),
            place: "made here".to_string(),
            params: owned(params),
            ret: ret.to_string(),
            steps,
        });
    }

    fn lowered(&mut self, name: String, id: Id) -> Function {
        let n = self.p.node(id);
        let of = self.p.qualified.get(&id).cloned().unwrap_or_default();
        let place = self.p.place(n);
        let mut body = Body::of(self, id);
        match body.function(id) {
            Ok((params, ret)) => {
                let steps = body.take();
                Function { name, of, place, params: owned(params), ret: ret.to_string(), steps }
            }
            Err(why) => {
                let why = format!("{why:#}");
                let (params, ret) = signature(self, id);
                self.refused.insert(name.clone(), why.clone());
                let steps = vec![Step::Do(format!("missing {:?}", ascii(&why)))];
                Function { name, of, place, params: owned(params), ret: ret.to_string(), steps }
            }
        }
    }

    pub fn global(&mut self, id: Id, ty: Ty) -> usize {
        if let Some(i) = self.global_of.get(&id) {
            return *i;
        }
        let i = self.globals.len();
        self.globals.push(Global::Variable(id, ty));
        self.global_of.insert(id, i);
        i
    }

    pub fn guard(&mut self, of: Id) -> usize {
        self.globals.push(Global::Guard);
        self.guards.insert(self.globals.len() - 1, of);
        self.globals.len() - 1
    }

    pub fn text(&mut self, units: Vec<u8>, size: usize) -> usize {
        if let Some(i) = self.text_of.get(&(units.clone(), size)) {
            return *i;
        }
        self.globals.push(Global::Text(units.clone(), size));
        self.text_of.insert((units, size), self.globals.len() - 1);
        self.globals.len() - 1
    }

    pub fn table(&mut self, class: Id, path: Vec<usize>) -> usize {
        let key = (class, path);
        if let Some(i) = self.tables.iter().position(|t| *t == key) {
            return i;
        }
        self.tables.push(key);
        self.tables.len() - 1
    }

    /// The function that asks an object which function is meant: its name, which is written when all classes are known.
    pub fn virtual_call(&mut self, f: Id, class: Id) -> Result<String> {
        let class =
            if super::program::is_class(self.p.node(class)) { class } else { self.p.parent_class(f)? };
        let name = format!("virtual_{}_{}", word(&self.p.node(f).name), f);
        self.virtuals.insert(name.clone(), (f, class));
        Ok(self.decided(name))
    }

    /// For a virtual function: each class that an object can be of, with the function that it has and the ways in it.
    fn arms(&mut self, f: Id, class: Id) -> Result<Vec<Arm>> {
        let own = self.p.table_places(class)?.first().cloned().unwrap_or_default();
        let mut out = Vec::new();
        for (i, (of, path)) in self.tables.clone().into_iter().enumerate() {
            let Some(way) = self.p.path_to(of, class)? else { continue };
            let mut whole = way.clone();
            whole.extend(&own);
            if whole != path {
                continue;
            }
            let Some(g) = self.p.overrider(of, f)? else { continue };
            // An object of a class where nobody has written it is only there while its base begins or ends, and C++ gives a call of it no meaning ([class.abstract]).
            if self.p.node(g).is("pure") && !self.p.defined.contains_key(&*self.p.node(g).mangled) {
                continue;
            }
            let found = self.function(g).or_else(|| {
                // Its steps stand in another file.
                let name = if self.is_part { self.outside(g) } else { None };
                name.map(|name| (name, g))
            });
            let Some((name, g)) = found else { continue };
            let holder = self.p.parent_class(g)?;
            let to = self.p.path_to(of, holder)?.unwrap_or_default();
            out.push((i, name, way.len(), to, g));
        }
        Ok(out)
    }

    /// Every virtual function that a class declares which is a part of an object with a table here: another file can call each of them.
    fn virtuals_of_tables(&mut self) -> Result<Vec<(Id, Id)>> {
        let mut seen: BTreeSet<Id> = BTreeSet::new();
        let mut left: Vec<Id> = self.tables.iter().map(|t| t.0).collect();
        let mut out = Vec::new();
        while let Some(class) = left.pop() {
            if !seen.insert(class) {
                continue;
            }
            for part in self.p.class(class)?.parts {
                if let Part::Base(b) = part {
                    left.push(b);
                }
            }
            for f in self.p.node(class).inner.clone() {
                let n = self.p.node(f);
                let is_one = super::program::is_function(n) && !n.mangled.is_empty() && self.p.is_virtual(f);
                if is_one {
                    out.push((f, class));
                }
            }
        }
        Ok(out)
    }

    /// The parameters of a virtual call, what it gives, and the place of the table in its object.
    #[expect(clippy::type_complexity, reason = "three things that belong to one call")]
    fn head_of(&mut self, f: Id, class: Id) -> Result<(Vec<(String, &'static str)>, &'static str, String)> {
        let (mut params, ret) = signature(self, f);
        params.iter_mut().for_each(|p| {
            if p.0 == "this" {
                p.0 = "object".to_string()
            }
        });
        let own = self.p.table_places(class)?.first().cloned().unwrap_or_default();
        let at = self.part_of(class, &own, "object")?;
        Ok((params, ret, at))
    }

    fn steps_of_arm(
        &mut self,
        f: Id,
        class: Id,
        params: &[(String, &'static str)],
        arm: Arm,
    ) -> Result<Vec<Step>> {
        let (i, g, out, to, own) = arm;
        let of = self.tables[i].0;
        let way = self.p.path_to(of, class)?.context("a base")?;
        debug_assert_eq!(way.len(), out);
        let object = self.whole_of(of, &way, "object")?;
        let object = self.part_of(of, &to, &object)?;
        let args: Vec<String> =
            params.iter().map(|(x, _)| if x == "object" { object.clone() } else { x.clone() }).collect();
        let mut arm = vec![];
        match self.other_result(f, own)? {
            // An override can give a pointer to a class that has the one of the function that it takes the place of as a part.
            Some((from, way)) => {
                arm.push(Step::Bind(
                    "given".to_string(),
                    "Ptr".to_string(),
                    format!("{g} {}", args.join(" ")),
                ));
                let to = self.part_of(from, &way, "given")?;
                arm.push(Step::Return(format!("(if given == Ptr.null then Ptr.null else {to})")));
            }
            None => arm.push(Step::Return(format!("(← {g} {})", args.join(" ")))),
        }
        Ok(arm)
    }

    /// What the objects of this file do for virtual functions, whoever calls them, and the calls of this file.
    fn arms_for_the_linker(&mut self) -> Result<()> {
        let called: Vec<(Id, Id)> = self.virtuals.values().copied().collect();
        let of_tables = self.virtuals_of_tables()?;
        let mut done: BTreeSet<Id> = BTreeSet::new();
        for (f, class) in called.into_iter().chain(of_tables) {
            if !done.insert(f) {
                continue;
            }
            let (params, ret, at) = self.head_of(f, class)?;
            let of = self.p.node(f).mangled.to_string();
            let whole = self.p.qualified.get(&f).cloned().unwrap_or_default();
            let declared = declared(self, f);
            let head = |table| ArmOf {
                of: of.clone(),
                whole: whole.clone(),
                declared: declared.clone(),
                params: params.clone(),
                ret,
                at: at.clone(),
                table,
            };
            self.arms_of.push(head(None));
            for arm in self.arms(f, class)? {
                let i = arm.0;
                let steps = self.steps_of_arm(f, class, &params, arm)?;
                self.arms_of.push(head(Some((i, steps))));
            }
        }
        Ok(())
    }

    /// The class to which an override gives a pointer or a reference when it isn't the one that `f` gives, and the way from it to that one.
    fn other_result(&mut self, f: Id, own: Id) -> Result<Option<(Id, Vec<usize>)>> {
        let of = |p: &Program, id: Id| -> Option<Id> {
            let text = returned_text(p.node(id).whole_type()).ok()?.trim_end_matches("const").trim_end();
            match p.ty(text.strip_suffix(['*', '&'])?.trim(), id) {
                Ok(Ty::Class(c)) => Some(c),
                _ => None,
            }
        };
        let (Some(to), Some(from)) = (of(&self.p, f), of(&self.p, own)) else { return Ok(None) };
        if to == from {
            return Ok(None);
        }
        Ok(Some((from, self.p.path_to(from, to)?.context("the class that an override gives")?)))
    }

    /// Everything that a program needs beside its functions: the calls that an object or a pointer decides, and the variables that begin before `main`.
    pub fn finish(&mut self) -> Result<Vec<(Id, String)>> {
        let mut begun: BTreeMap<Id, String> = BTreeMap::new();
        // What the compiler knows is there before anything is computed.
        let mut computed: BTreeSet<Id> = BTreeSet::new();
        loop {
            self.run();
            let before = (self.names.len(), self.globals.len(), self.tables.len(), self.virtuals.len());
            for (f, class) in self.virtuals.values().copied().collect::<Vec<_>>() {
                self.arms(f, class)?;
            }
            if self.is_part {
                for (f, class) in self.virtuals_of_tables()? {
                    self.arms(f, class)?;
                }
            }
            for i in 0..self.globals.len() {
                let Global::Variable(id, ty) = self.globals[i].clone() else { continue };
                let v = self.p.node(id);
                let in_function =
                    self.p.around(self.p.parent[id as usize], super::program::is_function).is_some();
                if begun.contains_key(&id) || in_function && !v.is("constexpr") {
                    continue;
                }
                let Some(e) = v.inner.iter().copied().find(|c| {
                    !self.p.node(*c).kind.ends_with("Attr") && !self.p.node(*c).kind.starts_with("Template")
                }) else {
                    continue;
                };
                if let Some(data) = Body::of(self, id).cell(&ty, e) {
                    begun.insert(id, String::new());
                    self.known.insert(i, data);
                    continue;
                }
                let name = self.free_name(&format!("begin_{}", word(&v.name)));
                begun.insert(id, name.clone());
                if !Body::of(self, id).is_constant(e, 0) {
                    computed.insert(id);
                }
                let mut body = Body::of(self, id);
                let done = body.whole(|b| b.begin(&ty, &format!("(Ptr.to {i} 0)"), e)).map(|()| body.take());
                let steps = done.unwrap_or_else(|why| {
                    let why = format!("{why:#}");
                    self.refused.insert(name.clone(), why.clone());
                    vec![Step::Do(format!("missing {:?}", ascii(&why)))]
                });
                self.add(name, &v.name, vec![], "Unit", steps);
            }
            if before == (self.names.len(), self.globals.len(), self.tables.len(), self.virtuals.len())
                && self.left.is_empty()
            {
                break;
            }
        }
        if self.is_part {
            self.arms_for_the_linker()?;
        } else {
            for (name, (f, class)) in self.virtuals.clone() {
                let (params, ret, at) = self.head_of(f, class)?;
                let mut steps = vec![Step::Bind(
                    "t0".to_string(),
                    "Ptr".to_string(),
                    format!("load Ptr {}", super::body::paren(&at)),
                )];
                for arm in self.arms(f, class)? {
                    let i = arm.0;
                    let arm = self.steps_of_arm(f, class, &params, arm)?;
                    steps.push(Step::If(format!("t0 == Ptr.code {i}"), arm, vec![]));
                }
                steps.push(Step::Stop(NONE_OF_ITS_OWN.to_string()));
                self.add_decided(name.clone(), "a virtual call", params, ret, steps);
            }
        }
        // Naming a function can ask for one that isn't there yet.
        loop {
            let before = (self.names.len(), self.done.len());
            self.pointed.clone().iter().filter_map(|p| p.id).for_each(|id| drop(self.named(id)));
            self.run();
            if before == (self.names.len(), self.done.len()) {
                break;
            }
        }
        for (name, (types, ret)) in if self.is_part { BTreeMap::new() } else { self.by_pointer.clone() } {
            let mut params = vec![("f".to_string(), "Ptr")];
            let types: Vec<&'static str> = types;
            params.extend(types.iter().enumerate().map(|(i, t)| (format!("a{i}"), *t)));
            let args: Vec<String> = (0..types.len()).map(|i| format!("a{i}")).collect();
            let mut steps = vec![];
            for (i, f) in self.pointed.clone().into_iter().enumerate() {
                let (own, gives) = match f.id {
                    Some(id) => {
                        let (own, gives) = signature(self, id);
                        (own.iter().map(|p| p.1).collect::<Vec<_>>(), gives)
                    }
                    None => (f.types.clone(), f.ret),
                };
                if own != types || gives != ret {
                    continue;
                }
                let Some(g) = f.id.map_or(Some(f.of.clone()), |id| self.named(id)) else { continue };
                steps.push(Step::If(
                    format!("f == Ptr.code {i}"),
                    vec![Step::Return(format!("(← {g} {})", args.join(" ")))],
                    vec![],
                ));
            }
            if self.is_whole {
                // The function of somebody else: what it does is up to them.
                let types: Vec<&'static str> = std::iter::once("Ptr").chain(types.iter().copied()).collect();
                self.outside.insert(
                    name.clone(),
                    Outside {
                        is_variable: false,
                        is_variadic: false,
                        of: String::new(),
                        whole: "a function that others gave".to_string(),
                        declared: String::new(),
                        types,
                        ret,
                    },
                );
                steps.push(Step::If(
                    "f == Ptr.null".to_string(),
                    vec![Step::Do("undefined \"a call of null\"".to_string())],
                    vec![],
                ));
                steps.push(Step::Return(
                    format!("(← outside.{name} f {})", args.join(" ")).replace(" )", ")"),
                ));
            } else {
                steps.push(Step::Do(
                    "undefined \"a call through a pointer that leads to no such function\"".to_string(),
                ));
            }
            self.add_decided(name, "a call through a pointer", params, ret, steps);
        }
        let mut begun: Vec<(Id, String)> = begun.into_iter().filter(|(_, f)| !f.is_empty()).collect();
        begun.sort_by_key(|(id, _)| (computed.contains(id), *id));
        Ok(begun)
    }

    /// The sizes of the classes, the places of their fields and the numbers of enumerations that somebody asks for.
    pub fn numbers(&mut self) -> Result<Vec<super::linked::Number>> {
        let with_fields: BTreeSet<Id> = self.field_names.keys().map(|(c, _)| *c).collect();
        for id in with_fields {
            self.blank(&Ty::Class(id))?;
        }
        let mut out = Vec::new();
        for id in self.blanks.clone() {
            let args = super::program::arguments(&self.p, self.p.node(id)).join(", ");
            let args = if args.is_empty() { args } else { format!("<{args}>") };
            out.push(super::linked::Number {
                name: self.blank(&Ty::Class(id))?,
                doc: format!("How many bytes a `{}{args}` has.", self.p.name_of_class(id)),
                ty: "Nat".to_string(),
                value: self.layout(&Ty::Class(id))?.0.to_string(),
            });
        }
        for ((class, _), name) in &self.field_names {
            let (whole, n) = &self.fields[name];
            let args = super::program::arguments(&self.p, self.p.node(*class)).join(", ");
            let args = if args.is_empty() { args } else { format!(" of <{args}>") };
            out.push(super::linked::Number {
                name: name.clone(),
                doc: format!("The place of `{whole}`{args}."),
                ty: "Nat".to_string(),
                value: n.to_string(),
            });
        }
        for (name, (whole, place, ty, value)) in &self.enumerators {
            out.push(super::linked::Number {
                name: name.clone(),
                doc: format!("`{whole}`, {place}"),
                ty: ty.to_string(),
                value: value.clone(),
            });
        }
        out.sort_by(|a, b| a.name.cmp(&b.name));
        Ok(out)
    }

    /// The cells of the classes, in an order in which each comes behind those in it.
    pub fn cells(&mut self) -> Result<String> {
        let mut out = String::new();
        let mut done = BTreeSet::new();
        for g in self.globals.clone() {
            if let Global::Variable(_, ty) = g {
                self.blank(&ty)?;
            }
        }
        let with_fields: BTreeSet<Id> = self.field_names.keys().map(|(c, _)| *c).collect();
        for id in with_fields {
            self.blank(&Ty::Class(id))?;
        }
        for id in self.blanks.clone() {
            self.cell_of(id, &mut done, &mut out)?;
        }
        Ok(out)
    }

    fn cell_of(&mut self, id: Id, done: &mut BTreeSet<Id>, out: &mut String) -> Result<()> {
        if !done.insert(id) {
            return Ok(());
        }
        let class = self.p.class(id)?;
        let size = self.layout(&Ty::Class(id))?.0;
        out.push_str(&format!(
            "/-- How many bytes a `{}` has. -/\n@[simp] abbrev {} : Nat := {size}\n\n",
            class.name.replace("-/", ""),
            self.blank(&Ty::Class(id))?
        ));
        // The places of those of its fields that somebody asks for.
        let mut own: Vec<(usize, String)> = self
            .field_names
            .iter()
            .filter(|((c, _), _)| *c == id)
            .map(|((_, i), name)| (*i, name.clone()))
            .collect();
        own.sort();
        for (_, name) in own {
            let (whole, n) = self.fields[&name].clone();
            out.push_str(&format!(
                "/-- The place of `{}`. -/\n@[simp] abbrev {name} : Nat := {n}\n\n",
                whole.replace("-/", "")
            ));
        }
        Ok(())
    }

    /// How many bytes a value has, and what its address is a multiple of, on x86-64.
    pub fn layout(&mut self, ty: &Ty) -> Result<(usize, usize)> {
        if let Ty::Class(id) = ty {
            if let Some(known) = self.layouts.get(id) {
                return known.clone().map_err(anyhow::Error::msg);
            }
            // A class that is in itself has no size.
            self.layouts
                .insert(*id, Err(format!("the size of `{}`, which is in itself", self.p.node(*id).name)));
            let found = self.laid_out(ty);
            self.layouts.insert(*id, found.as_ref().map(|l| *l).map_err(|e| format!("{e:#}")));
            return found;
        }
        self.laid_out(ty)
    }

    fn laid_out(&mut self, ty: &Ty) -> Result<(usize, usize)> {
        Ok(match ty {
            Ty::Void => (1, 1),
            Ty::Whole(n) => {
                let size = match *n {
                    "Bool" | "Int8" | "UInt8" => 1,
                    "Int16" | "UInt16" => 2,
                    "Int32" | "UInt32" => 4,
                    "UInt128" => 16,
                    _ => 8,
                };
                (size, size)
            }
            Ty::Single => (4, 4),
            Ty::Double | Ty::Pointer => (8, 8),
            Ty::Member => (16, 8),
            Ty::Wide => (16, 16),
            Ty::Array(of, n) => {
                let (size, align) = self.layout(of)?;
                (size * n, align)
            }
            Ty::Class(id)
                if let Some(size) =
                    self.hands.as_ref().and_then(|h| h.size_of(self.p.qualified.get(id)?)) =>
            {
                self.data.insert(*id, size);
                // The bases of a stream, and the container in a queue, stand where the object does.
                let name = self.p.node(*id).name.to_string();
                let has_parts = super::hand::WITH_BASES.contains(&name.as_str())
                    || ["queue", "priority_queue", "stack"].contains(&name.as_str());
                let n = if has_parts { self.p.class(*id)?.parts.len() } else { 0 };
                self.starts.insert(*id, vec![Some(0); n]);
                self.empties.insert(*id, vec![]);
                (size, 8)
            }
            Ty::Class(id) => {
                let class = self.p.class(*id)?;
                let is_packed = self.has_attribute(*id, "PackedAttr");
                // Where the next part begins, in bits. A bit field goes on in the number of the one before as long as it has room.
                let (mut end, mut align) = (0usize, 1usize);
                let mut most = 0usize;
                let mut starts = Vec::new();
                // The classes without anything in them that are in this one, with their places: two of one type never have the same.
                let mut empties: Vec<(usize, Id)> = Vec::new();
                for part in &class.parts {
                    let mut is_empty = false;
                    let mut inner = Vec::new();
                    let (s, a) = match part {
                        Part::Table => (8, 8),
                        Part::Base(b) => {
                            self.p.class(*b)?;
                            is_empty = self.p.node(*b).is("isEmpty");
                            inner = self.empties_of(&Ty::Class(*b))?;
                            if let Some(why) = self.unsure.get(b).cloned() {
                                self.unsure.insert(*id, why);
                            }
                            // What follows a base that is no plain struct of C begins in the bytes that are left at its end.
                            self.shared(*b)?
                        }
                        Part::Field(f, t) => {
                            if let Some(w) = class.bits.get(f) {
                                let (s, a) = self.layout(t)?;
                                // One without a name asks nothing of the class around it (x86-64 psABI 3.1.2).
                                let a = if self.p.node(*f).name.is_empty() || is_packed { 1 } else { a };
                                if *w == 0 || !is_packed && end / (8 * s) != (end + w - 1) / (8 * s) {
                                    end = end.next_multiple_of(8 * s);
                                }
                                let first = if class.is_union { 0 } else { end };
                                self.bit_starts.insert((*id, starts.len()), first);
                                starts.push(Some(first / 8));
                                end += w;
                                most = most.max(*w);
                                align = align.max(a);
                                continue;
                            }
                            inner = self.empties_of(t)?;
                            let (s, a) = match t {
                                Ty::Class(c) if self.is_shared(*f) => {
                                    is_empty = self.p.node(*c).is("isEmpty");
                                    self.shared(*c)?
                                }
                                _ => self.layout(t)?,
                            };
                            let a = if is_packed || self.has_attribute(*f, "PackedAttr") { 1 } else { a };
                            (s, a.max(self.aligned(*f).unwrap_or(1)))
                        }
                    };
                    align = align.max(a);
                    if class.is_union {
                        starts.push(Some(0));
                        most = most.max(8 * s);
                        continue;
                    }
                    // An empty one comes to the beginning when it can, and leaves the place behind the others free (Itanium C++ ABI 2.4).
                    let next = end.next_multiple_of(8 * a) / 8;
                    let is_taken = |at: usize| inner.iter().any(|(o, c)| empties.contains(&(at + o, *c)));
                    let mut at = if is_empty && !is_taken(0) { 0 } else { next };
                    while is_taken(at) {
                        at += a;
                    }
                    starts.push(Some(at));
                    empties.extend(inner.iter().map(|(o, c)| (at + o, *c)));
                    let own = if is_empty {
                        let (Part::Base(c) | Part::Field(_, Ty::Class(c))) = part else {
                            bail!("an empty part")
                        };
                        self.layout(&Ty::Class(*c))?.0
                    } else {
                        s
                    };
                    if !is_empty {
                        end = 8 * (at + s);
                    }
                    most = most.max(8 * (at + own)).max(end);
                }
                let size = if class.is_union { most } else { most.max(end) }.div_ceil(8);
                self.empties.insert(*id, empties);
                // `alignas` says how far apart objects stand at least.
                let mut attributes: Vec<Id> = self.p.node(*id).inner.clone();
                attributes.extend(
                    self.p
                        .node(*id)
                        .inner
                        .iter()
                        .filter(|c| self.p.node(**c).kind == "FieldDecl")
                        .flat_map(|c| self.p.node(*c).inner.clone()),
                );
                for c in attributes.into_iter().filter(|c| self.p.node(*c).kind == "AlignedAttr") {
                    match self
                        .p
                        .node(c)
                        .inner
                        .iter()
                        .find_map(|x| self.p.node(*x).say("value"))
                        .and_then(|v| v.parse::<usize>().ok())
                    {
                        Some(a) => align = align.max(a),
                        None => {
                            self.unsure.insert(*id, "an `alignas` that doesn't say its number".to_string());
                        }
                    }
                }
                self.data.insert(*id, size);
                self.starts.insert(*id, starts);
                (size.max(1).next_multiple_of(align), align)
            }
        })
    }

    fn has_attribute(&self, id: Id, kind: &str) -> bool {
        self.p.node(id).inner.iter().any(|c| self.p.node(*c).kind == kind)
    }

    /// What `alignas` says at a declaration.
    fn aligned(&self, id: Id) -> Option<usize> {
        let n = self.p.node(id);
        let said = |c: &Id| {
            let of = self.p.node(*c);
            (of.kind == "AlignedAttr")
                .then(|| of.inner.iter().find_map(|x| self.p.node(*x).say("value")?.parse().ok()))?
        };
        n.inner.iter().filter_map(said).max()
    }

    /// The classes without anything in them that are in a value, with their places.
    fn empties_of(&mut self, ty: &Ty) -> Result<Vec<(usize, Id)>> {
        Ok(match ty {
            Ty::Array(of, n) => {
                let one = self.empties_of(of)?;
                if one.is_empty() {
                    return Ok(one);
                }
                let size = self.layout(of)?.0;
                (0..*n).flat_map(|i| one.iter().map(move |(o, c)| (i * size + o, *c))).collect()
            }
            Ty::Class(c) => {
                self.layout(ty)?;
                let mut out = self.empties[c].clone();
                if self.p.node(*c).is("isEmpty") {
                    out.push((0, *c));
                }
                out
            }
            _ => vec![],
        })
    }

    /// Whether a field says `[[no_unique_address]]`.
    fn is_shared(&self, f: Id) -> bool {
        self.p.node(f).inner.iter().any(|a| self.p.node(*a).kind == "NoUniqueAddressAttr")
    }

    /// How many bytes a class has as a part that may share them with the next one, and what its address is a multiple of. Of a plain struct of C all are
    /// its own, and a class without anything in it has none.
    fn shared(&mut self, class: Id) -> Result<(usize, usize)> {
        let whole = self.layout(&Ty::Class(class))?;
        if self.p.node(class).is("isEmpty") {
            return Ok((0, whole.1));
        }
        // A record of C, of which clang says nothing more.
        let is_plain = self.p.node(class).kind == "RecordDecl" || self.p.node(class).is("isPOD");
        Ok(if is_plain { whole } else { (self.data[&class], whole.1) })
    }

    /// How many bytes of an object are its own, as Lean: without those behind its last part, where the next part of a class around it can be. Nothing for a class
    /// without anything in it, which shares its place with something else.
    pub fn own_bytes(&mut self, ty: &Ty) -> Result<Option<String>> {
        if let Ty::Class(class) = ty {
            let (whole, own) = (self.layout(ty)?.0, self.shared(*class)?.0);
            if own == 0 {
                return Ok(None);
            }
            if own != whole {
                return Ok(Some(own.to_string()));
            }
        }
        self.blank(ty).map(Some)
    }

    /// Where the parts of a class begin, in bytes. A bit field has no place of its own.
    pub fn offsets(&mut self, class: Id) -> Result<Vec<Option<usize>>> {
        self.layout(&Ty::Class(class))?;
        Ok(self.starts[&class].clone())
    }

    /// The place of a part of an object of a class.
    pub fn part(&mut self, class: Id, i: usize, at: &str) -> Result<String> {
        Ok(match self.offsets(class)?.get(i).copied().flatten() {
            Some(n) => match self.p.class(class)?.parts[i] {
                Part::Field(f, _) if !self.p.node(f).name.is_empty() => {
                    format!("({} +ₚ {})", super::body::paren(at), self.field_name(class, i, f, n))
                }
                _ => super::object::further(at, n),
            },
            None => bail!("the place of a part"),
        })
    }

    /// The name of the place of a field: `hdr_histogram_counts`.
    fn field_name(&mut self, class: Id, i: usize, f: Id, n: usize) -> String {
        if let Some(name) = self.field_names.get(&(class, i)) {
            return name.clone();
        }
        let whole = self.p.name_of_class(class);
        let own = self.p.node(f).name.to_string();
        let mut words: Vec<String> =
            split_scopes(&whole).iter().filter(|w| !w.is_empty()).map(|w| word(w)).collect();
        words = words[words.len().saturating_sub(2)..].to_vec();
        words.extend(self.p.short_arguments(class));
        words.push(own.trim_end_matches('_').to_string());
        let name = self.free_name(&format!("at_{}", words.join("_")));
        self.fields.insert(name.clone(), (format!("{whole}::{own}"), n));
        self.field_names.insert((class, i), name.clone());
        name
    }

    /// Where a bit field is in the byte in which it begins, and how many bits it has.
    pub fn bits_at(&mut self, class: Id, i: usize) -> Result<(usize, usize)> {
        self.layout(&Ty::Class(class))?;
        let c = self.p.class(class)?;
        let Part::Field(f, _) = &c.parts[i] else { bail!("a bit field") };
        let width = *c.bits.get(f).context("the width of a field")?;
        Ok((self.bit_starts.get(&(class, i)).context("a bit field")? % 8, width))
    }

    /// The place of a part of a part, and how many bytes it is behind the beginning.
    pub fn part_of(&mut self, class: Id, way: &[usize], at: &str) -> Result<String> {
        let (mut class, mut at) = (class, at.to_string());
        for (k, i) in way.iter().enumerate() {
            at = self.part(class, *i, &at)?;
            if k + 1 < way.len() {
                class = match &self.p.class(class)?.parts[*i] {
                    Part::Base(b) | Part::Field(_, Ty::Class(b)) => *b,
                    p => bail!("a part of {p:?}"),
                };
            }
        }
        Ok(at)
    }

    /// How many bytes a part of a part is behind the beginning of a class.
    pub fn distance_of(&mut self, class: Id, way: &[usize]) -> Result<usize> {
        let (mut class, mut out) = (class, 0);
        for (k, i) in way.iter().enumerate() {
            out += self.offsets(class)?.get(*i).copied().flatten().context("where a part begins")?;
            if k + 1 < way.len() {
                class = match &self.p.class(class)?.parts[*i] {
                    Part::Base(b) | Part::Field(_, Ty::Class(b)) => *b,
                    p => bail!("a part of {p:?}"),
                };
            }
        }
        Ok(out)
    }

    /// The object whose part leads to a place, from the place of the part.
    pub fn whole_of(&mut self, class: Id, way: &[usize], at: &str) -> Result<String> {
        if way.is_empty() {
            return Ok(at.to_string());
        }
        let (mut c, mut n) = (class, 0);
        for i in way {
            n += self.offsets(c)?.get(*i).copied().flatten().context("where a base begins")?;
            c = match &self.p.class(c)?.parts[*i] {
                Part::Base(b) => *b,
                p => bail!("a base that is {p:?}"),
            };
        }
        Ok(if n == 0 { at.to_string() } else { format!("({} -ₚ {n})", super::body::paren(at)) })
    }

    /// How many bytes a value has, as Lean: a class by the name of its size.
    pub fn blank(&mut self, ty: &Ty) -> Result<String> {
        Ok(match ty {
            Ty::Void => bail!("a value of type void"),
            Ty::Array(of, n) => match self.blank(of)? {
                size if size.parse::<usize>().is_ok() => self.layout(ty)?.0.to_string(),
                size => format!("({n} * {size})"),
            },
            Ty::Class(id) => {
                self.layout(ty)?;
                self.blanks.insert(*id);
                if let Some(name) = self.blank_names.get(id) {
                    return Ok(name.clone());
                }
                let whole = self.p.name_of_class(*id);
                let mut words: Vec<String> =
                    split_scopes(&whole).iter().filter(|w| !w.is_empty()).map(|w| word(w)).collect();
                words.extend(self.p.short_arguments(*id));
                let name = self.free_name(&format!("size_of_{}", words.join("_")));
                self.blank_names.insert(*id, name.clone());
                name
            }
            _ => self.layout(ty)?.0.to_string(),
        })
    }
}

/// The parts of `a::(lambda at x.h:3)::f`, without looking for `::` between parentheses.
fn split_scopes(whole: &str) -> Vec<String> {
    let (mut out, mut depth, mut start) = (vec![], 0, 0);
    let b = whole.as_bytes();
    for i in 0..b.len() {
        match b[i] {
            b'(' => depth += 1,
            b')' => depth -= 1,
            b':' if depth == 0 && b.get(i + 1) == Some(&b':') => {
                if i >= start {
                    out.push(whole[start..i].to_string());
                }
                start = i + 2;
            }
            _ => {}
        }
    }
    out.push(whole[start.min(whole.len())..].to_string());
    out
}

pub fn ascii(text: &str) -> String {
    text.chars().map(|c| if c.is_ascii() && c != '"' && c != '\\' { c } else { '\'' }).take(200).collect()
}

/// The parameters and the answer of a function, when its steps are not known.
fn owned(params: Vec<(String, &'static str)>) -> Vec<(String, String)> {
    params.into_iter().map(|(x, t)| (x, t.to_string())).collect()
}

pub fn signature(l: &mut Lowering, id: Id) -> (Vec<(String, &'static str)>, &'static str) {
    let n = l.p.node(id);
    // A class that is only declared where this function is, `class TransferData;`, is a type that nobody knows here. A number or a pointer is known everywhere, so it is an object.
    let ret = returned(&l.p, n, id).map(|r| r.0);
    let is_object = ret.as_ref().map_or(true, Ty::is_object);
    let ret = ret.unwrap_or(Ty::Void);
    let mut params = Vec::new();
    if is_object {
        params.push(("result".to_string(), "Ptr"));
    }
    if has_this(&l.p, n) {
        params.push(("this".to_string(), "Ptr"));
    }
    for (i, c) in n.inner.iter().filter(|c| l.p.node(**c).kind == "ParmVarDecl").enumerate() {
        let ty = l.p.ty_of(*c).unwrap_or(Ty::Pointer);
        params.push((format!("a{i}"), ty.lean()));
    }
    if super::object::is_variadic(n) {
        params.push(("rest".to_string(), "Ptr"));
    }
    (params, if is_object { "Unit" } else { ret.lean() })
}

/// The type of a function in C++, without names that only stand for others, and the class of its object before it.
fn declared(l: &Lowering, id: Id) -> String {
    let n = l.p.node(id);
    let class = has_this(&l.p, n).then(|| l.p.parent_class(id).ok()).flatten();
    let class = class.map_or(String::new(), |class| {
        let args = super::program::arguments(&l.p, l.p.node(class)).join(", ");
        let args = if args.is_empty() { args } else { format!("<{args}>") };
        format!("{}{args}::", l.p.name_of_class(class))
    });
    format!("{class} {}", n.whole_type())
}

/// Whether a function is asked of an object. `static` stands only where a member is declared, and not where it's defined outside of its class.
pub fn has_this(p: &Program, n: &Node) -> bool {
    // `operator new` and `operator delete` of a class are `static` without a word.
    let is_memory =
        ["operator new", "operator new[]", "operator delete", "operator delete[]"].contains(&n.name.as_str());
    if n.kind == "FunctionDecl" || n.say("storageClass") == Some("static") || is_memory {
        return false;
    }
    p.referred(n, "previousDecl").is_none_or(|d| has_this(p, p.node(d)))
}

/// What a function gives, and whether that is a reference: the text of its type begins with it.
pub fn returned(p: &Program, n: &Node, id: Id) -> Result<(Ty, bool)> {
    if matches!(n.kind.as_str(), "CXXConstructorDecl" | "CXXDestructorDecl") {
        return Ok((Ty::Void, false));
    }
    let t = n.whole_type();
    if t.contains("(*const &(") || t.contains("(*&(") || t.contains("(&(") || t.contains("(&&(") {
        return Ok((Ty::Pointer, true));
    }
    if t.contains("(*(") {
        return Ok((Ty::Pointer, false));
    }
    let text = returned_text(t)?;
    if text.contains("decltype(") && !text.starts_with("decltype(") {
        let of = p.defined.get(&*n.mangled).copied().unwrap_or(id);
        if let Some(e) = first_return(p, of) {
            return Ok((p.ty_of(e)?, false));
        }
    }
    if text.starts_with("decltype(") || text == "auto" || text == "auto &" || text == "auto &&" {
        // What stands behind the first `return` says it.
        let of = p.defined.get(&*n.mangled).copied().unwrap_or(id);
        let Some(e) = first_return(p, of) else { return Ok((Ty::Void, false)) };
        let is_place = matches!(p.node(e).say("valueCategory"), Some("lvalue" | "xvalue"));
        let is_name = text
            .strip_prefix("decltype(")
            .is_some_and(|t| t.trim_end_matches(')').chars().all(|c| c.is_alphanumeric() || c == '_'));
        if is_place
            && text != "auto"
            && (text != "decltype(auto)" || p.node(e).kind != "DeclRefExpr")
            && !(is_name && text != "decltype(auto)")
        {
            return Ok((Ty::Pointer, true));
        }
        return Ok((p.ty_of(e)?, false));
    }
    if p.is_reference(text, id) {
        return Ok((Ty::Pointer, true));
    }
    let found = p.ty(text, id);
    if found.is_err() {
        // `auto f() { return x.begin(); }` says `const_iterator` without its class: what stands behind the first `return` knows it.
        let of = p.defined.get(&*n.mangled).copied().unwrap_or(id);
        if let Some(Ok(ty)) = first_return(p, of).map(|e| p.ty_of(e)) {
            return Ok((ty, false));
        }
    }
    Ok((found?, false))
}

fn first_return(p: &Program, id: Id) -> Option<Id> {
    let n = p.node(id);
    if n.kind == "ReturnStmt" {
        return n.inner.first().copied();
    }
    n.inner.iter().filter(|c| p.node(**c).kind != "LambdaExpr").find_map(|c| first_return(p, *c))
}

pub fn returned_text(t: &str) -> Result<&str> {
    if let Some((_, back)) = t.rsplit_once("-> ").filter(|_| t.starts_with("auto ")) {
        return Ok(back.trim());
    }
    // The parenthesis of the parameters is the last one that opens at the outermost level.
    let (mut depth, mut open) = (0, None);
    for (i, c) in t.char_indices() {
        match c {
            '(' | '<' => {
                if depth == 0
                    && c == '('
                    && open.is_none()
                    && !t[..i].ends_with("decltype")
                    && !t[i..].starts_with("(lambda")
                    && !t[i..].starts_with("(anonymous")
                {
                    open = Some(i);
                }
                depth += 1;
            }
            // The arrow of `f(this->v)` closes nothing.
            '>' if t[..i].ends_with('-') => {}
            ')' | '>' => depth -= 1,
            _ => {}
        }
    }
    let Some(open) = open else { bail!("the type `{t}`") };
    Ok(t[..open].trim())
}
