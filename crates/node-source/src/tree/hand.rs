//! C++'s library by hand (`lean/Node/Cpp/Std`): which function there a call means, and what it is told of the types that a template is filled in with (spec 021 FR25).
//!
//! In front of the comment on a function of Lean stand the declarations that it is, as C++'s draft writes them: `vector::push_back(value_type &&)`. Its parameters whose names begin with a
//! capital letter are parameters of the template, and their types say in which form the generator gives them: `Element`, `Iterator`, or a function for an object that can be called. `make` and
//! `make_…` make an object or a part of it from the arguments, by the constructor that clang has found.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use anyhow::{Context, Result, bail, ensure};

use super::body::Body;
use super::json::{Id, Node};
use super::lean::{Function, Step};
use super::lower::{Lowering, ascii};
use super::program::{Program, Ty, is_class, is_function};

/// A type as a declaration has it, without what a template was filled in with and without what a compiler puts in front of its names: `const value_type &`.
fn plain(t: &str) -> String {
    let (mut out, mut depth) = (String::new(), 0);
    let b: Vec<char> = t.chars().collect();
    for (i, c) in b.iter().enumerate() {
        match c {
            '<' => depth += 1,
            '>' if i > 0 && b[i - 1] != '-' => depth -= 1,
            _ if depth == 0 => out.push(*c),
            _ => {}
        }
    }
    let words = out.replace("std::", "").replace("typename ", "");
    let mut clean = String::new();
    let mut is_start = true;
    for c in words.chars() {
        if is_start && c == '_' {
            continue;
        }
        is_start = !(c.is_alphanumeric() || c == '_');
        clean.push(c);
    }
    clean.trim().to_string()
}

/// The parameters in the text of a function's type, each by itself.
fn parameters(t: &str) -> Vec<String> {
    let Ok(ret) = super::lower::returned_text(t) else { return vec![] };
    let at = t.find(ret).map_or(0, |i| i + ret.len());
    let at = if t.starts_with("auto ") { 5 } else { at };
    let rest = &t[at..];
    let Some(open) = rest.find('(') else { return vec![] };
    let (mut depth, mut out, mut start) = (0, vec![], open + 1);
    for (i, c) in rest.char_indices().skip_while(|(i, _)| *i < open) {
        match c {
            '(' | '<' | '[' | '{' => depth += 1,
            '>' if rest[..i].ends_with('-') => {}
            ')' | '>' | ']' | '}' => {
                depth -= 1;
                if depth == 0 {
                    if !rest[start..i].trim().is_empty() {
                        out.push(rest[start..i].trim().to_string());
                    }
                    break;
                }
            }
            ',' if depth == 1 => {
                out.push(rest[start..i].trim().to_string());
                start = i + 1;
            }
            _ => {}
        }
    }
    out
}

/// The classes that a compiler's library puts under one of the draft, by the name of that one.
const PARTS_OF: &[(&str, &str)] = &[
    ("atomic_base::", "atomic::"),
    ("atomic_ref_base::", "atomic_ref::"),
    ("optional_storage_base::", "optional::"),
    ("optional_destruct_base::", "optional::"),
];

/// The classes of the library whose bases are virtual, or have others that are: by hand each has its bases at its own place.
pub const WITH_BASES: [&str; 8] = [
    "basic_ostringstream",
    "basic_stringstream",
    "basic_ofstream",
    "basic_ostream",
    "basic_istream",
    "basic_iostream",
    "basic_ios",
    "ios_base",
];

/// The names that a compiler's library, or an instance of a template, has for the types of the draft.
fn as_in_draft(key: &str) -> String {
    // The parameters of a pack.
    if key.starts_with("function::operator()(") {
        return "function::operator()(ArgTypes...)".to_string();
    }
    let part = PARTS_OF.iter().find_map(|(from, to)| Some(format!("{to}{}", key.strip_prefix(from)?)));
    let key = part.as_deref().unwrap_or(key);
    let is_text = key.contains("basic_string") || key.contains("string &") || key.contains("string_view");
    let words: &[(&str, &str)] = &[
        ("string", "basic_string"),
        ("u16string", "basic_string"),
        ("u8string", "basic_string"),
        ("string_view", "basic_string_view"),
        ("u16string_view", "basic_string_view"),
        ("self_view", "basic_string_view"),
        ("char", "charT"),
        ("char16_t", "charT"),
        ("CharT", "charT"),
        ("CharT2", "charT"),
        ("value_type", "charT"),
    ];
    // `pair& operator=(pair&&)`, with a type in its place that makes another function of it.
    let key = &key
        .replace("pair::operator=(const conditional_t &)", "pair::operator=(const pair &)")
        .replace("pair::operator=(conditional_t &&)", "pair::operator=(pair &&)");
    let (mut out, mut word) = (String::new(), String::new());
    for c in key.chars().chain(['\0']) {
        if c.is_alphanumeric() || c == '_' {
            word.push(c);
            continue;
        }
        let known = words.iter().find(|(from, _)| is_text && word == *from);
        out += known.map_or(word.as_str(), |(_, to)| to);
        word.clear();
        if c != '\0' {
            out.push(c);
        }
    }
    out
}

/// The declarations by which a function of C++'s library is known: that of the template, and that of this one of it, such as `vector::push_back(value_type &&)`.
pub fn keys(p: &Program, id: Id) -> Option<Vec<String>> {
    let whole = p.qualified.get(&id)?;
    if !whole.starts_with("std::") {
        return None;
    }
    let mut at = id;
    // A member that is defined behind its class was declared in it.
    while let Some(d) = p.referred(p.node(at), "previousDecl") {
        at = d;
    }
    let class = p.parent_class(id).ok().filter(|c| is_class(p.node(*c)));
    let of = match class {
        Some(c) => plain(p.qualified.get(&c).map_or("", |w| w.trim_start_matches("std::"))) + "::",
        None => whole
            .trim_start_matches("std::")
            .rsplit_once("::")
            .map_or(String::new(), |(of, _)| format!("{}::", plain(of))),
    };
    // What the class is filled in with, by the names of its parameters.
    let filled: Vec<(String, String)> = class.map_or(vec![], |c| {
        let names = template_parameters(p, p.parent[c as usize]);
        names.into_iter().zip(super::program::arguments(p, p.node(c))).collect()
    });
    let one = |n: &Node, by_name: bool| {
        let own = parameters(n.whole_type());
        // The type of a function that gives a pointer to one stands around it.
        let is_odd = own.iter().any(|t| t.starts_with("*("));
        let own = if is_odd {
            n.inner
                .iter()
                .map(|c| p.node(*c))
                .filter(|c| c.kind == "ParmVarDecl")
                .map(|c| c.ty.to_string())
                .collect()
        } else {
            own
        };
        let as_named = |t: &String| {
            let bare = t.trim_start_matches("const ").trim_end_matches(['&', ' ']);
            match filled.iter().find(|(_, a)| by_name && a == bare) {
                Some((name, _)) => t.replacen(bare, name, 1),
                None => t.clone(),
            }
        };
        let params: Vec<String> = own.iter().map(|t| plain(&as_named(t))).collect();
        as_in_draft(&format!("{of}{}({})", n.name.trim_start_matches('_'), params.join(", ")))
    };
    let mut out = Vec::new();
    if let Some(up) = template_of(p, at) {
        out.extend(
            p.node(up).inner.iter().find(|c| is_function(p.node(**c))).map(|c| one(p.node(*c), false)),
        );
    }
    out.push(one(p.node(at), true));
    out.push(one(p.node(at), false));
    out.dedup();
    Some(out)
}

/// The names of the parameters of a template.
fn template_parameters(p: &Program, template: Id) -> Vec<String> {
    let kinds = ["TemplateTypeParmDecl", "NonTypeTemplateParmDecl", "TemplateTemplateParmDecl"];
    if template == super::program::NONE {
        return vec![];
    }
    let all = p.node(template).inner.iter().map(|c| p.node(*c)).filter(|n| kinds.contains(&n.kind.as_str()));
    all.map(|n| n.name.trim_start_matches('_').to_string()).collect()
}

/// The template that a function is one of.
fn template_of(p: &Program, id: Id) -> Option<Id> {
    let up = p.parent[id as usize];
    (up != super::program::NONE && p.node(up).kind == "FunctionTemplateDecl").then_some(up)
}

/// A function of Lean that is written by hand for members of C++'s library.
#[derive(Clone, Debug)]
pub struct Hand {
    /// `Std.Vector.pushBack`
    pub lean: String,
    /// What it is told of the types that a template is filled in with, with the type of each: `Tp : Element`.
    pub told: Vec<(String, String)>,
    /// The types of the arguments that it gets from the call, and of what it gives.
    pub given: Vec<String>,
    pub ret: String,
}

/// Every function by hand, by the declarations that stand in front of the comment on it, and how many bytes the classes have that are by hand.
#[derive(Default)]
pub struct Hands {
    /// Several where the types of a call decide: one that gives a value, and one that makes an object.
    pub functions: BTreeMap<String, Vec<Hand>>,
    sizes: BTreeMap<String, usize>,
}

/// The library by hand, below the repository.
const LIBRARY: &str = "lean/Node/Cpp/Std";

/// Its modules with such functions, in the order in which they are read: where several functions fit a call, the first one is taken.
const MODULES: &[&str] = &[
    "Algorithm",
    "Deque",
    "Function",
    "Heap",
    "List",
    "Sorted",
    "Atomic",
    "Digits",
    "Path",
    "Span",
    "Stream",
    "Tuple",
    "Utility",
    "Variant",
    "Views",
    "Pair",
    "Shared",
    "Hash",
    "Iterator",
    "View",
    "Text",
    "Vector",
    "Optional",
    "Owner",
];

/// The names in groups such as `(this other : Ptr)`, with their type.
fn binders(text: &str) -> Vec<(String, String)> {
    let (mut out, mut depth, mut start) = (vec![], 0, 0);
    for (i, c) in text.char_indices() {
        match c {
            '(' | '{' | '[' => {
                if depth == 0 {
                    start = i + c.len_utf8();
                }
                depth += 1;
            }
            ')' | '}' | ']' => {
                depth -= 1;
                if depth == 0
                    && c == ')'
                    && let Some((names, ty)) = text[start..i].split_once(" : ")
                {
                    out.extend(names.split_whitespace().map(|n| (n.to_string(), ty.trim().to_string())));
                }
            }
            _ => {}
        }
    }
    out
}

/// What the generator says with the arguments of a call in it, so that the function by hand doesn't get them.
const TAKES_ALL: [&str; 7] = ["make", "make_first", "make_each", "make_other", "other", "call", "visits"];

/// Whether the generator says it, and no call does: what has the name of something that only it knows, or isn't of a type of C++.
fn is_told(name: &str, ty: &str) -> bool {
    [
        "ends",
        "isText",
        "isView",
        "isPointer",
        "isValue",
        "isMove",
        "isDirect",
        "areDirect",
        "copyCode",
        "endCode",
        "callCode",
    ]
    .contains(&name)
        || !(["Ptr", "Unit", "Double", "Single", "Bool", "α"].contains(&ty)
            || ty.starts_with("Int")
            || ty.starts_with("UInt"))
}

/// What a pointer of this text leads to: `char *` for `char **`.
fn led_to(text: &str) -> &str {
    let t = text.trim().trim_end_matches("const").trim_end();
    t.strip_suffix('*').unwrap_or(t).trim_end()
}

/// A text that ends an iterator into one piece of memory, or a class of the library, by its name.
fn last_word(whole: &str) -> &str {
    whole.rsplit("::").next().unwrap_or(whole).trim_start_matches('_')
}

impl Hands {
    /// The functions of the library as it stands in the repository, whose root this program runs in.
    pub fn read() -> Result<Hands> {
        let mut out = Hands::default();
        for module in MODULES {
            let path = std::path::Path::new(LIBRARY).join(format!("{module}.lean"));
            let text =
                std::fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))?;
            let (mut space, mut variables): (Vec<String>, Vec<(String, String)>) = (vec![], vec![]);
            // The sections that are open, with how many variables there were before each.
            let mut sections: Vec<(String, usize)> = vec![];
            let mut rest = text.as_str();
            while !rest.is_empty() {
                let (line, behind) = rest.split_once('\n').unwrap_or((rest, ""));
                if let Some(name) = line.strip_prefix("namespace ") {
                    space.push(name.trim().to_string());
                } else if let Some(name) = line.strip_prefix("section ") {
                    sections.push((name.trim().to_string(), variables.len()));
                } else if let Some(name) = line.strip_prefix("end ") {
                    if sections.last().is_some_and(|s| s.0 == name.trim()) {
                        variables.truncate(sections.pop().map_or(0, |s| s.1));
                    } else if space.last().is_some_and(|s| s == name.trim()) {
                        space.pop();
                        variables.clear();
                    }
                } else if let Some(of) = line.strip_prefix("variable ") {
                    variables.extend(binders(of));
                } else if let Some((doc, more)) = rest.strip_prefix("/-- ").and_then(|r| r.split_once("-/\n"))
                {
                    let def =
                        more.split("\n/-").next().unwrap_or(more).split("\nend ").next().unwrap_or(more);
                    let space = space.join(".");
                    out.one(doc, def, space.trim_start_matches("Node.Cpp."), &variables);
                    rest = more;
                    continue;
                }
                rest = behind;
            }
        }
        Ok(out)
    }

    /// One function with the comment on it.
    fn one(&mut self, doc: &str, def: &str, space: &str, variables: &[(String, String)]) {
        let mut names = Vec::new();
        let mut rest = doc;
        while let Some((name, more)) = rest.strip_prefix('`').and_then(|r| r.split_once('`')) {
            names.push(name.to_string());
            rest = more.strip_prefix(", ").or_else(|| more.strip_prefix(",\n")).unwrap_or("");
        }
        let Some(def) = def.strip_prefix("def ") else { return };
        let name = def.split([' ', '\n']).next().unwrap_or_default();
        let classes: Vec<&str> =
            names.iter().filter_map(|n| n.strip_prefix("sizeof(")?.strip_suffix(')')).collect();
        if !classes.is_empty() {
            let size: Option<usize> =
                def.split(":= ").nth(1).and_then(|s| s.split_whitespace().next()?.parse().ok());
            self.sizes.extend(classes.iter().filter_map(|c| Some((c.to_string(), size?))));
            return;
        }
        if !names.iter().any(|n| n.contains('(')) {
            return;
        }
        let head = def
            .split(" := ")
            .next()
            .unwrap_or(def)
            .split(" :=\n")
            .next()
            .unwrap_or(def)
            .split("\n")
            .next()
            .unwrap_or(def);
        let head = head.trim_end_matches(" :=");
        let own = binders(&head[name.len()..]);
        let (told, given): (Vec<_>, Vec<_>) = own.into_iter().partition(|b| is_told(&b.0, &b.1));
        let mut all: Vec<(String, String)> =
            variables.iter().filter(|v| super::lean::has_word(def, &v.0)).cloned().collect();
        all.retain(|v| !told.iter().any(|t| t.0 == v.0));
        all.extend(told);
        let hand = Hand {
            lean: format!("{space}.{name}"),
            told: all,
            given: given.into_iter().map(|b| b.1).collect(),
            ret: head.rsplit(" : M ").next().unwrap_or_default().trim().to_string(),
        };
        names.into_iter().for_each(|n| self.functions.entry(n).or_default().push(hand.clone()));
    }

    /// The function for a call by its declarations, and by the types of what it is given and gives.
    fn of(&self, keys: &[String], params: &[(String, &'static str)], ret: &str) -> Option<&Hand> {
        let is_like = |own: &str, ty: &str| own == ty || own == "α";
        let fits = |h: &&Hand| {
            if h.told.iter().any(|t| t.0 == "invoke") {
                return true;
            }
            let has_maker = h.told.iter().any(|t| TAKES_ALL.contains(&t.0.as_str()));
            (h.given.len() == params.len() || has_maker && h.given.len() < params.len())
                && is_like(&h.ret, ret)
                && h.given.iter().zip(params).all(|(own, (_, ty))| is_like(own, ty))
        };
        let mut all: Vec<&Hand> = keys.iter().filter_map(|k| self.functions.get(k)).flatten().collect();
        // One for just this type comes before one for any.
        all.sort_by_key(|h| h.ret == "α" || h.given.iter().any(|g| g == "α"));
        all.iter().copied().find(fits).or_else(|| all.first().copied())
    }

    pub fn size_of(&self, class: &str) -> Option<usize> {
        self.sizes.get(&plain(class.strip_prefix("std::")?)).copied()
    }
}

impl<'t> Lowering<'t> {
    /// The function by hand for a call, as one of this program: what a template is filled in with stands in it.
    pub fn by_hand(&mut self, decl: Id) -> Option<(String, Id)> {
        let hands = self.hands.clone()?;
        let n = self.p.node(decl);
        if let Some(name) = self.names.get(&*n.mangled) {
            return self.handed.contains(name).then(|| (name.clone(), decl));
        }
        let keys = keys(&self.p, decl)?;
        let (params, ret) = super::lower::signature(self, decl);
        let hand = hands.of(&keys, &params, ret).cloned();
        let class = self.p.parent_class(decl).ok();
        let is_whole =
            class.and_then(|c| self.p.qualified.get(&c)).is_some_and(|c| hands.size_of(c).is_some());
        if hand.is_none() && !is_whole {
            return None;
        }
        let name = self.name_of(decl);
        self.names.insert(n.mangled.to_string(), name.clone());
        self.handed.insert(name.clone());
        let of = self.p.qualified.get(&decl).cloned().unwrap_or_default();
        let steps = match hand
            .with_context(|| format!("`{}` by hand", keys[0]))
            .and_then(|h| self.handed_steps(decl, &h, &params, ret))
        {
            Ok(steps) => steps,
            Err(why) => {
                let why = format!("{why:#}");
                self.refused.insert(name.clone(), why.clone());
                vec![Step::Do(format!("missing {:?}", ascii(&why)))]
            }
        };
        let place = self.p.place(n);
        let params = params.into_iter().map(|(x, t)| (x, t.to_string())).collect();
        self.done.push(Function { name: name.clone(), of, place, params, ret: ret.to_string(), steps });
        Some((name, decl))
    }

    fn handed_steps(
        &mut self,
        decl: Id,
        hand: &Hand,
        params: &[(String, &'static str)],
        ret: &'static str,
    ) -> Result<Vec<Step>> {
        let mut text = hand.lean.clone();
        for (told, form) in &hand.told {
            let what = match (told.as_str(), form.as_str()) {
                // The type of the numbers that a template is about, and how many bytes one of a type has.
                (_, "Type") if hand.ret == told.as_str() && !hand.given.contains(told) => ret.to_string(),
                (_, "Type") => {
                    let name = if told == "α" { "Tp" } else { told };
                    let ty = self.argument_of(decl, name).or_else(|_| self.argument(decl, 0).map(|a| a.1))?;
                    ensure!(ty.is_scalar(), "`{}` of {ty:?}", hand.lean);
                    ty.lean().to_string()
                }
                ("bytes", _) => {
                    let ty = self.made_type(decl)?;
                    self.blank(&ty)?
                }
                // Which part of a pair or a tuple, or which one of a variant.
                ("Ip", _) => match self.text_of_argument(decl, "Ip") {
                    Some(i) => i,
                    None => self.part_by_type(decl)?.to_string(),
                },
                // A part that is a reference leads to somewhere else.
                ("references", _) => {
                    let class = self.class_of_first(decl)?;
                    let all = super::program::arguments(&self.p, self.p.node(class));
                    format!(
                        "{:?}",
                        all.iter().map(|a| super::program::is_reference_text(a)).collect::<Vec<_>>()
                    )
                }
                ("alternative", _) => self.alternative(decl)?.to_string(),
                // Which one of a variant the constructor or the assignment makes: clang says it where the library has found it out.
                ("made_at", _) => {
                    self.text_of_argument(decl, "Ip").context("which one of a variant is made")?
                }
                ("leads", _) if self.view_of(decl).is_some() => {
                    let of = self.inner_iterator(decl)?;
                    self.members_of_iterator(of)?.1
                }
                ("backwards" | "leads", _) => self.backwards(decl, told)?,
                ("indexAt", _) => {
                    let class = self.variant_of(decl)?;
                    self.offset_in(class, &["__impl_", "__index"])?.to_string()
                }
                ("Types", "List Element") => {
                    let class = self.variant_of(decl)?;
                    let mut all = Vec::new();
                    for text in super::program::arguments(&self.p, self.p.node(class)) {
                        let ty = self.p.ty_from(&text, class)?;
                        all.push(self.element(&ty)?);
                    }
                    format!("[{}]", all.join(", "))
                }
                (_, "Parts") => {
                    let class = match self.p.parent_class(decl) {
                        Ok(c) => c,
                        Err(_) => self.class_of_first(decl)?,
                    };
                    self.parts_of_tuple(class)?
                }
                ("make_each", _) => self.made_each(decl, params)?,
                ("assign_each", _) => self.assigned_each(decl, params)?,
                ("visits", _) => self.visits(decl, params)?,
                ("isMove", _) => self.p.node(decl).whole_type().trim_end().ends_with("&&").to_string(),
                ("isDirect", _) => {
                    self.are_direct(decl)?.first().context("how a variant is assigned")?.1.to_string()
                }
                ("areDirect", _) => {
                    let known = self.are_direct(decl)?;
                    let class = self.variant_of(decl)?;
                    let n = super::program::arguments(&self.p, self.p.node(class)).len();
                    format!(
                        "{:?}",
                        (0..n)
                            .map(|i| known.iter().find(|k| k.0 == i).is_none_or(|k| k.1))
                            .collect::<Vec<_>>()
                    )
                }
                ("other", _) => self.other_value(decl, params, ret)?,
                ("make_other", _) => self.other_value(decl, params, "Unit")?,
                ("Same", _) => {
                    let ty = self.value_of(decl)?;
                    self.same(&ty)?
                }
                ("transforms" | "assign_element", _) => self.moved_in(decl, told == "transforms")?,
                // A number that a template is filled in with.
                (_, "Nat") if told.len() == 1 => {
                    let text = self
                        .text_of_argument(decl, told)
                        .or_else(|| self.text_of_argument(decl, "Sz"))
                        .or_else(|| self.size_of_array(decl))
                        .or_else(|| {
                            let class = self.p.parent_class(decl).ok()?;
                            let i = template_parameters(&self.p, self.p.parent[class as usize])
                                .iter()
                                .position(|n| n == told || told == "N" && n == "Size")?;
                            super::program::arguments(&self.p, self.p.node(class)).get(i).cloned()
                        });
                    let text = text.with_context(|| format!("the number `{told}`"))?;
                    text.trim_end_matches(|c: char| c.is_alphabetic())
                        .parse::<usize>()
                        .with_context(|| format!("the number `{text}`"))?
                        .to_string()
                }
                ("up", _) => self.up_of(decl)?.to_string(),
                ("enables", _) => self.enabled_by(decl)?,
                ("ends", _) => self.end_code(decl)?,
                ("call", _) if form == "Ends" => self.through(vec!["Ptr"], "Unit"),
                ("call", _) => self.returned_call(decl, params, ret)?,
                ("copies" | "calls", _) => self.through(vec!["Ptr"], "Ptr"),
                ("isPointer", _) => (self.argument_of(decl, "Fp")? == Ty::Pointer).to_string(),
                // A pointer to a function that is given itself, or a function by a reference, which is one, too.
                ("isValue", _) => {
                    let is_pointer = self.argument_of(decl, "Fp")? == Ty::Pointer;
                    let text = self.text_of_argument(decl, "Fp").unwrap_or_default();
                    (is_pointer && (self.p.node(decl).name != "operator=" || text.contains("(&)(")))
                        .to_string()
                }
                ("copyCode" | "endCode" | "callCode", _) => self.code_of_target(decl, told)?,
                ("invoke", _) => self.invoked(decl, params, ret)?,
                (_, "Steps") => self.steps_of(decl, told)?,
                ("Range_", _) if self.view_of(decl).is_some() => {
                    let class = self.view_of(decl).context("a view")?;
                    self.elements_in(class)?
                }
                (_, "Whole_") => self.whole_of_range(decl, told)?,
                // Whether `views::keys` is about a view, or about a container.
                ("isView", _) => {
                    let c = match self.view_of(decl) {
                        Some(view) => self.viewed(view)?.0,
                        None => self.range_class(decl)?,
                    };
                    let name = self.p.qualified.get(&c).cloned().unwrap_or_default();
                    ensure!(
                        !last_word(&name).ends_with("_view") || last_word(&name) == "ref_view",
                        "a view of `{name}`"
                    );
                    (last_word(&name) == "subrange").to_string()
                }
                // An iterator of a view: how the one in it goes on, and where the part of the element is.
                ("steps", _) => {
                    let of = self.inner_iterator(decl)?;
                    self.members_of_iterator(of)?.0
                }
                ("part", _) => {
                    let view = self.view_of(decl).context("a view")?;
                    self.viewed(view)?.1.to_string()
                }
                // How the function calls an object that it's given, or compares an element with one.
                (_, f) if f.starts_with("(f ") => {
                    let ty = self.argument_of(decl, told)?;
                    let gives = f.rsplit("→ M ").next().unwrap_or_default().trim();
                    self.call_in(decl, &ty, binders(f).len() - 1, gives)?
                }
                ("Equal", _) if self.argument_of(decl, "Equal").is_err() => self.equal_in(decl)?,
                ("make_first" | "make_second", _) => {
                    let start = *self.p.defined.get(&*self.p.node(decl).mangled).context("a constructor")?;
                    let part = &told[5..];
                    let is_part = |c: &Id| {
                        let i = self.p.node(*c);
                        i.kind == "CXXCtorInitializer"
                            && self.p.referred(i, "anyInit").is_some_and(|d| self.p.node(d).name == part)
                    };
                    let init = self
                        .p
                        .node(start)
                        .inner
                        .iter()
                        .copied()
                        .find(is_part)
                        .with_context(|| format!("how `{part}` is made"))?;
                    let args: Vec<String> =
                        params.iter().map(|p| p.0.clone()).filter(|x| x != "this" && x != "result").collect();
                    self.made_part(start, init, &args)?
                }
                // How many bytes a character has, and an element that a pointer leads to.
                ("unit", _) => {
                    let ty = self.argument(decl, 0)?.1;
                    self.layout(&ty)?.0.to_string()
                }
                // Of what a pointer leads to where elements are written.
                ("written", _) => {
                    let text = ["OutputIterator", "OutIter"]
                        .iter()
                        .find_map(|n| self.text_of_argument(decl, n))
                        .context("where elements are written")?;
                    let of = self.steps_by(&text, decl)?.1;
                    self.layout(&of)?.0.to_string()
                }
                ("size", _) => {
                    let (of, _) = self.argument(decl, 0)?;
                    let from = self.p.parent_class(decl).unwrap_or(decl);
                    let ty = self.p.ty_from(led_to(&of), from)?;
                    self.layout(&ty)?.0.to_string()
                }
                ("make", _) => self.maker(decl, params)?,
                // Where the second part of a pair is.
                ("second", _) => {
                    let own = self.p.parent_class(decl).ok().filter(|c| self.p.node(*c).name == "pair");
                    // `get<I>(pair<T1, T2>)`: the second part stands behind the first one, by the classes of both.
                    if let ("get", Some(first), Some(second)) = (
                        self.p.node(decl).name.as_str(),
                        self.class_argument(decl, 1),
                        self.class_argument(decl, 2),
                    ) {
                        let ((size, _), (_, align)) = (self.layout(&first)?, self.layout(&second)?);
                        text += &format!(" ({told} := {})", size.next_multiple_of(align));
                        continue;
                    }
                    let of = match own {
                        Some(c) => Ty::Class(c),
                        None => self.argument_of(decl, "value_type").or_else(|_| self.first_class(decl))?,
                    };
                    let Ty::Class(pair) = of else { bail!("a pair") };
                    let (_, f) = self.p.way_to_name(pair, "second")?;
                    let i = self.p.index_of(pair, f)?;
                    self.offsets(pair)?
                        .get(i)
                        .copied()
                        .flatten()
                        .context("the place of `second`")?
                        .to_string()
                }
                ("assign_second" | "assign_value", _) => self.assigner(decl, params)?,
                // The text that a path is made of: a string, a view, an array of characters or a pointer to some.
                ("source", _) => {
                    let text = self.text_of_argument(decl, "Source").context("the source of a path")?;
                    match self.p.ty_from(&self.without_reference(&text), decl)? {
                        Ty::Class(c) => {
                            match last_word(&self.p.qualified.get(&c).cloned().unwrap_or_default()) {
                                "basic_string" => "Std.Text.view".to_string(),
                                "basic_string_view" => "Std.View.read".to_string(),
                                other => bail!("a path of `{other}`"),
                            }
                        }
                        Ty::Array(..) => "(Std.View.ofText 1)".to_string(),
                        // The place of a pointer.
                        Ty::Pointer => "(fun p => do Std.View.ofText 1 (← load Ptr p))".to_string(),
                        other => bail!("a path of {other:?}"),
                    }
                }
                ("isText", _) => {
                    let Ty::Class(hash) = self.argument_of(decl, "Hash")? else { bail!("a hash") };
                    let of = super::program::arguments(&self.p, self.p.node(hash));
                    let is_own = self
                        .p
                        .qualified
                        .get(&hash)
                        .is_some_and(|q| last_word(q) == "hash" && q.starts_with("std::"));
                    (is_own && of.first().is_some_and(|t| t.contains("string"))).to_string()
                }
                ("Value", "Element") => {
                    let ty = self.value_of(decl)?;
                    self.element(&ty)?
                }
                (_, "Element") => {
                    // `T1` of a pair is `_T1`, or `first_type` in it.
                    let part = [("T1", "first_type"), ("T2", "second_type")]
                        .into_iter()
                        .find(|p| p.0 == told)
                        .map(|p| p.1);
                    let ty = match (self.argument_of(decl, told), part) {
                        (Err(_), Some(part)) => self.argument_of(decl, part)?,
                        (ty, _) => ty?,
                    };
                    // An array of a size that nobody says is about its elements.
                    let ty = if let Ty::Array(of, 0) = ty { *of } else { ty };
                    self.element(&ty)?
                }
                (_, "Range") => self.range(decl, told)?,
                // It is called with a pointer.
                (_, "Deleter") => {
                    let ty = self.argument_of(decl, told)?;
                    let rest = match ty {
                        Ty::Class(c) if self.p.node(c).is("isEmpty") => 0,
                        _ => self.layout(&ty)?.0,
                    };
                    format!("⟨{rest}, {}⟩", self.callable(&ty, 1, true)?)
                }
                // `a < b` of what the template is about.
                ("Less", _) if self.argument_of(decl, "Less").is_err() => {
                    let ty = self.argument_of(decl, "Tp").or_else(|_| self.value_of(decl))?;
                    self.less(&ty, decl)?
                }
                // How the library asks the hash and the comparison about a key of another type.
                ("OtherHash" | "OtherPred", _) => {
                    let start =
                        *self.p.defined.get(&*self.p.node(decl).mangled).context("a function that finds")?;
                    let wanted =
                        if told == "OtherHash" { "unordered_map_hasher" } else { "unordered_map_equal" };
                    let name = self.found_from(start, |l, f| {
                        let is_it = l.p.node(f).name == "operator()"
                            && l.p.parent_class(f).is_ok_and(|c| last_word(&l.p.node(c).name) == wanted);
                        Ok(if is_it { l.function(f).map(|g| g.0) } else { None })
                    })?;
                    format!("({name} Ptr.null)")
                }
                // A function of somebody else that the library itself calls.
                ("status" | "symlink_status" | "strerror", _) => {
                    let whole = match told.as_str() {
                        "strerror" => told.clone(),
                        _ => format!("std::filesystem::__{told}"),
                    };
                    let is_it = |f: &Id| is_function(self.p.node(*f)) && self.p.qualified[f] == whole;
                    let f = self.p.qualified.keys().copied().filter(is_it).min();
                    let f = f.with_context(|| format!("`{whole}`, which this file doesn't declare"))?;
                    self.outside(f).with_context(|| format!("`{whole}` from outside"))?
                }
                // It is called with the places of elements.
                (_, f) if f.contains("→") => {
                    let ty = self.argument_of(decl, told)?;
                    self.callable(&ty, binders(f).len(), false)?
                }
                _ => bail!("what `{told}` is told"),
            };
            text += &format!(
                " ({told} := {})",
                what.strip_prefix('(').and_then(|w| w.strip_suffix(')')).unwrap_or(&what)
            );
        }
        let is_invoked = hand.told.iter().any(|t| t.0 == "invoke");
        let mut own: Vec<(String, &'static str)> =
            params.iter().filter(|p| !is_invoked || p.0 == "this").cloned().collect();
        // `i++` has a number that says nothing.
        if ["operator++", "operator--"].contains(&self.p.node(decl).name.as_str())
            && own.len() == hand.given.len() + 1
        {
            own.pop();
        }
        let params = &own[..];
        let has_maker = hand.told.iter().any(|t| TAKES_ALL.contains(&t.0.as_str()));
        ensure!(
            hand.given.len() == params.len() || has_maker && hand.given.len() < params.len(),
            "`{}` takes {} arguments, and the call has {}",
            hand.lean,
            hand.given.len(),
            params.len()
        );
        for (own, (x, ty)) in hand.given.iter().zip(params) {
            ensure!(own == "α" || own == ty, "`{}` takes {own} where the call has {ty}", hand.lean);
            text += &format!(" {x}");
        }
        ensure!(hand.ret == ret || hand.ret == "α", "`{}` gives {}, and the call {ret}", hand.lean, hand.ret);
        Ok(vec![if ret == "Unit" { Step::Do(text) } else { Step::Return(format!("(← {text})")) }])
    }

    /// What a template is filled in with, that of the class around a function or that of the function itself: the text, and the type.
    fn argument(&mut self, decl: Id, i: usize) -> Result<(String, Ty)> {
        let class = self
            .p
            .parent_class(decl)
            .ok()
            .filter(|c| !super::program::arguments(&self.p, self.p.node(*c)).is_empty());
        let of = class.unwrap_or(decl);
        let all = super::program::arguments(&self.p, self.p.node(of));
        let text =
            all.get(i).with_context(|| format!("the argument {i} of `{}`", self.p.node(of).name))?.clone();
        let ty = self.p.ty_from(&text, of)?;
        Ok((text, ty))
    }

    /// The type that a parameter of a template, by its name, is filled in with.
    fn argument_of(&mut self, decl: Id, name: &str) -> Result<Ty> {
        let class = self.p.parent_class(decl).ok();
        for (of, template) in
            [(Some(decl), template_of(&self.p, decl)), (class, class.map(|c| self.p.parent[c as usize]))]
        {
            let (Some(of), Some(template)) = (of, template) else { continue };
            let kinds = ["TemplateTypeParmDecl", "NonTypeTemplateParmDecl", "TemplateTemplateParmDecl"];
            let names: Vec<&str> = (self.p.node(template).inner.iter().map(|c| self.p.node(*c)))
                .filter(|n| kinds.contains(&n.kind.as_str()))
                .map(|n| n.name.trim_start_matches('_'))
                .collect();
            if let Some(i) = names.iter().position(|n| *n == name) {
                let all = super::program::arguments(&self.p, self.p.node(of));
                let text = all.get(i).with_context(|| format!("the argument `{name}`"))?.clone();
                return self.p.ty_from(&text, of);
            }
        }
        // A name that the class itself gives a type: `value_type`. Where a class is only declared, its template can have parameters without a name.
        let class = class.with_context(|| format!("the parameter `{name}` of a template"))?;
        let other = match name {
            "Compare" => "key_compare",
            "Key" => "key_type",
            "Tp" => "mapped_type",
            "Hash" => "hasher",
            "Pred" => "key_equal",
            _ => name,
        };
        self.named_in(class, name).or_else(|_| self.named_in(class, other))
    }

    /// The class of the first parameter of a function, also behind a pointer.
    fn class_of_first(&mut self, decl: Id) -> Result<Id> {
        let first = self
            .p
            .node(decl)
            .inner
            .iter()
            .copied()
            .find(|c| self.p.node(*c).kind == "ParmVarDecl")
            .context("a parameter")?;
        let text = self
            .p
            .node(first)
            .whole_type()
            .trim_end_matches(['&', '*', ' '])
            .trim_start_matches("const ")
            .to_string();
        match self.p.ty_from(&text, first)? {
            Ty::Class(c) => Ok(c),
            other => bail!("a class where {other:?} is"),
        }
    }

    /// The class that a template is filled in with at a place, by the class that clang names there and not by its text.
    fn class_argument(&self, decl: Id, i: usize) -> Option<Ty> {
        let args =
            self.p.node(decl).inner.iter().copied().filter(|c| self.p.node(*c).kind == "TemplateArgument");
        let mut left: Vec<Id> = args.clone().nth(i).map(|a| self.p.node(a).inner.to_vec())?;
        while let Some(at) = left.pop() {
            let n = self.p.node(at);
            if n.kind == "RecordType" {
                return self.p.referred(n, "decl").map(|d| Ty::Class(self.p.definition_of(d)));
            }
            if !matches!(
                n.kind.as_str(),
                "ElaboratedType" | "TemplateSpecializationType" | "TypedefType" | "UsingType" | "QualType"
            ) {
                return None;
            }
            left.extend(&n.inner);
        }
        None
    }

    /// The class `elements_view` that a member is of, or that an iterator is of, also when that is the first argument.
    fn view_of(&self, decl: Id) -> Option<Id> {
        let mut at = self.p.parent_class(decl).ok();
        if at.is_none() {
            let first =
                self.p.node(decl).inner.iter().copied().find(|c| self.p.node(*c).kind == "ParmVarDecl")?;
            let text = self.without_reference(self.p.node(first).whole_type());
            at = match self.p.ty_from(&text, first) {
                Ok(Ty::Class(c)) => Some(c),
                _ => None,
            };
        }
        while let Some(c) = at {
            if self.p.node(c).name == "elements_view" {
                return Some(c);
            }
            let up = self.p.around(self.p.parent[c as usize], is_class);
            at = up.filter(|u| *u != c);
        }
        None
    }

    /// What a view is of: the class of the container, or of the two iterators; and how far the part of an element is behind its beginning.
    fn viewed(&mut self, view: Id) -> Result<(Id, usize)> {
        let args = super::program::arguments(&self.p, self.p.node(view));
        let first = args.first().context("what a view is of")?;
        let Ty::Class(mut of) = self.p.ty_from(first, view)? else { bail!("a view of `{first}`") };
        if self.p.node(of).name == "ref_view" {
            let inner = super::program::arguments(&self.p, self.p.node(of))
                .first()
                .cloned()
                .context("what a view is of")?;
            let Ty::Class(c) = self.p.ty_from(&self.without_reference(&inner), of)? else {
                bail!("a view of `{inner}`")
            };
            of = c;
        }
        let number = args
            .get(1)
            .map(|a| a.trim_end_matches(|c: char| c.is_alphabetic()).to_string())
            .unwrap_or_default();
        let at = match number.as_str() {
            "0" => 0,
            "1" => {
                let ty = self.value_in(of)?;
                let Ty::Class(pair) = ty else { bail!("a view of {ty:?}") };
                self.offset_in(pair, &["second"])?
            }
            _ => bail!("the part `{number}` of an element"),
        };
        Ok((of, at))
    }

    /// The elements of a container, or of what lies between two iterators.
    fn value_in(&mut self, c: Id) -> Result<Ty> {
        if self.p.node(c).name == "subrange" {
            let first =
                super::program::arguments(&self.p, self.p.node(c)).first().cloned().context("an iterator")?;
            return Ok(self.steps_by(&first, c)?.1);
        }
        self.named_in(c, "value_type")
    }

    /// The class of the iterator that an iterator of a view has.
    fn inner_iterator(&mut self, decl: Id) -> Result<Id> {
        let view = self.view_of(decl).context("a view")?;
        let own = match self.p.parent_class(decl) {
            Ok(c) => c,
            Err(_) => self.class_of_first(decl)?,
        };
        let field = self
            .p
            .node(own)
            .inner
            .iter()
            .copied()
            .find(|c| self.p.node(*c).kind == "FieldDecl")
            .context("the iterator in an iterator")?;
        let text = self.p.node(field).whole_type().to_string();
        match self.p.ty_from(&text, field).or_else(|_| self.p.ty_from(&text, view))? {
            Ty::Class(c) => Ok(c),
            other => bail!("an iterator {other:?}"),
        }
    }

    /// `++` of an iterator that is an object, and where it leads to.
    fn members_of_iterator(&mut self, c: Id) -> Result<(String, String)> {
        let of = match last_word(&self.p.qualified.get(&c).cloned().unwrap_or_default()) {
            "hash_map_const_iterator" | "hash_map_iterator" | "hash_const_iterator" | "hash_iterator" => {
                "Std.TableIterator"
            }
            "map_iterator" | "map_const_iterator" | "tree_iterator" | "tree_const_iterator" => {
                "Std.SortedIterator"
            }
            other => bail!("a view with `{other}`"),
        };
        Ok((format!("{of}.next"), format!("{of}.value")))
    }

    /// The number in the type of the first parameter, when that is an array of the library.
    fn size_of_array(&mut self, decl: Id) -> Option<String> {
        self.p.parent_class(decl).ok()?;
        let c = self.class_of_first(decl).ok().filter(|c| self.p.node(*c).name == "array")?;
        super::program::arguments(&self.p, self.p.node(c)).get(1).cloned()
    }

    /// Which part of a tuple or a pair has a type: `get<T>(t)`.
    fn part_by_type(&mut self, decl: Id) -> Result<usize> {
        let class = self.class_of_first(decl)?;
        let text =
            super::program::arguments(&self.p, self.p.node(decl)).first().cloned().context("which part")?;
        let ty = self.p.ty_from(&text, decl)?;
        let all = super::program::arguments(&self.p, self.p.node(class));
        let i = all.iter().position(|a| *a == text);
        let i = i.or_else(|| all.iter().position(|a| self.p.ty_from(a, class).is_ok_and(|t| t == ty)));
        i.with_context(|| format!("`{text}` in a tuple"))
    }

    /// The text of the type that a pointer leads to.
    fn steps_text(&self, text: &str, _from: Id) -> Option<String> {
        let t = text.trim().trim_end_matches("const").trim_end();
        t.strip_suffix('*').map(|t| t.trim().to_string())
    }

    /// `--` of the iterator that a reverse iterator has, and where one leads to.
    fn backwards(&mut self, decl: Id, what: &str) -> Result<String> {
        let class = self.p.parent_class(decl)?;
        let text =
            super::program::arguments(&self.p, self.p.node(class)).first().cloned().context("an iterator")?;
        let own = match self.p.ty_from(&text, class)? {
            Ty::Pointer => {
                let of = self.p.ty_from(led_to(&text), class)?;
                return Ok(match what {
                    "leads" => "(load Ptr)".to_string(),
                    _ => format!("(Std.Contiguous.previous {})", self.layout(&of)?.0),
                });
            }
            Ty::Class(c) => c,
            other => bail!("a reverse iterator of {other:?}"),
        };
        let first = super::program::arguments(&self.p, self.p.node(own)).first().cloned().unwrap_or_default();
        Ok(match (last_word(&self.p.qualified.get(&own).cloned().unwrap_or_default()), what) {
            ("wrap_iter", "leads") => "Std.Contiguous.value".to_string(),
            ("wrap_iter", _) => {
                let of = self.p.ty_from(led_to(&first), own)?;
                format!("(Std.Contiguous.previous {})", self.layout(&of)?.0)
            }
            ("list_iterator" | "list_const_iterator", "leads") => "Std.ListIterator.value".to_string(),
            ("list_iterator" | "list_const_iterator", _) => "Std.ListIterator.previous".to_string(),
            ("map_iterator" | "map_const_iterator" | "tree_const_iterator", "leads") => {
                "Std.SortedIterator.value".to_string()
            }
            ("map_iterator" | "map_const_iterator" | "tree_const_iterator", _) => {
                "Std.SortedIterator.previous".to_string()
            }
            (other, _) => bail!("a reverse iterator of `{other}`"),
        })
    }

    /// The variant that a function is about: its own class, or one of its parameters.
    fn variant_of(&mut self, decl: Id) -> Result<Id> {
        if let Ok(c) = self.p.parent_class(decl)
            && self.p.node(c).name == "variant"
        {
            return Ok(c);
        }
        for p in self.p.node(decl).inner.iter().copied().filter(|c| self.p.node(*c).kind == "ParmVarDecl") {
            let text = self
                .p
                .node(p)
                .whole_type()
                .trim_end_matches(['&', '*', ' '])
                .trim_start_matches("const ")
                .to_string();
            if let Ok(Ty::Class(c)) = self.p.ty_from(&text, p)
                && self.p.node(c).name == "variant"
            {
                return Ok(c);
            }
        }
        bail!("the variant of `{}`", self.p.node(decl).name)
    }

    /// Where a field is, by the names of the fields on the way to it; bases are gone through without a name.
    fn offset_in(&mut self, class: Id, names: &[&str]) -> Result<usize> {
        let (mut class, mut out) = (class, 0);
        for name in names {
            let mut left = vec![(class, vec![])];
            let (at, way, i) = loop {
                let (at, way) = left.pop().with_context(|| format!("the field `{name}` of the library"))?;
                let parts = self.p.class(at)?.parts;
                let is_it = |p: &super::program::Part| matches!(p, super::program::Part::Field(f, _) if self.p.node(*f).name == *name);
                if let Some(i) = parts.iter().position(is_it) {
                    break (at, way, i);
                }
                for (i, p) in parts.iter().enumerate() {
                    if let super::program::Part::Base(b) = p {
                        left.push((*b, [&way[..], &[i]].concat()));
                    }
                }
            };
            out += self.distance_of(class, &way)?;
            out += self.offsets(at)?.get(i).copied().flatten().context("where a field begins")?;
            if let super::program::Part::Field(_, Ty::Class(c)) = self.p.class(at)?.parts[i].clone() {
                class = c;
            }
        }
        Ok(out)
    }

    /// Which one of a variant a function is about: `T` in `get<T>(v)`, or its number.
    fn alternative(&mut self, decl: Id) -> Result<usize> {
        let class = self.variant_of(decl)?;
        let text = super::program::arguments(&self.p, self.p.node(decl))
            .first()
            .cloned()
            .context("which one of a variant")?;
        if let Ok(i) = text.parse() {
            return Ok(i);
        }
        let ty = self.p.ty_from(&text, decl)?;
        let all = super::program::arguments(&self.p, self.p.node(class));
        // By the text when a pointer or a number is meant, of which there can be several kinds.
        let i = all.iter().position(|a| *a == text);
        let i = i.or_else(|| all.iter().position(|a| self.p.ty_from(a, class).is_ok_and(|t| t == ty)));
        i.with_context(|| format!("`{text}` in a variant"))
    }

    /// The parts of a tuple: where each is, and what it is as an element.
    fn parts_of_tuple(&mut self, class: Id) -> Result<String> {
        let mut out = Vec::new();
        for (at, ty) in self.leaves(class)? {
            out.push(format!("({at}, {})", self.element(&ty)?));
        }
        Ok(format!("[{}]", out.join(", ")))
    }

    /// Where the parts of a tuple are, with their types.
    fn leaves(&mut self, class: Id) -> Result<Vec<(usize, Ty)>> {
        let base = self.offset_in(class, &["__base_"])?;
        let Some(super::program::Part::Field(_, Ty::Class(all))) =
            self.p.class(class)?.parts.first().cloned()
        else {
            bail!("the parts of a tuple")
        };
        let args = super::program::arguments(&self.p, self.p.node(class));
        let mut out = Vec::new();
        for (i, text) in args.iter().enumerate() {
            let at = base + self.distance_of(all, &[i])?;
            out.push((at, self.p.ty_from(text, class)?));
        }
        Ok(out)
    }

    /// How each part of a tuple is made from its argument.
    fn made_each(&mut self, decl: Id, params: &[(String, &'static str)]) -> Result<String> {
        let start =
            *self.p.defined.get(&*self.p.node(decl).mangled).context("a function that makes a tuple")?;
        let (mut left, mut seen, mut found) =
            (VecDeque::from([start]), BTreeSet::from([start]), BTreeMap::new());
        while let Some(f) = left.pop_front() {
            if let Ok(c) = self.p.parent_class(f)
                && self.p.node(c).name == "__tuple_leaf"
                && self.p.node(f).kind == "CXXConstructorDecl"
            {
                let i = super::program::arguments(&self.p, self.p.node(c))
                    .first()
                    .and_then(|a| a.parse::<usize>().ok())
                    .context("the number of a part")?;
                found.entry(i).or_insert(f);
            }
            left.extend(self.called_in(f).into_iter().filter(|d| seen.insert(*d)));
        }
        let args: Vec<String> =
            params.iter().map(|p| p.0.clone()).filter(|x| x != "this" && x != "result").collect();
        ensure!(found.len() == args.len(), "{} of the {} parts of a tuple", found.len(), args.len());
        let mut out = Vec::new();
        for ((_, f), x) in found.iter().zip(&args) {
            let init = self
                .p
                .node(*f)
                .inner
                .iter()
                .copied()
                .find(|c| self.p.node(*c).kind == "CXXCtorInitializer")
                .context("how a part of a tuple is made")?;
            out.push(self.made_part(*f, init, std::slice::from_ref(x))?);
        }
        Ok(format!("[{}]", out.join(", ")))
    }

    /// How each part of a tuple gets the one of another tuple.
    fn assigned_each(&mut self, decl: Id, params: &[(String, &'static str)]) -> Result<String> {
        let start = *self.p.defined.get(&*self.p.node(decl).mangled).context("a function that assigns")?;
        let text = self.found_from(start, |l, f| {
            if !l.p.node(f).name.starts_with("__memberwise_") {
                return Ok(None);
            }
            let name = l.function(f).context("the assignments of a tuple")?.0;
            Ok(Some(name))
        })?;
        let mut args: Vec<&str> = params.iter().map(|p| p.0.as_str()).collect();
        // What says the types and the numbers has nothing in it.
        let f = self
            .p
            .defined
            .values()
            .copied()
            .find(|f| self.names.get(&*self.p.node(*f).mangled) == Some(&text))
            .context("the assignments of a tuple")?;
        let n = super::lower::signature(self, f).0.len();
        args.resize(n, "Ptr.null");
        Ok(format!("[{text} {}]", args.join(" ")))
    }

    /// The call of a visitor with each one of a variant.
    fn visits(&mut self, decl: Id, params: &[(String, &'static str)]) -> Result<String> {
        let class = self.variant_of(decl)?;
        let start = *self.p.defined.get(&*self.p.node(decl).mangled).context("a function that visits")?;
        let mut all = vec![];
        let (mut left, mut seen) = (VecDeque::from([start]), BTreeSet::from([start]));
        while let Some(f) = left.pop_front() {
            if self.p.node(f).name == "__invoke" {
                all.push(f);
            }
            left.extend(self.called_in(f).into_iter().filter(|d| seen.insert(*d)));
        }
        let text = self.text_of_argument(decl, "Visitor").context("a visitor")?;
        let visitor = self.p.ty_from(text.trim_end_matches(['&', ' ']).trim_start_matches("const "), decl)?;
        let result = params.iter().any(|p| p.0 == "result");
        let mut out = Vec::new();
        for text in super::program::arguments(&self.p, self.p.node(class)) {
            let ty = self.p.ty_from(&text, class)?;
            let is_of = |f: &&Id| {
                let own: Vec<Id> = self
                    .p
                    .node(**f)
                    .inner
                    .iter()
                    .copied()
                    .filter(|c| self.p.node(*c).kind == "ParmVarDecl")
                    .collect();
                own.len() == 2 && {
                    let t = self.p.node(own[1]).whole_type().trim_end_matches(['&', ' ']);
                    let bare = t.strip_prefix("const ").unwrap_or(t);
                    let bare = bare.strip_suffix("const").unwrap_or(bare).trim_end();
                    // Of a pointer the word in front says something of what it leads to.
                    let own_text = t.strip_suffix("const").unwrap_or(t).trim_end();
                    [bare, own_text].contains(&text.as_str())
                        || matches!(ty, Ty::Class(_)) && self.p.ty_from(bare, own[1]).is_ok_and(|t| t == ty)
                }
            };
            let f =
                *all.iter().find(is_of).with_context(|| format!("the call of a visitor with a `{text}`"))?;
            let name = self.call_from(f, &visitor, 1, if result { "result" } else { "α" })?;
            out.push(if result { format!("(fun f a => {name} result f a)") } else { name });
        }
        Ok(format!("[{}]", out.join(", ")))
    }

    /// Whether an assignment to a variant makes the new value at its place, and not somewhere else first ([variant.assign]).
    fn are_direct(&mut self, decl: Id) -> Result<Vec<(usize, bool)>> {
        // One that only copies bytes has no body in the tree.
        let Some(start) = self.p.defined.get(&*self.p.node(decl).mangled).copied() else { return Ok(vec![]) };
        let (mut left, mut seen, mut out) = (VecDeque::from([start]), BTreeSet::from([start]), vec![]);
        while let Some(f) = left.pop_front() {
            if self.p.node(f).name == "__assign_alt" {
                let i = super::program::arguments(&self.p, self.p.node(f))
                    .first()
                    .and_then(|a| a.parse().ok())
                    .context("which one of a variant")?;
                let mut inner = vec![f];
                while let Some(at) = inner.pop() {
                    let n = self.p.node(at);
                    if n.kind == "CXXOperatorCallExpr" && n.inner.len() == 3 && n.whole_type() == "void" {
                        out.push((i, self.p.node(n.inner[2]).whole_type().contains("true")));
                        break;
                    }
                    inner.extend(&n.inner);
                }
            }
            left.extend(self.called_in(f).into_iter().filter(|d| seen.insert(*d)));
        }
        Ok(out)
    }

    /// The other value in `x ? *x : other`, as `value_or` has it.
    fn other_value(
        &mut self,
        decl: Id,
        params: &[(String, &'static str)],
        ret: &'static str,
    ) -> Result<String> {
        let start =
            *self.p.defined.get(&*self.p.node(decl).mangled).context("a function with another value")?;
        let mut left = vec![start];
        let e = loop {
            let at = left.pop().context("the other value")?;
            let n = self.p.node(at);
            if n.kind == "ConditionalOperator" {
                break n.inner[2];
            }
            left.extend(&n.inner);
        };
        let args: Vec<String> =
            params.iter().map(|p| p.0.clone()).filter(|x| x != "this" && x != "result").collect();
        if ret == "Unit" {
            let ty = self.p.ty_of(e)?;
            return self.made_by(start, &ty, e, &args);
        }
        let mut b = Body::of(self, start);
        let own = b.parameters_but(start, "in_place_t")?;
        let v = b.whole_value(e)?;
        b.emit(Step::Return(v));
        let steps = b.take();
        let name = self.free_name("Std.other");
        self.add(name.clone(), "the other value", own, ret, steps);
        Ok(format!("({name} {})", args.join(" ")))
    }

    /// `a == b` of two places of a type.
    fn same(&mut self, ty: &Ty) -> Result<String> {
        Ok(match ty {
            Ty::Whole(t) => format!("(fun a b => do return (← load {t} a) == (← load {t} b))"),
            Ty::Pointer => "(fun a b => do return (← load Ptr a) == (← load Ptr b))".to_string(),
            Ty::Double => "(fun a b => do return Double.eq (← load Double a) (← load Double b))".to_string(),
            Ty::Class(c) => match last_word(&self.p.qualified.get(c).cloned().unwrap_or_default()) {
                "basic_string" => format!("(Std.StringOf.equal {})", self.unit_of(*c)?),
                "basic_string_view" => format!("(Std.StringView.equal {})", self.unit_of(*c)?),
                "pair" => {
                    let mut parts = Vec::new();
                    for (name, at) in [("first_type", 0), ("second_type", self.offset_in(*c, &["second"])?)] {
                        let of = self.named_in(*c, name)?;
                        parts.push(format!("(← {} (a +ₚ {at}) (b +ₚ {at}))", self.same(&of)?));
                    }
                    format!("(fun a b => do return {})", parts.join(" && "))
                }
                other => bail!("`==` of `{other}`"),
            },
            other => bail!("`==` of {other:?}"),
        })
    }

    /// `*result = *first`, or `*result = op(*first)`, as clang has it in the function, with the object that is called and the two places.
    fn moved_in(&mut self, decl: Id, has_call: bool) -> Result<String> {
        let start = *self.p.defined.get(&*self.p.node(decl).mangled).context("a function that copies")?;
        let own = self.value_of(decl)?;
        if !has_call {
            let text = ["OutputIterator", "OutIter"]
                .iter()
                .find_map(|n| self.text_of_argument(decl, n))
                .context("the iterator of a result")?;
            if self.steps_by(&text, decl)?.1 == own {
                return Ok(format!("(Std.Element.assign ({}))", self.element(&own)?));
            }
        }
        self.found_from(start, |l, f| {
            let (mut left, mut found) = (vec![f], None);
            while let Some(at) = left.pop() {
                let n = l.p.node(at);
                let (to, from) = match n.kind.as_str() {
                    "BinaryOperator" if n.say("opcode") == Some("=") => (n.inner[0], n.inner[1]),
                    "CXXOperatorCallExpr" if n.inner.len() == 3 && l.is_operator(n.inner[0], "operator=") => {
                        (n.inner[1], n.inner[2])
                    }
                    _ => {
                        left.extend(n.inner.iter().rev());
                        continue;
                    }
                };
                let is_star = |e: Id| {
                    let n = l.p.node(e);
                    n.kind == "UnaryOperator" && n.say("opcode") == Some("*")
                        || n.kind == "CXXOperatorCallExpr" && l.is_operator(n.inner[0], "operator*")
                };
                if is_star(to) {
                    found = Some((at, to, from));
                    break;
                }
                left.extend(n.inner.iter().rev());
            }
            let Some((e, to, from)) = found else { return Ok(None) };
            let mut replaced = std::collections::HashMap::from([(to, "to_".to_string())]);
            let mut called = None;
            if has_call {
                let mut at = from;
                while !(l.p.node(at).kind == "CXXOperatorCallExpr"
                    && l.is_operator(l.p.node(at).inner[0], "operator()"))
                {
                    at = *l.p.node(at).inner.first().context("the call in an assignment")?;
                }
                let n = l.p.node(at);
                called = l.parameter_in(n.inner[1]);
                replaced.insert(l.element_in(n.inner[2])?, "from_".to_string());
            } else {
                replaced.insert(l.element_in(from)?, "from_".to_string());
            }
            let name = l.free_name("Std.moved");
            let mut b = Body::of(l, f);
            if let Some(p) = called {
                let at = b.node(p).at;
                b.variables.insert(at, super::body::Spot::Place("f".to_string()));
            }
            b.replaced = replaced;
            b.whole(|b| b.effect(e))?;
            let steps = b.take();
            let names: &[&str] = if has_call { &["f", "to_", "from_"] } else { &["to_", "from_"] };
            l.add(
                name.clone(),
                "how the library moves an element",
                names.iter().map(|x| (x.to_string(), "Ptr")).collect(),
                "Unit",
                steps,
            );
            Ok(Some(name))
        })
    }

    /// Whether what is called is the operator with a name.
    fn is_operator(&self, callee: Id, name: &str) -> bool {
        self.p
            .referred(self.p.node(self.bare(callee)), "referencedDecl")
            .is_some_and(|d| self.p.node(d).name == name)
    }

    /// A text of a type without what makes it a reference or lets nobody change it.
    fn without_reference(&self, text: &str) -> String {
        let t = text.trim().trim_end_matches(['&', ' ']);
        let t = t.strip_prefix("const ").unwrap_or(t);
        t.to_string()
    }

    /// The type that a class gives a name: `value_type`.
    fn named_in(&self, class: Id, name: &str) -> Result<Ty> {
        let has_name = |c: &Id| {
            matches!(self.p.node(*c).kind.as_str(), "TypedefDecl" | "TypeAliasDecl")
                && self.p.node(*c).name == name
        };
        let alias = self.p.node(class).inner.iter().copied().find(has_name);
        let alias = alias.with_context(|| format!("`{name}` of `{}`", self.p.node(class).name))?;
        self.p.ty_of(alias)
    }

    /// The text of a template's argument by the name of its parameter.
    fn text_of_argument(&self, decl: Id, name: &str) -> Option<String> {
        let template = template_of(&self.p, decl)?;
        let kinds = ["TemplateTypeParmDecl", "NonTypeTemplateParmDecl", "TemplateTemplateParmDecl"];
        let all = self.p.node(template).inner.iter().map(|c| self.p.node(*c));
        let i = all
            .filter(|n| kinds.contains(&n.kind.as_str()))
            .position(|n| n.name.trim_start_matches('_') == name)?;
        super::program::arguments(&self.p, self.p.node(decl)).get(i).cloned()
    }

    /// The elements that two iterators bound, and how one of the container is made from one of them.
    fn range(&mut self, decl: Id, name: &str) -> Result<String> {
        let class = self.p.parent_class(decl)?;
        let own = self.named_in(class, "value_type")?;
        let text = self.text_of_argument(decl, name).with_context(|| format!("the iterator `{name}`"))?;
        let (steps, from) = self.steps_by(&text, decl)?;
        let places = format!("{steps}.places");
        if own == from {
            let of = self.element(&own)?;
            return Ok(format!("(Std.Range.same {places} ({of}))"));
        }
        if let (Ty::Whole(a), Ty::Whole(b)) = (&own, &from) {
            let cast = format!("(fun p q => do store p (cast {a} (← load {b} q)))");
            return Ok(format!("(Std.Range.mk {places} {cast} {cast} none)"));
        }
        // An element of another type: how one is made from it stands in what the library does.
        let start = *self.p.defined.get(&*self.p.node(decl).mangled).context("a function with a range")?;
        let from_text = self.steps_text(&text, decl).unwrap_or_default();
        let make = self.found_from(start, |l, f| {
            let n = l.p.node(f);
            let params: Vec<Id> =
                n.inner.iter().copied().filter(|c| l.p.node(*c).kind == "ParmVarDecl").collect();
            if !n.name.ends_with("construct_at") || params.len() != 2 {
                return Ok(None);
            }
            let text = l.p.node(params[1]).whole_type().to_string();
            let is_own =
                l.p.ty_from(text.trim_end_matches('&').trim_end().trim_start_matches("const "), f)
                    .is_ok_and(|t| t == from);
            if !is_own {
                return Ok(None);
            }
            let name = l.function(f).context("`construct_at`")?.0;
            Ok(Some(format!("(fun p q => discard ({name} p q))")))
        });
        // Where nothing is made in the range itself the elements are of one type all the same: `char *` from `char *const`.
        let make = match make {
            Ok(make) => make,
            Err(_) if own == Ty::Pointer && from == Ty::Pointer && !from_text.is_empty() => {
                return Ok(format!("(Std.Range.same {places} ({}))", self.element(&own)?));
            }
            Err(why) => return Err(why),
        };
        // The container's element from one of the other type goes to its place as a new one would, when nothing ends with it.
        let of = self.element(&own)?;
        let assign = format!(
            "(fun p q => do if ({of}).isPlain then {make} p q else Std.noSuch \"the assignment of another type\")"
        );
        Ok(format!("(Std.Range.mk {places} {make} {assign} none)"))
    }

    /// The first thing that a function gives of all that one calls, itself or through others.
    fn found_from(
        &mut self,
        start: Id,
        mut find: impl FnMut(&mut Self, Id) -> Result<Option<String>>,
    ) -> Result<String> {
        let (mut left, mut seen) = (VecDeque::from([start]), BTreeSet::from([start]));
        while let Some(f) = left.pop_front() {
            if let Some(found) = find(self, f)? {
                return Ok(found);
            }
            for d in self.called_in(f) {
                if seen.insert(d) {
                    left.push_back(d);
                }
            }
            ensure!(seen.len() < 4000, "how `{}` makes its object", self.p.node(start).name);
        }
        bail!("how `{}` makes its object", self.p.node(start).name)
    }

    /// The functions with a body that one names, constructors among them.
    fn called_in(&self, f: Id) -> Vec<Id> {
        let (mut out, mut inner) = (Vec::new(), vec![f]);
        while let Some(at) = inner.pop() {
            let n = self.p.node(at);
            let mut found: Vec<Id> =
                [self.p.referred(n, "referencedDecl"), self.p.referred(n, "referencedMemberDecl")]
                    .into_iter()
                    .flatten()
                    .filter(|d| is_function(self.p.node(*d)))
                    .collect();
            // A constructor of a base or of a part, or the one that a class has from its base.
            if let Ok(Ty::Class(c)) = self.p.ty_of(at) {
                let wanted = n.other_type("ctorType").map(str::to_string);
                let inherited = (n.kind == "CXXInheritedCtorInitExpr").then(|| self.p.node(f).ty.to_string());
                found.extend(wanted.or(inherited).and_then(|w| self.p.constructor(c, &w)));
            }
            out.extend(found.iter().filter_map(|d| self.p.defined.get(&*self.p.node(*d).mangled)));
            inner.extend(n.inner.iter().rev());
        }
        out
    }

    /// The address of what a `std::function` does with its target: a copy of it, its end, and the call of it.
    fn code_of_target(&mut self, decl: Id, what: &str) -> Result<String> {
        let ty = self.argument_of(decl, "Fp")?;
        if what == "callCode" {
            // In the tree the library keeps the target in a class of its own, which has the call with clang's conversions.
            let start =
                *self.p.defined.get(&*self.p.node(decl).mangled).context("a function that keeps a target")?;
            let class = self.class_in(start, "__alloc_func")?;
            let is_call = |c: &Id| {
                self.p.node(*c).name == "operator()" && self.p.defined.contains_key(&*self.p.node(*c).mangled)
            };
            let f = self.p.node(class).inner.iter().copied().find(is_call).context("the call of a target")?;
            let (own, ret) = super::lower::signature(self, f);
            let of = self.p.node(f).mangled.to_string();
            self.function(f).context("the call of a target")?;
            let i = self.pointed.iter().position(|p| p.id.is_some() && p.of == of).unwrap_or_else(|| {
                self.pointed.push(super::lower::Pointed { of, id: Some(f), types: vec![], ret: "Unit" });
                self.pointed.len() - 1
            });
            self.through(own.iter().map(|p| p.1).collect(), ret);
            return Ok(format!("(Ptr.code {i})"));
        }
        let of = self.element(&ty)?;
        let key = format!("{what} {ty:?} {}", if ty == Ty::Pointer { "" } else { &of });
        if let Some(name) = self.end_functions.get(&key).cloned() {
            return Ok(self.code_of(&name, vec!["Ptr"], if what == "copyCode" { "Ptr" } else { "Unit" }));
        }
        let name = self.free_name(if what == "copyCode" { "Std.targetCopied" } else { "Std.targetEnded" });
        self.end_functions.insert(key, name.clone());
        let steps = if what == "copyCode" {
            vec![
                Step::Bind("q".to_string(), "Ptr".to_string(), format!("alloc (Std.Element.size ({of}))")),
                Step::Do(format!("Std.Element.copy ({of}) q p")),
                Step::Return("q".to_string()),
            ]
        } else {
            vec![Step::Do(format!("Std.Element.finish ({of}) p")), Step::Do("free p".to_string())]
        };
        let ret = if what == "copyCode" { "Ptr" } else { "Unit" };
        self.add(name.clone(), "the target of a function", vec![("p".to_string(), "Ptr")], ret, steps);
        Ok(self.code_of(&name, vec!["Ptr"], ret))
    }

    /// A class of the library by its name, of which a function calls something.
    fn class_in(&mut self, start: Id, name: &str) -> Result<Id> {
        let (mut left, mut seen) = (VecDeque::from([start]), BTreeSet::from([start]));
        while let Some(f) = left.pop_front() {
            if let Ok(c) = self.p.parent_class(f)
                && self.p.node(c).name == name
            {
                return Ok(c);
            }
            left.extend(self.called_in(f).into_iter().filter(|d| seen.insert(*d)));
        }
        bail!("`{name}` in `{}`", self.p.node(start).name)
    }

    /// The call of the target of a `std::function` by its address: each argument by its place.
    fn invoked(&mut self, decl: Id, params: &[(String, &'static str)], ret: &'static str) -> Result<String> {
        let own: Vec<Id> = self
            .p
            .node(decl)
            .inner
            .iter()
            .copied()
            .filter(|c| self.p.node(*c).kind == "ParmVarDecl")
            .collect();
        let result = params.iter().any(|p| p.0 == "result");
        let (mut steps, mut args) = (String::new(), String::new());
        for (i, p) in own.iter().enumerate() {
            let ty = self.p.ty_of(*p)?;
            if ty.is_object() || super::program::is_reference_text(self.p.node(*p).whole_type()) {
                args += &format!(" a{i}");
            } else {
                steps += &format!("let c{i} ← alloc {}; store c{i} a{i}; ", self.layout(&ty)?.0);
                args += &format!(" c{i}");
            }
        }
        let name = self.through(vec!["Ptr"; own.len() + 1 + usize::from(result)], ret);
        Ok(format!("(fun code f => do {steps}{name} code{} f{args})", if result { " result" } else { "" }))
    }

    /// What the names of an iterator's class say of it, and the type of its elements.
    fn steps_by(&mut self, text: &str, from: Id) -> Result<(String, Ty)> {
        Ok(match self.p.ty_from(text, from)? {
            Ty::Pointer => {
                let of = self.p.ty_from(led_to(text), from)?;
                (format!("(Std.Pointers.steps {})", self.layout(&of)?.0), of)
            }
            Ty::Class(c) => {
                let whole = self.p.qualified.get(&c).cloned().unwrap_or_default();
                let first =
                    super::program::arguments(&self.p, self.p.node(c)).first().cloned().unwrap_or_default();
                match last_word(&whole) {
                    "wrap_iter" => {
                        let of = self.p.ty_from(led_to(&first), c)?;
                        (format!("(Std.Contiguous.steps {})", self.layout(&of)?.0), of)
                    }
                    "hash_map_const_iterator"
                    | "hash_map_iterator"
                    | "hash_const_iterator"
                    | "hash_iterator" => {
                        // An iterator into a table of texts has the pair of the table, whose class it names itself.
                        ("Std.TableIterator.steps".to_string(), self.named_in(c, "value_type")?)
                    }
                    "map_iterator" | "map_const_iterator" | "tree_iterator" | "tree_const_iterator" => {
                        ("Std.SortedIterator.steps".to_string(), self.named_in(c, "value_type")?)
                    }
                    "list_iterator" | "list_const_iterator" => {
                        ("Std.ListIterator.steps".to_string(), self.named_in(c, "value_type")?)
                    }
                    "deque_iterator" => {
                        ("Std.DequeIterator.steps".to_string(), self.named_in(c, "value_type")?)
                    }
                    // V8 keeps one of these in a class of its own, for elements that are of another class with the same bytes.
                    "WrappedIterator" => {
                        let steps = self.steps_by(&first, c)?.0;
                        let of = super::program::arguments(&self.p, self.p.node(c))
                            .get(1)
                            .cloned()
                            .context("the elements of an iterator")?;
                        (steps, self.p.ty_from(&of, c)?)
                    }
                    other => bail!("the steps of `{other}`"),
                }
            }
            other => bail!("an iterator {other:?}"),
        })
    }

    fn steps_of(&mut self, decl: Id, name: &str) -> Result<String> {
        let names: &[&str] = match name {
            "Output" => &["OutputIterator", "OutIter"],
            _ => &[
                "InputIterator",
                "InputIterator1",
                "ForwardIterator",
                "RandomAccessIterator",
                "Iter",
                "InputIter",
            ],
        };
        let text = names
            .iter()
            .find_map(|n| self.text_of_argument(decl, n))
            .with_context(|| format!("the iterator `{name}`"))?;
        Ok(self.steps_by(&text, decl)?.0)
    }

    /// Where the elements of a container are that a function gets as a whole.
    fn whole_of_range(&mut self, decl: Id, _name: &str) -> Result<String> {
        let c = self.range_class(decl).or_else(|_| self.class_of_first(decl))?;
        self.elements_in(c)
    }

    /// Where the elements of a container or a view are.
    fn elements_in(&mut self, c: Id) -> Result<String> {
        let whole = self.p.qualified.get(&c).cloned().unwrap_or_default();
        // V8's vector of handles has one of the library with the same bytes.
        if whole.ends_with("v8::LocalVector") {
            return Ok("(Std.Vector.whole 8)".to_string());
        }
        ensure!(whole.starts_with("std::"), "the elements of `{whole}`");
        Ok(match last_word(&whole) {
            "vector" | "array" => {
                let text = super::program::arguments(&self.p, self.p.node(c))
                    .first()
                    .cloned()
                    .context("the elements of a container")?;
                let of = self.p.ty_from(&text, c)?;
                let size = self.layout(&of)?.0;
                if last_word(&whole) == "vector" {
                    format!("(Std.Vector.whole {size})")
                } else {
                    let n = super::program::arguments(&self.p, self.p.node(c))
                        .get(1)
                        .cloned()
                        .context("the size of an array")?;
                    format!("(Std.Array.whole {size} {n})")
                }
            }
            "unordered_map" | "unordered_set" => "Std.Table.whole".to_string(),
            "map" | "set" => "Std.Sorted.whole".to_string(),
            "subrange" => {
                let first = super::program::arguments(&self.p, self.p.node(c))
                    .first()
                    .cloned()
                    .context("an iterator")?;
                format!("(Std.Subrange.whole {})", self.steps_by(&first, c)?.0)
            }
            "elements_view" => {
                let (of, part) = self.viewed(c)?;
                let how = if self.p.node(of).name == "subrange" { "ofRange" } else { "ofContainer" };
                format!("(Std.Elements.{how} {} {part})", self.elements_in(of)?)
            }
            other => bail!("the elements of `{other}`"),
        })
    }

    /// The place in an argument that stands for an element: `*first`, below what clang makes of it for the call.
    fn element_in(&self, mut e: Id) -> Result<Id> {
        loop {
            let n = self.p.node(e);
            let is_between = matches!(
                n.kind.as_str(),
                "ImplicitCastExpr"
                    | "MaterializeTemporaryExpr"
                    | "CXXBindTemporaryExpr"
                    | "ExprWithCleanups"
                    | "ParenExpr"
                    | "CXXConstructExpr"
                    | "CXXMemberCallExpr"
            ) || n.kind == "MemberExpr" && n.say("valueCategory") == Some("prvalue");
            if !is_between {
                ensure!(
                    matches!(n.say("valueCategory"), Some("lvalue" | "xvalue")),
                    "an element in a {}",
                    n.kind
                );
                return Ok(e);
            }
            e = *n.inner.first().context("an element")?;
        }
    }

    /// What a name without its casts refers to, when it's a parameter of the function.
    fn parameter_in(&self, mut e: Id) -> Option<Id> {
        loop {
            let n = self.p.node(e);
            match n.kind.as_str() {
                "DeclRefExpr" => {
                    return self
                        .p
                        .referred(n, "referencedDecl")
                        .filter(|d| self.p.node(*d).kind == "ParmVarDecl");
                }
                "ImplicitCastExpr" | "ParenExpr" | "CXXStaticCastExpr" => e = *n.inner.first()?,
                // `std::forward<F>(f)`
                "CallExpr" if n.inner.len() == 2 => e = n.inner[1],
                _ => return None,
            }
        }
    }

    /// How a function calls an object of a type that it's given: the first such call, in it or in one that it calls, as a function of the object and of where each element is. Clang has found
    /// out which `operator()` that is, and what is made of the elements for it.
    fn call_in(&mut self, decl: Id, of: &Ty, count: usize, gives: &str) -> Result<String> {
        let start =
            *self.p.defined.get(&*self.p.node(decl).mangled).context("a function that calls another one")?;
        self.call_from(start, of, count, gives)
    }

    /// The same from a function on. `result`: the call makes an object there.
    fn call_from(&mut self, start: Id, of: &Ty, count: usize, gives: &str) -> Result<String> {
        self.found_from(start, |l, f| {
            let (mut left, mut found) = (vec![f], None);
            while let Some(at) = left.pop() {
                let n = l.p.node(at);
                let args: &[Id] = match n.kind.as_str() {
                    "CXXOperatorCallExpr" if n.inner.len() == count + 2 => &n.inner[1..],
                    "CallExpr" if n.inner.len() == count + 1 && *of == Ty::Pointer => &n.inner[..],
                    _ => &[],
                };
                if let Some(first) = args.first()
                    && let Some(p) = l.parameter_in(*first)
                    && l.p.ty_from(&l.without_reference(l.p.node(p).whole_type()), p).is_ok_and(|t| t == *of)
                    && (n.kind != "CXXOperatorCallExpr" || l.is_operator(n.inner[0], "operator()"))
                    && args.len() == count + 1
                {
                    found = Some((at, p, args[1..].to_vec()));
                    break;
                }
                left.extend(n.inner.iter().rev());
            }
            let Some((call, p, args)) = found else { return Ok(None) };
            let mut replaced = std::collections::HashMap::new();
            for (i, a) in args.iter().enumerate() {
                replaced.insert(l.element_in(*a)?, format!("a{i}"));
            }
            let name = l.free_name("Std.called");
            let mut b = Body::of(l, f);
            let spot = if *of == Ty::Pointer {
                super::body::Spot::Name("f".to_string())
            } else {
                super::body::Spot::Place("f".to_string())
            };
            let at = b.node(p).at;
            b.variables.insert(at, spot);
            b.replaced = replaced;
            let ty = b.ty(call)?;
            let mut ret =
                if ["Unit", "result"].contains(&gives) || ty == Ty::Void { "Unit" } else { ty.lean() };
            if gives == "result" {
                b.whole(|b| b.build(call, "result"))?;
            } else if ret == "Unit" {
                b.whole(|b| b.effect(call))?;
            } else if gives == "Bool" {
                // The library asks whether it's true, whatever it is.
                ret = "Bool";
                let v = b.whole(|b| b.truth(call))?;
                b.emit(Step::Return(v));
            } else {
                let v = b.whole_value(call)?;
                b.emit(Step::Return(v));
            }
            let steps = b.take();
            let mut own = if gives == "result" {
                vec![("result".to_string(), "Ptr"), ("f".to_string(), "Ptr")]
            } else {
                vec![("f".to_string(), "Ptr")]
            };
            own.extend((0..count).map(|i| (format!("a{i}"), "Ptr")));
            l.add(name.clone(), "how the library calls what it is given", own, ret, steps);
            Ok(Some(name))
        })
    }

    fn bare(&self, mut e: Id) -> Id {
        while matches!(self.p.node(e).kind.as_str(), "ImplicitCastExpr" | "ParenExpr") {
            e = self.p.node(e).inner[0];
        }
        e
    }

    /// `*first == value`, as clang has it in the function: of numbers that are the same, or by an operator of a class.
    fn equal_in(&mut self, decl: Id) -> Result<String> {
        let start = *self.p.defined.get(&*self.p.node(decl).mangled).context("a function that compares")?;
        let found = self.found_from(start, |l, f| {
            let (mut left, mut found) = (vec![f], None);
            while let Some(at) = left.pop() {
                let n = l.p.node(at);
                let args: &[Id] = match n.kind.as_str() {
                    "BinaryOperator" if n.say("opcode") == Some("==") => &n.inner[..],
                    "CXXOperatorCallExpr"
                        if l.p
                            .referred(l.p.node(l.bare(n.inner[0])), "referencedDecl")
                            .is_some_and(|d| l.p.node(d).name == "operator==") =>
                    {
                        &n.inner[1..]
                    }
                    _ => &[],
                };
                if args.len() == 2 {
                    let value = l.element_in(args[1]).ok().and_then(|e| l.parameter_in(e));
                    if value
                        .is_some_and(|v| ["__value", "__value_", "__v"].contains(&l.p.node(v).name.as_str()))
                        && l.element_in(args[0]).is_ok()
                    {
                        found = Some((at, args.to_vec()));
                        break;
                    }
                }
                left.extend(n.inner.iter().rev());
            }
            let Some((e, args)) = found else { return Ok(None) };
            let replaced =
                [(l.element_in(args[0])?, "a".to_string()), (l.element_in(args[1])?, "b".to_string())];
            let name = l.free_name("Std.equal");
            let mut b = Body::of(l, f);
            b.replaced = replaced.into_iter().collect();
            let v = b.whole_value(e)?;
            b.emit(Step::Return(v));
            let steps = b.take();
            l.add(
                name.clone(),
                "how the library compares an element with a value",
                vec![("a".to_string(), "Ptr"), ("b".to_string(), "Ptr")],
                "Bool",
                steps,
            );
            Ok(Some(name))
        });
        if found.is_ok() {
            return found;
        }
        // The library looks for a byte with `memchr`.
        match self.argument_of(decl, "Tp")? {
            Ty::Whole(t) => Ok(format!("(fun a b => do return (← load {t} a) == (← load {t} b))")),
            _ => found,
        }
    }

    /// The type of what an iterator that a function gets leads to, or of the elements of the container that it gets.
    fn value_of(&mut self, decl: Id) -> Result<Ty> {
        let names = [
            "InputIterator",
            "InputIterator1",
            "ForwardIterator",
            "RandomAccessIterator",
            "InputIter",
            "Iter",
        ];
        if let Some(text) = names.iter().find_map(|n| self.text_of_argument(decl, n)) {
            return Ok(self.steps_by(&text, decl)?.1);
        }
        let c = match self.range_class(decl) {
            Ok(c) => c,
            Err(_) => self.class_of_first(decl)?,
        };
        let text = super::program::arguments(&self.p, self.p.node(c))
            .first()
            .cloned()
            .context("the elements of a container")?;
        self.p.ty_from(&text, c)
    }

    /// The class of the container that a function gets as a whole.
    fn range_class(&mut self, decl: Id) -> Result<Id> {
        let text = ["Range", "Rp"].iter().find_map(|n| self.text_of_argument(decl, n)).context("a range")?;
        match self.p.ty_from(&self.without_reference(&text), decl)? {
            Ty::Class(c) => Ok(c),
            other => bail!("a range of {other:?}"),
        }
    }

    /// The class of the first parameter of a function, without what makes it a reference.
    fn first_class(&mut self, decl: Id) -> Result<Ty> {
        let first = self
            .p
            .node(decl)
            .inner
            .iter()
            .copied()
            .find(|c| self.p.node(*c).kind == "ParmVarDecl")
            .context("a parameter")?;
        let text = self.p.node(first).whole_type();
        self.p.ty_from(text.trim_end_matches(['&', ' ']).trim_start_matches("const "), first)
    }

    /// The type of the object that a function makes: `T` of `make_unique<T>`.
    fn made_type(&mut self, decl: Id) -> Result<Ty> {
        let ty = self.argument_of(decl, "Tp")?;
        Ok(ty)
    }

    /// What two smart pointers lead to: the one that is made, and the one that it is made from.
    fn both_kinds(&mut self, decl: Id) -> Result<(Ty, Ty)> {
        let own = match self.p.parent_class(decl) {
            Ok(c) => {
                let text = super::program::arguments(&self.p, self.p.node(c))
                    .first()
                    .cloned()
                    .context("what a pointer leads to")?;
                self.p.ty_from(text.trim_start_matches("const ").trim_end_matches("[]"), c)?
            }
            Err(_) => self.argument_of(decl, "Tp")?,
        };
        let first = self.p.node(decl).inner.iter().copied().find(|c| self.p.node(*c).kind == "ParmVarDecl");
        let is_maker = self.p.parent_class(decl).is_err();
        let Some(first) = first.filter(|_| !is_maker) else { return Ok((own.clone(), own)) };
        let text = self
            .p
            .node(first)
            .whole_type()
            .trim_end_matches(['&', ' '])
            .trim_start_matches("const ")
            .to_string();
        let other = match self.p.ty_from(&text, first)? {
            Ty::Pointer => self.p.ty_from(led_to(&text).trim_start_matches("const "), first)?,
            Ty::Class(c) => {
                let text = super::program::arguments(&self.p, self.p.node(c))
                    .first()
                    .cloned()
                    .context("what a pointer leads to")?;
                self.p.ty_from(text.trim_start_matches("const ").trim_end_matches("[]"), c)?
            }
            other => bail!("a pointer from {other:?}"),
        };
        Ok((own, other))
    }

    /// How many bytes a class is behind the beginning of one that has it as a base.
    fn up_between(&mut self, from: &Ty, to: &Ty) -> Result<usize> {
        // Nothing has to be known of a class to have a pointer to it.
        if from == to {
            return Ok(0);
        }
        let (Ty::Class(a), Ty::Class(b)) = (from, to) else { return Ok(0) };
        let way = self
            .p
            .path_to(*a, *b)?
            .with_context(|| format!("`{}` as `{}`", self.p.node(*a).name, self.p.node(*b).name))?;
        self.distance_of(*a, &way)
    }

    fn up_of(&mut self, decl: Id) -> Result<usize> {
        // `shared_ptr(const shared_ptr &)`: a constructor that is no template takes only its own class.
        if template_of(&self.p, decl).is_none()
            && let Ok(c) = self.p.parent_class(decl)
        {
            let name = self.p.node(c).name.to_string();
            let first =
                self.p.node(decl).inner.iter().copied().find(|c| self.p.node(*c).kind == "ParmVarDecl");
            if first.is_some_and(|f| {
                self.p
                    .node(f)
                    .whole_type()
                    .trim_start_matches("const ")
                    .trim_start_matches("std::")
                    .starts_with(&format!("{name}<"))
            }) {
                return Ok(0);
            }
        }
        // `unique_ptr(unique_ptr &&)`: both are of one kind, by the words already.
        let own_text = self
            .p
            .parent_class(decl)
            .ok()
            .and_then(|c| super::program::arguments(&self.p, self.p.node(c)).first().cloned());
        let first = self.p.node(decl).inner.iter().copied().find(|c| self.p.node(*c).kind == "ParmVarDecl");
        if let (Some(own), Some(first)) = (own_text, first) {
            let text = self.p.node(first).whole_type();
            let class =
                self.p.parent_class(decl).map(|c| self.p.node(c).name.to_string()).unwrap_or_default();
            let bare = text.trim_end_matches(['&', ' ']).trim_start_matches("const ");
            if bare == class
                || text.contains(&format!("{class}<{own}>"))
                || text.contains(&format!("{class}<{own},"))
            {
                return Ok(0);
            }
        }
        let (own, other) = self.both_kinds(decl)?;
        self.up_between(&other, &own)
    }

    /// Where the `weak_this` of an object is that can say who shares it, and where the class is that it leads to ([util.smartptr.enab]).
    fn enabled_by(&mut self, decl: Id) -> Result<String> {
        let (_, of) = self.both_kinds(decl)?;
        let Ty::Class(c) = of else { return Ok("none".to_string()) };
        let mut left = vec![(c, vec![])];
        while let Some((at, way)) = left.pop() {
            if self.p.node(at).name == "enable_shared_from_this" {
                let text = super::program::arguments(&self.p, self.p.node(at))
                    .first()
                    .cloned()
                    .context("whom `weak_this` leads to")?;
                let to = self.p.ty_from(&text, at)?;
                return Ok(format!(
                    "(some ({}, {}))",
                    self.distance_of(c, &way)?,
                    self.up_between(&of, &to)?
                ));
            }
            for (i, part) in self.p.class(at)?.parts.iter().enumerate() {
                if let super::program::Part::Base(b) = part {
                    left.push((*b, [&way[..], &[i]].concat()));
                }
            }
        }
        Ok("none".to_string())
    }

    /// The address of the function that ends an object which is shared: its own destructor, or the deleter of the `unique_ptr` that it had.
    fn end_code(&mut self, decl: Id) -> Result<String> {
        let (_, of) = self.both_kinds(decl)?;
        let is_made_here = self.p.parent_class(decl).is_err();
        let from = match self.first_class(decl) {
            Ok(Ty::Class(c)) if !is_made_here && self.p.node(c).name == "unique_ptr" => Some(c),
            _ => None,
        };
        let key = format!("{of:?} {is_made_here} {from:?}");
        let name = match self.end_functions.get(&key) {
            Some(name) => name.clone(),
            None => {
                let name = self.free_name("Std.ended");
                self.end_functions.insert(key, name.clone());
                let mut b = Body::of(self, decl);
                let (steps, what) = match from {
                    Some(c) => {
                        let text = super::program::arguments(&self.p, self.p.node(c))
                            .get(1)
                            .cloned()
                            .context("a deleter")?;
                        let ty = self.p.ty_from(&text, c)?;
                        ensure!(
                            matches!(ty, Ty::Class(d) if self.p.node(d).is("isEmpty")),
                            "a deleter with something in it"
                        );
                        let call = self.callable(&ty, 1, true)?;
                        (vec![Step::Do(format!("{call} Ptr.null p"))], text)
                    }
                    None if is_made_here => {
                        b.ended(&of, "p")?;
                        b.act("free p".to_string());
                        (b.take(), format!("{of:?}"))
                    }
                    None => {
                        b.deleted(&of, "p")?;
                        (b.take(), format!("{of:?}"))
                    }
                };
                let what = match of {
                    Ty::Class(c) => self.p.name_of_class(c),
                    _ => what,
                };
                self.add(
                    name.clone(),
                    &format!("the end of a shared {what}"),
                    vec![("p".to_string(), "Ptr")],
                    "Unit",
                    steps,
                );
                name
            }
        };
        Ok(self.code_of(&name, vec!["Ptr"], "Unit"))
    }

    /// The one expression that a function gives, for one of which the draft says that it is a call of another one.
    fn returned_call(
        &mut self,
        decl: Id,
        params: &[(String, &'static str)],
        ret: &'static str,
    ) -> Result<String> {
        let start = *self.p.defined.get(&*self.p.node(decl).mangled).context("a function with a body")?;
        let block = self
            .p
            .node(start)
            .inner
            .iter()
            .copied()
            .find(|c| self.p.node(*c).kind == "CompoundStmt")
            .context("a body")?;
        ensure!(
            self.p.node(block).inner.len() == 1,
            "more than one expression in `{}`",
            self.p.node(decl).name
        );
        let mut b = Body::of(self, start);
        let (own, _) = b.function(start)?;
        let steps = b.take();
        let name = self.free_name("Std.called");
        let of = self.p.qualified.get(&decl).cloned().unwrap_or_default();
        self.add(name.clone(), &format!("what `{of}` calls"), own, ret, steps);
        Ok(format!("({name}{})", params.iter().map(|p| format!(" {}", p.0)).collect::<String>()))
    }

    /// `second = std::forward<M>(obj)`, at a place: the assignment that stands in the function.
    fn assigner(&mut self, decl: Id, params: &[(String, &'static str)]) -> Result<String> {
        let mut start =
            *self.p.defined.get(&*self.p.node(decl).mangled).context("a function that assigns")?;
        let (mut left, mut found, mut deeper) = (vec![start], None, None::<Id>);
        while let Some(at) = left.pop() {
            let n = self.p.node(at);
            let is_assignment =
                n.kind == "BinaryOperator" && n.say("opcode") == Some("=") || n.kind == "CXXOperatorCallExpr";
            let k = n.inner.len().wrapping_sub(2);
            // The value of an optional is behind a function of the library.
            let is_value = |l: &Id| {
                let l = self.p.node(*l);
                ["second", "__value"].contains(&l.name.as_str())
                    || l.kind == "CXXMemberCallExpr"
                        && l.inner.first().is_some_and(|m| self.p.node(*m).name == "__get")
                    || l.kind == "DeclRefExpr"
                        && self
                            .p
                            .referred(l, "referencedDecl")
                            .is_some_and(|d| self.p.node(d).name == "__obj")
            };
            if is_assignment && n.inner.get(k).is_some_and(is_value) {
                found = Some((at, start));
                break;
            }
            left.extend(&n.inner);
            // The assignment to a variant stands in a function that this one calls.
            if left.is_empty() && deeper.is_none() {
                let next = self
                    .found_from(start, |l, f| Ok((l.p.node(f).name == "__assign_alt").then(|| f.to_string())))
                    .ok();
                deeper = next.and_then(|f| f.parse().ok());
                if let Some(f) = deeper {
                    start = f;
                    left.push(f);
                }
            }
        }
        let (e, start) = found.with_context(|| format!("the assignment in `{}`", self.p.node(decl).name))?;
        let mut b = Body::of(self, start);
        let mut own = vec![("p".to_string(), "Ptr")];
        own.extend(b.parameters_but(start, "__alt<")?);
        b.whole(|b| b.assigned_at("p", e))?;
        let steps = b.take();
        let name = self.free_name("Std.assigned");
        self.add(name.clone(), "`second` of a pair, from the arguments", own, "Unit", steps);
        let args: String =
            params.iter().filter(|p| p.0 != "this" && p.0 != "result").map(|p| format!(" {}", p.0)).collect();
        Ok(format!("(fun p => {name} p{args})"))
    }

    /// A type as what a container is told of its elements.
    fn element(&mut self, ty: &Ty) -> Result<String> {
        let Ty::Class(c) = *ty else {
            ensure!(ty.is_scalar(), "elements that are {ty:?}");
            return Ok(format!("(Std.Element.plain {} {:?})", self.layout(ty)?.0, ty.lean()));
        };
        if let Some(name) = self.elements.get(&c) {
            return Ok(name.clone());
        }
        let size = self.blank(ty)?;
        let name = self.free_name(&size.replacen("size_of_", "element_", 1));
        self.elements.insert(c, name.clone());
        let n = self.p.node(c);
        let is_plain = n.is("copyCtor.trivial") && n.is("copyAssign.trivial") && n.is("dtor.trivial");
        let mut fields = vec![super::body::paren(&size), is_plain.to_string()];
        for (what, params) in
            [("fresh", 1), ("copy", 2), ("move", 2), ("assign", 2), ("moveAssign", 2), ("finish", 1)]
        {
            let mut b = Body::of(self, c);
            let done = match what {
                "fresh" => b.made_fresh(c, "p"),
                "finish" => b.ended_whole(ty, "p"),
                _ => b.made_from(c, "p", "q", what),
            };
            let steps = b.take();
            let names: &[&str] = if params == 1 { &["p"] } else { &["p", "q"] };
            fields.push(match done {
                Err(why) => format!(
                    "(fun {} => Std.noSuch {:?})",
                    ["_", "_ _"][params - 1],
                    ascii(&format!("{why:#}"))
                ),
                Ok(()) => match &steps[..] {
                    [] => format!("(fun {} => pure ())", ["_", "_ _"][params - 1]),
                    [Step::Do(text)] => format!("(fun {} => {text})", names.join(" ")),
                    _ => {
                        let own = format!("{name}.{what}");
                        let params = names.iter().map(|x| (x.to_string(), "Ptr")).collect();
                        self.add(own.clone(), &self.p.name_of_class(c), params, "Unit", steps);
                        format!("({own})")
                    }
                },
            });
        }
        let of = self.p.name_of_class(c);
        self.done.push(Function {
            name: name.clone(),
            of,
            place: "as an element".to_string(),
            params: vec![],
            ret: "= Std.Element".to_string(),
            steps: vec![Step::Do(format!("Std.Element.mk {}", fields.join(" ")))],
        });
        Ok(name)
    }

    /// What is called with an object of a type and so many arguments: `operator()` of a class, or a pointer to a function. A deleter is told its object, too, and gets a pointer;
    /// the others get the places of elements, and have nothing in them.
    fn callable(&mut self, ty: &Ty, count: usize, is_deleter: bool) -> Result<String> {
        self.callable_for(ty, count, is_deleter, None)
    }

    fn callable_for(&mut self, ty: &Ty, count: usize, is_deleter: bool, _of: Option<&Ty>) -> Result<String> {
        let names: Vec<String> = (0..count).map(|i| format!("a{i}")).collect();
        let c = match ty {
            Ty::Class(c) => *c,
            Ty::Pointer if !is_deleter => bail!("a pointer to a function that nobody keeps"),
            Ty::Pointer => {
                let name = self.through(vec!["Ptr"; count], "Unit");
                return Ok(format!(
                    "(fun f {} => do {name} (← load Ptr f) {})",
                    names.join(" "),
                    names.join(" ")
                ));
            }
            _ => bail!("a call of {ty:?}"),
        };
        // `hash<T>` is the library's own: the type says which one it is.
        let whole = self.p.qualified.get(&c).cloned().unwrap_or_default();
        if whole.starts_with("std::") && last_word(&whole) == "less" {
            let text = super::program::arguments(&self.p, self.p.node(c))
                .first()
                .cloned()
                .context("the type of a key")?;
            let of = self.p.ty_from(&text, c)?;
            return self.less(&of, c);
        }
        if whole.starts_with("std::") && last_word(&whole) == "hash" {
            let text = super::program::arguments(&self.p, self.p.node(c))
                .first()
                .cloned()
                .context("the type of a key")?;
            let of = match self.p.ty_from(&text, c)? {
                Ty::Whole(t) => format!("Std.Hash.whole {t}"),
                Ty::Pointer => "Std.Hash.pointer".to_string(),
                Ty::Class(k) => match last_word(&self.p.qualified.get(&k).cloned().unwrap_or_default()) {
                    "basic_string" => format!("Std.Hash.text {}", self.unit_of(k)?),
                    "basic_string_view" => format!("Std.Hash.view {}", self.unit_of(k)?),
                    "unique_ptr" => "Std.Hash.pointer".to_string(),
                    other => bail!("the hash of `{other}`"),
                },
                other => bail!("the hash of {other:?}"),
            };
            return Ok(format!("({of})"));
        }
        let mut all: Vec<Id> = Vec::new();
        for m in &self.p.node(c).inner {
            let n = self.p.node(*m);
            if n.name == "operator()" {
                if n.kind == "FunctionTemplateDecl" {
                    all.extend(n.inner.iter().filter(|i| is_function(self.p.node(**i))))
                } else {
                    all.push(*m)
                }
            }
        }
        // `default_delete<T>` of a class that is only declared here: nobody ends one in this file.
        if all.iter().all(|m| self.p.node(*m).mangled.is_empty()) && last_word(&whole) == "default_delete" {
            return Ok(format!(
                "(fun _ {} => Std.noSuch \"the end of an object whose class is only declared\")",
                vec!["_"; count].join(" ")
            ));
        }
        // One that is defined in another file comes from outside.
        let f = all.iter().copied().find(|m| self.p.defined.contains_key(&*self.p.node(*m).mangled));
        let f = f.or_else(|| all.iter().copied().find(|m| !self.p.node(*m).mangled.is_empty()));
        let f = f.with_context(|| format!("`operator()` of `{}`", self.p.name_of_class(c)))?;
        let name = self.outside(f).or_else(|| self.function(f).map(|g| g.0)).context("a function to call")?;
        let is_member = super::lower::has_this(&self.p, self.p.node(f));
        let this = if !is_member {
            ""
        } else if is_deleter {
            " f"
        } else {
            " Ptr.null"
        };
        let params: Vec<Id> =
            self.p.node(f).inner.iter().copied().filter(|c| self.p.node(*c).kind == "ParmVarDecl").collect();
        let mut args = String::new();
        for (p, x) in params.iter().zip(&names) {
            let ty = self.p.ty_of(*p)?;
            let is_place = is_deleter
                || ty.is_object()
                || super::program::is_reference_text(self.p.node(*p).whole_type());
            args += &if is_place { format!(" {x}") } else { format!(" (← load {} {x})", ty.lean()) };
        }
        let object = if !is_deleter {
            ""
        } else if is_member {
            "f "
        } else {
            "_ "
        };
        Ok(format!("(fun {object}{} => do {name}{this}{args})", names.join(" ")))
    }

    /// `a < b` of two places of a type ([alg.sorting]): the operator that is there, or that of the library for one of its own classes.
    fn less(&mut self, ty: &Ty, _from: Id) -> Result<String> {
        Ok(match ty {
            Ty::Whole(t) => {
                format!("(fun a b => do return decide (toInt (← load {t} a) < toInt (← load {t} b)))")
            }
            Ty::Double => "(fun a b => do return Double.lt (← load Double a) (← load Double b))".to_string(),
            Ty::Pointer => "(fun a b => do return before (← load Ptr a) (← load Ptr b))".to_string(),
            Ty::Class(c) => {
                let whole = self.p.qualified.get(c).cloned().unwrap_or_default();
                match last_word(&whole) {
                    "basic_string" => format!("(Std.StringOf.less {})", self.unit_of(*c)?),
                    // [pairs.spec]: by the first part, and by the second one where neither first one is smaller.
                    "pair" => {
                        let at = self.offset_in(*c, &["second"])?;
                        let (first, second) =
                            (self.named_in(*c, "first_type")?, self.named_in(*c, "second_type")?);
                        let (first, second) = (self.less(&first, _from)?, self.less(&second, _from)?);
                        format!(
                            "(fun a b => do if ← {first} a b then return true else if ← {first} b a then return false else {second} (a +ₚ {at}) (b +ₚ {at}))"
                        )
                    }
                    other => bail!("`<` of `{other}`"),
                }
            }
            other => bail!("`<` of {other:?}"),
        })
    }

    /// How many bytes a character of a string or a view has.
    fn unit_of(&mut self, class: Id) -> Result<usize> {
        let text =
            super::program::arguments(&self.p, self.p.node(class)).first().cloned().context("a character")?;
        let ty = self.p.ty_from(&text, class)?;
        Ok(self.layout(&ty)?.0)
    }

    /// `T(args…)` at a place: which constructor is meant clang has found out where the library makes the object, in `construct_at` ([specialized.construct]) or as a part of another one.
    fn maker(&mut self, decl: Id, params: &[(String, &'static str)]) -> Result<String> {
        let start =
            *self.p.defined.get(&*self.p.node(decl).mangled).context("a function that makes an object")?;
        let given = |p: &Program, f: Id| -> Vec<String> {
            let all = p.node(f).inner.iter().map(|c| p.node(*c)).filter(|c| c.kind == "ParmVarDecl");
            all.filter(|c| !c.whole_type().contains("in_place_t"))
                .map(|c| c.whole_type().to_string())
                .collect()
        };
        let wanted = given(&self.p, start);
        let args: Vec<String> =
            params.iter().map(|p| p.0.clone()).filter(|x| x != "this" && x != "result").collect();
        // `new T(std::forward<Args>(args)...)`
        let mut left = vec![start];
        while let Some(at) = left.pop() {
            let n = self.p.node(at);
            if n.kind == "CXXNewExpr" && !n.is("isArray") {
                let ty = self.made_type(decl)?;
                let Some(e) = n.inner.first().copied() else { return Ok("(fun _ => pure ())".to_string()) };
                return self.made_by(start, &ty, e, &args);
            }
            left.extend(&n.inner);
        }
        self.found_from(start, |l, f| {
            let n = l.p.node(f);
            let own = given(&l.p, f);
            if n.name.ends_with("construct_at") && own.get(1..) == Some(&wanted[..]) {
                let name = l.function(f).context("`construct_at`")?.0;
                let args: String = args.iter().map(|a| format!(" {a}")).collect();
                return Ok(Some(format!("(fun p => discard ({name} p{args}))")));
            }
            // `__val_(std::forward<Args>(args)...)`
            let init = n.inner.iter().copied().find(|c| {
                let i = l.p.node(*c);
                i.kind == "CXXCtorInitializer"
                    && l.p
                        .referred(i, "anyInit")
                        .is_some_and(|d| ["__val_", "__value"].contains(&l.p.node(d).name.as_str()))
            });
            match init {
                Some(init) if own == wanted => l.made_part(f, init, &args).map(Some),
                _ => Ok(None),
            }
        })
        .or_else(|why| self.maker_of_pair(start, &wanted, &args).with_context(|| format!("{why:#}")))
    }

    /// An element of a table from a key and a value: the pair that the library makes with `construct_at`, from what a function in between gives it ([map.modifiers]).
    fn maker_of_pair(&mut self, start: Id, wanted: &[String], args: &[String]) -> Result<String> {
        ensure!(wanted.len() == 2 && args.len() == 2, "a pair from {} arguments", args.len());
        let pair = self.argument_of(start, "value_type")?;
        self.found_from(start, |l, f| {
            let n = l.p.node(f);
            let own: Vec<Id> =
                n.inner.iter().copied().filter(|c| l.p.node(*c).kind == "ParmVarDecl").collect();
            if !n.name.ends_with("construct_at") || own.len() != 3 {
                return Ok(None);
            }
            let text = l.p.node(own[0]).whole_type().to_string();
            if l.p.ty_from(text.trim_end_matches('*').trim_end(), f).ok() != Some(pair.clone()) {
                return Ok(None);
            }
            let name = l.function(f).context("`construct_at`")?.0;
            Ok(Some(format!("(fun p => discard ({name} p {}))", args.join(" "))))
        })
    }

    /// The part of an object that a constructor makes from its arguments, by itself.
    fn made_part(&mut self, f: Id, init: Id, args: &[String]) -> Result<String> {
        let n = self.p.node(init);
        let field = self.p.referred(n, "anyInit").context("a part")?;
        let ty = self.p.ty_of(field)?;
        let e = *n.inner.first().context("the value of a part")?;
        // A part that is a reference has the place of what it is made from.
        if super::program::is_reference_text(self.p.node(field).whole_type()) {
            let mut b = Body::of(self, f);
            let mut params = vec![("p".to_string(), "Ptr")];
            params.extend(b.parameters_but(f, "in_place_t")?);
            let at = b.address(e)?;
            b.act(format!("store p {}", super::body::paren(&at)));
            let steps = b.take();
            let name = self.free_name("Std.made");
            self.add(name.clone(), "a part that is a reference", params, "Unit", steps);
            return Ok(format!(
                "(fun p => {name} p{})",
                args.iter().map(|a| format!(" {a}")).collect::<String>()
            ));
        }
        self.made_by(f, &ty, e, args)
    }

    /// Whether an element of this name has steps for `T()`.
    fn begins_without_a_value(&self, element: &str) -> bool {
        let of = self.done.iter().find(|f| f.name == element);
        of.is_none_or(|f| {
            !matches!(&f.steps[..], [Step::Do(text)] if text.contains("(fun _ => Std.noSuch ") && text.contains("without a value\")"))
        })
    }

    /// The object that an expression in a function gives, at a place.
    fn made_by(&mut self, f: Id, ty: &Ty, e: Id, args: &[String]) -> Result<String> {
        let mut b = Body::of(self, f);
        let mut params = vec![("p".to_string(), "Ptr")];
        params.extend(b.parameters_but(f, "in_place_t")?);
        b.whole(|b| b.begin(ty, "p", e))?;
        let steps = b.take();
        let name = self.free_name("Std.made");
        self.add(name.clone(), "a part of an object, from its arguments", params, "Unit", steps);
        let args: String = args.iter().map(|a| format!(" {a}")).collect();
        Ok(format!("(fun p => {name} p{args})"))
    }
}

impl Body<'_, '_> {
    /// `a = b` at a place that isn't the one that stands there.
    fn assigned_at(&mut self, at: &str, e: Id) -> Result<()> {
        let n = self.node(e);
        let right = *n.inner.last().context("what is assigned")?;
        if n.kind == "BinaryOperator" {
            let v = self.value(right)?;
            self.act(format!("store {at} {}", super::body::paren(&v)));
            return Ok(());
        }
        let f = self.callee_of(e).context("an assignment")?;
        let name = self.l.outside(f).or_else(|| self.l.function(f).map(|g| g.0)).context("an assignment")?;
        // `o = T()`: an object that is made for it, and ends behind it.
        let from = if self.is_place(right) || self.ty(right)?.is_object() {
            self.address(right)?
        } else {
            self.value(right)?
        };
        self.act(format!("discard ({name} {at} {})", super::body::paren(&from)));
        Ok(())
    }

    /// `T()`, as [dcl.init] has it for a value that nobody gives.
    fn made_fresh(&mut self, c: Id, at: &str) -> Result<()> {
        let n = self.node(c);
        // The constructors without arguments of these three are templates, of which clang's tree only has those that somebody uses. Each part of a pair begins without a value ([pairs.pair], 1), a
        // `unique_ptr` has null and a deleter without a value ([unique.ptr.single.ctor], 2), and a `variant` has its first type without a value ([variant.ctor], 2).
        let whole = self.l.p.qualified.get(&c).cloned().unwrap_or_default();
        if whole == "std::unique_ptr" {
            // A deleter is a class with nothing in it, or a pointer to a function, which is null then.
            return self.zero(&Ty::Class(c), at);
        }
        if whole == "std::variant" {
            let texts = super::program::arguments(&self.l.p, self.l.p.node(c));
            let first = texts.first().context("a variant of nothing")?;
            let ty = self.l.p.ty_from(first, c)?;
            self.zero(&Ty::Class(c), at)?;
            let element = self.l.element(&ty)?;
            ensure!(self.l.begins_without_a_value(&element), "`variant` without a value");
            self.act(format!("Std.Element.fresh {element} {at}"));
            return Ok(());
        }
        if whole == "std::pair" {
            let second = self.l.offset_in(c, &["second"])?;
            let mut elements = Vec::new();
            for name in ["first_type", "second_type"] {
                let part = self.l.named_in(c, name)?;
                ensure!(!part.is_object() || matches!(part, Ty::Class(_)), "a pair with {part:?} in it");
                let element = self.l.element(&part)?;
                ensure!(self.l.begins_without_a_value(&element), "`pair` without a value");
                elements.push(element);
            }
            // `outside` and `through` come behind a name that stands by itself in its parentheses, or that is given by name.
            self.act(format!(
                "Std.Pair.empty (T1 := {}) (T2 := {}) (second := {second}) {at}",
                elements[0], elements[1]
            ));
            return Ok(());
        }
        let is_default = |b: &Self, f: &Id| {
            b.node(*f).kind == "CXXConstructorDecl"
                && b.node(*f)
                    .inner
                    .iter()
                    .all(|p| b.node(*p).kind != "ParmVarDecl" || !b.node(*p).inner.is_empty())
        };
        let f = n.inner.iter().copied().find(|f| is_default(self, f));
        let is_own = f.is_some_and(|f| {
            !self.node(f).is("isImplicit") && self.node(f).say("explicitlyDefaulted").is_none()
        });
        if !is_own {
            self.zero(&Ty::Class(c), at)?;
        }
        if n.is("defaultCtor.trivial") {
            return Ok(());
        }
        let f = f.with_context(|| format!("`{}` without a value", n.name))?;
        self.call_member_by_name(f, &[at])
    }

    /// `T(from)`, `T(std::move(from))` and the two of `operator=`.
    fn made_from(&mut self, c: Id, at: &str, from: &str, what: &str) -> Result<()> {
        let n = self.node(c);
        let (is_move, is_assignment) = (what.starts_with("move"), what.to_lowercase().ends_with("assign"));
        let kind = if is_assignment { "CXXMethodDecl" } else { "CXXConstructorDecl" };
        let find = |all: &[Id]| {
            let mut found: [Option<Id>; 2] = [None, None];
            for f in all.iter().copied().filter(|f| self.node(*f).kind == kind) {
                let m = self.node(f);
                if is_assignment && m.name != "operator=" {
                    continue;
                }
                let params: Vec<&super::json::Node> =
                    m.inner.iter().map(|p| self.node(*p)).filter(|p| p.kind == "ParmVarDecl").collect();
                let Some(first) = params.first().filter(|_| params[1..].iter().all(|p| !p.inner.is_empty()))
                else {
                    continue;
                };
                let t = first.whole_type();
                let bare = t.trim_end_matches('&').trim_end().trim_start_matches("const ");
                if t.ends_with('&') && self.l.p.ty(bare, c).is_ok_and(|t| t == Ty::Class(c)) {
                    found[usize::from(t.ends_with("&&"))] = Some(f);
                }
            }
            found
        };
        let found = find(&n.inner);
        let f = if is_move { found[1].or(found[0]) } else { found[0] };
        let trivial = match (is_move && found[1].is_some() || is_move && found[0].is_none(), is_assignment) {
            (false, false) => "copyCtor.trivial",
            (true, false) => "moveCtor.trivial",
            (false, true) => "copyAssign.trivial",
            (true, true) => "moveAssign.trivial",
        };
        let is_gone = |f: Id| {
            self.node(f).is("explicitlyDeleted") || self.node(f).say("explicitlyDefaulted") == Some("deleted")
        };
        if f.is_some_and(is_gone) {
            // `Global<T>::operator=(Global<S> &&)` is a template. What somebody fills in with the class itself stands below it, and that is the one that C++ takes for a value that may be moved, for it fits better than one that
            // is deleted and takes a constant ([over.ics.rank]).
            let templates = n.inner.iter().filter(|f| self.node(**f).kind == "FunctionTemplateDecl");
            let filled: Vec<Id> = templates.flat_map(|f| self.node(*f).inner.clone()).collect();
            let moved = find(&filled)[1].filter(|f| is_move && !is_gone(*f));
            let f = moved.with_context(|| format!("`{}` has none for `{what}`", n.name))?;
            return self.call_member_by_name(f, &[at, from]);
        }
        if n.is(trivial) {
            return self.copied(&Ty::Class(c), at, from);
        }
        let f = f.with_context(|| format!("`{}` for `{what}`", n.name))?;
        self.call_member_by_name(f, &[at, from])
    }

    fn call_member_by_name(&mut self, f: Id, args: &[&str]) -> Result<()> {
        let is_there = self.l.p.defined.contains_key(&*self.node(f).mangled);
        let of = self
            .l
            .outside(f)
            .or_else(|| self.l.by_hand(f).map(|g| g.0))
            .or_else(|| self.l.function(f).map(|g| g.0));
        let name = of.with_context(|| {
            format!("`{}`, which nobody uses", self.l.p.qualified.get(&f).cloned().unwrap_or_default())
        })?;
        let _ = is_there;
        let (params, ret) = super::lower::signature(self.l, f);
        let mut args: Vec<String> = args.iter().map(|a| a.to_string()).collect();
        // The others have a value where they are declared.
        let own: Vec<Id> =
            self.node(f).inner.iter().copied().filter(|p| self.node(*p).kind == "ParmVarDecl").collect();
        for p in own.iter().skip(own.len() + args.len() - params.len().min(own.len() + args.len())) {
            let e = *self.node(*p).inner.last().context("a value where a parameter is declared")?;
            let v = self.whole(|b| if b.is_place(e) { b.address(e) } else { b.value(e) })?;
            args.push(super::body::paren(&v));
        }
        ensure!(params.len() == args.len(), "a call of `{name}` with {} arguments", args.len());
        let call = format!("{name} {}", args.join(" "));
        self.act(if ret == "Unit" { call } else { format!("discard ({call})") });
        Ok(())
    }

    fn ended_whole(&mut self, ty: &Ty, at: &str) -> Result<()> {
        self.ended(ty, at)
    }
}
