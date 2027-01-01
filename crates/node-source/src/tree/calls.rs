//! A whole library as Lean, and what it takes to call each of its functions twice: in Lean, and in the library that a compiler makes. The table says for
//! both the parameters of each function, the parts of each structure, and which functions others may give to the library.

use std::collections::{BTreeMap, HashMap};
use std::fmt::Write;

use anyhow::{Context, Result, bail};

use super::json::{Id, Tree};
use super::lower::{Global, Lowering, has_this, returned};
use super::program::{Part, Program, Ty};
use super::{Lowered, Source, lean};
use crate::config::Library;

/// The functions that others give have numbers from here on, behind those of the library.
const OTHERS: usize = 1_000_000;

/// The numbers and texts that a library compares with, for whoever makes up its input.
fn words_of(tree: &Tree, folder: &str, p: &Program) -> (Vec<i128>, Vec<Vec<u8>>) {
    let (mut numbers, mut texts) = (std::collections::BTreeSet::new(), std::collections::BTreeSet::new());
    for n in &tree.nodes {
        if !p.place(n).starts_with(folder) {
            continue;
        }
        match n.kind.as_str() {
            "IntegerLiteral" | "CharacterLiteral" | "ConstantExpr" => {
                numbers.extend(n.say("value").and_then(|v| v.parse::<i128>().ok()));
            }
            "StringLiteral" => {
                if let Some((all, 1)) = n.say("value").and_then(|v| super::expr::units(v).ok())
                    && (2..=64).contains(&(all.len() - 1))
                {
                    texts.insert(all[..all.len() - 1].to_vec());
                }
            }
            _ => {}
        }
    }
    (numbers.into_iter().collect(), texts.into_iter().collect())
}

/// The type of a function without the spaces and the words that make no difference: `int(void*,size_t)`.
fn plain_type(text: &str) -> String {
    text.replace("(*)", "").replace("const ", "").replace(' ', "")
}

struct Table<'l, 't> {
    l: &'l mut Lowering<'t>,
    classes: Vec<Id>,
    class_of: HashMap<Id, usize>,
    /// The types of functions that others can give: the text of C.
    functions: Vec<String>,
}

impl Table<'_, '_> {
    /// A type as the table has it: `UInt8`, `s3` for a structure, `p:s3` for a pointer to one, `f2` for a function, `a4:UInt8` for an array.
    fn kind(&mut self, text: &str, from: Id, depth: usize) -> Result<String> {
        let text = text.trim().trim_start_matches("const ").trim_start_matches("volatile ").trim();
        let text = text.trim_end_matches("restrict").trim_end().trim_end_matches("const").trim_end();
        let ty = self.l.p.ty(text, from)?;
        Ok(match ty {
            Ty::Void => "void".to_string(),
            Ty::Whole(n) => n.to_string(),
            Ty::Single => "Single".to_string(),
            Ty::Double => "Double".to_string(),
            Ty::Member | Ty::Wide => bail!("the type `{text}` of a call"),
            Ty::Class(c) => {
                let next = self.classes.len();
                let i = *self.class_of.entry(c).or_insert(next);
                if i == next {
                    self.classes.push(c);
                }
                format!("s{i}")
            }
            Ty::Array(of, n) => {
                let open = text.find('[').context("an array")?;
                let close = open + text[open..].find(']').context("an array")?;
                let _ = of;
                let inner = self.kind(&format!("{}{}", &text[..open], &text[close + 1..]), from, depth)?;
                format!("a{n}:{inner}")
            }
            Ty::Pointer => {
                if text.contains("(*") {
                    let i = self.functions.iter().position(|f| f == text).unwrap_or_else(|| {
                        self.functions.push(text.to_string());
                        self.functions.len() - 1
                    });
                    return Ok(format!("f{i}"));
                }
                match text.strip_suffix('*') {
                    Some(of) if depth < 3 => {
                        format!("p:{}", self.kind(of, from, depth + 1).unwrap_or_else(|_| "void".to_string()))
                    }
                    _ => "p:void".to_string(),
                }
            }
        })
    }
}

/// `int (*)(char *, void *)`: what it gives, and its parameters.
fn parts_of(function: &str) -> Option<(String, Vec<String>)> {
    let (ret, rest) = function.split_once("(*")?;
    let params = rest.split_once(")(")?.1.strip_suffix(')')?;
    let (mut depth, mut out, mut one) = (0, Vec::new(), String::new());
    for c in params.chars() {
        match c {
            '(' => depth += 1,
            ')' => depth -= 1,
            ',' if depth == 0 => {
                out.push(std::mem::take(&mut one).trim().to_string());
                continue;
            }
            _ => {}
        }
        one.push(c);
    }
    if !one.trim().is_empty() && one.trim() != "void" {
        out.push(one.trim().to_string());
    }
    (!out.iter().any(|p| p == "...")).then(|| (ret.trim().to_string(), out))
}

/// What the comparison of a library with its C needs: a call of each of its functions as Lean and as C.
pub struct Calls {
    /// The module with the calls, below `Node.Gen`, and what it is.
    pub lean: (String, String),
    /// For each source file one that includes it, with a function for each of its own that takes eight bytes for every argument.
    pub wrappers: BTreeMap<String, String>,
    /// The list of all of them.
    pub list: String,
    /// What both sides know about the functions, their types and the variables.
    pub table: String,
}

pub fn calls(lowered: &mut Lowered, source: &Source, library: &Library) -> Result<Calls> {
    let Lowered { l, ids, names, begun } = lowered;
    let folder = format!("{}/", library.folder);
    let tree = &source.tree;
    let pointed = l.pointed.clone();
    let globals = l.globals.clone();
    let mut t = Table { l: &mut *l, classes: vec![], class_of: HashMap::new(), functions: vec![] };
    let mut table = String::new();
    // The functions, with the file that has each.
    let mut lean_calls = String::new();
    // Every source file of the library is there, one that has only tables, too.
    let mut wrappers: BTreeMap<String, String> =
        source.files.iter().map(|f| (f.clone(), String::new())).collect();
    let mut count = 0;
    let mut number: HashMap<Id, usize> = HashMap::new();
    for (id, name) in ids.iter().zip(names.iter()) {
        let n = t.l.p.node(*id);
        let place = t.l.p.place(n);
        let file = place.rsplit_once(':').map_or(String::new(), |(f, _)| f.to_string());
        let params: Vec<Id> =
            n.inner.iter().copied().filter(|c| t.l.p.node(*c).kind == "ParmVarDecl").collect();
        let ret = returned(&t.l.p, n, *id).map(|r| r.0);
        let ret_text = n.whole_type().split_once('(').map_or("void", |(r, _)| r).trim().to_string();
        let kinds: Result<Vec<String>> =
            params.iter().map(|p| t.kind(t.l.p.node(*p).whole_type(), *p, 0)).collect();
        let gives =
            if ret_text.contains("(*") || ret.is_err() { None } else { t.kind(&ret_text, *id, 0).ok() };
        let i = count;
        count += 1;
        number.insert(*id, i);
        // A function of a header is asked through the first file that has it.
        let own = if file.ends_with(".h") {
            source.file_of(n.at).unwrap_or_default().to_string()
        } else {
            file.clone()
        };
        let c = wrappers.entry(own).or_default();
        writeln!(c, "void *const address_{i} = (void *){};", n.name)?;
        let (Ok(kinds), Some(gives)) = (kinds, gives) else {
            writeln!(table, "function {i} {place} {} -", n.name)?;
            writeln!(c, "void call_{i}(const unsigned long *a, unsigned long *r) {{ (void)a; (void)r; }}")?;
            writeln!(lean_calls, "def call{i} (_ : Array Arg) : M Arg := missing \"a call\"")?;
            continue;
        };
        if n.ty.contains("...)") || has_this(&t.l.p, n) {
            writeln!(table, "function {i} {place} {} -", n.name)?;
            writeln!(c, "void call_{i}(const unsigned long *a, unsigned long *r) {{ (void)a; (void)r; }}")?;
            writeln!(lean_calls, "def call{i} (_ : Array Arg) : M Arg := missing \"a call\"")?;
            continue;
        }
        writeln!(table, "function {i} {place} {} {gives} {}", n.name, kinds.join(" "))?;
        // In C: every argument in 8 bytes; a structure by its place.
        let mut args = Vec::new();
        let is_class = matches!(ret, Ok(Ty::Class(_)));
        for (k, (p, kind)) in params.iter().zip(&kinds).enumerate() {
            let k = k + usize::from(is_class);
            let text = t.l.p.node(*p).whole_type().trim_start_matches("const ").to_string();
            args.push(match kind.as_str() {
                "Double" => format!("*(const double *)&a[{k}]"),
                "Single" => format!("*(const float *)&a[{k}]"),
                s if s.starts_with('s') => format!("*({text} *)a[{k}]"),
                _ => format!("({text})a[{k}]"),
            });
        }
        let call = format!("{}({})", n.name, args.join(", "));
        let body = match gives.as_str() {
            "void" => format!("{call}; r[0] = 0;"),
            "Double" => format!("double x = {call}; r[0] = 0; __builtin_memcpy(r, &x, 8);"),
            "Single" => format!("float x = {call}; r[0] = 0; __builtin_memcpy(r, &x, 4);"),
            _ if is_class => format!("*({ret_text} *)a[0] = {call}; r[0] = 0;"),
            _ => format!("r[0] = (unsigned long)({call});"),
        };
        writeln!(c, "void call_{i}(const unsigned long *a, unsigned long *r) {{ {body} }}")?;
        // An object that is given itself, and not its place, is a copy.
        let mut args = if is_class { " (get a 0)".to_string() } else { String::new() };
        for (k, kind) in kinds.iter().enumerate() {
            let at = k + usize::from(is_class);
            match kind.strip_prefix('s').and_then(|s| s.parse::<usize>().ok()) {
                Some(of) => {
                    let blank = t.l.blank(&Ty::Class(t.classes[of]))?;
                    write!(args, " (← copied {blank} (get a {at}))")?
                }
                None => write!(args, " (get a {at})")?,
            }
        }
        // The place for a structure that is given back is a new one.
        let first = match ret {
            Ok(ty @ Ty::Class(_)) => format!("do blankOut {} (get a 0); ", t.l.blank(&ty)?),
            _ => String::new(),
        };
        writeln!(
            lean_calls,
            "def call{i} (a : Array Arg) : M Arg := {first}return put (← {name}«outside»{args})"
        )?;
    }
    // The functions that others give, and the structures with those in them; each can bring more of the others.
    let mut given_kinds: Vec<Option<Vec<String>>> = Vec::new();
    let mut k = 0;
    while k < t.classes.len() || given_kinds.len() < t.functions.len() {
        if k == t.classes.len() {
            let f = t.functions[given_kinds.len()].clone();
            let one = parts_of(&f).and_then(|(ret, params)| {
                std::iter::once(ret).chain(params).map(|p| t.kind(&p, ids[0], 0).ok()).collect()
            });
            given_kinds.push(one);
            continue;
        }
        let id = t.classes[k];
        let class = t.l.p.class(id)?;
        let blank = t.l.blank(&Ty::Class(id))?;
        match (t.l.layout(&Ty::Class(id)), t.l.offsets(id)) {
            (Ok((size, _)), Ok(starts)) => {
                write!(
                    table,
                    "structure {k} {size} {blank} {}",
                    if class.is_union { "union" } else { "parts" }
                )?;
                for (i, part) in class.parts.iter().enumerate() {
                    let Part::Field(f, _) = part else { continue };
                    if class.bits.contains_key(f) {
                        continue;
                    }
                    let Some(at) = starts.get(i).copied().flatten() else { continue };
                    let text = t.l.p.node(*f).whole_type().to_string();
                    if let Ok(kind) = t.kind(&text, *f, 0) {
                        write!(table, " {i}@{at}={kind}")?;
                    }
                }
                writeln!(table)?;
            }
            _ => writeln!(table, "structure {k} 0 {blank} unknown")?,
        }
        k += 1;
    }
    let functions = t.functions.clone();
    let classes = t.classes.clone();
    // Which functions of the library have the type of one that others give.
    for (i, f) in functions.iter().enumerate() {
        let own: Vec<String> = ids
            .iter()
            .filter(|id| plain_type(&l.p.node(**id).ty) == plain_type(f))
            .map(|id| number[id].to_string())
            .collect();
        if !own.is_empty() {
            writeln!(table, "same {i} {}", own.join(" "))?;
        }
    }
    let (numbers, texts) = words_of(tree, &folder, &l.p);
    writeln!(table, "numbers {}", numbers.iter().map(i128::to_string).collect::<Vec<_>>().join(" "))?;
    for text in &texts {
        writeln!(table, "text {}", text.iter().map(|b| format!("{b:02x}")).collect::<String>())?;
    }
    // The functions that others give, once for each type.
    let mut others = String::new();
    // Those that get a place for bytes and how many: which argument it is.
    let mut fills: Vec<(usize, usize)> = Vec::new();
    for (i, f) in functions.iter().enumerate() {
        let known = parts_of(f);
        writeln!(
            table,
            "given {i} {} {}",
            if known.is_some() { "yes" } else { "no" },
            given_kinds.get(i).cloned().flatten().unwrap_or_default().join(" ")
        )?;
        let Some((ret, params)) = known else {
            writeln!(others, "void *const given_{i} = 0;")?;
            continue;
        };
        let list: Vec<String> = params
            .iter()
            .enumerate()
            .map(|(k, p)| {
                if p.contains("(*") {
                    p.replacen("(*", &format!("(*a{k}"), 1)
                } else if let Some(at) = p.find('[') {
                    format!("{} a{k}{}", &p[..at], &p[at..])
                } else {
                    format!("{p} a{k}")
                }
            })
            .collect();
        let args: Vec<String> = params
            .iter()
            .enumerate()
            .map(|(k, p)| {
                if p == "double" || p == "float" {
                    format!(
                        "({{ unsigned long u = 0; {p} x = a{k}; __builtin_memcpy(&u, &x, sizeof x); u; }})"
                    )
                } else {
                    format!("(unsigned long)a{k}")
                }
            })
            .collect();
        let asked = if ret.ends_with('*') || ret.contains("(*") { "asked" } else { "asked_number" };
        let give = if ret == "void" { String::new() } else { format!("return ({ret})") };
        let place = (0..params.len().saturating_sub(1)).find(|k| {
            let is_size = |p: &str| matches!(p, "size_t" | "unsigned long" | "ssize_t");
            is_size(&params[k + 1])
                && ["uint8_t *", "unsigned char *", "char *", "void *"].contains(&params[*k].as_str())
        });
        fills.extend(place.map(|k| (i, k)));
        writeln!(others, "const int fill_{i} = {};", place.map_or(-1, |k| k as i64))?;
        writeln!(
            others,
            "static {ret} other_{i}({}) {{ unsigned long a[] = {{ {} }}; {give}{asked}((void *)other_{i}, a, {}); }}",
            if list.is_empty() { "void".to_string() } else { list.join(", ") },
            if args.is_empty() { "0".to_string() } else { args.join(", ") },
            params.len()
        )?;
        writeln!(others, "void *const given_{i} = (void *)other_{i};")?;
    }
    writeln!(table, "calls {count}")?;
    for (i, p) in pointed.iter().enumerate() {
        let f = l.p.defined.get(&p.of).copied().or(p.id);
        writeln!(
            table,
            "code {i} {}",
            f.and_then(|f| number.get(&f)).map_or("-".to_string(), usize::to_string)
        )?;
    }
    // The variables of files, whose place C can say.
    let mut seen = Vec::new();
    for (i, g) in globals.iter().enumerate() {
        let Global::Variable(id, ty) = g else { continue };
        let n = l.p.node(*id);
        if l.p.around(l.p.parent[*id as usize], super::program::is_function).is_some() || n.kind != "VarDecl"
        {
            continue;
        }
        let file = l.p.place(n).rsplit_once(':').map_or(String::new(), |(f, _)| f.to_string());
        if !wrappers.contains_key(&file) {
            continue;
        }
        writeln!(wrappers.get_mut(&file).unwrap(), "void *const variable_{i} = (void *)&{};", n.name)?;
        seen.push(i);
        writeln!(
            table,
            "variable {i} {} {} {}",
            l.layout(ty)?.0,
            if n.whole_type().contains("const") { "table" } else { "variable" },
            n.name
        )?;
    }
    // What the library calls of others: each is asked for its answer, as the functions that others give are.
    let mut stubs = String::from(
        "extern unsigned long asked(void *f, const unsigned long *a, unsigned long n), asked_number(void *f, const unsigned long *a, unsigned long n);\n",
    );
    // The words behind `...` of a function of others are looked at by nobody.
    let outside: Vec<(String, String, usize, bool)> = l
        .outside
        .iter()
        .filter(|(_, o)| !o.of.is_empty())
        .map(|(name, o)| {
            (name.clone(), o.whole.clone(), o.types.len() - usize::from(o.is_variadic), o.ret == "Ptr")
        })
        .collect();
    for (i, (name, whole, n, is_place)) in outside.iter().enumerate() {
        writeln!(table, "outside {i} {whole}")?;
        if l.outside[name].is_variable {
            // It has a pointer to something that nobody knows.
            writeln!(
                stubs,
                "static void of_{whole}(void) {{}}\nvoid *x_{whole} = (void *)of_{whole};\nvoid *const outside_{i} = (void *)of_{whole};"
            )?;
            continue;
        }
        let asked = if *is_place { "asked" } else { "asked_number" };
        let list: Vec<String> = (0..*n).map(|k| format!("unsigned long a{k}")).collect();
        let args: Vec<String> = (0..*n).map(|k| format!("a{k}")).collect();
        writeln!(
            stubs,
            "unsigned long x_{whole}({}) {{ unsigned long a[] = {{ {} }}; return {asked}((void *)x_{whole}, a, {n}); }}\nvoid *const outside_{i} = (void *)x_{whole};",
            list.join(", "),
            if args.is_empty() { "0".to_string() } else { args.join(", ") }
        )?;
    }
    writeln!(
        table,
        "variables {} {}",
        globals.len(),
        seen.iter().map(usize::to_string).collect::<Vec<_>>().join(" ")
    )?;
    // The functions that others give stand in the file that knows the most types.
    let most =
        wrappers.iter().max_by_key(|(_, text)| text.len()).map(|(f, _)| f.clone()).context("a file")?;
    const ASKED: &str = "extern unsigned long asked(void *f, const unsigned long *a, unsigned long n), asked_number(void *f, const unsigned long *a, unsigned long n);\n";
    let wrappers = wrappers
        .into_iter()
        .map(|(file, text)| {
            let given = if file == most { format!("{ASKED}{others}") } else { String::new() };
            let name = file.replace('/', "_");
            (name, format!("#include \"{file}\"\n{text}{given}"))
        })
        .collect();
    let mut c = stubs;
    for i in 0..count {
        writeln!(
            c,
            "extern void call_{i}(const unsigned long *, unsigned long *); extern void *const address_{i};"
        )?;
    }
    for i in 0..functions.len() {
        writeln!(c, "extern void *const given_{i};")?;
    }
    for (i, _) in &fills {
        writeln!(c, "extern const int fill_{i};")?;
    }
    writeln!(c, "extern void is_filled(void *, int);")?;
    for i in &seen {
        writeln!(c, "extern void *const variable_{i};")?;
    }
    writeln!(
        c,
        "typedef void (*Call)(const unsigned long *, unsigned long *);\nconst Call calls[] = {{ {} }};",
        (0..count).map(|i| format!("call_{i}")).collect::<Vec<_>>().join(", ")
    )?;
    writeln!(c, "void addresses(void **of_calls, void **of_given, void **of_variables) {{")?;
    for i in 0..count {
        writeln!(c, "  of_calls[{i}] = address_{i};")?;
    }
    for i in 0..functions.len() {
        writeln!(c, "  of_given[{i}] = given_{i};")?;
    }
    for (i, _) in &fills {
        writeln!(c, "  is_filled(given_{i}, fill_{i});")?;
    }
    for i in 0..outside.len() {
        writeln!(c, "  of_given[{}] = outside_{i};", functions.len() + i)?;
    }
    for i in &seen {
        writeln!(c, "  of_variables[{i}] = variable_{i};")?;
    }
    writeln!(c, "}}")?;
    // The Lean.
    let short: Vec<String> = classes.iter().map(|id| l.blank(&Ty::Class(*id))).collect::<Result<_>>()?;
    let asks = lean::asking(&l.done);
    let of = library.module;
    let mut calls = format!(
        "-- Generated by `cargo xtask gen` from Node's source. Do not edit.\nimport Node.Cpp.Calls\nimport Node.Gen.{of}.All\nimport Node.Gen.{of}.Variables\n\n/-! A call of each function of `{}`, for the comparison with the C that it is made from. -/\n\nset_option linter.all false\nset_option maxRecDepth 100000\n\nnamespace Node.Gen.{of}\n\nopen Node.Cpp Node.Cpp.Calls\n\nlocal instance : Surroundings := alone\n\n",
        library.folder
    );
    if !l.outside.is_empty() {
        let list: Vec<String> = fills.iter().map(|(i, k)| format!("({}, {k})", OTHERS + i)).collect();
        writeln!(
            calls,
            "/-- The functions of others that get a place for bytes with how many: which argument is the place. -/\ndef fills : List (Nat × Nat) := [{}]\n",
            list.join(", ")
        )?;
        writeln!(
            calls,
            "/-- What others do: a function that they gave writes down that it was called, and gives the next answer of the script. -/\ndef others : Outside where"
        )?;
        for (name, o) in &l.outside {
            let names: Vec<String> = (0..o.types.len()).map(|i| format!("a{i}")).collect();
            let mut given: Vec<String> = names.iter().map(|x| format!("put {x}")).collect();
            if !o.of.is_empty() {
                let i = OTHERS
                    + functions.len()
                    + outside.iter().position(|(of, ..)| of == name).context("a function of others")?;
                if o.is_variable {
                    writeln!(calls, "  {name} := ofOthers {i}")?;
                    continue;
                }
                given.truncate(names.len() - usize::from(o.is_variadic));
                given.insert(0, format!("put (Ptr.code {i})"));
            }
            let (names, given) = (names.join(" "), given.join(", "));
            writeln!(calls, "  {name} {names} := do answer (← asked variables.size fills #[{given}])")?;
        }
        calls.push('\n');
    }
    // Which functions take what is outside as their first parameter is known only now.
    for line in lean_calls.lines() {
        let name = line.split("(← ").nth(1).and_then(|r| r.split('«').next()).unwrap_or("");
        writeln!(
            calls,
            "{}",
            line.replace("«outside»", if asks.outside.contains(name) { " others" } else { "" })
        )?;
    }
    writeln!(
        calls,
        "\n/-- All of them, by their numbers. -/\ndef calls : Array (Array Arg → M Arg) := #[{}]\n",
        (0..count).map(|i| format!("call{i}")).collect::<Vec<_>>().join(", ")
    )?;
    writeln!(
        calls,
        "/-- How many bytes each structure has. -/\ndef structures : Array Nat := #[{}]\n",
        short.join(", ")
    )?;
    let own = if begun.iter().any(|(_, f)| asks.outside.contains(f)) { " others" } else { "" };
    writeln!(
        calls,
        "/-- The library as a program that does calls. -/\ndef program : Calls.Program := {{ variables, begin := begin{own}, calls, structures }}\n\nend Node.Gen.{of}"
    )?;
    Ok(Calls { lean: (format!("{of}/Calls.lean"), calls), wrappers, list: c, table })
}
