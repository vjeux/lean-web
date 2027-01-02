//! The definitions of the source, one after the other, in modules of Lean.

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Context, Result, anyhow, bail, ensure};
use spectec::il::*;
use spectec::order;

use super::Again;
use super::complete::{self, Noticed};
use super::examples::{self, Examples};
use super::exp::{Cx, Fun, Lang, app, exists, paren};
use super::fun::{self, Decl};
use super::gram::{self, Gram};
use super::hand::{self, Status};
use super::names;
use super::pat::{Pat, Supply, coerced, missing};
use super::rel;
use super::types::*;
use super::{keywords, opcodes};
use crate::source::Source;

/// What the generator writes, and what it could not.
pub struct Generated {
    /// Modules by their file name, in the order in which they build on each other.
    pub modules: Vec<(String, String)>,
    /// Every definition with its file, and what became of it.
    pub all: Vec<(Name, String, Status)>,
    pub errors: Vec<String>,
    /// What the comparison with the source notices.
    pub noticed: Option<Noticed>,
    /// How many functions have a theorem about the order of their clauses.
    pub tried: usize,
    pub examples: Examples,
}

/// Writes the language, with its examples. `again` reads the source once more, for other threads. `measures` asks what the comparison
/// with the source notices, which takes a while.
pub fn generate(source: &Source, again: Again, measures: bool) -> Result<Generated> {
    let mut lang = Lang::new(source)?;
    let mut out = written(source, &mut lang)?;
    let text: String = out.modules.iter().map(|(_, text)| text.as_str()).collect();
    if out.errors.is_empty() {
        out.errors = complete::missing(source, &lang, &text);
    }
    let last = out.modules.last().map_or("", |(name, _)| name.trim_end_matches(".lean"));
    let last = format!("Wasm.Gen.{last}");
    std::thread::scope(|scope| {
        let noticed = measures.then(|| scope.spawn(|| complete::noticed_at_once(again, &text)));
        out.examples = examples::examples(&lang, &last, source, Some(again))?;
        out.noticed = noticed.map(|found| found.join().map_err(|_| anyhow!("it panicked"))?).transpose()?;
        anyhow::Ok(())
    })?;
    out.errors.append(&mut out.examples.errors);
    out.tried = clauses(source, &lang, &last, &mut out.modules);
    instructions(&lang, &mut out)?;
    out.modules.append(&mut out.examples.modules);
    Ok(out)
}

/// The module that has the clauses of each function where one can lead to the next, with its theorem, and how many these are.
fn clauses(source: &Source, lang: &Lang, last: &str, modules: &mut Vec<(String, String)>) -> usize {
    let is_beside = |x: &str| x.starts_with(crate::numerics::DOCUMENT);
    lang.tried.borrow_mut().retain(|x, _| !is_beside(x));
    let clauses = lang.tried.borrow();
    let undefined = clauses.iter().filter(|(_, c)| c.as_ref().is_some_and(|(_, undefined)| *undefined));
    let undefined: Vec<String> = undefined
        .map(|(x, _)| {
            let users = source.defs.iter().flat_map(members).filter(|d| free_def(d).def.contains(x));
            let users = users
                .flat_map(|d| bound_def(d).def.into_iter().chain(bound_def(d).rel).chain(bound_def(d).gram));
            let users: BTreeSet<String> =
                users.filter(|y| y != x && !is_beside(y)).map(|y| format!("\"{y}\"")).collect();
            format!("(\"{x}\", [{}])", users.into_iter().collect::<Vec<_>>().join(", "))
        })
        .collect();
    let clauses: Vec<&str> = clauses.values().flatten().map(|(text, _)| text.as_str()).collect();
    if !clauses.is_empty() {
        let text = clauses_module(last, &clauses, &undefined.join(",\n   "));
        modules.push(("Clauses.lean".to_string(), text));
    }
    clauses.len()
}

/// The module that has the rows from which the decoder reads instructions, and the one from which the parser does.
fn instructions(lang: &Lang, out: &mut Generated) -> Result<()> {
    let all = lang.instructions.borrow();
    if !all.is_empty() {
        out.modules.push(("Opcodes.lean".to_string(), opcodes::module(&all)?));
    }
    let all = lang.keywords.borrow();
    if !all.is_empty() {
        out.modules.push(("Keywords.lean".to_string(), keywords::module(&all, &lang.words.borrow())?));
        out.modules.push(("Plain.lean".to_string(), keywords::complete(&all, &lang.abbreviations.borrow())?));
    }
    Ok(())
}

/// The language without its examples and without holding it to the source, which take longer.
pub fn language(source: &Source) -> Result<Generated> {
    let mut lang = Lang::new(source)?;
    let mut out = written(source, &mut lang)?;
    out.tried = clauses(source, &lang, "", &mut out.modules);
    instructions(&lang, &mut out)?;
    Ok(out)
}

/// Writes the definitions.
pub fn written(source: &Source, lang: &mut Lang) -> Result<Generated> {
    // Once to see which coercions there are, and once with each after its types.
    write(source, lang)?;
    write(source, lang)
}

fn clauses_module(last: &str, clauses: &[&str], undefined: &str) -> String {
    let head = "The functions whose clauses have conditions, clause by clause: `Spec.<f>_tried` is what becomes of each of them, in the order of
the source, and the function is what the first one gives that applies. Generated from the WebAssembly specification. Do not edit.";
    format!(
        "import Wasm.Tried\nimport {last}\n\n/-!\n{head}\n-/\n\nset_option linter.unusedVariables false\n\nnamespace Wasm\n\n{}\n/-- The functions where an undefined premise leads from one clause to another, each with the functions, relations and grammars\nthat use it. -/\ndef Spec.withUndefinedPremises : List (String × List String) :=\n  [{undefined}]\n\nend Wasm\n",
        clauses.join("\n")
    )
}

impl Lang {
    pub fn new(source: &Source) -> Result<Lang> {
        let types = Types::new(source.env.clone(), &source.defs)?;
        let mut choices = BTreeSet::new();
        for d in &source.defs {
            if let DecD(x, params, _, clauses) = &d.it
                && params.is_empty()
                && clauses.is_empty()
                && !is_left_out(d, &source.files.0[usize::from(d.at.left.file)])
            {
                choices.insert(x.it.clone());
            }
        }
        let mut inverse = Map::new();
        for d in &source.defs {
            hints(d, &mut |x, h| {
                if &*h.id.it == "inverse"
                    && let spectec::el::ExpK::CallE(y, _) = &h.exp.it
                {
                    inverse.insert(x.it.clone(), y.it.clone());
                }
            });
        }
        let (mut lexical, mut phrases) = (BTreeSet::new(), BTreeSet::new());
        for d in source.defs.iter().flat_map(members) {
            if let GramD(x, _, _, _, abbrevs) = &d.it
                && abbrevs.iter().any(|a| super::gram::is_several(x, a))
            {
                phrases.insert(x.it.clone());
            }
            if let GramD(x, ..) = &d.it
                && hand::is_lexical(&x.it, &source.files.0[usize::from(d.at.left.file)])
            {
                lexical.insert(x.it.clone());
            }
        }
        Ok(Lang {
            types,
            choices,
            lexical,
            phrases,
            inverse,
            funs: RefCell::default(),
            open: RefCell::default(),
            compares: RefCell::default(),
            coercions: RefCell::default(),
            inverses: RefCell::default(),
            larger: RefCell::default(),
            appends: RefCell::default(),
            casts: RefCell::default(),
            extra: RefCell::default(),
            asks: RefCell::default(),
            tried: RefCell::default(),
            instructions: RefCell::default(),
            keywords: RefCell::default(),
            abbreviations: RefCell::default(),
            words: RefCell::default(),
        })
    }
}

/// The definitions that a recursive one has in it, or the one.
pub fn members(d: &Def) -> &[Def] {
    if let RecD(ds) = &d.it { ds.as_slice() } else { std::slice::from_ref(d) }
}

/// Whether nothing is written for the definition: it is left out, or it is a grammar that is not there yet.
fn is_left_out(d: &Def, file: &str) -> bool {
    match (&d.it, hand::status(&d.it, file)) {
        (RecD(ds), _) => ds.iter().all(|d| is_left_out(d, file)),
        (_, None | Some(Status::LeftOut(_))) | (GramD(..), Some(Status::NotYet(_))) => true,
        _ => false,
    }
}

fn hints(d: &Def, f: &mut dyn FnMut(&Id, &spectec::el::Hint)) {
    match &d.it {
        RecD(ds) => ds.iter().for_each(|d| hints(d, f)),
        HintD(HintSort::Dec, x, hs) => hs.iter().for_each(|h| f(x, h)),
        _ => {}
    }
}

struct Writer<'l> {
    lang: &'l Lang,
    text: String,
    /// The types that are there.
    defined: BTreeSet<Name>,
    written: BTreeSet<String>,
    /// The types whose values can be compared.
    comparable: BTreeSet<Name>,
    errors: Vec<String>,
}

fn write(source: &Source, lang: &mut Lang) -> Result<Generated> {
    lang.funs.borrow_mut().clear();
    lang.casts.borrow_mut().clear();
    lang.larger.borrow_mut().clear();
    lang.instructions.borrow_mut().clear();
    lang.keywords.borrow_mut().clear();
    lang.abbreviations.borrow_mut().clear();
    let mut w = Writer {
        lang,
        text: String::new(),
        defined: BTreeSet::new(),
        written: BTreeSet::new(),
        comparable: BTreeSet::new(),
        errors: vec![],
    };
    let mut modules: BTreeMap<u16, String> = BTreeMap::new();
    let mut ranks: BTreeMap<(u8, Name), u16> = BTreeMap::new();
    let sorts = |s: Sets| -> Vec<(u8, Name)> {
        let of = |k: u8, xs: BTreeSet<Name>| xs.into_iter().map(move |x| (k, x)).collect::<Vec<_>>();
        [of(0, s.typ), of(1, s.rel), of(2, s.def), of(3, s.gram)].concat()
    };
    let (mut all, mut larger) = (Vec::new(), BTreeSet::new());
    let defs = order::with_equations(&source.defs, gram::expansion)
        .map_err(|e| anyhow!(source.files.describe(&e)))?;
    for d in &defs {
        let file = d.at.left.file;
        let path = &source.files.0[usize::from(file)];
        for d in members(d) {
            if let (Some(status), TypD(x, ..) | RelD(x, ..) | DecD(x, ..) | GramD(x, ..)) =
                (hand::status(&d.it, path), &d.it)
            {
                all.push((x.it.clone(), path.clone(), status));
            }
        }
        if is_left_out(d, path) {
            continue;
        }
        // What is Lean's own or written by hand is there from the start.
        let there = match &d.it {
            TypD(x, ..) => own(&x.it).is_some(),
            DecD(x, ..) => hand::defined(&x.it).is_some() || hand::number(&x.it).is_some(),
            _ => false,
        };
        let used = sorts(order::used(d, gram::expansion))
            .iter()
            .filter_map(|x| ranks.get(x).copied())
            .max()
            .unwrap_or(0);
        let rank = file.max(used);
        for x in sorts(bound_def(d)) {
            ranks.insert(x, if there { 0 } else { rank });
        }
        w.text.clear();
        let name = |d: &Def| match &d.it {
            TypD(x, ..) | RelD(x, ..) | DecD(x, ..) | GramD(x, ..) => x.it.to_string(),
            _ => "?".into(),
        };
        let what = || match &d.it {
            RecD(ds) => ds.iter().map(name).collect::<Vec<_>>().join(", "),
            _ => name(d),
        };
        if let Err(e) = w.def(d) {
            w.errors.push(format!("{path} line {}: {}: {e:#}", d.at.left.line, what()));
        }
        larger.extend(
            std::mem::take(&mut *lang.larger.borrow_mut()).into_iter().map(|e| (Name::from(what()), e)),
        );
        if !w.text.is_empty() {
            modules.entry(rank).or_default().push_str(&w.text);
        }
    }
    let mut errors = std::mem::take(&mut w.errors);
    if source.is_whole {
        errors.extend(hand::larger(&larger));
    }
    let name = |file: u16| {
        let path = &source.files.0[usize::from(file)];
        let stem = path.rsplit('/').next().unwrap_or(path).trim_end_matches(".spectec");
        let words = stem.split(['-', '.']).filter(|w| !w.starts_with(|c: char| c.is_ascii_digit()));
        words.map(|w| w[..1].to_uppercase() + &w[1..]).collect::<Vec<_>>().join("")
    };
    let mut out = Vec::new();
    let mut before = "Wasm.Base".to_string();
    for (file, text) in &modules {
        let name = name(*file);
        let head = format!(
            "import {before}\n\n/-!\nGenerated from `{}` of the WebAssembly specification. Do not edit.\n-/\n\nset_option linter.unusedVariables false\n\nnamespace Wasm\n",
            source.files.0[usize::from(*file)]
        );
        out.push((format!("{name}.lean"), format!("{head}\n{text}end Wasm\n")));
        before = format!("Wasm.Gen.{name}");
    }
    Ok(Generated { modules: out, all, errors, noticed: None, tried: 0, examples: Examples::default() })
}

impl Writer<'_> {
    fn put(&mut self, s: &str) {
        self.text += s;
        self.text += "\n";
    }

    fn def(&mut self, d: &Def) -> Result<()> {
        match &d.it {
            TypD(..) => self.types(std::slice::from_ref(d), false),
            DecD(..) => self.function(std::slice::from_ref(d), false),
            RelD(..) => self.relations(&[d]),
            GramD(..) => self.grammars(&[d]),
            RecD(ds) => match ds.iter().find(|d| !matches!(d.it, HintD(..))).map(|d| &d.it) {
                Some(TypD(..)) => self.types(ds, true),
                Some(DecD(..)) => self.function(ds, true),
                Some(RelD(..)) => {
                    self.relations(&ds.iter().filter(|d| matches!(d.it, RelD(..))).collect::<Vec<_>>())
                }
                Some(GramD(..)) => {
                    self.grammars(&ds.iter().filter(|d| matches!(d.it, GramD(..))).collect::<Vec<_>>())
                }
                _ => Ok(()),
            },
            _ => Ok(()),
        }
    }

    fn grammars(&mut self, ds: &[&Def]) -> Result<()> {
        let mut all = Vec::new();
        for d in ds {
            let GramD(id, params, typ, prods, abbrevs) = &d.it else { bail!("a grammar") };
            all.push(Gram { letter: self.lang.letter(&id.it), abbrevs, id, params, typ, prods });
        }
        let texts = gram::grammars(self.lang, &all)?;
        self.casts();
        texts.iter().for_each(|t| self.put(t));
        Ok(())
    }

    // Types.

    fn types(&mut self, ds: &[Def], recursive: bool) -> Result<()> {
        let mut group = Vec::new();
        for d in ds {
            if let TypD(x, ..) = &d.it {
                group.push((x, self.lang.types.get(&x.it)?));
            }
        }
        // The conditions of cases come first: they say nothing of the types that are defined.
        for (_, ty) in &group {
            for v in variants(ty) {
                self.conditions(v)?;
            }
        }
        let mut inductives = Vec::new();
        let mut after = Vec::new();
        for (x, ty) in &group {
            match &ty.kind {
                Kind::Inline(_) | Kind::Own(_) => {}
                Kind::Alias(t) => {
                    let mut cx = Cx::new(self.lang);
                    let params = self.parameters(&mut cx, &ty.params)?;
                    let text = format!("abbrev {}{params} := {}\n", ty.lean, cx.typ(t)?);
                    if recursive { after.push(text) } else { self.put(&text) }
                }
                Kind::Struct(tfs) => {
                    let mut cx = Cx::new(self.lang);
                    let params = self.parameters(&mut cx, &ty.params)?;
                    let mut out = format!("/-- `{}` -/\nstructure {}{params} : Type where\n", x.it, ty.lean);
                    for tf in tfs {
                        ensure!(tf.con.prems.is_empty(), "a condition of a field");
                        out += &format!("  {} : {}\n", names::atom(&tf.atom), cx.typ(&tf.con.typ)?);
                    }
                    ensure!(!recursive, "a recursive record");
                    let deriving = self.deriving(&x.it);
                    self.put(&format!("{out}{deriving}"));
                }
                Kind::Variant(v) => {
                    let text = self.inductive(&x.it, v, if recursive { &group } else { &[] })?;
                    if recursive {
                        inductives.push(text);
                    } else {
                        let deriving = self.deriving(&x.it);
                        self.put(&format!("{text}{deriving}"));
                    }
                }
                Kind::Family(instances) => {
                    ensure!(!recursive, "a recursive family");
                    for i in instances {
                        if let Some(v) = &i.variant {
                            let text = self.inductive(&x.it, v, &[])?;
                            self.put(&format!("{text}deriving DecidableEq\n"));
                        }
                    }
                    self.family(&x.it, ty, instances)?;
                    self.comparable.insert(x.it.clone());
                }
            }
        }
        if inductives.len() == 1 {
            self.put(&inductives[0]);
        } else if !inductives.is_empty() {
            self.put(&format!("mutual\n{}end\n", inductives.join("\n")));
        }
        after.iter().for_each(|t| self.put(t));
        if recursive {
            self.comparison(&group)?;
        }
        for (x, _) in &group {
            self.defined.insert(x.it.clone());
        }
        self.between_types()?;
        self.open_parts()
    }

    /// Whether values of the type can be compared.
    fn compares(&self, t: &Typ) -> bool {
        match &t.it {
            VarT(x, args) => {
                let inside = args.iter().all(|a| if let TypA(t) = &a.it { self.compares(t) } else { true });
                let known = own(&x.it).is_some()
                    || self.comparable.contains(&x.it)
                    || self.lang.types.all.get(&x.it).is_some_and(|ty| match &ty.kind {
                        Kind::Alias(t) | Kind::Inline(t) => self.compares(t),
                        _ => false,
                    });
                inside && known
            }
            TupT(xts) => xts.iter().all(|(_, t)| self.compares(t)),
            IterT(t1, _) => self.compares(t1),
            _ => true,
        }
    }

    /// What makes values of a type that is no recursion comparable, if they are.
    fn deriving(&mut self, x: &Name) -> &'static str {
        let ty = &self.lang.types.all[x];
        let all = match &ty.kind {
            Kind::Struct(tfs) => tfs.iter().all(|tf| self.compares(&tf.con.typ)),
            Kind::Variant(v) => v.cases.iter().all(|c| c.parts().iter().all(|(_, t)| self.compares(t))),
            _ => false,
        };
        if all {
            self.comparable.insert(x.clone());
            return "deriving DecidableEq\n";
        }
        ""
    }

    /// Equality for types that are defined together. Lean derives none for types that have lists of each other, so
    /// it is written out, with the proof that it is equality.
    fn comparison(&mut self, group: &[(&Id, &Type)]) -> Result<()> {
        #[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
        enum Of {
            One(Name),
            List(Name),
            Other,
        }
        let members: Vec<(&Id, &Type, &Variant)> = group
            .iter()
            .filter_map(|(x, ty)| if let Kind::Variant(v) = &ty.kind { Some((*x, *ty, v)) } else { None })
            .collect();
        let member = |t: &Typ| match &t.it {
            VarT(x, _) => members.iter().any(|(y, ..)| y.it == x.it).then(|| x.it.clone()),
            _ => None,
        };
        let cx = Cx::new(self.lang);
        let mut lists: BTreeSet<Name> = BTreeSet::new();
        let mut kinds: Map<Vec<Vec<Of>>> = Map::new();
        for (x, _, v) in &members {
            let mut cases = Vec::new();
            for c in &v.cases {
                let mut fields = Vec::new();
                for (y, t) in c.parts() {
                    let t = cx.normal(&t)?;
                    let list = match &t.it {
                        IterT(t1, Iter::List) => member(t1),
                        VarT(l, args) if &*l.it == "list" => match &args[0].it {
                            TypA(t1) => member(t1),
                            _ => None,
                        },
                        _ => None,
                    };
                    let of = match (member(&t), list) {
                        (Some(z), _) => Of::One(z),
                        (_, Some(z)) => {
                            lists.insert(z.clone());
                            Of::List(z)
                        }
                        _ if self.compares(&t) => Of::Other,
                        _ => return Ok(()),
                    };
                    // A field that others depend on would need an equation between types.
                    if &*y.it != "_"
                        && c.parts().iter().any(|(_, t)| vars_of_typ(t).iter().any(|(z, _)| *z == y.it))
                    {
                        return Ok(());
                    }
                    fields.push(of);
                }
                if c.has_proof() {
                    return Ok(());
                }
                cases.push(fields);
            }
            kinds.insert(x.it.clone(), cases);
        }
        let lean = |x: &Name| names::typ(x);
        let (mut defs, mut theorems) = (Vec::new(), Vec::new());
        for (x, _, v) in &members {
            let name = lean(&x.it);
            let mut def = format!("def {name}.beq : {name} → {name} → Bool\n");
            let mut theorem =
                format!("theorem {name}.beq_iff : (a b : {name}) → ({name}.beq a b = true ↔ a = b)\n");
            for (c, fields) in v.cases.iter().zip(&kinds[&x.it]) {
                let side =
                    |s: &str| -> Vec<String> { (1..=fields.len()).map(|i| format!("{s}{i}")).collect() };
                let con = format!("{name}.{}", c.lean);
                let mut tests = Vec::new();
                let mut facts = vec![format!("{name}.beq")];
                for (i, of) in fields.iter().enumerate() {
                    let (a, b) = (format!("a{}", i + 1), format!("b{}", i + 1));
                    match of {
                        Of::One(z) => {
                            tests.push(format!("{}.beq {a} {b}", lean(z)));
                            facts.push(format!("{}.beq_iff {a}", lean(z)));
                        }
                        Of::List(z) => {
                            tests.push(format!("{}.beqs {a} {b}", lean(z)));
                            facts.push(format!("{}.beqs_iff {a}", lean(z)));
                        }
                        Of::Other => tests.push(format!("{a} == {b}")),
                    }
                }
                let test = if tests.is_empty() { "true".to_string() } else { tests.join(" && ") };
                def += &format!("  | {}, {} => {test}\n", app(&con, &side("a")), app(&con, &side("b")));
                if fields.len() > 2 {
                    facts.push("and_assoc".into());
                }
                theorem += &format!(
                    "  | {}, b => by cases b <;> simp [{}]\n",
                    app(&con, &side("a")),
                    facts.join(", ")
                );
            }
            if v.cases.len() > 1 {
                def += "  | _, _ => false\n";
            }
            defs.push(format!("{def}termination_by structural x => x\n"));
            theorems.push(theorem);
        }
        for x in &lists {
            let name = lean(x);
            defs.push(format!(
                "def {name}.beqs : List {name} → List {name} → Bool\n  | [], [] => true\n  | a :: as, b :: bs => {name}.beq a b && {name}.beqs as bs\n  | _, _ => false\ntermination_by structural x => x\n"
            ));
            theorems.push(format!(
                "theorem {name}.beqs_iff : (as bs : List {name}) → ({name}.beqs as bs = true ↔ as = bs)\n  | [], bs => by cases bs <;> simp [{name}.beqs]\n  | a :: as, bs => by cases bs <;> simp [{name}.beqs, {name}.beq_iff a, {name}.beqs_iff as]\n"
            ));
        }
        let together = |parts: Vec<String>| {
            if parts.len() == 1 { parts[0].clone() } else { format!("mutual\n{}end\n", parts.join("\n")) }
        };
        self.put(&together(defs));
        self.put(&together(theorems));
        for (x, ..) in &members {
            let name = lean(&x.it);
            self.put(&format!(
                "instance : DecidableEq {name} := fun a b => decidable_of_iff _ ({name}.beq_iff a b)\n"
            ));
            self.comparable.insert(x.it.clone());
        }
        Ok(())
    }

    /// The parameters of the semantics, as soon as the types of what they have are there.
    fn open_parts(&mut self) -> Result<()> {
        let cx = Cx::new(self.lang);
        let there = |w: &Self, t: &Typ| free_typ(t).typ.iter().all(|x| w.defined.contains(x));
        let env = &self.lang.types.env;
        let choices: Vec<(&Name, Typ)> =
            self.lang.choices.iter().map(|x| (x, env.defs[x].typ.clone())).collect();
        if !self.written.contains("Choices") && choices.iter().all(|(_, t)| there(self, t)) {
            self.written.insert("Choices".into());
            let mut out = "/-- What the specification leaves to whoever runs a module, the same at every step: whether operations may give any of the
results that are allowed (`ND`), and which of its results each relaxed operation gives. -/
structure Choices where\n".to_string();
            for (x, t) in choices {
                out += &format!("  {} : {}\n", names::def(x), cx.typ(&t)?);
            }
            self.put(&(out + "deriving DecidableEq\n"));
        }
        if let Some(d) = env.defs.get("hostcall")
            && !self.written.contains("Host")
            && there(self, &d.typ)
        {
            self.written.insert("Host".into());
            let mut from = String::new();
            for p in &d.params {
                let ExpP(_, t) = &p.it else { bail!("a parameter of $hostcall") };
                from += &format!("{} → ", cx.typ(t)?);
            }
            let result = cx.typ(&element(&d.typ)?.0)?;
            self.put(&format!(
                "/-- What host functions do: `hostcall f s args r` if a call of `f` in the store `s` may have the result `r`. -/\nstructure Host where\n  hostcall : {from}{result} → Prop\n"
            ));
        }
        Ok(())
    }

    fn parameters(&self, cx: &mut Cx, params: &[Param]) -> Result<String> {
        let mut out = String::new();
        for p in params {
            match &p.it {
                ExpP(x, t) => {
                    let typ = cx.typ(t)?;
                    out += &format!(" ({} : {typ})", cx.bind(&x.it, t));
                }
                TypP(x) => out += &format!(" ({} : Type)", names::ident(&x.it)),
                _ => bail!("a parameter of a type"),
            }
        }
        Ok(out)
    }

    fn inductive(&self, x: &str, v: &Variant, group: &[(&Id, &Type)]) -> Result<String> {
        let recursive = !group.is_empty();
        let mut cx = Cx::new(self.lang);
        let params = self.parameters(&mut cx, &v.params)?;
        let keyword = if v.structure { "structure" } else { "inductive" };
        let mut out = format!("/-- `{x}` -/\n{keyword} {}{params} : Type where\n", v.lean);
        for c in &v.cases {
            let mut cx = cx.clone();
            let mut fields = Vec::new();
            for ((y, t), f) in c.parts().iter().zip(&c.fields) {
                // A type of the same group has no other name yet.
                let t_ = if recursive { alias_free(&cx, t, group)? } else { t.clone() };
                fields.push((f.clone(), cx.typ(&t_)?));
                cx.vars.insert(y.it.clone(), super::exp::Var { term: f.clone(), typ: t.clone() });
            }
            if c.has_proof() {
                let args: Vec<String> = v
                    .params
                    .iter()
                    .filter_map(
                        |p| if let ExpP(x, _) = &p.it { Some(cx.vars[&x.it].term.clone()) } else { None },
                    )
                    .chain(c.fields.iter().cloned())
                    .collect();
                fields.push(("h".into(), app(&format!("{}.{}_ok", v.lean, c.lean), &args)));
            }
            if v.structure {
                out += &format!("  {} ::\n", names::ident(&c.lean));
                fields.iter().for_each(|(f, t)| out += &format!("  {f} : {t}\n"));
            } else {
                out += &format!("  | {}", names::ident(&c.lean));
                fields.iter().for_each(|(f, t)| out += &format!(" ({f} : {t})"));
                out += "\n";
            }
        }
        Ok(out)
    }

    /// The side condition of each case, as a proposition over what the case has.
    fn conditions(&mut self, v: &Variant) -> Result<()> {
        for c in v.cases.iter().filter(|c| c.has_proof()) {
            let mut cx = Cx::new(self.lang);
            let mut params = self.parameters(&mut cx, &v.params)?;
            for ((y, t), f) in c.parts().iter().zip(&c.fields) {
                params += &format!(" ({f} : {})", cx.typ(t)?);
                cx.used.insert(f.clone());
                cx.vars.insert(y.it.clone(), super::exp::Var { term: f.clone(), typ: t.clone() });
            }
            cx.premises(&c.con.prems).with_context(|| format!("the condition of {}.{}", v.lean, c.lean))?;
            let prop = exists(&cx.steps, "True")?;
            self.casts();
            self.put(&format!("abbrev {}.{}_ok{params} : Prop :=\n  {prop}\n", v.lean, c.lean));
        }
        Ok(())
    }

    /// A family as a function to types, and that its values can be compared.
    fn family(&mut self, x: &str, ty: &Type, instances: &[Instance]) -> Result<()> {
        let mut rows = Vec::new();
        for i in instances {
            let mut xs = Vec::new();
            i.inst.args.iter().for_each(|a| {
                if let ExpA(e) = &a.it {
                    coerced(e, &mut xs);
                }
            });
            for s in Cx::new(self.lang).splits(&xs)? {
                let mut cx = Cx::new(self.lang);
                let mut supply = Supply::default();
                let mut pats = Vec::new();
                for (p, a) in ty.params.iter().zip(&i.inst.args) {
                    let (ExpP(_, t), ExpA(e)) = (&p.it, &a.it) else { bail!("a family over types") };
                    pats.push(cx.pattern(&s.exp(e), t, &mut supply)?);
                }
                cx.settle(supply)?;
                ensure!(cx.steps.is_empty(), "a family with conditions");
                let typ = match (&i.variant, &i.inst.typ.it) {
                    (Some(v), _) => {
                        // Its parameters are the variables of the instance, or the cases put for them.
                        let args = cx.variant_args(v, &s)?;
                        ensure!(cx.steps.is_empty(), "a family with conditions");
                        app(&v.lean, &args)
                    }
                    (None, AliasT(t)) => cx.typ(&cx.normal(&s.typ(t))?)?,
                    _ => bail!("an instance that is no type"),
                };
                rows.push((pats, typ));
            }
        }
        let whole = vec![Pat::Any; ty.params.len()];
        // Where there is no instance there is no value.
        let mut pats: Vec<Vec<Pat>> = rows.iter().map(|(p, _)| p.clone()).collect();
        while let Some(more) = missing(&pats, &whole) {
            pats.push(more.clone());
            rows.push((more, "Empty".into()));
        }
        let cx = Cx::new(self.lang);
        let mut from = String::new();
        let mut names_ = Vec::new();
        for (i, p) in ty.params.iter().enumerate() {
            let ExpP(_, t) = &p.it else { bail!("a family over types") };
            from += &format!("{} → ", cx.typ(t)?);
            names_.push((format!("a{}", i + 1), cx.typ(t)?));
        }
        let show = |pats: &[Pat]| pats.iter().map(Pat::show).collect::<Vec<_>>().join(", ");
        let mut out = format!("/-- `{x}` -/\n@[reducible] def {} : {from}Type\n", ty.lean);
        for (pats, typ) in &rows {
            out += &format!("  | {} => {typ}\n", show(pats));
        }
        let binders: String = names_.iter().map(|(x, t)| format!("({x} : {t}) → ")).collect();
        let args: Vec<String> = names_.iter().map(|(x, _)| x.clone()).collect();
        out += &format!("\ninstance : {binders}DecidableEq ({})\n", app(&ty.lean, &args));
        for (pats, typ) in &rows {
            out += &format!("  | {} => inferInstanceAs (DecidableEq {})\n", show(pats), paren(typ));
        }
        self.put(&out);
        Ok(())
    }

    /// The functions between types and on records that are used, as soon as their types are there.
    fn between_types(&mut self) -> Result<()> {
        let there = |w: &Self, x: &Name, y: &Name| w.defined.contains(x) && w.defined.contains(y);
        let coercions = self.lang.coercions.borrow().clone();
        for (x, y) in coercions {
            if there(self, &x, &y) && self.written.insert(format!("{x} to {y}")) {
                let text = self.coercion(&x, &y, false)?;
                self.put(&text);
            }
        }
        let inverses = self.lang.inverses.borrow().clone();
        for (x, y) in inverses {
            if there(self, &x, &y) && self.written.insert(format!("{x} from {y}")) {
                let text = self.coercion(&y, &x, true)?;
                self.put(&text);
            }
        }
        let appends = self.lang.appends.borrow().clone();
        for x in appends {
            if self.defined.contains(&x) && self.written.insert(format!("append {x}")) {
                let ty = self.lang.types.get(&x)?;
                let Kind::Struct(tfs) = &ty.kind else { bail!("{x} is no record") };
                let fields: Vec<String> = tfs
                    .iter()
                    .map(|tf| names::atom(&tf.atom))
                    .map(|f| format!("{f} := a.{f} ++ b.{f}"))
                    .collect();
                let name = &ty.lean;
                self.put(&format!(
                    "/-- `+++` of two `{x}`: field by field. -/\ninstance : Append {name} where\n  append a b := {{ {} }}\n",
                    fields.join(", ")
                ));
            }
        }
        Ok(())
    }

    /// `small` as a part of `large`: the function to it, or the partial one back.
    fn coercion(&self, small: &Name, large: &Name, back: bool) -> Result<String> {
        let types = &self.lang.types;
        let typ = |x: &Name| ph(VarT(Id { it: x.clone(), at: NO_REGION }, vec![]), NO_REGION);
        let (from, to) = (types.reduce(&typ(small))?, types.reduce(&typ(large))?);
        let (a, b) = (types.variant(&from)?.0, types.variant(&to)?.0);
        let (sa, sb) = (&types.get(small)?.lean, &types.get(large)?.lean);
        let mut out = if back {
            format!("def {sb}.to{sa}? : {sb} → Option {sa}\n")
        } else {
            format!("def {sa}.to{sb} : {sa} → {sb}\n")
        };
        for c in &a.cases {
            let d = b
                .cases
                .iter()
                .find(|d| d.op.same(&c.op))
                .with_context(|| format!("no case {} in {sb}", c.lean))?;
            let mut args: Vec<String> = c.fields.clone();
            ensure!(c.has_proof() == d.has_proof(), "another condition for {}", c.lean);
            if c.has_proof() {
                args.push("h".into());
            }
            let (l, r) = (app(&format!("{sa}.{}", c.lean), &args), app(&format!("{sb}.{}", d.lean), &args));
            out +=
                &if back { format!("  | {r} => some {}\n", paren(&l)) } else { format!("  | {l} => {r}\n") };
        }
        if back && a.cases.len() < b.cases.len() {
            out += "  | _ => none\n";
        }
        Ok(out)
    }

    /// The equations between types that the last definition used.
    fn casts(&mut self) {
        let all = self.lang.casts.borrow().clone();
        for (fact, name) in all {
            if self.written.insert(format!("cast {name}")) {
                self.put(&format!("theorem {name} {fact}\n"));
            }
        }
    }

    fn relations(&mut self, ds: &[&Def]) -> Result<()> {
        let texts = rel::relations(self.lang, ds)?;
        self.casts();
        texts.iter().for_each(|t| self.put(t));
        Ok(())
    }

    // Functions.

    fn function(&mut self, ds: &[Def], recursive: bool) -> Result<()> {
        let mut decls = Vec::new();
        for d in ds {
            if let DecD(x, params, typ, clauses) = &d.it {
                decls.push(Decl { id: x, params, typ, clauses });
            }
        }
        let set = |x: &Name, kind: Fun| self.lang.funs.borrow_mut().insert(x.clone(), kind);
        if let [d] = decls.as_slice()
            && d.clauses.is_empty()
        {
            if self.lang.choices.contains(&d.id.it) {
                return Ok(());
            }
            if &*d.id.it == "hostcall" {
                set(&d.id.it, Fun::Set);
                return Ok(());
            }
            let by_hand = hand::number(&d.id.it);
            let kind = by_hand.unwrap_or_else(|| hand::builtin(&d.id.it));
            set(&d.id.it, kind);
            let mut cx = Cx::new(self.lang);
            let head = fun::binders(&mut cx, d.params, &BTreeSet::new(), false)?;
            let mut text = format!("opaque Spec.{}{head}", names::def(&d.id.it));
            for p in d.params {
                if let ExpP(x, t) = &p.it {
                    let typ = cx.typ(t)?;
                    let name = cx.bind(if &*x.it == "_" { "x" } else { &x.it }, t);
                    text += &format!(" ({name} : {typ})");
                }
            }
            let t = cx.typ(d.typ)?;
            let t = if kind == Fun::Partial { app("Option", &[t]) } else { t };
            if by_hand.is_some() {
                // It has the type that the source gives it.
                let [p] = d.params else { bail!("a function on numbers of {} arguments", d.params.len()) };
                let ExpP(_, from) = &p.it else { bail!("a function on what is no number") };
                let from = Cx::new(self.lang).typ(from)?;
                self.put(&format!("example : {from} → {t} := Spec.{}\n", names::def(&d.id.it)));
                return Ok(());
            }
            self.put(&format!("{text} : {t}\n"));
            return Ok(());
        }
        if let [d] = decls.as_slice()
            && let Some(kind) = hand::defined(&d.id.it)
        {
            // What its clauses say is a proposition, and it has the type that the source gives it.
            let name = names::def(&d.id.it);
            let texts = rel::graph(self.lang, d, &format!("{name}_clauses"))?;
            set(&d.id.it, kind);
            self.casts();
            texts.iter().for_each(|t| self.put(t));
            let mut cx = Cx::new(self.lang);
            let mut typ = String::new();
            for p in d.params {
                let ExpP(x, t) = &p.it else { bail!("a function by hand over what is no value") };
                let t_ = cx.typ(t)?;
                typ += &format!("({} : {t_}) → ", cx.bind(&x.it, t));
            }
            typ += &cx.typ(d.typ)?;
            ensure!(kind == Fun::Total, "a partial function by hand");
            self.put(&format!("example : {typ} := Spec.{name}\n"));
            return Ok(());
        }
        match fun::group(self.lang, &decls, recursive) {
            Ok(texts) => {
                self.casts();
                texts.iter().for_each(|t| self.put(t));
                Ok(())
            }
            Err(e) => {
                // Its clauses say what the result satisfies, and not how to compute it.
                let [d] = decls.as_slice() else { return Err(e) };
                let texts = rel::graph(self.lang, d, &self.lang.function_name(&d.id.it))
                    .with_context(|| format!("it cannot be computed ({e:#})"))?;
                self.casts();
                texts.iter().for_each(|t| self.put(t));
                Ok(())
            }
        }
    }
}

/// The type, without the names that the group gives to others.
fn alias_free(cx: &Cx, t: &Typ, group: &[(&Id, &Type)]) -> Result<Typ> {
    let free = free_typ(t).typ;
    let alias = |(x, ty): &(&Id, &Type)| matches!(ty.kind, Kind::Alias(_)) && free.contains(&x.it);
    if group.iter().any(alias) { cx.normal(t) } else { Ok(t.clone()) }
}

fn variants(ty: &Type) -> Vec<&Variant> {
    match &ty.kind {
        Kind::Variant(v) => vec![v],
        Kind::Family(is) => is.iter().filter_map(|i| i.variant.as_ref()).collect(),
        _ => vec![],
    }
}
