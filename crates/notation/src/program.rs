//! The Lean modules of a standard's transcription (spec 010 FR4).
//!
//! One module for the productions of each part of the standard, one for its algorithms, rules and
//! early errors, and two for the tables: `Productions`, and `Program`, which holds the whole
//! `Program`. The order of everything is that of the parts' ids or of the names, so the files depend
//! on the transcription only.

use std::collections::{BTreeMap, BTreeSet, HashSet};

use anyhow::{Context, Result, bail, ensure};
use notation::grammar::Production;
use notation::library::in_parallel;

use crate::alternatives::{Alternatives, Case};
use crate::annex;
use crate::before::FOLLOWING;
use crate::calls::{self, Name};
use crate::code::{
    Code, Definitions, Module, apply, atom, beside, boolean, define, definition, mentions, module, module_of,
    name, table,
};
use crate::columns::{self, Rows};
use crate::constants::Constants;
use crate::corrections;
use crate::edition::{Transcribed, productions};
use crate::file::{self, Clause, Header, Item, Kind, Members, Table};
use crate::instances;
use crate::later::{self, Later, Meanings, Part};
use crate::layers::Layer;
use crate::lean::{Named, Writer, lookup, production};
use crate::loops;
use crate::members;
use crate::phrase::Phrasebook;
use crate::print;
use crate::realm::{self, Realm};
use crate::term::{BEFORE, Line, SEVERAL, Term, UNTRANSCRIBED, in_chains, untranscribed};

/// The generated files, by their path under the standard's directory.
pub type Files = BTreeMap<String, String>;

/// What to generate for a standard.
pub struct Target<'a> {
    /// The namespace, which is also the prefix of the modules: `Ecma.Gen.Es2026`.
    pub namespace: &'a str,
    /// `ECMA-262, ES2026`, for the comments.
    pub title: &'a str,
}

impl Target<'_> {
    /// Whether it is a standard of the web, whose texts call each other's operations.
    fn is_of_the_web(&self) -> bool {
        self.namespace.starts_with("Web.")
    }
}

/// A definition of the generated Lean, and the clause it comes from.
struct Definition {
    clause: String,
    id: String,
}

/// A rule of a syntax-directed operation: what it is for, and the definition of its steps.
struct Rule {
    operation: String,
    cases: Vec<Case>,
    steps: Definition,
}

/// A method of the Records of a schema, or an internal method of a kind of object.
struct Method {
    owner: String,
    name: String,
    alg: String,
}

/// A syntax-directed operation.
struct Operation {
    clause: String,
    header: Header,
    /// Whether it has a definition for the alternatives without a rule.
    otherwise: bool,
}

/// What the tables list, gathered from the parts.
#[derive(Default)]
struct Tables {
    productions: Vec<String>,
    algs: Vec<String>,
    /// Definitions of host-defined operations that another standard declares.
    fills: Vec<String>,
    operations: BTreeMap<String, Operation>,
    rules: Vec<Rule>,
    /// By alternative.
    errors: BTreeMap<String, Vec<(Case, Definition)>>,
    methods: Vec<Method>,
    internal: Vec<Method>,
    /// Definitions of the tables that algorithms look something up in, by their id.
    tables: Vec<String>,
    /// What tables list the members of, with them, and the names of internal slots by the kind of object.
    members: BTreeMap<String, Vec<Code>>,
    slots: Vec<(String, Vec<String>)>,
    /// The abstract methods of the Records of a schema, by their names.
    abstracts: BTreeMap<String, Vec<String>>,
    symbols: Vec<String>,
    /// What the abbreviations of code points stand for in a grammar.
    named: Named,
    /// Alternatives that are processed as another one (B.3.3).
    as_blocks: Vec<(String, String)>,
}

/// What the abbreviations of code points stand for: `<TAB>`, `<USP>` (§12.2, §12.3).
fn named(parts: &[&Transcribed]) -> Result<Named> {
    let mut out = Named::new();
    for item in parts.iter().flat_map(|part| &part.clauses).flat_map(|clause| &clause.items) {
        let Item::Table(table) = item else { continue };
        if !["table-white-space-code-points", "table-line-terminator-code-points"]
            .contains(&table.id.as_str())
        {
            continue;
        }
        for row in &table.rows {
            let (point, called) = (&row.parts()[0], row.parts()[1].parts()[0].text());
            out.insert(called.to_string(), crate::lean::code_points_of(point)?);
        }
    }
    Ok(out)
}

/// The standard describes the native errors once, for `_NativeError_` (§20.5.6), and the constructors of
/// TypedArrays once, for `_TypedArray_` (§23.2.5): a copy of each such item for each of them.
fn families(parts: &[&Transcribed]) -> Vec<Transcribed> {
    let mut errors: Vec<String> = Vec::new();
    let mut arrays: Vec<String> = Vec::new();
    for item in parts.iter().flat_map(|p| &p.clauses).flat_map(|c| &c.items) {
        match item {
            Item::Object(name, facts) if facts.iter().any(|f| f.parts()[0].text() == "nativeError") => {
                errors.push(name.clone());
            }
            Item::Table(table) if table.id == "table-the-typedarray-constructors" => {
                arrays.extend(table.rows.iter().map(|row| row.parts()[0].parts()[0].text().to_string()));
            }
            _ => {}
        }
    }
    let parts: Vec<Transcribed> = parts.iter().map(|p| (*p).clone()).collect();
    copies(copies(parts, "_NativeError_", &errors), "_TypedArray_", &arrays)
}

/// What the text says about properties, with the values that it looks up in a table by a name.
fn look_up(parts: &mut [Transcribed]) -> Result<()> {
    let mut known: BTreeMap<String, Term> = BTreeMap::new();
    for item in parts.iter().flat_map(|part| &part.clauses).flat_map(|clause| &clause.items) {
        let Some(table) = item.table() else { continue };
        for (id, from, to) in lookups(table) {
            for row in &table.rows {
                known.insert(format!("{id}:{}", print::expr(&row.parts()[from])), row.parts()[to].clone());
            }
        }
    }
    for item in parts.iter_mut().flat_map(|part| &mut part.clauses).flat_map(|clause| &mut clause.items) {
        if let Item::Property(_, facts, _) = item {
            for fact in facts {
                *fact = looked_up(fact, &known)?;
            }
        }
    }
    Ok(())
}

fn looked_up(term: &Term, known: &BTreeMap<String, Term>) -> Result<Term> {
    if let Term::Node("prim", parts) = term
        && parts[0].text() == "tableValue"
        && let [table, from, key, to] = parts[1].parts()
    {
        let named = |t: &Term| t.parts()[0].text().to_string();
        let id = lookup(&named(table), &named(from), Some(&named(to)));
        let found = known.get(&format!("{id}:{}", print::expr(key)));
        return found.cloned().with_context(|| format!("{} is not in {id}", print::expr(key)));
    }
    let each = |parts: &[Term]| parts.iter().map(|part| looked_up(part, known)).collect::<Result<Vec<_>>>();
    Ok(match term {
        Term::Node(head, parts) => Term::Node(head, each(parts)?),
        Term::List(parts) => Term::List(each(parts)?),
        Term::Word(_) | Term::Meta(_) => term.clone(),
    })
}

/// The parts with a copy for each name of every item whose own name has `any` in it.
fn copies(parts: Vec<Transcribed>, any: &str, names: &[String]) -> Vec<Transcribed> {
    let one = |item: &Item, name: &str| -> Item {
        let text = |t: &str| t.replace(any, name);
        let term = |t: &Term| t.map_words(&text);
        let lines = |lines: &[Line]| lines.iter().map(|l| l.map_words(&text)).collect();
        match item {
            Item::Object(id, facts) => Item::Object(text(id), facts.iter().map(term).collect()),
            Item::Property(path, facts, steps) => {
                Item::Property(text(path), facts.iter().map(term).collect(), lines(steps))
            }
            Item::Algorithm(header, steps) => {
                let facts = header.facts.iter().map(term).collect();
                let header = Header { name: text(&header.name), facts, ..header.clone() };
                Item::Algorithm(header, lines(steps))
            }
            other => other.clone(),
        }
    };
    let general = |item: &Item| match item {
        Item::Object(name, _) | Item::Property(name, ..) => name.contains(any),
        Item::Algorithm(header, _) => header.name.contains(any),
        _ => false,
    };
    let mut out = parts;
    for clause in out.iter_mut().flat_map(|p| &mut p.clauses) {
        if clause.items.iter().any(general) {
            let items = std::mem::take(&mut clause.items);
            for item in items {
                match general(&item) {
                    true => clause.items.extend(names.iter().map(|name| one(&item, name))),
                    false => clause.items.push(item),
                }
            }
        }
    }
    out
}

/// The modules of a program, by their path from its directory, without `.lean`.
type Modules = BTreeMap<String, Module>;

fn files(target: &Target, modules: &Modules, directory: &str) -> Files {
    let file =
        |(path, one): (&String, &Module)| (format!("{directory}{path}.lean"), module(one, target.namespace));
    modules.iter().map(file).collect()
}

/// The Lean files of a transcription, whose parts are in the order of the standard: the standard's program, and in the namespace `AnnexB`, when
/// it has an annex, the one with the annex.
pub fn generate(
    target: &Target,
    book: &Phrasebook,
    main: &[&Transcribed],
    annex: &[&Transcribed],
) -> Result<Files> {
    Ok(with_layers(target, book, main, annex, &BTreeSet::new(), &[])?.0)
}

/// The same, and the files of each layer of texts that came after it: a program in the namespace `AnnexB.Later` for the layer `Later`, and so on
/// (`layers.rs`). So what is made of a later text is in no module of a program that does not have it. Each program defines again only what is
/// not the same as in the one around it: any other name in it is that one's, because Lean looks in the enclosing namespaces next. `named` are
/// intrinsic objects that other standards name. ECMA-262 has a notation for each (§6.1.7.4), and a function that no one names is only the value
/// of a property.
pub fn with_layers(
    target: &Target,
    book: &Phrasebook,
    main: &[&Transcribed],
    annex: &[&Transcribed],
    named: &BTreeSet<String>,
    layers: &[LayerTexts],
) -> Result<(Files, Vec<Files>)> {
    let ours = own_operations(&book.operations);
    let main: &[&Transcribed] = &main.iter().copied().chain(&ours).collect::<Vec<_>>();
    let host = Meanings(&[]).of_host(&book.host)?;
    let plain = modules(target, book, main, With { as_blocks: &[], texts: &[], host: &host, named })?;
    let mut out = files(target, &plain, "");
    if annex.is_empty() {
        ensure!(layers.is_empty(), "a later text without an annex to go with");
        return Ok((out, vec![]));
    }
    let merged = annex::merge(main, annex)?;
    let namespace = format!("{}.AnnexB", target.namespace);
    let title = format!("{} with Annex B", target.title);
    let inner = Target { namespace: &namespace, title: &title };
    let parts: Vec<&Transcribed> = merged.parts.iter().collect();
    let with_annex =
        modules(&inner, book, &parts, With { as_blocks: &merged.as_blocks, texts: &[], host: &host, named })?;
    // The programs that another one can be in, by the name of their layer: `""` for the one with the annex.
    let mut around: BTreeMap<&str, Around> = BTreeMap::new();
    around.insert("", Around { modules: namespace.clone(), definitions: definitions_of(&with_annex) });
    let of_edition = Around { modules: target.namespace.to_string(), definitions: definitions_of(&plain) };
    out.extend(files(&inner, &only_changed(&of_edition, &namespace, ANNEX, with_annex), "AnnexB/"));
    // The corrections that a program asks for, by the name of its layer.
    let mut asked = BTreeMap::from([("", corrections::asked_for(&parts)?)]);
    let mut of_layers = Vec::new();
    let title = format!("{title} and the texts that came after it");
    // The grammar of modules of each layer, by its name, where it is not that of the edition.
    let mut of_modules: BTreeMap<&str, Definitions> = BTreeMap::new();
    // Each needs nothing of the others: what of it is not the same in the one around it is found behind that, in their order.
    let made = in_parallel(layers, |one| {
        let of_layer = || -> Result<(String, String, Modules, BTreeSet<String>, Definitions)> {
            // What the texts change is what the edition says, and the annex then changes that: `for (var x = 1 in y)` is one more alternative also of
            // a production that a text has another one for.
            let meanings = Meanings(&book.types);
            let of_edition = main.iter().chain(annex).map(|part| Part::new(None, (*part).clone()));
            let mut parts: Vec<Part> = of_edition.collect();
            parts.iter_mut().for_each(|part| meanings.put_in(&mut part.part));
            // Two texts can ask the host for the same.
            let mut host = meanings.of_host(&book.host)?;
            for asked in one.texts.iter().flat_map(|text| &text.host) {
                if !host.contains(asked) {
                    host.push(asked.clone());
                }
            }
            let declared = host.iter().map(|(_, header)| header.name.clone()).collect();
            later::merge(&mut parts, &one.texts, &declared)?;
            let (annexed, before): (Vec<Part>, Vec<Part>) =
                parts.into_iter().partition(|one| one.part.in_annex());
            let grammar = module_grammar(&before, &definitions_of(&plain))?;
            let merged = annex::merge(
                &before.iter().map(|one| &one.part).collect::<Vec<_>>(),
                &annexed.iter().map(|one| &one.part).collect::<Vec<_>>(),
            )?;
            let of = before.iter().chain(&annexed).map(|one| one.of.clone());
            // Those of the texts come last, in their order.
            let (theirs, ours): (Vec<_>, Vec<_>) =
                of.zip(&merged.parts).partition(|(of, _): &(Option<String>, _)| of.is_some());
            let (of, parts): (Vec<_>, Vec<_>) = ours.into_iter().chain(theirs).unzip();
            let namespace = format!("{namespace}.{}", one.layer.name);
            let target = Target { namespace: &namespace, title: &title };
            let with = With { as_blocks: &merged.as_blocks, texts: &of, host: &host, named };
            let whole = modules(&target, &one.book, &parts, with)?;
            // The corrections of its texts that only some profiles have. Those of the programs around it are listed there.
            let ours = corrections::asked_for(&parts)?;
            Ok((one.layer.modules()?, namespace, whole, ours, grammar))
        };
        of_layer().with_context(|| format!("in the layer {}", one.layer.name))
    });
    for (one, made) in layers.iter().zip(made) {
        let (own, namespace, whole, ours, grammar) = made?;
        let outer = &around[one.layer.outer().unwrap_or_default()];
        let own_corrections = &ours - &asked[one.layer.outer().unwrap_or_default()];
        let definitions = definitions_of(&whole);
        let changed = only_changed(outer, &own, LATER, whole);
        let mut files = files(&Target { namespace: &namespace, title: &title }, &changed, "");
        if !own_corrections.is_empty() {
            files.insert("Corrections.lean".to_string(), corrections::module(&namespace, &own_corrections));
        }
        // A layer with the grammar of the one that it is in uses that.
        let is_known =
            grammar.is_empty() || of_modules.get(one.layer.outer().unwrap_or_default()) == Some(&grammar);
        if !is_known {
            let doc = "The grammar of modules with the texts after the edition: Annex B does not apply to them, so it is the main text's with what these texts change.";
            let imports = vec![format!("{}.Productions", target.namespace)];
            let one_module =
                Module { imports, doc: doc.to_string(), definitions: grammar.clone(), ..Module::default() };
            let namespace = format!("{}.{}", target.namespace, one.layer.name);
            files.insert("ModuleGrammar.lean".to_string(), module(&one_module, &namespace));
        }
        of_modules.insert(&one.layer.name, grammar);
        asked.insert(&one.layer.name, ours);
        of_layers.push(files);
        around.insert(&one.layer.name, Around { modules: own, definitions });
    }
    Ok((out, of_layers))
}

/// The productions of these parts that are not those of the edition, whose definitions are `known`, with the table of all that a |Module| can have
/// in it and of those of the edition: nothing where they are all the edition's.
fn module_grammar(parts: &[Part], known: &Known) -> Result<Definitions> {
    let of_parts: Vec<&Transcribed> = parts.iter().map(|one| &one.part).collect();
    let named = named(&of_parts)?;
    let items = || of_parts.iter().flat_map(|part| &part.clauses).flat_map(|clause| &clause.items);
    // From |Module| down, and what a node has to cover, which no production names.
    let uses = instances::uses(&parts.iter().map(|one| one.part.clone()).collect::<Vec<_>>());
    let mut reached = BTreeSet::from(["Module".to_string()]);
    for item in items() {
        if let Item::Errors(_, errors) = item {
            errors.iter().for_each(|error| covers(error, &mut reached));
        }
    }
    let mut open: Vec<String> = reached.iter().cloned().collect();
    while let Some(within) = open.pop() {
        for (name, by) in &uses {
            if by.iter().any(|(parent, _)| *parent == within) && reached.insert(name.clone()) {
                open.push(name.clone());
            }
        }
    }
    let (mut out, mut names) = (Definitions::new(), Vec::new());
    for production in
        items().filter_map(|item| if let Item::Grammar(all) = item { Some(all) } else { None }).flatten()
    {
        let id = definition(&production.name);
        let mut one = Definitions::new();
        define(&id, "Production", "", &self::production(production, &named)?, &mut one);
        let is_changed = known.get(&id) != Some(&one[0].1);
        if !reached.contains(&production.name) && !known.contains_key(&id) {
            continue;
        }
        names.push(production.name.clone());
        if is_changed && reached.contains(&production.name) {
            out.extend(one);
        }
    }
    if !out.is_empty() {
        out.extend(production_table(&Tables { productions: names, ..Tables::default() }));
    }
    Ok(out)
}

/// The nonterminals that an early error rule asks a node to cover.
fn covers(rule: &Term, out: &mut BTreeSet<String>) {
    if let Term::Node("mustcover", parts) = rule {
        out.insert(parts[1].text().to_string());
    }
    rule.parts().iter().for_each(|part| covers(part, out));
}

/// A program that others are in: where its modules are, `Ecma.Gen.Es2026.AnnexB`, and what it defines.
struct Around {
    modules: String,
    definitions: Known,
}

/// The lookups that a table is for, each with an id, the column that is looked up and the one with the
/// value. The table's own id is for the first column and the one after it. Where a step names columns, the
/// id has their numbers: `table-x:2:3` (`columns`). Only a column without a value twice can be looked up, and only one whose cells are
/// values: not Lists, or what is to be calculated.
fn lookups(table: &Table) -> Vec<(String, usize, usize)> {
    let width = table.rows.first().map_or(0, |row| row.parts().len());
    let mut out = Vec::new();
    let unique = |column: usize| {
        let cells: Vec<&Term> = table.rows.iter().map(|row| &row.parts()[column]).collect();
        cells.iter().enumerate().all(|(i, cell)| !cells[..i].contains(cell))
    };
    let has_values = |column: usize| {
        table.rows.iter().all(|row| matches!(crate::lean::literal(&row.parts()[column]), Ok(Some(_))))
    };
    let second = 1.min(width.saturating_sub(1));
    if width > 0 && has_values(0) && has_values(second) {
        out.push((table.id.clone(), 0, second));
    }
    if !table.columns.is_empty() {
        for from in (0..width).filter(|&from| unique(from) && has_values(from)) {
            // Whether something is in the column, whatever stands beside it.
            let beside = (0..width).find(|&to| to != from && has_values(to)).unwrap_or(from);
            out.push((lookup(&table.id, &table.columns[from], None), from, beside));
            for to in (0..width).filter(|&to| to != from && has_values(to)) {
                out.push((lookup(&table.id, &table.columns[from], Some(&table.columns[to])), from, to));
            }
        }
    }
    out
}

/// A layer with its texts: all that its program has, those of the layers around it first, and the phrasebook with the words of all of them.
pub struct LayerTexts {
    pub layer: Layer,
    pub texts: Vec<Later>,
    pub book: Phrasebook,
}

/// The part that the operations of a phrasebook are, if it has any.
pub fn own_operations(clauses: &[Clause]) -> Option<Transcribed> {
    let clauses = clauses.to_vec();
    let (id, layout, words) = (OWN.to_string(), String::new(), Default::default());
    (!clauses.is_empty()).then(|| Transcribed { top: id.clone(), id, clauses, layout, words })
}

/// The id of that part.
pub const OWN: &str = "sec-own-operations";

/// Give the operations that a text leaves to an implementation the steps that ours has.
pub fn implement(parts: &mut [Transcribed], clauses: &[Clause]) -> Result<()> {
    for (id, item) in clauses.iter().flat_map(|clause| clause.items.iter().map(|item| (&clause.id, item))) {
        let Item::Algorithm(ours, steps) = item else { bail!("no operation in {id} of [implementation]") };
        let declared = parts.iter_mut().flat_map(|part| &mut part.clauses).filter(|clause| clause.id == *id);
        let found = declared.flat_map(|clause| &mut clause.items).find_map(|item| match item {
            Item::Algorithm(header, steps) if header == ours => Some(steps),
            _ => None,
        });
        let found = found.with_context(|| format!("{id} does not declare {}", file::show_header(ours)))?;
        ensure!(found.is_empty(), "the text has steps for {}", ours.name);
        found.clone_from(steps);
    }
    Ok(())
}

/// The text of each definition of a program, by its name.
type Known = BTreeMap<String, String>;

fn definitions_of(modules: &Modules) -> Known {
    let all = modules.values().flat_map(|one| &one.definitions);
    all.map(|(name, text)| (name.clone(), text.clone())).collect()
}

/// What the modules say of themselves that have only what is not the same as in the program before.
struct Docs {
    grammar: &'static str,
    clauses: &'static str,
    productions: &'static str,
    program: &'static str,
}

const ANNEX: Docs = Docs {
    grammar: "The productions that Annex B adds or changes.",
    clauses: "What Annex B adds to the clauses or changes in them.",
    productions: "The table of the productions with Annex B.",
    program: "The tables with Annex B.",
};

const LATER: Docs = Docs {
    grammar: "The productions that the texts after the edition add or change.",
    clauses: "What the texts after the edition change in its clauses.",
    productions: "The table of the productions with the texts after the edition.",
    program: "The tables with the texts after the edition.",
};

/// The definitions of `whole` that the program around it does not have, or that use one of those. `inner` is where its own modules are.
fn only_changed(outer: &Around, inner: &str, docs: Docs, whole: Modules) -> Modules {
    let known = &outer.definitions;
    let mut changed: HashSet<String> = HashSet::new();
    loop {
        let before = changed.len();
        for (name, text) in whole.values().flat_map(|one| &one.definitions) {
            if known.get(name) != Some(text) || mentions(text, &changed) {
                changed.insert(name.clone());
            }
        }
        if changed.len() == before {
            break;
        }
    }
    let mut out = Modules::new();
    for (path, one) in whole {
        // One module for what the clauses of the edition have now, and one for each part of a later text.
        let first = path.split('/').next().expect("a path has a first part");
        let path = if AMONG.contains(&first) { first.to_string() } else { path };
        let all = out.entry(path).or_default();
        all.definitions.extend(one.definitions.into_iter().filter(|(name, _)| changed.contains(name)));
        all.doc = one.doc;
    }
    out.retain(|path, one| AMONG.contains(&path.as_str()) || !one.definitions.is_empty());
    let notation = |module: &str| format!("Ecma.Notation.{module}");
    let ours = |module: &str| format!("{inner}.{}", module.replace('/', "."));
    let of_texts: Vec<String> = out.keys().filter(|path| path.contains('/')).map(|path| ours(path)).collect();
    for (path, one) in &mut out {
        let theirs = format!("{}.{path}", outer.modules);
        let (imports, doc) = match path.as_str() {
            "Grammar" => (vec![notation("Grammar")], docs.grammar),
            "Clauses" => (vec![notation("Program")], docs.clauses),
            "Productions" => (vec![theirs, ours("Grammar")], docs.productions),
            "Program" => {
                let first = vec![theirs, ours("Productions"), ours("Clauses")];
                (first.into_iter().chain(of_texts.clone()).collect(), docs.program)
            }
            // Of a later text: its own words are right.
            _ => (vec![notation("Program")], ""),
        };
        one.imports = imports;
        // Its tables are longer than those of the edition.
        if path == "Program" && !of_texts.is_empty() {
            one.options = vec!["maxRecDepth 100000".to_string()];
        }
        if !doc.is_empty() {
            one.doc = doc.to_string();
        }
    }
    out
}

/// The modules with what differs from the edition's own, one for all of its parts.
const AMONG: &[&str] = &["Grammar", "Clauses", "Productions", "Program"];

/// The parts with what they say of several things at once said of each, and with the tables and constants that their steps look something up in.
fn readied(target: &Target, book: &Phrasebook, parts: &[&Transcribed]) -> Result<Vec<Transcribed>> {
    let mut parts = families(parts);
    let rows = if target.is_of_the_web() { Rows::ByHeading } else { Rows::ByNumber };
    let headings = columns::numbered(&mut parts, &book.tables, rows)?;
    look_up(&mut parts)?;
    instances::put_in(&mut parts)?;
    Constants::of(&parts)?.with_headings(headings).put_in(&mut parts)?;
    Ok(parts)
}

/// What writes the Lean of some parts.
fn writer<'a>(target: &Target, book: &'a Phrasebook, parts: &[&'a Transcribed]) -> Result<Writer<'a>> {
    let alternatives = Alternatives::new(productions(parts))?;
    let mut shorthands = BTreeMap::new();
    let mut errors: BTreeMap<String, Vec<&Term>> = BTreeMap::new();
    for item in parts.iter().flat_map(|t| &t.clauses).flat_map(|c| &c.items) {
        match item {
            Item::Algorithm(header, steps) if header.kind == Kind::Shorthand => {
                let params: Vec<&str> = header.params.iter().map(|p| p.parts()[1].text()).collect();
                shorthands.insert(header.name.as_str(), (params, steps.as_slice()));
            }
            Item::Errors(productions, rules) => {
                for case in alternatives.cases(productions)? {
                    errors.entry(case.alternative).or_default().extend(rules);
                }
            }
            _ => {}
        }
    }
    Ok(Writer {
        shorthands,
        alternatives,
        errors,
        types: &book.types,
        on_symbols: on_symbols(parts),
        web: target.is_of_the_web(),
        within: Default::default(),
        scopes: Default::default(),
    })
}

/// What each algorithm of some parts calls, by its id, in the Lean that is generated for it.
pub fn calls(
    target: &Target,
    book: &Phrasebook,
    parts: &[&Transcribed],
) -> Result<BTreeMap<String, BTreeSet<Name>>> {
    let mut out = BTreeMap::new();
    for (header, code) in codes(target, book, parts)? {
        let mut called = BTreeSet::new();
        calls::of_lean(&code, &mut called);
        out.insert(alg_id(&header)?, called);
    }
    Ok(out)
}

/// The steps of each algorithm of some parts as they are in the Lean that is generated for it, with its header.
pub fn codes(target: &Target, book: &Phrasebook, parts: &[&Transcribed]) -> Result<Vec<(Header, Code)>> {
    let parts = readied(target, book, parts)?;
    let parts: Vec<&Transcribed> = parts.iter().collect();
    let writer = writer(target, book, &parts)?;
    let mut out = Vec::new();
    for item in parts.iter().flat_map(|part| &part.clauses).flat_map(|clause| &clause.items) {
        let Item::Algorithm(header, lines) = item else { continue };
        let code = writer.body_of(&header.name, lines).with_context(|| format!("in {}", header.name))?;
        out.push((header.clone(), code));
    }
    Ok(out)
}

/// A type that a text of the web says, as it is in generated Lean.
pub fn type_of(book: &Phrasebook, ty: &Term) -> Result<Code> {
    writer(&Target { namespace: "Web.", title: "" }, book, &[])?.ty(ty)
}

/// What a program is made of beside its parts.
#[derive(Clone, Copy)]
struct With<'a> {
    as_blocks: &'a [(String, String)],
    /// Of which later text each part is; without anything, all are the edition's.
    texts: &'a [Option<String>],
    /// The operations that the texts ask of the host in passing, each with its clause.
    host: &'a [(String, Header)],
    /// The intrinsic objects that other standards name.
    named: &'a BTreeSet<String>,
}

/// Check that no steps use a name for what it had before a loop with the same one: those of every algorithm and rule, and those that make the
/// value of a property.
fn check_loops(parts: &[&Transcribed]) -> Result<()> {
    let clauses = || parts.iter().flat_map(|part| &part.clauses);
    let operations = clauses().flat_map(|clause| &clause.items).filter_map(|item| match item {
        Item::Algorithm(header, _) if header.kind == Kind::Sdo => {
            Some((header.name.as_str(), &header.params[..]))
        }
        _ => None,
    });
    let params: BTreeMap<&str, &[Term]> = operations.collect();
    for clause in clauses() {
        let mut operation: &[Term] = &[];
        for item in &clause.items {
            let (params, lines) = match item {
                Item::Algorithm(header, lines) => {
                    operation = &header.params;
                    (operation, lines)
                }
                Item::Rules(name, _) => {
                    // Of “the MV of …” (§12.9.3.3) the text has rules only.
                    operation = params.get(name.as_str()).copied().unwrap_or_default();
                    continue;
                }
                Item::Rule(_, lines) => (operation, lines),
                Item::Property(_, _, lines) => (&[][..], lines),
                _ => continue,
            };
            loops::check(params, lines).with_context(|| format!("in clause {}", clause.id))?;
        }
    }
    Ok(())
}

/// Check that no step has `?` or `!` in front of an operation of the grammar that has no header: nothing says then that it returns a Completion Record, and a run
/// stops at the mark. Its value alone, as that of “the MV of …”, needs none.
fn check_marked(parts: &[&Transcribed]) -> Result<()> {
    let items = || parts.iter().flat_map(|part| &part.clauses).flat_map(|clause| &clause.items);
    let declared: BTreeSet<&str> = items()
        .filter_map(|item| match item {
            Item::Algorithm(header, _) if header.kind == Kind::Sdo => Some(header.name.as_str()),
            _ => None,
        })
        .collect();
    fn in_term<'a>(term: &'a Term, out: &mut BTreeSet<&'a str>) {
        if let Term::Node("try" | "bang", parts) = term
            && let Term::Node("sdo", of) = &parts[0]
        {
            out.insert(of[0].text());
        }
        term.parts().iter().for_each(|part| in_term(part, out));
    }
    fn in_lines<'a>(lines: &'a [Line], out: &mut BTreeSet<&'a str>) {
        for line in lines {
            in_term(&line.step, out);
            in_lines(&line.body, out);
        }
    }
    let mut marked = BTreeSet::new();
    for item in items() {
        if let Item::Algorithm(_, lines) | Item::Rule(_, lines) | Item::Property(_, _, lines) = item {
            in_lines(lines, &mut marked);
        }
    }
    let lacking: Vec<&str> = marked.difference(&declared).copied().collect();
    ensure!(
        lacking.is_empty(),
        "a step looks at the completion of an operation that has no header to say that it returns one: {}",
        lacking.join(", ")
    );
    Ok(())
}

/// The modules of a program.
fn modules(target: &Target, book: &Phrasebook, parts: &[&Transcribed], with: With) -> Result<Modules> {
    let parts = readied(target, book, parts)?;
    let parts: &[&Transcribed] = &parts.iter().collect::<Vec<_>>();
    let writer = writer(target, book, parts)?;
    check_loops(parts)?;
    check_marked(parts)?;
    // The texts of the web say in sentences what a thing has, each for the others too: `web missing` looks for a field that none of them names.
    if !writer.web {
        members::check(parts, &book.parents, &book.forms, &book.slots, &book.without)?;
    }
    let named = named(parts)?;
    let mut out = Modules::new();
    let mut tables = Tables { as_blocks: with.as_blocks.to_vec(), named, ..Tables::default() };
    let mut add = |directory: &str, id: &str, import: &str, doc: String, definitions: Definitions| {
        let path = beside(out.keys(), format!("{directory}/{}", module_of(id)));
        let module = Module { imports: vec![import.to_string()], doc, definitions, ..Module::default() };
        let is_new = out.insert(path.clone(), module).is_none();
        ensure!(is_new, "two parts have one module, {path}");
        Ok(format!("{}.{}", target.namespace, path.replace('/', ".")))
    };
    let mut grammars = Vec::new();
    let mut clauses = Vec::new();
    for (i, part) in parts.iter().enumerate() {
        let mut grammar = Definitions::new();
        let mut algorithms = Definitions::new();
        for clause in &part.clauses {
            clause_code(clause, &writer, &mut tables, &mut grammar, &mut algorithms)
                .with_context(|| format!("in clause {}", clause.id))?;
        }
        if !grammar.is_empty() {
            let doc = format!("Productions of `{}`.", part.id);
            grammars.push(add("Grammar", &part.id, "Ecma.Notation.Grammar", doc, grammar)?);
        }
        if !algorithms.is_empty() {
            let doc = match part.id.as_str() {
                OWN => {
                    "Operations of our own, for words of the standard whose meaning needs steps.".to_string()
                }
                id => format!("Algorithms, rules and early errors of `{id}`."),
            };
            let text = with.texts.get(i).and_then(Option::as_ref);
            // `ecma402/13` is in `Ecma402`: no program has two versions of a text.
            let name = |text: &String| module_of(text.split('/').next().unwrap_or_default());
            let directory = text.map_or("Clauses".to_string(), name);
            clauses.push(add(&directory, &part.id, "Ecma.Notation.Program", doc, algorithms)?);
        }
    }
    let mut host = Definitions::new();
    for (clause, header) in with.host {
        ensure!(!tables.algs.contains(&header.name), "{} is defined twice", header.name);
        let code = alg(&writer, clause, header, &header.name, false, atom(".hostDefined"))?;
        define(&definition(&header.name), "Alg", "", &code, &mut host);
        tables.algs.push(header.name.clone());
    }
    if !host.is_empty() {
        let doc = "Host-defined operations that the standard asks for in passing.".to_string();
        clauses.push(add("Clauses", "HostOperations", "Ecma.Notation.Program", doc, host)?);
    }
    declare_the_rest(&mut tables);
    let realm = realm::realm(parts, with.named)?;
    let simple = realm.as_ref().map_or(&[][..], |realm| realm.simple.as_slice());
    if !simple.is_empty() {
        let mut code = Definitions::new();
        for (id, clause) in simple {
            let fields = vec![
                ("id", name(id)),
                ("clause", name(clause)),
                ("kind", atom(".builtinFunction")),
                ("completion", boolean(true)),
                ("body", atom(".steps [.return_ 0x01 (.lit .undefined)]")),
            ];
            define(&definition(id), "Alg", "", &Code::Fields(fields), &mut code);
            tables.algs.push(id.clone());
        }
        let doc = "Functions whose steps the standard gives in a sentence.".to_string();
        clauses.push(add("Clauses", "SimpleFunctions", "Ecma.Notation.Program", doc, code)?);
    }
    // Only a language has a grammar.
    let grammar = !tables.productions.is_empty();
    if grammar {
        let mut imports = vec!["Ecma.Notation.NameMap".to_string()];
        imports.extend(grammars);
        let definitions = production_table(&tables);
        let doc = format!("The table of the productions of {}.", target.title);
        out.insert("Productions".to_string(), Module { imports, doc, definitions, ..Module::default() });
    }
    let mut imports = vec!["Ecma.Notation.Program".to_string()];
    if grammar {
        imports = vec![format!("{}.Productions", target.namespace)];
    }
    imports.extend(clauses);
    let definitions = program(target, book, &writer, &tables, realm.as_ref())?;
    let doc = format!("The tables of {}, and its program.", target.title);
    out.insert("Program".to_string(), Module { imports, doc, definitions, ..Module::default() });
    Ok(out)
}

/// The table of the well-known symbols, which is more than something to look up.
const SYMBOLS: &str = "table-well-known-symbols";

/// The definitions of one clause.
fn clause_code(
    clause: &Clause,
    writer: &Writer,
    tables: &mut Tables,
    grammar: &mut Definitions,
    out: &mut Definitions,
) -> Result<()> {
    let mut operation: Option<String> = None;
    let define = |id: &str, kind: &str, code: &Code, out: &mut Definitions| {
        define(&definition(id), kind, "", code, out);
    };
    for item in &clause.items {
        match item {
            Item::Grammar(productions) => {
                for p in productions {
                    // No nonterminal is in two grammars, so its name is enough.
                    ensure!(!tables.productions.contains(&p.name), "`{}` has two productions", p.name);
                    tables.productions.push(p.name.clone());
                    define(&p.name, "Production", &production(p, &tables.named)?, grammar);
                }
            }
            Item::Extension(..) => bail!("productions that extend others, outside an annex"),
            Item::Rules(name, facts) => {
                ensure!(facts.is_empty(), "rules that are for others, outside an annex");
                operation = Some(name.clone());
            }
            Item::Algorithm(header, lines) => {
                let at = || format!("in {}", header.name);
                match header.kind {
                    Kind::Shorthand => {}
                    Kind::Redefinition => bail!("steps for an operation of the main text, outside an annex"),
                    Kind::Sdo => {
                        operation = Some(header.name.clone());
                        if !lines.is_empty() {
                            let id = otherwise_id(&header.name);
                            let body = writer.body(lines).with_context(at)?;
                            define(
                                &id,
                                "Alg",
                                &alg(writer, &clause.id, header, &id, throws(lines), body)?,
                                out,
                            );
                        }
                        let new = Operation {
                            clause: clause.id.clone(),
                            header: header.clone(),
                            otherwise: !lines.is_empty(),
                        };
                        let old = tables.operations.insert(header.name.clone(), new);
                        ensure!(old.is_none(), "{} is declared twice", header.name);
                    }
                    _ => {
                        let id = alg_id(header)?;
                        let lines = &match header.kind {
                            Kind::Equation => calls_once(lines),
                            _ => with_result(header, lines),
                        };
                        ensure!(
                            header.returns.is_none() && header.kind != Kind::Function
                                || lines.is_empty()
                                || !can_end(lines),
                            "the steps of {} can end without a result",
                            header.name
                        );
                        let body = match (header.kind, lines.is_empty()) {
                            (Kind::Host | Kind::Implementation, true) => atom(".hostDefined"),
                            // The default steps of an implementation-defined operation are what this
                            // implementation does; a host can have other ones than the default.
                            (Kind::Host, false) if !untranscribed(lines) => {
                                apply(".hostDefault", vec![writer.lines(lines, &[]).with_context(at)?])
                            }
                            (_, true) => bail!("{} has no steps", header.name),
                            (_, false) => writer.body_of(&header.name, lines).with_context(at)?,
                        };
                        let code =
                            alg(writer, &clause.id, header, &id, throws(lines), body).with_context(at)?;
                        define(&id, "Alg", &code, out);
                        if let Some((of, _)) = &header.receiver {
                            let method = Method {
                                owner: owner_of(of)?,
                                name: header.name.trim_matches(['[', ']']).to_string(),
                                alg: id.clone(),
                            };
                            match header.kind {
                                Kind::Internal => tables.internal.push(method),
                                _ => tables.methods.push(method),
                            }
                        }
                        ensure!(!tables.algs.contains(&id), "{id} is defined twice");
                        match header.kind {
                            Kind::Definition => tables.fills.push(id),
                            _ => tables.algs.push(id),
                        }
                    }
                }
            }
            Item::Rule(productions, lines) => {
                let operation = operation.clone().context("a rule before its operation")?;
                let cases = writer.alternatives.cases(productions)?;
                let id = cases.first().context("a rule for nothing")?.id_of(&operation);
                let body = writer.body(lines).with_context(|| format!("in {id}"))?;
                define(&id, "Body", &body, out);
                let steps = Definition { clause: clause.id.clone(), id };
                tables.rules.push(Rule { operation, cases, steps });
            }
            Item::Errors(productions, errors) => {
                let cases = writer.alternatives.cases(productions)?;
                let mut id = cases.first().context("early errors for nothing")?.id_of("EarlyErrors");
                // A clause can give more rules for the same alternative.
                while tables.errors.values().flatten().any(|(_, known)| known.id == id) {
                    id.push('\'');
                }
                let numbered = |e: &Term| with_parameters(e, productions, &writer.alternatives);
                let rules = errors.iter().map(|e| writer.early(&numbered(e)?)).collect::<Result<Vec<_>>>()?;
                define(&id, "List EarlyRule", &Code::List(rules.concat()), out);
                for case in cases {
                    let rules = Definition { clause: clause.id.clone(), id: id.clone() };
                    tables.errors.entry(case.alternative.clone()).or_default().push((case, rules));
                }
            }
            // The realm's tables are made from all of them (`realm.rs`).
            Item::Defaults(..) | Item::Object(..) | Item::Property(..) => {}
            // Their values are in the steps already.
            Item::Constants(..) | Item::Closure(_) => {}
            Item::Members(members) => {
                for member in &members.all {
                    let steps = first_value(clause, writer, members, member)?;
                    if let Some((id, code)) = &steps {
                        ensure!(!tables.algs.contains(id), "{id} is defined twice");
                        define(id, "Alg", code, out);
                        tables.algs.push(id.clone());
                    }
                    let steps = steps.map(|(id, _)| id);
                    let code = member_code(writer, members.kind, member, steps.as_deref())?;
                    tables.members.entry(members.of.clone()).or_default().push(code);
                }
                if members.kind == "slots" {
                    let names =
                        members.all.iter().map(|member| member.parts()[0].parts()[0].text().to_string());
                    tables.slots.push((members.of.clone(), names.collect()));
                }
            }
            Item::Abstract(of, methods) => {
                let known = tables.abstracts.entry(of.clone()).or_default();
                known.extend(methods.iter().map(|header| header.name.clone()));
            }
            Item::Table(table) if table.id == SYMBOLS => {
                for row in &table.rows {
                    let [Term::Node("intrinsic", symbol), Term::Node("string", description)] = row.parts()
                    else {
                        bail!("not a well-known symbol: {row:?}")
                    };
                    ensure!(symbol == description, "a symbol whose description is not its name: {row:?}");
                    tables.symbols.push(symbol[0].text().to_string());
                }
            }
            // What steps look up in it comes after this.
            Item::Table(_) => {}
        }
        for (table, (id, from, to)) in item
            .table()
            .into_iter()
            .filter(|table| table.id != SYMBOLS)
            .flat_map(|table| lookups(table).into_iter().map(move |lookup| (table, lookup)))
        {
            let cell = |cell: &Term| match writer.expr(cell)? {
                Code::Apply(head, args) if head == ".lit" => Ok(args[0].flat(false)),
                _ => bail!("not a value: {cell:?}"),
            };
            let row = |row: &Term| {
                let (from, to) = (cell(&row.parts()[from])?, cell(&row.parts()[to])?);
                Ok(atom(format!("({from}, {to})")))
            };
            let rows = table.rows.iter().map(row).collect::<Result<_>>()?;
            define(&id, "List (Lit × Lit)", &Code::List(rows), out);
            tables.tables.push(id);
        }
    }
    Ok(())
}

/// The algorithm that gives a member the value that it has at first, when no literal says it: “a list, initially empty” has a new one each time.
fn first_value(
    clause: &Clause,
    writer: &Writer,
    members: &Members,
    member: &Term,
) -> Result<Option<(String, Code)>> {
    let [called, Term::Node("tdefault", parts), _] = member.parts() else { return Ok(None) };
    if matches!(crate::lean::literal(&parts[1]), Ok(Some(_))) {
        return Ok(None);
    }
    let id = format!("the first {} of {}", called.parts()[0].text(), members.of);
    let body = writer.body_of(&id, &[Line::of(Term::node("return", vec![parts[1].clone()]))])?;
    let mut fields = vec![("id", name(&id)), ("clause", name(&clause.id))];
    fields.extend(quantities(writer));
    fields.push(("body", body));
    Ok(Some((id, Code::Fields(fields))))
}

/// The standards of the web have Numbers and mathematical values together, “If _options_["quota"] is less than 0” with a `double` of Web IDL, and each of their algorithms says so (spec 011 FR16).
fn quantities(writer: &Writer) -> Option<(&'static str, Code)> {
    writer.web.then(|| ("quantities", boolean(true)))
}

/// A member of a Record, an object or an interface. `steps` is the algorithm that gives its first value, when it has one.
fn member_code(writer: &Writer, kind: &str, member: &Term, steps: Option<&str>) -> Result<Code> {
    let [called, of, only] = member.parts() else { bail!("not a member: {member:?}") };
    let mut fields = vec![("name", name(called.parts()[0].text()))];
    if !of.is("tany") {
        fields.push(("type", writer.ty(of)?));
    }
    if let Some(steps) = steps {
        fields.push(("steps", apply("some", vec![name(steps)])));
    } else if let Term::Node("tdefault", parts) = of {
        let value =
            crate::lean::literal(&parts[1])?.with_context(|| format!("not a value: {:?}", parts[1]))?;
        fields.push(("default", apply("some", vec![value])));
    }
    if let Term::Node("tfrom", parts) = of {
        fields.push(("atLeast", apply("some", vec![name(parts[1].text())])));
    }
    if !only.parts().is_empty() {
        fields
            .push(("only", Code::List(only.parts().iter().map(|one| name(one.parts()[0].text())).collect())));
    }
    if kind == "optional properties" {
        fields.push(("optional", boolean(true)));
    }
    Ok(Code::Fields(fields))
}

/// The steps of a built-in function, with the result that a sentence after them gives.
fn with_result(header: &Header, lines: &[Line]) -> Vec<Line> {
    let results = header.facts.iter().filter(|fact| fact.parts()[0].text() == "result");
    let results = results.map(|fact| Line::of(Term::node("return", fact.parts()[1].parts().to_vec())));
    lines.iter().cloned().chain(results).collect()
}

/// Whether steps can return a throw completion: by a `?`, or by “throw a …”. The steps of a closure in them are its own.
fn throws(lines: &[Line]) -> bool {
    fn step(term: &Term) -> bool {
        match term {
            Term::Node("try" | "throw", _) => true,
            Term::Node("closure" | "jobclosure", _) => false,
            term => term.parts().iter().any(step),
        }
    }
    let is_closure = |line: &Line| match &line.step {
        Term::Node("let" | "set" | "return", parts) => {
            parts.last().is_some_and(|value| matches!(value, Term::Node("closure" | "jobclosure", _)))
        }
        _ => false,
    };
    lines.iter().any(|line| step(&line.step) || !is_closure(line) && throws(&line.body))
}

/// The operations that have a parameter for a grammar symbol.
fn on_symbols<'a>(parts: &[&'a Transcribed]) -> BTreeSet<&'a str> {
    let symbol = |param: &Term| {
        let of = &param.parts()[2];
        of.is("tname") && matches!(of.parts()[0].text(), "grammar symbol" | "nonterminal")
    };
    let items = parts.iter().flat_map(|part| &part.clauses).flat_map(|clause| &clause.items);
    let of_these = items.filter_map(|item| match item {
        Item::Algorithm(header, _) if header.params.iter().any(symbol) => Some(header.name.as_str()),
        _ => None,
    });
    // Also where ECMA-262 is another text (HTML §8.1.8.1: “_body_ is not parsable as FunctionBody”).
    of_these.chain(["ParseText"]).collect()
}

/// The steps of an equation with each call that it has more than once in front of them: the functions that equations define are functions
/// of numbers, so that the same call has the same value.
fn calls_once(steps: &[Line]) -> Vec<Line> {
    fn calls<'a>(term: &'a Term, out: &mut Vec<&'a Term>) {
        if term.is("call") {
            out.push(term);
        } else {
            term.parts().iter().for_each(|part| calls(part, out));
        }
    }
    fn named(term: &Term, twice: &[Term]) -> Term {
        if let Some(i) = twice.iter().position(|call| call == term) {
            return Term::node("var", vec![Term::word(value_of(i))]);
        }
        match term {
            Term::Node(head, parts) => {
                Term::Node(head, parts.iter().map(|part| named(part, twice)).collect())
            }
            Term::List(parts) => Term::List(parts.iter().map(|part| named(part, twice)).collect()),
            Term::Word(_) | Term::Meta(_) => term.clone(),
        }
    }
    let mut all = Vec::new();
    steps.iter().for_each(|line| calls(&line.step, &mut all));
    let mut twice: Vec<Term> = Vec::new();
    for (i, call) in all.iter().enumerate() {
        if all[..i].contains(call) && !twice.contains(call) {
            twice.push((*call).clone());
        }
    }
    let values = twice.iter().enumerate();
    let values =
        values.map(|(i, call)| Line::of(Term::node("let", vec![Term::word(value_of(i)), call.clone()])));
    values.chain(steps.iter().map(|line| Line::of(named(&line.step, &twice)))).collect()
}

/// The name of a value that an equation has several times.
fn value_of(i: usize) -> String {
    format!("value{}", i + 1)
}

/// Whether the steps can come to their end without a result.
fn can_end(lines: &[Line]) -> bool {
    fn step(term: &Term) -> bool {
        match term {
            Term::Node("return" | "throw" | "jumpto", _) => false,
            // “Assert: This step is never reached.” (HTML §6.8.7)
            Term::Node("assert", parts) => {
                let is_reached = |c: &Term| c.is("pred") && c.parts()[0].text() == "isReached";
                !(parts[0].is("not") && is_reached(&parts[0].parts()[0]))
            }
            Term::Node("steps", steps) => steps[0].parts().last().is_none_or(step),
            Term::Node("ifthenelse", parts) => step(&parts[1]) || step(&parts[2]),
            _ => true,
        }
    }
    let Some((_, before)) = lines.split_last() else { return true };
    // In the order of the branches, where a correction has put one between two.
    let chained: Vec<&Line> = in_chains(lines).into_iter().map(|(_, line)| line).collect();
    let Some((last, in_front)) = chained.split_last() else { return true };
    let branch = |line: &Line| match (&line.step, line.step.parts()) {
        (Term::Node("ifthen" | "elseifthen", _), [_, then]) | (Term::Node("elsedo", _), [then]) => step(then),
        (Term::Node("ifgoeson" | "elseifgoeson", _), [_, then]) => step(then) && can_end(&line.body),
        _ => can_end(&line.body),
    };
    match &last.step {
        // A loop without an end goes on until it returns. A table has a case for every type.
        Term::Node("repeat" | "bytype" | UNTRANSCRIBED, _) => false,
        Term::Node(SEVERAL | FOLLOWING | "parts" | "goeson" | "landing", _) => can_end(&last.body),
        // Defaults are given before the first step.
        Term::Node(BEFORE, _) => can_end(before),
        // A note after the last step does nothing.
        Term::Node("note", _) => can_end(before),
        Term::Node("else" | "elsedo", _) => {
            let chain = in_front.iter().copied().rev();
            let first = |line: &&Line| matches!(line.step, Term::Node("if" | "ifthen" | "ifgoeson", _));
            let more = chain.clone().position(|line| first(&line)).map_or(0, |at| at + 1);
            branch(last) || chain.take(more).any(branch)
        }
        other => step(other),
    }
}

/// “This production has a [Yield] parameter”, with the parameter's position among those of the
/// production: a Parse Node knows its parameters by number.
fn with_parameters(term: &Term, productions: &[Production], all: &Alternatives) -> Result<Term> {
    let each = |parts: &[Term]| -> Result<Vec<Term>> {
        parts.iter().map(|part| with_parameters(part, productions, all)).collect()
    };
    Ok(match term {
        Term::Node("pred", parts)
            if parts[0].text() == "hasParameter" && !parts[1].parts()[0].is("symbol") =>
        {
            let [Term::Node("enum", param)] = parts[1].parts() else { bail!("not a parameter: {term:?}") };
            let at = all.parameter(productions, param[0].text())?;
            let args = vec![Term::node("node", vec![]), Term::node("math", vec![Term::word(at.to_string())])];
            Term::node("pred", vec![parts[0].clone(), Term::List(args)])
        }
        Term::Node(head, parts) => Term::Node(head, each(parts)?),
        Term::List(parts) => Term::List(each(parts)?),
        Term::Word(_) | Term::Meta(_) => term.clone(),
    })
}

/// A header for the operations that have rules and no clause that declares them: `MV`, whose text
/// says what it is in passing (§12.9.3).
fn declare_the_rest(tables: &mut Tables) {
    for rule in &tables.rules {
        let new = || Operation {
            clause: rule.steps.clause.clone(),
            header: Header {
                kind: Kind::Sdo,
                name: rule.operation.clone(),
                params: vec![],
                returns: None,
                receiver: None,
                skip_return_checks: false,
                facts: vec![],
            },
            otherwise: false,
        };
        tables.operations.entry(rule.operation.clone()).or_insert_with(new);
    }
}
/// The definition of an operation for the alternatives without a rule.
fn otherwise_id(operation: &str) -> String {
    format!("{operation}@otherwise")
}

/// What a method belongs to: the schema or the kind of object, by its name.
fn owner_of(of: &Term) -> Result<String> {
    match of {
        Term::Node("tname", parts) => Ok(parts[0].text().replace("builtin function", "built-in function")),
        _ => bail!("a method of {of:?}"),
    }
}

/// The id of an algorithm: a method's has its owner in front, and a built-in function's is between
/// percent signs as an intrinsic's name is, because `Set` is an abstract operation and a constructor.
pub fn alg_id(header: &Header) -> Result<String> {
    match (&header.receiver, header.kind) {
        // `%TypedArray%.from` is `%TypedArray.from%`, as the intrinsic would be called.
        (_, Kind::Function) => Ok(format!("%{}%", header.name.replace('%', ""))),
        (Some((of, _)), _) => Ok(format!("{}.{}", owner_of(of)?, header.name)),
        (None, _) => Ok(header.name.clone()),
    }
}

/// An algorithm with its header. Where that says nothing of a result, `throws` says whether the steps give a Completion Record all the same.
fn alg(writer: &Writer, clause: &str, header: &Header, id: &str, throws: bool, body: Code) -> Result<Code> {
    let mut fields = vec![("id", name(id)), ("clause", name(clause))];
    match (&header.receiver, header.kind) {
        (Some((of, alias)), kind) => {
            let head = if kind == Kind::Internal { ".internalMethod" } else { ".method" };
            let method = header.name.trim_matches(['[', ']']);
            fields.push(("kind", apply(head, vec![name(&owner_of(of)?), name(method)])));
            if let Some(alias) = alias {
                fields.push(("receiver", apply("some", vec![name(alias)])));
            }
        }
        (None, Kind::Function) => fields.push(("kind", atom(".builtinFunction"))),
        _ => {}
    }
    fields.extend(signature(writer, header)?);
    // In the texts of the web an exception goes on by itself (Web IDL §2.6.2), and their calls have no `?`.
    if throws && !writer.web && header.returns.is_none() && !returns_completion(header) {
        fields.push(("completion", boolean(true)));
    }
    if header.skip_return_checks {
        fields.push(("skipReturnChecks", boolean(true)));
    }
    fields.extend(quantities(writer));
    fields.push(("body", body));
    Ok(Code::Fields(fields))
}

/// The fields of a header that algorithms and syntax-directed operations share.
fn signature(writer: &Writer, header: &Header) -> Result<Vec<(&'static str, Code)>> {
    let mut fields = Vec::new();
    if !header.params.is_empty() {
        let params = header.params.iter().map(|p| writer.param(p)).collect::<Result<_>>()?;
        fields.push(("params", Code::List(params)));
    }
    if let Some(returns) = &header.returns {
        fields.push(("returns", writer.ty(returns)?));
    }
    if returns_completion(header) {
        fields.push(("completion", boolean(true)));
    }
    Ok(fields)
}

/// Whether an algorithm is declared to return a Completion Record (§5.2.4.4).
pub fn returns_completion(header: &Header) -> bool {
    match &header.returns {
        Some(returns) => is_completion(returns),
        None => header.kind == Kind::Function,
    }
}

/// Whether a type is that of Completion Records: `normal(List) | throw`.
pub fn is_completion(t: &Term) -> bool {
    match t {
        Term::Node("tcompletion", _) => true,
        Term::Node("tname", parts) => parts[0].text() == "Completion Record",
        Term::Node("teither", parts) => parts[0].parts().iter().any(is_completion),
        _ => false,
    }
}

/// A table that lists definitions by their own names.
fn listed(ids: &[String]) -> Code {
    table(ids.iter().map(|id| (id.clone(), atom(definition(id)))).collect())
}

fn production_table(tables: &Tables) -> Definitions {
    let mut out = Definitions::new();
    let doc = "The productions, by nonterminal.";
    define("productions", "NameMap Production", doc, &listed(&tables.productions), &mut out);
    out
}

/// The tables but that of the productions, and the program.
fn program(
    target: &Target,
    book: &Phrasebook,
    writer: &Writer,
    tables: &Tables,
    realm: Option<&Realm>,
) -> Result<Definitions> {
    let mut out = Definitions::new();
    define("algs", "NameMap Alg", "The algorithms, by id.", &listed(&tables.algs), &mut out);
    operations(writer, tables, &mut out)?;
    let errors = tables.errors.iter().map(|(alternative, cases)| {
        let cases = cases.iter().map(|(case, rules)| {
            let mut fields = vec![("clause", name(&rules.clause))];
            fields.extend(case.optionals_field());
            fields.push(("rules", atom(definition(&rules.id))));
            Code::Fields(fields)
        });
        (alternative.clone(), Code::List(cases.collect()))
    });
    let doc = "The early error rules, by alternative.";
    define("earlyErrors", "NameMap (List EarlyCase)", doc, &table(errors.collect()), &mut out);
    let grouped = |methods: &[Method]| {
        let mut owners: BTreeMap<String, Vec<Code>> = BTreeMap::new();
        for method in methods {
            let pair = format!("({}, {})", name(&method.name).flat(false), name(&method.alg).flat(false));
            owners.entry(method.owner.clone()).or_default().push(atom(pair));
        }
        owners
    };
    let schemas = grouped(&tables.methods).into_iter().map(|(owner, methods)| {
        let mut fields = vec![("id", name(&owner))];
        if let Some((_, parent)) = book.parents.iter().find(|(child, _)| *child == owner) {
            fields.push(("parent", apply("some", vec![name(parent)])));
        }
        fields.push(("methods", Code::List(methods)));
        (owner, Code::Fields(fields))
    });
    let doc = "The schemas of Records that have methods.";
    define("schemas", "NameMap Schema", doc, &table(schemas.collect()), &mut out);
    let objects = grouped(&tables.internal).into_iter().map(|(owner, methods)| (owner, Code::List(methods)));
    let doc = "The internal methods of each kind of object.";
    define("objects", "NameMap (List (Name × Name))", doc, &table(objects.collect()), &mut out);
    let doc = "The tables that algorithms look something up in, by their ids.";
    define("tables", "NameMap (List (Lit × Lit))", doc, &listed(&tables.tables), &mut out);
    let members = tables.members.iter().map(|(of, all)| (of.clone(), Code::List(all.clone())));
    let doc = "What the Records of a schema, the objects of a kind, properties, execution contexts and interfaces have.";
    define("members", "NameMap (List Member)", doc, &table(members.collect()), &mut out);
    let abstracts = tables.abstracts.iter();
    let abstracts =
        abstracts.map(|(of, all)| (of.clone(), Code::List(all.iter().map(|one| name(one)).collect())));
    let doc = "The abstract methods of the Records of a schema.";
    define("abstractMethods", "NameMap (List Name)", doc, &table(abstracts.collect()), &mut out);
    let slots = tables
        .slots
        .iter()
        .chain(&book.slots)
        .map(|(kind, slots)| (kind.clone(), Code::List(slots.iter().map(|slot| name(slot)).collect())));
    let doc = "The internal slots that objects of a kind are created with.";
    define("slots", "NameMap (List Name)", doc, &table(slots.collect()), &mut out);
    if let Some(realm) = realm {
        let doc = "The well-known intrinsic objects, by name.";
        define("intrinsics", "NameMap Intrinsic", doc, &realm.intrinsics, &mut out);
        let doc = "The properties of the global object.";
        define("globals", "List PropertyDef", doc, &realm.globals, &mut out);
        let symbols = Code::List(tables.symbols.iter().map(|s| name(s)).collect());
        define("symbols", "List Name", "The well-known symbols.", &symbols, &mut out);
    }
    let doc = format!("{}: what is transcribed of it.", target.title);
    let mut fields =
        "algs, sdos, earlyErrors, schemas, objects, slots, tables, members, abstractMethods".to_string();
    if !tables.productions.is_empty() {
        fields = format!("productions, {fields}");
    }
    if realm.is_some() {
        fields += ", symbols,\n    intrinsics, globals";
    }
    if !tables.as_blocks.is_empty() {
        let doc = "Alternatives that are processed as another one, with a block in it.";
        let pairs = tables.as_blocks.iter().map(|(a, b)| (a.clone(), name(b))).collect();
        define("asBlocks", "NameMap Name", doc, &table(pairs), &mut out);
        fields += ", asBlocks";
    }
    if !tables.fills.is_empty() {
        let doc = "Definitions of host-defined operations that another standard declares.";
        let fills = tables.fills.iter().map(|id| atom(definition(id))).collect();
        define("fills", "List Alg", doc, &Code::List(fills), &mut out);
        fields += ", fills";
    }
    let fields = atom(format!("{{ {fields} }}"));
    define("program", "Program", &doc, &fields, &mut out);
    Ok(out)
}

/// A definition for each syntax-directed operation, and their table.
fn operations(writer: &Writer, tables: &Tables, out: &mut Definitions) -> Result<()> {
    // The rules of an operation for an alternative, each with its case and its clause.
    type Rules<'a> = Vec<(&'a Case, &'a str, Code)>;
    let mut rules: BTreeMap<&str, BTreeMap<&str, Rules>> = BTreeMap::new();
    for rule in &tables.rules {
        let operation = tables.operations.get(&rule.operation);
        let operation = operation.with_context(|| format!("no clause declares {}", rule.operation))?;
        let body = atom(definition(&rule.steps.id));
        // The header of a syntax-directed operation says what it gives.
        let alg = alg(writer, &rule.steps.clause, &operation.header, &rule.steps.id, false, body)?;
        for case in &rule.cases {
            let mut fields: Vec<_> = case.optionals_field().into_iter().collect();
            fields.push(("alg", alg.clone()));
            let known = rules.entry(&rule.operation).or_default().entry(&case.alternative).or_default();
            if let Some((_, other, _)) = known.iter().find(|(other, ..)| other.optionals == case.optionals) {
                let (operation, alternative, clause) =
                    (&rule.operation, &case.alternative, &rule.steps.clause);
                bail!("{operation} has two rules for {alternative}, in {other} and in {clause}");
            }
            known.push((case, &rule.steps.clause, Code::Fields(fields)));
        }
    }
    let mut entries = Vec::new();
    for (id, operation) in &tables.operations {
        let rules = rules.remove(id.as_str()).unwrap_or_default();
        let rules = rules.into_iter().map(|(alternative, cases)| {
            (alternative.to_string(), Code::List(cases.into_iter().map(|(.., code)| code).collect()))
        });
        let mut fields = vec![("id", name(id)), ("clause", name(&operation.clause))];
        fields.extend(signature(writer, &operation.header)?);
        fields.push(("rules", table(rules.collect())));
        if operation.otherwise {
            fields.push(("otherwise", apply("some", vec![atom(definition(&otherwise_id(id)))])));
        }
        let definition = definition(&format!("sdo {id}"));
        define(&definition, "Sdo", "", &Code::Fields(fields), out);
        entries.push((id.clone(), atom(definition)));
    }
    define("sdos", "NameMap Sdo", "The syntax-directed operations, by name.", &table(entries), out);
    Ok(())
}
