//! What the steps of the web's texts call, and what defines it (spec 004 FR25).
//!
//! A call counts when it leads to something that somebody has to read: a unit of a text, or a helper of ours, which has a second reader too.
//! An operation that the host has is what a text says of it: its phrasebook declares it under `[host]` with the definition that asks for it, and
//! a module of `lean/Web/` has it in a list with its name in front (`Web.own`, `Web.Indexes.own`, `Web.Assembly.own`). What is called and defined nowhere is
//! `operations:<name>` in the uses of a unit, so that nothing that calls it is closed, and is listed in `missing.txt`: so is one that is only declared.

use super::*;
use crate::calls::{self, Defined, Name, Sort};
use crate::clauses::names_in;
use crate::layout::all_steps;
use units::marks::{self, Readings};

/// How the name of a step begins that is left out, which a run stops at (`stop_where_left_out`).
pub const LEFT_OUT_AT: &str = "the steps of ";

/// An operation of ours, beside a definition or for a page. It is no unit, and a second agent reads it all the same: what calls it waits for that.
pub struct Helper {
    pub text: String,
    pub shown: String,
    called: BTreeSet<Name>,
    pub is_read: bool,
    /// Whether some of its steps are left out.
    pub leaves_out: bool,
}

impl Helper {
    /// What `readings.txt` calls it.
    pub fn line(name: &str) -> String {
        format!("helper:{name}")
    }

    /// The operation that such a line names.
    pub fn named(line: &str) -> Option<Name> {
        line.strip_prefix("helper:").map(|name| (Sort::Operation, name.to_string()))
    }

    pub fn number(&self) -> u64 {
        marks::number_of(&self.shown)
    }
}

/// What defines the names that steps call.
pub struct Names<'a> {
    /// What each algorithm calls, by its text and its name there.
    calls: BTreeMap<&'a str, BTreeMap<String, BTreeSet<Name>>>,
    pub helpers: BTreeMap<String, Helper>,
    /// The unit that defines each operation of the web's texts.
    defined: BTreeMap<String, String>,
    /// The algorithms that the texts give objects as an internal method of their own, `set object.[[PullSteps]] = algorithm "…"` (Streams §4.5.4), by its name.
    methods: BTreeMap<String, BTreeSet<String>>,
    /// The unit that each table of the web's texts is, or none for one that is put together from many places of a page.
    tables: BTreeMap<String, Option<String>>,
    /// The text that declares each operation of the host, whether a module has it or not.
    declared: BTreeMap<String, String>,
    language: &'a Defined,
}

/// What some calls rest on.
#[derive(Default)]
pub struct Rests {
    pub uses: BTreeSet<String>,
    /// Whether a helper among them has no second reader yet, and whether one leaves steps out.
    pub is_unread: bool,
    pub leaves_out: bool,
}

/// An operation that no steps call.
pub struct Uncalled {
    pub name: String,
    /// The unit that defines it, or the helper that it is.
    pub unit: String,
    /// Whether somebody has to say who calls it. That goes for what stands under no name of its own, and for a definition that words link to and whose links
    /// are all in words that are written. A link in words that nobody has written yet becomes a call, and a definition without a link is there for others.
    pub is_loose: bool,
}

/// Whether only steps can call an algorithm. A program calls the members of an interface, whoever makes an object gives it its state (`initial X`), and
/// ECMA-262 calls what it leaves to a host.
fn is_for_steps(header: &Header) -> bool {
    header.kind == Kind::Operation && !header.name.contains(['.', ' '])
}

/// Whether some steps are left out.
pub fn leaves_out(lines: &[Line]) -> bool {
    lines.iter().any(|line| line.step.is(UNTRANSCRIBED) || leaves_out(&line.body))
}

/// Whether an entry with an algorithm is made from a sentence, which stands somewhere in the text.
fn is_of_a_sentence(entry: &Entry) -> bool {
    !matches!(entry.source, Source::Clause | Source::Helper | Source::Own) && algorithm(entry).is_some()
}

/// The algorithm of an entry.
fn algorithm(entry: &Entry) -> Option<(&Header, &[Line])> {
    match entry.clause.items.as_slice() {
        [Item::Algorithm(header, lines)] => Some((header, lines)),
        _ => None,
    }
}

/// The algorithms that some steps give objects as their internal methods: “Each controller class defines three internal methods” (Streams §4.5.4). A step can do it on the line of a condition.
fn methods_in(lines: &[Line], out: &mut BTreeMap<String, BTreeSet<String>>) {
    let mut open = Vec::new();
    all_steps(lines, &mut open);
    while let Some(term) = open.pop() {
        if let Term::Node("set", parts) = &term
            && let (Term::Node("field", of), Term::Node("algorithm", name)) = (&parts[0], &parts[1])
        {
            out.entry(of[1].text().to_string()).or_default().insert(name[0].text().to_string());
        }
        open.extend(term.parts().iter().cloned());
    }
}

/// What the modules of the host have, all in one: the operations stand in lists there, `(n%"NextWork", nextWork)`. A test has none.
pub fn of_the_host(root: &Path) -> Result<String> {
    let mut out = String::new();
    for directory in
        ["lean/Web", "lean/Web/Assembly", "lean/Web/Gpu", "lean/Web/Idl"].map(|name| root.join(name))
    {
        if !asked::known::is_dir(&directory) {
            asked::entries(&directory).err();
            continue;
        }
        let paths = asked::entries(&directory).with_context(|| directory.display().to_string())?;
        let is_one = |path: &&PathBuf| {
            let name = path.file_name().unwrap_or_default().to_string_lossy();
            name.ends_with(".lean") && !name.ends_with("Test.lean")
        };
        for path in paths.iter().filter(is_one) {
            out.push_str(&asked::read(path).with_context(|| format!("reading {}", path.display()))?);
        }
    }
    Ok(out)
}

/// Every name in the modules of the host, `n%"name"`, and in the one that makes the realm and its settings: algorithms, fields and enums.
pub fn named_by_the_host(root: &Path) -> Result<BTreeSet<String>> {
    let mut text = of_the_host(root)?;
    let program = root.join("lean/Run/Interfaces.lean");
    if asked::is_file(&program) {
        text.push_str(&asked::read(&program)?);
    }
    Ok(text.split("n%\"").skip(1).filter_map(|rest| Some(rest.split_once('"')?.0.to_string())).collect())
}

impl<'a> Names<'a> {
    pub fn of(library: &'a Library, root: &Path) -> Result<Names<'a>> {
        let calls = in_parallel(&library.webs, |web| web.calls().with_context(|| format!("in {}", web.name)));
        let calls = calls.into_iter().collect::<Result<Vec<_>>>()?;
        let calls: BTreeMap<_, _> = library.webs.iter().map(|web| web.name.as_str()).zip(calls).collect();
        let ops = of_the_host(root)?;
        // The entries of each text, and of each that has no steps in it the unit that it is about: for that somebody goes through all that the text says.
        let entries = in_parallel(&library.webs, |web| -> Result<Vec<Entry>> {
            Ok(web.sections()?.into_iter().flat_map(|section| section.entries).collect())
        });
        let entries = entries.into_iter().collect::<Result<Vec<_>>>()?;
        let asked: Vec<(&Standard, &Entry)> = library
            .webs
            .iter()
            .zip(&entries)
            .filter_map(|(web, entries)| Some((web.standard.as_ref()?, entries)))
            .flat_map(|(page, entries)| entries.iter().map(move |entry| (page, entry)))
            .filter(|(_, entry)| is_of_a_sentence(entry))
            .collect();
        let units = in_parallel(&asked, |(page, entry)| outside::unit_of(page, entry));
        let mut units = units.into_iter();
        let (mut helpers, mut defined, mut declared) = (BTreeMap::new(), BTreeMap::new(), BTreeMap::new());
        let mut tables = BTreeMap::new();
        let mut methods = BTreeMap::new();
        // What stands as steps in a text comes before what a sentence of another one says.
        let mut by_steps: BTreeSet<String> = BTreeSet::new();
        for (web, entries) in library.webs.iter().zip(&entries) {
            let readings = Readings::at(&web.data)?;
            for entry in entries {
                // In the order in which they were asked for.
                let unit =
                    (web.standard.is_some() && is_of_a_sentence(entry)).then(|| units.next()).flatten();
                for table in entry.clause.items.iter().filter_map(Item::table) {
                    let unit = table.id.contains("/table-").then(|| format!("{}:{}", web.name, table.id));
                    tables.entry(table.id.clone()).or_insert(unit);
                }
                let Some((header, lines)) = algorithm(entry) else { continue };
                let name = header.name.clone();
                methods_in(lines, &mut methods);
                if let Source::Helper | Source::Own = entry.source {
                    let mut helper = Helper {
                        text: web.name.clone(),
                        shown: show(std::slice::from_ref(entry)),
                        called: calls[web.name.as_str()].get(&name).cloned().unwrap_or_default(),
                        is_read: false,
                        leaves_out: leaves_out(lines),
                    };
                    helper.is_read = readings.has(&Helper::line(&name), helper.number());
                    helpers.insert(name, helper);
                    continue;
                }
                let is_by_steps = entry.source == Source::Clause;
                if !defined.contains_key(&name) || is_by_steps && !by_steps.contains(&name) {
                    // Whoever asks without the pages wants to know which names there are, and not where.
                    let of_its_id =
                        || entry.clause.id.split('#').next().unwrap_or(&entry.clause.id).to_string();
                    let unit = unit.unwrap_or_else(of_its_id);
                    defined.insert(name.clone(), format!("{}:{unit}", web.name));
                }
                if is_by_steps {
                    by_steps.insert(name);
                }
            }
            for clause in makers(&web.name, &web.sections()?)? {
                let [Item::Algorithm(header, _)] = clause.items.as_slice() else { continue };
                defined.entry(header.name.clone()).or_insert_with(|| format!("{}:{}", web.name, clause.id));
            }
            for (id, header) in &web.book.host {
                let name = file::header(header)?.name;
                declared.entry(name.clone()).or_insert_with(|| web.name.clone());
                if ops.contains(&format!("(n%\"{name}\", ")) {
                    defined.entry(name).or_insert_with(|| format!("{}:{id}", web.name));
                }
            }
        }
        Ok(Names { calls, helpers, defined, methods, tables, declared, language: library.defined()? })
    }

    /// What an entry of a text calls.
    pub fn called_by(&self, text: &str, entry: &Entry) -> BTreeSet<Name> {
        let own = algorithm(entry).and_then(|(header, _)| self.calls.get(text)?.get(&header.name));
        own.cloned().unwrap_or_default()
    }

    /// The units that define a name. None when nothing does.
    fn units_of(&self, name: &Name) -> Option<Vec<String>> {
        if name.0 == Sort::Operation
            && let Some(unit) = self.defined.get(&name.1)
        {
            return Some(vec![unit.clone()]);
        }
        if name.0 == Sort::Table
            && let Some(unit) = self.tables.get(&name.1)
        {
            return Some(unit.iter().cloned().collect());
        }
        if name.0 == Sort::Internal
            && let Some(algorithms) = self.methods.get(&name.1)
        {
            // ECMA-262 defines one of its own, `immutable prototype exotic object.[[SetPrototypeOf]]`, which a text gives its objects.
            let units = algorithms.iter().map(|one| match self.defined.get(one) {
                Some(unit) => Some(vec![unit.clone()]),
                None => self.units_of_the_language(calls::of_algorithm(one)),
            });
            return units.collect::<Option<Vec<_>>>().map(|units| units.concat());
        }
        self.units_of_the_language(name.clone())
    }

    /// The units of ECMA-262 that define a name. None when it doesn't.
    fn units_of_the_language(&self, name: Name) -> Option<Vec<String>> {
        let (units, unknown) = calls::units_of(&[self.language], &BTreeSet::from([name]));
        unknown.is_empty().then(|| units.into_iter().collect())
    }

    fn helper(&self, name: &Name) -> Option<&Helper> {
        (name.0 == Sort::Operation).then(|| self.helpers.get(&name.1)).flatten()
    }

    /// What the links in some words of a text lead to: the operations and conditions of the web's texts, and the units of ECMA-262. An id that
    /// ECMA-262 does not have is no unit, and what links to it is not closed. A section is none either: a link to one leads to the sentence in it that says what is called.
    pub fn linked(&self, words: &Vocabulary, standard: &str, texts: &[Text]) -> BTreeSet<String> {
        let mut out = BTreeSet::new();
        for target in texts.iter().flat_map(|text| vocabulary::targets(standard, text)) {
            if let Some(id) = target.strip_prefix("ecma262#") {
                match self.language.ids.get(id) {
                    Some(units) => out.extend(units.iter().map(|unit| format!("ecma262:{unit}"))),
                    None => drop(out.insert(format!("ecma262:{id}"))),
                }
            } else if let Some(meaning) = words.meaning(&target) {
                let linked = target.replacen('#', ":", 1);
                let in_it =
                    |unit: &&String| unit.strip_prefix(&linked).is_some_and(|rest| rest.starts_with('/'));
                match meaning {
                    Meaning::Operation(op) | Meaning::Condition(op) => {
                        let unit = self.defined.get(&op.name).filter(in_it);
                        out.insert(unit.cloned().unwrap_or(linked));
                    }
                    Meaning::Kind(_) => drop(out.insert(linked)),
                    _ => {}
                }
            }
        }
        out
    }

    /// What some calls rest on, whether the words link to it or not. What a helper calls, its callers call.
    pub fn under(&self, called: &BTreeSet<Name>) -> Rests {
        let mut out = Rests::default();
        let mut seen = BTreeSet::new();
        let mut open: Vec<&Name> = called.iter().collect();
        while let Some(name) = open.pop() {
            if !seen.insert(name) || name.1.starts_with(LEFT_OUT_AT) {
                continue;
            }
            if let Some(helper) = self.helper(name) {
                open.extend(&helper.called);
                out.is_unread |= !helper.is_read;
                out.leaves_out |= helper.leaves_out;
                continue;
            }
            match self.units_of(name) {
                Some(units) => out.uses.extend(units),
                None => drop(out.uses.insert(format!("{}{}", units::UNDEFINED, calls::show(name)))),
            }
        }
        out
    }

    /// Whether a text has the steps of an operation, or a helper with this name.
    pub fn has(&self, name: &str) -> bool {
        self.defined.contains_key(name) || self.helpers.contains_key(name)
    }

    /// Whether some calls come to an operation, whoever calls it: “a node that has an ⟦inclusive descendant⟧ that is a ⟦slot⟧” calls one of ours that asks for both.
    pub fn comes_to(&self, called: &BTreeSet<Name>, wanted: &str) -> bool {
        let mut seen = BTreeSet::new();
        let mut open: Vec<&Name> = called.iter().collect();
        while let Some(name) = open.pop() {
            if name.1 == wanted {
                return true;
            }
            if seen.insert(name) {
                let calls = self.calls.values().filter_map(|all| all.get(&name.1));
                open.extend(calls.flatten());
            }
        }
        false
    }

    /// What the algorithms of a text call and nothing defines, each with those that call it.
    pub fn missing(&self, text: &str) -> BTreeMap<String, BTreeSet<&str>> {
        let mut out: BTreeMap<String, BTreeSet<&str>> = BTreeMap::new();
        for (algorithm, called) in self.calls.get(text).into_iter().flatten() {
            for name in called.iter().filter(|name| !self.is_defined(name)) {
                out.entry(calls::show(name)).or_default().insert(algorithm);
            }
        }
        out
    }

    /// Whether something defines a name that steps call.
    pub fn is_defined(&self, name: &Name) -> bool {
        name.1.starts_with(LEFT_OUT_AT) || self.helper(name).is_some() || self.units_of(name).is_some()
    }

    /// The same for the count (spec 004 FR25): each stands once in all of the web's texts. One that a phrasebook declares for the host is that text's, for there is where the
    /// host has to do it; any other is of the first text whose algorithms call it. `texts` are all of them in the order of their names.
    pub fn missing_here(&self, text: &str) -> BTreeMap<String, BTreeSet<&str>> {
        let mut own = self.missing(text);
        for earlier in self.calls.keys().filter(|other| **other < text) {
            self.missing(earlier).keys().for_each(|name| drop(own.remove(name)));
        }
        own.retain(|name, _| !self.declared.contains_key(name));
        for (name, _) in self.declared.iter().filter(|(_, by)| *by == text) {
            let called = (Sort::Operation, name.clone());
            let calls = self.calls.values().flatten().filter(|(_, all)| all.contains(&called));
            let callers: BTreeSet<&str> = calls.map(|(algorithm, _)| algorithm.as_str()).collect();
            if !callers.is_empty() && !self.is_defined(&called) {
                own.insert(name.clone(), callers);
            }
        }
        own
    }

    /// The operations that no steps call, by their texts: neither before the corrections nor with them, in whatever text, but for those of the operation itself.
    pub fn uncalled<'l>(&self, library: &'l Library) -> Result<BTreeMap<&'l str, Vec<Uncalled>>> {
        let words = vocabulary(library)?;
        let of_each = in_parallel(&library.webs, |web| {
            let entries: Vec<Entry> =
                web.sections()?.into_iter().flat_map(|section| section.entries).collect();
            let mut called = BTreeSet::new();
            // Web IDL calls these by the names that their headers give them.
            let by_web_idl = entries.iter().filter_map(algorithm).map(|(header, _)| header);
            let by_web_idl = by_web_idl.filter(|header| declared::called_by_web_idl(header).next().is_some());
            called.extend(by_web_idl.map(|header| header.name.clone()));
            for (header, lines) in entries.iter().filter_map(algorithm) {
                let (mut terms, mut names) = (Vec::new(), BTreeSet::new());
                all_steps(lines, &mut terms);
                terms.iter().for_each(|term| names_in(term, &mut names));
                names.extend(self.calls[web.name.as_str()].get(&header.name).into_iter().flatten().cloned());
                let others = names.into_iter().filter(|(_, name)| *name != header.name);
                called.extend(others.filter(|(sort, _)| *sort == Sort::Operation).map(|(_, name)| name));
            }
            let links = Links::of(web, &entries).with_context(|| format!("in {}", web.name))?;
            anyhow::Ok((entries, called, links))
        });
        let of_each = of_each.into_iter().collect::<Result<Vec<_>>>()?;
        let is_called = |name: &str| of_each.iter().any(|(_, called, _)| called.contains(name));
        let mut out = BTreeMap::new();
        for (web, (entries, ..)) in library.webs.iter().zip(&of_each) {
            let mut uncalled = Vec::new();
            for entry in entries {
                let Some((Header { name, .. }, _)) =
                    algorithm(entry).filter(|(header, _)| is_for_steps(header) && !is_called(&header.name))
                else {
                    continue;
                };
                let own =
                    self.defined.get(name).and_then(|unit| unit.strip_prefix(&format!("{}:", web.name)));
                let unit = match entry.source {
                    Source::Helper | Source::Own => Helper::line(name),
                    _ => own.unwrap_or(&entry.clause.id).to_string(),
                };
                let target = format!("{}#{unit}", web.name);
                // Whoever links to it means it. Nobody can link to a list or a paragraph without an id.
                let is_meant = web.standard.as_ref().is_some_and(|page| page.has(&unit))
                    && matches!(
                        words.meaning(&target),
                        Some(Meaning::Operation(op) | Meaning::Condition(op)) if op.name == *name
                    );
                let is_linked = |written: bool| of_each.iter().any(|(.., links)| links.has(&target, written));
                let is_loose = !is_meant || is_linked(true) && !is_linked(false);
                uncalled.push(Uncalled { name: name.clone(), unit, is_loose });
            }
            out.insert(web.name.as_str(), uncalled);
        }
        Ok(out)
    }
}

/// The definitions that the words of a text link to, but for the words of the definition itself.
#[derive(Default)]
struct Links {
    /// In words that have an entry or a mark, and in the others.
    written: BTreeSet<String>,
    open: BTreeSet<String>,
}

impl Links {
    fn of(web: &Web, entries: &[Entry]) -> Result<Links> {
        let mut out = Links::default();
        let Some(page) = &web.standard else { return Ok(out) };
        let marks = outside::marks_of(web)?;
        let ids: BTreeSet<&str> = entries.iter().map(|entry| entry.clause.id.as_str()).collect();
        for listed in page.lists() {
            let mut texts = Vec::new();
            texts_of(&listed.algorithm.steps, &mut texts);
            let of_it = if ids.contains(listed.id.as_str()) { &mut out.written } else { &mut out.open };
            let targets = texts.iter().flat_map(|text| vocabulary::targets(&web.name, text));
            of_it.extend(targets.filter(|target| *target != format!("{}#{}", web.name, listed.id)));
        }
        let quoted: BTreeSet<usize> =
            entries.iter().flat_map(|entry| outside::quoted_by(page, entry)).collect();
        let forms = tables::forms(web, page)?;
        for (at, other) in page.said().iter().enumerate().filter(|(_, other)| other.aside.is_none()) {
            let mut targets = vocabulary::targets(&web.name, &other.text);
            targets.retain(|target| other.ids.iter().all(|id| *target != format!("{}#{id}", web.name)));
            if targets.is_empty() {
                continue;
            }
            let is_marked = other.name.as_ref().is_some_and(|name| marks.contains_key(name));
            let has_steps = other.ids.iter().any(|id| ids.contains(id.as_str()));
            let is_written = is_marked
                || has_steps
                || quoted.contains(&at)
                || tables::read_as(&forms, &other.text).is_some();
            if is_written { &mut out.written } else { &mut out.open }.extend(targets);
        }
        Ok(out)
    }

    fn has(&self, target: &str, written: bool) -> bool {
        if written { &self.written } else { &self.open }.contains(target)
    }
}

/// What is wrong with who the phrasebook of a text says has to call its operations: a line goes when something calls the operation.
pub fn wrong_callers(library: &Library, web: &Web, uncalled: &[Uncalled]) -> Vec<String> {
    let mut out = Vec::new();
    let mut seen = BTreeSet::new();
    for (name, by) in &web.book.callers {
        if !seen.insert(name) {
            out.push(format!("[callers] has {name} twice"));
        }
        if !uncalled.iter().any(|one| one.name == *name) {
            out.push(format!("[callers] has {name}, which something calls or no entry defines"));
        }
        let (text, id) = by.split_once('#').unwrap_or_default();
        let page = library.webs.iter().find(|web| web.name == text).and_then(|web| web.standard.as_ref());
        if !page.is_some_and(|page| page.has(id)) {
            out.push(format!("[callers] has {name} with {by}, which no text has"));
        }
    }
    out
}
