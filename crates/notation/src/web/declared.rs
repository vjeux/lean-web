//! What the texts declare in IDL, and which algorithm has the steps of a member (spec 020 FR2).
//!
//! `spec-data/<text>/<version>/idl.txt` has the IDL of a text's page, each definition once: `notation web lists` writes it, and `gen` makes a module of it, where Lean reads it by the grammar
//! of the Web IDL Standard (`lean/Web/Meta/Fragment.lean`). So nothing of what is declared passes through this crate's own reading of IDL.
//!
//! The steps of a member are the algorithm with its name: `get URL.host`, `URL.toJSON`, `new URL`. `members.txt` has the others, by what the IDL says of them: an operation that is overloaded
//! has a definition for each, a getter without an identifier has one with a sentence, and a definition can be that of several interfaces (`also`).

use super::*;
use notation::idl::MemberKind;

/// The IDL of a text, and the names of the steps that are not the members' own.
pub const IDL: &str = "idl.txt";
pub const MEMBERS: &str = "members.txt";

/// What proposals add to the IDL of a text, by hand (`more-idl.txt`).
pub const MORE: &str = "more-idl.txt";

/// The definitions of a text's IDL that are wrong, by hand: under a line `correction <page>`, where `docs/spec-issues/<page>.md` says what is wrong, the definition as `idl.txt` has it, a line `becomes`, and the one
/// that stands in its place.
pub const CORRECTED: &str = "corrections-idl.txt";

/// A definition of a text's IDL, and the one that stands in its place.
struct CorrectedIdl {
    page: String,
    before: String,
    after: String,
}

fn corrected_in(text: &str) -> Result<Vec<CorrectedIdl>> {
    let without_notes: Vec<&str> = text.lines().filter(|line| !line.starts_with('#')).collect();
    let mut parts = Vec::new();
    for part in format!("\n{}", without_notes.join("\n")).split("\ncorrection ").skip(1) {
        let (page, rest) = part.split_once('\n').unwrap_or((part, ""));
        let (before, after) =
            rest.split_once("\nbecomes\n").with_context(|| format!("{page} has no line `becomes`"))?;
        let one = |text: &str| -> Result<String> {
            let [ref one] = definitions(text)[..] else { bail!("{page} is not about one definition") };
            Ok(tidy(one))
        };
        parts.push(CorrectedIdl { page: page.to_string(), before: one(before)?, after: one(after)? });
    }
    ensure!(!parts.is_empty(), "no correction is in it");
    Ok(parts)
}

fn corrected_of(web: &Web) -> Result<Vec<CorrectedIdl>> {
    let path = web.data.join(CORRECTED);
    if !path.is_file() {
        return Ok(vec![]);
    }
    corrected_in(&edition::read(&path)?).with_context(|| format!("in {}", path.display()))
}

/// The pages that say why the IDL of a text is corrected.
#[cfg(test)]
pub fn pages_of_corrected_idl(web: &Web) -> Result<Vec<String>> {
    Ok(corrected_of(web)?.into_iter().map(|one| one.page).collect())
}

/// Some IDL with the definitions that stand in the place of others. One that isn't there is an error, for the text has been repaired then.
fn with_corrections(idl: &str, all: &[CorrectedIdl]) -> Result<String> {
    let mut own = in_definitions(idl);
    for one in all {
        let place = own.iter_mut().find(|own| **own == one.before);
        *place.with_context(|| format!("{}: the IDL has no `{}`", one.page, one.before))? = one.after.clone();
    }
    Ok(own.join("\n\n") + "\n")
}

/// What an implementation is to choose, as we have chosen it, with the words that leave it open: “Each implementation chooses to define it as either `USVString` or `DOMString`” (CSSOM §3), where the
/// page writes both as code. A code unit without its other half stays as it is, as in Chromium; Firefox and WebKit have a `USVString`.
const CHOSEN: &[(&str, &str)] = &[("cssom-1", "typedef DOMString CSSOMString;")];

/// What a document of another input adds to the IDL of a text.
struct More {
    input: String,
    /// The path of the document in the input.
    file: String,
    definitions: Vec<String>,
    /// The names that it adds and that are not wanted here, each with its reason in the file.
    left_out: Vec<String>,
    /// Nothing else of it is wanted: the document is a newer version of the text itself.
    is_newer: bool,
}

/// What some IDL declares, as `Idl::declared` says it.
type Declared = BTreeSet<(String, String)>;

/// The file with what proposals add: under a line `# from <input>, <file>, <section>` the definitions that stand there, and a line `# not <name>: <why>` for each name of that file that is left out, or
/// `# not the rest: <why>` for all of them.
fn more_in(text: &str) -> Result<Vec<More>> {
    const FROM: &str = "# from ";
    const NOT: &str = "# not ";
    const REST: &str = "the rest";
    let mut out: Vec<(More, String)> = Vec::new();
    for line in text.lines() {
        if let Some(from) = line.strip_prefix(FROM) {
            let words: Vec<&str> = from.splitn(3, ", ").collect();
            let [input, file, _] = words[..] else {
                bail!("`{line}` is not `{FROM}<input>, <file>, <section>`");
            };
            let (input, file) = (input.to_string(), file.to_string());
            let more = More { input, file, definitions: vec![], left_out: vec![], is_newer: false };
            out.push((more, String::new()));
        } else if let Some(name) = line.strip_prefix(NOT) {
            let (name, why) = name.split_once(": ").unwrap_or_default();
            ensure!(!name.is_empty() && !why.trim().is_empty(), "`{line}` is not `{NOT}<name>: <why>`");
            let (more, _) = out.last_mut().with_context(|| format!("`{line}` stands under no `{FROM}…`"))?;
            match name == REST {
                true => more.is_newer = true,
                false => more.left_out.push(name.to_string()),
            }
        } else if !line.starts_with('#') {
            match out.last_mut() {
                Some((_, part)) => part.push_str(&format!("{line}\n")),
                None => ensure!(line.is_empty(), "`{line}` stands under no `{FROM}…`"),
            }
        }
    }
    let mut all = Vec::new();
    for (mut more, part) in out {
        more.definitions = definitions(&part).iter().map(|one| tidy(one)).collect();
        let says_something = !more.definitions.is_empty() || !more.left_out.is_empty();
        ensure!(says_something, "nothing is from {} of {}", more.file, more.input);
        all.push(more);
    }
    Ok(all)
}

/// What proposals add to a text, if they add something.
fn more_of(web: &Web) -> Result<Vec<More>> {
    let path = web.data.join(MORE);
    if !path.is_file() {
        return Ok(vec![]);
    }
    more_in(&edition::read(&path)?).with_context(|| format!("in {}", path.display()))
}

/// The same as declarations, for whoever looks at those of all texts.
pub fn more_idl(web: &Web) -> Result<Vec<Idl>> {
    more_of(web)?.iter().flat_map(|more| &more.definitions).map(|one| Idl::of(one)).collect()
}

/// What all of these definitions declare.
fn declared_by(all: &[More]) -> Result<Declared> {
    let mut out = Declared::new();
    for definition in all.iter().flat_map(|more| &more.definitions) {
        out.append(&mut Idl::of(definition)?.declared());
    }
    Ok(out)
}

/// The IDL of a document: all of a file `.idl`, and what stands in the blocks of one that is written for Bikeshed.
fn idl_of_a_document(path: &Path) -> Result<Idl> {
    let text = edition::read(path)?;
    match path.extension().is_some_and(|extension| extension == "idl") {
        true => Idl::of(&text),
        false => idl_of_a_source(&text),
    }
}

fn idl_of_a_source(source: &str) -> Result<Idl> {
    let blocks = source.split("<pre class=\"idl\">").skip(1);
    let mut out = Idl::default();
    for block in blocks {
        let (block, _) = block.split_once("</pre>").context("a block of IDL without its end")?;
        out.add_text(&block.replace("&lt;", "<").replace("&gt;", ">").replace("&amp;", "&"))?;
    }
    Ok(out)
}

/// What is wrong with what is said of a document: a definition that it does not have so, one of which the page has something too, or something that it adds and that is neither among all that is `written` nor
/// left out. The document can be older than the page, so nothing is asked about what the page names itself.
fn wrongly_more(
    more: &More,
    written: &Declared,
    page: &Declared,
    document: &Declared,
) -> Result<Option<String>> {
    let has = |all: &Declared, name: &str| all.iter().any(|(other, _)| other == name);
    for definition in &more.definitions {
        let own = Idl::of(definition)?.declared();
        if let Some((name, _)) = own.iter().find(|one| !document.contains(one)) {
            return Ok(Some(format!("{name} does not stand so in the document that it is said to be from")));
        }
        let again = own.iter().find(|(name, _)| !idl::is_of_attributes(name) && has(page, name));
        if let Some((name, _)) = again {
            return Ok(Some(format!("the page has {name} too, so {MORE} is out of date")));
        }
    }
    let is_old = |name: &&String| !has(document, name) || has(page, name) || has(written, name);
    if let Some(name) = more.left_out.iter().find(is_old) {
        return Ok(Some(format!("{name} is no name that the document adds and that is not here")));
    }
    let is_forgotten = |one: &&(String, String)| {
        !more.is_newer && !has(page, &one.0) && !written.contains(one) && !more.left_out.contains(&one.0)
    };
    let forgotten: Vec<&(String, String)> = document.iter().filter(is_forgotten).collect();
    let [(name, says), ..] = forgotten[..] else { return Ok(None) };
    let others: BTreeSet<&str> = forgotten.iter().map(|(name, _)| name.as_str()).collect();
    let others = match others.len() {
        1 => String::new(),
        _ => format!("; all of that kind: {}", others.into_iter().collect::<Vec<_>>().join(", ")),
    };
    Ok(Some(format!(
        "the document declares {name} ({says}), and neither the page nor {MORE} has that{others}"
    )))
}

/// The definitions of a block of IDL, each as it is written: they end at a semicolon that is in no braces, no string and no comment.
fn definitions(block: &str) -> Vec<String> {
    let (mut out, mut from, mut depth) = (Vec::new(), 0, 0);
    let mut chars = block.char_indices().peekable();
    while let Some((at, c)) = chars.next() {
        let rest = &block[at..];
        let skipped = match c {
            '"' => rest[1..].find('"').map(|end| end + 2),
            '/' if rest.starts_with("//") => rest.find('\n'),
            '/' if rest.starts_with("/*") => rest.find("*/").map(|end| end + 2),
            _ => Some(0),
        };
        let end = at + skipped.unwrap_or(rest.len());
        while chars.peek().is_some_and(|(next, _)| *next < end) {
            chars.next();
        }
        match c {
            '{' => depth += 1,
            '}' => depth -= 1,
            ';' if depth == 0 => {
                out.push(block[from..=at].to_string());
                from = at + 1;
            }
            _ => {}
        }
    }
    out.push(block[from..].to_string());
    out.retain(|one| !one.trim().is_empty());
    out
}

/// The lines of a definition without the space that all of them begin with.
fn tidy(definition: &str) -> String {
    let lines: Vec<&str> = definition.trim_matches('\n').lines().map(str::trim_end).collect();
    let space = |line: &&str| line.len() - line.trim_start().len();
    let first = lines.first().map(space).unwrap_or_default();
    let cut = |line: &&str| line.get(space(line).min(first)..).unwrap_or_default().to_string();
    let lines: Vec<String> = lines.iter().map(cut).skip_while(String::is_empty).collect();
    lines.join("\n").trim_end().to_string()
}

/// The words of a definition, whatever stands between them: an index at the end of a page has every definition again. A comment is none of them. One that stands behind a definition is in front of the
/// next one, which is another one in the index.
fn words_of(definition: &str) -> String {
    let mut words = String::new();
    let mut rest = definition;
    while let Some(c) = rest.chars().next() {
        let end = match c {
            '"' => rest[1..].find('"').map_or(rest.len(), |end| end + 2),
            '/' if rest.starts_with("//") => rest.find('\n').unwrap_or(rest.len()),
            '/' if rest.starts_with("/*") => rest.find("*/").map_or(rest.len(), |end| end + 2),
            _ => c.len_utf8(),
        };
        words.push_str(if c == '/' && end > 1 { " " } else { &rest[..end] });
        rest = &rest[end..];
    }
    words.split_whitespace().collect::<Vec<_>>().join(" ")
}

/// The IDL of a text's page, and what of it is none. One in the syntax of its time is written in that of today, and only what has steps and what nobody declares otherwise. What is wrong in it is
/// corrected (`corrections-idl.txt`). Behind it stands what proposals add, which `more-idl.txt` says; what the file says of a document and is not so, or does not say, is an error.
pub fn idl_of(library: &Library, web: &Web) -> Result<(String, Vec<String>)> {
    let (mut out, wrong) = match idl_of_its_time(library, &web.name)? {
        Some(old) => (old.written().with_context(|| format!("the old IDL of {}", web.name))?, vec![]),
        None => idl_in(&web.standard()?.idl()),
    };
    let corrected = corrected_of(web)?;
    if !corrected.is_empty() {
        out = with_corrections(&out, &corrected).with_context(|| format!("the IDL of {}", web.name))?;
    }
    for (_, definition) in CHOSEN.iter().filter(|(text, _)| *text == web.name) {
        out = format!("{definition}\n\n{out}");
    }
    let all = more_of(web)?;
    if all.is_empty() {
        return Ok((out, wrong));
    }
    let (page, written) = (Idl::of(&out)?.declared(), declared_by(&all)?);
    for more in &all {
        let path = library.versions.directory(&more.input)?.join(&more.file);
        let document = idl_of_a_document(&path).with_context(|| format!("the IDL in {}", path.display()))?;
        if let Some(why) = wrongly_more(more, &written, &page, &document.declared())? {
            bail!("{}, {}: {why}", web.name, more.input);
        }
        more.definitions.iter().for_each(|definition| out += &format!("\n{definition}\n"));
    }
    Ok((out, wrong))
}

/// The definitions of a file `idl.txt`, as `idl_in` wrote them: a blank line in front of each that begins at the start of a line, and inside of one only in front of a line with space in front of it.
fn in_definitions(idl: &str) -> Vec<String> {
    let mut out: Vec<String> = Vec::new();
    for part in idl.trim_end().split("\n\n") {
        let continues = part.starts_with(|c: char| c.is_whitespace() || c == '}');
        match out.last_mut() {
            Some(last) if continues => {
                last.push_str("\n\n");
                last.push_str(part);
            }
            _ => out.push(part.to_string()),
        }
    }
    out
}

/// The mixins that one text calls by a name that they have no more where they are defined (docs/spec-issues/mixin-of-mathml-elements.md): MathML Core of June 2025 includes HTML's under the name that
/// it had for a while.
const MIXINS: &[(&str, &str)] = &[("HTMLOrForeignElement", "HTMLOrSVGOrMathMLElement")];

/// `X includes M;` with the name that the mixin has today.
fn with_its_mixin_of_today(definition: String) -> String {
    let named = MIXINS.iter().find(|(then, _)| definition.ends_with(&format!(" includes {then};")));
    match named {
        Some((then, today)) => {
            definition.replace(&format!(" includes {then};"), &format!(" includes {today};"))
        }
        None => definition,
    }
}

fn idl_in(blocks: &[String]) -> (String, Vec<String>) {
    let (mut seen, mut out, mut wrong) = (BTreeSet::new(), Vec::new(), Vec::new());
    for block in blocks {
        for definition in definitions(&idl::without_links(block)) {
            let definition = with_its_mixin_of_today(tidy(&definition));
            let words = words_of(&definition);
            if words.is_empty() || !seen.insert(words) {
                continue;
            }
            match Idl::of(&definition) {
                Ok(_) => out.push(definition),
                Err(e) => wrong.push(format!("{e:#}")),
            }
        }
    }
    (if out.is_empty() { String::new() } else { out.join("\n\n") + "\n" }, wrong)
}

/// The names that the steps of a member have when nothing else is said (`lean/Web/Idl/Records.lean`, `memberRecord`), where another algorithm can have them. `n` is the number of
/// declarations with the same name in front of it, in the same definition.
pub fn own_names(member: &idl::Member, n: usize) -> Vec<String> {
    let of = &member.of;
    let numbered = |name: String| if n == 0 { name } else { format!("{name}#{}", n + 1) };
    match &member.kind {
        MemberKind::Constructor { .. } => vec![numbered(format!("new {of}"))],
        MemberKind::Operation { name, .. } if !name.is_empty() => {
            vec![numbered(format!("{}{of}.{name}", if member.is_static { "static " } else { "" }))]
        }
        MemberKind::Operation { arguments, special, .. } => {
            let is_indexed =
                arguments.first().is_some_and(|first| first.ty.kind == idl::Kind::Integer(32, false));
            let variety = if is_indexed { "indexed" } else { "named" };
            match special.as_deref() {
                Some("getter") => {
                    let one = if is_indexed { "an indexed" } else { "a named" };
                    vec![format!("determine the value of {one} property of {of}")]
                }
                Some("setter") => ["a new", "an existing"]
                    .map(|which| format!("set the value of {which} {variety} property of {of}"))
                    .to_vec(),
                Some("deleter") => vec![format!("delete an existing named property of {of}")],
                _ => vec![],
            }
        }
        _ => vec![],
    }
}

/// The fact in a header that gives the names by which the Record of an interface has the algorithm: `where called("serialization steps of DOMPoint", "serialization steps of DOMPointReadOnly")`.
/// The text says whose steps they are, and its entry has a name of its own.
const CALLED: &str = "called";

/// The names that a header has for Web IDL.
pub fn called_by_web_idl(header: &Header) -> impl Iterator<Item = &str> {
    let facts = header.facts.iter().filter(|fact| fact.parts()[0].text() == CALLED);
    facts.flat_map(|fact| fact.parts()[1].parts()).map(|name| name.parts()[0].text())
}

/// How the name of a member's steps goes on for another interface: `get HTMLInputElement.form` is also `get HTMLSelectElement.form`.
fn for_another(name: &str, own: &str, other: &str) -> Option<String> {
    let at = name.find(own)?;
    Some(format!("{}{other}{}", &name[..at], &name[at + own.len()..]))
}

/// The steps of a member that has no name of its own for them: an entry with the text's list whose first parameter is the object. A sentence under the same id, and a helper, are something
/// that these steps call.
fn has_the_steps(entry: &Entry, header: &Header) -> bool {
    let is_first = header.params.first().is_some_and(|param| param.parts()[1].text() == "thisObject");
    is_a_member(&header.name) || entry.source == Source::Clause && is_first
}

fn is_a_member(name: &str) -> bool {
    name.contains('.') || name.starts_with("new ")
}

/// The algorithms of a text that have the steps of a member and not its name: each name with that of the algorithm. And those that a text describes for an interface and its header names so:
/// `where called("serialization steps of DOMPoint")`.
pub fn members_of(library: &Library, web: &Web) -> Result<BTreeMap<String, String>> {
    let mut out = BTreeMap::new();
    let mut by_id: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for entry in web.sections()?.into_iter().flat_map(|section| section.entries) {
        let [Item::Algorithm(header, _)] = entry.clause.items.as_slice() else { continue };
        for name in called_by_web_idl(header) {
            out.insert(name.to_string(), header.name.clone());
        }
        let Some(own) = bulk::own(&header.name, std::iter::empty()) else { continue };
        for other in bulk::also_of(header) {
            if let Some(name) = for_another(&header.name, &own.interface, other) {
                out.insert(name, header.name.clone());
            }
        }
        if has_the_steps(&entry, header) {
            by_id.entry(format!("{}#{}", web.name, entry.clause.id)).or_default().push(header.name.clone());
        }
    }
    let algorithms: BTreeSet<&String> = by_id.values().flatten().collect();
    for part in all_idl(library)?.parts() {
        let mut before: BTreeMap<(bool, &str, bool), usize> = BTreeMap::new();
        for member in &part.members {
            let is_a_constructor = matches!(member.kind, MemberKind::Constructor { .. });
            let n = before.entry((member.is_static, member.name(), is_a_constructor)).or_default();
            let names = own_names(member, *n);
            *n += 1;
            // One algorithm has the steps of all that the text links with it, and as many algorithms as there are overloads have theirs in the order of the overloads.
            let of_it = |other: &&idl::Member| other.link == member.link && other.name() == member.name();
            let found = match by_id.get(&member.link).map(Vec::as_slice) {
                Some([found]) => found,
                Some(all) if part.members.iter().filter(of_it).count() == all.len() => &all[*n - 1],
                _ => continue,
            };
            for name in names {
                if name != *found && !algorithms.contains(&name) {
                    out.insert(name, found.clone());
                }
            }
        }
        for one in part.extended.iter().filter(|one| one.name == "LegacyFactoryFunction") {
            let (Some(identifier), Some([found])) =
                (one.values.first(), by_id.get(&one.link).map(Vec::as_slice))
            else {
                continue;
            };
            out.insert(format!("legacy factory function {identifier}"), found.clone());
        }
    }
    Ok(out)
}

/// What the IDL of all texts declares and nobody has written the steps of (spec 020 FR1), by the definition that the name of the member leads to: `fetch#dom-request-destination` with
/// `get Request.destination`. A program that comes to one stops there; one that asks for the properties of an object with a getter finds none, where no text says which there are.
///
/// HTML has steps for two kinds of attributes once for all of them: one that reflects a content attribute, and an event handler. These need one algorithm for each kind (`OF_ALL`).
///
/// These have none of their own: a constant, `[Default]` of `toJSON`, the setter of a read-only attribute, the getter of an attribute that `inherits`, the constructor of an heir of `Event`
/// (`lean/Web/Idl/Records.lean`), the operation of a callback interface, which a script has, and `[HTMLConstructor]`, whose steps are one algorithm of HTML for all elements.
pub fn without_steps(library: &Library, root: &Path) -> Result<BTreeMap<String, BTreeSet<String>>> {
    // The host has some by their names.
    let mut written: BTreeSet<String> = names::named_by_the_host(root)?;
    for of_a_text in in_parallel(&library.webs, |web| -> Result<Vec<String>> {
        let entries = web.sections()?.into_iter().flat_map(|section| section.entries);
        let name = |entry: Entry| match entry.clause.items.as_slice() {
            [Item::Algorithm(header, _)] => Some(header.name.clone()),
            _ => None,
        };
        Ok(entries.filter_map(name).chain(members_of(library, web)?.into_keys()).collect())
    }) {
        written.extend(of_a_text?);
    }
    let idl = all_idl(library)?;
    let mut out: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for (link, name, of_all) in steps_wanted(&idl) {
        if !written.contains(&name) && of_all.is_none_or(|of_all| !written.contains(of_all)) {
            out.entry(link).or_default().insert(of_all.map_or(name, str::to_string));
        }
    }
    Ok(out)
}

/// What HTML says once for many attributes, each with the section that does: the getter and the setter of one with `[Reflect]`, or with another extended attribute that begins so, and of one whose
/// type is that of an event handler. The latter are there by the name of the getter's algorithm, whose setter stands behind it (`lean/Web/Idl/Records.lean`).
pub const OF_ALL: [(&str, &str); 2] = [
    ("get and set of a reflected IDL attribute", "html#reflecting-content-attributes-in-idl-attributes"),
    (HANDLERS[0], "html#event-handler-idl-attributes"),
];

/// The getter and the setter of every attribute for an event handler (HTML §8.1.8.1), which get its name in front of the object.
pub const HANDLERS: [&str; 2] = ["TheValueOfAnEventHandlerIDLAttribute", "SetAnEventHandlerIDLAttribute"];

/// Whether an attribute is for an event handler.
pub fn is_a_handler(ty: &idl::Type) -> bool {
    let named = ["EventHandler", "OnErrorEventHandler", "OnBeforeUnloadEventHandler"];
    matches!(&ty.kind, idl::Kind::Named(name) if named.contains(&name.as_str()))
}

/// Which of the two is for an attribute.
fn of_all(ty: &idl::Type, extended: &[idl::Extended]) -> Option<&'static str> {
    let which = [extended.iter().any(|one| one.name.starts_with("Reflect")), is_a_handler(ty)];
    OF_ALL.iter().zip(which).find(|(_, is_so)| *is_so).map(|((name, _), _)| *name)
}

/// The algorithms that the members of some IDL need, by the definition that the name of each leads to. For one of `OF_ALL` it is that where nothing else is written: some have steps of their own.
fn steps_wanted(idl: &Idl) -> Vec<(String, String, Option<&'static str>)> {
    let has = |all: &[idl::Extended], name: &str| all.iter().any(|one| one.name == name);
    let is_an_event = |interface: &str| {
        std::iter::successors(Some(interface), |above| idl.parent_of(above)).any(|above| above == "Event")
    };
    let is_indexed = |arguments: &[idl::Argument]| {
        arguments.first().is_some_and(|first| first.ty.kind == idl::Kind::Integer(32, false))
    };
    let mut out = Vec::new();
    for part in idl.parts().filter(|part| !idl.callback_interfaces.contains_key(&part.name)) {
        let mut before: BTreeMap<(bool, &str, bool), usize> = BTreeMap::new();
        for member in &part.members {
            let is_a_constructor = matches!(member.kind, MemberKind::Constructor { .. });
            let n = before.entry((member.is_static, member.name(), is_a_constructor)).or_default();
            let mut names = own_names(member, *n);
            *n += 1;
            let (of, mut shared) = (&member.of, None);
            match &member.kind {
                MemberKind::Attribute { name, ty, read_only, inherits } => {
                    shared = of_all(ty, &member.extended);
                    let which = if member.is_static { "static " } else { "" };
                    let both = [("get", !inherits), ("set", !read_only)];
                    let both = both.iter().filter(|(_, is_there)| *is_there);
                    names = both.map(|(how, _)| format!("{how} {which}{of}.{name}")).collect();
                }
                MemberKind::Constructor { .. }
                    if is_an_event(of) || has(&member.extended, "HTMLConstructor") =>
                {
                    names.clear();
                }
                MemberKind::Operation { .. } if has(&member.extended, "Default") => names.clear(),
                MemberKind::Operation { arguments, special, .. } if special.as_deref() == Some("getter") => {
                    let what = if is_indexed(arguments) { "indices" } else { "names" };
                    names.push(format!("supported property {what} of {of}"));
                }
                MemberKind::Stringifier => names.push(format!("stringification behavior of {of}")),
                MemberKind::Collection(kind) if kind == "pair iterable" => {
                    names.push(format!("value pairs to iterate over of {of}"));
                }
                MemberKind::Collection(kind) if kind.ends_with("async_iterable") => {
                    names.push(format!("get the next iteration result steps of {of}"));
                }
                _ => {}
            }
            out.extend(names.into_iter().map(|name| (member.link.clone(), name, shared)));
        }
        for one in part.extended.iter().filter(|one| one.name == "LegacyFactoryFunction") {
            let named = one.values.iter().map(|name| format!("legacy factory function {name}"));
            out.extend(named.map(|name| (one.link.clone(), name, None)));
        }
    }
    out
}

/// The algorithms that a text describes for an interface or a namespace and that Web IDL's steps run with a `?` in front (`? interface.[[stringification behavior]].(O)`), by how their names begin. It
/// runs the others, `supported property names of X`, `supported property indices of X` and `value pairs to iterate over of X`, for their value, and `after creating X` for what it does.
const RUN: &[&str] = &[
    "stringification behavior of ",
    "determine the value of ",
    "set the value of ",
    "delete an existing named property of ",
    "set an indexed value of ",
    "delete an indexed value of ",
    "asynchronous iterator ",
    "get the next iteration result steps of ",
    "overridden constructor steps of ",
];

/// Whether an algorithm is one of these, which Web IDL expects a Completion Record of.
pub fn is_run_by_web_idl(name: &str) -> bool {
    RUN.iter().any(|start| name.starts_with(start))
}

/// The algorithms that Web IDL runs for their value, or for what they do: no step has a `?` in front of them.
const ASKED: &[&str] = &[
    "supported property names of ",
    "supported property indices of ",
    "value pairs to iterate over of ",
    "after creating ",
];

/// Whether an algorithm is one of these, which answers with its value also where another interface has it under a name of its own.
pub fn is_asked_by_web_idl(name: &str) -> bool {
    ASKED.iter().any(|start| name.starts_with(start))
}

/// The algorithms of a text that have the steps of a member and not its name.
pub fn algorithms_of_members(data: &Path) -> Result<BTreeSet<String>> {
    let path = data.join(MEMBERS);
    if !path.is_file() {
        return Ok(BTreeSet::new());
    }
    let pairs = edition::read(&path)?;
    Ok(pairs.lines().filter_map(|line| Some(line.rsplit_once(": ")?.1.to_string())).collect())
}

/// What the steps of a member need that its IDL doesn't have (spec 020 FR2). A parameter gets the argument with its name, or the one at its place when no parameter has the name of that
/// (`lean/Web/Idl/Bindings.lean`, `given`): “The `namedItem(key)` method steps are” (DOM §4.2.10.2) are for `namedItem(DOMString name)`. The first one can be the object, whatever it is called.
/// One that gets nothing and is not optional is wrong. Each algorithm is compared with the member that has its name, and with that of `members.txt` when it has another.
pub fn wrong_arguments(library: &Library, web: &Web) -> Result<Vec<String>> {
    let others = members_of(library, web)?;
    let mut parameters: BTreeMap<String, Vec<(String, bool)>> = BTreeMap::new();
    for entry in web.sections()?.into_iter().flat_map(|section| section.entries) {
        let [Item::Algorithm(header, _)] = entry.clause.items.as_slice() else { continue };
        let of = |param: &Term| (param.parts()[1].text().to_string(), param.parts()[0].text() != "required");
        parameters.insert(header.name.clone(), header.params.iter().map(of).collect());
    }
    let mut out = Vec::new();
    for part in all_idl(library)?.parts() {
        let mut before: BTreeMap<(bool, &str, bool), usize> = BTreeMap::new();
        for member in &part.members {
            let is_a_constructor = matches!(member.kind, MemberKind::Constructor { .. });
            let n = before.entry((member.is_static, member.name(), is_a_constructor)).or_default();
            let names = own_names(member, *n);
            *n += 1;
            let (MemberKind::Operation { arguments, .. } | MemberKind::Constructor { arguments }) =
                &member.kind
            else {
                continue;
            };
            let arguments: Vec<String> = arguments.iter().map(|one| bulk::alias(&one.name)).collect();
            for name in names {
                let algorithm = others.get(&name).unwrap_or(&name);
                let Some(taken) = parameters.get(algorithm) else { continue };
                let missing = without_an_argument(taken, &arguments, member.is_static);
                if !missing.is_empty() {
                    out.push(format!(
                        "{algorithm} needs {missing:?}, and the IDL of `{name}` has {arguments:?}"
                    ));
                }
            }
        }
    }
    Ok(out)
}

/// The parameters, each with whether it is optional, that need an argument and get none.
fn without_an_argument(taken: &[(String, bool)], arguments: &[String], is_static: bool) -> Vec<String> {
    let has_the_object = !is_static && taken.first().is_some_and(|(name, _)| !arguments.contains(name));
    let taken = &taken[usize::from(has_the_object)..];
    let is_taken = |name: &String| taken.iter().any(|(one, _)| one == name);
    let gets_nothing = |(at, (name, optional)): (usize, &(String, bool))| {
        let at_its_place = arguments.get(at).is_some_and(|one| !is_taken(one));
        (!arguments.contains(name) && !at_its_place && !optional).then(|| name.clone())
    };
    taken.iter().enumerate().filter_map(gets_nothing).collect()
}

/// What gives an object its first state where a text says more of that than a value for a slot, “its path must be initialized to zero subpaths”: `initial Path2D(object)`. What another text says of the
/// same interface has the name of that text behind it, `initial DOMPoint of svg2`.
const FIRST_STATE: &str = "initial ";

/// An algorithm that gives the objects of an interface their first state, and the slots that it sets.
pub struct FirstState {
    pub interface: String,
    pub algorithm: String,
    pub slots: BTreeSet<String>,
}

/// The parameters and the steps of every algorithm, by its name.
type Algorithms = BTreeMap<String, (Vec<String>, Vec<Line>)>;

/// The algorithms of all texts that give an object its first state, by the text.
pub fn first_states(library: &Library) -> Result<BTreeMap<String, Vec<FirstState>>> {
    let mut all = Algorithms::new();
    let mut names = Vec::new();
    for (web, sections) in library.webs.iter().zip(in_parallel(&library.webs, Web::sections)) {
        for entry in sections?.into_iter().flat_map(|section| section.entries) {
            let Some(Item::Algorithm(header, lines)) = entry.clause.items.into_iter().next() else {
                continue;
            };
            if header.name.starts_with(FIRST_STATE) {
                names.push((web.name.clone(), header.name.clone()));
            }
            let params = header.params.iter().map(|param| param.parts()[1].text().to_string()).collect();
            all.insert(header.name, (params, lines));
        }
    }
    let mut out: BTreeMap<String, Vec<FirstState>> = BTreeMap::new();
    for (text, algorithm) in names {
        let interface = &algorithm[FIRST_STATE.len()..];
        let interface =
            interface.split_once(" of ").map_or(interface, |(interface, _)| interface).to_string();
        let mut slots = BTreeSet::new();
        slots_that_are_set(&algorithm, 0, &all, &mut BTreeSet::new(), &mut slots);
        out.entry(text).or_default().push(FirstState { interface, algorithm, slots });
    }
    Ok(out)
}

/// The slots that an algorithm sets of the object that is its parameter with a number: in its own steps, and in those that it gives the object to.
fn slots_that_are_set(
    algorithm: &str,
    parameter: usize,
    all: &Algorithms,
    seen: &mut BTreeSet<(String, usize)>,
    out: &mut BTreeSet<String>,
) {
    let Some((params, lines)) = all.get(algorithm) else { return };
    let Some(object) = params.get(parameter) else { return };
    if !seen.insert((algorithm.to_string(), parameter)) {
        return;
    }
    let is_it = |term: &Term| matches!(term, Term::Node("var", name) if name[0].text() == object);
    let mut given: Vec<(&str, usize)> = Vec::new();
    let mut terms: Vec<&Term> = Vec::new();
    let mut next: Vec<&Line> = lines.iter().collect();
    while let Some(line) = next.pop() {
        next.extend(&line.body);
        terms.push(&line.step);
    }
    while let Some(term) = terms.pop() {
        terms.extend(term.parts());
        let called = match term {
            Term::Node("set", parts) => {
                if let Term::Node("field", of) = &parts[0]
                    && is_it(&of[0])
                    && matches!(of[1], Term::Word(_))
                {
                    out.insert(of[1].text().to_string());
                }
                continue;
            }
            Term::Node("call", parts) => Some((parts[0].text(), &parts[1])),
            Term::Node("apply", parts) => match &parts[0] {
                Term::Node("algorithm", name) => Some((name[0].text(), &parts[1])),
                _ => None,
            },
            _ => None,
        };
        if let Some((name, arguments)) = called {
            let arguments = arguments.parts().iter().enumerate();
            given.extend(arguments.filter(|(_, one)| is_it(one)).map(|(at, _)| (name, at)));
        }
    }
    for (name, at) in given {
        slots_that_are_set(name, at, all, seen, out);
    }
}

/// What the two files of a text say.
pub fn files(library: &Library, web: &Web) -> Result<Vec<(PathBuf, String)>> {
    let mut out = Vec::new();
    // A text's words are here with its license, or not at all (spec 003 FR14). And one whose steps nobody has written yet, but only its tables, has no program that could run what it declares.
    let is_an_algorithm =
        |entry: &Entry| entry.clause.items.iter().any(|item| matches!(item, Item::Algorithm(..)));
    if !web.data.join("LICENSE.md").is_file()
        || !web.sections()?.iter().flat_map(|section| &section.entries).any(is_an_algorithm)
    {
        return Ok(out);
    }
    let (idl, wrong) = idl_of(library, web)?;
    wrong.iter().for_each(|why| println!("{}: a definition of its IDL is not read: {why}", web.name));
    let members: String =
        members_of(library, web)?.iter().map(|(name, algorithm)| format!("{name}: {algorithm}\n")).collect();
    for (name, text) in [(IDL, idl), (MEMBERS, members)] {
        let path = web.data.join(name);
        if !text.is_empty() || path.is_file() {
            out.push((path, text));
        }
    }
    Ok(out)
}

/// The module with what a text declares, if it declares something, and with its algorithms that give an object its first state.
pub fn module(web: &Web, namespace: &str, states: &[FirstState]) -> Result<Option<String>> {
    let path = web.data.join(IDL);
    if !path.is_file() {
        ensure!(states.is_empty(), "{} gives objects their first state, and has no {IDL}", web.name);
        return Ok(None);
    }
    let members = web.data.join(MEMBERS);
    let members = if members.is_file() { edition::read(&members)? } else { String::new() };
    let pair = |line: &str| -> Result<Code> {
        let (name, algorithm) =
            line.rsplit_once(": ").with_context(|| format!("`{line}` names no algorithm"))?;
        Ok(code::atom(format!("(n%{}, n%{})", code::quoted(name), code::quoted(algorithm))))
    };
    let pairs = Code::List(members.lines().map(pair).collect::<Result<_>>()?);
    let mut definitions = Definitions::new();
    // A string for each definition: what a test has can be two definitions in a row, as a copy of the IDL lists them, and no text has them so (spec 002 FR17).
    let idl = edition::read(&path)?;
    let pieces: Vec<String> = in_definitions(&idl).iter().map(|one| code::quoted(one)).collect();
    definitions.push((
        "declarations".to_string(),
        format!(
            "\n/-- The IDL of the text, read by the grammar of the Web IDL Standard. -/\nidl_fragment declarations :=\n  {}\n",
            pieces.join("\n  ")
        ),
    ));
    let doc = "The algorithms that have the steps of a member and another name than the member's own.";
    code::define("otherNames", "List (Name × Name)", doc, &pairs, &mut definitions);
    let named = |name: &String| code::atom(format!("n%{}", code::quoted(name)));
    let state = |one: &FirstState| {
        let slots = Code::List(one.slots.iter().map(named).collect()).flat(false);
        code::atom(format!(
            "({}, {}, {slots})",
            named(&one.interface).flat(false),
            named(&one.algorithm).flat(false)
        ))
    };
    let doc = "The algorithms that give the objects of an interface their first state, each with the slots that it sets.";
    let states = Code::List(states.iter().map(state).collect());
    code::define("firstStates", "List (Name × Name × List Name)", doc, &states, &mut definitions);
    let doc = format!("What the {} declares in IDL.", web.title);
    let imports = vec!["Web.Meta.Fragment".to_string()];
    let options = vec!["maxRecDepth 100000".to_string()];
    Ok(Some(code::module(&Module { imports, doc, definitions, options }, &format!("{namespace}.Declared"))))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 020 FR1: each member of an interface needs steps, and these have none of their own: a constant, `[Default]`, an attribute that inherits its getter, one that is only read, a constructor of an
    /// event, what a script has. An attribute that reflects, and an event handler, have what HTML says of all of them, unless they have steps of their own.
    #[test]
    fn a_member_needs_steps() {
        let page = "<pre class=idl>interface A { constructor(); const long x = 1; attribute long <a href=#b>b</a>; readonly attribute long <a href=#c>c</a>; [Default] object toJSON();
            undefined <a href=#d>d</a>(); undefined <a href=#d>d</a>(long e); static long <a href=#e>e</a>(); getter DOMString (unsigned long i); iterable&lt;DOMString, long>; stringifier;
            [Reflect] attribute DOMString <a href=#f>f</a>; attribute EventHandler <a href=#g>ong</a>; inherit attribute long <a href=#h>h</a>; };
            interface Event { constructor(); }; interface Talk : Event { constructor(); }; callback interface Called { undefined handle(); }; typedef long EventHandler;</pre>";
        let page = Standard::parse(page).expect("the page reads");
        let mut idl = Idl::default();
        page.idl().iter().for_each(|block| idl.add(Idl::of(&idl::in_text(block, "a")).expect("it reads")));
        let [reflected, handler] = OF_ALL.map(|(name, _)| name);
        let wanted: Vec<(String, String, Option<&str>)> = steps_wanted(&idl);
        let of = |link: &str, name: &str, shared| (link.to_string(), name.to_string(), shared);
        assert_eq!(
            wanted,
            [
                of("", "new A", None),
                of("a#b", "get A.b", None),
                of("a#b", "set A.b", None),
                of("a#c", "get A.c", None),
                of("a#d", "A.d", None),
                of("a#d", "A.d#2", None),
                of("a#e", "static A.e", None),
                of("", "determine the value of an indexed property of A", None),
                of("", "supported property indices of A", None),
                of("", "value pairs to iterate over of A", None),
                of("", "stringification behavior of A", None),
                of("a#f", "get A.f", Some(reflected)),
                of("a#f", "set A.f", Some(reflected)),
                of("a#g", "get A.ong", Some(handler)),
                of("a#g", "set A.ong", Some(handler)),
                of("a#h", "set A.h", None),
            ]
        );
    }

    /// spec 020 FR2: the definitions of a page's IDL are cut where one ends, whatever a comment or a string has in it, and an index at the end repeats none.
    #[test]
    fn a_definition_ends_at_its_semicolon() {
        let block = "  interface A {\n    // a comment; } with both\n    attribute DOMString a;\n  };\n  enum E { \"a;}\" }; /* } */ typedef long T;\n";
        let all: Vec<String> = definitions(block).iter().map(|one| tidy(one)).collect();
        assert_eq!(all.len(), 3, "{all:?}");
        assert_eq!(all[0], "interface A {\n  // a comment; } with both\n  attribute DOMString a;\n};");
        assert!(all[1].contains("\"a;}\"") && all[2].ends_with("typedef long T;"), "{all:?}");
        assert_eq!(words_of("interface  A\n{ };"), "interface A { };");
        // The index has the comment behind `T` in front of what comes next there.
        let page = ["typedef long T;\n// what T is".to_string(), "interface A { };".to_string()];
        let index = "typedef long T;\n// what T is\n\ninterface A { };".to_string();
        assert_eq!(
            idl_in(&[&page[..], &[index]].concat()),
            ("typedef long T;\n\ninterface A { };\n".to_string(), vec![])
        );
        // A mixin has the name that it has where it is defined, also where a text includes it by an older one.
        let includes = ["interface A { };\nA includes B;\nA includes HTMLOrForeignElement;".to_string()];
        assert_eq!(
            idl_in(&includes).0,
            "interface A { };\n\nA includes B;\n\nA includes HTMLOrSVGOrMathMLElement;\n"
        );
        // spec 002 FR17: each is a string of its own in the module, the blank lines inside of one with it.
        let idl = "interface A {\n  attribute long a;\n\n  attribute long b;\n};\n\n// c\ninterface C {\n\n};\n\nenum E { \"e\" };\n";
        assert_eq!(
            in_definitions(idl),
            [
                "interface A {\n  attribute long a;\n\n  attribute long b;\n};",
                "// c\ninterface C {\n\n};",
                "enum E { \"e\" };"
            ]
        );
    }

    /// spec 020 FR2, spec 016 FR5: what a proposal adds to a page's IDL stands so in the proposal's own document, and the page does not have it yet. A member can stand there within a whole definition and here
    /// in a partial one.
    #[test]
    fn what_proposals_add_is_in_their_documents() {
        let page = Idl::of("dictionary D { required long a; }; namespace N { undefined f(); };").unwrap();
        let document = idl_of_a_source(
            "text <pre class=\"idl\">dictionary D { required long a; boolean b = false; };\nnamespace N { undefined f(); };</pre> and\n\
             <pre class=\"idl\">partial namespace N { Promise&lt;any> g(any x); };\n[Exposed=*] interface I { constructor(any x); };</pre>",
        )
        .unwrap();
        let (page, document) = (page.declared(), document.declared());
        let wrong = |lines: &[&str]| {
            let all = more_in(&format!("# from i, f, s\n{}\n", lines.join("\n"))).unwrap();
            wrongly_more(&all[0], &declared_by(&all).unwrap(), &page, &document).unwrap()
        };
        let b = "partial dictionary D { boolean b = false; };";
        let g = "partial namespace N { Promise<any> g(any x); };";
        let i = "[Exposed=*] interface I { constructor(any x); };";
        assert_eq!(wrong(&[b, g, i]), None);
        assert_eq!(wrong(&[b, "# not N.g: nobody has it", i]), None);
        // A newer version of the text is there for one definition.
        assert_eq!(wrong(&[i, "# not the rest: the page comes to it with its next version"]), None);
        assert!(wrong(&[b, i]).unwrap().ends_with("has that") && wrong(&[i]).unwrap().ends_with("D.b, N.g"));
        for (lines, says) in [
            // Another default value, another argument, another place where it is, and a member that nobody has.
            ([b, g, i, "partial dictionary D { boolean b = true; };"], "D.b does not stand so"),
            ([b, g, i, "partial namespace N { Promise<any> g(long x); };"], "N.g does not stand so"),
            ([b, g, i, "[Exposed=Window] interface I { constructor(any x); };"], "[I] does not stand so"),
            ([b, g, i, "partial namespace N { undefined h(); };"], "N.h does not stand so"),
            // What the page has got since.
            ([b, g, i, "partial namespace N { undefined f(); };"], "the page has N.f too"),
            // What the document has besides: a whole definition, a member of one, an attribute, and a member of one of the page's.
            ([b, g, "", ""], "the document declares I "),
            ([b, g, "[Exposed=*] interface I { };", ""], "the document declares I.constructor "),
            ([b, g, "interface I { constructor(any x); };", ""], "the document declares [I] "),
            ([b, i, "", ""], "the document declares N.g "),
            // A name that is written down all the same, one that the document has not, and one that the page has.
            ([b, g, i, "# not N.g: nobody has it"], "N.g is no name"),
            ([b, g, i, "# not N.h: nobody has it"], "N.h is no name"),
            ([b, g, i, "# not N.f: nobody has it"], "N.f is no name"),
        ] {
            let found = wrong(&lines).unwrap_or_default();
            assert!(found.starts_with(says), "{lines:?}: {found}");
        }
    }

    /// spec 020 FR2: the file says of each definition which document it is from.
    #[test]
    fn what_proposals_add_has_its_document() {
        let all = more_in(
            "# Why.\n\n# from i, a/b.bs, A section, or two\ninterface A {};\n\n# from j, c, d\ntypedef long B;\ntypedef long C;\n",
        );
        let of = |more: &More| (more.input.clone(), more.file.clone(), more.definitions.len());
        assert_eq!(
            all.unwrap().iter().map(of).collect::<Vec<_>>(),
            [("i".into(), "a/b.bs".into(), 1), ("j".into(), "c".into(), 2)]
        );
        for wrong in [
            "interface A {};\n",
            "# from i, a\ninterface A {};\n",
            "# from i, a, b\n# from j, c, d\ntypedef long B;\n",
            // A name that is left out has a reason, and stands under its document.
            "# from i, a, b\n# not A.b\n",
            "# from i, a, b\n# not A.b: \n",
            "# not A.b: nobody has it\n",
        ] {
            assert!(more_in(wrong).is_err(), "{wrong}");
        }
    }

    /// spec 020 FR2 (Web IDL §2.5.6): the setter of an indexed property gives a Completion Record, and the supported indices are a List for whoever asks, also where several interfaces share one algorithm.
    #[test]
    fn what_web_idl_asks_is_no_member() {
        for one in [
            "supported property indices of SVGPointList",
            "supported property names of A",
            "value pairs to iterate over of A",
            "after creating A",
        ] {
            assert!(is_asked_by_web_idl(one) && !is_run_by_web_idl(one), "{one}");
        }
        for one in ["set the value of an existing indexed property of SVGPointList", "A.b", "new A"] {
            assert!(!is_asked_by_web_idl(one), "{one}");
        }
    }

    /// spec 020 FR2 (Web IDL §2.5.6, §2.5.8): what the steps of a member are called when nothing else is said.
    #[test]
    fn a_member_has_a_name_for_its_steps() {
        let idl = Idl::of(
            "interface A { constructor(); constructor(long a); undefined b(); undefined b(long c); static undefined b(); getter DOMString (unsigned long i); \
             getter DOMString (DOMString n); setter undefined (DOMString n, DOMString v); deleter undefined (DOMString n); };",
        )
        .expect("it reads");
        let part = idl.parts().next().expect("there is one");
        let names: Vec<String> = part.members.iter().flat_map(|member| own_names(member, 1)).collect();
        assert_eq!(
            names,
            [
                "new A#2",
                "new A#2",
                "A.b#2",
                "A.b#2",
                "static A.b#2",
                "determine the value of an indexed property of A",
                "determine the value of a named property of A",
                "set the value of a new named property of A",
                "set the value of an existing named property of A",
                "delete an existing named property of A",
            ]
        );
        assert_eq!(
            for_another("get HTMLInputElement.form", "HTMLInputElement", "B").as_deref(),
            Some("get B.form")
        );
    }

    /// spec 020 FR2: a parameter that no argument of the IDL would reach is found: neither one with its name, nor one at its place that no other parameter takes. The object, which stands first, and an
    /// optional one need none.
    #[test]
    fn a_parameter_without_an_argument_is_found() {
        let missing = |taken: &str, arguments: &str, is_static: bool| {
            let taken: Vec<(String, bool)> = taken
                .split_whitespace()
                .map(|one| (one.trim_end_matches('?').to_string(), one.ends_with('?')))
                .collect();
            let arguments: Vec<String> = arguments.split_whitespace().map(str::to_string).collect();
            without_an_argument(&taken, &arguments, is_static).join(" ")
        };
        assert_eq!(missing("thisObject url base", "url base", false), "");
        // `namedItem(DOMString name)`, whose steps call it _key_ (DOM §4.2.10.2).
        assert_eq!(missing("thisObject key", "name", false), "");
        assert_eq!(missing("url base", "url base", true), "");
        assert_eq!(missing("thisObject a b", "b", false), "a");
        assert_eq!(missing("thisObject a b? c", "a", false), "c");
    }

    /// spec 020 FR1: the slots that an algorithm sets of an object are those of its own steps and of what it gives the object to, however deep, and no others.
    #[test]
    fn slots_that_an_algorithm_sets_are_found() {
        let mut all = Algorithms::new();
        let mut add = |name: &str, params: &[&str], lines: &[&str]| {
            let lines = crate::file::steps(lines, 1, 0).expect("they read");
            all.insert(name.to_string(), (params.iter().map(|one| one.to_string()).collect(), lines));
        };
        add(
            "initial A",
            &["object"],
            &["set object.[[path]] = « »", "perform Begin(1, object)", "set other.[[not this]] = 1"],
        );
        add("Begin", &["n", "it"], &["if n is 1 then", "  set it.[[style]] = \"\"", "perform Begin(n, it)"]);
        let mut slots = BTreeSet::new();
        slots_that_are_set("initial A", 0, &all, &mut BTreeSet::new(), &mut slots);
        assert_eq!(slots.into_iter().collect::<Vec<_>>(), ["path", "style"]);
    }

    /// spec 010 FR7, spec 020 FR2: a correction of the IDL names its page, and takes the place of one definition that the text has.
    #[test]
    fn corrections_of_the_idl_are_about_what_is_there() {
        let all = corrected_in(
            "# Why.\n\ncorrection a-page\nenum E { \"b\" };\nbecomes\nenum E { \"b\", \"none\" };\n",
        )
        .unwrap();
        assert_eq!(all[0].page, "a-page");
        let (idl, other) =
            ("interface A {\n\n  attribute E e;\n};\n\nenum E { \"b\" };\n", "enum E { \"c\" };\n");
        let corrected = with_corrections(idl, &all).unwrap();
        assert_eq!(corrected, "interface A {\n\n  attribute E e;\n};\n\nenum E { \"b\", \"none\" };\n");
        assert!(
            format!("{:#}", with_corrections(other, &all).unwrap_err())
                .starts_with("a-page: the IDL has no ")
        );
        for wrong in ["", "correction a\nenum E { \"b\" };\n", "correction a\nbecomes\nenum E { \"b\" };\n"] {
            assert!(corrected_in(wrong).is_err(), "{wrong}");
        }
    }
}
