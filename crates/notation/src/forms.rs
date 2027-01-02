//! What texts say in tables of a fixed form: what a property or a descriptor of CSS is, what an attribute of SVG is, and what an element of SVG has (spec 020 FR1, spec 022 FR1,
//! spec 060 FR12).
//!
//! ```html
//! <table class="propdef def"><tr><th>Name:<td><dfn id=FillProperty>fill</dfn><tr><th>Value:<td>&lt;paint><tr><th>Initial:<td>black …</table>
//! ```
//!
//! Each gives rows of one table for the whole text: `properties`, `attributes`, `elements`, and `groups` for what the summary of an element calls by one name, “core attributes — ‘id’,
//! ‘tabindex’, …”. A row is printed again, and what is printed has to be the words of the page. What does not come back as it stands is not read, and says so.

use std::collections::{BTreeMap, BTreeSet};

use crate::ebnf;
use crate::whatwg::{Element, Node, Standard};

/// What a row has in a column.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Cell {
    /// Words as they are published.
    Words(String),
    List(Vec<Cell>),
    /// Its table has no such line.
    Nothing,
}

/// A table of a text, whose rows can come from many places in it.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Table {
    pub columns: Vec<String>,
    pub rows: Vec<Vec<Cell>>,
}

/// A place in the page that gives rows.
#[derive(Clone, Debug)]
pub struct Place {
    /// Which table they are in, and which of its rows they are.
    pub table: String,
    pub rows: Vec<usize>,
    /// The pieces of the page in each of its lines, with the columns that are made of them.
    pub lines: Vec<(BTreeSet<usize>, Vec<String>)>,
}

impl Place {
    /// The columns that are made of some pieces, if all of these are in it.
    pub fn columns_of(&self, pieces: &BTreeSet<usize>) -> Option<Vec<&str>> {
        let is_there = |piece: &usize| self.lines.iter().any(|(own, _)| own.contains(piece));
        if pieces.is_empty() || !pieces.iter().all(is_there) {
            return None;
        }
        let of_it = self.lines.iter().filter(|(own, _)| !own.is_disjoint(pieces));
        Some(of_it.flat_map(|(_, columns)| columns.iter().map(String::as_str)).collect())
    }
}

/// All that a text says in such tables.
#[derive(Clone, Debug, Default)]
pub struct Forms {
    pub tables: BTreeMap<String, Table>,
    pub places: Vec<Place>,
    /// What has one of the forms and is not read: its words, and why.
    pub others: Vec<(String, String)>,
    /// The id of the last heading.
    heading: String,
}

/// The lines of the table of a property, a descriptor or a feature of a media query, in the order of the columns.
const OF_A_PROPERTY: &[&str] = &[
    "Name",
    "For",
    "Value",
    "New values",
    "Type",
    "Initial",
    "Applies to",
    "Inherited",
    "Percentages",
    "Media",
    "Computed value",
    "Used value",
    "Canonical order",
    "Animation type",
    "Animatable",
    "Logical property group",
];

/// How some tables call a line that has another name in all others.
const ALSO: &[(&str, &str)] = &[
    // SVG 2, `stroke-linejoin` and `ry`
    ("Animation Type", "Animation type"),
    ("Animatable type", "Animation type"),
    // SVG 2, the attributes of gradients: the name of the term that it links to
    ("initial value", "Initial value"),
];

/// Those of an attribute.
const OF_AN_ATTRIBUTE: &[&str] = &["Name", "Value", "Initial value", "Animatable"];

/// Those of an element, with the columns that each gives.
const OF_AN_ELEMENT: &[(&str, &[&str])] = &[
    ("Categories", &["Categories"]),
    ("Content model", &["Content model", "Groups of elements", "Elements"]),
    ("Attributes", &["Groups of attributes", "Attributes"]),
    ("Geometry properties", &["Geometry properties"]),
    ("DOM Interfaces", &["DOM Interfaces"]),
];

type Read<T> = Result<T, String>;
type Row = Vec<Cell>;
type Lines = Vec<(BTreeSet<usize>, Vec<String>)>;

/// What one place says: the table that its rows are in, that table's columns, the rows, and what each is made of.
type Found = (&'static str, Vec<&'static str>, Vec<Row>, Lines);

fn children(element: &Element) -> impl Iterator<Item = &Element> {
    element
        .children
        .iter()
        .filter_map(|node| if let Node::Element(child) = node { Some(child) } else { None })
}

/// The elements for which something holds, the outer ones only.
fn every<'a>(element: &'a Element, is_one: &dyn Fn(&Element) -> bool) -> Vec<&'a Element> {
    children(element)
        .flat_map(|child| if is_one(child) { vec![child] } else { every(child, is_one) })
        .collect()
}

fn with_class<'a>(element: &'a Element, class: &str) -> Vec<&'a Element> {
    every(element, &|one| one.has_class(class))
}

/// The words in some nodes with single spaces, and a `•` in front of each item of a list. The sign that links to itself is none of them.
fn words<'a>(nodes: impl IntoIterator<Item = &'a Node>) -> String {
    fn go<'a>(nodes: impl IntoIterator<Item = &'a Node>, out: &mut String) {
        for node in nodes {
            match node {
                Node::Text(piece) => *out += piece,
                Node::Element(child) if child.has_class("self-link") || child.has_class("dfn-panel") => {}
                Node::Element(child) => {
                    match child.name.as_str() {
                        "li" => *out += " • ",
                        "br" => out.push(' '),
                        _ => {}
                    }
                    go(&child.children, out);
                    if matches!(child.name.as_str(), "li" | "ul" | "p" | "div") {
                        out.push(' ');
                    }
                }
            }
        }
    }
    let mut out = String::new();
    go(nodes, &mut out);
    out.split_whitespace().collect::<Vec<_>>().join(" ")
}

/// The words of an element's own content.
fn said(element: &Element) -> String {
    words(&element.children)
}

/// The numbers of the pieces in some elements.
fn pieces(elements: &[&Element]) -> BTreeSet<usize> {
    fn go(element: &Element, out: &mut BTreeSet<usize>) {
        for node in &element.children {
            match node {
                Node::Text(piece) => drop(out.insert(piece.number)),
                Node::Element(child) => go(child, out),
            }
        }
    }
    let mut out = BTreeSet::new();
    elements.iter().for_each(|element| go(element, &mut out));
    out
}

/// The definitions in a cell, each with its id, which are all that it says: `x, y`.
fn defined(cell: &Element) -> Read<Vec<(String, String)>> {
    let one = |one: &Element| (one.attribute("id").to_string(), said(one));
    let names: Vec<(String, String)> =
        every(cell, &|element| element.name == "dfn").into_iter().map(one).collect();
    let printed = names.iter().map(|(_, name)| name.as_str()).collect::<Vec<_>>().join(", ");
    if names.is_empty() || printed != said(cell) {
        return Err(format!("“{}” is no definition", said(cell)));
    }
    Ok(names)
}

/// A line of a table of two columns or of a list of terms: “Value:” and its cell. The colon is no part of the name.
struct Line<'a> {
    name: String,
    head: &'a Element,
    cell: &'a Element,
}

/// CSS 2 has the names of a property in a term, `'margin-top', 'margin-bottom'`, each with its id, and the lines in a table below it, which don't close their cells and say nothing of a colon.
///
/// ```html
/// <div class="propdef"><dl><dt><span class="index-def"><a name="propdef-float" class="propdef-title"><strong>'float'</strong></a></span>
/// <dd><table class="propinfo"><tr><td><em>Value:</em><td>left | right | none | inherit …</table></dl></div>
/// ```
fn property_of_css2(block: &Element) -> Read<Found> {
    let terms = every(block, &|one| one.has_class("propdef-title"));
    let tables = every(block, &|one| one.name == "table" && one.has_class("propinfo"));
    let [table] = tables[..] else { return Err(format!("{} tables for a property", tables.len())) };
    let one =
        |term: &&Element| (term.attribute("name").to_string(), said(term).trim_matches('\'').to_string());
    let names: Vec<(String, String)> = terms.iter().map(one).collect();
    if names.is_empty() || names.iter().any(|(id, name)| id.is_empty() || name.is_empty()) {
        return Err("it has no name".to_string());
    }
    let (mut cells, mut from) =
        (Vec::new(), vec![(pieces(&terms), vec!["Id".to_string(), "Name".to_string()])]);
    for Line { name, head, cell } in lines(table)? {
        from.push((pieces(&[head, cell]), vec![name.clone()]));
        cells.push((name, Cell::Words(said(cell))));
    }
    let cells = in_columns(&OF_A_PROPERTY[1..], cells)?;
    Ok(("properties", with_id(OF_A_PROPERTY), named(names, &cells), from))
}

fn lines(element: &Element) -> Read<Vec<Line<'_>>> {
    let line = |head: &'_ Element| {
        let name = said(head).trim_end_matches(':').trim_end().to_string();
        ALSO.iter().find(|(also, _)| *also == name).map_or(name, |(_, usual)| usual.to_string())
    };
    let mut out = Vec::new();
    if element.name == "dl" {
        let mut term = None;
        for child in children(element) {
            match (child.name.as_str(), term.take()) {
                ("dt", None) => term = Some(child),
                ("dd", Some(head)) => out.push(Line { name: line(head), head, cell: child }),
                _ => return Err("a term without one description".to_string()),
            }
        }
        return if term.is_none() { Ok(out) } else { Err("a term without a description".to_string()) };
    }
    for row in every(element, &|one| one.name == "tr") {
        let cells: Vec<&Element> = children(row).collect();
        let [head, cell] = cells[..] else { return Err(format!("a line with {} cells", cells.len())) };
        out.push(Line { name: line(head), head, cell });
    }
    Ok(out)
}

/// The cells of a row in the order of some columns, from what its lines say. A line that is none of the columns stops it, and so does one that is there twice.
fn in_columns(columns: &[&str], said: Vec<(String, Cell)>) -> Read<Row> {
    let mut out = vec![Cell::Nothing; columns.len()];
    for (name, cell) in said {
        let Some(at) = columns.iter().position(|column| *column == name) else {
            return Err(format!("no line of these tables is called “{name}”"));
        };
        if out[at] != Cell::Nothing {
            return Err(format!("“{name}” is there twice"));
        }
        out[at] = cell;
    }
    Ok(out)
}

fn with_id(columns: &[&'static str]) -> Vec<&'static str> {
    [&["Id"], columns].concat()
}

/// A row for each name that shares the cells behind it.
fn named(names: Vec<(String, String)>, cells: &[Cell]) -> Vec<Row> {
    let row =
        |(id, name)| [Cell::Words(id), Cell::Words(name)].into_iter().chain(cells.iter().cloned()).collect();
    names.into_iter().map(row).collect()
}

/// The rows of the table of a property, one for each of its names, with the id in front. `given` is the term that has the name where the table has none.
fn property(element: &Element, given: Option<&Element>) -> Read<Found> {
    let mut names: Vec<(String, String)> = Vec::new();
    let (mut cells, mut from) = (Vec::new(), Vec::new());
    for Line { name, head, cell } in lines(element)? {
        from.push((
            pieces(&[head, cell]),
            if name == "Name" { with_id(&["Name"]) } else { vec![] },
            name.clone(),
        ));
        if name == "Name" {
            // Some name another text's property, which is no definition here.
            let as_words = || said(cell).split(", ").map(|name| (String::new(), name.to_string())).collect();
            names =
                if every(cell, &|one| one.name == "dfn").is_empty() { as_words() } else { defined(cell)? };
        } else {
            cells.push((name, Cell::Words(said(cell))));
        }
    }
    if let Some(term) = given {
        names.push((term.attribute("id").to_string(), said(term).trim_matches(['‘', '’']).to_string()));
        from.push((pieces(&[term]), with_id(&["Name"]), "Name".to_string()));
    }
    if names.is_empty() || names.iter().any(|(_, name)| name.is_empty()) {
        return Err("it has no name".to_string());
    }
    let cells = in_columns(&OF_A_PROPERTY[1..], cells)?;
    let column = |(from, of, name): (BTreeSet<usize>, Vec<&str>, String)| {
        (from, if of.is_empty() { vec![name] } else { of.into_iter().map(str::to_string).collect() })
    };
    let from = from.into_iter().map(column).collect();
    Ok(("properties", with_id(OF_A_PROPERTY), named(names, &cells), from))
}

/// The rows of a table with an attribute in each line: `‖ Name ‖ Value ‖ Initial value ‖ Animatable ‖`. None where a table has other columns, as that of SVG 2's vector effects does.
fn attributes(table: &Element) -> Option<Read<Found>> {
    let rows: Vec<Vec<&Element>> =
        every(table, &|one| one.name == "tr").into_iter().map(|row| children(row).collect()).collect();
    let (heads, rows) = rows.split_first()?;
    if heads.iter().map(|cell| said(cell)).ne(OF_AN_ATTRIBUTE.iter().map(ToString::to_string)) {
        return None;
    }
    let read = || {
        let mut out = Vec::new();
        for row in rows {
            let [name, value, initial, animatable] = row[..] else {
                return Err(format!("a line with {} cells", row.len()));
            };
            let cells = [value, initial, animatable].map(|cell| Cell::Words(said(cell)));
            out.extend(named(defined(name)?, &cells));
        }
        let columns = with_id(OF_AN_ATTRIBUTE);
        let from = vec![(pieces(&[table]), columns.iter().map(ToString::to_string).collect())];
        Ok(("attributes", columns, out, from))
    };
    Some(read())
}

/// The row of an attribute whose name is a term and whose lines are a list in its description. The term can have the value, too: `cx = "<length>"`, `href = [URL]`.
fn attribute(term: &Element, list: &Element) -> Read<Found> {
    let id = term.attribute("id").to_string();
    let [name] = with_class(term, "adef")[..] else { return Err("its term has no name".to_string()) };
    let (name, whole) = (said(name), said(term));
    let own = with_id(&["Name"]).into_iter().map(str::to_string).collect::<Vec<_>>();
    let (mut cells, mut from) = (Vec::new(), vec![(pieces(&[term]), own)]);
    if whole != name {
        let value = whole.strip_prefix(&name).and_then(|rest| rest.trim().strip_prefix("= "));
        let value = value.ok_or_else(|| format!("its term is “{whole}”"))?;
        let value = value.strip_prefix('"').and_then(|value| value.strip_suffix('"')).unwrap_or(value).trim();
        cells.push(("Value".to_string(), Cell::Words(value.to_string())));
        from[0].1.push("Value".to_string());
    }
    for Line { name, head, cell } in lines(list)? {
        from.push((pieces(&[head, cell]), vec![name.clone()]));
        cells.push((name, Cell::Words(said(cell))));
    }
    let cells = in_columns(&OF_AN_ATTRIBUTE[1..], cells)?;
    if id.is_empty() || cells.contains(&Cell::Nothing) {
        return Err("it has no id, or a line is missing".to_string());
    }
    Ok(("attributes", with_id(OF_AN_ATTRIBUTE), named(vec![(id, name)], &cells), from))
}

/// The names in some nodes, each a link, and the id that it is to when that is in the same text: `<span class=attr-name>‘<a href=…>x</a>’</span>`.
fn linked<'a>(nodes: impl IntoIterator<Item = &'a Node>) -> Vec<(String, String)> {
    let mut out = Vec::new();
    for node in nodes {
        let Node::Element(child) = node else { continue };
        if child.name == "a" {
            let target = child.attribute("href");
            let id =
                if target.contains("://") { "" } else { target.rsplit_once('#').map_or("", |(_, id)| id) };
            out.push((said(child), id.to_string()));
        } else {
            out.extend(linked(&child.children));
        }
    }
    out
}

/// A name for several elements or attributes, with these: “core attributes — ‘id’, ‘tabindex’”.
type Group = (String, Vec<String>);
/// A name with the id that it links to.
type Single = (String, String);

/// What the items of some lists in a summary are: groups, and then single names, each with the id that it links to.
fn listed(cell: &Element) -> Read<(Vec<Group>, Vec<Single>)> {
    let (mut groups, mut single) = (Vec::new(), Vec::new());
    for item in children(cell).filter(|one| one.name == "ul").flat_map(children) {
        let is_of_the_group = |node: &&Node| matches!(node, Node::Element(one) if one.has_class("expanding"));
        let names = linked(item.children.iter().filter(|node| !is_of_the_group(node)));
        let [(name, id)] = &names[..] else { return Err(format!("an item with {} names", names.len())) };
        match with_class(item, "expanding")[..] {
            [] => single.push((name.clone(), id.clone())),
            [members] if single.is_empty() => {
                groups.push((
                    name.clone(),
                    linked(&members.children).into_iter().map(|(name, _)| name).collect(),
                ));
            }
            _ => return Err(format!("the group “{name}” stands behind a single name")),
        }
    }
    Ok((groups, single))
}

/// A group as it is printed.
fn show_group((name, members): &Group) -> String {
    let members: Vec<String> = members.iter().map(|member| format!("‘{member}’")).collect();
    format!("• {name} — {}", members.join(", ")).trim_end().to_string()
}

fn as_list<'a>(names: impl IntoIterator<Item = &'a String>) -> Cell {
    Cell::List(names.into_iter().map(|name| Cell::Words(name.clone())).collect())
}

/// What the line of a summary says: the cells of its columns, how they are printed, and the groups that it names.
fn line_of_an_element(line: &str, cell: &Element) -> Read<(Vec<Cell>, String, Vec<Group>)> {
    Ok(match line {
        "Categories" => {
            let words = said(cell);
            let names: Vec<String> =
                words.split(", ").filter(|_| words != "None").map(str::to_string).collect();
            let printed = if names.is_empty() { "None".to_string() } else { names.join(", ") };
            (vec![as_list(&names)], printed, vec![])
        }
        "Content model" => {
            let (groups, single) = listed(cell)?;
            if !single.is_empty() {
                return Err("an element stands in a list of groups".to_string());
            }
            // What stands before the groups introduces them, and behind them are single elements.
            let at =
                cell.children.iter().position(|node| matches!(node, Node::Element(one) if one.name == "ul"));
            let (before, after) = cell.children.split_at(at.unwrap_or(cell.children.len()));
            let before = words(before);
            let after = linked(after.iter().skip(1));
            let elements: Vec<String> = after.into_iter().map(|(name, _)| name).collect();
            let parts = std::iter::once(before.clone()).chain(groups.iter().map(show_group));
            let parts = parts.chain((!elements.is_empty()).then(|| elements.join(", ")));
            let printed = parts.collect::<Vec<_>>().join(" ");
            let cells =
                vec![Cell::Words(before), as_list(groups.iter().map(|(name, _)| name)), as_list(&elements)];
            (cells, printed, groups)
        }
        "Attributes" => {
            let (groups, single) = listed(cell)?;
            let shown = single.iter().map(|(name, _)| format!("• ‘{name}’"));
            let printed = groups.iter().map(show_group).chain(shown).collect::<Vec<_>>().join(" ");
            let pair = |(name, id): &(String, String)| as_list([name, id]);
            let single = Cell::List(single.iter().map(pair).collect());
            (vec![as_list(groups.iter().map(|(name, _)| name)), single], printed, groups)
        }
        _ => {
            let (groups, single) = listed(cell)?;
            if !groups.is_empty() {
                return Err(format!("“{line}” has a group"));
            }
            let names: Vec<String> = single.into_iter().map(|(name, _)| name).collect();
            let printed = names.iter().map(|name| format!("• {name}")).collect::<Vec<_>>().join(" ");
            (vec![as_list(&names)], printed, vec![])
        }
    })
}

/// The summary of an element: its row, and the groups that it names.
fn element(summary: &Element) -> Read<(Found, Vec<Group>)> {
    let [name] = every(summary, &|one| one.name == "dfn")[..] else {
        return Err("it has no name".to_string());
    };
    let [list] = every(summary, &|one| one.name == "dl")[..] else {
        return Err("it has no list".to_string());
    };
    let mut columns = with_id(&["Name"]);
    let mut from = vec![(pieces(&[name]), columns.iter().map(ToString::to_string).collect())];
    let mut row = vec![Cell::Words(name.attribute("id").to_string()), Cell::Words(said(name))];
    let mut groups = Vec::new();
    let mut lines = lines(list)?.into_iter().peekable();
    for (line, own) in OF_AN_ELEMENT {
        columns.extend(own.iter());
        let Some(Line { head, cell, .. }) = lines.next_if(|one| one.name == *line) else {
            // An element without geometry properties does not say so.
            if *line != "Geometry properties" {
                return Err(format!("it has no “{line}” in its place"));
            }
            row.push(Cell::List(vec![]));
            continue;
        };
        let (cells, printed, more) = line_of_an_element(line, cell)?;
        if printed != said(cell) {
            return Err(format!("“{line}” is printed as “{printed}”, and the page has “{}”", said(cell)));
        }
        from.push((pieces(&[head, cell]), own.iter().map(ToString::to_string).collect()));
        row.extend(cells);
        groups.extend(more);
    }
    if let Some(line) = lines.next() {
        return Err(format!("no line of these tables is called “{}”", line.name));
    }
    Ok((("elements", columns, vec![row], from), groups))
}

/// Words without the quotes that some texts have around the names of attributes and elements.
fn bare(words: &str) -> String {
    words.chars().filter(|one| !matches!(one, '‘' | '’')).collect()
}

/// The summary of an element as Bikeshed's texts have it, in the lines of a table: `<table class=definition-table><tr><th>Name:<td><dfn id=…>feBlend</dfn>`. Its content model is a
/// sentence, or a list of groups and elements, and stays as it is.
fn summary(table: &Element) -> Read<(Found, Vec<Group>)> {
    let mut columns = with_id(&["Name"]);
    let (mut row, mut from, mut groups) = (Vec::new(), Vec::new(), Vec::new());
    let mut lines = lines(table)?.into_iter();
    let mut line = |name: &str| {
        lines
            .next()
            .filter(|line| line.name == name)
            .ok_or_else(|| format!("it has no “{name}” in its place"))
    };
    let own = |columns: &[&str]| columns.iter().map(ToString::to_string).collect();
    let Line { head, cell, .. } = line("Name")?;
    let [(id, name)] = &defined(cell)?[..] else { return Err("it has several names".to_string()) };
    row.extend([Cell::Words(id.clone()), Cell::Words(name.clone())]);
    from.push((pieces(&[head, cell]), own(&["Id", "Name"])));
    for (name, of_it) in [
        ("Categories", &["Categories"][..]),
        ("Content model", &["Content model"]),
        ("Attributes", &["Groups of attributes", "Attributes"]),
        ("DOM Interfaces", &["DOM Interfaces"]),
    ] {
        let Line { head, cell, .. } = line(name)?;
        let words = bare(&said(cell));
        let as_words = |names: &[String]| names.join(", ");
        let (cells, printed) = match name {
            "Content model" => (vec![Cell::Words(words.clone())], words.clone()),
            "Attributes" => {
                let (more, single) = listed(cell)?;
                let more: Vec<Group> = more
                    .into_iter()
                    .map(|(name, members)| (name, members.iter().map(|member| bare(member)).collect()))
                    .collect();
                let single: Vec<(String, String)> =
                    single.into_iter().map(|(name, id)| (bare(&name), id)).collect();
                let shown = single.iter().map(|(name, _)| format!("• {name}"));
                let printed =
                    more.iter().map(|group| bare(&show_group(group))).chain(shown).collect::<Vec<_>>();
                let names = as_list(more.iter().map(|(name, _)| name));
                let pairs = Cell::List(single.iter().map(|(name, id)| as_list([name, id])).collect());
                groups.extend(more);
                (vec![names, pairs], printed.join(" "))
            }
            "Categories" if words == "None." => (vec![as_list(&[])], words.clone()),
            _ => {
                let names: Vec<String> = linked(&cell.children).into_iter().map(|(name, _)| name).collect();
                (vec![as_list(&names)], as_words(&names))
            }
        };
        // Some have a place for a new line instead of the space behind the dash.
        if printed.replace("— ", "—") != words.replace("— ", "—") {
            return Err(format!("“{name}” is printed as “{printed}”, and the page has “{words}”"));
        }
        columns.extend(of_it.iter());
        from.push((pieces(&[head, cell]), own(of_it)));
        row.extend(cells);
    }
    if let Some(line) = lines.next() {
        return Err(format!("no line of these tables is called “{}”", line.name));
    }
    Ok((("elements", columns, vec![row], from), groups))
}

/// An attribute as Bikeshed's texts have it: a term with its value, `mode = "<blend-mode>"`, and among the sentences of its description “The initial value for mode is normal.” and
/// “Animatable: yes.”. The others say what it is for, and are nothing that a table has.
fn described(term: &Element, name: &Element, description: &Element) -> Read<Found> {
    let (own, whole) = (said(name), said(term));
    let value = whole
        .strip_prefix(&own)
        .and_then(|rest| rest.strip_prefix(" = \""))
        .and_then(|rest| rest.strip_suffix('"'));
    let value = value.ok_or_else(|| format!("its term is “{whole}”"))?;
    let strings = |names: &[&str]| names.iter().map(ToString::to_string).collect::<Vec<_>>();
    let mut from = vec![(pieces(&[term]), strings(&["Id", "Name", "Value"]))];
    let mut cells = vec![("Value".to_string(), Cell::Words(value.to_string()))];
    for paragraph in children(description).filter(|one| one.name == "p") {
        let words = said(paragraph);
        let of = |start: &str| words.strip_prefix(start).and_then(|rest| rest.strip_suffix('.'));
        let found = [
            ("Initial value", format!("The initial value for {own} is ")),
            ("Animatable", "Animatable: ".to_string()),
        ]
        .into_iter()
        .find_map(|(column, start)| of(&start).map(|rest| (column, rest.to_string())));
        if let Some((column, rest)) = found {
            from.push((pieces(&[paragraph]), strings(&[column])));
            cells.push((column.to_string(), Cell::Words(rest)));
        }
    }
    let cells = in_columns(&OF_AN_ATTRIBUTE[1..], cells)?;
    Ok((
        "attributes",
        with_id(OF_AN_ATTRIBUTE),
        named(vec![(name.attribute("id").to_string(), own)], &cells),
        from,
    ))
}

/// A constant of an interface with what the text says of it: “Corresponds to value multiply.”
fn constant(term: &Element, name: &Element, description: &Element) -> Read<Found> {
    let words = said(description);
    if words.is_empty() {
        return Err("nothing is said of it".to_string());
    }
    let row = [name.attribute("id"), name.attribute("data-dfn-for"), &said(name), &words];
    let row = row.iter().map(|cell| Cell::Words(cell.to_string())).collect();
    let columns = with_id(&["Interface", "Name", "Meaning"]);
    let from = vec![(pieces(&[term, description]), columns.iter().map(ToString::to_string).collect())];
    Ok(("constants", columns, vec![row], from))
}

/// Whether a word is what a production of CSS defines: `<shape-box>`, a function, `blur()`, or a rule, `@keyframes`.
fn is_defined(word: &str) -> bool {
    let is_type = word.starts_with('<') && word.ends_with('>') && word.len() > 2;
    let is_name = |name: &str| name.starts_with(|one: char| one.is_ascii_alphabetic());
    is_type || word.strip_suffix("()").is_some_and(is_name) || word.strip_prefix('@').is_some_and(is_name)
}

/// Whether a block of code is such a grammar, though no class says so: Media Queries 5, §3 and CSS Lists 3, §4.5; and whether another element with that class is one: CSS
/// Transforms 1, §8.1, and SVG 2, §13.5.6. One with words that are struck out says what was changed.
fn is_a_grammar(block: &Element) -> bool {
    let all = said(block);
    let mut words = all.split(' ');
    (block.name == "pre" || block.has_class("prod"))
        && words.next().is_some_and(is_defined)
        && words.next() == Some("=")
        && every(block, &|one| one.name == "del").is_empty()
}

/// The productions of a block of a CSS grammar (CSS Values and Units, 2.1): `<shape-box> = border-box | …`, `blur() = blur( <length>? )`. One ends where the next word is defined.
fn productions(block: &Element) -> Read<Found> {
    let all = said(block);
    let words: Vec<&str> = all.split(' ').collect();
    let starts: Vec<usize> =
        (0..words.len()).filter(|&at| is_defined(words[at]) && words.get(at + 1) == Some(&"=")).collect();
    if starts.first() != Some(&0) {
        return Err("its first word is not what it defines".to_string());
    }
    let ids = every(block, &|one| one.name == "dfn");
    let mut rows = Vec::new();
    for (n, &start) in starts.iter().enumerate() {
        let definition = words[start + 2..starts.get(n + 1).copied().unwrap_or(words.len())].join(" ");
        if definition.is_empty() {
            return Err(format!("“{}” has no definition", words[start]));
        }
        let id = ids.iter().find(|one| said(one) == words[start]).map_or("", |one| one.attribute("id"));
        rows.push([id, words[start], &definition].map(|cell| Cell::Words(cell.to_string())).to_vec());
    }
    let columns = with_id(&["Name", "Definition"]);
    let from = vec![(pieces(&[block]), columns.iter().map(ToString::to_string).collect())];
    Ok(("productions", columns, rows, from))
}

impl Forms {
    /// Put the name of the text in front of each table's.
    pub fn name_after(&mut self, text: &str) {
        let named = |name: &String| format!("{text}-{name}");
        self.tables =
            std::mem::take(&mut self.tables).into_iter().map(|(name, table)| (named(&name), table)).collect();
        self.places.iter_mut().for_each(|place| place.table = named(&place.table));
    }

    /// Leave a table out, with the places that it is made of.
    pub fn leave(&mut self, name: &str) {
        self.tables.remove(name);
        self.places.retain(|place| place.table != name);
    }

    /// Take what one place says, or say why it is not read.
    fn take(&mut self, found: Read<Found>, of: &Element) {
        match found {
            Ok((table, columns, rows, lines)) => {
                let columns = columns.iter().map(ToString::to_string).collect();
                let own =
                    self.tables.entry(table.to_string()).or_insert_with(|| Table { columns, rows: vec![] });
                let first = own.rows.len();
                self.places.push(Place {
                    table: table.to_string(),
                    rows: (first..first + rows.len()).collect(),
                    lines,
                });
                own.rows.extend(rows);
            }
            Err(why) => self.others.push((said(of), why)),
        }
    }

    /// The groups that the summaries name, once each. The same name has to mean the same everywhere.
    fn group(&mut self, groups: Vec<Group>) -> Read<()> {
        let columns = ["Name", "Members"].map(str::to_string).to_vec();
        let own = self.tables.entry("groups".to_string()).or_insert_with(|| Table { columns, rows: vec![] });
        for (name, members) in groups {
            let row = vec![Cell::Words(name.clone()), as_list(&members)];
            match own.rows.iter().find(|known| known[0] == row[0]) {
                Some(known) if *known != row => return Err(format!("“{name}” has other members elsewhere")),
                Some(_) => {}
                None => own.rows.push(row),
            }
        }
        Ok(())
    }

    fn read(&mut self, around: &Element) {
        let mut term: Option<&Element> = None;
        let mut before: Option<&Element> = None;
        for child in children(around) {
            let has = |classes: &[&str]| classes.iter().any(|class| child.has_class(class));
            // “attributes are defined with an attribute definition table, which looks like this:” (SVG 2, 4.2)
            let is_shown = before.is_some_and(|before| said(before).ends_with("looks like this:"));
            before = Some(child);
            if is_shown || has(&["example", "note", "illegal", "bad"]) {
                continue;
            }
            if child.name == "dt" {
                term = Some(child);
            }
            if matches!(child.name.as_str(), "h1" | "h2" | "h3" | "h4" | "h5" | "h6")
                && !child.attribute("id").is_empty()
            {
                self.heading = child.attribute("id").to_string();
            }
            let is_table = child.name == "table";
            if is_table && has(&["attrdef"]) {
                if let Some(mut found) = attributes(child) {
                    // One without an id of its own is what its section is about: `pathLength`.
                    for row in found.iter_mut().flat_map(|(_, _, rows, _)| rows) {
                        if row[0] == Cell::Words(String::new()) {
                            row[0] = Cell::Words(self.heading.clone());
                        }
                    }
                    self.take(found, child);
                }
            } else if is_table && has(&["propdef", "descdef"]) {
                self.take(property(child, None), child);
            } else if child.name == "div" && has(&["propdef"]) {
                self.take(property_of_css2(child), child);
            } else if has(&["element-summary"]) {
                let found = element(child).and_then(|(found, groups)| self.group(groups).map(|()| found));
                self.take(found, child);
            } else if is_table && has(&["definition-table"]) {
                let found = summary(child).and_then(|(found, groups)| self.group(groups).map(|()| found));
                self.take(found, child);
            } else if child.name == "pre" && has(&["prod"]) || is_a_grammar(child) {
                self.take(productions(child), child);
            } else if let ("dd", Some(term)) = (child.name.as_str(), term) {
                // The lines of an attribute or a property are a list in the description of its name.
                let lists =
                    every(child, &|one| one.has_class("attrdef-svg2") || one.has_class("propdef-svg2"));
                for list in &lists {
                    let is_attribute = list.has_class("attrdef-svg2");
                    self.take(
                        if is_attribute { attribute(term, list) } else { property(list, Some(term)) },
                        list,
                    );
                }
                // SVG 2 has a whole table in such a term.
                let is_sentence = every(term, &|one| one.name == "table").is_empty();
                let of_kind = |kind: &str| {
                    every(term, &|one| {
                        is_sentence && one.name == "dfn" && one.attribute("data-dfn-type") == kind
                    })
                };
                match (&of_kind("element-attr")[..], &of_kind("const")[..]) {
                    ([name], _) => self.take(described(term, name, child), term),
                    (_, [name]) => self.take(constant(term, name, child), term),
                    _ => {}
                }
                if lists.is_empty() {
                    self.read(child);
                }
            } else {
                self.read(child);
            }
        }
    }

    /// Read the grammar in the block that has these pieces: a row for each production, with its name and its definition (`ebnf`).
    pub fn add_grammar(&mut self, page: &Standard, name: &str, pieces_of_it: &BTreeSet<usize>) -> Read<()> {
        let is_it =
            |element: &Element| element.name == "pre" && !pieces(&[element]).is_disjoint(pieces_of_it);
        let [block] = every(page.root(), &is_it)[..] else {
            return Err(format!("`{name}` is no block of the page"));
        };
        let productions = ebnf::read(&said(block)).map_err(|why| format!("`{name}`: {why}"))?;
        let columns = vec!["Name".to_string(), "Definition".to_string()];
        let rows: Vec<Row> =
            productions.iter().map(|one| vec![Cell::Words(one.name.clone()), one.definition()]).collect();
        let lines = vec![(pieces(&[block]), columns.clone())];
        self.places.push(Place { table: name.to_string(), rows: (0..rows.len()).collect(), lines });
        self.tables.insert(name.to_string(), Table { columns, rows });
        Ok(())
    }

    /// Read the style sheet that has these pieces: a row with its unit and its text, in which single spaces stand for the white space.
    pub fn add_style_sheet(
        &mut self,
        page: &Standard,
        table: &str,
        unit: &str,
        pieces_of_it: &BTreeSet<usize>,
    ) -> Read<()> {
        let is_it =
            |element: &Element| element.name == "pre" && !pieces(&[element]).is_disjoint(pieces_of_it);
        let [block] = every(page.root(), &is_it)[..] else {
            return Err(format!("`{unit}` is no block of the page"));
        };
        let columns = vec!["Unit".to_string(), "Style sheet".to_string()];
        let own = self
            .tables
            .entry(table.to_string())
            .or_insert_with(|| Table { columns: columns.clone(), rows: vec![] });
        own.rows.push(vec![Cell::Words(unit.to_string()), Cell::Words(said(block))]);
        let rows = vec![own.rows.len() - 1];
        self.places.push(Place { table: table.to_string(), rows, lines: vec![(pieces(&[block]), columns)] });
        Ok(())
    }

    /// Read the table that has these pieces, whatever it is about: its first row has the names of the columns, and `wanted` are those that are asked for, from 0. A name over
    /// several columns is that of the first, and the others have it with their number: “Static Features”, “Static Features 2”.
    pub fn add_table(
        &mut self,
        page: &Standard,
        name: &str,
        pieces_of_it: &BTreeSet<usize>,
        wanted: &[usize],
    ) -> Read<()> {
        let is_it =
            |element: &Element| element.name == "table" && !pieces(&[element]).is_disjoint(pieces_of_it);
        let [table] = every(page.root(), &is_it)[..] else {
            return Err(format!("`{name}` is no table of the page"));
        };
        let mut rows =
            every(table, &|one| one.name == "tr").into_iter().map(|row| children(row).collect::<Vec<_>>());
        let head = rows.next().filter(|heads| heads.iter().all(|cell| cell.name == "th"));
        let head = head.ok_or_else(|| format!("the first row of `{name}` does not name its columns"))?;
        let mut heads: Vec<String> = Vec::new();
        for cell in head {
            heads.push(said(cell));
            let more = cell.attribute("colspan").parse::<usize>().unwrap_or(1);
            heads.extend((2..=more).map(|n| format!("{} {n}", said(cell))));
        }
        let columns: Option<Vec<String>> = wanted.iter().map(|at| heads.get(*at).cloned()).collect();
        let columns = columns.ok_or_else(|| format!("`{name}` has {} columns", heads.len()))?;
        let mut read = Table { columns: columns.clone(), rows: vec![] };
        for row in rows {
            if row.len() != heads.len() || row.iter().any(|cell| !cell.attribute("rowspan").is_empty()) {
                return Err(format!("a row of `{name}` has other cells than the first"));
            }
            read.rows.push(wanted.iter().map(|at| Cell::Words(said(row[*at]))).collect());
        }
        let lines = vec![(pieces(&[table]), columns)];
        self.places.push(Place { table: name.to_string(), rows: (0..read.rows.len()).collect(), lines });
        self.tables.insert(name.to_string(), read);
        Ok(())
    }

    /// All that a page has of these forms. A column that no row has something in is not there.
    pub fn of(page: &Standard) -> Forms {
        let mut out = Forms::default();
        out.read(page.root());
        for table in out.tables.values_mut() {
            let is_used = |at: usize| table.rows.iter().any(|row| row[at] != Cell::Nothing);
            let used: Vec<usize> = (0..table.columns.len()).filter(|at| is_used(*at)).collect();
            table.columns = used.iter().map(|at| table.columns[*at].clone()).collect();
            for row in &mut table.rows {
                *row = used.iter().map(|at| row[*at].clone()).collect();
            }
        }
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn forms(page: &str) -> Forms {
        Forms::of(&Standard::parse(page).expect("a page"))
    }

    fn shown(cell: &Cell) -> String {
        match cell {
            Cell::Words(words) => words.clone(),
            Cell::List(all) => format!("[{}]", all.iter().map(shown).collect::<Vec<_>>().join("; ")),
            Cell::Nothing => "-".to_string(),
        }
    }

    fn rows(forms: &Forms, table: &str) -> Vec<String> {
        let row = |row: &Row| row.iter().map(shown).collect::<Vec<_>>().join(" / ");
        forms.tables[table].rows.iter().map(row).collect()
    }

    /// spec 020 FR1: the table of a property gives a row for each of its names, with the words of each line. One that is about another text's property has no id, and a
    /// line that nobody knows leaves it unread.
    #[test]
    fn the_table_of_a_property_is_read() {
        let page = "<table class='propdef def'><tr><th>Name:<td><dfn id=a>one</dfn>, <dfn id=b>two</dfn><tr><th>Value:<td>&lt;number> | none\
             <tr><th><a href=x>Animation Type</a>:<td>discrete</table><table class=propdef><tr><th>Name:<td>three<tr><th>New values:<td>x</table>";
        let read = forms(page);
        assert!(read.others.is_empty(), "{:?}", read.others);
        assert_eq!(
            read.tables["properties"].columns,
            ["Id", "Name", "Value", "New values", "Animation type"]
        );
        assert_eq!(
            rows(&read, "properties"),
            [
                "a / one / <number> | none / - / discrete",
                "b / two / <number> | none / - / discrete",
                " / three / - / x / -"
            ]
        );
        for wrong in [page.replace("Value:", "Worth:"), page.replace("</dfn>, <dfn", "</dfn> or <dfn")] {
            assert_eq!(forms(&wrong).others.len(), 1, "{wrong}");
        }
        assert!(forms(&page.replace("propdef", "data")).tables.is_empty());
    }

    /// spec 022 FR1: CSS 2 has the names of a property in a term and its lines in a table below it.
    #[test]
    fn the_table_of_a_property_of_css2_is_read() {
        let page = "<div class=propdef><dl><dt><span><a name=pa class=propdef-title><strong>'a'</strong></a></span>, <span><a name=pb class=propdef-title><strong>'b'</strong></a></span>\
             <dd><table class=propinfo><tr valign=baseline><td><em>Value:</em>&nbsp;&nbsp;<td>x | <a href=y>inherit</a><tr><td><em>Computed&nbsp;value:</em>&nbsp;&nbsp;<td>as specified</table></dl></div>";
        let read = forms(page);
        assert!(read.others.is_empty(), "{:?}", read.others);
        assert_eq!(read.tables["properties"].columns, ["Id", "Name", "Value", "Computed value"]);
        assert_eq!(
            rows(&read, "properties"),
            ["pa / a / x | inherit / as specified", "pb / b / x | inherit / as specified"]
        );
        for wrong in [page.replace("Value:", "Worth:"), page.replace("name=pa", "id=pa")] {
            assert_eq!(forms(&wrong).others.len(), 1, "{wrong}");
        }
    }

    /// spec 020 FR1: an attribute is a line of a table, or a term with a list in its description, which can have the value itself.
    #[test]
    fn attributes_are_read() {
        let page = "<table class='attrdef def'><tr><th>Name<th>Value<th>Initial value<th>Animatable<tr><td><dfn id=x>x</dfn>, <dfn id=y>y</dfn><td>&lt;length><td>0<td>yes</table>\
             <dl><dt id=cx><span class=adef>cx</span> = \"&lt;length>\"<dd><p>Where it is.<dl class=attrdef-svg2><dt>initial value<dd>50%<dt>Animatable<dd>no</dl>\
             <dt id=r><span class=adef>r</span><dd><dl class=attrdef-svg2><dt>Value<dd>a | b<dt>initial value<dd>a<dt>Animatable<dd>no</dl></dl>\
             <table class='attrdef def'><tr><th>Effect<th>Formula<tr><td>none<td>1</table>";
        let read = forms(page);
        assert!(read.others.is_empty(), "{:?}", read.others);
        assert_eq!(
            rows(&read, "attributes"),
            [
                "x / x / <length> / 0 / yes",
                "y / y / <length> / 0 / yes",
                "cx / cx / <length> / 50% / no",
                "r / r / a | b / a / no"
            ]
        );
        assert_eq!(forms(&page.replace("<dt>Animatable<dd>no</dl>", "</dl>")).others.len(), 2);
        assert_eq!(forms(&page.replace("<dfn id=x>x</dfn>, ", "")).others.len(), 0);
        assert_eq!(forms(&page.replace("<dfn id=x>x</dfn>", "x")).others.len(), 1);
        // One without an id has that of its heading, and what only shows how such a table looks is none.
        let under = format!("<h2 id=here>H</h2>{}", page.replace("<dfn id=x>", "<dfn>"));
        assert_eq!(rows(&forms(&under), "attributes")[0], "here / x / <length> / 0 / yes");
        assert_eq!(rows(&forms(&format!("<p>It looks like this:</p>{page}")), "attributes").len(), 2);
    }

    /// spec 020 FR1, spec 004 FR25: the summary of an element gives its categories, what it can have in it, its attributes and its interfaces; what stands for several of them is a group,
    /// which has the same members wherever it stands. Each piece of the page is found again in the columns that are made of it.
    #[test]
    fn the_summary_of_an_element_is_read() {
        let group = "<li><a href=t.html#Core>core attributes</a><span class=expanding> — ‘<a href=t.html#Id>id</a>’, ‘<a href=t.html#Lang>lang</a>’</span>";
        let summary = |name: &str, group: &str| {
            format!(
                "<div class=element-summary><div>‘<dfn id=e-{name}>{name}</dfn>’</div><dl><dt>Categories:<dd><a href=a>Shape</a>, <a href=b>thing</a><dt>Content model:<dd>Any of these:\
                 <ul><li><a href=c>moving</a><span class=expanding> — ‘<a href=d>set</a>’</span></ul><a href=e>clip</a>, <a href=f>mask</a><dt>Attributes:<dd><ul>{group}\
                 <li>‘<a href=t.html#X>x</a>’<li>‘<a href=https://other.org/#Y>y</a>’</ul><dt>DOM Interfaces:<dd><ul><li><a href=g>One</a></ul></dl></div>"
            )
        };
        let page = summary("rect", group) + &summary("line", group);
        let read = forms(&page);
        assert!(read.others.is_empty(), "{:?}", read.others);
        let line = "[Shape; thing] / Any of these: / [moving] / [clip; mask] / [core attributes] / [[x; X]; [y; ]] / [] / [One]";
        assert_eq!(
            rows(&read, "elements"),
            [format!("e-rect / rect / {line}"), format!("e-line / line / {line}")]
        );
        assert_eq!(rows(&read, "groups"), ["moving / [set]", "core attributes / [id; lang]"]);
        let columns = |words: &str| {
            let standard = Standard::parse(&page).expect("a page");
            let one = standard.others().into_iter().find(|one| one.text.contains(words)).expect("it says so");
            let from = one.text.runs().iter().flat_map(|run| run.of.from.iter().copied()).collect();
            standard.forms().places[0].columns_of(&from).map(|all| all.join(", "))
        };
        assert_eq!(columns("core attributes"), Some("Groups of attributes, Attributes".to_string()));
        assert_eq!(columns("Shape"), Some("Categories".to_string()));
        // The same name for other members, a list that is out of order and a word that is not printed.
        let other = page.replacen("lang", "class", 1);
        assert!(
            forms(&other).others[0].1.contains("has other members elsewhere"),
            "{:?}",
            forms(&other).others
        );
        assert_eq!(forms(&page.replacen("Any of these:", "Any of these:<b>", 1)).others.len(), 0);
        assert_eq!(forms(&page.replacen("</a>, <a href=f>", "</a> or <a href=f>", 1)).others.len(), 1);
        assert_eq!(forms(&page.replacen("<dt>Categories:", "<dt>Kinds:", 1)).others.len(), 1);
    }

    /// spec 020 FR1: Bikeshed's texts have the summary of an element in the lines of a table, an attribute as a term with its value, and a constant with what it corresponds to.
    #[test]
    fn the_forms_of_bikeshed_are_read() {
        let page = "<table class=definition-table><tr><th>Name:<td><dfn id=e>feHat</dfn><tr><th>Categories:<td><a href=#fp>filter primitive</a><tr><th>Content model:<td>Any of ‘<a href=#set>set</a>’.\
             <tr><th>Attributes:<td><ul><li><a href=#Core>core attributes</a><span class=expanding> — ‘<a href=#Id>id</a>’</span><li>‘<a href=#in>in</a>’</ul><tr><th>DOM Interfaces:<td><a href=#I>SVGFEHat</a></table>\
             <dl><dt><dfn id=mode data-dfn-type=element-attr>mode</dfn> = \"&lt;hat-mode>\"<dd><p>How it is worn.<p>The initial value for mode is tilted.<p>Animatable: yes.\
             <dt><dfn id=k data-dfn-type=const data-dfn-for=SVGFEHat>HAT_TILTED</dfn><dd>Corresponds to value tilted.</dl>";
        let read = forms(page);
        assert!(read.others.is_empty(), "{:?}", read.others);
        assert_eq!(
            rows(&read, "elements"),
            ["e / feHat / [filter primitive] / Any of set. / [core attributes] / [[in; in]] / [SVGFEHat]"]
        );
        assert_eq!(rows(&read, "groups"), ["core attributes / [id]"]);
        assert_eq!(rows(&read, "attributes"), ["mode / mode / <hat-mode> / tilted / yes"]);
        assert_eq!(rows(&read, "constants"), ["k / SVGFEHat / HAT_TILTED / Corresponds to value tilted."]);
        // What has the form and not all of its parts is said, and not read by halves.
        for (from, to) in [
            ("<tr><th>Categories:<td><a href=#fp>filter primitive</a>", ""),
            (" = \"&lt;hat-mode>\"", ""),
            ("Corresponds to value tilted.", ""),
        ] {
            assert_eq!(forms(&page.replace(from, to)).others.len(), 1, "{from}");
        }
        // An attribute of which the text doesn't say whether it can be animated has nothing there.
        let less = forms(&page.replace("<p>Animatable: yes.", ""));
        assert_eq!(
            (less.others.len(), &rows(&less, "attributes")[..]),
            (0, &["mode / mode / <hat-mode> / tilted".to_string()][..])
        );
    }

    /// spec 020 FR1: a block of a grammar has a production for each type and each function that it defines, and one ends where the next begins.
    #[test]
    fn the_productions_of_a_block_are_read() {
        let page = "<pre class=prod><dfn id=t>&lt;brim></dfn> = wide | &lt;length>\n<dfn id=f>crown()</dfn> = crown( &lt;number>? )\n&lt;band> = none</pre>";
        let read = forms(page);
        assert!(read.others.is_empty(), "{:?}", read.others);
        assert_eq!(
            rows(&read, "productions"),
            ["t / <brim> / wide | <length>", "f / crown() / crown( <number>? )", " / <band> / none"]
        );
        for (from, to) in [("<dfn id=t>&lt;brim></dfn> = ", ""), ("wide | &lt;length>", "")] {
            assert_eq!(forms(&page.replace(from, to)).others.len(), 1, "{from}");
        }
        // One without a class is known by its first two words.
        assert_eq!(rows(&forms(&page.replace(" class=prod", "")), "productions").len(), 3);
        let rule = "<pre>@hat = @hat { &lt;brim> }</pre><pre>a = b</pre><pre class=example>&lt;brim> = tall</pre><pre>&lt;brim> = <del>tall</del> low</pre>";
        assert_eq!(rows(&forms(rule), "productions"), [" / @hat / @hat { <brim> }"]);
    }

    /// spec 020 FR1: the tables of a text have its name in front, so that two texts have two tables, and what was read is found under it.
    #[test]
    fn tables_are_named_after_their_text() {
        let mut read = forms("<pre class=prod>&lt;brim> = wide</pre>");
        read.name_after("hats");
        assert_eq!(read.tables.keys().collect::<Vec<_>>(), ["hats-productions"]);
        assert_eq!(read.places[0].table, "hats-productions");
        read.leave("hats-productions");
        assert!(read.tables.is_empty() && read.places.is_empty());
    }
}
