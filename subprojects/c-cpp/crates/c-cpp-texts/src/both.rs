//! C++'s edition with the structure that its draft's source gives (spec 072 FR2): the words of each clause from both, block by block. Where they differ, the edition's words take the place of
//! the draft's, and the place is one of a list.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::ops::Range;

use anyhow::{Context as _, Result, ensure};

use crate::compare::{self, Token, mark, marked, tokens, words};
use crate::edition::{Edition, Section, Shown};
use crate::page::Line;
use crate::text::{
    Beside, Block, Clause, Look, Piece, Rule, Symbol, Table, Text, What, plain, push, trimmed,
};

/// The lines of each footnote, by its number.
pub type Notes = BTreeMap<u32, Vec<Line>>;

/// The letters of some lines one behind the other, each with what it looks like, and the words that they make.
#[derive(Clone, Debug, Default)]
pub struct Stream {
    letters: Vec<(char, Look)>,
    words: Vec<Word>,
}

#[derive(Clone, Debug)]
struct Word {
    token: Token,
    /// Where it is among the letters.
    place: Range<usize>,
    /// The line that it begins in.
    line: usize,
    /// Whether a paragraph or an item begins with it.
    is_first: bool,
}

impl Stream {
    /// The lines of the edition. What the end of a line cuts is one word again: `knows` says whether it is one of the text's words, and else its hyphen stays.
    pub fn of(lines: &[&Line], notes: &Notes, knows: &impl Fn(&str) -> bool) -> Stream {
        let mut letters: Vec<(char, Look)> = Vec::new();
        // Where each line begins.
        let mut starts = Vec::new();
        for line in lines {
            let own = letters_of(line, notes);
            if is_cut(&letters) && own.first().is_some_and(|(c, _)| is_of_word(*c)) {
                let end: String = back(&letters[..letters.len() - 1]);
                let start: String = own.iter().map(|(c, _)| *c).take_while(|c| is_of_word(*c)).collect();
                let is_whole = knows(&format!("{end}{start}"));
                // `char_-` and `traits` have no hyphen in either case.
                if is_whole || !knows(&format!("{end}-{start}")) {
                    letters.pop();
                }
            } else if !letters.is_empty() {
                letters.push(('\n', Look::PLAIN));
            }
            starts.push(letters.len());
            letters.extend(own);
        }
        let mut stream = Stream { letters, words: Vec::new() };
        let chars: Vec<char> = stream.letters.iter().map(|(c, _)| *c).collect();
        let mut last = None;
        for (token, place) in words(&chars) {
            let line = starts.partition_point(|start| *start <= place.start).saturating_sub(1);
            let is_first = last != Some(line) && begins(lines, line);
            last = Some(line);
            stream.words.push(Word { token, place, line, is_first });
        }
        stream
    }

    pub fn tokens(&self) -> Vec<Token> {
        self.words.iter().map(|word| word.token.clone()).collect()
    }

    /// The numbers of the footnotes that a part has the marks of.
    fn marks(&self, part: Range<usize>) -> Vec<u32> {
        let own = self.words.get(part).unwrap_or_default();
        own.iter()
            .flat_map(|word| &self.letters[word.place.clone()])
            .filter_map(|(c, _)| marked(*c))
            .collect()
    }

    /// All of it as a line.
    pub fn whole(&self, is_code: bool) -> Vec<Piece> {
        self.line(0..self.words.len(), is_code)
    }

    /// The words of a part as a line. `is_code` keeps the ends of its lines.
    fn line(&self, part: Range<usize>, is_code: bool) -> Vec<Piece> {
        let Some(own) = self.words.get(part).filter(|own| !own.is_empty()) else { return vec![] };
        let (from, to) = (own[0].place.start, own[own.len() - 1].place.end);
        let mut line = Vec::new();
        for (c, look) in &self.letters[from..to] {
            match c {
                '\n' if is_code => push(&mut line, "\n", *look),
                '\n' => push(&mut line, " ", *look),
                c if let Some(number) = marked(*c) => line.push(Piece::Footnote(number)),
                c => push(&mut line, &c.to_string(), *look),
            }
        }
        trimmed(line)
    }
}

fn is_of_word(c: char) -> bool {
    c.is_alphanumeric() || c == '_'
}

fn is_cut(letters: &[(char, Look)]) -> bool {
    matches!(letters, [.., (before, _), ('-', _)] if is_of_word(*before))
}

/// The letters at the end that are of a word.
fn back(letters: &[(char, Look)]) -> String {
    let own: Vec<char> = letters.iter().rev().map(|(c, _)| *c).take_while(|c| is_of_word(*c)).collect();
    own.into_iter().rev().collect()
}

/// A line with the marks of its footnotes as such.
pub fn pieces_of(line: &Line, notes: &Notes) -> Vec<Piece> {
    let mut out = Vec::new();
    for (c, look) in letters_of(line, notes) {
        match marked(c) {
            Some(number) => out.push(Piece::Footnote(number)),
            None => push(&mut out, &c.to_string(), look),
        }
    }
    out
}

/// The letters of a line, where small numbers above it that are marks of footnotes are such.
fn letters_of(line: &Line, notes: &Notes) -> Vec<(char, Look)> {
    let mut out: Vec<(char, Look)> = Vec::new();
    for piece in &line.pieces() {
        let Piece::Words(words, look) = piece else { continue };
        // C's marks have a bracket, `3)`, and there can be two; C++'s have none.
        let inside = words.trim();
        let has_bracket = inside.ends_with(')');
        let numbers: Option<Vec<u32>> = inside
            .trim_end_matches(')')
            .split(if has_bracket { ')' } else { '\0' })
            .map(|own| own.parse().ok())
            .collect();
        // A mark is on the page where its footnote begins.
        let is_of_page = |number: &u32| notes.get(number).is_some_and(|own| own[0].page == line.page);
        let before = out.iter().rev().find(|(c, _)| !c.is_whitespace());
        let is_behind_a_formula = before.is_some_and(|(c, own)| c.is_ascii_digit() || own.is_formula);
        // Nobody writes a power of a formula that is as high as a footnote with two digits.
        let is_high = numbers.as_ref().is_some_and(|all| all.iter().all(|number| *number > 9));
        let is_mark = look.script > 0 && !look.is_formula && (has_bracket || is_high || !is_behind_a_formula);
        match numbers.filter(|all| is_mark && all.iter().all(is_of_page)) {
            Some(numbers) => {
                out.extend(numbers.into_iter().map(|number| (mark(number), Look::PLAIN)));
                if words.ends_with(' ') {
                    out.push((' ', Look::PLAIN));
                }
            }
            None => out.extend(words.chars().map(|c| (c, *look))),
        }
    }
    out
}

/// Whether a paragraph or an item of a list begins with a line: it has a dash, or it stands further from the line above it than the lines of a paragraph do.
fn begins(lines: &[&Line], at: usize) -> bool {
    let Some(before) = at.checked_sub(1).map(|before| lines[before]) else { return true };
    let own = lines[at];
    let gap = own.base - before.base;
    own.text().starts_with('—')
        || own.page == before.page && gap > 1.4 * own.size
        || (own.size - before.size).abs() > 0.6
}

pub fn of_symbols(way: &[Symbol]) -> String {
    let of = |symbol: &Symbol| match symbol {
        Symbol::Optional(inner) => format!("{}opt", crate::text::of_symbol(inner)),
        other => crate::text::of_symbol(other),
    };
    way.iter().map(of).collect::<Vec<_>>().join(" ")
}

/// What a page shows of a rule.
pub fn of_rule(rule: &Rule) -> String {
    let head = if rule.is_one_of { "one of" } else { "" };
    let ways = rule.ways.iter().map(|way| of_symbols(way)).collect::<Vec<_>>().join("\n");
    let place = if rule.place.is_empty() { String::new() } else { format!("({}) ", rule.place) };
    // The grammar of ECMAScript, of which C++ changes some rules, has two colons.
    let is_of_ecmascript =
        rule.name.starts_with(|c: char| c.is_ascii_uppercase()) && !rule.name.contains('-');
    let colon = if is_of_ecmascript { "::" } else { ":" };
    format!("{place}{}{colon} {head}\n{ways}\n", rule.name)
}

/// What a block says, in the words of the edition's numbers.
fn said(block: &Block, shows: &impl Fn(&Piece) -> String) -> String {
    match &block.what {
        What::Words(line)
        | What::Code(line)
        | What::Declaration(line)
        | What::Forms(line)
        | What::Formula(line) => plain(line, shows),
        What::Grammar(rules) => rules.iter().map(of_rule).collect(),
        What::Table(table) => plain(&table.shown, shows),
        What::Figure(_) => String::new(),
    }
}

/// The words of a clause, each with its block; those that stand on the page for what a block is, and not in its own words, are marked.
pub fn of_clause(clause: &Clause, shows: &impl Fn(&Piece) -> String) -> Vec<(Token, usize, bool)> {
    let mut found = Vec::new();
    for (i, block) in clause.blocks.iter().enumerate() {
        if matches!(block.beside, Some(Beside::Footnote(_))) {
            continue;
        }
        found.extend(tokens(&block.front).into_iter().map(|word| (word, i, true)));
        found.extend(tokens(&said(block, shows)).into_iter().map(|word| (word, i, false)));
    }
    found
}

/// The same for its footnotes, which stand where a page has room for them.
pub fn of_footnotes(clause: &Clause, shows: &impl Fn(&Piece) -> String) -> Vec<(Token, usize, bool)> {
    let mut found = Vec::new();
    for (i, block) in clause.blocks.iter().enumerate() {
        if matches!(block.beside, Some(Beside::Footnote(_))) {
            found.extend(tokens(&said(block, shows)).into_iter().map(|word| (word, i, false)));
        }
    }
    found
}

/// What a reference shows, for a text whose references are words.
pub fn shows_marks(piece: &Piece) -> String {
    match piece {
        Piece::Footnote(_) => mark(0).to_string(),
        other => crate::text::by_label(other),
    }
}

/// Where the edition has other words than the draft.
#[derive(Clone, Debug)]
pub struct Difference {
    pub label: String,
    /// The paragraph in it, and the page of the edition.
    pub place: String,
    pub page: usize,
    pub old: String,
    pub new: String,
}

/// The parts of a stream that are the blocks of `old`, whose words are given with the number of their block.
fn divide(old: &[(Token, usize, bool)], count: usize, new: &Stream) -> Vec<Range<usize>> {
    let of_old: Vec<Token> = old.iter().map(|(word, ..)| word.clone()).collect();
    let of_new = new.tokens();
    let mut there: Vec<Option<usize>> = vec![None; old.len()];
    for (i, j) in compare::pairs(&of_old, &of_new) {
        there[i] = Some(j);
    }
    // Where each block begins among the old words.
    let starts: Vec<usize> =
        (0..count).map(|block| old.partition_point(|(_, own, _)| *own < block)).collect();
    let mut begins: Vec<usize> = Vec::new();
    for start in &starts {
        let before = there[..*start].iter().rev().flatten().next().map_or(0, |at| at + 1);
        let next = there[*start..].iter().flatten().next().copied().unwrap_or(of_new.len());
        if *start == 0 {
            begins.push(0);
            continue;
        }
        // What is new between the two belongs to the block that lacks something there, or is cut where a paragraph begins.
        let lacks_end = there[*start - 1].is_none();
        let lacks_start = there.get(*start).is_some_and(Option::is_none);
        let first = (before..next).find(|at| new.words[*at].is_first);
        begins.push(match first {
            _ if before >= next => before,
            Some(at) => at,
            None if lacks_start && !lacks_end => before,
            None => next,
        });
    }
    let ends = begins.iter().skip(1).copied().chain([of_new.len()]).collect::<Vec<_>>();
    begins.into_iter().zip(ends).map(|(from, to)| from..to.max(from)).collect()
}

/// The words of a text, to tell whether one that the end of a line cuts has a hyphen.
pub fn known(draft: &Text) -> BTreeSet<String> {
    let mut found = BTreeSet::new();
    let mut add = |line: &[Piece]| {
        for word in plain(line, &|_| " ".into()).split(|c: char| !is_of_word(c) && c != '-') {
            if word.len() > 1 {
                found.insert(word.to_lowercase());
            }
        }
    };
    for block in draft.clauses.iter().flat_map(|clause| &clause.blocks) {
        match &block.what {
            What::Words(line) | What::Code(line) | What::Declaration(line) => add(line),
            What::Table(table) => table.rows.iter().flatten().for_each(|cell| add(cell)),
            _ => {}
        }
    }
    found
}

/// The same from the lines of pages, without what the end of a line may have cut.
pub fn words_of_lines<'a>(sections: impl Iterator<Item = &'a Section>) -> BTreeSet<String> {
    let mut found = BTreeSet::new();
    for section in sections {
        let mut is_cut = false;
        for line in &section.lines {
            let text = line.text();
            let mut words: Vec<&str> = text.split(|c: char| !is_of_word(c) && c != '-').collect();
            if is_cut {
                words.remove(0);
            }
            is_cut = text.trim_end().ends_with('-');
            if is_cut {
                words.pop();
            }
            found.extend(words.into_iter().filter(|word| word.len() > 1).map(str::to_lowercase));
        }
    }
    found
}

/// The edition, with the draft's blocks and the words of its own, and every difference between the two.
pub struct Joined {
    pub text: Text,
    pub differences: Vec<Difference>,
    /// The labels of the draft that the edition has not, and those that only the edition has.
    pub gone: Vec<String>,
    pub new: Vec<String>,
}

/// What a reference of the draft shows in the edition. Some places have a label inside of a clause.
pub fn shows<'a>(draft: &'a Text, edition: &'a Edition) -> impl Fn(&Piece) -> String + 'a {
    |piece: &Piece| match piece {
        Piece::Footnote(_) => mark(0).to_string(),
        Piece::Clause(label) => {
            let label = draft.anchors.get(label).unwrap_or(label);
            edition.shows(&Piece::Clause(label.clone()))
        }
        other => edition.shows(other),
    }
}

/// The clause of the draft whose blocks a section of the edition has: that with its label, or for a `General` that the edition has put in front of the others, the one above it.
fn of_section<'a>(draft: &'a BTreeMap<&str, &'a Clause>, edition: &Edition, at: usize) -> Option<&'a Clause> {
    let section = &edition.sections[at];
    if let Some(own) = draft.get(section.label.as_str()) {
        return Some(own);
    }
    let above = at.checked_sub(1).map(|above| &edition.sections[above])?;
    let is_below = section.number.strip_prefix(&above.number).is_some_and(|rest| rest == ".1");
    (is_below && above.lines.is_empty()).then(|| draft.get(above.label.as_str()).copied()).flatten()
}

pub fn join(draft: &Text, edition: &Edition, words: &BTreeSet<String>) -> Result<Joined> {
    let draft = &with_labels_of(draft, edition);
    let of_draft: BTreeMap<&str, &Clause> =
        draft.clauses.iter().map(|own| (own.label.as_str(), own)).collect();
    let of_edition: BTreeSet<&str> = edition.sections.iter().map(|own| own.label.as_str()).collect();
    let knows = |word: &str| words.contains(&word.to_lowercase());
    let shows = shows(draft, edition);
    let places: Vec<usize> = (0..edition.sections.len()).collect();
    let found = processors::in_parallel(&places, |at| {
        let section = &edition.sections[*at];
        let clause = of_section(&of_draft, edition, *at);
        // A heading whose text stands in a `General` below it has nothing itself.
        let next =
            (at + 1 < edition.sections.len()).then(|| of_section(&of_draft, edition, at + 1)).flatten();
        let is_moved = matches!((clause, next), (Some(own), Some(next)) if std::ptr::eq(own, next));
        let heading = clause.filter(|_| is_moved).map(|own| Clause { blocks: vec![], ..own.clone() });
        let clause = heading.as_ref().or(clause);
        section_of(section, clause, (&edition.footnotes, &edition.tables), &knows, &shows)
    });
    let mut text = Text { tables: BTreeMap::new(), ..Text::default() };
    let mut differences = Vec::new();
    for one in found {
        let (clause, own) = one?;
        text.clauses.push(clause);
        differences.extend(own);
    }
    for clause in &text.clauses {
        for block in &clause.blocks {
            let What::Table(table) = &block.what else { continue };
            let own = edition.tables.iter().find(|own| own.label == table.label);
            let own = own.with_context(|| format!("the edition has no table {}", table.label));
            if let Some((old, new)) = of_a_page(table, own?, &edition.footnotes, &shows) {
                let (label, place) = (clause.label.clone(), block.place());
                differences.push(Difference { label, place, page: block.at, old, new });
            }
        }
    }
    text.tables = edition.tables.iter().map(|own| (own.label.clone(), own.number.clone())).collect();
    text.figures = edition.figures.iter().map(|own| (own.label.clone(), own.number.clone())).collect();
    text.anchors = draft.anchors.clone();
    let gone = draft.clauses.iter().filter(|own| !of_edition.contains(own.label.as_str()));
    let new = edition.sections.iter().filter(|own| !of_draft.contains_key(own.label.as_str()));
    Ok(Joined {
        text,
        differences,
        gone: gone.map(|own| own.label.clone()).collect(),
        new: new.map(|own| own.label.clone()).collect(),
    })
}

fn section_of(
    section: &Section,
    clause: Option<&Clause>,
    (footnotes, tables): (&Notes, &[Shown]),
    knows: &impl Fn(&str) -> bool,
    shows: &impl Fn(&Piece) -> String,
) -> Result<(Clause, Vec<Difference>)> {
    let lines: Vec<&Line> = section.lines.iter().filter(|line| !line.is_head && !line.is_caption).collect();
    let stream = Stream::of(&lines, footnotes, knows);
    let depth = section.number.matches('.').count();
    let mut own = Clause {
        label: section.label.clone(),
        number: section.number.clone(),
        depth,
        title: vec![Piece::Words(section.title.clone(), Look::PLAIN)],
        at: section.page,
        ..Clause::default()
    };
    let Some(clause) = clause else {
        // What only the edition has is one block for each paragraph, for somebody to look at.
        let mut differences = Vec::new();
        let firsts: Vec<usize> = (0..stream.words.len()).filter(|at| stream.words[*at].is_first).collect();
        for (i, from) in firsts.iter().enumerate() {
            let to = firsts.get(i + 1).copied().unwrap_or(stream.words.len());
            let line = stream.line(*from..to, false);
            let page = lines[stream.words[*from].line].page;
            let new = plain(&line, shows);
            differences.push(Difference {
                label: section.label.clone(),
                place: format!("p{}", i + 1),
                page,
                old: String::new(),
                new,
            });
            own.blocks.push(Block {
                paragraph: i as u32 + 1,
                extra: 0,
                begins: true,
                item: vec![],
                mark: "",
                beside: None,
                front: String::new(),
                element: None,
                of: None,
                what: What::Words(line),
                shown: vec![],
                at: page,
            });
        }
        return Ok((own, differences));
    };
    let old = of_clause(clause, shows);
    let parts = divide(&old, clause.blocks.len(), &stream);
    // Where each block of the draft is among those of the edition.
    let mut places: Vec<Option<usize>> = vec![None; clause.blocks.len()];
    let mut differences = Vec::new();
    let mut of_draft: VecDeque<&Block> =
        clause.blocks.iter().filter(|block| matches!(block.beside, Some(Beside::Footnote(_)))).collect();
    for (i, (block, part)) in clause.blocks.iter().zip(parts).enumerate() {
        if matches!(block.beside, Some(Beside::Footnote(_))) {
            ensure!(part.is_empty(), "the words of a footnote among those of its clause");
            continue;
        }
        let mine: Vec<&(Token, usize, bool)> = old.iter().filter(|(_, own, _)| *own == i).collect();
        let is_beside_the_flow = matches!(&block.what, What::Table(table) if table.shown.is_empty())
            || matches!(block.what, What::Figure(_));
        let theirs = &stream.words[part.clone()];
        if theirs.is_empty() && !is_beside_the_flow {
            // The edition has nothing of it.
            if !mine.is_empty() {
                let old = mine.iter().map(|own| own.0.as_str()).collect::<Vec<_>>().join(" ");
                let (label, place) = (section.label.clone(), block.place());
                differences.push(Difference { label, place, page: section.page, old, new: String::new() });
            }
            continue;
        }
        let is_same = mine.len() == theirs.len() && mine.iter().zip(theirs).all(|(a, b)| a.0 == b.token);
        let page = theirs.first().map_or(section.page, |word| lines[word.line].page);
        if is_beside_the_flow && !theirs.is_empty() {
            let line = stream.line(part.clone(), false);
            if let What::Figure(_) = block.what {
                // The words in a picture.
                own.blocks.push(Block { shown: line, at: page, ..block.clone() });
                places[i] = Some(own.blocks.len() - 1);
                continue;
            }
            // What the edition says in front of a table, and the draft doesn't.
            let (label, place) = (section.label.clone(), block.place());
            let new = plain(&line, shows);
            differences.push(Difference { label, place, page, old: String::new(), new });
            let words = Block { what: What::Words(line), at: page, front: String::new(), ..block.clone() };
            own.blocks.push(words);
            own.blocks.push(Block { at: page, ..block.clone() });
            places[i] = Some(own.blocks.len() - 1);
            continue;
        }
        let mut block = Block { at: page, ..block.clone() };
        let numbers = match &block.what {
            What::Table(table) => {
                let own = tables.iter().find(|own| own.label == table.label);
                let lines: Vec<&Line> = own.into_iter().flat_map(|own| &own.lines).collect();
                let stream = Stream::of(&lines, footnotes, knows);
                stream.marks(0..stream.words.len())
            }
            _ => stream.marks(part.clone()),
        };
        if !is_same && !is_beside_the_flow {
            let (a, b): (Vec<Token>, Vec<Token>) = (
                mine.iter().map(|own| own.0.clone()).collect(),
                theirs.iter().map(|own| own.token.clone()).collect(),
            );
            let changes = compare::changes(&a, &b);
            // Letters that stand closer or further apart, or whose small ones stand in another order, say the same.
            let is_formula = |line: &[Piece]| {
                line.iter().any(
                    |piece| matches!(piece, Piece::Words(_, look) if look.is_formula || look.script != 0),
                )
            };
            let has_formula = match &block.what {
                What::Words(line) | What::Formula(line) => is_formula(line),
                _ => false,
            };
            for change in changes {
                let (x, y) = (a[change.old.clone()].concat(), b[change.new.clone()].concat());
                let sorted = |text: &str| {
                    let mut all: Vec<char> = text.chars().collect();
                    all.sort_unstable();
                    all
                };
                if x == y || has_formula && sorted(&x) == sorted(&y) {
                    continue;
                }
                let at = theirs.get(change.new.start).or(theirs.last());
                differences.push(Difference {
                    label: section.label.clone(),
                    place: block.place(),
                    page: at.map_or(page, |word| lines[word.line].page),
                    old: a[change.old].join(" "),
                    new: b[change.new].join(" "),
                });
            }
            // Some words of the block stand for what it is: those at its beginning. In front of the first one that is its own is what the page has for that.
            let of_block = mine.iter().take_while(|own| own.2).count();
            let first = compare::pairs(&a, &b).into_iter().find(|(old, _)| *old >= of_block);
            let count = if of_block == 0 { 0 } else { first.map_or(0, |(_, new)| new).min(of_block + 1) };
            if count != of_block || a[..of_block] != b[..count] {
                let front = plain(&stream.line(part.start..part.start + count, false), shows);
                block.front = if front.is_empty() { front } else { front + " " };
            }
            let from = part.start + count;
            let is_code = matches!(block.what, What::Code(_) | What::Declaration(_) | What::Forms(_));
            let line = stream.line(from.min(part.end)..part.end, is_code);
            match &mut block.what {
                What::Words(own) | What::Code(own) | What::Declaration(own) | What::Forms(own) => *own = line,
                What::Formula(_) => block.shown = line,
                _ => {}
            }
        }
        if let What::Grammar(rules) = &mut block.what {
            // What a production says in words can name a table, by its label in the draft and by its number on the page.
            for symbol in rules.iter_mut().flat_map(|rule| &mut rule.ways).flatten() {
                if let Symbol::Words(words) = symbol {
                    for own in tables {
                        *words = words
                            .replace(&format!("Table [{}]", own.label), &format!("Table {}", own.number));
                    }
                }
            }
        }
        // The edition's numbers of the footnotes, in the place of the draft's.
        if let What::Words(line) = &mut block.what {
            let marks = line.iter_mut().filter_map(|piece| match piece {
                Piece::Footnote(number) => Some(number),
                _ => None,
            });
            marks.zip(&numbers).for_each(|(mark, number)| *mark = *number);
        }
        let (paragraph, element, of) = (block.paragraph, block.element.clone(), block.of);
        places[i] = Some(own.blocks.len());
        own.blocks.push(block);
        for number in numbers {
            let lines = footnotes.get(&number).with_context(|| format!("no footnote {number}"))?;
            let page = lines.first().map_or(page, |line| line.page);
            let theirs = Stream::of(&lines.iter().collect::<Vec<_>>(), footnotes, knows);
            let (note, changed) = footnote(&mut of_draft, &theirs, shows);
            let note = Block {
                paragraph,
                extra: 0,
                begins: false,
                item: vec![],
                mark: "",
                beside: Some(Beside::Footnote(number)),
                front: String::new(),
                element: element.clone(),
                of,
                what: What::Words(note),
                shown: vec![],
                at: page,
            };
            let place = note.place();
            differences.extend(changed.into_iter().map(|(old, new)| Difference {
                label: section.label.clone(),
                place: place.clone(),
                page,
                old,
                new,
            }));
            own.blocks.push(note);
        }
    }
    for gone in of_draft {
        let old = tokens(&said(gone, shows)).join(" ");
        let place = gone.place();
        differences.push(Difference {
            label: section.label.clone(),
            place,
            page: section.page,
            old,
            new: String::new(),
        });
    }
    for block in &mut own.blocks {
        block.of = block.of.and_then(|at| places[at]);
    }
    own.is_term = clause.is_term;
    own.is_informative = clause.is_informative;
    own.file = clause.file.clone();
    Ok((own, differences))
}

/// A footnote of the edition: that of the draft with its references, where its words are the same, and where they are others. What the edition has not is passed over, and is left
/// among those of the draft.
fn footnote(
    of_draft: &mut VecDeque<&Block>,
    theirs: &Stream,
    shows: &impl Fn(&Piece) -> String,
) -> (Vec<Piece>, Vec<(String, String)>) {
    let new = theirs.tokens();
    let whole = || theirs.line(0..theirs.words.len(), false);
    // More than half of the words are the same.
    let old = of_draft.iter().position(|block| {
        let old = tokens(&said(block, shows));
        2 * compare::pairs(&old, &new).len() > old.len().min(new.len())
    });
    let Some(block) = old.and_then(|at| of_draft.remove(at)) else {
        return (whole(), vec![(String::new(), new.join(" "))]);
    };
    let old = tokens(&said(block, shows));
    if old == new
        && let What::Words(line) = &block.what
    {
        return (line.clone(), vec![]);
    }
    let changes = compare::changes(&old, &new);
    let changed = changes.into_iter().map(|own| (old[own.old].join(" "), new[own.new].join(" ")));
    (whole(), changed.filter(|(old, new)| old.replace(' ', "") != new.replace(' ', "")).collect())
}

/// The words of a table by its columns.
pub fn of_table(table: &Table, shows: &impl Fn(&Piece) -> String) -> Vec<Vec<Token>> {
    let count = table.heads.iter().chain(&table.rows).map(Vec::len).max().unwrap_or(0);
    let column = |at: usize| -> Vec<Token> {
        let cells = table.heads.iter().chain(&table.rows).filter_map(|row| row.get(at));
        cells.flat_map(|cell| tokens(&plain(cell, shows))).collect()
    };
    (0..count).map(column).collect()
}

/// A table whose words come from the source of the draft: all of them have to be those of the page, but for the heads that it shows once more on each page. Else the words that the
/// draft has alone, and those of the page.
pub fn of_a_page(
    table: &Table,
    own: &Shown,
    notes: &Notes,
    shows: &impl Fn(&Piece) -> String,
) -> Option<(String, String)> {
    let lines: Vec<&Line> = own.lines.iter().collect();
    let on_page = Stream::of(&lines, notes, &|_| true).tokens();
    let read = of_table(table, shows).concat();
    let heads: Vec<Token> =
        table.heads.iter().flatten().flat_map(|cell| tokens(&plain(cell, shows))).collect();
    let letters = |words: &[Token]| {
        let mut all: Vec<char> = words.concat().chars().collect();
        all.sort_unstable();
        all
    };
    let page = letters(&on_page);
    let mut all = read.clone();
    for _ in 0..20 {
        if letters(&all) == page {
            return None;
        }
        all.extend_from_slice(&heads);
    }
    let mut left: BTreeMap<&str, i64> = BTreeMap::new();
    on_page.iter().for_each(|word| *left.entry(word).or_default() += 1);
    read.iter().for_each(|word| *left.entry(word).or_default() -= 1);
    left.retain(|word, _| !heads.iter().any(|head| head == word));
    let of = |is: fn(i64) -> bool| {
        let own = left.iter().filter(|(_, count)| is(**count));
        own.map(|(word, count)| vec![*word; count.unsigned_abs() as usize].join(" "))
            .collect::<Vec<_>>()
            .join(" ")
    };
    Some((of(|count| count < 0), of(|count| count > 0)))
}

/// The draft with the labels that the edition's tables have, where a title stands below another one.
fn with_labels_of(draft: &Text, edition: &Edition) -> Text {
    let mut draft = draft.clone();
    let title = |words: &str| tokens(words).concat();
    let mut names: BTreeMap<String, String> = BTreeMap::new();
    for block in draft.clauses.iter().flat_map(|clause| &clause.blocks) {
        let What::Table(table) = &block.what else { continue };
        if edition.tables.iter().all(|own| own.label != table.label) {
            let own_title = title(&plain(&table.title, &crate::text::by_label));
            let other = edition.tables.iter().find(|own| title(&own.title) == own_title);
            names.extend(other.map(|own| (table.label.clone(), own.label.clone())));
        }
    }
    for block in draft.clauses.iter_mut().flat_map(|clause| &mut clause.blocks) {
        let rename = |label: &mut String| {
            if let Some(own) = names.get(label) {
                own.clone_into(label);
            }
        };
        match &mut block.what {
            What::Words(line) => line.iter_mut().for_each(|piece| {
                if let Piece::Table(label) = piece {
                    rename(label);
                }
            }),
            What::Table(table) => rename(&mut table.label),
            _ => {}
        }
    }
    draft
}
