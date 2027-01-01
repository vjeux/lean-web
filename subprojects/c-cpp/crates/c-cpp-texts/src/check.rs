//! Whether what was read is all that stands on the pages (spec 072 FR2): every word of them, in their order and each once.

use crate::both::{Difference, Joined, Stream, of_a_page, of_rule, shows};
use crate::compare::{Token, changes, tokens};
use crate::edition::{Edition, Section};
use crate::page::Line;
use crate::text::{Beside, Clause, Piece, What, plain};

/// The places where a clause has other words than its lines.
pub fn read_back(edition: &Edition, joined: &Joined) -> Vec<String> {
    let text = &joined.text;
    let shows = shows(text, edition);
    let of = |(section, clause): (&Section, &Clause)| {
        of_clause(edition, section, clause, &joined.differences, &shows)
    };
    let mut found: Vec<String> = edition.sections.iter().zip(&text.clauses).flat_map(of).collect();
    if edition.sections.len() != text.clauses.len() {
        found.push(format!("{} clauses of {}", text.clauses.len(), edition.sections.len()));
    }
    let mut numbers: Vec<u32> = Vec::new();
    for block in text.clauses.iter().flat_map(|clause| &clause.blocks) {
        if let Some(Beside::Footnote(number)) = block.beside {
            numbers.push(number);
        }
    }
    numbers.sort_unstable();
    for number in edition.footnotes.keys().filter(|number| !numbers.contains(number)) {
        found.push(format!("footnote {number} is nowhere"));
    }
    for two in numbers.windows(2).filter(|two| two[0] == two[1]) {
        found.push(format!("footnote {} is there twice", two[0]));
    }
    found
}

fn of_clause(
    edition: &Edition,
    section: &Section,
    clause: &Clause,
    differences: &[Difference],
    shows: &impl Fn(&Piece) -> String,
) -> Vec<String> {
    let on_page = |lines: &[&Line]| Stream::of(lines, &edition.footnotes, &|_| true).tokens();
    let lines: Vec<&Line> = section.lines.iter().filter(|line| !line.is_head && !line.is_caption).collect();
    let mut read: Vec<Token> = Vec::new();
    let mut found = Vec::new();
    for block in &clause.blocks {
        let words = match &block.what {
            _ if !block.shown.is_empty() => plain(&block.shown, shows),
            What::Words(line)
            | What::Code(line)
            | What::Declaration(line)
            | What::Forms(line)
            | What::Formula(line) => plain(line, shows),
            // Where its words are others on the page, it is one of the differences.
            What::Table(table) if table.shown.is_empty() => {
                let own = edition.tables.iter().find(|own| own.label == table.label);
                let is_other =
                    own.is_some_and(|own| of_a_page(table, own, &edition.footnotes, shows).is_some());
                if is_other
                    && !differences.iter().any(|one| one.label == clause.label && one.place == block.place())
                {
                    found.push(format!("table {} has other words", table.label));
                }
                continue;
            }
            What::Table(table) => plain(&table.shown, shows),
            What::Grammar(rules) => rules.iter().map(of_rule).collect(),
            What::Figure(_) => continue,
        };
        if let Some(Beside::Footnote(number)) = block.beside {
            let lines: Vec<&Line> = edition.footnotes.get(&number).into_iter().flatten().collect();
            found.extend(other(
                &on_page(&lines),
                &tokens(&words),
                &format!("{} footnote {number}", clause.number),
            ));
            continue;
        }
        read.extend(tokens(&block.front));
        read.extend(tokens(&words));
    }
    found.extend(other(&on_page(&lines), &read, &clause.number));
    found
}

/// Where two lists of words differ, but for where a word is cut or two stand close.
fn other(on_page: &[Token], read: &[Token], place: &str) -> Vec<String> {
    let of = |change: crate::compare::Change| {
        let (page, own) = (&on_page[change.old], &read[change.new]);
        let is_other = page.concat() != own.concat();
        is_other.then(|| format!("{place}: {:?} is read as {:?}", page.join(" "), own.join(" ")))
    };
    changes(on_page, read).into_iter().filter_map(of).collect()
}
