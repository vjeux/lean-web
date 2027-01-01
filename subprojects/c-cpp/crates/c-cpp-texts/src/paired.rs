//! C's edition with the numbers of its paragraphs (spec 072 FR2, DEC-3): the draft next to it shows them, and has nearly the same words. The clauses have other numbers in the two, for ISO
//! puts a `General` in front of what follows a text, so they are matched by their titles; and then each paragraph by its words.

use std::collections::{BTreeMap, BTreeSet};

use anyhow::Result;

use crate::both::{Difference, Joined, of_clause, of_footnotes, shows_marks};
use crate::compare::{Token, changes, pairs, tokens};
use crate::text::{Beside, Block, Clause, Piece, Text, What, by_label, plain, push, trimmed};

/// A clause by its title and by that of the one that it is in.
fn names(text: &Text) -> Vec<Token> {
    let mut open: Vec<String> = Vec::new();
    let mut found = Vec::new();
    for clause in &text.clauses {
        open.truncate(clause.depth);
        let title = tokens(&plain(&clause.title, &by_label)).concat();
        open.push(title);
        found.push(open.iter().rev().take(2).cloned().collect::<Vec<_>>().join("|"));
    }
    found
}

/// Which clause of the draft each one of the edition is.
fn partners(draft: &Text, edition: &Text) -> Vec<Option<usize>> {
    let mut found = vec![None; edition.clauses.len()];
    for (old, new) in pairs(&names(draft), &names(edition)) {
        found[new] = Some(old);
    }
    // One that has its own title, in one whose title is another one now.
    let titles = |text: &Text| -> Vec<Token> {
        names(text).iter().map(|name| name.split('|').next().unwrap_or_default().to_string()).collect()
    };
    let (old_titles, new_titles) = (titles(draft), titles(edition));
    for at in 0..found.len() {
        if found[at].is_some() {
            continue;
        }
        let before = found[..at].iter().rev().flatten().next().map_or(0, |old| old + 1);
        let behind = found[at..].iter().flatten().next().copied().unwrap_or(draft.clauses.len());
        found[at] = (before..behind).find(|old| old_titles[*old] == new_titles[at]);
    }
    // What stood below a heading itself stands in a `General` of its own.
    for at in 1..found.len() {
        let (above, own) = (&edition.clauses[at - 1], &edition.clauses[at]);
        let is_first = own.number.strip_prefix(&above.number).is_some_and(|rest| rest == ".1");
        if found[at].is_none() && is_first && above.blocks.is_empty() {
            found[at] = found[at - 1].filter(|old| !draft.clauses[*old].blocks.is_empty());
        }
    }
    // One whose title is another one: as many stand between two that both have.
    let of_draft: BTreeSet<usize> = found.iter().flatten().copied().collect();
    let mut at = 1;
    while at < found.len() {
        let length = found[at..].iter().take_while(|own| own.is_none()).count();
        let ends = (found[at - 1], found.get(at + length).copied().unwrap_or(Some(draft.clauses.len())));
        if let (Some(before), Some(behind), 1..) = (ends.0, ends.1, length) {
            let free: Vec<usize> = (before + 1..behind).filter(|old| !of_draft.contains(old)).collect();
            if free.len() == length {
                for (i, old) in free.into_iter().enumerate() {
                    found[at + i] = Some(old);
                }
            }
        }
        at += length + 1;
    }
    found
}

/// The numbers of clauses in the words of the draft, as the edition has them.
fn renumbered(words: &str, numbers: &BTreeMap<String, String>) -> String {
    let mut out = String::with_capacity(words.len());
    let mut rest = words;
    while let Some(c) = rest.chars().next() {
        let is_of_number = |c: char| c.is_ascii_alphanumeric() || c == '.' || c == '_';
        let length = rest.find(|c| !is_of_number(c)).unwrap_or(rest.len());
        if length == 0 {
            out.push(c);
            rest = &rest[c.len_utf8()..];
            continue;
        }
        let own = rest[..length].trim_end_matches('.');
        out += numbers.get(own).filter(|_| own.contains('.')).map_or(own, String::as_str);
        out += &rest[own.len()..length];
        rest = &rest[length..];
    }
    out
}

fn renumber(clause: &mut Clause, numbers: &BTreeMap<String, String>) {
    for block in &mut clause.blocks {
        let line = match &mut block.what {
            What::Words(line) | What::Formula(line) => line,
            What::Table(table) => &mut table.shown,
            _ => continue,
        };
        for piece in line {
            if let Piece::Words(words, look) = piece
                && !look.is_code
            {
                *words = renumbered(words, numbers);
            }
        }
    }
}

/// The edition with the numbers of its paragraphs, and where the draft has other words.
pub fn join(mut draft: Text, mut edition: Text) -> Result<Joined> {
    let partners = partners(&draft, &edition);
    let mut numbers = BTreeMap::new();
    for (clause, old) in edition.clauses.iter().zip(&partners) {
        if let Some(old) = old {
            // Of one that stands in a `General` now, the heading keeps its number.
            numbers.entry(draft.clauses[*old].number.clone()).or_insert_with(|| clause.number.clone());
        }
    }
    draft.clauses.iter_mut().for_each(|clause| renumber(clause, &numbers));
    draft.clauses.iter_mut().for_each(with_first);
    let mut differences = Vec::new();
    let mut new = Vec::new();
    for (clause, old) in edition.clauses.iter_mut().zip(&partners) {
        let Some(old) = old.map(|old| &draft.clauses[old]) else {
            new.push(clause.label.clone());
            by_themselves(clause);
            continue;
        };
        // The heading itself has nothing, where its `General` has it.
        if clause.blocks.is_empty() {
            continue;
        }
        divide(clause, old);
        differences.extend(number(clause, old));
        place_footnotes(clause);
    }
    let matched: BTreeSet<usize> = partners.iter().flatten().copied().collect();
    let gone = (0..draft.clauses.len()).filter(|at| !matched.contains(at));
    let gone = gone.map(|at| draft.clauses[at].label.clone()).collect();
    Ok(Joined { text: edition, differences: without_reordered(differences), gone, new })
}

/// Without what the two have in another order only, as the columns of a page are read: then a block has the same words more and less.
fn without_reordered(found: Vec<Difference>) -> Vec<Difference> {
    let mut out: Vec<Difference> = Vec::new();
    let mut rest = found.into_iter().peekable();
    while let Some(first) = rest.next() {
        let place = (first.label.clone(), first.place.clone());
        let mut own = vec![first];
        while let Some(next) = rest.next_if(|next| next.label == place.0 && next.place == place.1) {
            own.push(next);
        }
        let sorted = |of: fn(&Difference) -> &str| {
            let mut words: Vec<&str> = own.iter().flat_map(|one| of(one).split(' ')).collect();
            words.retain(|word| !word.is_empty());
            words.sort_unstable();
            words.concat()
        };
        if sorted(|one| &one.old) != sorted(|one| &one.new) {
            out.extend(own);
        }
    }
    out
}

/// The numbers of the paragraphs of a clause that the draft has not: each that begins at the margin is one.
fn by_themselves(clause: &mut Clause) {
    let mut number = 0;
    for block in &mut clause.blocks {
        number += u32::from(block.begins);
        block.paragraph = number.max(1);
    }
}

/// The number of a first paragraph stands beside a footnote where its page ends in front of it, and is no number there. What stands in front of the second paragraph is the first one.
fn with_first(clause: &mut Clause) {
    let first = clause.blocks.iter().map(|block| block.paragraph).find(|number| *number > 0);
    if first == Some(2) {
        clause
            .blocks
            .iter_mut()
            .take_while(|block| block.paragraph == 0)
            .for_each(|block| block.paragraph = 1);
    }
}

/// A footnote is a part of the paragraph that has its mark, and not of the one in front of which its page ends.
fn place_footnotes(clause: &mut Clause) {
    let marks = |block: &Block| match &block.what {
        What::Words(line) | What::Code(line) | What::Formula(line) => line.clone(),
        What::Table(table) => table.shown.clone(),
        _ => vec![],
    };
    let mut places: BTreeMap<String, (u32, u32)> = BTreeMap::new();
    for block in clause.blocks.iter().filter(|block| !matches!(block.beside, Some(Beside::Footnote(_)))) {
        for piece in marks(block) {
            if let Piece::Footnote(number) = piece {
                places.entry(number.to_string()).or_insert((block.paragraph, block.extra));
            }
        }
    }
    for block in &mut clause.blocks {
        if let Some(Beside::Footnote(number)) = &block.beside
            && let Some(place) = places.get(&number.to_string())
        {
            (block.paragraph, block.extra) = *place;
        }
    }
}

/// Two parts of a line, the first one with so many words.
fn cut(line: &[Piece], count: usize) -> Option<(Vec<Piece>, Vec<Piece>)> {
    for (i, piece) in line.iter().enumerate() {
        let Piece::Words(words, look) = piece else { continue };
        for (at, _) in words.char_indices().filter(|(at, _)| words[..*at].ends_with([' ', '\n']) || *at == 0)
        {
            let mut first = line[..i].to_vec();
            push(&mut first, &words[..at], *look);
            if tokens(&plain(&first, &shows_marks)).len() == count {
                let mut second = vec![Piece::Words(words[at..].to_string(), *look)];
                second.extend_from_slice(&line[i + 1..]);
                return Some((trimmed(first), trimmed(second)));
            }
        }
    }
    None
}

/// Where a page of the edition begins, nothing shows whether a paragraph does, too. The draft has the number of each, so a block in the middle of which one of these begins is two.
fn divide(clause: &mut Clause, draft: &Clause) {
    let (old, new) = (of_clause(draft, &shows_marks), of_clause(clause, &shows_marks));
    let words = |all: &[(Token, usize, bool)]| all.iter().map(|(word, ..)| word.clone()).collect::<Vec<_>>();
    let there: BTreeMap<usize, usize> = pairs(&words(&old), &words(&new)).into_iter().collect();
    // The blocks that are divided, each with how many of its words stand in front, and with the block of the draft that begins there.
    let mut found: Vec<(usize, usize, usize)> = Vec::new();
    for at in 1..old.len() {
        let ((_, last, _), (_, own, _)) = (&old[at - 1], &old[at]);
        let is_first = last != own && draft.blocks[*last].paragraph < draft.blocks[*own].paragraph;
        // A few words in a row are the same on both sides, so that it is no word that stands somewhere else.
        let is_here =
            |j: usize| (1..4).all(|k| at + k >= old.len() || there.get(&(at + k)) == Some(&(j + k)));
        let Some(j) = there.get(&at).copied().filter(|j| is_first && *j > 0 && is_here(*j)) else { continue };
        let block = new[j].1;
        if new[j - 1].1 == block && there.get(&(at - 1)) == Some(&(j - 1)) {
            let front = new[..j].iter().rev().take_while(|(_, other, is_front)| *other == block && !is_front);
            found.push((block, front.count(), *own));
        }
    }
    for (block, count, of) in found.into_iter().rev() {
        let What::Words(line) = &clause.blocks[block].what else { continue };
        let Some((first, second)) = cut(line, count) else { continue };
        let mut next = clause.blocks[block].clone();
        next.what = What::Words(second);
        next.item.clear();
        next.front.clear();
        next.begins = true;
        next.beside = draft.blocks[of].beside;
        clause.blocks[block].what = What::Words(first);
        clause.blocks.insert(block + 1, next);
        for own in &mut clause.blocks {
            own.of = own.of.map(|other| if other > block { other + 1 } else { other });
        }
    }
}

/// Give the paragraphs of a clause the numbers that they have in the draft.
fn number(clause: &mut Clause, draft: &Clause) -> Vec<Difference> {
    let (old, new) = (of_clause(draft, &shows_marks), of_clause(clause, &shows_marks));
    let words = |all: &[(Token, usize, bool)]| all.iter().map(|(word, ..)| word.clone()).collect::<Vec<_>>();
    let (a, b) = (words(&old), words(&new));
    let mut there: Vec<Option<usize>> = vec![None; a.len()];
    for (i, j) in pairs(&a, &b) {
        there[i] = Some(j);
    }
    // How many words of each block the draft has, by its paragraphs.
    let mut shared: Vec<BTreeMap<u32, usize>> = vec![BTreeMap::new(); clause.blocks.len()];
    for ((_, block, _), j) in old.iter().zip(&there) {
        if let Some(j) = j {
            *shared[new[*j].1].entry(draft.blocks[*block].paragraph).or_default() += 1;
        }
    }
    let mut last = 0;
    // How many paragraphs that the draft has not stand behind the last one that it has.
    let mut more = 0;
    for (block, shared) in clause.blocks.iter_mut().zip(shared) {
        let own = shared.iter().max_by_key(|(number, count)| (**count, std::cmp::Reverse(**number)));
        match own.map(|(number, _)| *number).filter(|number| *number >= last) {
            Some(number) => {
                more = if number > last { 0 } else { more };
                last = number;
            }
            None if block.begins && !matches!(block.what, What::Table(_)) => more += 1,
            None => {}
        }
        (block.paragraph, block.extra) = (last, more);
    }
    let blocks: Vec<usize> = new.iter().map(|(_, block, _)| *block).collect();
    let mut found = Vec::new();
    let mut add = |a: &[Token], b: &[Token], blocks: &[usize]| {
        for change in changes(a, b) {
            let block = blocks.get(change.new.start).or(blocks.last()).copied().unwrap_or(0);
            let (old, new) = (a[change.old].join(" "), b[change.new].join(" "));
            if old.replace(' ', "") != new.replace(' ', "") {
                let page = clause.blocks.get(block).map_or(clause.at, |own| own.at);
                let place = clause.blocks.get(block).map(Block::place).unwrap_or_default();
                found.push(Difference { label: clause.label.clone(), place, page, old, new });
            }
        }
    };
    add(&a, &b, &blocks);
    let (old, new) = (of_footnotes(draft, &shows_marks), of_footnotes(clause, &shows_marks));
    add(&words(&old), &words(&new), &new.iter().map(|(_, block, _)| *block).collect::<Vec<_>>());
    found
}
