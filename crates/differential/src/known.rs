//! What the grammar leaves out for an engine: a search says how much that is, and the tests hold it against `known.txt`: nothing that shows the departure is written, and what stands beside
//! it is (spec 004 FR6).

use std::collections::BTreeSet;

const KNOWN: &str = include_str!("known.txt");

/// The rules that leave something out for an engine, by the names of their cases: programs for it say nothing about these departures.
pub fn left_out(engine: &str) -> BTreeSet<&'static str> {
    let mut found = BTreeSet::new();
    let mut name = "";
    for line in KNOWN.lines().filter(|line| !line.is_empty() && !line.starts_with('#')) {
        let mut words = line.split(' ');
        match (words.next(), words.next()) {
            (Some(own), None) => name = own,
            (Some("never" | "unseen" | "elsewhere"), Some(of))
                if of.trim_end_matches(":sloppy") == engine =>
            {
                found.insert(name);
            }
            _ => {}
        }
    }
    found
}

#[cfg(test)]
mod tests {
    use super::*;

    use std::collections::BTreeMap;
    use std::ops::Range;
    use std::path::Path;

    use crate::grammar::{Grammar, Writer};

    const SOURCES: [&str; 4] = [
        include_str!("grammar.txt"),
        include_str!("grammar.rs"),
        include_str!("prelude.js"),
        include_str!("written.js"),
    ];

    /// A text to look for, taken apart.
    #[derive(Debug, PartialEq, Eq)]
    enum Piece<'a> {
        Text(&'a str),
        /// `~`: a name, a number or a string without a space.
        Word,
        /// `…`: anything in one line.
        Any,
        /// `‥`: anything in one line in which each bracket is closed, so that it stays in the brackets where it begins.
        Inside,
        /// `⏎`: the end of a line.
        End,
        /// `‹a b›`: one of these.
        OneOf(Vec<&'a str>),
    }

    fn pieces(mut text: &str) -> Vec<Piece<'_>> {
        let mut out = Vec::new();
        while let Some(at) = text.find(['~', '…', '‥', '‹', '⏎']) {
            let (before, mark) = text.split_at(at);
            if !before.is_empty() {
                out.push(Piece::Text(before));
            }
            text = if let Some(rest) = mark.strip_prefix('~') {
                out.push(Piece::Word);
                rest
            } else if let Some(rest) = mark.strip_prefix('…') {
                out.push(Piece::Any);
                rest
            } else if let Some(rest) = mark.strip_prefix('‥') {
                out.push(Piece::Inside);
                rest
            } else if let Some(rest) = mark.strip_prefix('⏎') {
                out.push(Piece::End);
                rest
            } else {
                let (words, rest) = mark['‹'.len_utf8()..].split_once('›').expect("`‹` without its `›`");
                out.push(Piece::OneOf(words.split(' ').collect()));
                rest
            };
        }
        if !text.is_empty() {
            out.push(Piece::Text(text));
        }
        out
    }

    /// Whether a text begins with these pieces.
    fn begins(text: &str, pieces: &[Piece]) -> bool {
        let Some((piece, rest)) = pieces.split_first() else { return true };
        match piece {
            Piece::Text(own) => text.strip_prefix(own).is_some_and(|text| begins(text, rest)),
            Piece::End => text.strip_prefix('\n').is_some_and(|text| begins(text, rest)),
            Piece::OneOf(words) => {
                words.iter().any(|word| text.strip_prefix(word).is_some_and(|text| begins(text, rest)))
            }
            Piece::Word => {
                let is_in = |c: char| c.is_alphanumeric() || "_$'.#-".contains(c);
                let end = text.find(|c| !is_in(c)).unwrap_or(text.len());
                // It takes as much as it can, but for a `.` that comes next.
                let mut ends = (1..=end).rev().filter(|end| text.is_char_boundary(*end));
                ends.any(|end| begins(&text[end..], rest))
            }
            Piece::Any => {
                let end = text.find('\n').unwrap_or(text.len()).min(400);
                (0..=end).filter(|at| text.is_char_boundary(*at)).any(|at| begins(&text[at..], rest))
            }
            Piece::Inside => {
                let mut open = 0;
                for (at, c) in text.char_indices().chain([(text.len(), '\n')]).take(1000) {
                    if open == 0 && begins(&text[at..], rest) {
                        return true;
                    }
                    match c {
                        '(' | '[' | '{' => open += 1,
                        ')' | ']' | '}' if open > 0 => open -= 1,
                        ')' | ']' | '}' | '\n' => return false,
                        _ => {}
                    }
                }
                false
            }
        }
    }

    fn is_in(text: &str, pieces: &[Piece]) -> bool {
        match pieces.first() {
            Some(Piece::Text(first)) => text.match_indices(first).any(|(at, _)| begins(&text[at..], pieces)),
            _ => text.char_indices().any(|(at, _)| begins(&text[at..], pieces)),
        }
    }

    #[derive(Default)]
    struct Rule {
        name: &'static str,
        /// Lines that the grammar has when the rule is lifted.
        lifted: Vec<&'static str>,
        /// What an engine's programs never have, and what they still have.
        never: Vec<(&'static str, &'static str)>,
        still: Vec<(&'static str, &'static str)>,
        /// The engines for which it is not seen, and those for which another test looks at it, with that.
        unseen: BTreeSet<&'static str>,
        elsewhere: Vec<(&'static str, &'static str)>,
    }

    /// In how many programs of `SEEDS` a text has to be to say something.
    const ENOUGH: usize = 10;
    const SEEDS: u64 = 20_000;
    const ENGINES: [&str; 3] = ["v8", "spidermonkey", "javascriptcore"];

    /// A program with its mode.
    type Written = (String, &'static str);

    /// The programs of some seeds.
    fn programs(grammar: &Grammar, engine: &'static str, seeds: Range<u64>) -> impl Iterator<Item = Written> {
        let write = move |seed| Writer::program(grammar, engine, seed);
        seeds.map(write).map(|(program, mode)| (program.to_string(), mode))
    }

    /// Those of every seed, for each engine.
    type Whole = BTreeMap<&'static str, Vec<Written>>;

    fn whole(grammar: &Grammar) -> Whole {
        const PARTS: u64 = 16;
        let part = SEEDS / PARTS;
        std::thread::scope(|scope| {
            let write = |engine, i| {
                scope.spawn(move || programs(grammar, engine, i * part..(i + 1) * part).collect())
            };
            let threads =
                ENGINES.map(|engine| (engine, (0..PARTS).map(|i| write(engine, i)).collect::<Vec<_>>()));
            let join = |thread: std::thread::ScopedJoinHandle<'_, Vec<Written>>| thread.join().unwrap();
            threads
                .into_iter()
                .map(|(engine, parts)| (engine, parts.into_iter().flat_map(join).collect()))
                .collect()
        })
    }

    /// An engine without the `:sloppy` that can stand behind it, and whether a program for it has a text.
    fn looks_for(engine: &'static str, text: &'static str) -> (&'static str, impl Fn(&Written) -> bool) {
        let (engine, is_sloppy) =
            engine.strip_suffix(":sloppy").map_or((engine, false), |engine| (engine, true));
        let wanted = pieces(text);
        // All of a class is strict, wherever it stands.
        let is_of_it =
            move |(program, mode): &Written| !is_sloppy || *mode != "strict" && !program.contains("class ");
        (engine, move |written| is_of_it(written) && is_in(&written.0, &wanted))
    }

    /// How many programs of a grammar have each of these texts, for its engine, and no more than `ENOUGH`. The programs of an engine are written once for all of its texts: a rule with seven of them took 46 s before. They are written in parts
    /// beside each other, for as long as a text is open: the rule whose texts are rare took 25 s, and the others were done after 5.
    fn counts(grammar: &Grammar, texts: &[(&'static str, &'static str)]) -> Vec<usize> {
        const PARTS: u64 = 16;
        let texts: Vec<_> = texts.iter().map(|(engine, text)| looks_for(engine, text)).collect();
        let mut found = vec![0; texts.len()];
        for engine in ENGINES {
            let mut open: Vec<usize> = (0..texts.len()).filter(|i| texts[*i].0 == engine).collect();
            // So few at first that one whose texts are everywhere is done with them.
            let (mut next, mut size) = (0, ENOUGH as u64 * 2);
            while next < SEEDS && !open.is_empty() {
                let end = (next + size * PARTS).min(SEEDS);
                let parts: Vec<Range<u64>> = (0..PARTS)
                    .map(|i| (next + i * size).min(end)..(next + (i + 1) * size).min(end))
                    .collect();
                let count = |seeds: Range<u64>| -> Vec<usize> {
                    let mut own = vec![0; open.len()];
                    for written in programs(grammar, engine, seeds) {
                        for (own, i) in own.iter_mut().zip(&open) {
                            *own += usize::from(texts[*i].1(&written));
                        }
                    }
                    own
                };
                let count = &count;
                let all: Vec<Vec<usize>> = std::thread::scope(|scope| {
                    let threads: Vec<_> =
                        parts.into_iter().map(|seeds| scope.spawn(move || count(seeds))).collect();
                    threads.into_iter().map(|thread| thread.join().unwrap()).collect()
                });
                for own in all {
                    for (own, i) in own.iter().zip(&open) {
                        found[*i] = (found[*i] + own).min(ENOUGH);
                    }
                }
                open.retain(|i| found[*i] < ENOUGH);
                (next, size) = (end, size * 2);
            }
        }
        found
    }

    /// What is wrong about a rule: a text that is there or not there against its word, or one that is not there and proves nothing by that.
    fn wrong(whole: &Whole, grammar: &'static str, rule: &Rule) -> Vec<String> {
        let name = rule.name;
        let mut found = Vec::new();
        if rule.still.is_empty() {
            found.push(format!("{name}: nothing is said to be beside it"));
        }
        for (engine, text) in &rule.still {
            let (own, is_it) = looks_for(engine, text);
            let count = whole[own].iter().filter(|written| is_it(written)).take(ENOUGH).count();
            if count < ENOUGH {
                found.push(format!("{name}: only {count} programs for {engine} have {text}"));
            }
        }
        let lifted = Grammar::read(format!("{grammar}\n{}\n", rule.lifted.join("\n")).leak()).unwrap();
        let without_it = counts(&lifted, if rule.lifted.is_empty() { &[] } else { &rule.never });
        for (i, (engine, text)) in rule.never.iter().enumerate() {
            let (own, is_it) = looks_for(engine, text);
            let here = whole[own].iter().filter(|written| is_it(written)).count();
            if here > 0 {
                found.push(format!("{name}: {here} programs for {engine} have {text}"));
            }
            let of_another =
                |other: &&str| whole[*other].iter().filter(|written| is_it(written)).take(ENOUGH).count();
            let without = match rule.lifted.is_empty() {
                true => ENGINES.iter().filter(|other| **other != own).map(of_another).max().unwrap_or(0),
                false => without_it[i],
            };
            if without < ENOUGH {
                found.push(format!(
                    "{name}: without the rule only {without} programs for {engine} have {text}"
                ));
            }
        }
        found
    }

    fn rules() -> Vec<Rule> {
        let mut out: Vec<Rule> = Vec::new();
        for line in KNOWN.lines().filter(|line| !line.is_empty() && !line.starts_with('#')) {
            let mut words = line.splitn(3, ' ');
            match (words.next(), words.next(), words.next()) {
                (Some(name), None, None) => out.push(Rule { name, ..Rule::default() }),
                (Some(how), Some(engine), Some(text)) => {
                    let rule = out.last_mut().expect("a rule before its texts");
                    match how {
                        "lifted" => rule.lifted.push(&line["lifted ".len()..]),
                        "never" => rule.never.push((engine, text)),
                        "still" => rule.still.push((engine, text)),
                        "unseen" => drop(rule.unseen.insert(engine)),
                        "elsewhere" => rule.elsewhere.push((engine, text)),
                        _ => panic!("no such word: {line}"),
                    }
                }
                _ => panic!("no rule and no text: {line}"),
            }
        }
        out
    }

    /// The names that the sources say are known, each with the engines for which its case has something.
    fn named() -> BTreeSet<String> {
        let of = |line: &str| -> Vec<String> {
            let Some((_, rest)) = line.split_once("known: ") else { return Vec::new() };
            let end =
                rest.find(|c: char| !(c.is_ascii_lowercase() || "-, ".contains(c))).unwrap_or(rest.len());
            rest[..end]
                .split(", ")
                .map(|name| name.trim().to_string())
                .filter(|name| name.contains('-'))
                .collect()
        };
        SOURCES.iter().flat_map(|source| source.lines()).flat_map(of).collect()
    }

    /// spec 004 FR6: a rule leaves out what an engine is known to do otherwise, which programs would have without it, and takes nothing away that stands beside it: a search that finds nothing has seen that the
    /// engine is right there.
    #[test]
    fn rules_leave_their_neighbors() {
        let whole = whole(&Grammar::load().unwrap());
        let rules = rules();
        let found: Vec<String> = std::thread::scope(|scope| {
            let whole = &whole;
            let threads: Vec<_> =
                rules.iter().map(|rule| scope.spawn(move || wrong(whole, SOURCES[0], rule))).collect();
            threads.into_iter().flat_map(|thread| thread.join().unwrap()).collect()
        });
        assert!(found.is_empty(), "{}", found.join("\n"));
    }

    /// spec 004 FR6: a rule that does nothing is found, and so is one that says nothing, and one that takes too much.
    #[test]
    fn a_rule_that_proves_nothing_is_found() {
        let grammar = "program 1 a\nprogram 1 b\nprogram@!v8 1 c\n";
        let whole = whole(&Grammar::read(grammar).unwrap());
        let found = |rule: Rule| wrong(&whole, grammar, &rule).len();
        let good = || Rule {
            lifted: vec!["program 1 c"],
            never: vec![("v8", "c")],
            still: vec![("v8", "a")],
            ..Rule::default()
        };
        assert_eq!(found(good()), 0);
        assert_eq!(
            found(Rule { lifted: Vec::new(), ..good() }),
            0,
            "it is in the programs for another engine"
        );
        assert_eq!(found(Rule { never: vec![("spidermonkey", "c")], ..good() }), 1, "it is there");
        assert_eq!(found(Rule { never: vec![("v8", "d")], ..good() }), 1, "nobody ever writes it");
        assert_eq!(found(Rule { still: vec![("v8", "c")], ..good() }), 1, "what is beside it is gone");
        assert_eq!(found(Rule { still: Vec::new(), ..good() }), 1);
    }

    /// spec 004 FR6: every name that a rule gives is in `known.txt`; its case has something for just the engines for which it leaves something out, and a test that looks at it elsewhere names it.
    #[test]
    fn every_rule_has_its_case() {
        let rules = rules();
        let there: BTreeSet<String> = rules.iter().map(|rule| rule.name.to_string()).collect();
        assert_eq!(named().difference(&there).collect::<Vec<_>>(), Vec::<&String>::new());
        let cases = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/profiles");
        for Rule { name, elsewhere, .. } in rules {
            let case = std::fs::read_to_string(cases.join(format!("{name}.js"))).unwrap();
            let not_yet = case.lines().find_map(|line| line.strip_prefix("// not yet: ")).unwrap_or_default();
            let engines: BTreeSet<&str> =
                ENGINES.into_iter().filter(|engine| left_out(engine).contains(name)).collect();
            assert_eq!(engines, not_yet.split(", ").collect(), "{name}");
            for (_, test) in elsewhere {
                let body = SOURCES[1].split_once(&format!("fn {test}()")).expect(test).1;
                assert!(body.contains(name), "`{test}` does not name {name}");
            }
        }
    }

    #[test]
    fn texts_are_looked_for() {
        let has = |text: &str, wanted: &str| is_in(text, &pieces(wanted));
        assert!(has("x (a += b1);", "(~ += ~)") && !has("x (a += (b));", "(~ += ~)"));
        assert!(has("(o.b += 1)", "(~ += ~)") && has("(o.b)", "~.b"));
        assert!(
            has("trace('t2', f).bind(", "trace(‹'t1' 't2'›, ~).bind(")
                && !has("trace('t3', f).bind(", "trace(‹'t1' 't2'›, ~).bind(")
        );
        assert!(has("try { 1; } catch", "try {…} catch") && !has("try {\n} catch", "try {…} catch"));
        assert!(
            has("f(a, (b), {}).c(", "f(‥).c(")
                && !has("f(a), g(b).c(", "f(‥).c(")
                && has("f(a), g(b).c(", "f(…).c(")
        );
        assert!(has("f().c(", "f(‥).c(") && has("f(a)", "f(‥)") && !has("f(\n).c(", "f(‥).c("));
    }
}
