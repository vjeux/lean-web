//! The grammar of chapter 9, and the keywords. A rule is a line `name:` at the margin with its alternatives under it, each further to the right; a line that begins anywhere else goes on with the one above it.

use std::collections::BTreeSet;

use anyhow::{Result, bail, ensure};

use crate::page::{Line, Page};

/// Where an alternative begins, and how far off it may be.
const ALTERNATIVE: f64 = 138.0;
const MARGIN: f64 = 118.0;
const NEAR: f64 = 4.0;

/// The last rule of both grammars.
const LAST: &str = "function_definition";

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Rule {
    pub name: String,
    pub alternatives: Vec<Vec<String>>,
}

#[derive(Clone, Debug)]
pub struct Grammar {
    pub tokens: Vec<String>,
    pub rules: Vec<Rule>,
}

/// A line without its comment: what is in `/* … */` says that there is nothing, and what is behind `//` is for the reader.
fn without_comment(text: &str) -> Result<(String, bool)> {
    let text = text.split("//").next().unwrap_or_default().trim();
    match text.split_once("/*") {
        None => Ok((text.to_string(), false)),
        Some(("", rest)) if rest.ends_with("*/") => Ok((String::new(), true)),
        Some(_) => bail!("a comment inside of `{text}`"),
    }
}

fn is_token(word: &str) -> bool {
    word.starts_with(|c: char| c.is_ascii_uppercase())
        && word.bytes().all(|b| b.is_ascii_uppercase() || b.is_ascii_digit() || b == b'_')
}

fn is_rule(word: &str) -> bool {
    word.starts_with(|c: char| c.is_ascii_lowercase())
        && word.bytes().all(|b| b.is_ascii_lowercase() || b == b'_')
}

impl Grammar {
    pub fn read(page: &Page) -> Result<Grammar> {
        Grammar::of(page.section("9")?)
    }

    fn of(lines: &[Line]) -> Result<Grammar> {
        let mut tokens: Vec<String> = Vec::new();
        let mut rules: Vec<Rule> = Vec::new();
        // What was read of each line, to be compared with it.
        for line in lines.iter().filter(|line| line.is_fixed) {
            tokens.extend(line.text().split_whitespace().map(str::to_string));
        }
        ensure!(tokens.iter().all(|token| is_token(token)), "the list of tokens has other words: {tokens:?}");
        let mut is_over = false;
        for line in lines.iter().skip_while(|line| !line.is_italic) {
            if !line.is_italic {
                is_over = true;
            }
            // What stands behind it says how it can be made simpler, with names of rules among its words.
            if is_over {
                continue;
            }
            let text = line.text();
            let (text, is_nothing) = without_comment(&text)?;
            let words: Vec<String> = text.split_whitespace().map(str::to_string).collect();
            let is_at = |place: f64| (line.left() - place).abs() < NEAR;
            if let [name] = &words[..]
                && let Some(name) = name.strip_suffix(':')
                && is_at(MARGIN)
            {
                ensure!(is_rule(name), "`{name}` is no name of a rule");
                rules.push(Rule { name: name.to_string(), alternatives: Vec::new() });
                continue;
            }
            if words.is_empty() && !is_nothing {
                continue;
            }
            ensure!(!rules.is_empty(), "`{text}` stands before the first rule");
            ensure!(
                words.iter().all(|word| is_token(word) || is_rule(word)),
                "`{text}` has words that are neither tokens nor rules"
            );
            let alternatives = &mut rules.last_mut().expect("it has one").alternatives;
            match alternatives.last_mut() {
                Some(last) if !is_at(ALTERNATIVE) => last.extend(words),
                None if !is_at(ALTERNATIVE) => bail!("`{text}` goes on with nothing"),
                _ => alternatives.push(words),
            }
        }
        ensure!(
            rules.last().is_some_and(|rule| rule.name == LAST),
            "the grammar ends with another rule than {LAST}"
        );
        let grammar = Grammar { tokens, rules };
        grammar.check()?;
        Ok(grammar)
    }

    /// Every word that an alternative has is there, and everything that is there is used.
    fn check(&self) -> Result<()> {
        let names: BTreeSet<&str> = self.rules.iter().map(|rule| rule.name.as_str()).collect();
        ensure!(names.len() == self.rules.len(), "a rule is there twice");
        let used: BTreeSet<&str> = self
            .rules
            .iter()
            .flat_map(|rule| rule.alternatives.iter().flatten())
            .map(String::as_str)
            .collect();
        for word in &used {
            let is_there = names.contains(word) || self.tokens.iter().any(|token| token == word);
            ensure!(is_there, "`{word}` is neither a token nor a rule");
        }
        for rule in &self.rules {
            ensure!(!rule.alternatives.is_empty(), "`{}` has no alternative", rule.name);
        }
        Ok(())
    }
}

/// The keywords, each with its token, and the words that are reserved.
#[derive(Clone, Debug)]
pub struct Words {
    pub used: Vec<(String, String)>,
    pub reserved: Vec<String>,
}

/// The tokens that are not called like their keywords.
const OTHERWISE: [(&str, &str); 5] = [
    ("true", "BOOLCONSTANT"),
    ("false", "BOOLCONSTANT"),
    ("highp", "HIGH_PRECISION"),
    ("mediump", "MEDIUM_PRECISION"),
    ("lowp", "LOW_PRECISION"),
];

impl Words {
    pub fn read(page: &Page, section: &str, grammar: &Grammar) -> Result<Words> {
        // Both lists are bold, with what introduces them in front of each.
        let mut lists: Vec<Vec<String>> = Vec::new();
        let mut is_inside = false;
        for line in page.section(section)? {
            if line.is_bold {
                if !is_inside {
                    lists.push(Vec::new());
                }
                let own = lists.last_mut().expect("it has one");
                own.extend(line.text().split_whitespace().map(str::to_string));
            }
            is_inside = line.is_bold;
        }
        let [used, reserved] = &lists[..] else { bail!("{} lists of keywords", lists.len()) };
        let token = |word: &String| {
            let own = OTHERWISE.iter().find(|(other, _)| other == word);
            let token = own.map_or_else(|| word.to_uppercase(), |(_, token)| token.to_string());
            ensure!(grammar.tokens.contains(&token), "the keyword `{word}` has no token {token}");
            Ok((word.clone(), token))
        };
        let used: Vec<(String, String)> = used.iter().map(token).collect::<Result<_>>()?;
        for token in &grammar.tokens {
            let is_keyword = used.iter().any(|(_, own)| own == token);
            let is_other = token.ends_with("CONSTANT")
                || ["_OP", "_ASSIGN", "_PAREN", "_BRACKET", "_BRACE", "_ANGLE"]
                    .iter()
                    .any(|end| token.ends_with(end))
                || SIGNS.contains(&token.as_str());
            ensure!(is_keyword || is_other, "the token {token} is no keyword");
        }
        let mut reserved = reserved.clone();
        reserved.sort();
        reserved.dedup();
        Ok(Words { used, reserved })
    }
}

/// The other tokens that no keyword is: names, and signs that have names of their own.
const SIGNS: [&str; 20] = [
    "AMPERSAND",
    "BANG",
    "CARET",
    "COLON",
    "COMMA",
    "DASH",
    "DOT",
    "EQUAL",
    "FIELD_SELECTION",
    "IDENTIFIER",
    "PERCENT",
    "PLUS",
    "QUESTION",
    "SEMICOLON",
    "SLASH",
    "STAR",
    "TILDE",
    "TYPE_NAME",
    "VERTICAL_BAR",
    "PRECISION",
];

#[cfg(test)]
mod tests {
    use super::*;
    use crate::page::Cell;

    fn line(left: f64, text: &str, is_italic: bool, is_fixed: bool) -> Line {
        Line {
            page: 1,
            cells: vec![Cell { left, right: left + 100.0, text: text.into() }],
            is_bold: false,
            is_italic,
            is_fixed,
        }
    }

    fn lines(all: &[(f64, &str)]) -> Vec<Line> {
        let first = line(130.0, "IF ELSE SEMICOLON", false, true);
        std::iter::once(first).chain(all.iter().map(|(left, text)| line(*left, text, true, false))).collect()
    }

    /// spec 067 FR4: a rule has an alternative for each line that begins where alternatives do, and one that begins elsewhere goes on with the one above it.
    #[test]
    fn alternatives_go_over_lines() {
        let all = lines(&[
            (118.0, "statement:"),
            (138.0, "IF function_definition"),
            (118.0, "SEMICOLON"),
            (138.5, "/* nothing */"),
            (118.0, "// for the reader"),
            (118.0, "function_definition:"),
            (138.0, "statement ELSE"),
            (372.0, "statement // reserved"),
        ]);
        let grammar = Grammar::of(&all).unwrap();
        let of = |name: &str| {
            let rule = grammar.rules.iter().find(|rule| rule.name == name).unwrap();
            rule.alternatives.iter().map(|one| one.join(" ")).collect::<Vec<_>>()
        };
        assert_eq!(of("statement"), ["IF function_definition SEMICOLON", ""]);
        assert_eq!(of(LAST), ["statement ELSE statement"]);
    }

    /// spec 067 FR4: a word that is neither a token nor a rule, a rule without an alternative and one that is there twice are refused.
    #[test]
    fn what_is_not_there_is_refused() {
        for (all, why) in [
            (vec![(118.0, "function_definition:"), (138.0, "WHILE")], "`WHILE` is neither"),
            (vec![(118.0, "function_definition:"), (138.0, "b")], "`b` is neither"),
            (vec![(118.0, "b:"), (118.0, "function_definition:"), (138.0, "IF")], "`b` has no alternative"),
            (
                vec![
                    (118.0, "function_definition:"),
                    (138.0, "IF"),
                    (118.0, "function_definition:"),
                    (138.0, "IF"),
                ],
                "there twice",
            ),
            (vec![(118.0, "function_definition:"), (138.0, "IF +")], "neither tokens nor rules"),
            (vec![(118.0, "a:"), (138.0, "IF")], "ends with another rule"),
            (vec![(138.0, "IF")], "before the first rule"),
        ] {
            let said = format!("{:#}", Grammar::of(&lines(&all)).unwrap_err());
            assert!(said.contains(why), "{said}");
        }
    }
}
