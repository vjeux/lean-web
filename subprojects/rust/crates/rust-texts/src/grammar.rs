//! The notation of the Reference's grammar, as its guide for authors gives it (`dev-guide/src/grammar.md`): productions, read and printed again with
//! every space (spec 073 FR2, FR7).

use anyhow::{Context as _, Result, bail, ensure};

use crate::notation::{Choice, End, Is, Item, Member, Piece, Production, Times, Way, What};

/// The productions of a block. They print as the block.
pub fn read(text: &str) -> Result<Vec<Production>> {
    let mut cursor = Cursor { text, at: 0 };
    let mut all = Vec::new();
    while !cursor.rest().trim().is_empty() {
        let own = cursor.production().with_context(|| format!("at `{}`", cursor.here()))?;
        all.push(own);
    }
    let rest = cursor.rest().to_string();
    let again = print(&all) + &rest;
    ensure!(again == text, "printed as `{again}`");
    ensure!(rest.is_empty(), "the block ends with an empty line");
    Ok(all)
}

pub fn print(all: &[Production]) -> String {
    all.iter()
        .map(|Production { before, is_root, name, body }| {
            format!("{before}{}{name} ->{}", if *is_root { "@root " } else { "" }, choice(body))
        })
        .collect()
}

fn choice(Choice(ways): &Choice) -> String {
    let way = |Way { items, after }: &Way| items.iter().map(item).collect::<String>() + after;
    ways.iter().map(way).collect::<Vec<_>>().join("|")
}

fn item(Item { before, is }: &Item) -> String {
    let own = match is {
        Is::Cut => "^".to_string(),
        Is::Comment(text) => format!("//{text}"),
        Is::Piece(Piece { is_not_next, what, times, suffix, note }) => {
            let suffix = suffix.as_ref().map(|suffix| format!(" _{suffix}_")).unwrap_or_default();
            let note = note.as_ref().map(|note| format!("[^{note}]")).unwrap_or_default();
            format!(
                "{}{}{}{suffix}{note}",
                if *is_not_next { "!" } else { "" },
                print_what(what),
                print_times(times)
            )
        }
    };
    format!("{before}{own}")
}

pub fn print_what(what: &What) -> String {
    match what {
        What::Code(_, digits) => format!("U+{digits}"),
        What::Name(name) => name.clone(),
        What::Text(text) => format!("`{text}`"),
        What::Words(words) => format!("<{words}>"),
        What::Group(inside) => format!("({})", choice(inside)),
        What::Except(inside) => format!("~{}", print_what(inside)),
        What::Set(members) => {
            let end = |end: &End| match end {
                End::Sign(sign) => format!("`{sign}`"),
                End::Code(_, digits) | End::Number(_, digits) => format!("U+{digits}"),
            };
            let member = |member: &Member| match member {
                Member::Range(from, to) => format!("{}-{}", end(from), end(to)),
                Member::One(text) => format!("`{text}`"),
                Member::Name(name) => name.clone(),
                Member::Spaces(spaces) => spaces.clone(),
            };
            format!("[{}]", members.iter().map(member).collect::<String>())
        }
    }
}

fn print_times(times: &Times) -> String {
    match times {
        Times::Once => String::new(),
        Times::Optional => "?".to_string(),
        Times::Any => "*".to_string(),
        Times::Some => "+".to_string(),
        Times::As(name) => format!("{{{name}}}"),
        Times::Range { name, from, to, has_last } => {
            let name = name.as_ref().map(|name| format!("{name}:")).unwrap_or_default();
            let number = |own: &Option<u32>| own.map(|own| own.to_string()).unwrap_or_default();
            format!("{{{name}{}..{}{}}}", number(from), if *has_last { "=" } else { "" }, number(to))
        }
    }
}

struct Cursor<'a> {
    text: &'a str,
    at: usize,
}

fn is_of_a_name(c: char) -> bool {
    c.is_ascii_alphanumeric() || c == '_'
}

impl<'a> Cursor<'a> {
    fn rest(&self) -> &'a str {
        &self.text[self.at..]
    }

    fn here(&self) -> &'a str {
        self.rest().lines().next().unwrap_or_default()
    }

    fn eat(&mut self, sign: &str) -> bool {
        let is_there = self.rest().starts_with(sign);
        self.at += if is_there { sign.len() } else { 0 };
        is_there
    }

    fn take(&mut self, is_one: impl Fn(char) -> bool) -> &'a str {
        let rest = self.rest();
        let length = rest.find(|c| !is_one(c)).unwrap_or(rest.len());
        self.at += length;
        &rest[..length]
    }

    /// Everything up to a sign, and the sign.
    fn until(&mut self, end: char) -> Result<&'a str> {
        let rest = self.rest();
        let length = rest.find(end).with_context(|| format!("no `{end}` behind `{}`", self.here()))?;
        self.at += length + end.len_utf8();
        Ok(&rest[..length])
    }

    /// The spaces that come next. An empty line ends a production, and is taken by none of its parts.
    fn spaces(&mut self) -> &'a str {
        let rest = self.rest();
        let length = rest.len() - rest.trim_start_matches([' ', '\n']).len();
        let length =
            if rest[..length].contains("\n\n") { rest.find("\n\n").unwrap_or(length) } else { length };
        self.at += length;
        &rest[..length]
    }

    fn production(&mut self) -> Result<Production> {
        let start = self.at;
        loop {
            self.take(|c| c == '\n');
            if !self.rest().starts_with("//") {
                break;
            }
            self.take(|c| c != '\n');
        }
        let before = self.text[start..self.at].to_string();
        let is_root = self.eat("@root ");
        let name = self.take(is_of_a_name);
        ensure!(!name.is_empty() && self.eat(" ->"), "no production begins here");
        Ok(Production { before, is_root, name: name.to_string(), body: self.choice()? })
    }

    fn choice(&mut self) -> Result<Choice> {
        let mut ways = vec![self.way()?];
        while self.eat("|") {
            ways.push(self.way()?);
        }
        Ok(Choice(ways))
    }

    fn way(&mut self) -> Result<Way> {
        let mut items = Vec::new();
        loop {
            let start = self.at;
            let before = self.spaces().to_string();
            let is = match self.rest().chars().next() {
                None | Some('|' | ')' | '\n') => {
                    return Ok(Way { items, after: self.text[start..self.at].to_string() });
                }
                Some('^') => {
                    self.at += 1;
                    Is::Cut
                }
                Some('/') if self.eat("//") => Is::Comment(self.take(|c| c != '\n').to_string()),
                Some(_) => Is::Piece(self.piece()?),
            };
            items.push(Item { before, is });
        }
    }

    fn piece(&mut self) -> Result<Piece> {
        let is_not_next = self.eat("!");
        let what = self.what()?;
        let times = self.times()?;
        let mut suffix = None;
        if self.eat(" _") {
            // Up to the next underscore, but for those between backticks.
            let rest = self.rest();
            let mut is_code = false;
            let end = rest.char_indices().find(|(_, c)| {
                is_code ^= *c == '`';
                *c == '_' && !is_code
            });
            let (end, _) = end.with_context(|| format!("no end of `{}`", self.here()))?;
            suffix = Some(rest[..end].to_string());
            self.at += end + 1;
        }
        let note = if self.eat("[^") { Some(self.until(']')?.to_string()) } else { None };
        Ok(Piece { is_not_next, what, times, suffix, note })
    }

    fn what(&mut self) -> Result<What> {
        if self.eat("~") {
            return Ok(What::Except(Box::new(self.what()?)));
        }
        if self.eat("(") {
            let inside = self.choice()?;
            ensure!(self.eat(")"), "a group without an end, before `{}`", self.here());
            return Ok(What::Group(inside));
        }
        if self.eat("`") {
            return Ok(What::Text(self.until('`')?.to_string()));
        }
        if self.eat("<") {
            return Ok(What::Words(self.until('>')?.to_string()));
        }
        if self.eat("[") {
            return self.set();
        }
        if let Some((number, digits)) = self.code()? {
            return Ok(What::Code(number, digits));
        }
        let name = self.take(is_of_a_name);
        ensure!(!name.is_empty(), "nothing that is known: `{}`", self.here());
        Ok(What::Name(name.to_string()))
    }

    /// `U+0060`
    fn code(&mut self) -> Result<Option<(u32, String)>> {
        if !self.eat("U+") {
            return Ok(None);
        }
        let digits = self.take(|c| c.is_ascii_hexdigit());
        ensure!(
            (4..=6).contains(&digits.len()),
            "the number of a character has four to six digits: `{digits}`"
        );
        Ok(Some((u32::from_str_radix(digits, 16)?, digits.to_string())))
    }

    fn set(&mut self) -> Result<What> {
        let mut members = Vec::new();
        loop {
            let spaces = self.take(|c| c == ' ' || c == '\n');
            if !spaces.is_empty() {
                members.push(Member::Spaces(spaces.to_string()));
            }
            if self.eat("]") {
                return Ok(What::Set(members));
            }
            if self.rest().starts_with('`') || self.rest().starts_with("U+") {
                let from = self.end()?;
                match from {
                    Ok(from) if self.eat("-") => match self.end()? {
                        Ok(to) => members.push(Member::Range(from, to)),
                        Err(text) => bail!("`{text}` is no end of a range"),
                    },
                    Ok(End::Sign(sign)) => members.push(Member::One(sign.to_string())),
                    Ok(End::Number(..)) => bail!("the Reference has no numbers in a set"),
                    Ok(End::Code(number, digits)) => members
                        .push(Member::Range(End::Code(number, digits.clone()), End::Code(number, digits))),
                    Err(text) => members.push(Member::One(text)),
                }
                continue;
            }
            let name = self.take(is_of_a_name);
            ensure!(!name.is_empty(), "nothing that is known in a set: `{}`", self.here());
            members.push(Member::Name(name.to_string()));
        }
    }

    /// An end of a range, or several signs that are none.
    fn end(&mut self) -> Result<std::result::Result<End, String>> {
        if let Some((number, digits)) = self.code()? {
            return Ok(Ok(End::Code(number, digits)));
        }
        ensure!(self.eat("`"), "no sign at `{}`", self.here());
        let text = self.until('`')?;
        let mut signs = text.chars();
        Ok(match (signs.next(), signs.next()) {
            (Some(sign), None) => Ok(End::Sign(sign)),
            _ => Err(text.to_string()),
        })
    }

    fn times(&mut self) -> Result<Times> {
        for (sign, times) in [("?", Times::Optional), ("*", Times::Any), ("+", Times::Some)] {
            if self.eat(sign) {
                return Ok(times);
            }
        }
        if !self.eat("{") {
            return Ok(Times::Once);
        }
        let inside = self.until('}')?;
        let (name, range) = match inside.split_once(':') {
            Some((name, range)) => (Some(name.to_string()), range),
            None => (None, inside),
        };
        let Some((from, to)) = range.split_once("..") else {
            ensure!(
                name.is_none() && !inside.is_empty() && inside.chars().all(is_of_a_name),
                "`{inside}` says no number"
            );
            return Ok(Times::As(inside.to_string()));
        };
        let has_last = to.starts_with('=');
        let number = |digits: &str| -> Result<Option<u32>> {
            if digits.is_empty() { Ok(None) } else { Ok(Some(digits.parse()?)) }
        };
        Ok(Times::Range { name, from: number(from)?, to: number(to.trim_start_matches('='))?, has_last })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A production with everything that the notation has.
    const ALL: &str = "// before\n@root A ->\n      B? C* D+ // why\n    | `x` ^ !E F{2..} G{n:1..=255} G{n} H{..3}\n    | <words> ~[`a`-`z` U+000A-U+000D \\n LF `ab`] ~LF\n    | (I | U+0060) _except [J] or `_`_ K[^note]\n\nL -> M";

    /// spec 073 FR2: a production prints with every space that it was read with, and what the notation doesn't have stops the reader.
    #[test]
    fn productions_print_back() {
        let text = ALL.replace("\\n ", "");
        let found = read(&text).unwrap();
        assert_eq!(print(&found), text);
        assert_eq!(found.len(), 2);
        assert!(found[0].is_root && !found[1].is_root);
        assert_eq!(found[0].names(), ["B", "C", "D", "E", "F", "G", "G", "H", "LF", "LF", "I", "K"]);
        let Choice(ways) = &found[0].body;
        let Is::Piece(last) = &ways[3].items[1].is else { panic!("{ways:?}") };
        assert_eq!((last.suffix.as_deref(), last.note.as_deref()), (None, Some("note")));
        let Is::Piece(before) = &ways[3].items[0].is else { panic!("{ways:?}") };
        assert_eq!(before.suffix.as_deref(), Some("except [J] or `_`"));
        for wrong in [
            "A B",
            "A -> (B",
            "A -> `b",
            "A -> U+60",
            "A -> B{x y}",
            "A -> [`ab`-`c`]",
            "A -> %",
            "A -> B\n\n",
        ] {
            assert!(read(wrong).is_err(), "{wrong}");
        }
    }
}
