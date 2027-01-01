//! The notation of the FLS's grammar, as its chapter on the method of description gives it (`fls_79rl6ylmct07`), read into the same productions as the
//! Reference's and printed again with every space (spec 073 FR2, FR7).
//!
//! A block has productions, `Name ::= …`, or a list of signs, each on a line of its own, which are what the words around it talk about.

use anyhow::{Context as _, Result, ensure};

use crate::notation::{Choice, End, Is, Item, Member, Piece, Production, Times, Way, What};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Syntax {
    Productions(Vec<Production>),
    /// What stands on each line.
    Shown(Vec<Choice>),
    /// A program in Rust, which the FLS has in such a block eight times.
    Code,
}

/// What is in a block. It prints as the block.
pub fn read(text: &str) -> Result<Syntax> {
    let found = match text.contains("::=") {
        true => {
            let mut cursor = Cursor { text, at: 0 };
            let mut all = Vec::new();
            while !cursor.rest().trim().is_empty() {
                all.push(cursor.production().with_context(|| format!("at `{}`", cursor.here()))?);
            }
            Syntax::Productions(all)
        }
        false => {
            let of = |line: &str| {
                let mut cursor = Cursor { text: line, at: 0 };
                let own = cursor.choice()?;
                ensure!(cursor.rest().is_empty(), "`{}` is left of `{line}`", cursor.rest());
                Ok(own)
            };
            match text.split('\n').map(of).collect::<Result<_>>() {
                Ok(all) => Syntax::Shown(all),
                Err(_) if !text.contains("$$") => return Ok(Syntax::Code),
                Err(why) => return Err(why),
            }
        }
    };
    let again = print(&found);
    ensure!(again == text, "`{text}` is printed as `{again}`");
    Ok(found)
}

pub fn print(all: &Syntax) -> String {
    match all {
        Syntax::Productions(all) => {
            all.iter().map(|own| format!("{}{} ::={}", own.before, own.name, choice(&own.body))).collect()
        }
        Syntax::Shown(all) => all.iter().map(choice).collect::<Vec<_>>().join("\n"),
        Syntax::Code => String::new(),
    }
}

pub fn choice(Choice(ways): &Choice) -> String {
    let item = |Item { before, is }: &Item| match is {
        Is::Piece(Piece { what, times, .. }) => format!("{before}{}{}", print_what(what), print_times(times)),
        Is::Cut | Is::Comment(_) => unreachable!("the FLS has none"),
    };
    let way = |Way { items, after }: &Way| items.iter().map(item).collect::<String>() + after;
    ways.iter().map(way).collect::<Vec<_>>().join("|")
}

fn print_what(what: &What) -> String {
    match what {
        What::Name(name) => name.clone(),
        What::Text(text) => format!("$${text}$$"),
        What::Group(inside) => format!("({})", choice(inside)),
        What::Except(inside) => format!("~{}", print_what(inside)),
        What::Set(members) => {
            let end = |end: &End| match end {
                End::Sign(sign) => format!("$${sign}$$"),
                End::Code(_, digits) | End::Number(_, digits) => format!("$${digits}$$"),
            };
            let member = |member: &Member| match member {
                Member::Range(from, to) => format!("{}-{}", end(from), end(to)),
                Member::One(text) => format!("$${text}$$"),
                Member::Name(name) => name.clone(),
                Member::Spaces(spaces) => spaces.clone(),
            };
            format!("[{}]", members.iter().map(member).collect::<String>())
        }
        What::Code(..) | What::Words(_) => unreachable!("the FLS has none"),
    }
}

fn print_times(times: &Times) -> String {
    match times {
        Times::Once => String::new(),
        Times::Optional => "?".to_string(),
        Times::Any => "*".to_string(),
        Times::Some => "+".to_string(),
        Times::Range { from: Some(from), to: Some(to), .. } => format!("{from}-{to}"),
        Times::Range { .. } | Times::As(_) => unreachable!("the FLS has none"),
    }
}

struct Cursor<'a> {
    text: &'a str,
    at: usize,
}

fn is_of_a_name(c: char) -> bool {
    c.is_ascii_alphabetic() || c == '_'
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

    /// The spaces that come next. An empty line ends a production.
    fn spaces(&mut self) -> &'a str {
        let rest = self.rest();
        let length = rest.len() - rest.trim_start_matches([' ', '\n']).len();
        let length =
            if rest[..length].contains("\n\n") { rest.find("\n\n").unwrap_or(length) } else { length };
        self.at += length;
        &rest[..length]
    }

    fn production(&mut self) -> Result<Production> {
        // One name stands a space to the right.
        let before = self.take(|c| c == '\n' || c == ' ').to_string();
        let name = self.take(|c| is_of_a_name(c) || c.is_ascii_digit());
        ensure!(!name.is_empty() && self.eat(" ::="), "no production begins here");
        Ok(Production { before, is_root: false, name: name.to_string(), body: self.choice()? })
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
            if self.rest().is_empty() || self.rest().starts_with(['|', ')', '\n']) {
                return Ok(Way { items, after: self.text[start..self.at].to_string() });
            }
            let what = self.what()?;
            let times = self.times()?;
            let piece = Piece { is_not_next: false, what, times, suffix: None, note: None };
            items.push(Item { before, is: Is::Piece(piece) });
        }
    }

    /// What stands between two times `$$`. A sign can be the same: `$$$$$`.
    fn literal(&mut self) -> Result<Option<&'a str>> {
        if !self.eat("$$") {
            return Ok(None);
        }
        let rest = self.rest();
        let first = rest.chars().next().map_or(0, char::len_utf8);
        let end =
            first + rest.get(first..).and_then(|rest| rest.find("$$")).context("no end of a literal")?;
        self.at += end + 2;
        Ok(Some(&rest[..end]))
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
        if let Some(text) = self.literal()? {
            return Ok(What::Text(text.to_string()));
        }
        if self.eat("[") {
            return self.set();
        }
        // `HexadecimalDigit1-6` is a name with how often it comes.
        let name = self.take(is_of_a_name);
        ensure!(!name.is_empty(), "nothing that is known: `{}`", self.here());
        Ok(What::Name(name.to_string()))
    }

    fn set(&mut self) -> Result<What> {
        let mut members = Vec::new();
        loop {
            let spaces = self.take(|c| c == ' ');
            if !spaces.is_empty() {
                members.push(Member::Spaces(spaces.to_string()));
            }
            if self.eat("]") {
                return Ok(What::Set(members));
            }
            let Some(own) = self.literal()? else {
                let name = self.take(is_of_a_name);
                ensure!(!name.is_empty(), "nothing that is known in a set: `{}`", self.here());
                members.push(Member::Name(name.to_string()));
                continue;
            };
            if !self.eat("-") {
                members.push(Member::One(own.to_string()));
                continue;
            }
            let to = self.literal()?.context("a range without an end")?;
            members.push(match (one(own), one(to)) {
                (Some(from), Some(to)) => Member::Range(End::Sign(from), End::Sign(to)),
                // `[$$0$$-$$31$$]`: the numbers of registers, though the notation has only characters there.
                _ => {
                    let number =
                        |text: &str| -> Result<End> { Ok(End::Number(text.parse()?, text.to_string())) };
                    Member::Range(number(own)?, number(to)?)
                }
            });
        }
    }

    fn times(&mut self) -> Result<Times> {
        for (sign, times) in [("?", Times::Optional), ("*", Times::Any), ("+", Times::Some)] {
            if self.eat(sign) {
                return Ok(times);
            }
        }
        let from = self.take(|c| c.is_ascii_digit());
        if from.is_empty() {
            return Ok(Times::Once);
        }
        ensure!(self.eat("-"), "a number that is no range: `{from}{}`", self.here());
        let to = self.take(|c| c.is_ascii_digit());
        Ok(Times::Range { name: None, from: Some(from.parse()?), to: Some(to.parse()?), has_last: true })
    }
}

/// The sign that a text is, if it is one alone.
pub fn one(text: &str) -> Option<char> {
    let mut signs = text.chars();
    signs.next().filter(|_| signs.next().is_none())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 073 FR2: what is in a block of syntax prints as the block: productions, lists of signs, and programs, of which nothing is read.
    #[test]
    fn blocks_print_back() {
        let text = "A ::=\n    B? $$x$$ C*\n  | D+ (E | $$$$$) HexadecimalDigit1-6\n\n F ::= [$$a$$-$$z$$ $$\\n$$ G] ~[$$*$$] [$$0$$-$$31$$]";
        let Syntax::Productions(found) = read(text).unwrap() else { panic!("no productions") };
        assert_eq!(print(&Syntax::Productions(found.clone())), text);
        assert_eq!(found.iter().map(|own| own.name.as_str()).collect::<Vec<_>>(), ["A", "F"]);
        assert_eq!(found[0].names(), ["B", "C", "D", "E", "HexadecimalDigit"]);
        let Choice(ways) = &found[1].body;
        let Is::Piece(last) = &ways[0].items[2].is else { panic!("{ways:?}") };
        let numbers = Member::Range(End::Number(0, "0".to_string()), End::Number(31, "31".to_string()));
        assert_eq!(last.what, What::Set(vec![numbers]));
        assert!(matches!(read("$$..$$ Name\n$$..=$$").unwrap(), Syntax::Shown(lines) if lines.len() == 2));
        assert_eq!(read("for p in e {\n    b;\n}").unwrap(), Syntax::Code);
        for wrong in ["A ::= (B", "A ::= $$b", "A ::= B3", "A ::= [$$a$$-b]", "$$a$$ ]"] {
            assert!(read(wrong).is_err(), "{wrong}");
        }
    }
}
