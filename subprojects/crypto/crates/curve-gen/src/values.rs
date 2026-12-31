//! Lines that name a value, and the numbers in them.

use std::collections::BTreeMap;

use anyhow::{Context as _, Result, bail, ensure};

/// A number as a text writes it: a sum or a product as an expression of Lean on the integers, with what it is divided by.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Number {
    pub above: String,
    pub below: Option<String>,
}

impl Number {
    /// Whether it is digits only, and so a number that Lean can have as it is.
    pub fn is_plain(&self) -> bool {
        self.below.is_none() && self.above.chars().all(|c| c.is_ascii_hexdigit() || c == 'x')
    }
}

/// In which digits a number without `0x` is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Base {
    Decimal,
    Hexadecimal,
}

/// Lines by the labels that begin them: each label with the lines up to the next one, in their order. A line that belongs to no value ends the one before.
pub fn labelled<'a>(
    lines: impl IntoIterator<Item = &'a str>,
    label: impl Fn(&str) -> Option<(String, String)>,
    goes_on: impl Fn(&str) -> bool,
) -> Vec<(String, String)> {
    let mut found: Vec<(String, String)> = Vec::new();
    let mut is_open = false;
    for line in lines {
        let line = line.trim();
        if let Some(own) = label(line) {
            found.push(own);
            is_open = true;
        } else if is_open && goes_on(line) {
            let last = &mut found.last_mut().expect("one is open").1;
            // A number that is broken with `\` goes on without a space.
            if let Some(cut) = last.trim_end().strip_suffix('\\') {
                *last = cut.trim_end().to_string();
            } else {
                last.push(' ');
            }
            last.push_str(line);
        } else {
            is_open = false;
        }
    }
    found
}

/// Whether a line is digits in groups of eight, as the hexadecimal numbers of all these texts go on. One line has no space between two of its groups.
pub fn is_groups(line: &str) -> bool {
    let is_group = |group: &str| group.len() % 8 == 0 && group.chars().all(|c| c.is_ascii_hexdigit());
    !line.is_empty() && line.split_whitespace().all(is_group)
}

/// The digits of a hexadecimal number in groups.
pub fn digits(text: &str) -> Result<String> {
    let digits: String = text.split_whitespace().collect();
    ensure!(
        !digits.is_empty() && digits.chars().all(|c| c.is_ascii_hexdigit()),
        "`{text}` is no hexadecimal number"
    );
    Ok(digits)
}

/// What stands between the signs of equality of a value, each as a number: `2^{255}−19 (=0x7fffffff …)` has two. A parenthesis without its partner is that of `(=…)`; those with
/// the name of another parameter in them say how the value comes from these, and are left to whoever checks it.
pub fn numbers(text: &str, base: Base) -> Result<Vec<Number>> {
    let mut found = Vec::new();
    for part in text.split('=') {
        let part = balanced(part);
        if part.trim().is_empty() || part.contains(['p', 'n', 'm', 'h']) {
            continue;
        }
        found.push(number(&part, base).with_context(|| format!("in `{text}`"))?);
    }
    ensure!(!found.is_empty(), "`{text}` has no number");
    Ok(found)
}

/// A part without the parentheses that have no partner in it.
fn balanced(part: &str) -> String {
    let characters: Vec<char> = part.chars().collect();
    let mut open = Vec::new();
    let mut drop = Vec::new();
    for (i, c) in characters.iter().enumerate() {
        match c {
            '(' => open.push(i),
            ')' if open.pop().is_none() => drop.push(i),
            _ => {}
        }
    }
    drop.extend(open);
    characters.iter().enumerate().filter(|(i, _)| !drop.contains(i)).map(|(_, c)| c).collect()
}

/// One number: a sum of products of digits and powers, over another one or not.
pub fn number(text: &str, base: Base) -> Result<Number> {
    let mut reader = Reader { rest: text.trim(), base };
    let above = reader.sum()?;
    let below = match reader.take(&['/']) {
        true => Some(reader.factor()?),
        false => None,
    };
    ensure!(reader.rest.trim().is_empty(), "`{text}` has `{}` after its number", reader.rest);
    Ok(Number { above, below })
}

struct Reader<'a> {
    rest: &'a str,
    base: Base,
}

const MINUS: [char; 3] = ['−', '–', '-'];
const TIMES: [char; 3] = ['×', '⋅', '·'];

impl Reader<'_> {
    fn take(&mut self, signs: &[char]) -> bool {
        self.rest = self.rest.trim_start();
        match self.rest.chars().next() {
            Some(first) if signs.contains(&first) => {
                self.rest = &self.rest[first.len_utf8()..];
                true
            }
            _ => false,
        }
    }

    fn sum(&mut self) -> Result<String> {
        let mut out = if self.take(&MINUS) { format!("-{}", self.factor()?) } else { self.factor()? };
        loop {
            if self.take(&['+']) {
                out = format!("{out} + {}", self.factor()?);
            } else if self.take(&MINUS) {
                out = format!("{out} - {}", self.factor()?);
            } else if self.take(&TIMES) || self.rest.trim_start().starts_with('(') {
                out = format!("{out} * {}", self.factor()?);
            } else {
                return Ok(out);
            }
        }
    }

    fn factor(&mut self) -> Result<String> {
        if self.take(&['(']) {
            let inside = self.sum()?;
            ensure!(self.take(&[')']), "a parenthesis stays open");
            return Ok(format!("({inside})"));
        }
        let own = self.group()?;
        if !self.take(&['^']) {
            return Ok(own);
        }
        let exponent = match self.take(&['{']) {
            true => {
                let (inside, rest) = self.rest.split_once('}').context("an exponent stays open")?;
                self.rest = rest;
                inside.trim().to_string()
            }
            false => {
                let count = self.rest.bytes().take_while(u8::is_ascii_digit).count();
                let (inside, rest) = self.rest.split_at(count);
                self.rest = rest;
                inside.to_string()
            }
        };
        ensure!(
            !exponent.is_empty() && exponent.bytes().all(|c| c.is_ascii_digit()),
            "`{exponent}` is no exponent"
        );
        Ok(format!("{own} ^ {exponent}"))
    }

    /// Digits in groups. SP 800-186 has a second `0x` in one of its numbers.
    fn group(&mut self) -> Result<String> {
        self.rest = self.rest.trim_start();
        let is_marked = self.rest.starts_with("0x") || self.rest.starts_with("0X");
        let is_hexadecimal = is_marked || self.base == Base::Hexadecimal;
        let is_digit = |c: &u8| if is_hexadecimal { c.is_ascii_hexdigit() } else { c.is_ascii_digit() };
        let mut found = String::new();
        loop {
            let rest = self.rest.trim_start();
            let rest = match is_marked && (rest.starts_with("0x") || rest.starts_with("0X")) {
                true => rest[2..].trim_start(),
                false => rest,
            };
            let count = rest.bytes().take_while(is_digit).count();
            if count == 0 {
                break;
            }
            found.push_str(&rest[..count]);
            self.rest = &rest[count..];
        }
        if found.is_empty() {
            bail!("`{}` begins with no digit", self.rest);
        }
        Ok(if is_hexadecimal { hexadecimal(&found) } else { found })
    }
}

/// Digits as Lean has them.
pub fn hexadecimal(digits: &str) -> String {
    let digits = digits.trim_start_matches('0').to_lowercase();
    if digits.is_empty() { "0".to_string() } else { format!("0x{digits}") }
}

/// The exponents of a polynomial: `x^{163} + x^7 + x + 1` has 163, 7, 1 and 0.
pub fn exponents(text: &str) -> Result<Vec<u32>> {
    let term = |term: &str| -> Result<u32> {
        let term: String = term.chars().filter(|c| !c.is_whitespace() && !"{}".contains(*c)).collect();
        match term.as_str() {
            "1" => Ok(0),
            _ if term.chars().count() == 1 => Ok(1),
            _ => {
                let (_, exponent) = term.split_once('^').with_context(|| format!("`{term}` is no power"))?;
                exponent.parse().with_context(|| format!("`{term}` has no number as its exponent"))
            }
        }
    };
    let found = text.split('+').map(term).collect::<Result<Vec<_>>>()?;
    ensure!(found.is_sorted_by(|a, b| a > b), "`{text}` does not go from its highest power down");
    Ok(found)
}

/// The values of a list by their labels, of which none stands twice.
pub fn by_label(values: Vec<(String, String)>) -> Result<BTreeMap<String, String>> {
    let mut found = BTreeMap::new();
    for (label, value) in values {
        ensure!(!found.contains_key(&label), "`{label}` stands twice");
        found.insert(label, value);
    }
    Ok(found)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 063 FR19: a value is read in every form that these texts have: digits in groups with and without `0x`, a number that a line breaks, sums of powers, fractions,
    /// and what stands in `(=…)` after it.
    #[test]
    fn values_are_read_in_all_their_forms() {
        let read = |text, base| {
            let all = numbers(text, base).unwrap();
            all.into_iter().map(|own| (own.above, own.below)).collect::<Vec<_>>()
        };
        let one = |text: &str| (text.to_string(), None);
        assert_eq!(
            read("2^{255}−19 (=0x7fffffff ffffffed)", Base::Decimal),
            [one("2 ^ 255 - 19"), one("0x7fffffffffffffed")]
        );
        assert_eq!(
            read("−3 = 1157920892 0899 (=0xffffffff 00000001)", Base::Decimal),
            [one("-3"), one("11579208920899"), one("0xffffffff00000001")]
        );
        assert_eq!(read("4/5 = 46", Base::Decimal), [("4".to_string(), Some("5".to_string())), one("46")]);
        assert_eq!(read("DB7C 2ABF62E3 = (2^{128} −3)/76439", Base::Hexadecimal)[0], one("0xdb7c2abf62e3"));
        assert_eq!(
            read("(2^{128} −3)/76439", Base::Decimal),
            [("(2 ^ 128 - 3)".to_string(), Some("76439".to_string()))]
        );
        assert_eq!(read("(=(p+1) − h⋅ n = − 0xa6 f7cef517)", Base::Decimal), [one("-0xa6f7cef517")]);
        assert_eq!(read("0 (=0x0000000 00000000) 00000000)", Base::Decimal), [one("0"), one("0")]);
        assert_eq!(
            read("0x80e2e198 f8cdbecd 0x86b12053", Base::Decimal),
            [one("0x80e2e198f8cdbecd86b12053")]
        );
        assert_eq!(
            read("2^{224}(2^{32} − 1) + 2^{192}", Base::Decimal),
            [one("2 ^ 224 * (2 ^ 32 - 1) + 2 ^ 192")]
        );
        assert!(numbers("n/a (binary)", Base::Decimal).is_err());
        assert_eq!(exponents("x^{163} + x^8 + x^2 + x + 1").unwrap(), [163, 8, 2, 1, 0]);
        assert!(exponents("x^2 + x^{163}").is_err());
        let lines = ["words", "n:   12\\", "34", "(=0x4d2)", "words", "56", "h:   1"];
        let label =
            |line: &str| line.split_once(":   ").map(|(label, value)| (label.to_string(), value.to_string()));
        let goes_on = |line: &str| line.starts_with(|c: char| c.is_ascii_digit() || c == '(');
        let found = labelled(lines, label, goes_on);
        let expected = [("n", "1234 (=0x4d2)"), ("h", "1")];
        assert_eq!(found, expected.map(|(label, value)| (label.to_string(), value.to_string())));
    }
}
