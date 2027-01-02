//! The prototypes of chapter 8: the left column of its tables, whose head is `Syntax`.

use anyhow::{Result, bail, ensure};

use crate::page::{Line, Page};

/// A parameter: whether it is written to, its precision if it has one, and its type as the text has it, `genType` too.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Parameter {
    pub is_out: bool,
    pub precision: Option<String>,
    pub type_: String,
    pub name: String,
    /// Whether it stands in brackets, `[, float bias]`.
    pub is_optional: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Prototype {
    pub section: String,
    pub precision: Option<String>,
    pub returns: String,
    pub name: String,
    pub parameters: Vec<Parameter>,
}

/// The head of a table, and how far to the right of it its left column goes.
const SYNTAX: &str = "Syntax";

pub fn read(page: &Page) -> Result<Vec<Prototype>> {
    let mut found = Vec::new();
    for (section, lines) in page.under("8") {
        found.extend(of(section, lines)?);
    }
    ensure!(!found.is_empty(), "no prototypes");
    Ok(found)
}

fn of(section: &str, lines: &[Line]) -> Result<Vec<Prototype>> {
    // Where the right column begins, as the head says; no table is there before its head.
    let mut right = None;
    let mut words = String::new();
    for line in lines {
        if let [first, second] = &line.cells[..]
            && first.text == SYNTAX
        {
            ensure!(second.text == "Description", "a table with the head {:?}", second.text);
            right = Some(second.left - 5.0);
            continue;
        }
        let Some(right) = right else { continue };
        for cell in line.cells.iter().filter(|cell| cell.left < right) {
            words.push_str(&cell.text);
            words.push(' ');
        }
    }
    let words = words.replace("^{", "").replace('}', "");
    let mut out = Vec::new();
    let mut tokens = split(&words).into_iter().peekable();
    while tokens.peek().is_some() {
        out.push(prototype(section, &mut tokens)?);
    }
    // What was read is what stands there.
    let printed: Vec<String> = out.iter().flat_map(|one| split(&one.to_string())).collect();
    ensure!(printed == split(&words), "the prototypes of {section} are not what stands there");
    Ok(out)
}

/// Words and signs.
fn split(text: &str) -> Vec<String> {
    let mut out: Vec<String> = Vec::new();
    let mut is_word = false;
    for c in text.chars() {
        let is_letter = c.is_ascii_alphanumeric() || c == '_';
        match out.last_mut() {
            Some(last) if is_word && is_letter => last.push(c),
            _ if c.is_whitespace() => {}
            _ => out.push(c.to_string()),
        }
        is_word = is_letter;
    }
    out
}

fn prototype(
    section: &str,
    tokens: &mut std::iter::Peekable<std::vec::IntoIter<String>>,
) -> Result<Prototype> {
    let mut next = || tokens.next().unwrap_or_default();
    let mut head = Vec::new();
    loop {
        match next().as_str() {
            "(" => break,
            "" => bail!("{section}: `{}` has no parameters", head.join(" ")),
            word => head.push(word.to_string()),
        }
    }
    let (precision, returns, name) = match &head[..] {
        [returns, name] => (None, returns.clone(), name.clone()),
        [precision, returns, name] => (Some(precision.clone()), returns.clone(), name.clone()),
        other => bail!("{section}: `{}` is no head of a prototype", other.join(" ")),
    };
    let mut parameters = Vec::new();
    let (mut own, mut is_optional): (Vec<String>, bool) = (Vec::new(), false);
    loop {
        let word = next();
        let ends = matches!(word.as_str(), "," | ")" | "[" | "]");
        if !ends {
            ensure!(!word.is_empty(), "{section}: the prototype of {name} has no end");
            own.push(word);
            continue;
        }
        if !own.is_empty() {
            let is_out = own.first().is_some_and(|word| word == "out");
            let rest = &own[usize::from(is_out)..];
            let (precision, type_, name) = match rest {
                [type_, name] => (None, type_.clone(), name.clone()),
                [precision, type_, name] => (Some(precision.clone()), type_.clone(), name.clone()),
                other => bail!("{section}: `{}` is no parameter of {name}", other.join(" ")),
            };
            parameters.push(Parameter { is_out, precision, type_, name, is_optional });
            own.clear();
        }
        match word.as_str() {
            "[" => is_optional = true,
            "]" => is_optional = false,
            ")" => break,
            _ => {}
        }
    }
    Ok(Prototype { section: section.to_string(), precision, returns, name, parameters })
}

impl std::fmt::Display for Prototype {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let before =
            |precision: &Option<String>| precision.as_ref().map_or(String::new(), |own| format!("{own} "));
        write!(f, "{}{} {}(", before(&self.precision), self.returns, self.name)?;
        for (i, one) in self.parameters.iter().enumerate() {
            let out = if one.is_out { "out " } else { "" };
            let own = format!("{out}{}{} {}", before(&one.precision), one.type_, one.name);
            match (one.is_optional, i) {
                (true, _) => write!(f, "[, {own}]")?,
                (false, 0) => write!(f, "{own}")?,
                (false, _) => write!(f, ", {own}")?,
            }
        }
        write!(f, ")")
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::page::Cell;

    fn line(cells: &[(f64, &str)]) -> Line {
        let cells = cells
            .iter()
            .map(|(left, text)| Cell { left: *left, right: *left + 100.0, text: text.to_string() })
            .collect();
        Line { page: 1, cells, is_bold: false, is_italic: false, is_fixed: false }
    }

    /// spec 067 FR4: a prototype is in the left column of a table, over as many lines as it needs, and is printed as it stands there.
    #[test]
    fn prototypes_are_printed_back() {
        let lines = [
            line(&[(115.0, "float before (int table)")]),
            line(&[(122.0, "Syntax"), (310.0, "Description")]),
            line(&[(120.0, "highp uint pack (mediump vec2 v)"), (309.0, "What it does (and how)")]),
            line(&[(121.0, "gvec4 look (gsampler2D s, vec2 P"), (309.0, "a text")]),
            line(&[(202.0, "[, float bias] )")]),
            line(&[(120.0, "genType cut (genType x, out genType i)")]),
        ];
        let found = of("8.3", &lines).unwrap();
        let shown: Vec<String> = found.iter().map(Prototype::to_string).collect();
        assert_eq!(
            shown,
            [
                "highp uint pack(mediump vec2 v)",
                "gvec4 look(gsampler2D s, vec2 P[, float bias])",
                "genType cut(genType x, out genType i)"
            ]
        );
        assert!(found[1].parameters[2].is_optional && found[2].parameters[1].is_out);
    }

    /// spec 067 FR4: what is no prototype is refused.
    #[test]
    fn what_is_no_prototype_is_refused() {
        for left in ["float", "float sin (", "a b c d (int x)", "float sin (x)"] {
            let lines = [line(&[(122.0, "Syntax"), (310.0, "Description")]), line(&[(120.0, left)])];
            assert!(of("8.1", &lines).is_err(), "{left}");
        }
    }
}
