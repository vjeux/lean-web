//! Pages in reStructuredText as the FLS has them, read into blocks and printed again as they were (spec 073 FR2).
//!
//! What stands further to the right belongs to what stands before it: the lines of an item, and the body of a directive. A paragraph can begin with
//! its name, `:dp:`; that is how the FLS names its statements.

use anyhow::{Result, bail, ensure};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Block {
    Blank,
    /// A title with the sign of the line under it, and how long that is.
    Heading {
        title: String,
        sign: char,
        length: usize,
    },
    /// `.. _fls_48qldfwwh493:`: the name of what follows.
    Label(String),
    /// `.. _Ferrocene: https://ferrocene.dev`: where the links of this name lead.
    Target {
        name: String,
        to: String,
    },
    /// `.. rubric:: Syntax`: its name, what stands behind it, its options, whether an empty line divides its body from these, and how far to
    /// the right that stands.
    Directive {
        name: String,
        says: String,
        options: Vec<String>,
        has_gap: bool,
        offset: usize,
        body: Body,
    },
    /// `.. ` and words that nobody sees who reads the page: those in its first line, and how far to the right the others stand.
    Comment(String, usize, Vec<String>),
    Words(Words),
    Item {
        mark: String,
        gap: usize,
        inside: Vec<Block>,
    },
    /// What stands further to the right behind words that end with `::`: how far, and its lines.
    Literal(usize, Vec<String>),
    /// What stands further to the right for no reason that it gives.
    Right(usize, Vec<Block>),
}

/// A paragraph, with its name where it has one, and what stands behind that in the same line.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Words {
    pub name: Option<String>,
    pub beside: String,
    pub lines: Vec<String>,
}

impl Words {
    /// All of its words, in a line for each of its own.
    pub fn text(&self) -> String {
        let beside = self.beside.trim_matches([' ', '`']);
        let first = (!beside.is_empty()).then(|| beside.to_string());
        first.into_iter().chain(self.lines.iter().cloned()).collect::<Vec<_>>().join("\n")
    }
}

/// What is in a directive: code and lists of names as their lines are, everything else as blocks.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Body {
    Nothing,
    Lines(Vec<String>),
    Blocks(Vec<Block>),
}

/// The directives of the FLS, and whether what is in them is blocks.
const DIRECTIVES: [(&str, bool); 11] = [
    ("appendices", false),
    ("caution", true),
    ("code-block", false),
    ("default-domain", false),
    ("informational-page", false),
    ("informational-section", false),
    ("items-with-rubric", false),
    ("list-table", true),
    ("rubric", false),
    ("syntax", false),
    ("toctree", false),
];

/// How far to the right the body of a directive stands. What begins further to the right is a part of its own in it, and a few stand nearer.
const INSIDE: usize = 3;

/// The blocks of a page, which print as the page.
pub fn page(text: &str) -> Result<Vec<Block>> {
    let has_end = text.ends_with('\n');
    let body = text.strip_suffix('\n').unwrap_or(text);
    let blocks = blocks(&body.split('\n').map(str::to_string).collect::<Vec<_>>())?;
    let again = print(&blocks);
    if let Some((i, (here, there))) =
        again.iter().zip(body.split('\n')).enumerate().find(|(_, (a, b))| a.as_str() != *b)
    {
        bail!("line {} is printed as `{here}`, and is `{there}`", i + 1);
    }
    ensure!(again.join("\n") + if has_end { "\n" } else { "" } == text, "it is printed with another end");
    Ok(blocks)
}

fn indent(line: &str) -> usize {
    line.len() - line.trim_start_matches(' ').len()
}

/// The line under a title.
fn underline(line: &str) -> Option<char> {
    let sign = line.chars().next().filter(|sign| "=-~^.".contains(*sign))?;
    (line.len() >= 3 && line.chars().all(|c| c == sign)).then_some(sign)
}

/// The lines from the first one on that stand at least so far to the right, without that, and how many they are. The empty ones at the end are not of it.
fn inside(lines: &[String], offset: usize) -> (Vec<String>, usize) {
    let end = lines.iter().position(|line| !line.is_empty() && indent(line) < offset).unwrap_or(lines.len());
    let count = lines[..end].iter().rposition(|line| !line.is_empty()).map_or(0, |last| last + 1);
    (lines[..count].iter().map(|line| line.get(offset..).unwrap_or_default().to_string()).collect(), count)
}

fn blocks(lines: &[String]) -> Result<Vec<Block>> {
    let mut out: Vec<Block> = Vec::new();
    let mut i = 0;
    while let Some(line) = lines.get(i) {
        if line.is_empty() {
            out.push(Block::Blank);
            i += 1;
            continue;
        }
        ensure!(
            !line.ends_with(' ') || line.trim_start() == line && crate::markdown::mark(line).is_none(),
            "a line ends with a space: `{line}`"
        );
        if indent(line) > 0 {
            let is_announced = out.iter().rev().find(|own| **own != Block::Blank).is_some_and(|own| matches!(own, Block::Words(words) if words.lines.last().is_some_and(|line| line.ends_with("::"))));
            let offset = indent(line);
            let (own, count) = inside(&lines[i..], offset);
            out.push(if is_announced {
                Block::Literal(offset, own)
            } else {
                Block::Right(offset, blocks(&own)?)
            });
            i += count;
            continue;
        }
        if let Some(sign) = lines.get(i + 1).and_then(|next| underline(next)) {
            out.push(Block::Heading { title: line.clone(), sign, length: lines[i + 1].len() });
            i += 2;
            continue;
        }
        if let Some(rest) =
            line.strip_prefix(".. ").or_else(|| line.strip_prefix("..").filter(|rest| rest.is_empty()))
        {
            i += 1;
            let first = lines[i..].iter().find(|line| !line.is_empty());
            let offset = first.map_or(INSIDE, |line| indent(line).clamp(1, INSIDE));
            let (body, count) = inside(&lines[i..], offset);
            if let Some(name) = rest.strip_prefix('_') {
                match name.strip_suffix(':') {
                    Some(name) => out.push(Block::Label(name.to_string())),
                    None => match name.split_once(": ") {
                        Some((name, to)) => {
                            out.push(Block::Target { name: name.to_string(), to: to.to_string() })
                        }
                        None => bail!("a name that leads nowhere: `{line}`"),
                    },
                }
                continue;
            }
            i += count;
            let directive = rest.split_once("::").filter(|(name, _)| !name.contains(' '));
            let Some((name, says)) = directive else {
                out.push(Block::Comment(rest.to_string(), offset, body));
                continue;
            };
            let Some((_, has_blocks)) = DIRECTIVES.iter().find(|(own, _)| *own == name) else {
                bail!("the directive `{name}` is not known")
            };
            let options =
                body.iter().take_while(|line| line.starts_with(':') && !line.starts_with(":dp:")).count();
            let (options, rest) = body.split_at(options);
            let has_gap = rest.first().is_some_and(String::is_empty);
            let rest = &rest[usize::from(has_gap)..];
            let body = match has_blocks {
                _ if rest.is_empty() => Body::Nothing,
                true => Body::Blocks(blocks(rest)?),
                false => Body::Lines(rest.to_vec()),
            };
            out.push(Block::Directive {
                name: name.to_string(),
                says: says.to_string(),
                options: options.to_vec(),
                has_gap,
                offset,
                body,
            });
            continue;
        }
        if let Some((mark, gap)) = mark(line) {
            let offset = mark.len() + gap;
            let first = line.get(offset..).unwrap_or_default().to_string();
            let (rest, count) = inside(&lines[i + 1..], offset);
            let own: Vec<String> = [first].into_iter().chain(rest).collect();
            out.push(Block::Item { mark: mark.to_string(), gap, inside: blocks(&own)? });
            i += 1 + count;
            continue;
        }
        let end = lines[i..]
            .iter()
            .position(|line| line.is_empty() || line.starts_with(".. ") || line == "..")
            .unwrap_or(lines.len() - i);
        let own = &lines[i..i + end];
        if let Some(line) = own.iter().find(|line| indent(line) > 0) {
            bail!("a line of a paragraph stands further to the right: `{line}`");
        }
        out.push(Block::Words(words(own)));
        i += end;
    }
    Ok(out)
}

/// The mark of an item; one of a table can have nothing behind it.
fn mark(line: &str) -> Option<(&str, usize)> {
    if line == "-" { Some(("-", 0)) } else { crate::markdown::mark(line) }
}

fn words(lines: &[String]) -> Words {
    match lines[0].strip_prefix(":dp:`").and_then(|rest| rest.split_once('`')) {
        Some((name, beside)) => {
            Words { name: Some(name.to_string()), beside: beside.to_string(), lines: lines[1..].to_vec() }
        }
        None => Words { name: None, beside: String::new(), lines: lines.to_vec() },
    }
}

pub fn print(blocks: &[Block]) -> Vec<String> {
    let mut out: Vec<String> = Vec::new();
    let right = |line: &String, offset: usize| {
        if line.is_empty() { String::new() } else { " ".repeat(offset) + line }
    };
    for block in blocks {
        match block {
            Block::Blank => out.push(String::new()),
            Block::Heading { title, sign, length } => {
                out.push(title.clone());
                out.push(sign.to_string().repeat(*length));
            }
            Block::Label(name) => out.push(format!(".. _{name}:")),
            Block::Target { name, to } => out.push(format!(".. _{name}: {to}")),
            Block::Directive { name, says, options, has_gap, offset, body } => {
                out.push(format!(".. {name}::{says}"));
                out.extend(options.iter().map(|line| right(line, *offset)));
                if *has_gap {
                    out.push(String::new());
                }
                let lines = match body {
                    Body::Nothing => vec![],
                    Body::Lines(lines) => lines.clone(),
                    Body::Blocks(blocks) => print(blocks),
                };
                out.extend(lines.iter().map(|line| right(line, *offset)));
            }
            Block::Comment(first, offset, lines) => {
                out.push(format!(".. {first}").trim_end().to_string());
                out.extend(lines.iter().map(|line| right(line, *offset)));
            }
            Block::Words(Words { name, beside, lines }) => {
                out.extend(name.iter().map(|name| format!(":dp:`{name}`{beside}")));
                out.extend(lines.iter().cloned());
            }
            Block::Item { mark, gap, inside } => {
                let offset = mark.len() + gap;
                for (i, line) in print(inside).iter().enumerate() {
                    out.push(if i == 0 {
                        format!("{mark}{}{line}", " ".repeat(*gap))
                    } else {
                        right(line, offset)
                    });
                }
            }
            Block::Literal(offset, lines) => out.extend(lines.iter().map(|line| right(line, *offset))),
            Block::Right(offset, blocks) => out.extend(print(blocks).iter().map(|line| right(line, *offset))),
        }
    }
    out
}

/// What stands inside of words.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Inline {
    Text(String),
    /// `` :t:`[crate]s` ``: what kind of name it is, and the name.
    Role(String, String),
    /// Between two backticks on each side.
    Code(String),
    Emphasis(String, String),
    /// `` `release notes`_ ``, or with its address inside.
    Link(String),
    /// `|spec_version|`: what stands in the place of this name.
    Given(String),
    Escaped(char),
}

/// The kinds of names that the FLS has, each as its guide says, and how they are shown.
const ROLES: [(&str, bool); 12] = [
    ("t", false),
    ("dt", false),
    ("c", true),
    ("dc", true),
    ("s", true),
    ("ds", true),
    ("std", true),
    ("p", false),
    ("ref", false),
    ("doc", false),
    ("sup", false),
    ("math", false),
];

pub fn inlines(text: &str) -> Result<Vec<Inline>> {
    let mut out: Vec<Inline> = Vec::new();
    let mut words = String::new();
    let mut at = 0;
    while let Some(c) = text[at..].chars().next() {
        let rest = &text[at..];
        let is_at_start = at == 0
            || text[..at].ends_with(|c: char| c.is_whitespace() || "([{\"'-/*".contains(c))
            || text[..at].ends_with("\\ ");
        let between = |from: usize, end: &str| {
            rest[from..].find(end).map(|n| (rest[from..from + n].to_string(), from + n + end.len()))
        };
        let found = match c {
            '`' if rest.starts_with("``") => {
                between(2, "``").map(|(code, length)| (Inline::Code(code), length))
            }
            '`' if is_at_start => link(rest),
            ':' => rest[1..]
                .find(":`")
                .filter(|n| *n > 0 && rest[1..1 + n].chars().all(|c| c.is_ascii_lowercase()))
                .and_then(|n| {
                    let (name, length) = between(n + 3, "`")?;
                    Some((Inline::Role(rest[1..1 + n].to_string(), name), length))
                }),
            '*' if rest.starts_with("**") && is_at_start => {
                between(2, "**").map(|(own, length)| (Inline::Emphasis("**".to_string(), own), length))
            }
            '*' if is_at_start && !rest[1..].starts_with([' ', '\n']) => {
                between(1, "*").map(|(own, length)| (Inline::Emphasis("*".to_string(), own), length))
            }
            '|' if is_at_start && !rest[1..].starts_with(' ') => between(1, "|")
                .filter(|(name, _)| name.chars().all(|c| c.is_ascii_lowercase() || c == '_'))
                .map(|(name, length)| (Inline::Given(name), length)),
            '\\' => rest[1..].chars().next().map(|sign| (Inline::Escaped(sign), 1 + sign.len_utf8())),
            _ => None,
        };
        match found {
            Some((inline, length)) => {
                if !words.is_empty() {
                    out.push(Inline::Text(std::mem::take(&mut words)));
                }
                out.push(inline);
                at += length;
            }
            None => {
                words.push(c);
                at += c.len_utf8();
            }
        }
    }
    if !words.is_empty() {
        out.push(Inline::Text(words));
    }
    for own in &out {
        if let Inline::Role(role, _) = own {
            ensure!(
                ROLES.iter().any(|(name, _)| name == role),
                "the role `{role}` is not known, in `{text}`"
            );
        }
    }
    let again: String = out.iter().map(print_inline).collect();
    ensure!(again == text, "`{text}` is printed as `{again}`");
    Ok(out)
}

/// `` `shown <address>`_ ``, with a backslash before each backtick inside.
fn link(text: &str) -> Option<(Inline, usize)> {
    let mut before = '`';
    let end = text.char_indices().skip(1).find(|(_, c)| {
        let is_end = *c == '`' && before != '\\';
        before = *c;
        is_end
    });
    let (end, _) = end?;
    text[end + 1..].starts_with('_').then(|| (Inline::Link(text[1..end].to_string()), end + 2))
}

fn print_inline(own: &Inline) -> String {
    match own {
        Inline::Text(text) => text.clone(),
        Inline::Role(role, name) => format!(":{role}:`{name}`"),
        Inline::Code(code) => format!("``{code}``"),
        Inline::Emphasis(mark, text) => format!("{mark}{text}{mark}"),
        Inline::Link(text) => format!("`{text}`_"),
        Inline::Given(name) => format!("|{name}|"),
        Inline::Escaped(sign) => format!("\\{sign}"),
    }
}

/// What a name of a role shows: `[crate]s` is `crates`, and `criteria <criterion>` is `criteria`.
pub fn shown(name: &str) -> String {
    let name = name
        .strip_suffix('>')
        .and_then(|name| name.rsplit_once(" <").or_else(|| name.rsplit_once("\n<")))
        .map_or(name, |(shown, _)| shown);
    match (name.find('['), name.find(']')) {
        (Some(open), Some(close)) if open < close => {
            format!("{}{}{}", &name[..open], &name[open + 1..close], &name[close + 1..])
        }
        _ => name.to_string(),
    }
}

/// The name that a role means: `crate` of `[crate]s`, and `criterion` of `criteria <criterion>`.
pub fn meant(name: &str) -> String {
    let inside = name.strip_suffix('>').and_then(|name| name.rsplit_once('<')).map(|(_, meant)| meant);
    let between = || {
        name.find('[')
            .zip(name.find(']'))
            .filter(|(open, close)| open < close)
            .map(|(open, close)| &name[open + 1..close])
    };
    inside.or_else(between).unwrap_or(name).split_whitespace().collect::<Vec<_>>().join(" ")
}

/// What somebody reads: names of code between backticks, and everything else without marks.
pub fn plain(all: &[Inline]) -> String {
    all.iter()
        .map(|own| match own {
            Inline::Text(text) => text.replace("---", "—"),
            Inline::Role(role, name) if role == "sup" => format!("^{}", shown(name)),
            Inline::Role(role, name) if role == "math" => name.clone(),
            Inline::Role(role, name) => match ROLES.iter().any(|(own, is_code)| own == role && *is_code) {
                true => format!("`{}`", shown(name)),
                false => shown(name),
            },
            Inline::Code(code) => format!("`{code}`"),
            Inline::Emphasis(_, text) => text.clone(),
            Inline::Link(text) => {
                text.rsplit_once('<').map_or(text.as_str(), |(shown, _)| shown).trim_end().replace("\\`", "`")
            }
            Inline::Given(name) => format!("|{name}|"),
            Inline::Escaped(' ' | '\n') => String::new(),
            Inline::Escaped(sign) => sign.to_string(),
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    const PAGE: &str = ".. SPDX: none\n   so it is\n\n.. default-domain:: spec\n\n.. _fls_a:\n\nTitle\n=====\n\n.. rubric:: Legality Rules\n\n:dp:`fls_b`\nA :t:`crate` is\n:dt:`compiled`.\n\n* :dp:`fls_c`\n  One:\n\n  #. Inner\n\n    Further\n\n\
                        .. code-block:: rust\n   :caption: x\n\n   fn f() {\n\n   }\n\n.. list-table::\n\n   * - :dp:`fls_d`\n     - Cell\n\nIt says::\n\n   as it is\n\n.. _Ferrocene: https://ferrocene.dev";

    /// spec 073 FR2: what was read prints as the page, and what nobody has written a block for stops the reader.
    #[test]
    fn pages_of_the_fls_print_back() {
        for text in [PAGE.to_string(), format!("{PAGE}\n")] {
            let blocks = page(&text).unwrap();
            assert_eq!(blocks.iter().filter(|block| **block != Block::Blank).count(), 12, "{blocks:#?}");
        }
        for (wrong, why) in [
            ("a\n b\n", "further to the right"),
            (".. unknown:: x\n", "is not known"),
            (".. _nowhere\n", "a name that leads nowhere"),
            ("- a \n", "a line ends with a space"),
        ] {
            let found = format!("{:#}", page(wrong).unwrap_err());
            assert!(found.contains(why), "{wrong:?}: {found}");
        }
    }

    /// spec 073 FR2: what somebody reads of words with roles, and which name each means.
    #[test]
    fn roles_have_names() {
        let text =
            "Two :t:`[crate]s`, :t:`criteria <criterion>` of :std:`core::fmt`, ``a``\\ s and *so* `on <x>`_.";
        let found = inlines(text).unwrap();
        assert_eq!(plain(&found), "Two crates, criteria of `core::fmt`, `a`s and so on.");
        let names = found.iter().filter_map(|own| match own {
            Inline::Role(_, name) => Some(meant(name)),
            _ => None,
        });
        assert_eq!(names.collect::<Vec<_>>(), ["crate", "criterion", "core::fmt"]);
        assert!(inlines(":zz:`x`").is_err());
    }
}
