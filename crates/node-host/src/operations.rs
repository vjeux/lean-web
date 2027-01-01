//! What V8 does for Node's C++, as algorithms that are written by hand in the notation (spec 021 FR26).
//!
//! A file `spec-data/node-source/<version>/….notation` is a list of clauses, whose ids are the places that say what the functions do, and under each its operations:
//!
//! ```text
//! clause deps/v8/include/v8-object.h
//!
//!   operation v8::Object::Get(v8::Local<v8::Context>, uint32_t)(object, context, index)
//!     return v8::caught(Get(object, ! ToString(#toNumber(index))))
//! ```
//!
//! A name is that of C++. Where C++ has several functions of one name, the types of the parameters are a part of it, and the aliases follow in
//! parentheses of their own. The first alias of a function of an object is that object. `host operation` is one that the host does, `fill` gives the
//! steps of one that ECMA-262 leaves to its host, and `function` is what a function of a program does. `untranscribed` in the place of steps says that
//! what the function does is not written yet. A line that begins with `#` is for the reader.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use anyhow::{Context, Result, bail, ensure};
use notation::aliases;
use notation::alternatives::Alternatives;
use notation::code::{Code, atom, name};
use notation::file;
use notation::grammar;
use notation::lean::Writer;
use notation::term::{Line, Term};

/// The words in front of an algorithm, and what it is then.
const KINDS: &[(&str, Kind)] = &[
    ("host operation ", Kind::Host),
    ("operation ", Kind::Operation),
    ("fill ", Kind::Fill),
    ("function ", Kind::Function),
];

/// The productions whose parameters a goal symbol of a step needs.
const PRODUCTIONS: &[&str] = &[
    "FunctionBody[Yield, Await] : [empty]",
    "FormalParameters[Yield, Await] : [empty]",
    "BindingIdentifier[Yield, Await] : [empty]",
];

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Kind {
    Operation,
    /// The host does it.
    Host,
    /// One that ECMA-262 asks its host about.
    Fill,
    /// What a function of a program does.
    Function,
}

/// What an algorithm does.
#[derive(Clone)]
pub enum Does {
    Steps(Vec<Line>),
    /// The host does it.
    Host,
    Untranscribed,
}

#[derive(Clone)]
pub struct Algorithm {
    pub id: String,
    /// The place that says what it does.
    pub clause: String,
    pub kind: Kind,
    pub params: Vec<Term>,
    /// Whether it gives a Completion Record.
    pub completes: bool,
    pub does: Does,
    /// The file and the line that it is in.
    pub at: String,
}

/// The algorithms of the files of a directory.
pub fn read(directory: &Path) -> Result<Vec<Algorithm>> {
    let mut files: Vec<_> = std::fs::read_dir(directory)
        .with_context(|| format!("reading {}", directory.display()))?
        .map(|entry| Ok(entry?.path()))
        .collect::<Result<_>>()?;
    files.retain(|path| path.extension().is_some_and(|e| e == "notation"));
    files.sort();
    let mut all: Vec<Algorithm> = Vec::new();
    let mut names = BTreeSet::new();
    let mut wrong = Vec::new();
    for path in files {
        let text = std::fs::read_to_string(&path)?;
        let file = path.file_name().unwrap_or_default().to_string_lossy().into_owned();
        for algorithm in of_file(&text, &file)? {
            match algorithm {
                Ok(a) if !names.insert(a.id.clone()) => {
                    wrong.push(format!("{}: `{}` is written twice", a.at, a.id))
                }
                Ok(a) => all.push(a),
                Err(e) => wrong.push(format!("{e:#}")),
            }
        }
    }
    ensure!(wrong.is_empty(), "what is written by hand:\n{}", wrong.join("\n"));
    Ok(all)
}

/// The algorithms of a text, for tests.
#[cfg(test)]
pub fn of_text(text: &str) -> Result<Vec<Algorithm>> {
    of_file(text, "test")?.into_iter().collect()
}

fn of_file(text: &str, file: &str) -> Result<Vec<Result<Algorithm>>> {
    let lines: Vec<&str> = text.lines().collect();
    let mut out = Vec::new();
    let mut clause = None;
    let mut i = 0;
    while i < lines.len() {
        let (line, at) = (lines[i], format!("{file}:{}", i + 1));
        i += 1;
        if line.trim().is_empty() || line.starts_with('#') {
            continue;
        }
        if let Some(id) = line.strip_prefix("clause ") {
            clause = Some(id.trim().to_string());
            continue;
        }
        let Some(header) = line.strip_prefix("  ").filter(|l| !l.starts_with(' ')) else {
            bail!("{at}: no item: `{line}`")
        };
        let clause = clause.clone().with_context(|| format!("{at}: an operation in no clause"))?;
        let first = i;
        while i < lines.len() && (lines[i].trim().is_empty() || lines[i].starts_with("    ")) {
            i += 1;
        }
        // A blank line between two operations belongs to neither.
        let body = &lines[first..i];
        let end = body.iter().rposition(|l| !l.trim().is_empty()).map_or(0, |n| n + 1);
        let algorithm = one(header, &body[..end], first + 1).with_context(|| format!("{at}: `{header}`"));
        out.push(algorithm.map(|a| Algorithm { clause, at, ..a }));
    }
    Ok(out)
}

fn one(header: &str, body: &[&str], first: usize) -> Result<Algorithm> {
    let found = KINDS.iter().find_map(|(word, kind)| Some((*kind, header.strip_prefix(word)?)));
    let (kind, rest) = found.context("no operation")?;
    let is_host = kind == Kind::Host;
    let (id, rest) = split_name(rest)?;
    let read = file::header(&format!("operation X{rest}"))?;
    let does = match body {
        [] if is_host => Does::Host,
        [only] if only.trim() == "untranscribed" => Does::Untranscribed,
        [] => bail!("no steps"),
        body => {
            let mut lines = file::steps(body, first, 4)?;
            for line in &mut lines {
                spelled_out(line)?;
            }
            Does::Steps(lines)
        }
    };
    let mut does = does;
    if let Does::Steps(lines) = &mut does {
        aliases::resolve(&read.params, lines)?;
    }
    ensure!(!is_host || matches!(does, Does::Host), "steps of what the host does");
    Ok(Algorithm {
        id,
        clause: String::new(),
        kind,
        params: read.params,
        completes: read.returns.is_some() || kind == Kind::Function,
        does,
        at: String::new(),
    })
}

/// Puts the characters into the Strings of a step that `\\u000A`, `\\"` and `\\\\` in them stand for.
fn spelled_out(line: &mut Line) -> Result<()> {
    fn term(t: &mut Term) -> Result<()> {
        match t {
            Term::Node("string", parts) => {
                for part in parts {
                    if let Term::Word(text) = part
                        && text.contains('\\')
                    {
                        *text = characters(text)?;
                    }
                }
                Ok(())
            }
            Term::Node(_, parts) | Term::List(parts) => parts.iter_mut().try_for_each(term),
            _ => Ok(()),
        }
    }
    term(&mut line.step)?;
    line.body.iter_mut().try_for_each(spelled_out)
}

fn characters(text: &str) -> Result<String> {
    let mut out = String::new();
    let mut rest = text;
    while let Some(at) = rest.find('\\') {
        out.push_str(&rest[..at]);
        rest = &rest[at + 1..];
        let c = rest.chars().next().context("a `\\` at the end of a String")?;
        rest = &rest[c.len_utf8()..];
        match c {
            '"' | '\\' => out.push(c),
            'u' => {
                let digits = rest.get(..4).context("a `\\u` without four digits")?;
                out.push(
                    char::from_u32(u32::from_str_radix(digits, 16)?).context("half of a surrogate pair")?,
                );
                rest = &rest[4..];
            }
            _ => bail!("`\\{c}` in a String"),
        }
    }
    Ok(out + rest)
}

/// The name of an operation, with the types in it, and the rest: its parameters.
fn split_name(text: &str) -> Result<(String, &str)> {
    // The last group in parentheses that nothing but a type follows has the aliases.
    let mut depth = 0usize;
    let mut groups = Vec::new();
    let mut open = 0;
    for (i, c) in text.char_indices() {
        match c {
            '(' => {
                if depth == 0 {
                    open = i;
                }
                depth += 1;
            }
            ')' => {
                depth = depth.checked_sub(1).context("a `)` too many")?;
                if depth == 0 {
                    groups.push((open, i));
                }
            }
            ':' if depth == 0 && text[i..].starts_with(": ") => break,
            _ => {}
        }
    }
    // `operator()` has parentheses in its name.
    let (open, _) = *groups.last().context("no parameters")?;
    Ok((text[..open].trim_end().to_string(), &text[open..]))
}

/// What writes the steps as Lean.
pub fn writer<'a>() -> Result<Writer<'a>> {
    Ok(Writer {
        shorthands: BTreeMap::new(),
        alternatives: Alternatives::new(&grammar::productions(PRODUCTIONS)?)?,
        errors: BTreeMap::new(),
        types: &[],
        on_symbols: BTreeSet::new(),
        web: false,
        within: Default::default(),
        scopes: Default::default(),
    })
}

/// The name of a function without the types of its parameters.
pub fn without_types(id: &str) -> &str {
    let mut depth = 0;
    for (i, c) in id.char_indices() {
        match c {
            '<' => depth += 1,
            '>' => depth -= 1,
            '(' if depth == 0 && i > 0 && !id[..i].ends_with("operator") => return &id[..i],
            _ => {}
        }
    }
    id
}

impl Algorithm {
    /// Whether nobody has written its steps.
    pub fn is_missing(&self) -> bool {
        matches!(self.does, Does::Untranscribed)
    }

    /// Its definition.
    pub fn lean(&self, writer: &Writer) -> Result<Code> {
        let body = match &self.does {
            Does::Steps(lines) => {
                let code =
                    writer.body_of(&self.id, lines).with_context(|| format!("{}: `{}`", self.at, self.id))?;
                direct(code)
            }
            Does::Host => atom(".hostDefined"),
            Does::Untranscribed => atom(".untranscribed"),
        };
        let mut fields = vec![("id", name(&self.id)), ("clause", name(&self.clause))];
        if self.kind == Kind::Function {
            fields.push(("kind", atom(".builtinFunction")));
        }
        if !self.params.is_empty() {
            let params = self.params.iter().map(|p| writer.param(p)).collect::<Result<_>>()?;
            fields.push(("params", Code::List(params)));
        }
        if self.completes {
            fields.push(("completion", atom("true")));
        }
        fields.push(("body", body));
        Ok(Code::Fields(fields))
    }
}

/// The steps with `algorithm "f(int)".(x)` as the call that it is, since such a name can't be written as that of an operation.
fn direct(code: Code) -> Code {
    match code {
        Code::Apply(head, args) => {
            let mut args: Vec<Code> = args.into_iter().map(direct).collect();
            if head == ".apply"
                && let Some(Code::Apply(lit, of)) = args.first()
                && lit == ".lit"
                && let Some(Code::Apply(algorithm, id)) = of.first()
                && algorithm == ".algorithm"
            {
                let id = id[0].clone();
                args[0] = id;
                return Code::Apply(".call".to_string(), args);
            }
            Code::Apply(head, args)
        }
        Code::List(items) => Code::List(items.into_iter().map(direct).collect()),
        Code::Fields(fields) => Code::Fields(fields.into_iter().map(|(n, c)| (n, direct(c))).collect()),
        Code::Atom(text) => Code::Atom(text),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 021 FR26: an algorithm of V8 has the name of its function in C++, with the types of its parameters where several have that name, and the place that says what it does.
    #[test]
    fn algorithms_are_read() {
        let text = "\
# A remark.
clause v8-value.h

  operation v8::Value::IsNull(value)
    if value is null then return true
    return false

  host operation cxx::load(place, i, kind)

  fill HostCallJobCallback(callback, value, arguments): normal(language value) | throw
    return ? Call(callback, value, arguments)

clause api.cc

  operation v8::Object::Get(v8::Local<v8::Context>, uint32_t)(object, context, index)
    untranscribed
";
        let all = of_text(text).unwrap();
        let ids: Vec<(&str, &str)> = all.iter().map(|a| (a.id.as_str(), a.clause.as_str())).collect();
        assert_eq!(
            ids,
            [
                ("v8::Value::IsNull", "v8-value.h"),
                ("cxx::load", "v8-value.h"),
                ("HostCallJobCallback", "v8-value.h"),
                ("v8::Object::Get(v8::Local<v8::Context>, uint32_t)", "api.cc")
            ]
        );
        assert_eq!(all.iter().map(|a| a.params.len()).collect::<Vec<_>>(), [1, 3, 3, 3]);
        assert!(matches!(all[1].does, Does::Host) && all[3].is_missing() && all[2].completes);
        assert!(all[0].kind == Kind::Operation && all[2].kind == Kind::Fill);
        assert_eq!(without_types(&all[3].id), "v8::Object::Get");
        assert_eq!(
            without_types("std::function<void (int)>::operator()(int)"),
            "std::function<void (int)>::operator()"
        );
        // Each has its place in an error.
        let wrong = |text: &str| format!("{:#}", of_text(text).map(|all| all.len()).unwrap_err());
        assert!(wrong("  operation a(b)\n    return b\n").starts_with("test:1: an operation in no clause"));
        assert!(wrong("clause c\n  operation a(b)\n").starts_with("test:2: `operation a(b)`: no steps"));
        assert!(
            wrong("clause c\n  host operation a(b)\n    return b\n").contains("steps of what the host does")
        );
    }

    /// spec 021 FR26: a String of a step is written with the characters that its text stands for.
    #[test]
    fn characters_of_a_string_are_spelled_out() {
        assert_eq!(characters("a\\u000Ab\\\\\\\"").unwrap(), "a\nb\\\"");
        assert!(characters("\\x").is_err() && characters("\\u12").is_err() && characters("\\uD800").is_err());
    }
}
