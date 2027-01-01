//! C++'s draft from its source (spec 072 FR2): where each paragraph, rule, declaration and element of a function is marked as what it is.

use anyhow::{Context as _, Result, bail, ensure};

use crate::tex::{self, Body, Command, Environment, Node};
use crate::text::{Beside, Block, Clause, Look, Piece, Rule, Symbol, Table, Text, What, push, trimmed};

/// The files of the draft in their order, without the covers and the indexes.
pub const FILES: [&str; 35] = [
    "intro",
    "lex",
    "basic",
    "expressions",
    "statements",
    "declarations",
    "modules",
    "classes",
    "overloading",
    "templates",
    "exceptions",
    "preprocessor",
    "lib-intro",
    "support",
    "concepts",
    "diagnostics",
    "memory",
    "meta",
    "utilities",
    "strings",
    "containers",
    "iterators",
    "ranges",
    "algorithms",
    "numerics",
    "time",
    "locales",
    "iostreams",
    "regex",
    "threads",
    "grammar",
    "limits",
    "compatibility",
    "future",
    "uax31",
];

/// Commands that stand for a sign or for words.
const WORDS: [(&str, &str); 95] = [
    ("Cpp", "C++"),
    ("CppIII", "C++ 2003"),
    ("CppXI", "C++ 2011"),
    ("CppXIV", "C++ 2014"),
    ("CppXVII", "C++ 2017"),
    ("CppXX", "C++ 2020"),
    ("cppver", "202302L"),
    ("textbackslash", "\\"),
    ("backslash", "\\"),
    ("caret", "^"),
    ("atsign", "@"),
    ("textasciitilde", "~"),
    ("textunderscore", "_"),
    ("unun", "__"),
    ("textregistered", "®"),
    ("copyright", "©"),
    ("textmu", "µ"),
    ("S", "§"),
    ("bitand", "bitand"),
    ("bitor", "bitor"),
    ("xor", "xor"),
    ("rightshift", "rshift"),
    ("dotsc", "…"),
    ("dotsb", "⋯"),
    ("cdots", "⋯"),
    ("ldots", "…"),
    ("vdots", "⋮"),
    ("leq", "≤"),
    ("le", "≤"),
    ("geq", "≥"),
    ("ge", "≥"),
    ("neq", "≠"),
    ("equiv", "≡"),
    ("sim", "∼"),
    ("approx", "≈"),
    ("cdot", "⋅"),
    ("times", "×"),
    ("pm", "±"),
    ("land", "∧"),
    ("wedge", "∧"),
    ("lor", "∨"),
    ("vee", "∨"),
    ("lnot", "¬"),
    ("in", "∈"),
    ("cup", "∪"),
    ("cap", "∩"),
    ("setminus", "∖"),
    ("forall", "∀"),
    ("exists", "∃"),
    ("partial", "∂"),
    ("nabla", "∇"),
    ("to", "→"),
    ("rightarrow", "→"),
    ("mapsto", "↦"),
    ("infty", "∞"),
    ("sum", "∑"),
    ("int", "∫"),
    ("rfloor", "⌋"),
    ("lfloor", "⌊"),
    ("rceil", "⌉"),
    ("lceil", "⌈"),
    ("ell", "ℓ"),
    ("prime", "′"),
    ("nu", "ν"),
    ("pi", "π"),
    ("Pi", "Π"),
    ("rho", "ρ"),
    ("mu", "μ"),
    ("theta", "θ"),
    ("phi", "φ"),
    ("Gamma", "Γ"),
    ("gamma", "γ"),
    ("alpha", "α"),
    ("beta", "β"),
    ("sigma", "σ"),
    ("lambda", "λ"),
    ("zeta", "ζ"),
    ("delta", "δ"),
    ("log", " log "),
    ("bmod", " mod "),
    ("min", " min "),
    ("max", " max "),
    ("sin", " sin "),
    ("cos", " cos "),
    ("exp", " exp "),
    ("ln", " ln "),
    ("lim", " lim "),
    ("quad", " "),
    ("qquad", " "),
    ("space", " "),
    ("newline", " "),
    ("ntbs", "ntbs"),
    ("ntmbs", "ntmbs"),
    ("firstlibchapter", ""),
    ("lastlibchapter", ""),
];

/// Commands that say only how the page is laid out, or what goes into an index.
const NOTHING: &[&str] = &[
    "brk",
    "raggedright",
    "obeyspaces",
    "clearpage",
    "newpage",
    "par",
    "relax",
    "noindent",
    "nobreak",
    "displaystyle",
    "normalfont",
    "itshape",
    "left",
    "right",
    "bigr",
    "bigl",
    "big",
    "Big",
    "bigg",
    "mathrel",
    "small",
    "makeatletter",
    "makeatother",
    "hsize",
    "baselineskip",
    "parskip",
    "kill",
    "hfill",
    "linebreak",
    "pagebreak",
    "nolinebreak",
    "itcorr",
    "phantom",
    "hphantom",
    "vspace",
    "hspace",
    "enlargethispage",
    "microtypesetup",
    "emergencystretch",
    "index",
    "indextext",
    "indexlibraryglobal",
    "indexlibraryctor",
    "indexlibrarydtor",
    "indexlibraryzombie",
    "indexlibrary",
    "indexdefn",
    "indexheader",
    "indexunordmem",
    "indexordmem",
    "indexcont",
    "indexhdr",
    "indexconcept",
    "indexgram",
    "indexgrammar",
    "indeximpldef",
    "indexlibrarymember",
    "indexlibrarymemberexpos",
    "indexlibrarymemberx",
    "indexlibrarymisc",
    "addxref",
    "topline",
    "bottomline",
    "hline",
    "rowsep",
    "capsep",
    "cline",
    "BnfNontermshape",
    "columnbreak",
    "endhead",
    "endfirsthead",
    "continuedcaption",
];

/// Commands whose one argument has the letters of a typewriter.
const CODE: &[&str] =
    &["tcode", "keyword", "libconcept", "terminal", "deflibconcept", "cname", "texttt", "mathtt", "verb"];
/// The same in italics: what is only shown for exposition.
const EXPOSITION: &[&str] = &[
    "exposid",
    "exposidnc",
    "exposconcept",
    "exposconceptnc",
    "defexposconcept",
    "defexposconceptnc",
    "ecname",
    "UNSP",
    "UNSPnc",
];
const ITALIC: &[&str] = &[
    "term",
    "defn",
    "textit",
    "emph",
    "placeholder",
    "placeholdernc",
    "cvqual",
    "doccite",
    "newoldconcept",
    "defnnewoldconcept",
    "regrammarterm",
    "EXPO",
    "Fundescx",
    "numconst",
];
const RULE: &[&str] =
    &["grammarterm", "grammartermnc", "fmtgrammarterm", "locgrammarterm", "fakegrammarterm", "gterm"];
/// Commands that change nothing that says anything.
const PLAIN: &[&str] = &[
    "textnormal",
    "text",
    "mathsf",
    "mathrm",
    "mathit",
    "mathbin",
    "mathscr",
    "mathop",
    "ensuremath",
    "textrm",
    "textsf",
    "textbf",
    "textsc",
    "textup",
    "mbox",
    "logop",
    "uname",
    "libglobal",
    "descr",
    "rlap",
    "operatorname",
    "rb",
    "url",
    "lhdr",
    "rhdr",
    "chdr",
    "ohdr",
    "hdstyle",
    "rowhdr",
    "caption",
];

/// The environments that are tables, with the heads that they have by themselves. `#4` is their fourth argument.
const TABLES: [(&str, &[&str]); 32] = [
    ("floattable", &[]),
    ("LongTable", &[]),
    ("multicolfloattable", &[]),
    ("concepttable", &[]),
    ("simpletypetable", &[]),
    ("oldconcepttable", &[]),
    ("libreqtab2", &[]),
    ("libreqtab2a", &[]),
    ("libreqtab3", &[]),
    ("libreqtab3a", &[]),
    ("libreqtab3b", &[]),
    ("libreqtab3e", &[]),
    ("libreqtab3f", &[]),
    ("libreqtab4a", &[]),
    ("libreqtab4b", &[]),
    ("libreqtab4c", &[]),
    ("libreqtab4d", &[]),
    ("libreqtab5", &[]),
    ("libsumtab", &["Subclause", "", "Header"]),
    ("libtab2", &["#4", "#5"]),
    ("longlibtab2", &["#4", "#5"]),
    ("tokentable", &["#3", "#4", "#3", "#4", "#3", "#4"]),
    ("lib2dtab2", &["", "", "#3", "#4"]),
    ("LibEffTab", &["Element", "#3"]),
    ("longLibEffTab", &["Element", "#3"]),
    ("libefftab", &["Element", "Effect(s) if set"]),
    ("longlibefftab", &["Element", "Effect(s) if set"]),
    ("libefftabmean", &["Element", "Meaning"]),
    ("libefftabvalue", &["Element", "Value"]),
    ("longlibefftabvalue", &["Element", "Value"]),
    ("liberrtab", &["Value", "Error condition"]),
    ("longliberrtab", &["Value", "Error condition"]),
];

/// A list that is open.
#[derive(Clone, Copy, Debug, PartialEq)]
enum List {
    /// One with dashes: how many of these are around it.
    Dashes(usize),
    /// One with numbers of its own: the number of its item.
    Numbers(u32),
    /// One whose items have names.
    Names(u32),
}

/// Something that the text says is implementation-defined, where its index has an entry for it.
#[derive(Clone, Debug, PartialEq)]
pub struct Defined {
    /// The place of its clause, its paragraph and its items.
    pub clause: usize,
    pub paragraph: u32,
    pub item: Vec<u32>,
    /// The words of the entry.
    pub entry: Vec<Piece>,
}

#[derive(Clone, Debug, Default)]
pub struct Draft {
    pub text: Text,
    pub defined: Vec<Defined>,
}

#[derive(Default)]
struct Builder {
    draft: Draft,
    file: String,
    /// The numbers of the clauses, by their depth.
    numbers: [u32; 6],
    is_annex: bool,
    depth: usize,
    paragraph: u32,
    /// The items of the lists with dashes in this paragraph, by their depth.
    dashes: [u32; 4],
    lists: Vec<List>,
    notes: u32,
    examples: u32,
    footnotes: u32,
    beside: Vec<Beside>,
    element: Option<String>,
    of: Option<usize>,
    line: Vec<Piece>,
    /// Where the line begins that is open.
    at: usize,
    /// The blocks of footnotes that wait until the line with their mark is done.
    late: Vec<Block>,
    /// The parts of the summary of the grammar: the label and the title of each, and its rules.
    summary: Vec<(String, Vec<Piece>, Vec<Vec<Rule>>)>,
}

/// The draft from the directory of its sources.
pub fn read(directory: &std::path::Path) -> Result<Draft> {
    let text_of = |file: &str| {
        let path = directory.join(format!("{file}.tex"));
        std::fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))
    };
    let files: Vec<String> = FILES.iter().map(|file| text_of(file)).collect::<Result<_>>()?;
    let macros = text_of("macros")?;
    let defined: Vec<&str> =
        std::iter::once(macros.as_str()).chain(files.iter().map(String::as_str)).collect();
    let language = tex::Language::new(&defined)?;
    let mut builder = Builder::default();
    for (file, text) in FILES.iter().zip(&files) {
        let nodes = language.parse(text).with_context(|| format!("in {file}.tex"))?;
        builder.file = file.to_string();
        builder.walk(&nodes, Look::PLAIN).with_context(|| format!("in {file}.tex, line {}", builder.at))?;
        builder.flush();
    }
    builder.draft.text.clauses.iter_mut().for_each(fronts);
    Ok(builder.draft)
}

fn words_of(nodes: &[Node]) -> Result<Vec<Piece>> {
    let mut builder = Builder::default();
    builder.draft.text.clauses.push(Clause::default());
    builder.walk(nodes, Look::PLAIN)?;
    builder.flush();
    let mut line = Vec::new();
    for block in builder.draft.text.clauses.pop().unwrap_or_default().blocks {
        if !line.is_empty() {
            push(&mut line, "\n", Look::PLAIN);
        }
        if !block.item.is_empty() {
            push(&mut line, "— ", Look::PLAIN);
        }
        match block.what {
            What::Words(own)
            | What::Code(own)
            | What::Formula(own)
            | What::Declaration(own)
            | What::Forms(own) => {
                line.extend(own);
            }
            other => bail!("something else than words where there are only words: {other:?}"),
        }
    }
    Ok(line)
}

/// The letters of an argument that is a name.
fn name_of(nodes: &[Node]) -> Result<String> {
    let mut out = String::new();
    for node in nodes {
        match node {
            Node::Text(text) => out += text,
            Node::Space => out.push(' '),
            Node::Group(inner) => out += &name_of(inner)?,
            // Where a word may be cut.
            Node::Command(own) if matches!(own.name.as_str(), "-" | "brk") => {}
            Node::Command(own) if own.name == "firstlibchapter" => out += "support",
            Node::Command(own) if own.name == "lastlibchapter" => out += "thread",
            other => bail!("a name with something else in it: {other:?}"),
        }
    }
    Ok(out.trim().to_string())
}

impl Builder {
    fn clause(&mut self) -> Result<&mut Clause> {
        self.draft.text.clauses.last_mut().context("something in front of the first clause")
    }

    /// Put a block behind the others.
    fn add(&mut self, what: What, at: usize) -> Result<usize> {
        let block = Block {
            paragraph: self.paragraph,
            extra: 0,
            begins: false,
            item: self.item(),
            mark: match self.lists.last() {
                Some(List::Dashes(_)) => "—",
                Some(List::Numbers(_)) => ".",
                _ => "",
            },
            beside: self.beside.last().copied(),
            front: String::new(),
            element: self.element.clone(),
            of: self.of,
            what,
            shown: vec![],
            at,
        };
        if matches!(self.beside.last(), Some(Beside::Footnote(_))) {
            self.late.push(block);
            return Ok(0);
        }
        let clause = self.clause()?;
        clause.blocks.push(block);
        Ok(clause.blocks.len() - 1)
    }

    /// The places in the lists that are open.
    fn item(&self) -> Vec<u32> {
        let of = |list: &List| match list {
            List::Dashes(depth) => self.dashes[*depth],
            List::Numbers(number) | List::Names(number) => *number,
        };
        self.lists.iter().map(of).collect()
    }

    /// End the line that is open.
    fn flush(&mut self) {
        let line = trimmed(std::mem::take(&mut self.line));
        let at = self.at;
        if !line.is_empty() && self.add(What::Words(line), at).is_err() {
            // What stands in front of the first clause of a file are only commands for the page.
        }
        if !matches!(self.beside.last(), Some(Beside::Footnote(_))) && !self.late.is_empty() {
            let late = std::mem::take(&mut self.late);
            if let Ok(clause) = self.clause() {
                clause.blocks.extend(late);
            }
        }
    }

    fn begin_clause(&mut self, depth: usize, label: String, title: &[Node], at: usize) -> Result<()> {
        self.flush();
        ensure!(self.beside.is_empty() && self.lists.is_empty(), "a clause in a list or in a note");
        ensure!(depth < 6, "a clause at the depth {depth}");
        self.numbers[depth] += 1;
        self.numbers[depth + 1..].fill(0);
        let letter = |number: u32| char::from(b'A' + u8::try_from(number - 1).unwrap_or(25)).to_string();
        let first = if self.is_annex { letter(self.numbers[0]) } else { self.numbers[0].to_string() };
        let rest = self.numbers[1..=depth].iter().map(|number| format!(".{number}"));
        let number = first + &rest.collect::<String>();
        (self.depth, self.paragraph) = (depth, 0);
        (self.notes, self.examples, self.dashes) = (0, 0, [0; 4]);
        (self.element, self.of) = (None, None);
        let title = words_of(title)?;
        let (file, is_annex) = (self.file.clone(), self.is_annex);
        let is_informative = is_annex && depth > 0 && self.clause().is_ok_and(|above| above.is_informative);
        self.draft.text.clauses.push(Clause {
            label,
            number,
            depth,
            title,
            is_informative,
            file,
            at,
            ..Clause::default()
        });
        Ok(())
    }

    fn begin_paragraph(&mut self) {
        self.flush();
        self.paragraph += 1;
        self.dashes = [0; 4];
        self.element = None;
    }

    fn put(&mut self, words: &str, look: Look, at: usize) {
        if self.line.is_empty() {
            self.at = at;
        }
        push(&mut self.line, words, look);
    }

    fn walk(&mut self, nodes: &[Node], look: Look) -> Result<()> {
        for node in nodes {
            match node {
                Node::Text(text) => {
                    let text =
                        if look.is_code { text.replace('~', " ") } else { typed(text, look.is_formula) };
                    self.put(&text, look, self.at);
                }
                Node::Space => self.put(" ", look, self.at),
                Node::Break if look.is_code => self.put("\n", look, self.at),
                Node::Break => self.flush(),
                Node::Tab => self.put(" ", look, self.at),
                Node::Group(inner) => self.walk(inner, look)?,
                Node::Math { is_apart, body } => {
                    let own = Look { is_formula: true, ..look };
                    if !is_apart {
                        self.walk(body, own)?;
                        continue;
                    }
                    self.flush();
                    self.walk(body, own)?;
                    self.formula()?;
                }
                Node::Script { is_above, body } => {
                    self.walk(body, Look { script: if *is_above { 1 } else { -1 }, ..look })?;
                }
                Node::Command(command) => {
                    self.command(command, look)
                        .with_context(|| format!("line {}: `\\{}`", command.line, command.name))?;
                }
                Node::Environment(environment) => {
                    let Environment { name, line, .. } = environment;
                    self.environment(environment, look)
                        .with_context(|| format!("`{name}` in line {line}"))?;
                }
            }
        }
        Ok(())
    }

    /// Make a formula of the line that is open.
    fn formula(&mut self) -> Result<()> {
        let line = trimmed(std::mem::take(&mut self.line));
        let at = self.at;
        if !line.is_empty() {
            self.add(What::Formula(line), at)?;
        }
        Ok(())
    }

    fn command(&mut self, command: &Command, look: Look) -> Result<()> {
        let Command { name, options, arguments, line } = command;
        let name = name.as_str();
        let at = *line;
        let first = arguments.first().map(Vec::as_slice).unwrap_or_default();
        let second = arguments.get(1).map(Vec::as_slice).unwrap_or_default();
        if !self.line.is_empty() {
            // The line has its place already.
        } else {
            self.at = at;
        }
        let of = |names: &[&str]| names.contains(&name);
        if of(NOTHING) {
            return Ok(());
        }
        if let Some((_, words)) = WORDS.iter().find(|(own, _)| *own == name) {
            self.put(words, look, at);
            return Ok(());
        }
        let changed = if of(CODE) {
            Some(Look { is_code: true, is_formula: false, ..look })
        } else if of(EXPOSITION) {
            Some(Look { is_code: true, is_italic: true, is_formula: false, ..look })
        } else if of(ITALIC) {
            Some(Look { is_italic: true, is_formula: false, ..look })
        } else if of(RULE) {
            Some(Look { is_rule: true, is_formula: false, ..look })
        } else if of(PLAIN) {
            Some(look)
        } else {
            None
        };
        if let Some(own) = changed {
            return self.walk(first, own);
        }
        let italic = Look { is_italic: true, ..look };
        let code = Look { is_code: true, is_formula: false, ..look };
        match name {
            "&" | "%" | "#" | "{" | "}" | "_" | "$" => self.put(name, look, at),
            "~" => self.put("~", look, at),
            " " => self.put(" ", look, at),
            "," | ";" | ":" | ">" | "=" => self.put(" ", look, at),
            "-" | "!" | "/" | "@" => {}
            "'" | "\"" => bail!("an accent"),
            "\\" | "br" if look.is_code => self.put("\n", look, at),
            "\\" | "br" => self.put(" ", look, at),
            // An element of a function's description: `Effects`.
            "Fundesc" => {
                let element = name_of(first)?;
                if self.lists.is_empty() && self.beside.is_empty() {
                    self.flush();
                    self.element = Some(element.clone());
                }
                self.at = at;
                self.put(&format!("{element}: "), Look { is_italic: true, ..Look::PLAIN }, at);
            }
            // The head of a part of an entry about what has changed.
            "diffdef" | "diffhead" => {
                self.flush();
                self.at = at;
                self.put(&format!("{}: ", name_of(first)?), Look { is_bold: true, ..Look::PLAIN }, at);
            }
            "pnum" => self.begin_paragraph(),
            "nodiffref" => self.begin_paragraph(),
            "label" => {
                if let Some(clause) = self.draft.text.clauses.last().map(|clause| clause.label.clone()) {
                    self.draft.text.anchors.insert(name_of(first)?, clause);
                }
            }
            "rSec" => {
                let depth = name_of(&options[0])?.parse()?;
                let label = name_of(options.get(1).context("a clause without a label")?)?;
                self.begin_clause(depth, label, first, at)?;
            }
            "infannex" | "normannex" => {
                self.flush();
                if !self.is_annex {
                    self.is_annex = true;
                    self.numbers = [0; 6];
                }
                self.begin_clause(0, name_of(first)?, second, at)?;
                self.clause()?.is_informative = name == "infannex";
            }
            "definition" => {
                let depth = self.depth;
                let is_next = self.clause()?.is_term;
                self.begin_clause(if is_next { depth } else { depth + 1 }, name_of(second)?, first, at)?;
                self.clause()?.is_term = true;
                // The depth of what comes next counts from the clause with the terms.
            }
            "item" => {
                self.flush();
                let depth = self.lists.last_mut().context("an item outside of a list")?;
                match depth {
                    List::Dashes(depth) => {
                        let depth = *depth;
                        self.dashes[depth] += 1;
                        self.dashes[depth + 1..].fill(0);
                    }
                    List::Numbers(number) | List::Names(number) => *number += 1,
                }
                self.at = at;
                if let Some(name) = options.first() {
                    self.walk(name, Look { is_bold: true, ..look })?;
                    self.put(" ", look, at);
                }
            }
            "stage" => {
                self.flush();
                if let Some(List::Names(number)) = self.lists.last_mut() {
                    *number += 1;
                }
                self.at = at;
                self.put("Stage ", Look { is_bold: true, ..look }, at);
                self.walk(first, Look { is_bold: true, ..look })?;
                self.put(": ", Look { is_bold: true, ..look }, at);
            }
            "opt" => {
                self.walk(first, look)?;
                self.put(
                    "opt",
                    Look { is_italic: true, is_code: false, is_rule: false, script: -1, ..look },
                    at,
                );
            }
            "cv" => self.put("cv", italic, at),
            "expos" => self.put("exposition only", italic, at),
            "seebelow" | "seebelownc" => self.put("see below", Look { is_italic: true, ..code }, at),
            "unspec" | "unspecnc" => self.put("unspecified", Look { is_italic: true, ..code }, at),
            "impdef" | "impdefnc" => self.put("implementation-defined", italic, at),
            "impldef" | "impldefplain" => {
                self.put("implementation-defined", look, at);
                self.defined(first)?;
            }
            "impdefx" => {
                self.put("implementation-defined", italic, at);
                self.defined(first)?;
            }
            "impldefrootname" => self.put("implementation-defined", look, at),
            "commentellip" => self.put("/* ... */", code, at),
            "libheader" | "libheaderdef" | "libnoheader" => {
                self.put("<", code, at);
                self.walk(first, code)?;
                self.put(">", code, at);
            }
            "libheaderref" | "libdeprheaderref" => {
                let header = name_of(first)?;
                self.put(&format!("<{header}>"), code, at);
                let front = if name == "libheaderref" { "" } else { "depr." };
                self.references(&format!("{front}{header}.syn"), look, at);
            }
            "libheaderrefx" => {
                self.put(&format!("<{}>", name_of(first)?), code, at);
                self.references(&name_of(second)?, look, at);
            }
            "libmember" | "libconceptx" => self.walk(first, if name == "libmember" { look } else { code })?,
            "exposconceptx" => self.walk(first, Look { is_italic: true, ..code })?,
            "defnx" => self.walk(first, italic)?,
            "defnadj" | "defnadjx" => {
                self.walk(first, italic)?;
                self.put(" ", look, at);
                self.walk(second, italic)?;
            }
            "oldconcept" | "defnoldconcept" | "oldconceptname" => {
                self.put("Cpp17", italic, at);
                self.walk(first, italic)?;
            }
            "xname" | "defnxname" | "defnlibxname" => {
                self.put("__", code, at);
                self.walk(first, code)?;
            }
            "mname" => {
                self.put("__", code, at);
                self.walk(first, code)?;
                self.put("__", code, at);
            }
            "ucode" => self.put(&format!("U+{}", name_of(first)?), look, at),
            "unicode" => {
                self.put(&format!("U+{} ", name_of(first)?), look, at);
                self.walk(second, look)?;
            }
            "UAX" => self.put(&format!("UAX #{}", name_of(first)?), look, at),
            "defncontext" => {
                self.put("⟨", look, at);
                self.walk(first, look)?;
                self.put("⟩", look, at);
            }
            "ref" => {
                self.line.push(Piece::Clause(name_of(first)?));
            }
            "iref" => self.references(&name_of(first)?, look, at),
            "tref" => self.line.push(Piece::Table(name_of(first)?)),
            "fref" => self.line.push(Piece::Figure(name_of(first)?)),
            "diffref" => {
                self.begin_paragraph();
                self.at = at;
                let labels = name_of(first)?;
                let labels: Vec<&str> = labels.split(',').map(str::trim).collect();
                let bold = Look { is_bold: true, ..Look::PLAIN };
                self.put(
                    if labels.len() > 1 { "Affected subclauses: " } else { "Affected subclause: " },
                    bold,
                    at,
                );
                for (i, label) in labels.iter().enumerate() {
                    let between = match (i, labels.len()) {
                        (0, _) => "",
                        (1, 2) => " and ",
                        (i, n) if i + 1 == n => ", and ",
                        _ => ", ",
                    };
                    push(&mut self.line, between, Look::PLAIN);
                    self.line.push(Piece::Clause(label.to_string()));
                }
            }
            "range" | "crange" | "brange" | "orange" => {
                let (front, back) = match name {
                    "range" => ("[", ")"),
                    "crange" => ("[", "]"),
                    "brange" => ("(", "]"),
                    _ => ("(", ")"),
                };
                self.put(front, look, at);
                self.walk(first, code)?;
                self.put(", ", look, at);
                self.walk(second, code)?;
                self.put(back, look, at);
            }
            "countedrange" => {
                self.walk(first, code)?;
                self.put(" + [", look, at);
                self.put("0", code, at);
                self.put(", ", look, at);
                self.walk(second, code)?;
                self.put(")", look, at);
            }
            "bigoh" => {
                self.put("O(", look, at);
                self.walk(first, Look { is_formula: true, ..look })?;
                self.put(")", look, at);
            }
            "state" => {
                self.walk(first, code)?;
                self.walk(second, Look { is_formula: true, script: -1, ..look })?;
            }
            "leftshift" => {
                self.put("lshift", look, at);
                self.walk(first, Look { script: -1, ..look })?;
            }
            "frac" => {
                self.put("(", look, at);
                self.walk(first, look)?;
                self.put(")/(", look, at);
                self.walk(second, look)?;
                self.put(")", look, at);
            }
            "binom" => {
                self.put("binomial(", look, at);
                self.walk(first, look)?;
                self.put(", ", look, at);
                self.walk(second, look)?;
                self.put(")", look, at);
            }
            "sqrt" => {
                self.put("√(", look, at);
                self.walk(first, look)?;
                self.put(")", look, at);
            }
            "bar" => {
                self.walk(first, look)?;
                self.put("\u{304}", look, at);
            }
            "comment" => {
                let plain = Look { is_italic: true, is_code: false, ..look };
                self.walk(first, plain)?;
            }
            "multicolumn" => self.walk(arguments.get(2).map(Vec::as_slice).unwrap_or_default(), look)?,
            "lhdrx" | "rhdrx" | "chdrx" | "ohdrx" => self.walk(second, look)?,
            "gramSec" => {
                let label = name_of(options.first().context("a part of the grammar without a label")?)?;
                self.summary.push((label, words_of(first)?, vec![]));
            }
            "FlushAndPrintGrammar" => {
                self.flush();
                for (label, title, rules) in std::mem::take(&mut self.summary) {
                    self.begin_clause(1, label, &[], at)?;
                    self.clause()?.title = title;
                    for own in rules {
                        self.add(What::Grammar(own), at)?;
                    }
                }
            }
            _ => bail!("nobody has said what `\\{name}` is"),
        }
        Ok(())
    }

    fn defined(&mut self, entry: &[Node]) -> Result<()> {
        let clause = self.draft.text.clauses.len().saturating_sub(1);
        let own = Defined { clause, paragraph: self.paragraph, item: self.item(), entry: words_of(entry)? };
        self.draft.defined.push(own);
        Ok(())
    }

    /// ` (6.8, 6.9)`, by the labels.
    fn references(&mut self, labels: &str, look: Look, at: usize) {
        let look = Look { is_code: false, ..look };
        self.put(" (", look, at);
        for (i, label) in labels.split(',').enumerate() {
            if i > 0 {
                self.put(", ", look, at);
            }
            self.line.push(Piece::Clause(label.trim().to_string()));
        }
        self.put(")", look, at);
    }

    fn environment(&mut self, environment: &Environment, look: Look) -> Result<()> {
        let Environment { name, arguments, body, line, .. } = environment;
        let name = name.as_str();
        let at = *line;
        if let Some((_, heads)) = TABLES.iter().find(|(own, _)| *own == name) {
            return self.table(environment, heads);
        }
        if let Body::Code(nodes) = body {
            self.flush();
            let mut inner = Builder::default();
            inner.draft.text.clauses.push(Clause::default());
            inner.walk_code(nodes)?;
            self.draft.defined.extend(inner.draft.defined.into_iter().map(|own| Defined {
                clause: self.draft.text.clauses.len() - 1,
                paragraph: self.paragraph,
                ..own
            }));
            let mut code = Vec::new();
            if name == "codeblocktu" {
                let title = words_of(&arguments[0])?;
                self.add(What::Words([title, vec![Piece::Words(":".into(), Look::PLAIN)]].concat()), at)?;
            }
            code.extend(inner.line);
            let code = without_empty_lines(code);
            let what = if name == "itemdecl" { What::Declaration(code) } else { What::Code(code) };
            self.of = if name == "itemdecl" { None } else { self.of };
            let own = self.add(what, at)?;
            if name == "itemdecl" {
                self.of = Some(own);
            }
            return Ok(());
        }
        let Body::Nodes(nodes) = body else { return Ok(()) };
        match name {
            "itemize" | "enumerate" | "description" => {
                self.flush();
                let depth = self.lists.iter().filter(|list| matches!(list, List::Dashes(_))).count();
                self.lists.push(match name {
                    "itemize" => List::Dashes(depth),
                    "enumerate" => List::Numbers(0),
                    _ => List::Names(0),
                });
                self.walk(nodes, look)?;
                self.flush();
                self.lists.pop();
            }
            "note" | "tailnote" | "defnote" | "example" | "tailexample" => {
                self.flush();
                let is_note = name.ends_with("note");
                let number = if is_note { &mut self.notes } else { &mut self.examples };
                *number += 1;
                let own = if is_note { Beside::Note(*number) } else { Beside::Example(*number) };
                self.beside.push(own);
                let before = self.element.take();
                self.walk(nodes, look)?;
                self.flush();
                self.element = before;
                self.beside.pop();
            }
            "footnote" => {
                self.footnotes += 1;
                let number = self.footnotes;
                // No space stands in front of its mark.
                self.line = trimmed_end(std::mem::take(&mut self.line));
                self.line.push(Piece::Footnote(number));
                let (line, before) = (std::mem::take(&mut self.line), self.at);
                self.beside.push(Beside::Footnote(number));
                let lists = std::mem::take(&mut self.lists);
                self.walk(nodes, Look::PLAIN)?;
                self.flush();
                self.lists = lists;
                self.beside.pop();
                (self.line, self.at) = (line, before);
            }
            "itemdescr" => {
                self.flush();
                self.walk(nodes, look)?;
                self.flush();
                (self.of, self.element) = (None, None);
            }
            "bnf" | "simplebnf" | "ncbnf" | "ncsimplebnf" | "ncrebnf" => {
                self.flush();
                let rules = rules_of(nodes)?;
                if rules.is_empty() {
                    let lines = forms_of(nodes)?;
                    self.add(What::Forms(lines), at)?;
                } else {
                    if matches!(name, "bnf" | "simplebnf")
                        && let Some((_, _, all)) = self.summary.last_mut()
                    {
                        all.push(rules.clone());
                    }
                    self.add(What::Grammar(rules), at)?;
                }
            }
            "importgraphic" => {
                self.flush();
                let label = name_of(&arguments[1])?;
                let number = self.draft.text.figures.len() + 1;
                self.draft.text.figures.insert(label.clone(), number.to_string());
                self.add(What::Figure(label), at)?;
            }
            "eqnarray*" => {
                self.flush();
                self.walk(nodes, Look { is_formula: true, ..look })?;
                self.formula()?;
            }
            "tabbing" => {
                self.flush();
                self.walk(nodes, look)?;
                self.formula()?;
            }
            "minipage" | "indented" | "center" | "flushright" | "array" | "tabular" => {
                self.walk(nodes, look)?
            }
            _ => bail!("nobody has said what the environment `{name}` is"),
        }
        Ok(())
    }

    /// Code: what stands in it letter for letter, and the LaTeX in it.
    fn walk_code(&mut self, nodes: &[Node]) -> Result<()> {
        for node in nodes {
            match node {
                Node::Text(text) => push(&mut self.line, text, Look::CODE),
                Node::Group(inner) => self.walk(inner, Look::CODE)?,
                Node::Command(command) => self.command(command, Look::CODE)?,
                other => bail!("code with {other:?}"),
            }
        }
        Ok(())
    }

    fn table(&mut self, environment: &Environment, heads: &[&str]) -> Result<()> {
        let Environment { name, arguments, body, line, .. } = environment;
        let Body::Nodes(nodes) = body else { bail!("a table of code") };
        self.flush();
        let (title, label) = if name == "oldconcepttable" {
            let mut title = vec![Piece::Words("Cpp17".into(), Look { is_italic: true, ..Look::PLAIN })];
            title.extend(words_of(&arguments[0])?);
            push(&mut title, " requirements", Look::PLAIN);
            title.extend(words_of(&arguments[1])?);
            (title, name_of(&arguments[2])?)
        } else {
            (words_of(&arguments[0])?, name_of(&arguments[1])?)
        };
        let mut table = Table { label: label.clone(), title, ..Table::default() };
        if !heads.is_empty() {
            let head = |head: &&str| match head.strip_prefix('#') {
                Some(number) => words_of(&arguments[number.parse::<usize>()? - 1]),
                None => words_of(&[Node::Text(head.to_string())]),
            };
            table.heads.push(heads.iter().map(head).collect::<Result<_>>()?);
        }
        // What a long table repeats on each page stands between these two.
        let is = |node: &Node, name: &str| matches!(node, Node::Command(own) if own.name == name);
        let mut nodes: Vec<&Node> = nodes.iter().collect();
        if let (Some(from), Some(to)) = (
            nodes.iter().position(|node| is(node, "endfirsthead")),
            nodes.iter().position(|node| is(node, "endhead")),
        ) {
            nodes.drain(from..=to);
        }
        let mut row: Vec<Vec<Piece>> = Vec::new();
        let mut cell: Vec<Node> = Vec::new();
        let mut is_over = !heads.is_empty();
        for node in nodes {
            // All rows up to here are heads.
            if is(node, "capsep") && !is_over {
                is_over = true;
                table.heads.append(&mut table.rows);
                continue;
            }
            let is_end = is(node, "\\") || is(node, "columnbreak");
            if matches!(node, Node::Tab) || is_end {
                let count = span(&cell)?;
                row.push(words_of(&std::mem::take(&mut cell))?);
                row.extend(vec![vec![]; count - 1]);
            } else {
                cell.push(node.clone());
            }
            if is_end {
                let own = std::mem::take(&mut row);
                if own.iter().any(|cell| !cell.is_empty()) {
                    table.rows.push(own);
                }
            }
        }
        let last = words_of(&cell)?;
        if !last.is_empty() || !row.is_empty() {
            row.push(last);
            table.rows.push(row);
        }
        let number = self.draft.text.tables.len() + 1;
        self.draft.text.tables.insert(label, number.to_string());
        self.add(What::Table(table), *line)?;
        Ok(())
    }
}

/// How many columns a cell is as wide as.
fn span(cell: &[Node]) -> Result<usize> {
    for node in cell {
        if let Node::Command(Command { name, arguments, .. }) = node
            && ["multicolumn", "lhdrx", "rhdrx", "chdrx", "ohdrx"].contains(&name.as_str())
        {
            return Ok(name_of(&arguments[0])?.parse()?);
        }
    }
    Ok(1)
}

fn trimmed_end(mut line: Vec<Piece>) -> Vec<Piece> {
    if let Some(Piece::Words(words, _)) = line.last_mut() {
        words.truncate(words.trim_end().len());
        if words.is_empty() {
            line.pop();
        }
    }
    line
}

/// Code without the empty lines at its beginning and its end.
fn without_empty_lines(mut code: Vec<Piece>) -> Vec<Piece> {
    if let Some(Piece::Words(words, _)) = code.first_mut() {
        *words = words.trim_start_matches('\n').to_string();
    }
    if let Some(Piece::Words(words, _)) = code.last_mut() {
        words.truncate(words.trim_end().len());
    }
    code
}

/// Letters as LaTeX sets them: its quotation marks and dashes.
fn typed(text: &str, is_formula: bool) -> String {
    let text = text.replace('~', " ");
    if is_formula {
        return text.replace('-', "−").replace('\'', "′").replace('*', "∗");
    }
    let marks = [("``", "“"), ("''", "”"), ("---", "—"), ("--", "–"), ("`", "‘"), ("'", "’")];
    marks.iter().fold(text, |text, (from, to)| text.replace(from, to))
}

/// The commands that begin a rule, in the languages that the text defines: C++'s own, that of `format` and of regular expressions.
const BEGINS: [&str; 4] = ["nontermdef", "fmtnontermdef", "locnontermdef", "renontermdef"];

/// The rules of a part of the grammar; none where it only shows a form.
fn rules_of(nodes: &[Node]) -> Result<Vec<Rule>> {
    let mut rules: Vec<Rule> = Vec::new();
    let mut way: Vec<Symbol> = Vec::new();
    let mut is_more = false;
    let mut is_head = false;
    let end = |rules: &mut Vec<Rule>, way: &mut Vec<Symbol>, is_more: &mut bool| -> Result<()> {
        if way.is_empty() {
            return Ok(());
        }
        let rule = rules.last_mut().context("a way in front of its rule")?;
        let own = std::mem::take(way);
        match rule.ways.last_mut().filter(|_| *is_more) {
            Some(last) => last.extend(own),
            None => rule.ways.push(own),
        }
        *is_more = false;
        Ok(())
    };
    for node in nodes {
        match node {
            Node::Command(command) if BEGINS.contains(&command.name.as_str()) => {
                end(&mut rules, &mut way, &mut is_more)?;
                rules.push(Rule {
                    name: name_of(&command.arguments[0])?,
                    is_one_of: false,
                    place: String::new(),
                    ways: vec![],
                });
                is_head = true;
            }
            _ if rules.is_empty() => {
                let is_nothing = matches!(node, Node::Space | Node::Break)
                    || matches!(node, Node::Command(own) if NOTHING.contains(&own.name.as_str()));
                if !is_nothing {
                    return Ok(vec![]);
                }
            }
            Node::Command(command) if command.name == "br" => {
                end(&mut rules, &mut way, &mut is_more)?;
                is_head = false;
            }
            Node::Command(command) if command.name == "bnfindent" => is_more = true,
            _ => {
                let own = symbols_of(node)?;
                if is_head && own == [Symbol::Words("one of".into())] {
                    rules.last_mut().context("`one of` in front of a rule")?.is_one_of = true;
                } else {
                    way.extend(own);
                }
            }
        }
    }
    end(&mut rules, &mut way, &mut is_more)?;
    for rule in rules.iter_mut().filter(|rule| rule.is_one_of) {
        let each = |symbol: &Symbol| match symbol {
            Symbol::Terminal(all) => {
                all.split_whitespace().map(|one| vec![Symbol::Terminal(one.to_string())]).collect::<Vec<_>>()
            }
            other => vec![vec![other.clone()]],
        };
        rule.ways = rule.ways.iter().flatten().flat_map(each).collect();
    }
    // Words that stand next to each other are one.
    for way in rules.iter_mut().flat_map(|rule| &mut rule.ways) {
        let mut own: Vec<Symbol> = Vec::new();
        for symbol in way.drain(..) {
            match (own.last_mut(), &symbol) {
                (Some(Symbol::Words(words)), Symbol::Words(next)) => *words += &format!(" {next}"),
                _ => own.push(symbol),
            }
        }
        *way = own;
    }
    Ok(rules)
}

/// The signs that a part of a rule is.
fn symbols_of(node: &Node) -> Result<Vec<Symbol>> {
    Ok(match node {
        Node::Space | Node::Break => vec![],
        Node::Text(text) => vec![Symbol::Rule(text.clone())],
        Node::Group(inner) => inner.iter().map(symbols_of).collect::<Result<Vec<_>>>()?.concat(),
        Node::Command(command) => {
            let Command { name, arguments, .. } = command;
            let words = || -> Result<String> {
                let line = words_of(arguments.first().map(Vec::as_slice).unwrap_or_default())?;
                Ok(crate::text::plain(&line, &crate::text::by_label)
                    .split_whitespace()
                    .collect::<Vec<_>>()
                    .join(" "))
            };
            match name.as_str() {
                "terminal" | "keyword" | "tcode" => {
                    // As code, in which two dashes are two.
                    let line = words_of(std::slice::from_ref(node))?;
                    let words = crate::text::plain(&line, &crate::text::by_label);
                    vec![Symbol::Terminal(words.split_whitespace().collect::<Vec<_>>().join(" "))]
                }
                "opt" => {
                    let inner = arguments[0].iter().map(symbols_of).collect::<Result<Vec<_>>>()?.concat();
                    let [one] = &inner[..] else { bail!("{} signs that are optional together", inner.len()) };
                    vec![Symbol::Optional(Box::new(one.clone()))]
                }
                "textnormal" | "descr" | "textrm" | "placeholder" => vec![Symbol::Words(words()?)],
                "grammarterm" | "fmtgrammarterm" | "locgrammarterm" | "gterm" | "regrammarterm" => {
                    vec![Symbol::Rule(words()?)]
                }
                "quad" | " " | "," => vec![],
                name if NOTHING.contains(&name) => vec![],
                name => bail!("`\\{name}` in a rule"),
            }
        }
        other => bail!("something else in a rule: {other:?}"),
    })
}

/// What is written in the form of a rule and is none.
fn forms_of(nodes: &[Node]) -> Result<Vec<Piece>> {
    let mut builder = Builder::default();
    builder.draft.text.clauses.push(Clause::default());
    let look = Look { is_rule: true, ..Look::PLAIN };
    let mut line = Vec::new();
    for part in nodes.split(|node| matches!(node, Node::Command(own) if own.name == "br")) {
        let part: Vec<Node> = part
            .iter()
            .filter(|node| !matches!(node, Node::Command(own) if own.name == "bnfindent"))
            .cloned()
            .collect();
        builder.walk(&part, look)?;
        let own = trimmed(std::mem::take(&mut builder.line));
        if !line.is_empty() && !own.is_empty() {
            push(&mut line, "\n", Look::PLAIN);
        }
        line.extend(own);
    }
    Ok(line)
}

/// What the pages of an edition show in front of the words of each block for what it is: a dash or a number of an item, and the number of a note where its clause has several.
fn fronts(clause: &mut Clause) {
    let count = |is: fn(&Beside) -> bool| {
        let mut all: Vec<Beside> = clause.blocks.iter().filter_map(|block| block.beside).filter(is).collect();
        all.dedup();
        all.len()
    };
    let notes = count(|own| matches!(own, Beside::Note(_)));
    let examples = count(|own| matches!(own, Beside::Example(_)));
    let mut beside: Option<Beside> = None;
    let mut item: Vec<u32> = Vec::new();
    for block in &mut clause.blocks {
        if matches!(block.beside, Some(Beside::Footnote(_))) {
            continue;
        }
        // A note between two parts of an item begins none.
        let begins = block.item != item && block.item.len() >= item.len() || block.item > item;
        if let Some(number) = block.item.last().filter(|_| begins) {
            block.front += &match block.mark {
                "." => format!("{number}. "),
                "" => String::new(),
                mark => format!("{mark} "),
            };
        }
        item = block.item.clone();
        if block.beside != beside {
            block.front += &match block.beside {
                Some(Beside::Note(n)) if clause.is_term => format!("note {n} to entry: "),
                Some(Beside::Note(n)) if notes > 1 => format!("note {n} "),
                Some(Beside::Note(_)) => "note ".to_string(),
                Some(Beside::Example(n)) if examples > 1 => format!("example {n} "),
                Some(Beside::Example(_)) => "example ".to_string(),
                _ => String::new(),
            };
        }
        beside = block.beside;
    }
}
