//! The checks of `notation gen --check` and the list of `notation gen --coverage`.

use anyhow::Result;
use notation::library::in_parallel;

use crate::draft::draft;
use crate::edition::{Part, Transcribed, parts};
use crate::file::{self, Item, Kind};
use crate::layout::MARK;
use crate::names::Names;
use crate::phrase::Phrasebook;
use crate::spec::{Clause, Spec};
use crate::term;

/// What is wrong with a transcription (spec 010 FR3), where nothing is:
///
/// - what it prints is the standard's text, byte for byte;
/// - what the notation says is what it says when it is written and read again;
/// - the phrasebook reads the standard's text in one way only, and that is the transcription.
pub fn check(book: &Phrasebook, names: &Names, spec: &Spec, transcribed: &[Transcribed]) -> Vec<String> {
    let parts = parts(spec);
    let of_part = |part: &Transcribed| {
        let mut wrong = Vec::new();
        if let Err(e) = part.check_notation() {
            wrong.push(format!("{}: {e:#}", part.id));
        }
        let Some(source) = parts.iter().find(|p| p.id == part.id) else {
            wrong.push(format!("{}: the standard has no such part", part.id));
            return wrong;
        };
        if let Err(e) =
            compare(book, spec, source, part).and_then(|()| read_again(book, names, spec, source, part))
        {
            wrong.push(format!("{}: {e:#}", part.id));
        }
        wrong
    };
    // No part needs another one, and what is wrong comes out in their order.
    in_parallel(transcribed, of_part).into_iter().flatten().collect()
}

/// Fail unless reading the standard's text gives the transcription. The same words can stand for two
/// constructs, “_n_ - _k_ occurrences of _c_” for one; printing alone does not see that.
fn read_again(
    book: &Phrasebook,
    names: &Names,
    spec: &Spec,
    source: &Part,
    part: &Transcribed,
) -> Result<()> {
    let draft = draft(book, names, source.text(spec));
    let (committed, read) = (file::show(&part.clauses), file::show(&draft.clauses));
    for (committed, read) in committed.lines().zip(read.lines()) {
        anyhow::ensure!(
            committed == read,
            "the text reads differently\n  committed: {committed}\n  read:      {read}"
        );
    }
    anyhow::ensure!(committed.len() == read.len(), "the text reads differently: one is longer");
    anyhow::ensure!(part.words == draft.words, "the words file is not what the text has");
    Ok(())
}

fn compare(book: &Phrasebook, spec: &Spec, source: &Part, part: &Transcribed) -> Result<()> {
    let printed = part.print(book)?;
    let text = source.text(spec);
    for (i, (number, line)) in text.iter().enumerate() {
        match printed.get(i) {
            Some(shown) if shown == line => {}
            shown => {
                let shown = shown.map_or("nothing", String::as_str);
                anyhow::bail!(
                    "spec.html line {number} is not what is printed\n  standard: {line}\n  printed:  {shown}"
                )
            }
        }
    }
    anyhow::ensure!(
        printed.len() == text.len(),
        "more is printed than the standard has: {}",
        printed[text.len()]
    );
    Ok(())
}

/// Whether a clause is transcribed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Status {
    /// Everything it defines is in the notation.
    Transcribed,
    /// It defines nothing: only text for the reader.
    Text,
    /// Some or all of what it defines is missing.
    Missing(usize),
}

/// What a clause's own lines still define as text: algorithms, grammars, tables, headers and early
/// errors, outside notes and examples.
pub fn untranscribed(lines: &[String]) -> usize {
    let mut count = 0;
    let mut note = false;
    let mut table = false;
    let mut condition = false;
    // Whether the header of the clause's operation is counted.
    let mut header = false;
    for line in lines {
        let tag = line.trim_start();
        if tag.starts_with("<emu-note") {
            note = !line.contains("</emu-note>");
            continue;
        }
        if line.contains("</emu-note>") {
            note = false;
            continue;
        }
        if note {
            continue;
        }
        // A mark on the steps names the Lean that does what they say (§29.5): then they are no gap, and neither is the header above them. Only the first steps behind
        // a header are its own.
        let is_steps = tag.starts_with("<emu-alg") && !tag.contains(" example");
        let is_marked = is_steps && tag.contains(MARK);
        count -= usize::from(is_marked && header);
        header &= !is_steps;
        let is_header = tag.starts_with("<emu-clause") && tag.contains(" type=\"");
        header |= is_header;
        let defines = (is_steps && !is_marked)
            || (tag.starts_with("<emu-grammar type=\"definition\"") && !tag.contains(" example"))
            || is_header;
        // The body of a hole is a line of its own, right after the tag.
        count += usize::from(defines);
        if tag.starts_with("<emu-alg") {
            condition = defines;
        }
        // The steps of a condition of an early error are lines of the error: `{{more}}`.
        let is_condition = condition && tag.starts_with("{{more}}");
        condition &= !is_condition;
        if tag.starts_with("{{steps}}")
            || tag.starts_with("{{grammar")
            || tag.starts_with("{{use}}")
            || is_condition
        {
            count = count.saturating_sub(1);
        }
        // `Set.prototype.keys ( )` can be a property that has a function of another clause for its value. A header can say how its lines
        // stand, `{{header open}}`.
        if ["{{header}}", "{{header ", "{{rules}}", "{{property}}"].iter().any(|said| tag.contains(said)) {
            count = count.saturating_sub(1);
            header = false;
        }
        // An early error that a mark says something about is no gap.
        count += usize::from(
            tag.contains("Syntax Error")
                && !tag.starts_with("<p>")
                && !tag.starts_with("<h1>")
                && !tag.contains(MARK),
        );
        // The table with the cases of an algorithm has no hole for itself, only for what is in it.
        if tag.starts_with("<emu-table") {
            table = !["{{table}}", "{{members ", "{{abstract}}", "{{internal}}", MARK]
                .iter()
                .any(|said| tag.contains(said));
            count += usize::from(table);
        }
        // The caption can stand on a line of its own.
        let is_caption = tag.starts_with("<emu-caption>") && tag.contains("{{members ");
        if table && (tag.starts_with("{{key}}") || is_caption) {
            table = false;
            count -= 1;
        }
        if tag.starts_with("{{cell steps}}") {
            count -= 1;
        }
    }
    count
}

/// Every clause of the standard, whether it is transcribed.
pub fn coverage<'a>(spec: &'a Spec, transcribed: &[Transcribed]) -> Vec<(&'a Clause, Status)> {
    let mut out = Vec::new();
    // The clause's own lines, from the layout when there is one.
    let mut own: std::collections::BTreeMap<String, Vec<String>> = std::collections::BTreeMap::new();
    let mut holes: std::collections::BTreeSet<String> = std::collections::BTreeSet::new();
    let mut collect = |lines: &mut dyn Iterator<Item = String>, layout: bool| {
        let mut open: Vec<String> = Vec::new();
        for line in lines {
            let tag = line.trim_start().to_string();
            if tag.starts_with("<emu-clause") || tag.starts_with("<emu-annex") {
                let id = crate::spec::attribute(&tag, "id").unwrap_or_default().to_string();
                own.insert(id.clone(), vec![]);
                open.push(id);
            }
            if let Some(id) = open.last() {
                if layout && line.contains("{{") && !line.contains("{{clause ") {
                    holes.insert(id.clone());
                }
                own.entry(id.clone()).or_default().push(line);
            }
            if matches!(tag.as_str(), "</emu-clause>" | "</emu-annex>") {
                open.pop();
            }
        }
    };
    collect(&mut spec.lines.iter().cloned(), false);
    for part in transcribed {
        collect(&mut part.layout.lines().map(str::to_string), true);
    }
    let items = |id: &str| {
        let clauses = transcribed.iter().flat_map(|part| &part.clauses);
        clauses.filter(|clause| clause.id == id).flat_map(|clause| clause.items.clone()).collect::<Vec<_>>()
    };
    for clause in spec.all() {
        let lines = own.get(&clause.id).map_or(&[][..], Vec::as_slice);
        // A function that the text only has sentences for, none of which is read.
        let prose = lines.iter().all(|line| !line.trim_start().starts_with("<emu-alg"))
            && items(&clause.id).iter().any(|item| {
                let Item::Algorithm(header, steps) = item else { return false };
                header.kind == Kind::Function && term::untranscribed(steps)
            });
        let left = untranscribed(lines) + usize::from(prose);
        out.push((
            clause,
            match left {
                0 if holes.contains(&clause.id) => Status::Transcribed,
                0 => Status::Text,
                n => Status::Missing(n),
            },
        ));
    }
    out
}

/// The clauses with something that is not transcribed yet, one per line with how much:
/// `sec-tobigint 1`. A section that the text itself calls non-normative lacks nothing.
pub fn missing(spec: &Spec, transcribed: &[Transcribed]) -> Vec<(String, usize)> {
    let informative = crate::clauses::informative(spec);
    let of = |(clause, status): (&Clause, Status)| match status {
        Status::Missing(n) if !informative.contains(&clause.id) => Some((clause.id.clone(), n)),
        _ => None,
    };
    coverage(spec, transcribed).into_iter().filter_map(of).collect()
}

/// The clauses of which less is transcribed `now` than `before`.
pub fn lost<'a>(before: &[(String, usize)], now: &'a [(String, usize)]) -> Vec<&'a str> {
    let was = |id: &str| before.iter().find(|(known, _)| known == id).map_or(0, |(_, n)| *n);
    now.iter().filter(|(id, n)| *n > was(id)).map(|(id, _)| id.as_str()).collect()
}

#[cfg(test)]
mod tests {

    use super::*;
    use crate::draft::Draft;
    use crate::program::{Files, Target, generate};

    /// A standard with one clause, and the words of the few constructs it uses.
    const SPEC: &str = "\
<emu-clause id=\"sec-a\">
  <h1>A</h1>
  <emu-clause id=\"sec-pad\" type=\"abstract operation\">
    <h1>Pad ( _x_: a String, _n_: an integer ): a String</h1>
    <dl class=\"header\">
    </dl>
    <emu-alg>
      1. Assert: The caller has checked _n_.
      1. If _n_ is 0, return _x_.
      1. Let _k_ be _n_ - 1.
      1. Return the string-concatenation of _x_ and _n_ - _k_ occurrences of *\" \"* (see <emu-xref href=\"#sec-a\"></emu-xref>).
    </emu-alg>
    <emu-note>
      <p>A note.</p>
    </emu-note>
  </emu-clause>
</emu-clause>
";

    const BOOK: &str = "\
[claims]
The caller has checked _n_

[tables]
table-the-typedarray-constructors: 1 2 3 4
table-binary-unicode-properties: 1 2
table-white-space-code-points: 1 3

[asides]
\" (see {x}).\"

[typenames]
String | a String | Strings
integer | an integer | integers

[param]
@param(required, $x, $t)
  _$x_: $t

[argument]
@param(required, $x, @tany())
  _$x_

[atom]
@var($x)
  _$x_
@math($n)
  $n:number
@string($s)
  *\"$s\"*

[sum]
$a - $b
  $a:sum - $b:product

[single]
#stringConcat($xs...)
  the string-concatenation of $xs{,and}
#replicate($x, $n)
  $n:sum occurrences of $x

[test]
$x is $y
  $x is $y
  $x equals $y {equals}

[step]
let $x = $e
  let _$x_ be $e
return $e
  return $e

[line]
@claim($t)
  Assert: $t:rest. {unread}
if $c then $s
  If $c, $s.
$s
  $s:Step.
";

    struct Standard {
        book: Phrasebook,
        names: Names,
        spec: Spec,
        parts: Vec<Transcribed>,
    }

    /// The standard, transcribed by reading it.
    fn standard(book: &str) -> Standard {
        standard_of(book, SPEC)
    }

    fn standard_of(book: &str, spec: &str) -> Standard {
        read_standard(book, Spec::parse(spec).expect("the standard has clauses"))
    }

    fn read_standard(book: &str, spec: Spec) -> Standard {
        let book = Phrasebook::parse(book).expect("the phrasebook reads");
        let names = Names::new(&spec, &book).expect("the headings have names");
        let parts = parts(&spec).iter().filter_map(|part| transcribe(&book, &names, &spec, part)).collect();
        Standard { book, names, spec, parts }
    }

    fn transcribe(book: &Phrasebook, names: &Names, spec: &Spec, part: &Part) -> Option<Transcribed> {
        let draft = draft(book, names, part.text(spec));
        let layout = draft.layout.join("\n") + "\n";
        let (id, top) = (part.id.clone(), part.top.clone());
        let found = Transcribed { id, top, clauses: draft.clauses, layout, words: draft.words };
        (!found.clauses.is_empty()).then_some(found)
    }

    fn wrong(standard: &Standard) -> Vec<String> {
        check(&standard.book, &standard.names, &standard.spec, &standard.parts)
    }

    /// spec 010 FR3, FR10: a heading that has the names of the parameters alone has its header in the phrasebook, also when it writes the name of the operation in another way, and is printed back as it is. Without
    /// such a line it is refused, and so is one for other parameters.
    #[test]
    fn a_heading_without_types_has_a_header() {
        let spec = |heading: &str| {
            format!(
                "<emu-clause id=\"sec-pad\" type=\"abstract operation\">\n  <h1>{heading}</h1>\n  <emu-alg>\n    1. Return _x_.\n  </emu-alg>\n</emu-clause>\n"
            )
        };
        let made = |lines: &str, heading: &str| {
            let standard = standard_of(&format!("{BOOK}\n[headers]\n{lines}"), &spec(heading));
            assert_eq!(wrong(&standard), Vec::<String>::new());
            file::show(&standard.parts[0].clauses)
        };
        let header = "operation Pad(x: String, n: integer): String\n";
        assert!(made(header, "Pad ( _x_, _n_ )").contains(header));
        assert!(made(&format!("PadIt | {header}"), "PadIt ( _x_, _n_ )").contains(header));
        let refused = |lines: &str, heading: &str| {
            let book = Phrasebook::parse(&format!("{BOOK}\n[headers]\n{lines}")).expect("it reads");
            let spec = Spec::parse(&spec(heading)).expect("it has a clause");
            let names = Names::new(&spec, &book).expect("the headings have names");
            let found = draft(&book, &names, parts(&spec)[0].text(&spec));
            !found.problems.is_empty()
        };
        assert!(
            refused("", "Pad ( _x_, _n_ )")
                && refused(header, "Pad ( _x_ )")
                && refused(header, "PadIt ( _x_, _n_ )")
        );
    }

    /// spec 010 FR3, FR10: a table of abstract methods can have their names and no types, and the phrasebook has the header of each. A method that it doesn't have is refused. The heading of an
    /// operation can stand between two lines with tags, and its kind can be written out.
    #[test]
    fn methods_without_types_have_headers() {
        let row = |cell: &str| {
            format!(
                "      <tr>\n        <td>\n          {cell}\n        </td>\n        <td>\n        </td>\n      </tr>\n"
            )
        };
        let table = |rows: &str| {
            format!(
                "<emu-clause id=\"sec-hats\">\n  <h1>Hats</h1>\n  <emu-table id=\"table-hats\" caption=\"Abstract Methods of Hat Records\">\n    <table>\n      <tr>\n        <th>\n          Method\n        </th>\n        \
                 <th>\n          Purpose\n        </th>\n      </tr>\n{rows}    </table>\n  </emu-table>\n</emu-clause>\n"
            )
        };
        let lines = "[headers]\nLift() | method Lift(): String\nTip( _n_ [ , _to_ ] ) | method Tip(n: integer, optional to: String): String\n";
        let book = format!("{BOOK}\n{lines}");
        let standard = standard_of(&book, &table(&(row("Lift()") + &row("Tip( _n_ [ , _to_ ] )"))));
        assert_eq!(wrong(&standard), Vec::<String>::new());
        let shown = file::show(&standard.parts[0].clauses);
        assert!(
            shown.contains(
                "abstract Hat Record\n    Lift(): String\n    Tip(n: integer, optional to: String): String\n"
            ),
            "{shown}"
        );
        let problems = |spec: &str| {
            let book = Phrasebook::parse(&book).expect("it reads");
            let spec = Spec::parse(spec).expect("it has a clause");
            let names = Names::new(&spec, &book).expect("the headings have names");
            let found = draft(&book, &names, parts(&spec)[0].text(&spec));
            found.problems.iter().map(|problem| problem.message.clone()).collect::<Vec<_>>()
        };
        assert!(problems(&table(&row("Doff()")))[0].contains("`Doff()` is no header of a method"));
        // A heading on a line of its own.
        let apart = "<emu-clause id=\"sec-pad\" type=\"abstract operation\">\n  <h1>\n    Pad ( _x_: a String, _n_: an integer ): a String\n  </h1>\n  <emu-alg>\n    1. Return _x_.\n  </emu-alg>\n</emu-clause>\n";
        let standard = standard_of(BOOK, apart);
        assert_eq!(wrong(&standard), Vec::<String>::new());
        assert!(
            file::show(&standard.parts[0].clauses).contains("operation Pad(x: String, n: integer): String\n")
        );
    }

    /// spec 010 FR3: what is read from the standard prints back to it, and is written in the notation.
    #[test]
    fn a_clause_goes_around() {
        let standard = standard(BOOK);
        assert_eq!(wrong(&standard), Vec::<String>::new());
        let notation = "\
clause sec-pad

  operation Pad(x: String, n: integer): String
    assert \"The caller has checked _n_\"
    if n is 0 then return x
    let k = n - 1
    return #stringConcat(x, #replicate(\" \", n - k))
";
        assert_eq!(file::show(&standard.parts[0].clauses), notation);
    }

    /// A built-in function that has only sentences.
    const PROSE: &str = "\
<emu-clause id=\"sec-b\">
  <h1>B</h1>
  <emu-clause id=\"sec-pads\" type=\"built-in function\">
    <h1>pads ( _n_ )</h1>
    <p>This function gives _n_ back, but as an integer less.</p>
    <p>It takes one argument.</p>
  </emu-clause>
</emu-clause>
";

    /// spec 010 FR2, FR3: where the standard only has a sentence, the phrasebook says what steps it
    /// means, and the steps print back to the sentence.
    #[test]
    fn a_paragraph_can_be_the_steps() {
        let book = format!(
            "{BOOK}\n[prose]\nlet k = n - 1; return k\n  This function gives _n_ back, but as an integer less.\n"
        );
        let standard = standard_of(&book, PROSE);
        assert_eq!(wrong(&standard), Vec::<String>::new());
        let notation = "clause sec-pads\n\n  function pads(n)\n    let k = n - 1\n    return k\n";
        assert_eq!(file::show(&standard.parts[0].clauses), notation);
        assert_eq!(missing(&standard.spec, &standard.parts), vec![]);
    }

    /// spec 010 FR2, spec 004 FR17: a function with no sentence that is read is there all the same, and
    /// a call of it stops as unsupported; it is listed as missing.
    #[test]
    fn a_function_without_steps_is_there() {
        let standard = standard_of(BOOK, PROSE);
        assert_eq!(wrong(&standard), Vec::<String>::new());
        let notation = "clause sec-pads\n\n  function pads(n)\n    untranscribed\n";
        assert_eq!(file::show(&standard.parts[0].clauses), notation);
        assert_eq!(missing(&standard.spec, &standard.parts), vec![("sec-pads".to_string(), 1)]);
    }

    /// spec 010 FR2, FR3: a table goes around with the columns that steps look at, whether it is in the
    /// standard's text or in a file that it imports. A cell can be as high as two rows, and can be empty.
    #[test]
    fn a_table_goes_around() {
        let spec = "\
<emu-clause id=\"sec-c\">
  <h1>C</h1>
  <emu-import href=\"names.html\"></emu-import>
  <emu-table id=\"table-the-typedarray-constructors\">
    <table>
      <tr>
        <th>Name</th>
        <th>Element Type</th>
        <th>Size</th>
        <th>Conversion</th>
        <th>Description</th>
      </tr>
      <tr>
        <td>
          Int8Array<br>
          <dfn>%Int8Array%</dfn>
        </td>
        <td>
          ~int8~
        </td>
        <td>
          1
        </td>
        <td>
          ToInt8
        </td>
        <td>
          An integer
        </td>
      </tr>
      <tr>
        <td>
          Float64Array<br>
          <dfn>%Float64Array%</dfn>
        </td>
        <td>
          ~float64~
        </td>
        <td>
          8
        </td>
        <td>
        </td>
        <td>
          Not one
        </td>
      </tr>
    </table>
  </emu-table>
</emu-clause>
";
        let names = "\
<emu-table id=\"table-binary-unicode-properties\">
  <table>
    <tr>
      <th><emu-not-ref>Name</emu-not-ref></th>
      <th>Canonical name</th>
    </tr>
    <tr>
      <td>`Alphabetic`</td>
      <td rowspan=\"2\"><a href=\"https://example.org\">`Alphabetic`</a></td>
    </tr>
    <tr>
      <td>`Alpha`</td>
    </tr>
  </table>
</emu-table>
";
        let imported = |name: &str| {
            assert_eq!(name, "names.html");
            Ok(names.to_string())
        };
        let mut standard = read_standard(
            BOOK,
            Spec::cut(spec, &imported, crate::spec::Changes::None).expect("it has clauses"),
        );
        assert_eq!(wrong(&standard), Vec::<String>::new());
        let notation = "\
clause sec-c

  table table-binary-unicode-properties
    `Alphabetic` => `Alphabetic`
    `Alpha` => `Alphabetic`

  table table-the-typedarray-constructors (\"Name\", \"Element Type\", \"Size\", \"Conversion\")
    \"Int8Array\" => ~int8~ => 1 => algorithm \"ToInt8\"
    \"Float64Array\" => ~float64~ => 8 => ~empty~
";
        assert_eq!(file::show(&standard.parts[0].clauses), notation);
        let changed = notation.replace("`Alpha` => `Alphabetic`", "`Alpha` => `ASCII`");
        standard.parts[0].clauses = file::parse(&changed).expect("the notation still reads");
        assert_eq!(wrong(&standard).len(), 1);
    }

    /// spec 010 FR1, FR2, FR3: the steps for each type of a value can be in a table under the algorithm. They
    /// are in the notation as the cases of its last step, and every cell goes around.
    #[test]
    fn the_cases_of_a_step_can_be_in_a_table() {
        let spec = "\
<emu-clause id=\"sec-a\">
  <h1>A</h1>
  <emu-clause id=\"sec-less\" type=\"abstract operation\">
    <h1>Less ( _x_: a String ): an integer</h1>
    <dl class=\"header\">
    </dl>
    <emu-alg>
      1. Return the value for _x_ in <emu-xref href=\"#table-less\"></emu-xref>.
    </emu-alg>
    <emu-table id=\"table-less\">
      <table>
        <tr>
          <th>Type</th>
          <th>Result</th>
        </tr>
        <tr>
          <td>
            Undefined
          </td>
          <td>
            Return 0.
          </td>
        </tr>
        <tr>
          <td>
            String
          </td>
          <td>
            <emu-alg>
              1. If _x_ is *\"a\"*, return 1.
              1. Let _y_ be 3 - 1.
              1. Return _y_.
            </emu-alg>
          </td>
        </tr>
      </table>
    </emu-table>
  </emu-clause>
</emu-clause>
";
        let book = format!(
            "{BOOK}by type of $x in ~$t~\n  Return the value for $x in <emu-xref href=\"#$t\"></emu-xref>.\n"
        );
        let mut standard = standard_of(&book, spec);
        assert_eq!(wrong(&standard), Vec::<String>::new());
        assert_eq!(missing(&standard.spec, &standard.parts), vec![]);
        let notation = "\
clause sec-less

  operation Less(x: String): integer
    by type of x in ~table-less~
      case Undefined
        return 0
      case String
        if x is \"a\" then return 1
        let y = 3 - 1
        return y
";
        assert_eq!(file::show(&standard.parts[0].clauses), notation);
        let target = Target { namespace: "Test.Gen.One", title: "A test" };
        let parts: Vec<&Transcribed> = standard.parts.iter().collect();
        let files = generate(&target, &standard.book, &parts, &[]).expect("it generates");
        let lean = files.values().map(String::as_str).collect::<String>();
        let lean = lean.split_whitespace().collect::<Vec<_>>().join(" ");
        assert!(
            lean.contains(".if_ 0x0101 (.is (.var n%\"x\") (.lit .undefined)) [.return_ 0x010101"),
            "{lean}"
        );
        assert!(lean.contains(".if_ 0x0102 (.isA (.var n%\"x\") .string)"), "{lean}");
        // A row that says something else than the standard is found.
        let changed = notation.replace("let y = 3 - 1", "let y = 3 - 2");
        standard.parts[0].clauses = file::parse(&changed).expect("the notation still reads");
        assert_eq!(wrong(&standard).len(), 1);
    }

    /// spec 010 FR1, FR3: where the words need steps of their own, the phrasebook has an operation with
    /// them, and it is generated with the rest.
    #[test]
    fn the_phrasebook_can_have_operations() {
        let book = BOOK.replace(
            "[step]\n",
            "\
[operations]
clause sec-pad

  operation Repeated(x: String): String
    return #stringConcat(x, x)

[single]
Repeated($x)
  $x twice

[step]
",
        );
        let spec = SPEC.replace("If _n_ is 0, return _x_.", "If _n_ is 0, return _x_ twice.");
        let standard = standard_of(&book, &spec);
        assert_eq!(wrong(&standard), Vec::<String>::new());
        let target = Target { namespace: "Test.Gen.One", title: "A test" };
        let parts: Vec<&Transcribed> = standard.parts.iter().collect();
        let files = generate(&target, &standard.book, &parts, &[]).expect("it generates");
        assert!(files["Clauses/OwnOperations.lean"].contains("def «Repeated»"));
        let calls = |text: &String| text.contains(".call n%\"Repeated\" [.var n%\"x\"]");
        assert!(files.values().any(calls), "{:?}", files.keys());
    }

    /// spec 010 FR3: a step that says something else than the standard is found.
    #[test]
    fn check_fails_on_a_changed_step() {
        let mut standard = standard(BOOK);
        let changed = file::show(&standard.parts[0].clauses).replace("n is 0", "n is 1");
        standard.parts[0].clauses = file::parse(&changed).expect("the notation still reads");
        let wrong = wrong(&standard);
        assert_eq!(wrong.len(), 1, "{wrong:?}");
        assert!(wrong[0].contains("spec.html line 9 is not what is printed"), "{}", wrong[0]);
    }

    /// spec 010 FR3: a changed layout is found too.
    #[test]
    fn check_fails_on_a_changed_note() {
        let mut standard = standard(BOOK);
        standard.parts[0].layout = standard.parts[0].layout.replace("A note.", "Another note.");
        assert_eq!(wrong(&standard).len(), 1);
    }

    /// spec 010 FR3: `n - k occurrences of c` could be `n - (k occurrences of c)`. The precedence of
    /// the phrases decides, and a transcription that says the other thing is refused although it
    /// prints the same words.
    #[test]
    fn a_reading_the_words_do_not_have_is_refused() {
        let mut standard = standard(BOOK);
        let shown = file::show(&standard.parts[0].clauses);
        let other = shown.replace("#replicate(\" \", n - k)", "n - #replicate(\" \", k)");
        assert_ne!(shown, other);
        standard.parts[0].clauses = file::parse(&other).expect("the notation still reads");
        let wrong = wrong(&standard);
        assert_eq!(wrong.len(), 1, "{wrong:?}");
    }

    /// spec 010 FR3: words that two constructs share are not read as one of them.
    #[test]
    fn ambiguous_phrases_are_refused() {
        let book = BOOK.replace("[step]\n", "$x < $y\n  $x equals $y {less}\n\n[step]\n");
        let spec = SPEC.replace("_n_ is 0", "_n_ equals 0");
        let book = Phrasebook::parse(&book).expect("the phrasebook reads");
        let spec = Spec::parse(&spec).expect("the standard has clauses");
        let names = Names::new(&spec, &book).expect("the headings have names");
        let text = parts(&spec)[1].text(&spec);
        let problems = draft(&book, &names, text).problems;
        assert_eq!(problems.len(), 1, "{problems:?}");
        assert!(problems[0].message.starts_with("several readings"), "{}", problems[0].message);
        assert_eq!(problems[0].place.line, 9);
    }

    /// spec 010 FR4, spec 002 FR13: an algorithm with a line that can not be read is in the data as
    /// untranscribed, and its text stays in the layout and is counted as missing.
    #[test]
    fn what_is_not_read_is_marked() {
        let book = BOOK.replace("  $n:sum occurrences of $x\n", "  $n:sum copies of $x\n");
        let standard = standard(&book);
        assert_eq!(wrong(&standard), Vec::<String>::new());
        assert!(file::show(&standard.parts[0].clauses).contains("\n    untranscribed\n"));
        let coverage = coverage(&standard.spec, &standard.parts);
        let of = |id: &str| coverage.iter().find(|(clause, _)| clause.id == id).map(|(_, status)| *status);
        assert_eq!(of("sec-pad"), Some(Status::Missing(1)));
        assert_eq!(of("sec-a"), Some(Status::Text));
    }

    /// spec 010 FR2, spec 002 FR13: when a changed phrasebook can not read a line that was transcribed,
    /// that is a loss, and it is seen.
    #[test]
    fn what_is_lost_is_seen() {
        let whole = standard(BOOK);
        let less = standard(&BOOK.replace("  $n:sum occurrences of $x\n", "  $n:sum copies of $x\n"));
        let (before, now) = (missing(&whole.spec, &whole.parts), missing(&less.spec, &less.parts));
        assert_eq!((before.len(), now.len()), (0, 1));
        assert_eq!(lost(&before, &now), ["sec-pad"]);
        assert_eq!(lost(&now, &before), Vec::<&str>::new());
        assert_eq!(lost(&now, &now), Vec::<&str>::new());
    }

    /// spec 010 FR2, spec 002 FR13, spec 004 FR25: what counts as missing. A function can be a property with a function of another clause for
    /// its value, the condition of an early error can be an algorithm, and a header can say how its lines stand. A section that the text itself
    /// calls non-normative lacks nothing. Steps that are text are missing in every other place.
    #[test]
    fn only_what_is_text_is_missing() {
        let lines = |text: &str| text.lines().map(str::to_string).collect::<Vec<_>>();
        let function = "<emu-clause id=\"sec-a\" type=\"built-in function\">\n";
        let steps = "<emu-alg>\n1. Return 1.\n</emu-alg>";
        let error = "<li>\n<p>{{error}}</p>\n<emu-alg>\n{{more}}\n{{more}}\n</emu-alg>\n</li>";
        for (text, count) in [
            (format!("{function}<h1>{{{{header}}}}</h1>\n<emu-alg>\n{{{{steps}}}}\n</emu-alg>"), 0),
            (
                format!(
                    "{function}<h1>\n{{{{header open flat}}}}\n</h1>\n<emu-alg>\n{{{{steps}}}}\n</emu-alg>"
                ),
                0,
            ),
            (format!("{function}<h1>{{{{property}}}} ( )</h1>\n<p>{{{{fact}}}}</p>"), 0),
            (format!("{function}<h1>a ( )</h1>\n<p>It is another one.</p>"), 1),
            (format!("{function}<h1>a ( )</h1>\n{steps}"), 2),
            (format!("{function}<h1>{{{{property}}}} ( )</h1>\n{steps}"), 1),
            (error.to_string(), 0),
            // The first lines are of the error, and the second list of steps is of nothing.
            (format!("{error}\n{steps}"), 1),
            (steps.to_string(), 1),
            // A table whose caption stands on a line of its own.
            (
                "<emu-table id=\"table-a\">\n<emu-caption>{{members *}}</emu-caption>\n<table>\n{{rows}}"
                    .to_string(),
                0,
            ),
            ("<emu-table id=\"table-a\">\n<emu-caption>Hats</emu-caption>\n<table>\n<tr>".to_string(), 1),
        ] {
            assert_eq!(untranscribed(&lines(&text)), count, "{text}");
        }
        let section = |says: &str| {
            let text = format!(
                "<emu-clause id=\"sec-a\">\n  <h1>A</h1>\n  <p>{says}</p>\n  <emu-alg>\n    1. Return 1.\n  </emu-alg>\n</emu-clause>\n"
            );
            missing(&Spec::parse(&text).expect("the standard has clauses"), &[])
        };
        assert_eq!(section("It has steps."), [("sec-a".to_string(), 1)]);
        assert_eq!(section("This non-normative section has examples."), []);
    }

    /// spec 004 FR25, spec 010 FR12: steps with a mark, of an operation or of a sentence, are not missing, for the Lean that it names does what they say, and neither is
    /// the header above them. A mark says nothing of the steps before it or behind it.
    #[test]
    fn steps_with_a_mark_are_not_missing() {
        let function = "<emu-clause id=\"sec-a\" type=\"built-in function\">\n";
        let steps = "<emu-alg>\n1. Return 1.\n</emu-alg>";
        let marked = "<emu-alg>{{= Hats.one}}\n1. Return 1.\n</emu-alg>";
        for (text, count) in [
            (format!("{function}<h1>a ( )</h1>\n{marked}"), 0),
            (format!("<p>It is so if the following algorithm returns 1.</p>\n{marked}"), 0),
            (format!("{function}<h1>{{{{header}}}}</h1>\n{marked}\n{steps}"), 1),
            (format!("{function}<h1>a ( )</h1>\n<emu-alg>\n{{{{steps}}}}\n</emu-alg>\n{marked}"), 1),
            (format!("{function}<h1>a ( )</h1>\n{steps}\n{marked}"), 2),
            (
                format!(
                    "{function}<h1>a ( )</h1>\n<emu-alg example>{{{{= Hats.one}}}}\n1. Return 1.\n</emu-alg>\n{steps}"
                ),
                2,
            ),
        ] {
            let lines: Vec<String> = text.lines().map(str::to_string).collect();
            assert_eq!(untranscribed(&lines), count, "{text}");
        }
    }

    /// spec 010 FR3: two sentences can mean the same steps, and each prints as itself.
    #[test]
    fn sentences_with_the_same_steps_stay_apart() {
        let book = format!(
            "{BOOK}\n[prose]\nreturn n\n  This function gives _n_ back.\n  This function changes nothing. {{nothing}}\n"
        );
        for says in ["This function gives _n_ back.", "This function changes nothing."] {
            let standard = standard_of(
                &book,
                &PROSE.replace("This function gives _n_ back, but as an integer less.", says),
            );
            assert_eq!(wrong(&standard), Vec::<String>::new());
            assert_eq!(
                file::show(&standard.parts[0].clauses),
                "clause sec-pads\n\n  function pads(n)\n    return n\n"
            );
        }
    }

    /// The rules of an operation, and the words of what their steps say.
    const RULES: &str = "\
<emu-clause id=\"sec-a\">
  <h1>A</h1>
  <emu-clause id=\"sec-letters\" type=\"sdo\">
    <h1>Static Semantics: Letters ( ): a String</h1>
    <dl class=\"header\">
    </dl>
    <emu-grammar>
      Name :: Start
      Name :: Name Letter
    </emu-grammar>
    <emu-alg>
      1. Return the Letters of |Name|.
    </emu-alg>
    <emu-grammar>Item : Statement</emu-grammar>
    <emu-alg>
      1. If |Statement| is <emu-grammar>Statement : Label</emu-grammar>, return the Letters of |Label|.
      1. Return the Letters of |Statement|.
    </emu-alg>
    <emu-grammar>
      List : Head
      List : Head Tail
    </emu-grammar>
    <emu-alg>
      1. Return the Letters of |Head|.
    </emu-alg>
  </emu-clause>
</emu-clause>
";

    const NONTERMINALS: &str = "\
[atom]
@child($n, )
  |$n|
@thisnode($n)
  |$n| {bare, unread}
@symbol($n)
  |$n| {symbol, unread}

[single]
$op of $n
  the $op of $n:single
#childOf(symbol |$n|, $x)
  |$n| {bare, unread}

[test]
@derives($x, $ps)
  $x is $ps:grammar{,or}
";

    /// What is read in `RULES` with one text in the place of another.
    fn rules(old: &str, new: &str) -> (Phrasebook, Draft) {
        let book = Phrasebook::parse(&format!("{BOOK}\n{NONTERMINALS}")).expect("the phrasebook reads");
        assert!(RULES.contains(old), "{old}");
        let spec = Spec::parse(&RULES.replacen(old, new, 1)).expect("the standard has clauses");
        let names = Names::new(&spec, &book).expect("the headings have names");
        let text = parts(&spec)[1].text(&spec);
        let draft = draft(&book, &names, text);
        (book, draft)
    }

    /// spec 010 FR1, FR3: the standard writes `|X|` for four things. In the steps of a rule it is the
    /// part of the production when every production of the rule has one; else this node, when the rule
    /// is for X; else the X of a node that was just tested to have one.
    #[test]
    fn a_nonterminal_is_a_part_or_this_node_or_a_part_of_what_was_tested() {
        let (_, draft) = rules("", "");
        assert!(draft.problems.is_empty(), "{:?}", draft.problems);
        let notation = "\
clause sec-letters

  sdo Letters(): String

  rule Name :: Start
  rule Name :: Name Letter
    return Letters of this |Name|

  rule Item : Statement
    if |Statement| derives ⟨Statement : Label⟩ then return Letters of #childOf(symbol |Label|, |Statement|)
    return Letters of |Statement|

  rule List : Head
  rule List : Head Tail
    return Letters of |Head|
";
        assert_eq!(file::show(&draft.clauses), notation);
    }

    /// spec 010 FR3: a part that only some productions of a rule have is refused, unless the steps ask
    /// whether it is present.
    #[test]
    fn a_part_of_some_productions_is_refused() {
        let (_, draft) = rules("the Letters of |Head|", "the Letters of |Tail|");
        assert_eq!(draft.problems.len(), 1, "{:?}", draft.problems);
        let problem = &draft.problems[0].message;
        assert!(problem.contains("1 of the 2 productions of the rule have a |Tail|"), "{problem}");
    }

    /// spec 010 FR1, FR10: an operation has one rule for an alternative with the same children. Another text can have a rule for it as well, whose
    /// steps nothing would ever run.
    #[test]
    fn an_alternative_has_one_rule() {
        let of = |more: &str| {
            let first = "clause sec-letters\n\n  grammar\n    Item :\n      Statement `;`?\n      Head\n\n  sdo Letters(): String\n\n";
            let rule = |of: &str| format!("  rule Item : {of}\n    return \"\"\n\n");
            let more = format!("clause sec-more-letters\n\n  rules Letters\n\n{}", rule(more));
            generate_from("sec-letters", &format!("{first}{}{more}", rule("Statement `;`")))
                .map(|_| ())
                .map_err(|error| format!("{error:#}"))
        };
        let expected = "Letters has two rules for Item.1, in sec-letters and in sec-more-letters";
        assert_eq!(of("Statement `;`"), Err(expected.to_string()));
        assert_eq!(of("Head"), Ok(()));
        assert_eq!(of("Statement"), Ok(()));
    }

    /// spec 010 FR3: a name that is none of these is a grammar symbol, and the generator refuses one
    /// where a Parse Node is needed.
    #[test]
    fn a_symbol_is_no_parse_node() {
        let (book, draft) = rules("the Letters of |Head|", "the Letters of |Other|");
        assert!(file::show(&draft.clauses).contains("return Letters of symbol |Other|"));
        let notation = "\
clause sec-letters

  grammar
    Item :
      Statement
      `;`

  sdo Letters(): String

  rule Item : Statement
    return Letters of |Statement|

  rule Item : `;`
    return \"\"
";
        let target = Target { namespace: "Test.Gen.One", title: "A test" };
        let generated = |notation: &str| {
            let (id, top) = ("sec-letters".into(), "sec-a".into());
            let clauses = file::parse(notation).expect("the notation reads");
            let part = Transcribed { id, top, clauses, layout: String::new(), words: Default::default() };
            generate(&target, &book, &[&part], &[])
        };
        assert!(generated(notation).is_ok(), "{:?}", generated(notation).err());
        let error = generated(&notation.replace("of |Statement|", "of symbol |Other|"));
        let error = format!("{:#}", error.expect_err("a symbol has no letters"));
        assert!(error.contains("|Other| is no part of the rule's production"), "{error}");
    }

    /// One of the Lean files that a part in the notation gives, with one space for any.
    fn generated(id: &str, notation: &str, path: &str) -> String {
        let files = generate_from(id, notation).expect("it generates");
        files[path].split_whitespace().collect::<Vec<_>>().join(" ")
    }

    fn generate_from(id: &str, notation: &str) -> Result<Files> {
        let book = Phrasebook::parse(BOOK).expect("the phrasebook reads");
        let target = Target { namespace: "Test.Gen.One", title: "A test" };
        let clauses = file::parse(notation).expect("the notation reads");
        let (layout, words) = Default::default();
        let part = Transcribed { id: id.into(), top: id.into(), clauses, layout, words };
        generate(&target, &book, &[&part], &[])
    }

    /// What the realm of the tests below starts from.
    const DEFAULTS: &str = "\
clause sec-globals

  defaults
    where functionPrototype(%Function.prototype%)
    where objectPrototype(%Object.prototype%)
    where dataAttributes(Record { [[Writable]]: true, [[Enumerable]]: false, [[Configurable]]: true })
    where accessorAttributes(Record { [[Enumerable]]: false, [[Configurable]]: true })

  property Int8Array
    where see(~sec-typedarrays~)
";

    /// spec 002 FR13, spec 004 FR17: to a program, a global that is not transcribed looks as if the standard
    /// had none, so there is no realm without it.
    #[test]
    fn a_realm_lacks_nothing() {
        let error = generate_from("sec-globals", DEFAULTS).expect_err("Int8Array is nowhere");
        assert_eq!(error.to_string(), "the realm has no object for the global property Int8Array");
    }

    /// spec 010 FR13: the realm has every intrinsic object that a table lists, and the global object has it under the name beside it.
    #[test]
    fn the_realm_has_what_its_tables_list() {
        let globals = DEFAULTS.replace("  property Int8Array\n    where see(~sec-typedarrays~)\n", "");
        let text = |rows: &str| {
            format!(
                "{globals}
  table table-well-known-intrinsic-objects
{rows}
  object %A%
    where is(%A%)
    where ordinary()

  property A
    where see(~sec-globals~)
"
            )
        };
        let why = |rows: &str| {
            generate_from("sec-globals", &text(rows)).err().map(|e| format!("{e:#}")).unwrap_or_default()
        };
        assert_eq!(why("    %A% => `A`\n"), "");
        assert_eq!(why("    %A% => ~empty~\n"), "");
        assert_eq!(why("    %A% => `A`\n    %B% => ~empty~\n"), "the realm has no %B%, which a table lists");
        assert_eq!(why("    %A% => `Another`\n"), "`Another` is not %A%, as a table says");
    }

    /// spec 012 FR8, spec 010 FR4, FR7: a correction gives a property to the profiles that have it, or takes one of the standard's away from
    /// them. Both together put one property in the place of another. The rest is in every realm.
    #[test]
    fn a_property_is_for_some_profiles() {
        let globals = DEFAULTS.replace("  property Int8Array\n    where see(~sec-typedarrays~)\n", "");
        let text = format!(
            "{globals}
  object %A%
    where is(%A%)
    where ordinary()

  property A
    where see(~sec-globals~)

  function A.b(x)
    return x

  property A.d
    where value(`A.d`, 1𝔽)
"
        );
        let with = |corrections: &str| -> Result<String> {
            let corrections = crate::corrections::parse(corrections)?;
            let (layout, words) = Default::default();
            let clauses = file::parse(&text).expect("the notation reads");
            let part =
                Transcribed { id: "sec-globals".into(), top: "sec-globals".into(), clauses, layout, words };
            let parts = crate::corrections::apply(vec![part], &corrections)?;
            let book = Phrasebook::parse(BOOK).expect("the phrasebook reads");
            let target = Target { namespace: "Test.Gen.One", title: "A test" };
            let files = generate(&target, &book, &parts.iter().collect::<Vec<_>>(), &[])?;
            Ok(files["Program.lean"].split_whitespace().collect::<Vec<_>>().join(" "))
        };
        let plain = with("").expect("it generates");
        assert!(!plain.contains(".only"), "{plain}");
        let adds = |item: &str| {
            let has = "      where #has(~x~)\n";
            format!("correction x\n  in sec-globals\n  adds\n    {}\n", item.replace("HAS\n", has))
        };
        let added = with(&adds("property E\n      where see(~sec-globals~)\nHAS\n")).expect("it generates");
        assert!(
            added.contains(".only n%\"x\" true (.data (.string u%\"E\") (.lit (.intrinsic n%\"A\"))"),
            "{added}"
        );
        let added = with(&adds("function get A.c\nHAS\n      return this\n")).expect("it generates");
        assert!(added.contains(".only n%\"x\" true (.accessor (.string u%\"c\")"), "{added}");
        // A setter that only some profiles have, beside a getter that all have, or that others lack.
        let both = with(&adds(
            "function get A.c\n      return this\n\n    function set A.c(v)\nHAS\n      return this\n",
        ))
        .expect("it generates");
        assert!(both.contains(".only n%\"x\" true (.accessor (.string u%\"c\") (some (.function"), "{both}");
        assert!(both.contains(".only n%\"x\" false (.accessor (.string u%\"c\") (some (.function"), "{both}");
        let lone = both.split(".only n%\"x\" false").nth(1).expect("it was just seen");
        assert!(lone.split(".only").next().is_some_and(|one| one.contains("none false true")), "{both}");
        let other =
            "function set A.c(v)\n      return this\n\n    function get A.c\nHAS\n      return this\n";
        assert!(with(&adds(other)).is_err_and(|error| format!("{error:#}").contains("for other profiles")));
        // Another function in the place of the standard's.
        let left_out = "correction x\n  in sec-globals A.b\n  leaves out\n";
        let other = "property A.b\n      where value(`A.b`, 2𝔽)\nHAS\n";
        let both = with(&format!("{left_out}\n{}", adds(other))).expect("it generates");
        assert!(both.contains(".only n%\"x\" false (.data (.string u%\"b\") (.function"), "{both}");
        assert!(both.contains(".only n%\"x\" true (.data (.string u%\"b\") (.lit (.number"), "{both}");
        // Without that, some profile would have both.
        assert!(with(&adds(other)).is_err_and(|error| format!("{error:#}").contains("defined twice")));
        assert!(
            with("correction x\n  in sec-globals A.e\n  leaves out\n").is_err(),
            "there is no such property"
        );
        // Of two such corrections only one could count.
        let twice = with(&format!("{left_out}\n{}", left_out.replace("correction x", "correction y")));
        assert!(twice.is_err_and(|error| format!("{error:#}").contains("leaves out A.b already")));
        // An object is there for all, and what `leaves out` says is nothing that a file can say.
        assert!(with(&adds("object %E%\n      where ordinary()\nHAS\n")).is_err());
        assert!(
            with(&adds("property E\n      where see(~sec-globals~)\n      where left out(~y~)\n")).is_err()
        );
        let names = |text: &str| crate::corrections::by_profile(&crate::corrections::parse(text)?);
        assert_eq!(names(left_out).expect("it reads").into_iter().collect::<Vec<_>>(), ["x"]);
    }

    /// spec 010 FR4, spec 012 FR8: a function that a step names is an object of its own, also one that is only in an accessor property,
    /// so that the step can ask whether it is still there. The others are in their property alone.
    #[test]
    fn a_function_that_a_step_names_is_an_intrinsic() {
        let objects = "
  object %A%
    where is(%A%)
    where ordinary()

  function A.b(x)
    return x

  function get A.c
    return this

  operation IsWhole(f: function object): Boolean
    if f is one of (NAMES) then return true
    return false
";
        let with = |names: &str| {
            let text = format!("{DEFAULTS}{objects}")
                .replace("  property Int8Array\n    where see(~sec-typedarrays~)\n", "");
            generated("sec-globals", &text.replace("NAMES", names), "Program.lean")
        };
        let plain = with("1");
        assert!(
            plain.contains("(.function { alg := n%\"%get A.c%\"") && !plain.contains("id := n%\"get A.c\""),
            "{plain}"
        );
        let named = with("%get A.c%, %A.b%");
        assert!(named.contains("(some (.lit (.intrinsic n%\"get A.c\")))"), "{named}");
        for id in ["get A.c", "A.b"] {
            assert!(named.contains(&format!("id := n%\"{id}\"")), "{id}: {named}");
        }
        assert!(named.contains("name := u%\"get c\""), "{named}");
    }

    /// spec 010 FR2, FR4: what the standard says once for every `_TypedArray_` is there for each name of the
    /// table, with the values that the table gives it, and each global is the object of its own name.
    #[test]
    fn a_family_has_a_copy_for_each_name() {
        let family = "
  property Int16Array
    where see(~sec-typedarrays~)

clause sec-typedarrays

  table table-the-typedarray-constructors (\"Name\", \"Element Type\", \"Element Size\")
    \"Int8Array\" => ~int8~ => 1
    \"Int16Array\" => ~int16~ => 2

  object %_TypedArray_%
    where object(%_TypedArray_%)
    where slot([[Prototype]], null)

  property _TypedArray_.SIZE
    where value(`_TypedArray_.SIZE`, #toNumber(#tableValue(~table-the-typedarray-constructors~, \"Name\", \"_TypedArray_\", \"Element Size\")))
";
        let program = generated("sec-globals", &format!("{DEFAULTS}{family}"), "Program.lean");
        for (name, size) in [("Int8Array", 1), ("Int16Array", 2)] {
            let global = format!("(.string u%\"{name}\") (.lit (.intrinsic n%\"{name}\")) true false true");
            assert!(program.contains(&global), "{global}: {program}");
            let entry = format!("id := n%\"{name}\"");
            let entry = program.split_once(&entry).expect("the object is there").1;
            let value = format!("(.string u%\"SIZE\") (.lit (.number (.rational {size} 1)))");
            assert!(
                entry.split("id := ").next().expect("a first part").contains(&value),
                "{value}: {program}"
            );
        }
    }

    /// spec 010 FR4 (ECMA-402 §20.1.2.1, TransformCase): a header can say nothing of a result, and the steps return a throw completion by a `?` all the same. Whoever
    /// calls such an operation with a `?` gets a Completion Record then.
    #[test]
    fn steps_that_throw_return_a_completion() {
        let ahead = "clause sec-ahead\n\n  operation Ahead(a: Number)";
        let is_one = |header: &str, step: &str| {
            let lean = generated(
                "sec-ahead",
                &format!("{ahead}{header}\n    {step}\n    return a\n"),
                "Clauses/Ahead.lean",
            );
            lean.contains("completion := true")
        };
        assert!(is_one("", "let b = ? Ahead(a)"));
        assert!(is_one("", "if a is 1 then throw TypeError"));
        assert!(!is_one("", "let b = a"));
        // What a closure throws is thrown when it is called.
        assert!(!is_one("", "let b = closure(c)\n      throw TypeError"));
        // A header that says what comes back is right.
        assert!(!is_one(": Number", "let b = a"));
    }

    /// spec 010 FR4, spec 002 FR13: an algorithm that gives a result gives one wherever its steps end. A sentence
    /// after the steps can say what it is.
    #[test]
    fn steps_do_not_end_without_a_result() {
        let compare = |fact: &str, end: &str| {
            format!(
                "clause sec-compare\n\n  function compare(a, b)\n{fact}    if a is b then\n      return 0\n{end}"
            )
        };
        let error = generate_from("sec-compare", &compare("", "")).expect_err("a and b can differ");
        assert!(format!("{error:#}").ends_with("the steps of compare can end without a result"), "{error:#}");
        for (fact, end) in [
            ("", "    else throw TypeError\n"),
            ("", "    else if a is 1 then return 1\n    else\n      return 2\n"),
            ("", "    repeat\n      let c = a\n"),
            ("    where result(#sub(a, b))\n", ""),
        ] {
            generate_from("sec-compare", &compare(fact, end)).expect("every way ends with a result");
        }
        let lean =
            generated("sec-compare", &compare("    where result(#sub(a, b))\n", ""), "Clauses/Compare.lean");
        assert!(lean.contains(".return_ 0x02 (.prim .sub [.var n%\"a\", .var n%\"b\"])"), "{lean}");
        let open = "    else if a is 1 then\n      let c = a\n    else return 2\n";
        generate_from("sec-compare", &compare("", open)).expect_err("one way has no result");
    }

    /// spec 010 FR1: “a List consisting of each _x_ of _xs_ such that …” is a new List, and a loop that
    /// appends the elements that fit.
    #[test]
    fn a_choice_of_elements_is_a_loop() {
        let notation = "\
clause sec-positive

  operation Positive(xs: List of integer): List of integer
    let ys = all x in xs satisfying (x > 0)
    return ys
";
        let lean = generated("sec-positive", notation, "Clauses/Positive.lean");
        assert!(
            lean.contains(".let_ 0x01 n%\"ys\" (.list []), .forEach 0x01 n%\"x\" (.var n%\"xs\")"),
            "{lean}"
        );
        assert!(lean.contains(".append [.var n%\"x\", .var n%\"ys\"]"), "{lean}");
    }

    /// The words of the tables below.
    const TABLE_BOOK: &str = "
[members]
Small execution context
numeric type
counting interface

[kind]
$t default $v
  $t:kind (default value is $v:atom)
integer from [[$f]]
  an amount ≥ [[$f]]

[atom]
~$e~
  ~$e~

[signature]
String
  String
List of String
  a List of <em>any</em>
Counter Record
  Counter

[record]
Record { [[Low]]: integer }
  A <dfn>Range</dfn> is a Record { [[Low]] } with an integer.

[closure]
Watcher(Counter Record, integer): String
  A <dfn>Watcher</dfn> is an Abstract Closure that says what a Counter does.
";

    /// A table of the standard with these headings and rows.
    fn table(tag: &str, headings: &[&str], rows: &[&[&str]]) -> String {
        let row = |cells: &[&str], name: &str| {
            let cell = |text: &&str| match text.strip_prefix("2:") {
                Some(text) => {
                    format!("        <{name} rowspan=\"2\">\n          {text}\n        </{name}>\n")
                }
                None => format!("        <{name}>\n          {text}\n        </{name}>\n"),
            };
            format!("      <tr>\n{}      </tr>\n", cells.iter().map(cell).collect::<String>())
        };
        let rows: String = rows.iter().map(|cells| row(cells, "td")).collect();
        format!(
            "  <emu-table {tag}>\n    <table>\n{}{rows}    </table>\n  </emu-table>\n",
            row(headings, "th")
        )
    }

    /// spec 010 FR13, FR3: a table that lists what Records, objects and so on have is read as that, and prints back: with what a member
    /// is there for, with default values, with a type for two rows, as headers of methods, as signatures, and as a sentence.
    #[test]
    fn tables_of_members_are_read() {
        let named = |caption: &str| format!("caption=\"{caption}\"");
        let spec = [
            table(
                &named("Counter Record Fields"),
                &["Field Name", "Value", "Meaning"],
                &[
                    &["[[Count]]", "an integer", "How many."],
                    &["[[Limit]]", "an amount ≥ [[Count]]", "How many at most."],
                ],
            ),
            table(
                &named("Part Fields"),
                &["Field Name", "Values of the [[Kind]] field for which it is present", "Value", "Meaning"],
                &[
                    &["[[Kind]]", "All", "a String", "Which."],
                    &["[[Name]]", "~one~ and ~two~", "a String (default value is *\"a\"*)", "Its name."],
                ],
            ),
            table(
                &named("Internal Slots of Counter Instances"),
                &["Internal Slot", "Type", "Description"],
                &[&["[[Counted]]", "an integer", "It."]],
            ),
            table(
                &named("Attributes of an Object property"),
                &[
                    "Attribute Name",
                    "Types of property for which it is present",
                    "Value Domain",
                    "Default Value",
                    "Description",
                ],
                &[
                    &["[[Writable]]", "data property", "a String", "*\"a\"*", "It."],
                    &["[[Shown]]", "data property or accessor property", "a String", "*\"b\"*", "It."],
                ],
            ),
            table(
                &named("Additional State Components for Small Execution Contexts"),
                &["Component", "Purpose"],
                &[&["Function", "It."]],
            ),
            table(
                &named("Counting Interface Required Properties"),
                &["Property", "Value", "Requirements"],
                &[&["*\"next\"*", "an integer", "It."]],
            ),
            table(
                &named("Numeric Type Operations"),
                &["Operation", "Example source", "Result"],
                &[&["Number::one", "2:`x`", "2:String"], &["BigInt::one"]],
            ),
            table("type=\"abstract methods\" of=\"Counter Records\"", &["Method", "Purpose"], &[
                &["Grow (\n            _n_: an integer,\n          ): a String", "It."],
            ])
            .replacen("</table>", "  <tr>\n        <td>Reset ( ): a String</td>\n        <td>\n          It.\n        </td>\n      </tr>\n    </table>", 1),
            table(
                &named("Essential Internal Methods"),
                &["Internal Method", "Signature", "Description"],
                &[
                    &["[[Get]]", "( ) <b>→</b> String", "It."],
                    &["[[Put]]", "(_key_, a List of <em>any</em>) <b>→</b> String | Counter", "It."],
                ],
            ),
            "  <p>\n    A <dfn>Range</dfn> is a Record { [[Low]] } with an integer.\n  </p>\n".to_string(),
            "  <p>A <dfn>Watcher</dfn> is an Abstract Closure that says what a Counter does.</p>\n".to_string(),
        ];
        let spec = format!("<emu-clause id=\"sec-c\">\n  <h1>C</h1>\n{}</emu-clause>\n", spec.concat());
        let standard = standard_of(&format!("{BOOK}{TABLE_BOOK}"), &spec);
        assert_eq!(wrong(&standard), Vec::<String>::new());
        let notation = "\
clause sec-c

  fields Counter Record
    [[Count]]: integer
    [[Limit]]: integer from [[Count]]

  fields Part
    [[Kind]]: String
    [[Name]] for ~one~, ~two~: String default \"a\"

  slots Counter
    [[Counted]]: integer

  attributes property
    [[Writable]] for data: String default \"a\"
    [[Shown]] for data, accessor: String default \"b\"

  components Small execution context
    ~Function~

  properties counting interface
    \"next\": integer

  results numeric type
    algorithm \"Number::one\": String
    algorithm \"BigInt::one\": String

  abstract Counter Record
    Grow(n: integer): String
    Reset(): String

  abstract object
    [[Get]](): String
    [[Put]](key, _: List of String): String | Counter Record

  fields Range
    [[Low]]: integer

  closure Watcher(Counter Record, integer): String
";
        assert_eq!(file::show(&standard.parts[0].clauses), notation);
        assert_eq!(missing(&standard.spec, &standard.parts), vec![]);
    }

    /// spec 010 FR13: what an abbreviation of a code point stands for is what its table says (§12.2), and one that no table has is refused.
    #[test]
    fn abbreviations_come_from_their_table() {
        let row = |name: &str| ["U+0009", "CHARACTER TABULATION", name].map(str::to_string);
        let spec = |name: &str| {
            let first = row(name);
            let cells: Vec<&str> = first.iter().map(String::as_str).collect();
            let table = table(
                "id=\"table-white-space-code-points\"",
                &["Code Points", "Name", "Abbreviation"],
                &[&cells, &["any code point in general category “Space_Separator”", "", "&lt;USP>"]],
            );
            format!(
                "<emu-clause id=\"sec-w\">\n  <h1>W</h1>\n{table}  <emu-grammar type=\"definition\">\n    Space ::\n      &lt;TAB&gt;\n      &lt;USP&gt;\n  </emu-grammar>\n</emu-clause>\n"
            )
        };
        let target = Target { namespace: "Test.Gen.One", title: "A test" };
        let made = |name: &str| {
            let standard = standard_of(BOOK, &spec(name));
            assert_eq!(wrong(&standard), Vec::<String>::new());
            let parts: Vec<&Transcribed> = standard.parts.iter().collect();
            generate(&target, &standard.book, &parts, &[])
        };
        let files = made("&lt;TAB>").expect("it generates");
        let grammar =
            files.iter().find(|(path, _)| path.starts_with("Grammar/")).expect("it has a grammar").1;
        assert!(
            grammar.contains("[.terminal [0x9]]") && grammar.contains(".descriptive .spaceSeparator"),
            "{grammar}"
        );
        let why = made("&lt;VT>").err().map(|e| format!("{e:#}")).unwrap_or_default();
        assert!(why.contains("no code point is called <TAB>"), "{why}");
    }

    /// spec 010 FR4: the generated Lean says the steps with their places, and is the same every time.
    #[test]
    fn lean_is_generated_the_same_twice() {
        let standard = standard(BOOK);
        let target = Target { namespace: "Test.Gen.One", title: "A test" };
        let parts: Vec<&Transcribed> = standard.parts.iter().collect();
        let files = generate(&target, &standard.book, &parts, &[]).expect("it generates");
        assert_eq!(files, generate(&target, &standard.book, &parts, &[]).expect("it generates"));
        let clause = &files["Clauses/Pad.lean"];
        let step = ".if_ 0x02 (.is (.var n%\"n\") (.lit (.math 0 1))) [.return_ 0x0200 (.var n%\"x\")] []";
        assert!(clause.contains(step), "{clause}");
        assert!(files["Program.lean"].contains("def program : Program"));
    }

    /// spec 020 FR1: “Run these steps, but abort when _condition_” asks for the condition in front of every one of the steps, those inside of
    /// them included, and skips the rest when it is true; “if aborted” in the step after them asks whether that happened (Infra §3.7).
    #[test]
    fn steps_that_a_condition_aborts() {
        let book = Phrasebook::parse(BOOK).expect("the phrasebook reads");
        let target = Target { namespace: "Test.Gen.One", title: "A test" };
        let generated = |steps: &str| {
            let clauses = file::parse(&format!("clause sec-pad\n\n  operation Pad(x)\n{steps}"))
                .expect("the notation reads");
            let mut clauses = clauses;
            let Item::Algorithm(_, lines) = &mut clauses[0].items[0] else { panic!("an algorithm") };
            crate::before::settle(&[], lines)?;
            let (id, top) = ("sec-pad".into(), "sec-a".into());
            let part = Transcribed { id, top, clauses, layout: String::new(), words: Default::default() };
            let mut files = generate(&target, &book, &[&part], &[])?;
            Ok::<_, anyhow::Error>(files.remove("Clauses/Pad.lean").expect("the clause has a module"))
        };
        let steps = "    abort when x is null\n      set x = Pad(x)\n      for each z in x\n        #append(z, x)\n    \
                     if #aborted() then return null\n    else return x\n";
        let lean = generated(steps).expect("it generates").split_whitespace().collect::<Vec<_>>().join(" ");
        let aborts = |place: &str| {
            format!(
                ".if_ {place} (.is (.var n%\"x\") (.lit .null)) \
                 [ .set {place} (.var n%\"whether step 1 was aborted\") (.lit (.bool true)), .break_ {place}] []"
            )
        };
        for expected in [
            ".let_ 0x01 n%\"whether step 1 was aborted\" (.lit (.bool false)), .repeat_ 0x01",
            &format!("{}, .set 0x0101", aborts("0x0101")),
            &format!("{}, .forEach 0x0102", aborts("0x0102")),
            &format!("{}, .act 0x010201", aborts("0x010201")),
            // The loop inside is over, and so is the series.
            ".if_ 0x0102 (.is (.var n%\"whether step 1 was aborted\") (.lit (.bool true))) [.break_ 0x0102] [], .break_ 0x01",
            ".if_ 0x02 (.is (.var n%\"whether step 1 was aborted\") (.lit (.bool true))) [.return_ 0x0200 (.lit .null)] [.return_ 0x0300 (.var n%\"x\")]",
        ] {
            assert!(lean.contains(expected), "no `{expected}` in {lean}");
        }
        // Words about a series that is not in front of them mean something else.
        assert!(generated("    set x = null\n    if #aborted() then return null\n    return x\n").is_err());
        assert!(generated("    abort when x is null\n      set x = Pad(x)\n    set x = Pad(x)\n    if #aborted() then return x\n    return x\n").is_err());
    }

    /// spec 010 FR2, spec 020 FR1: what the web standards say with “jump to the step labeled return” (Web IDL §3.11) and “if an exception was thrown”
    /// becomes steps the machine has: a list with a labeled step is a loop over its pieces, and a jump says which is next. A jump out
    /// of a loop inside ends that one first.
    #[test]
    fn jumps_and_caught_exceptions_become_steps() {
        let book = Phrasebook::parse(BOOK).expect("the phrasebook reads");
        let target = Target { namespace: "Test.Gen.One", title: "A test" };
        let generated = |steps: &str| {
            let clauses = file::parse(&format!("clause sec-pad\n\n  operation Pad(x)\n{steps}"));
            let clauses = clauses.expect("the notation reads");
            let (id, top) = ("sec-pad".into(), "sec-a".into());
            let part = Transcribed { id, top, clauses, layout: String::new(), words: Default::default() };
            let mut files = generate(&target, &book, &[&part], &[]).expect("it generates");
            files.remove("Clauses/Pad.lean").expect("the clause has a module")
        };
        let jump = "    let y = Pad(x) or jump to \"return\" with z\n    set z = y\n    [return] landing\n      return z\n";
        let caught = "    let y = Completion(Pad(x))\n    catch e of y\n      return e\n";
        let inner = "    [top] let y = x\n    for each z in y\n      if z is null then jump to \"top\"\n    return y\n";
        let left = "    for each z in x\n      [again] if z is null then break\n      jump to \"again\"\n    return x\n";
        for (steps, expected) in [
            (jump, ".let_ 0x01 n%\"the next piece of \" (.lit (.math 0 1)), .repeat_ 0x01"),
            (
                jump,
                ".set 0x01 (.var n%\"z\") (.var n%\"y\"), .set 0x01 (.var n%\"the next piece of \") (.lit (.math 1 1)), .continue_ 0x01",
            ),
            (jump, ".set 0x01 (.var n%\"y\") (.field (.var n%\"y\") n%\"Value\")"),
            (jump, ".if_ 0x03 (.compare .le (.var n%\"the first piece of \") (.lit (.math 1 1)))"),
            (jump, ".return_ 0x0301 (.var n%\"z\")"),
            (jump, ".break_ 0x03"),
            (inner, ".set 0x020100 (.var n%\"the next piece of \") (.lit (.math 0 1)), .break_ 0x020100"),
            (
                inner,
                ".if_ 0x02 (.not (.is (.var n%\"the next piece of \") (.lit (.enum n%\"nowhere\")))) [.continue_ 0x02] []",
            ),
            (
                "    if x is null then perform Later(closure() captures (x))\n      return x\n    return x\n",
                ".if_ 0x01 (.is (.var n%\"x\") (.lit .null)) [ .perform 0x0100 (.call n%\"Later\" [.closure false [] [n%\"x\"] [.return_ 0x010001 (.var n%\"x\")]])] []",
            ),
            // And one that is given to an algorithm that is a value (Streams §4.9.1, “shutdown with an action”).
            (
                "    if x is null then perform x.(closure() captures (x))\n      return x\n    return x\n",
                ".if_ 0x01 (.is (.var n%\"x\") (.lit .null)) [ .perform 0x0100 (.apply (.var n%\"x\") [.closure false [] [n%\"x\"] [.return_ 0x010001 (.var n%\"x\")]])] []",
            ),
            // A “break” in a list with labels ends the loop of the text and not the one that goes over the pieces.
            (left, ".set 0x010100 (.var n%\"how step 1 ends\") (.lit (.enum n%\"break\")), .break_ 0x010100"),
            (
                left,
                ".if_ 0x01 (.is (.var n%\"how step 1 ends\") (.lit (.enum n%\"break\"))) [.break_ 0x01] []",
            ),
            (caught, ".return_ 0x02 (.returnIfAbrupt (.var n%\"y\"))"),
            (caught, ".let_ 0x02 n%\"e\" (.field (.var n%\"y\") n%\"Value\")"),
        ] {
            let lean = generated(steps).split_whitespace().collect::<Vec<_>>().join(" ");
            assert!(lean.contains(expected), "no `{expected}` in {lean}");
        }
    }
    /// The Lean that a standard gives, with one space for any.
    fn lean_of(standard: &Standard) -> String {
        let target = Target { namespace: "Test.Gen.One", title: "A test" };
        let parts: Vec<&Transcribed> = standard.parts.iter().collect();
        let files = generate(&target, &standard.book, &parts, &[]).expect("it generates");
        files.values().flat_map(|text| text.split_whitespace()).collect::<Vec<_>>().join(" ")
    }

    /// A clause with these lines after its heading.
    fn clause_with(lines: &str) -> String {
        format!("<emu-clause id=\"sec-e\">\n  <h1>E</h1>\n{lines}</emu-clause>\n")
    }

    /// The words of equations and their cases.
    const EQUATIONS: &str = "
[atom]
$f($xs...)
  $f($xs{,})

[test]
$a < $b
  $a &lt; $b

[equation]
return $x
  $x
if $c then return $x
  $x if $c
";

    /// spec 010 FR1, FR3, FR4: an equation of the text defines a function, on one line or with a line for each case, and prints back. What it
    /// has twice is evaluated once. Its name can be called, and it has to have a value for everything.
    #[test]
    fn an_equation_is_a_function() {
        let spec = clause_with(
            "  <emu-eqn id=\"eqn-Less\" aoid=\"Less\">Less(_x_) = _x_ - 1</emu-eqn>
  <emu-eqn id=\"eqn-Near\" aoid=\"Near\">
    Near(_x_, _y_)
      = Less(_x_) if Less(_x_) &lt; _y_
      = 2 if Less(_x_) is 3
  </emu-eqn>
  <emu-eqn id=\"eqn-Two\" aoid=\"Two\">
    Two(_x_)
      =2
  </emu-eqn>
",
        );
        let standard = standard_of(&format!("{BOOK}{EQUATIONS}"), &spec);
        assert_eq!(wrong(&standard), Vec::<String>::new());
        let notation = "\
clause sec-e

  equation Less(x)
    return x - 1

  equation Near(x, y)
    if Less(x) < y then return Less(x)
    if Less(x) is 3 then return 2

  equation Two(x)
    return 2
";
        assert_eq!(file::show(&standard.parts[0].clauses), notation);
        let lean = lean_of(&standard);
        assert_eq!(lean.matches(".call n%\"Less\" [.var n%\"x\"]").count(), 1, "{lean}");
        assert!(lean.contains(".let_ 0x01 n%\"value1\" (.call n%\"Less\" [.var n%\"x\"])"), "{lean}");
        assert!(standard.names.know(&crate::parse::expr("Near(1, 2)").expect("it reads")));
        assert!(!standard.names.know(&crate::parse::expr("Far(1, 2)").expect("it reads")));
        let other = standard_of(
            &format!("{BOOK}{EQUATIONS}"),
            &spec.replace("Less(_x_) = _x_ - 1", "Less(_x_) = many"),
        );
        assert!(!file::show(&other.parts[0].clauses).contains("Less(x)\n    return"), "it is not read");
    }

    /// The words of steps about a table and about Records.
    const LOOKUPS: &str = "
[tables]
table-hats: 1 2 4
table-ties: 1 2 by name

[typenames]
Hat Record

[single]
#tableValue(~$t~, 1, $k, 4)
  the colour of $k in <emu-xref href=\"#$t\"></emu-xref>
#tableColumn(~$t~, 1)
  the hats in <emu-xref href=\"#$t\"></emu-xref>
#recordOfAll(~$r~, $v)
  a new $r:title of nothing but $v
#tableValue(~table-ties~, 2, $k, 1)
  the tie for $k

[atom]
[[$f]]
  [[$f]]
~$e~
  ~$e~

[field]
[[$f]]: $v
  [[$f]]: $v

[single]
@record($r, $fs)
  $r:schema { $fs{,} }
";

    fn hats() -> String {
        let table = table(
            "id=\"table-hats\"",
            &["Field Name", "Size", "Meaning", "Colour"],
            &[&["[[Top]]", "3 - 1", "It.", "~red~"], &["[[Flat]]", "1", "It.", "~blue~"]],
        );
        let ties = table_of_ties();
        table.replacen("<table>", "<emu-caption>Hat Record Fields</emu-caption>\n    <table>", 1) + &ties
    }

    fn table_of_ties() -> String {
        table("id=\"table-ties\"", &["Tie", "Name"], &[&["~long~", "*\"l\"*"], &["~short~", "*\"s\"*"]])
    }

    fn steps(lines: &str) -> String {
        format!(
            "  <emu-clause id=\"sec-pad\" type=\"abstract operation\">\n    <h1>Pad ( _x_: a String ): a String</h1>\n    <dl class=\"header\">\n    </dl>\n    <emu-alg>\n{lines}    </emu-alg>\n  </emu-clause>\n"
        )
    }

    /// spec 010 FR1, FR3, FR13: a table that lists the fields of a Record can have cells for lookups behind them, and a cell can be a
    /// calculation. The caption can stand on a line of its own. Steps name a column by its heading or by the number that it has in the text,
    /// and the Lean has what is in a column, and the fields of a Record of which all have one value.
    #[test]
    fn a_table_has_columns_for_steps() {
        let lines = "      1. Let _a_ be the colour of _x_ in <emu-xref href=\"#table-hats\"></emu-xref>.
      1. Let _b_ be the hats in <emu-xref href=\"#table-hats\"></emu-xref>.
      1. Let _c_ be the tie for _x_.
      1. Return a new Hat Record of nothing but 1.
";
        let standard = standard_of(&format!("{BOOK}{LOOKUPS}"), &clause_with(&(hats() + &steps(lines))));
        assert_eq!(wrong(&standard), Vec::<String>::new());
        let shown = standard.parts.iter().map(|part| file::show(&part.clauses)).collect::<String>();
        let notation = "\
clause sec-e

  fields Hat Record in table-hats (\"Field Name\", \"Size\", \"Colour\")
    [[Top]] => 3 - 1 => ~red~
    [[Flat]] => 1 => ~blue~

  table table-ties (\"Tie\", \"Name\")
    ~long~ => \"l\"
    ~short~ => \"s\"
";
        assert!(shown.starts_with(notation), "{shown}");
        let lean = lean_of(&standard);
        for said in [
            "«table-hats:1:4» : List (Lit × Lit) := [(.field n%\"Top\", .enum n%\"red\")",
            "«table-hats:1:2» : List (Lit × Lit) := [(.field n%\"Top\", .math 2 1)",
            "(.prim .tableValue [.lit (.enum n%\"table-hats:1:4\"), .var n%\"x\"])",
            "(.prim .tableValue [.lit (.enum n%\"table-ties:2:1\"), .var n%\"x\"])",
            "n%\"b\" (.list [.lit (.field n%\"Top\"), .lit (.field n%\"Flat\")])",
            "(.record n%\"Hat Record\" [n%\"Top\", n%\"Flat\"] [.lit (.math 1 1), .lit (.math 1 1)])",
        ] {
            assert!(lean.contains(said), "{said}\n{lean}");
        }
        // A column that is not among those for lookups.
        let other = LOOKUPS.replace("#tableValue(~$t~, 1, $k, 4)", "#tableValue(~$t~, 1, $k, 3)");
        let standard = standard_of(&format!("{BOOK}{other}"), &clause_with(&(hats() + &steps(lines))));
        let target = Target { namespace: "Test.Gen.One", title: "A test" };
        let parts: Vec<&Transcribed> = standard.parts.iter().collect();
        let error = generate(&target, &standard.book, &parts, &[]).err();
        assert!(format!("{error:?}").contains("table-hats has no column 3 to look up"), "{error:?}");
    }

    /// spec 010 FR3: a Record can have a line for each of its fields, with or without a comma behind the last, and the end at another depth.
    #[test]
    fn a_record_goes_over_several_lines() {
        for (fields, end, comma, style) in
            [("  ", "", ",", "rows=2,0,comma"), ("     ", "   ", "", "rows=5,3"), ("  ", "", "", "rows=2,0")]
        {
            let lines = format!(
                "      1. Return Hat Record {{\n      {fields}[[Top]]: _x_,\n      {fields}[[Flat]]: 3 - 1{comma}\n      {end}}}.\n"
            );
            let standard = standard_of(&format!("{BOOK}{LOOKUPS}"), &clause_with(&steps(&lines)));
            assert_eq!(wrong(&standard), Vec::<String>::new(), "{lines}");
            let part = &standard.parts[0];
            let notation = "return Hat Record { [[Top]]: x, [[Flat]]: 3 - 1 }";
            assert!(file::show(&part.clauses).contains(notation), "{}", file::show(&part.clauses));
            assert!(part.words.show().contains(style), "{style}: {}", part.words.show());
        }
    }

    /// spec 010 FR3: a header can have its parameters no deeper than its name, and no comma behind the last, and a heading can be a link.
    #[test]
    fn a_header_is_written_in_several_ways() {
        let header = |text: &str| {
            let steps = steps("      1. Return _x_.\n");
            steps.replace("    <h1>Pad ( _x_: a String ): a String</h1>\n", text)
        };
        for text in [
            "    <h1>\n      Pad (\n        _x_: a String,\n        _y_: an integer,\n      ): a String\n    </h1>\n",
            "    <h1>\n      Pad (\n        _x_: a String,\n        _y_: an integer\n      ): a String\n    </h1>\n",
            "    <h1>\n      Pad (\n      _x_: a String,\n      _y_: an integer,\n      ): a String\n    </h1>\n",
            "    <h1>\n      Pad (\n      _x_: a String,\n      _y_: an integer\n      ): a String\n    </h1>\n",
            "    <h1><a href=\"https://example.com/#sec-pad\">Pad ( _x_: a String, _y_: an integer ): a String</a></h1>\n",
        ] {
            let standard = standard_of(BOOK, &clause_with(&header(text)));
            assert_eq!(wrong(&standard), Vec::<String>::new(), "{text}");
            let shown = standard.parts.iter().map(|part| file::show(&part.clauses)).collect::<String>();
            assert!(
                shown.contains("operation Pad(x: String, y: integer): String\n    return x\n"),
                "{shown}"
            );
            assert!(standard.names.know(&crate::parse::expr("Pad(x, 1)").expect("it reads")), "{text}");
        }
    }

    /// spec 010 FR2, FR3: a paragraph can say something about an object over several lines, and one that says such a thing in words that
    /// nothing reads is a problem.
    #[test]
    fn a_fact_goes_over_several_lines() {
        let book = format!("{BOOK}\n[fact]\nvalue(`$p`, $v)\n  The initial value of `$p` is $v.\n");
        let property = |says: &str| {
            format!(
                "<emu-clause id=\"sec-a\">\n  <h1>A</h1>\n  <emu-clause id=\"sec-a.b\">\n    <h1>A.b</h1>\n    <p>\n{says}    </p>\n  </emu-clause>\n</emu-clause>\n"
            )
        };
        let spec = property("      The initial value\n      of `A.b`\n      is 3 - 1.\n");
        let standard = standard_of(&book, &spec);
        assert_eq!(wrong(&standard), Vec::<String>::new());
        let shown = standard.parts.iter().map(|part| file::show(&part.clauses)).collect::<String>();
        assert_eq!(shown, "clause sec-a.b\n\n  property A.b\n    where value(`A.b`, 3 - 1)\n");
        let spec = Spec::parse(&property("      The initial value of `A.b`\n      is another one.\n"))
            .expect("it has clauses");
        let book = Phrasebook::parse(&book).expect("the phrasebook reads");
        let names = Names::new(&spec, &book).expect("the headings have names");
        assert_eq!(draft(&book, &names, parts(&spec)[1].text(&spec)).problems.len(), 1);
    }

    /// spec 010 FR1, FR4: alternatives that differ in their arguments only are told apart by a rule that has them, and a rule without any is
    /// for all that differ in their guards.
    #[test]
    fn arguments_tell_alternatives_apart() {
        let notation = "\
clause sec-letters

  grammar
    Pair[Long] ::
      Half[+Long]
      Half[~Long]

    Half[Long] ::
      [+Long] `a`
      [~Long] `b`

  sdo Letters(): String

  rule Pair :: Half[~Long]
    return \"\"
";
        let of = |notation: &str| generate_from("sec-letters", notation);
        let lean = of(notation).expect("one is meant")["Clauses/Letters.lean"].clone();
        assert!(lean.contains("«Letters@Pair.2»") && !lean.contains("Pair.1"), "{lean}");
        let error = of(&notation.replace("rule Pair :: Half[~Long]", "rule Pair :: Half")).err();
        assert!(format!("{error:?}").contains("several alternatives of the definition"), "{error:?}");
    }

    /// spec 010 FR3, FR4: a Parse Node is no String: its text is what can be one. A nonterminal with arguments names the nodes of it in a
    /// tree, and an operation with a parameter for a grammar symbol can be given one.
    #[test]
    fn a_parse_node_is_no_string() {
        let notation = "\
clause sec-letters

  grammar
    Item :
      Statement[+Long]
      `;`

    Statement[Long] :
      `a`

  operation First(symbol: grammar symbol, node: Parse Node): Parse Node
    return #itemsIn(symbol, node)[0]

  sdo Letters(): String

  rule Item : Statement
    if CodePointsToString(#sourceText(|Statement|)) is \"a\" then return \"\"
    let first = First(symbol |Statement|, thisNode)
    return \"\"

  operation CodePointsToString(text: source text): String
    return \"\"
";
        let of = |notation: &str| generate_from("sec-letters", notation);
        let lean = of(notation).expect("it generates")["Clauses/Letters.lean"].clone();
        let lean = lean.split_whitespace().collect::<Vec<_>>().join(" ");
        assert!(
            lean.contains(".call n%\"First\" [.lit (.nonterminal n%\"Statement\"), .thisNode]"),
            "{lean}"
        );
        for (old, new) in [
            ("CodePointsToString(#sourceText(|Statement|)) is \"a\"", "|Statement| is \"a\""),
            ("CodePointsToString(#sourceText(|Statement|)) is \"a\"", "|Statement| is one of (\"a\", \"b\")"),
        ] {
            let error = of(&notation.replace(old, new)).err();
            assert!(format!("{error:?}").contains("a Parse Node is compared with a String"), "{error:?}");
        }
    }

    /// The words of the tests below, which ECMA-402's tables and sentences have in this form.
    const TABLES_OF_402: &str = "
[tables]
table-hats: 1 2 3
table-digits: 1 2 with plain keys
table-kinds: 1 by name with plain keys

[captions]
fields Hat | What a hat has

[typenames]
Hat

[type]
one of #flattened(#tableColumn(~$t~, \"Sizes\"))
  one of those under Sizes in <emu-xref href=\"#$t\"></emu-xref>
one of #tableValue(~$t~, \"Name\", $n, \"Sizes\")
  one of those beside $n in <emu-xref href=\"#$t\"></emu-xref>

[line]
for each row in #tableRows(~$t~)
  For each row of <emu-xref href=\"#$t\"></emu-xref>:
let $x = row.[[$f]]
  Let _$x_ be what is under $f:title.

[cell]
« $xs... »
  $xs:atom{,}
";

    /// spec 010 FR2, FR3 (ECMA-402): a table can have rows on one line, keys that are Strings without a mark, digits by their code points, Lists of values
    /// and nothing at all in a cell, and one that lists the members of a Record can have a caption that says so in its own words. All of them go
    /// around. The type of a field can be one of the values that a table lists.
    #[test]
    fn tables_have_plain_keys_digits_and_lists() {
        let spec = [
            "  <emu-table id=\"table-kinds\">\n    <table>\n      <tr>\n        <th>Kind</th>\n      </tr>\n      <tr><td>top-hat</td></tr>\n      <tr><td>cap</td></tr>\n    </table>\n  </emu-table>\n"
                .to_string(),
            table(
                "id=\"table-digits\"",
                &["System", "Digits"],
                &[&["arab", "U+0660 to U+0669"], &["hanidec", "U+3007, U+4E00, U+4E8C"]],
            ),
            table(
                "id=\"table-hats\"",
                &["Name", "Sizes", "Default"],
                &[&["*\"cap\"*", "*\"s\"*, *\"m\"*", "nothing"], &["*\"top\"*", "*\"m\"*, *\"l\"*", "*\"l\"*"]],
            )
            .replace("<td>\n          nothing\n        </td>", "<td></td>"),
            table(
                "caption=\"What a hat has\"",
                &["Field", "Value", "Meaning"],
                &[
                    &["[[Size]]", "one of those under Sizes in <emu-xref href=\"#table-hats\"></emu-xref>", "It."],
                    &["[[Top]]", "one of those beside *\"top\"* in <emu-xref href=\"#table-hats\"></emu-xref>", "It."],
                ],
            ),
            steps(
                "      1. For each row of <emu-xref href=\"#table-hats\"></emu-xref>:\n        1. Let _y_ be what is under Name.\n        1. If _y_ is _x_, return _y_.\n      1. Return _x_.\n",
            ),
        ];
        let standard = standard_of(&format!("{BOOK}{TABLES_OF_402}"), &clause_with(&spec.concat()));
        assert_eq!(wrong(&standard), Vec::<String>::new());
        let shown = standard.parts.iter().map(|part| file::show(&part.clauses)).collect::<String>();
        let notation = "\
clause sec-e

  table table-kinds (\"Kind\")
    \"top-hat\"
    \"cap\"

  table table-digits
    \"arab\" => `٠١٢٣٤٥٦٧٨٩`
    \"hanidec\" => `〇一二`

  table table-hats (\"Name\", \"Sizes\", \"Default\")
    \"cap\" => « \"s\", \"m\" » => ~empty~
    \"top\" => « \"m\", \"l\" » => \"l\"

  fields Hat
    [[Size]]: one of #flattened(#tableColumn(~table-hats~, \"Sizes\"))
    [[Top]]: one of #tableValue(~table-hats~, \"Name\", \"top\", \"Sizes\")
";
        assert!(shown.starts_with(notation), "{shown}");
        let lean = lean_of(&standard);
        for said in [
            // The rows are Records, with a field for each column that is looked at, by its number.
            ".record n%\"Record\" [n%\"1\", n%\"2\", n%\"3\"] [ .lit (.string u%\"cap\"), .list [.lit (.string u%\"s\"), .lit (.string u%\"m\")], .lit (.enum n%\"empty\")]",
            // The values of a type, each once.
            "{ name := n%\"Size\", type := .either [.lit (.string u%\"s\"), .lit (.string u%\"m\"), .lit (.string u%\"l\")] }",
            "{ name := n%\"Top\", type := .either [.lit (.string u%\"m\"), .lit (.string u%\"l\")] }",
            "«table-kinds:1»",
        ] {
            assert!(lean.contains(said), "{said}\n{lean}");
        }
    }

    /// spec 010 FR3 (ECMA-402 §5): `[[<_n_>]]` is the field that an alias names, and an alias can have the name `this`.
    #[test]
    fn a_field_has_the_name_that_an_alias_has() {
        let book = "
[atom]
@prim(fieldNamed, [$x, @var($n)])
  $x:atom.[[&lt;_$n_>]]
  $x:atom.[[&lt;_$n_&gt;]] {entity}
";
        let book = format!("{BOOK}{book}");
        let lines = "      1. Let _n_ be _x_.[[&lt;_x_>]].\n      1. Let _this_ be _x_.[[&lt;_n_&gt;]].\n      1. Return _this_.\n";
        let standard = standard_of(&book, &clause_with(&steps(lines)));
        assert_eq!(wrong(&standard), Vec::<String>::new());
        let shown = file::show(&standard.parts[0].clauses);
        let expected = "    let n = #fieldNamed(x, x)\n    let this_ = #fieldNamed(x, n)\n    return this_\n";
        assert!(shown.ends_with(expected), "{shown}");
    }

    /// The words of a text that creates functions without a name (ECMA-402 §10.3.3.1).
    const FUNCTIONS: &str = "
[fact]
anonymousFunction(~Size function~, [[$f]])
  A Size function has no name, and a [[$f]] internal slot.
called($f, $x, $y)
  A call of the Size function $f with $x and $y has these steps:
length($v)
  Its *\"length\"* is $v.

[single]
#anonymousFunction(~sec-size-functions~)
  a new Size function

[atom]
@number($n)
  *$n*<sub>𝔽</sub>
$x.[[$f]]
  $x:atom.[[$f]]
";

    /// spec 010 FR2, FR3, FR4 (ECMA-402 §10.3.3.1): a kind of function that has no name and only sentences: which slot it has, what its *"length"* is, and
    /// the steps of a call, where the function has an alias. It is no object of the realm; the steps that ask for a new one create it.
    #[test]
    fn a_function_without_a_name_is_created() {
        let function = "  <emu-clause id=\"sec-size-functions\">
    <h1>Size Functions</h1>
    <p>A Size function has no name, and a [[Hat]] internal slot.</p>
    <p>A call of the Size function _F_ with _x_ and _y_ has these steps:</p>
    <emu-alg>
      1. If _x_ is _y_, return _F_.[[Hat]].
      1. Return _y_.
    </emu-alg>
    <p>Its *\"length\"* is *2*<sub>𝔽</sub>.</p>
  </emu-clause>
";
        let spec = clause_with(
            &(function.to_string()
                + &steps("      1. Let _f_ be a new Size function.\n      1. Return _f_.\n")),
        );
        let standard = standard_of(&format!("{BOOK}{FUNCTIONS}"), &spec);
        assert_eq!(wrong(&standard), Vec::<String>::new());
        let shown = standard.parts.iter().map(|part| file::show(&part.clauses)).collect::<String>();
        let notation = "\
clause sec-size-functions

  function Size function(optional x, optional y)
    where anonymousFunction(~Size function~, [[Hat]])
    where called(F, x, y)
    where length(2𝔽)
    if x is y then return F.[[Hat]]
    return y
";
        assert!(shown.contains(notation), "{shown}");
        let lean = lean_of(&standard);
        for said in [
            "(.call n%\"CreateBuiltinFunction\" [ .lit (.algorithm n%\"%Size function%\"), .lit (.math 2 1), .lit (.string u%\"\"), .list [.lit (.field n%\"Hat\")]])",
            // The steps keep the numbers that they have in the text.
            ".let_ 0x01 n%\"F\" (.prim .activeFunction []), .if_ 0x01 (.is",
            ".return_ 0x02 (.var n%\"y\")",
        ] {
            assert!(lean.contains(said), "{said}\n{lean}");
        }
    }

    /// spec 010 FR4 (ECMA-402 §8, §9.1): what an internal slot of an intrinsic object has when the realm is created: Lists, Records, a new Symbol, or what
    /// the implementation has for it, by a name of its own. A clause can also say which property of another object its own one is, and a table by which
    /// path a program gets there.
    #[test]
    fn slots_of_a_realm_have_lists_and_records() {
        let globals = DEFAULTS.replace("  property Int8Array\n    where see(~sec-typedarrays~)\n", "");
        let text = |key: &str, path: &str| {
            format!(
                "{globals}
  table table-well-known-intrinsic-objects
    %Hats.Top% => `{path}`

  object %Hats%
    where is(%Hats%)
    where global(\"Hats\")
    where ordinary()
    where slot([[Symbol]], #newSymbol(\"hat\"))
    where slots([[Known]], ~implementation-defined~, [[Keys]], « \"a\", \"b\" »)
    where slot([[Descriptors]], « Record {{ [[Key]]: \"a\", [[Types]]: « ~boolean~ » }} »)

  property Hats.Top
    where see(~sec-globals~)

  object %Hats.Top%
    where is(%Hats.Top%)
    where constructor(%Hats.Top%)
    where valueOf(%Hats%, \"{key}\")

  function Hats.Top(size)
    return size
"
            )
        };
        let lean = generated("sec-globals", &text("Top", "Hats.Top"), "Program.lean");
        for said in [
            "(n%\"Symbol\", .newSymbol u%\"hat\")",
            "(n%\"Known\", .implementation n%\"%Hats%.[[Known]]\")",
            "(n%\"Keys\", .list [.lit (.string u%\"a\"), .lit (.string u%\"b\")])",
            "(n%\"Descriptors\", .list [.record [n%\"Key\", n%\"Types\"] [.lit (.string u%\"a\"), .list [.lit (.enum n%\"boolean\")]]])",
        ] {
            assert!(lean.contains(said), "{said}\n{lean}");
        }
        let why = |key: &str, path: &str| {
            generate_from("sec-globals", &text(key, path)).err().map(|e| format!("{e:#}")).unwrap_or_default()
        };
        assert_eq!(why("Flat", "Hats.Top"), "the Flat of %Hats% is not %Hats.Top%, as its clause says");
        assert_eq!(why("Top", "Hats.Flat"), "`Hats.Flat` is not %Hats.Top%, as a table says");
        assert_eq!(why("Top", "Caps.Top"), "`Caps.Top` is not %Hats.Top%, as a table says");
    }

    /// spec 010 FR4, FR10: a text that comes later can say in one sentence that its object is a property of the global object, and have
    /// constructors that are properties of that object.
    #[test]
    fn an_object_has_constructors() {
        let globals = DEFAULTS.replace("  property Int8Array\n    where see(~sec-typedarrays~)\n", "");
        let text = format!(
            "{globals}
  object %Hats%
    where is(%Hats%)
    where global(\"Hats\")
    where ordinary()

  property Hats.Top
    where see(~sec-globals~)

  property Hats[ %Symbol.toStringTag% ]
    where value(%Symbol.toStringTag%, \"Hats\")

  object %Hats.Top%
    where is(%Hats.Top%)
    where constructor(%Hats.Top%)

  function Hats.Top(size)
    if NewTarget is undefined then throw TypeError
    return size
"
        );
        let lean = generated("sec-globals", &text, "Program.lean");
        assert!(lean.contains(".data (.string u%\"Hats\") (.lit (.intrinsic n%\"Hats\"))"), "{lean}");
        assert!(lean.contains("id := n%\"Hats.Top\""), "{lean}");
        assert!(lean.contains(".symbol n%\"Symbol.toStringTag\""), "{lean}");
    }

    /// spec 010 FR3: steps that come to their end without a result are refused. A note after the last step, and a step that the text says is
    /// never reached, change nothing about it.
    #[test]
    fn steps_end_with_a_result() {
        let of = |steps: &str| {
            let text = format!("clause sec-a\n\n  operation A(xs: List of integer): integer\n{steps}");
            generate_from("sec-a", &text).err().map(|e| format!("{e:#}")).unwrap_or_default()
        };
        let search = "    for each x in xs\n      return x\n";
        assert_eq!(of(&format!("{search}    return 1\n    note \"That was it.\"\n")), "");
        assert_eq!(of(&format!("{search}    assert not #isReached()\n")), "");
        let expected = "in clause sec-a: the steps of A can end without a result";
        assert_eq!(of(search), expected);
        assert_eq!(of(&format!("{search}    note \"That was it.\"\n")), expected);
        assert_eq!(of(&format!("{search}    assert xs is not 1\n")), expected);
    }

    /// spec 010 FR3: the first cell of a row can be as high as several rows, and then the next one begins with its second.
    #[test]
    fn a_high_cell_begins_several_rows() {
        let high = |cells: [&str; 3], under: [&str; 2]| {
            let cell = |text: &str, attributes: &str| format!("        <td{attributes}>{text}</td>\n");
            format!(
                "      <tr>\n{}{}{}      </tr>\n      <tr>\n{}{}      </tr>\n",
                cell(cells[0], " rowspan=\"2\""),
                cell(cells[1], ""),
                cell(cells[2], ""),
                cell(under[0], ""),
                cell(under[1], "")
            )
        };
        let rows = high(["~up~", "~one~", "~red~"], ["~two~", "~red~"])
            + &high(["~down~", "~one~", "~red~"], ["~one~", "~blue~"]);
        let table = format!(
            "  <emu-table id=\"table-hats\">\n    <table>\n      <tr>\n        <th>Way</th>\n        <th>Count</th>\n        <th>Colour</th>\n      </tr>\n{rows}    </table>\n  </emu-table>\n"
        );
        let book = format!("{BOOK}\n[tables]\ntable-hats: 1 2 3\n");
        let standard = standard_of(&book, &clause_with(&table));
        assert_eq!(wrong(&standard), Vec::<String>::new());
        let notation = "\
clause sec-e

  table table-hats (\"Way\", \"Count\", \"Colour\")
    ~up~ => ~one~ => ~red~
    ~up~ => ~two~ => ~red~
    ~down~ => ~one~ => ~red~
    ~down~ => ~one~ => ~blue~
";
        assert_eq!(file::show(&standard.parts[0].clauses), notation);
        // A row that is not under the one that its cell reaches down from.
        let mut other = standard;
        other.parts[0].clauses =
            file::parse(&notation.replacen("~up~ => ~two~", "~left~ => ~two~", 1)).expect("it reads");
        assert_eq!(wrong(&other).len(), 1);
    }

    /// spec 010 FR3: a cell can be in two columns, white space can stand beside what is in it, and a heading can have a word that must not become a
    /// link, or marks. The columns of the rows are fields with these names, for steps.
    #[test]
    fn a_wide_cell_is_in_two_columns() {
        let table = "\
  <emu-table id=\"table-hats\">
    <table>
      <tr>
        <th>Way</th>
        <th>Year (Hats 1–29)</th>
        <th>Year (<emu-not-ref>Hat</emu-not-ref> 30)</th>
      </tr>
      <tr>
        <td>~up~</td>
        <td colspan=\"2\">1972</td>
      </tr>
      <tr>
        <td> ~down~</td>
        <td>1972</td>
        <td>1970</td>
      </tr>
    </table>
  </emu-table>
";
        let book = format!("{BOOK}\n[tables]\ntable-hats: 1 2 3\n");
        let standard = standard_of(&book, &clause_with(table));
        assert_eq!(wrong(&standard), Vec::<String>::new());
        let notation = "\
clause sec-e

  table table-hats (\"Way\", \"Year (Hats 1–29)\", \"Year (Hat 30)\")
    ~up~ => 1972 => 1972
    ~down~ => 1972 => 1970
";
        assert_eq!(file::show(&standard.parts[0].clauses), notation);
        assert!(crate::parse::expr("x.[[Year (Hats 1–29)]]").is_ok(), "a step names the column");
        // Another year in the second column than in the cell that is in both.
        let mut other = standard;
        other.parts[0].clauses =
            file::parse(&notation.replacen("1972 => 1972", "1972 => 1973", 1)).expect("it reads");
        assert_eq!(wrong(&other).len(), 1);
    }

    /// spec 010 FR3: a rule for several alternatives that stand under one left-hand side has a line for each in the notation, and prints back.
    #[test]
    fn a_rule_has_a_line_for_each_alternative() {
        let steps =
            "\n    <emu-grammar>\n      List :\n        Head\n        Head Tail\n    </emu-grammar>\n";
        let spec = RULES.replacen(
            "\n    <emu-grammar>\n      List : Head\n      List : Head Tail\n    </emu-grammar>\n",
            steps,
            1,
        );
        assert_ne!(spec, RULES);
        let standard = standard_of(&format!("{BOOK}\n{NONTERMINALS}"), &spec);
        assert_eq!(wrong(&standard), Vec::<String>::new());
        let shown = file::show(&standard.parts[0].clauses);
        assert!(
            shown.contains("  rule List : Head\n  rule List : Head Tail\n    return Letters of |Head|\n"),
            "{shown}"
        );
        assert_eq!(standard.parts[0].check_notation().map_err(|e| e.to_string()), Ok(()));
    }
}
