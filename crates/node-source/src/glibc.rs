//! The texts that the C library has for the errors of the system (`strerror(3)`, spec 021 FR25): glibc's own table, `sysdeps/gnu/errlist.h`, in which each stands with the name of its number, and Linux's headers, which
//! give the numbers.

use std::path::Path;
use std::rc::Rc;

use anyhow::{Context as _, Result, bail};

use crate::ast::ExprKind;
use crate::parse::Parser;
use crate::preprocess::{Files, Preprocessor};

/// The name of the input in `external.toml`.
pub const INPUT: &str = "glibc";

/// glibc's table.
pub const TABLE: &str = "sysdeps/gnu/errlist.h";

/// Linux's numbers for all processors but a few, as the package of the compiler has them.
pub const NUMBERS: [&str; 2] = [
    "package/ziglang/lib/libc/include/any-linux-any/asm-generic/errno-base.h",
    "package/ziglang/lib/libc/include/any-linux-any/asm-generic/errno.h",
];

/// The numbers that have a text, each with it. `numbers` are the texts of Linux's headers.
pub fn texts(table: &Path, numbers: &[String]) -> Result<Vec<(u64, String)>> {
    let (root, name) = (table.parent().context("a directory")?, table.file_name().context("a file")?);
    let mut files = Files::default();
    let mut p = Preprocessor::new(root, &[], &[], &mut files);
    for line in numbers.iter().flat_map(|text| text.lines()) {
        if let Some(line) = line.strip_prefix("#define") {
            p.define(line);
        }
    }
    // An entry is `_S(EPERM, N_("…"))`.
    p.define("_S(n, text) S(n, text);");
    p.define("N_(text) text");
    let tokens = Rc::new(p.read(name.to_str().context("a name is no UTF-8")?)?);
    let types = Default::default();
    let mut parser = Parser::new(&tokens, 0, tokens.len(), &types);
    let mut out = Vec::new();
    while parser.peek(0).is_some() {
        let e = parser.expr()?;
        parser.needs(";")?;
        let ExprKind::Call(_, args) = &e.kind else { bail!("no entry: {e}") };
        match args.iter().map(|own| &own.kind).collect::<Vec<_>>()[..] {
            [ExprKind::Int(n, _), ExprKind::Str(text)] => {
                let text = String::from_utf8(text.to_vec()).context("a text is no UTF-8")?;
                out.push((u64::try_from(*n)?, text));
            }
            _ => bail!("no number and text: {e}"),
        }
    }
    out.sort();
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 021 FR25: an entry has the number that Linux gives its name; one whose name Linux doesn't have, and another name for the same number, are none.
    #[test]
    fn entries_have_the_numbers_of_linux() {
        let directory = std::env::temp_dir().join(format!("glibc-texts-{}", std::process::id()));
        std::fs::create_dir_all(&directory).unwrap();
        let table = directory.join("errlist.h");
        let text = "_S(0, N_(\"Success\"))\n#ifdef EAGAIN\n/*\nTRANS It is EAGAIN. */\n_S(EAGAIN, N_(\"Later\"))\n#endif\n#ifdef EPERM\n_S (EPERM, N_ (\"Not \" \"permitted\"))\n#endif\n#ifdef EHURD\n_S(EHURD, N_(\"Hurd\"))\n#endif\n#if defined (EWOULDBLOCK) && EWOULDBLOCK != EAGAIN\n_S(EWOULDBLOCK, N_(\"Blocks\"))\n#endif\n";
        std::fs::write(&table, text).unwrap();
        let numbers = [
            "#define EPERM 1 /* No */\n#define\tEAGAIN\t\t11\n".to_string(),
            "#define EWOULDBLOCK EAGAIN\n".to_string(),
        ];
        let found = texts(&table, &numbers);
        std::fs::remove_dir_all(&directory).unwrap();
        let wanted = [(0, "Success"), (1, "Not permitted"), (11, "Later")];
        assert_eq!(found.unwrap(), wanted.map(|(n, text)| (n, text.to_string())));
    }
}
