//! Whose a name is that the program of Node's own C++ uses and that none of its files has as Lean (spec 021 FR25, DEC-7): somebody else's, something that is refused, or something that nobody calls.
//! Every name is one of these, or the program is not made.

use std::collections::{BTreeSet, HashMap};

use anyhow::{Result, bail};

use crate::config;
use crate::functions::{Program, owner_of};

/// Whose a name is.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Whose {
    /// Somebody else's, by a word for them: `v8`, `openssl`, `c`.
    Of(String),
    /// Refused (spec 021 FR21): what calls it stops with its name.
    Refused,
    /// Nobody's who runs: a container is told of all that its elements can do, also of what nothing ever asks of them, and a condition that the compiler knows can have a side that is never there.
    Nobody,
}

/// What is known of the names.
pub struct Owners<'p> {
    /// What the program needs, each with the file that has it, or none when it is somebody else's. All variants of a constructor are one.
    needed: HashMap<String, Option<&'p str>>,
    closed: BTreeSet<String>,
    of_c: BTreeSet<String>,
}

impl<'p> Owners<'p> {
    /// For a program, with the names of the library of C.
    pub fn of(program: &'p Program, of_c: BTreeSet<String>) -> Owners<'p> {
        let others = program.of_others.keys().map(|name| (one_of_variants(name), None));
        let own = |(file, names): (&'p String, &'p BTreeSet<String>)| {
            names.iter().map(move |name| (one_of_variants(name), Some(file.as_str())))
        };
        let needed = others.chain(program.of_files.iter().flat_map(own)).collect();
        Owners { needed, closed: program.closed.iter().map(|name| one_of_variants(name)).collect(), of_c }
    }

    /// The names of what is refused and called all the same, as clang's tree has them.
    pub fn closed(&self) -> &BTreeSet<String> {
        &self.closed
    }

    /// Whose a name is, which can have `@` and its file behind it. One that the program needs and whose owner nobody knows is an error.
    pub fn whose(&self, name: &str) -> Result<Whose> {
        let one = one_of_variants(name);
        if self.closed.contains(&one) {
            return Ok(Whose::Refused);
        }
        let plain = one.split('@').next().unwrap_or(&one);
        let needed = self.needed.get(plain);
        // A library in C that is Lean by itself: `deps/uv/src/unix/fs.c`.
        if let Some(Some(file)) = needed
            && !config::is_of_the_program(file)
            && let Some(library) = file.split('/').nth(1)
        {
            return Ok(Whose::Of(library.to_string()));
        }
        let owner = match owner_of(plain, &self.of_c) {
            Some("C's library") => "c",
            // Its headers are Lean by hand, or from themselves where something calls it.
            Some("C++'s library") if needed.is_none() => return Ok(Whose::Nobody),
            Some("C++'s library") => "cpp",
            Some("Node's inspector") => "inspector",
            Some(other) => other,
            None => match needed {
                None => return Ok(Whose::Nobody),
                Some(Some(file)) => {
                    bail!("a program needs `{name}`, which {file} has, and it is not in Lean")
                }
                Some(None) => {
                    bail!("a program needs `{name}`, and `config::OF_OTHERS` does not say whose it is")
                }
            },
        };
        Ok(Whose::Of(owner.to_lowercase().chars().filter(char::is_ascii_alphanumeric).collect()))
    }
}

/// The name of a function as clang's tree has it: one for all variants of a constructor or a destructor.
pub fn one_of_variants(name: &str) -> String {
    let b = name.as_bytes();
    let mut out = name.as_bytes().to_vec();
    for i in 0..b.len().saturating_sub(2) {
        // `C2E`, `D0Ev`: behind a name or the arguments of a template.
        if matches!(b[i], b'C' | b'D')
            && b[i + 1].is_ascii_digit()
            && matches!(b[i + 2], b'E' | b'I' | b'B')
            && i > 2
            && !b[i - 1].is_ascii_digit()
        {
            out[i + 1] = b'1';
        }
    }
    String::from_utf8(out).unwrap_or_else(|_| name.to_string())
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;

    use super::*;

    /// spec 021 FR25, DEC-7: every name that no file has as Lean is somebody's whom we know, or refused, or nobody calls it; and one that the program needs and that is none of these is an error, so that nothing
    /// is missing without a word.
    #[test]
    fn every_name_has_somebody() {
        let names = |all: &[&str]| all.iter().map(ToString::to_string).collect::<BTreeSet<_>>();
        let of_others = ["puts", "_ZN2v85Value8IsStringEv", "_ZNSt3__16localeC1Ev", "whatever"];
        let program = Program {
            of_files: BTreeMap::from([
                ("src/a.cc".to_string(), names(&["_ZN4node1AC2Ev", "_Z9U_SUCCESS10UErrorCode"])),
                ("deps/uv/src/unix/fs.c".to_string(), names(&["uv_fs_open"])),
                ("deps/histogram/src/hdr_histogram.c".to_string(), names(&["hdr_init"])),
            ]),
            of_others: of_others.iter().map(|name| (name.to_string(), "src/a.cc".to_string())).collect(),
            closed: names(&["_ZN4node6ReportEv", "_ZN4nodeL3ownEv@src/a.cc"]),
            ..Program::default()
        };
        let owners = Owners::of(&program, names(&["puts"]));
        let of = |name: &str| owners.whose(name).map_err(|why| why.to_string());
        let somebody = |word: &str| Ok(Whose::Of(word.to_string()));
        assert_eq!((of("puts"), of("_ZN2v85Value8IsStringEv")), (somebody("c"), somebody("v8")));
        assert_eq!((of("uv_fs_open"), of("hdr_init")), (somebody("uv"), somebody("histogram")));
        assert_eq!(
            (of("_Z9U_SUCCESS10UErrorCode"), of("EVP_sha256")),
            (somebody("icu"), somebody("openssl"))
        );
        assert_eq!(of("_ZNSt3__16localeC2Ev"), somebody("cpp"));
        // One that a file keeps to itself is refused there and nowhere else.
        assert_eq!(of("_ZN4node6ReportEv"), Ok(Whose::Refused));
        assert_eq!(of("_ZN4nodeL3ownEv@src/a.cc"), Ok(Whose::Refused));
        assert_eq!(of("_ZN4nodeL3ownEv@src/b.cc"), Ok(Whose::Nobody));
        // What the program never comes to: the assignment of an element, and the same in the library itself.
        assert_eq!(of("_ZN4node1AaSERKS0_"), Ok(Whose::Nobody));
        assert_eq!(of("_ZNKSt3__114default_deleteIN4node1AEEclB8ne200100EPS2_"), Ok(Whose::Nobody));
        // What it needs, and nobody has.
        let why = of("_ZN4node1AC1Ev").unwrap_err();
        assert!(why.ends_with("which src/a.cc has, and it is not in Lean"), "{why}");
        assert!(of("whatever").unwrap_err().ends_with("does not say whose it is"));
    }
}
