//! What OpenSSL calls things, as Lean (spec 021 FR25): its objects with their numbers, names and identifiers; the algorithms of its provider, and those that its older functions know by name; the texts of its errors;
//! curves and cipher suites. All of it is what the pinned release answers when an addon asks it by OpenSSL's public functions (`crates/node-source/tests/openssl.cc`), so this reads that file and nothing of OpenSSL.

use std::collections::BTreeMap;
use std::fmt::Write as _;

use anyhow::{Context as _, Result, bail, ensure};

/// What the release has said.
pub const SAID: &str = "spec-data/openssl/3.5.10/names.txt";

/// The parameter of an algorithm, as `Setting` has it: its name, the number of its type and its size.
fn parameters(text: &str) -> Result<String> {
    let one = |own: &str| -> Result<String> {
        let [name, kind, size] = own.split(':').collect::<Vec<_>>()[..] else { bail!("no parameter: {own}") };
        Ok(format!("({}, {}, {})", quoted(name), kind.parse::<u32>()?, size.parse::<u32>()?))
    };
    list_of(text, one)
}

fn names(text: &str) -> Result<String> {
    list_of(text, |own| Ok(quoted(own)))
}

fn list_of(text: &str, one: impl Fn(&str) -> Result<String>) -> Result<String> {
    let all = text.split('|').filter(|own| !own.is_empty()).map(one).collect::<Result<Vec<_>>>()?;
    Ok(format!("[{}]", all.join(", ")))
}

fn number(text: &str) -> Result<i64> {
    text.parse().with_context(|| format!("no number: {text}"))
}

fn hexadecimal(text: &str) -> Result<u64> {
    u64::from_str_radix(text, 16).with_context(|| format!("no number: {text}"))
}

/// What is made of the lines of a kind: the name of the list, the type of an element, what it says, and how a line becomes one.
struct Kind {
    of: &'static [&'static str],
    name: &'static str,
    element: &'static str,
    doc: &'static str,
    line: fn(&[&str]) -> Result<String>,
}

fn digest(own: &[&str]) -> Result<String> {
    let [nid, size, block, flags, name] = own else { bail!("no digest: {own:?}") };
    Ok(format!(
        "⟨{}, {}, {}, {}, {}⟩",
        number(nid)?,
        number(size)?,
        number(block)?,
        hexadecimal(flags)?,
        quoted(name)
    ))
}

fn cipher(own: &[&str]) -> Result<String> {
    let [nid, block, key, iv, flags, name] = own else { bail!("no cipher: {own:?}") };
    let numbers = [nid, block, key, iv].map(|text| number(text));
    let numbers = numbers.into_iter().map(|n| Ok(n?.to_string())).collect::<Result<Vec<_>>>()?;
    Ok(format!("⟨{}, {}, {}⟩", numbers.join(", "), hexadecimal(flags)?, quoted(name)))
}

/// A name that the older functions know: the algorithm itself, or another name of one.
fn older(own: &[&str], of: fn(&[&str]) -> Result<String>) -> Result<String> {
    match own {
        [what, name, to, nid] if what.ends_with("-alias") => {
            Ok(format!("⟨{}, .alias {} {}⟩", quoted(name), quoted(to), number(nid)?))
        }
        [_, name, rest @ ..] => Ok(format!("⟨{}, .own {}⟩", quoted(name), of(rest)?)),
        _ => bail!("no name: {own:?}"),
    }
}

/// An algorithm of the provider that has nothing but names, one more text and parameters.
fn provided(own: &[&str]) -> Result<String> {
    let [_, all, name, settings] = own else { bail!("no algorithm: {own:?}") };
    Ok(format!("⟨{}, {}, {}⟩", names(all)?, quoted(name), parameters(settings)?))
}

const NAMES: &[Kind] = &[
    Kind {
        of: &["known"],
        name: "known",
        element: "(Nat × List String)",
        doc: "The names that the library knows when a script begins, each with the number that it has for what they name.",
        line: |own| {
            let [_, n, all] = own else { bail!("no names: {own:?}") };
            Ok(format!("({}, {})", number(n)?, names(all)?))
        },
    },
    Kind {
        of: &["object"],
        name: "objects",
        element: "Object",
        doc: "The objects, by their numbers (`OBJ_nid2obj(3)`).",
        line: |own| {
            let [_, nid, short, long, arcs] = own else { bail!("no object: {own:?}") };
            let arcs = list_of(&arcs.replace('.', "|"), |arc| Ok(arc.parse::<u128>()?.to_string()))?;
            Ok(format!("⟨{}, {}, {}, {arcs}⟩", number(nid)?, quoted(short), quoted(long)))
        },
    },
    Kind {
        of: &["digest", "digest-alias"],
        name: "digestNames",
        element: "Older Digest",
        doc: "The names that `EVP_MD_do_all_sorted` goes over, in its order, and behind them `EVP_md_null()` without one.",
        line: |own| older(own, digest),
    },
    Kind {
        of: &["cipher", "cipher-alias"],
        name: "cipherNames",
        element: "Older Cipher",
        doc: "The names that `EVP_CIPHER_do_all_sorted` goes over, in its order, and behind them `EVP_enc_null()` without one.",
        line: |own| older(own, cipher),
    },
    Kind {
        of: &["provided-digest"],
        name: "digests",
        element: "Provided Digest",
        doc: "The digests of the provider, in its order.",
        line: |own| {
            let [_, all, of @ .., settings] = own else { bail!("no digest: {own:?}") };
            Ok(format!("⟨{}, {}, {}⟩", names(all)?, digest(of)?, parameters(settings)?))
        },
    },
    Kind {
        of: &["provided-cipher"],
        name: "ciphers",
        element: "Provided Cipher",
        doc: "The ciphers of the provider, in its order.",
        line: |own| {
            let [_, all, of @ .., settings] = own else { bail!("no cipher: {own:?}") };
            Ok(format!("⟨{}, {}, {}⟩", names(all)?, cipher(of)?, parameters(settings)?))
        },
    },
    Kind {
        of: &["provided-mac"],
        name: "macs",
        element: "Provided Code",
        doc: "The message authentication codes of the provider, in its order, each with the size that it has before anything is set.",
        line: |own| {
            let [_, all, name, size, settings] = own else { bail!("no code: {own:?}") };
            Ok(format!("⟨{}, ⟨{}, {}⟩, {}⟩", names(all)?, quoted(name), number(size)?, parameters(settings)?))
        },
    },
    Kind {
        of: &["provided-kdf"],
        name: "derivations",
        element: "Provided String",
        doc: "The key derivations of the provider, in its order.",
        line: provided,
    },
    Kind {
        of: &["provided-key"],
        name: "keys",
        element: "Provided KeyKind",
        doc: "The kinds of keys of the provider, in its order, each with the parameters that a key of it takes.",
        line: |own| {
            let [_, all, name, settings, for_new] = own else { bail!("no kind of key: {own:?}") };
            Ok(format!(
                "⟨{}, ⟨{}, {}⟩, {}⟩",
                names(all)?,
                quoted(name),
                parameters(for_new)?,
                parameters(settings)?
            ))
        },
    },
    Kind {
        of: &["provided-random"],
        name: "generators",
        element: "Provided String",
        doc: "What makes random numbers in the provider, in its order.",
        line: provided,
    },
    Kind {
        of: &["provided-decoder"],
        name: "decoders",
        element: "Provided String",
        doc: "What reads keys in the provider, in its order; in the place of a name its properties, which say from what.",
        line: provided,
    },
    Kind {
        of: &["provided-encoder"],
        name: "encoders",
        element: "Provided String",
        doc: "What writes keys in the provider, in its order; in the place of a name its properties, which say to what.",
        line: provided,
    },
    Kind {
        of: &["provided-store"],
        name: "stores",
        element: "Provided String",
        doc: "What opens an address in the provider; in the place of a name its properties.",
        line: provided,
    },
    Kind {
        of: &["provided-exchange"],
        name: "exchanges",
        element: "Provided String",
        doc: "The key exchanges of the provider, in its order.",
        line: provided,
    },
    Kind {
        of: &["provided-signature"],
        name: "signatures",
        element: "Provided String",
        doc: "The signatures of the provider, in its order.",
        line: provided,
    },
    Kind {
        of: &["provided-encryption"],
        name: "encryptions",
        element: "Provided String",
        doc: "The ciphers with a public key of the provider, in its order.",
        line: provided,
    },
    Kind {
        of: &["provided-encapsulation"],
        name: "encapsulations",
        element: "Provided String",
        doc: "The key encapsulations of the provider, in its order.",
        line: provided,
    },
    Kind {
        of: &["curve"],
        name: "curves",
        element: "Curve",
        doc: "The curves, in the order of `EC_get_builtin_curves(3)`.",
        line: |own| {
            let [_, nid, comment, nist, degree, bits, flag] = own else { bail!("no curve: {own:?}") };
            let (nid, degree, bits, flag) = (number(nid)?, number(degree)?, number(bits)?, number(flag)?);
            Ok(format!(
                // The comment's ends of lines and its tabs are in words already.
                "⟨{nid}, \"{comment}\", {}, {degree}, {bits}, {flag}⟩",
                quoted(nist)
            ))
        },
    },
    Kind {
        of: &["suite-by-itself"],
        name: "suitesByThemselves",
        element: "Suite",
        doc: "The cipher suites that a context has by itself, in its order.",
        line: suite,
    },
    Kind {
        of: &["suite"],
        name: "suites",
        element: "Suite",
        doc: "All cipher suites, in the order that `ALL:COMPLEMENTOFALL` gives.",
        line: suite,
    },
];

fn suite(own: &[&str]) -> Result<String> {
    let [_, id, name, standard, version, rest @ ..] = own else { bail!("no suite: {own:?}") };
    let numbers = rest.iter().map(|text| Ok(number(text)?.to_string())).collect::<Result<Vec<_>>>()?;
    ensure!(numbers.len() == 6, "no suite: {own:?}");
    let id = hexadecimal(id)?;
    Ok(format!("⟨{id}, {}, {}, {}, {}⟩", quoted(name), quoted(standard), quoted(version), numbers.join(", ")))
}

const ERRORS: &[Kind] = &[
    Kind {
        of: &["part"],
        name: "parts",
        element: "(Nat × String)",
        doc: "The parts of the library that an error can be of, by their numbers (`ERR_lib_error_string(3)`).",
        line: |own| {
            let [_, n, text] = own else { bail!("no part: {own:?}") };
            Ok(format!("({}, {})", number(n)?, quoted(text)))
        },
    },
    Kind {
        of: &["reason"],
        name: "reasons",
        element: "(Nat × Nat × String)",
        doc: "The reasons, each with its part and its number there (`ERR_reason_error_string(3)`); those of the part 0 are the same in every part that has no other one with the number.",
        line: |own| {
            let [_, part, n, text] = own else { bail!("no reason: {own:?}") };
            Ok(format!("({}, {}, {})", number(part)?, number(n)?, quoted(text)))
        },
    },
    Kind {
        of: &["verification"],
        name: "verifications",
        element: "(Nat × String)",
        doc: "What `X509_verify_cert_error_string(3)` says of each result of a verification.",
        line: |own| {
            let [_, n, text] = own else { bail!("no result: {own:?}") };
            Ok(format!("({}, {})", number(n)?, quoted(text)))
        },
    },
];

/// The types of the lists.
const TYPES: &str = "/-- An object (`OBJ_nid2obj(3)`): its number in this library, its short and its long name, and its identifier, which not every one has. -/
structure Object where
  nid : Nat
  short : String
  long : String
  arcs : List Nat
deriving Repr, Inhabited

/-- What a digest says of itself: the number of its object, the sizes of what comes out and of a block, its flags, and its first name. -/
structure Digest where
  nid : Nat
  size : Nat
  blockSize : Nat
  flags : Nat
  name : String
deriving Repr, Inhabited, BEq

/-- What a cipher says of itself. -/
structure Cipher where
  nid : Nat
  blockSize : Nat
  keySize : Nat
  ivSize : Nat
  flags : Nat
  name : String
deriving Repr, Inhabited, BEq

/-- What a message authentication code says of itself: its first name, and the size that it has before anything is set. -/
structure Code where
  name : String
  size : Nat
deriving Repr, Inhabited, BEq

/-- What a kind of key says of itself: its first name, and the parameters that the making of one takes. -/
structure KeyKind where
  name : String
  forNew : List (String × Nat × Nat)
deriving Repr, Inhabited, BEq

/-- What one of the older names leads to: an algorithm, or another name, with the number of what that leads to. -/
inductive Leads (α : Type) where
  | own (of : α)
  | alias (to : String) (nid : Nat)
deriving Repr, Inhabited

/-- A name that the functions know that are older than providers. -/
structure Older (α : Type) where
  name : String
  leads : Leads α
deriving Repr, Inhabited

/-- An algorithm of the provider: all its names, what it says of itself, and the parameters that it takes, each with the number of its type and how many bytes it has (`OSSL_PARAM(3)`). -/
structure Provided (α : Type) where
  names : List String
  own : α
  settings : List (String × Nat × Nat)
deriving Repr, Inhabited

/-- A curve: its number, what is said of it, NIST's name for it if it has one, the degree of its field, the bits of its order, and whether a key names it (`EC_GROUP_get_asn1_flag(3)`). -/
structure Curve where
  nid : Nat
  comment : String
  nist : String
  degree : Nat
  orderBits : Nat
  isNamed : Nat
deriving Repr, Inhabited

/-- A cipher suite of TLS: its number there, OpenSSL's name and the standard's, the first version that has it, the bits of its strength and of its key, and the numbers of its key exchange, its signature, its cipher and its digest. -/
structure Suite where
  id : Nat
  name : String
  standard : String
  version : String
  bits : Nat
  keyBits : Nat
  exchange : Nat
  signature : Nat
  cipher : Nat
  digest : Nat
deriving Repr, Inhabited

";

/// The modules, by their names, from what the release has said.
pub fn modules(said: &str) -> Result<Vec<(String, String)>> {
    let mut lines: BTreeMap<&str, Vec<Vec<&str>>> = BTreeMap::new();
    let mut order: Vec<Vec<&str>> = Vec::new();
    for line in said.lines() {
        let cells: Vec<&str> = line.split('\t').collect();
        lines.entry(cells[0]).or_default().push(cells.clone());
        order.push(cells);
    }
    let known: Vec<&str> = NAMES.iter().chain(ERRORS).flat_map(|kind| kind.of.iter().copied()).collect();
    for what in lines.keys() {
        ensure!(known.contains(what), "{SAID}: nobody reads the lines of `{what}`");
    }
    let lists = |kinds: &[Kind]| -> Result<String> {
        let mut out = String::new();
        for kind in kinds {
            let own = order.iter().filter(|cells| kind.of.contains(&cells[0]));
            let all = own.map(|cells| (kind.line)(cells)).collect::<Result<Vec<_>>>()?;
            ensure!(!all.is_empty(), "{SAID}: no line of `{}`", kind.of[0]);
            out += &list(kind, &all);
        }
        Ok(out)
    };
    let names = format!(
        "{}{TYPES}{}end NodeHost.Openssl.Gen\n",
        head("What OpenSSL calls its objects and its algorithms"),
        lists(NAMES)?
    );
    let errors =
        format!("{}{}end NodeHost.Openssl.Gen\n", head("The texts of OpenSSL's errors"), lists(ERRORS)?);
    Ok(vec![("OpensslErrors.lean".to_string(), errors), ("OpensslNames.lean".to_string(), names)])
}

fn head(what: &str) -> String {
    format!(
        "-- Generated by `cargo xtask gen node-host` from `{SAID}`. Do not edit.\n\n/-! {what}, as the pinned release gives them to who asks (spec 021 FR25). The names, the numbers and the texts are OpenSSL's: `spec-data/openssl/3.5.10/LICENSE.md`. -/\n\nset_option linter.all false\n\nnamespace NodeHost.Openssl.Gen\n\n"
    )
}

/// A list, in pieces of a hundred where it is a long one: Lean takes much longer for one large literal.
fn list(kind: &Kind, lines: &[String]) -> String {
    let (name, element) = (kind.name, kind.element);
    let parts: Vec<&[String]> = lines.chunks(100).collect();
    let mut out = String::new();
    if parts.len() > 1 {
        for (i, part) in parts.iter().enumerate() {
            writeln!(out, "def {name}{i} : List {} := [\n  {}]\n", bracketed(element), part.join(",\n  "))
                .expect("a text takes everything");
        }
    }
    let whole = match parts.len() {
        1 => format!("[\n  {}]", lines.join(",\n  ")),
        n => (0..n).map(|i| format!("{name}{i}")).collect::<Vec<_>>().join(" ++ "),
    };
    writeln!(out, "/-- {} -/\ndef {name} : List {} := {whole}\n", kind.doc, bracketed(element))
        .expect("a text takes everything");
    out
}

/// A type as an argument.
fn bracketed(element: &str) -> String {
    if element.contains(' ') && !element.starts_with('(') {
        format!("({element})")
    } else {
        element.to_string()
    }
}

fn quoted(text: &str) -> String {
    format!("\"{}\"", text.replace('\\', "\\\\").replace('"', "\\\""))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 021 FR25: a line that the release gives becomes an element, by what it is of; one that nobody reads and one with other parts are refused.
    #[test]
    fn lines_become_lists() {
        let every = [
            "object\t6\trsaEncryption\trsaEncryption\t1.2.840.113549.1.1.1",
            "object\t0\tUNDEF\tundefined\t",
            "digest\tmd4\t257\t16\t64\t0\tMD4",
            "digest-alias\tRSA-MD4\tMD4\t257",
            "cipher\taes-128-xts\t913\t1\t32\t16\t10471\tAES-128-XTS",
            "provided-digest\tSHA1|1.3.14.3.2.26\t64\t20\t64\t8\tSHA1\tssl3-ms:5:0",
            "provided-cipher\tNULL\t0\t1\t0\t0\t100000\tNULL\ttls-mac-size:2:8",
            "provided-mac\tHMAC\tHMAC\t0\tdigest:4:0|key:5:0",
            "provided-kdf\tHKDF\tHKDF\tmode:4:0",
            "provided-key\tDSA\tDSA\tmandatory-digest:4:0\ttype:4:0",
            "provided-random\tCTR-DRBG\tCTR-DRBG\tcipher:4:0",
            "provided-decoder\tDSA|DSA-old\tprovider=default,input=pem\t",
            "provided-encoder\tDSA|DSA-old\tprovider=default,output=pem\tcipher:4:0",
            "provided-store\tfile\tprovider=default\t",
            "known\t109\tDSA-old|DSA",
            "provided-exchange\tX448\tX448\t",
            "provided-signature\tED448\tED448\t",
            "provided-encryption\tRSA\tRSA\t",
            "provided-encapsulation\tRSA\tRSA\t",
            "part\t6\tdigital envelope routines",
            "reason\t6\t100\tbad decrypt",
            "verification\t0\tok",
            "curve\t704\tSECG curve over a 112 bit prime field\t\t112\t112\t1",
            "suite-by-itself\t1302\tTLS_AES_256_GCM_SHA384\tTLS_AES_256_GCM_SHA384\tTLSv1.3\t256\t256\t1063\t1064\t901\t673",
            "suite\t1302\tTLS_AES_256_GCM_SHA384\tTLS_AES_256_GCM_SHA384\tTLSv1.3\t256\t256\t1063\t1064\t901\t673",
        ];
        let made = modules(&every.join("\n")).unwrap();
        let (errors, names) = (&made[0].1, &made[1].1);
        for (text, has) in [
            (
                names,
                "  ⟨6, \"rsaEncryption\", \"rsaEncryption\", [1, 2, 840, 113549, 1, 1, 1]⟩,\n  ⟨0, \"UNDEF\", \"undefined\", []⟩]",
            ),
            (
                names,
                "def digestNames : List (Older Digest) := [\n  ⟨\"md4\", .own ⟨257, 16, 64, 0, \"MD4\"⟩⟩,\n  ⟨\"RSA-MD4\", .alias \"MD4\" 257⟩]",
            ),
            (names, "⟨\"aes-128-xts\", .own ⟨913, 1, 32, 16, 66673, \"AES-128-XTS\"⟩⟩"),
            (names, "⟨[\"SHA1\", \"1.3.14.3.2.26\"], ⟨64, 20, 64, 8, \"SHA1\"⟩, [(\"ssl3-ms\", 5, 0)]⟩"),
            (names, "⟨[\"HMAC\"], ⟨\"HMAC\", 0⟩, [(\"digest\", 4, 0), (\"key\", 5, 0)]⟩"),
            (names, "⟨[\"DSA\"], ⟨\"DSA\", [(\"type\", 4, 0)]⟩, [(\"mandatory-digest\", 4, 0)]⟩"),
            (names, "⟨[\"DSA\", \"DSA-old\"], \"provider=default,output=pem\", [(\"cipher\", 4, 0)]⟩"),
            (names, "def known : List (Nat × List String) := [\n  (109, [\"DSA-old\", \"DSA\"])]"),
            (
                names,
                "⟨4866, \"TLS_AES_256_GCM_SHA384\", \"TLS_AES_256_GCM_SHA384\", \"TLSv1.3\", 256, 256, 1063, 1064, 901, 673⟩",
            ),
            (errors, "def reasons : List (Nat × Nat × String) := [\n  (6, 100, \"bad decrypt\")]"),
        ] {
            assert!(text.contains(has), "{has} is not in {text}");
        }
        let refused = |line: &str, why: &str| {
            let text = format!("{}\n{line}", every.join("\n"));
            let said = modules(&text).unwrap_err().to_string();
            assert!(said.contains(why), "{said}");
        };
        refused("engine\tx", "nobody reads the lines of `engine`");
        refused("part\tsix\tx", "no number: six");
        refused("digest\tmd4\t257", "no digest");
        let less =
            every.iter().filter(|line| !line.starts_with("curve")).copied().collect::<Vec<_>>().join("\n");
        assert!(modules(&less).unwrap_err().to_string().contains("no line of `curve`"));
    }
}
