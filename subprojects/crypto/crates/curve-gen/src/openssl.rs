//! OpenSSL's curves, by the names that `crypto.getCurves()` of Node gives. ANSI X9.62 is not free to read, and has some of them that no other text prints.

use std::collections::BTreeMap;

use anyhow::{Context as _, Result, bail, ensure};
use versions::VersionSet;

use crate::values::hexadecimal;

/// A curve of the table `curve_list`.
pub struct Named {
    pub name: String,
    pub is_binary: bool,
    /// p, or the polynomial; a, b, x, y and the order.
    pub numbers: [String; 6],
    pub cofactor: String,
    pub seed: Option<String>,
    /// Its object identifier. The two of RFC 2409 have none.
    pub id: Option<Vec<u64>>,
}

const FILE: &str = "crypto/ec/ec_curve.c";

pub fn curves(set: &VersionSet) -> Result<Vec<Named>> {
    let path = set.directory("openssl")?.join(FILE);
    let text = std::fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))?;
    let data = data(&text)?;
    // The list without `FIPS_MODULE` is the second one.
    let start = text.rfind("curve_list[] = {").context("no list of curves")?;
    let list = &text[start..];
    let list = &list[..list.find("};").context("the list has no end")?];
    let ids = identifiers(set)?;
    let mut found: Vec<Named> = Vec::new();
    for entry in list.split("{ NID_").skip(1) {
        let (id, rest) = entry.split_once(',').context("an entry has no comma")?;
        let name = name(id);
        // Curves that have a faster method stand there twice, once for each kind of processor.
        if found.iter().any(|own| own.name == name) {
            continue;
        }
        let (_, rest) = rest.split_once("&_").context("an entry has no data")?;
        let (own, _) = rest.split_once(".h").context("an entry has no data")?;
        let of =
            data.get(own).with_context(|| format!("{id} has its data at `{own}`, which is not there"))?;
        let own = ids.get(&name.replace('_', "-")).cloned();
        ensure!(
            own.is_some() != name.starts_with("Oakley"),
            "{name} has another identifier than it should have"
        );
        found.push(Named { name, id: own, ..of.named()? });
    }
    Ok(found)
}

/// OpenSSL's short name for the identifier of a curve.
fn name(id: &str) -> String {
    match id {
        "ipsec3" => "Oakley-EC2N-3".to_string(),
        "ipsec4" => "Oakley-EC2N-4".to_string(),
        "sm2" => "SM2".to_string(),
        _ if id.starts_with("wap_") => id.replace('_', "-"),
        _ => id.trim_start_matches("X9_62_").to_string(),
    }
}

struct Data<'a> {
    is_binary: bool,
    seed: usize,
    size: usize,
    cofactor: &'a str,
    bytes: Vec<String>,
}

impl Data<'_> {
    fn named(&self) -> Result<Named> {
        let joined = |from: usize, count: usize| -> String { self.bytes[from..from + count].concat() };
        let number = |i: usize| hexadecimal(&joined(self.seed + i * self.size, self.size));
        Ok(Named {
            name: String::new(),
            is_binary: self.is_binary,
            numbers: [number(0), number(1), number(2), number(3), number(4), number(5)],
            cofactor: self.cofactor.to_string(),
            seed: (self.seed > 0).then(|| joined(0, self.seed)),
            id: None,
        })
    }
}

/// The data of all curves by the names of their variables: `{ kind, length of the seed, length of a number, cofactor }` and the bytes.
fn data(text: &str) -> Result<BTreeMap<&str, Data<'_>>> {
    let mut found = BTreeMap::new();
    for part in text.split("\n} _").skip(1) {
        let (name, rest) = part.split_once(" = {").context("a curve has no value")?;
        let (head, rest) =
            rest.split_once('{').and_then(|(_, rest)| rest.split_once('}')).context("no head")?;
        let head: Vec<&str> = head.split(',').map(str::trim).collect();
        let [kind, seed, size, cofactor] = head[..] else { bail!("the head of {name} has other parts") };
        let (_, bytes) = rest.split_once('{').context("no bytes")?;
        let (bytes, _) = bytes.split_once('}').context("the bytes have no end")?;
        let mut without = String::new();
        let mut open = bytes;
        while let Some((before, comment)) = open.split_once("/*") {
            without.push_str(before);
            open = comment.split_once("*/").context("a comment has no end")?.1;
        }
        without.push_str(open);
        let bytes: Vec<&str> = without.split(',').map(str::trim).filter(|byte| !byte.is_empty()).collect();
        let bytes = bytes
            .into_iter()
            .map(|byte| {
                let digits = byte.strip_prefix("0x");
                Ok(digits.with_context(|| format!("`{byte}` in {name} is no byte"))?.to_string())
            })
            .collect::<Result<Vec<_>>>()?;
        let own = Data {
            is_binary: match kind {
                "NID_X9_62_prime_field" => false,
                "NID_X9_62_characteristic_two_field" => true,
                _ => bail!("nobody knows the field `{kind}`"),
            },
            seed: seed.parse()?,
            size: size.parse()?,
            cofactor,
            bytes,
        };
        // P-256 and P-384 have numbers for OpenSSL's own arithmetic behind the six.
        ensure!(own.bytes.len() >= own.seed + 6 * own.size, "{name} has {} bytes", own.bytes.len());
        found.insert(name, own);
    }
    Ok(found)
}

const NAMES: &str = "crypto/objects/objects.txt";

/// The object identifiers that OpenSSL has for its curves, by their short names. `objects.txt` has a line for each object,
/// `<another object> <numbers> : <short name> : <long name>`, where the other one can be a name of a line before
/// it, or one that `!Alias` gives or `!Cname` to the object behind it. A name of a module, `X9-62_c-TwoCurve`, has that module in front.
fn identifiers(set: &VersionSet) -> Result<BTreeMap<String, Vec<u64>>> {
    let path = set.directory("openssl")?.join(NAMES);
    let text = std::fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))?;
    let mut known: BTreeMap<String, Vec<u64>> = BTreeMap::new();
    let (mut module, mut own_name) = (String::new(), None);
    // The file has both `_` and `-` in one name.
    let key = |name: &str| name.replace('_', "-");
    let numbers = |known: &BTreeMap<String, Vec<u64>>, words: &str| -> Result<Vec<u64>> {
        let mut all = Vec::new();
        for (i, word) in words.split_whitespace().enumerate() {
            match word.parse() {
                Ok(number) => all.push(number),
                Err(_) => {
                    ensure!(i == 0, "`{word}` stands behind a number");
                    all.extend(known.get(&key(word)).with_context(|| format!("nothing is called `{word}`"))?);
                }
            }
        }
        Ok(all)
    };
    for line in text.lines() {
        let line = line.split('#').next().unwrap_or_default().trim();
        let at = || format!("{NAMES}: `{line}`");
        let in_module =
            |name: &str| if module.is_empty() { key(name) } else { key(&format!("{module}-{name}")) };
        if let Some(name) = line.strip_prefix("!module ") {
            module = name.trim().to_string();
        } else if let Some(name) = line.strip_prefix("!Cname ") {
            own_name = Some(name.trim().to_string());
        } else if line.starts_with("!global") {
            module.clear();
        } else if let Some(rest) = line.strip_prefix("!Alias") {
            let (name, of) = rest.trim().split_once(char::is_whitespace).with_context(at)?;
            known.insert(in_module(name), numbers(&known, of).with_context(at)?);
        } else if let Some((of, names)) =
            line.split_once(':').filter(|(of, _)| !of.trim().is_empty() && !line.starts_with('!'))
        {
            let own = numbers(&known, of).with_context(at)?;
            let names = names.split(':').map(str::trim).filter(|name| !name.is_empty()).map(str::to_string);
            for name in names.chain(own_name.take()) {
                known.entry(key(&name)).or_insert_with(|| own.clone());
                known.entry(in_module(&name)).or_insert_with(|| own.clone());
            }
        }
    }
    Ok(known)
}
