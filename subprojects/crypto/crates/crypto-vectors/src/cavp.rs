//! NIST's vectors: the response files of the Cryptographic Algorithm Validation System.

use anyhow::{Context as _, Result, bail, ensure};
use conformance::{Case, Cause, Inputs, NO_TEST, Suite, Verdict};
use serde_json::{Value, json};

use crate::acvp::BASES;
use crate::files::{self, Found, Sorted, Use};
use crate::judge::{judge, no_result};
use crate::landing;
use crate::response::{self, Group};

pub struct Cavp;

/// What makes the cases of a file.
type Reader = fn(&File) -> Result<Vec<Case>>;

/// Who reads the files of a directory whose names end so.
const READ: &[(&str, &str, Reader)] = &[
    ("sha-bytes/", ".rsp", digests),
    ("sha-bytes/", "Monte.txt", steps),
    ("sha-bits/", ".rsp", digests),
    ("sha-bits/", "Monte.txt", steps),
    ("sha3-bytes/", ".rsp", digests),
    ("sha3-bits/", ".rsp", digests),
    ("shake-bytes/", ".rsp", outputs),
    ("shake-bits/", ".rsp", outputs),
    ("hmac/", ".rsp", macs),
    ("aes-kat/", ".rsp", aes),
    ("aes-mmt/", ".rsp", aes),
    ("aes-mct/", ".rsp", aes),
    ("gcm/", ".rsp", gcm),
    ("kw/", ".txt", key_wrap),
    ("ccm/", ".rsp", ccm),
    ("cmac/", ".rsp", cmac),
    ("tdes-kat/", ".rsp", tdes),
    ("tdes-mmt/", ".rsp", tdes),
    ("tdes-mct/", ".rsp", tdes),
    ("xts/", ".rsp", xts),
    ("ecdsa/", "KeyPair.rsp", ec_key_pairs),
    ("ecdsa/", "PKV.rsp", ec_public_keys),
    ("ecdsa/", "SigGen.txt", ecdsa_signatures),
    ("ecdsa/", "SigGen_TruncatedSHAs.txt", ecdsa_signatures),
    ("ecdsa/", "SigGen.rsp", ecdsa_verify),
    ("ecdsa/", "SigGen_TruncatedSHAs.rsp", ecdsa_verify),
    ("ecdsa/", "SigVer.rsp", ecdsa_verify),
    ("ecdsa/", "SigVer_TruncatedSHAs.rsp", ecdsa_verify),
    ("ecccdh/", ".txt", ecc_cdh),
    ("rsa/", "KeyGen_186-3.rsp", rsa_keys),
    ("rsa/", "KeyGen_186-3_TruncatedSHAs.rsp", rsa_keys),
    ("rsa/", "KeyGen_RandomProbablyPrime3_3.rsp", rsa_keys),
    ("rsa-186-2/", "KeyGenRSA.rsp", rsa_keys),
    ("rsa/", "KeyGen_186-3_RandomProbablyPrime3_3_KAT.txt", rsa_probable_primes),
    ("rsa/SigGen931", ".txt", rsa_x931_signatures),
    ("rsa-186-2/SigGenRSA", ".txt", rsa_x931_signatures),
    ("rsa/SigGen931", ".rsp", rsa_x931_verify),
    ("rsa-186-2/SigGenRSA", ".rsp", rsa_x931_verify),
    ("rsa/SigVer931", ".rsp", rsa_x931_verify),
    ("rsa-186-2/SigVer931", ".txt", rsa_x931_verify),
    ("rsa-186-2/SigVerRSA", ".rsp", rsa_x931_verify),
    ("rsa/SigGen15", ".txt", rsa_pkcs1_signatures),
    ("rsa-186-2/SigGen15", ".txt", rsa_pkcs1_signatures),
    ("rsa/SigGen15", ".rsp", rsa_pkcs1_verify),
    ("rsa-186-2/SigGen15", ".rsp", rsa_pkcs1_verify),
    ("rsa/SigVer15", ".rsp", rsa_pkcs1_verify),
    ("rsa-186-2/SigVer15", ".rsp", rsa_pkcs1_verify),
    ("rsa-186-2/SigVer15", ".txt", rsa_pkcs1_verify),
    ("rsa/SigGenPSS", ".txt", rsa_pss_signatures),
    ("rsa-186-2/SigGenPSS", ".txt", rsa_pss_signatures),
    ("rsa/SigGenPSS", ".rsp", rsa_pss_verify),
    ("rsa-186-2/SigGenPSS", ".rsp", rsa_pss_verify),
    ("rsa/SigVerPSS", ".rsp", rsa_pss_verify),
    ("rsa-186-2/SigVerPSS", ".rsp", rsa_pss_verify),
];

/// The files without a reader, by a directory and what stands in the name after it, and why, with what leaves them out for good. The first
/// line that fits counts, before `READ`.
const LEFT_OUT: &[(&str, &str, &str, Option<&str>)] = &[
    ("", "Readme", "it says what the files are", Some(NO_TEST)),
    ("", "readme", "it says what the files are", Some(NO_TEST)),
    ("aes-kat/", ".html", "it says what the files are", Some(NO_TEST)),
    (
        "ccm/",
        ".txt",
        "it has what the file of the same name with `.rsp` has, without the answers",
        Some(NO_TEST),
    ),
    ("tdes-", "TCBCI", INTERLEAVED, Some("spec 063 DEC-3")),
    ("tdes-", "TOFBI", INTERLEAVED, Some("spec 063 DEC-3")),
    ("tdes-", "TCFBP", INTERLEAVED, Some("spec 063 DEC-3")),
    ("kw/", "TKW_", "nothing in scope wraps keys with Triple DES as SP 800-38F does", Some("spec 063 DEC-3")),
];

const INTERLEAVED: &str = "nothing in scope has the interleaved and pipelined modes of Triple DES";

fn what(name: &str) -> Option<Use<Reader>> {
    let fits = |start: &str, part: &str| name.strip_prefix(start).is_some_and(|rest| rest.contains(part));
    if let Some((_, _, why, by)) = LEFT_OUT.iter().find(|(start, part, ..)| fits(start, part)) {
        return Some(Use::LeftOut(why, *by));
    }
    let reads = |(start, end, _): &&(&str, &str, Reader)| name.starts_with(start) && name.ends_with(end);
    READ.iter().find(reads).map(|(_, _, reader)| Use::Read(*reader))
}

/// The files of the two inputs that there are of the system.
fn sorted(inputs: &Inputs) -> Result<Sorted<Reader>> {
    let mut all = files::sort(inputs.directory("cavp")?, what)?;
    let more = files::sort(inputs.directory("cavp-ciphers")?, what)?;
    all.read.extend(more.read);
    all.left_out.extend(more.left_out);
    Ok(all)
}

impl Suite for Cavp {
    fn name(&self) -> &str {
        "cavp"
    }

    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        let mut cases = Vec::new();
        for found in sorted(inputs)?.read {
            let file = File::read(&found)?;
            cases.extend((found.reader)(&file).with_context(|| format!("in {}", found.name))?);
        }
        Ok(cases)
    }

    fn of_a_landing<'a>(&self, cases: Vec<&'a Case>) -> Vec<&'a Case> {
        landing::some(cases)
    }

    fn judge(&self, case: &Case, answer: &Value) -> Verdict {
        judge(&case.expected, answer)
    }

    fn left_out(&self, inputs: &Inputs) -> Result<Vec<(String, Cause)>> {
        Ok(sorted(inputs)?.left_out)
    }
}

/// A response file.
struct File {
    /// The directory and the file's name without its ending: how the cases of the file are called.
    id: String,
    name: String,
    groups: Vec<Group>,
    comments: Vec<String>,
}

impl File {
    fn read(found: &Found<Reader>) -> Result<File> {
        let directory = found.name.split('/').next().unwrap_or_default();
        let name = found.path.file_stem().and_then(|name| name.to_str()).context("a file without a name")?;
        let (groups, comments) = response::read(&found.path)?;
        ensure!(!groups.is_empty(), "nothing in {}", found.name);
        Ok(File { id: format!("{directory}/{name}"), name: name.to_string(), groups, comments })
    }

    /// The case of a number.
    fn case(&self, i: usize, request: Value, expected: Value) -> Case {
        Case { id: format!("{}/{i}", self.id), request, expected }
    }
}

/// The hash function that a file is named for, as `SHA512_224LongMsg`.
fn hash(name: &str) -> Result<&'static str> {
    let names = [
        ("SHA1", "SHA-1"),
        ("SHA224", "SHA-224"),
        ("SHA256", "SHA-256"),
        ("SHA384", "SHA-384"),
        ("SHA512_224", "SHA-512/224"),
        ("SHA512_256", "SHA-512/256"),
        ("SHA512224", "SHA-512/224"),
        ("SHA512256", "SHA-512/256"),
        ("SHA512", "SHA-512"),
        ("SHA3_224", "SHA3-224"),
        ("SHA3_256", "SHA3-256"),
        ("SHA3_384", "SHA3-384"),
        ("SHA3_512", "SHA3-512"),
    ];
    let found = names.iter().find(|(start, _)| name.starts_with(start));
    found.map(|(_, name)| *name).with_context(|| format!("which hash function is `{name}`?"))
}

/// Messages and their digests, and digests of digests (SHAVS, 6; SHA3VS, 6.2).
fn digests(file: &File) -> Result<Vec<Case>> {
    let hash = hash(&file.name)?;
    let mut cases = Vec::new();
    if file.name.ends_with("Monte") {
        let mut seed = file.groups[0].get("Seed")?;
        for (i, group) in file.groups[1..].iter().enumerate() {
            let digest = group.get("MD")?;
            let request = json!({ "op": "digest chain", "hash": hash, "seed": seed });
            cases.push(file.case(i, request, json!({ "digest": digest })));
            seed = digest;
        }
        ensure!(cases.len() == 100, "{} checkpoints", cases.len());
    } else {
        for (i, group) in file.groups.iter().enumerate() {
            let length = group.number("Len")?;
            let request =
                json!({ "op": "digest", "hash": hash, "message": group.get("Msg")?, "length": length });
            cases.push(file.case(i, request, json!({ "digest": group.get("MD")? })));
        }
    }
    Ok(cases)
}

/// Some of the steps before the first checkpoints of the file with the same name: a message and its digest each.
fn steps(file: &File) -> Result<Vec<Case>> {
    let hash = hash(&file.name)?;
    let steps = file.groups.iter().filter(|group| group.has("MDi")).enumerate();
    let case = |(i, group): (usize, &Group)| -> Result<Case> {
        let request = json!({ "op": "digest", "hash": hash, "message": group.get("M")? });
        let mut case = file.case(i, request, json!({ "digest": group.get("MDi")? }));
        case.id = format!("{}-steps/{i}", file.id);
        Ok(case)
    };
    steps.map(case).collect()
}

/// The rightmost 16 bits of an output, as a number.
fn last_16_bits(hex: &str) -> Result<usize> {
    let last = hex.get(hex.len().saturating_sub(4)..).context("an output that is no hexadecimal number")?;
    Ok(usize::from_str_radix(last, 16)?)
}

/// Messages and outputs of any length (SHA3VS, 6.3).
fn outputs(file: &File) -> Result<Vec<Case>> {
    let function = if file.name.starts_with("SHAKE128") { "SHAKE128" } else { "SHAKE256" };
    let mut cases = Vec::new();
    if file.name.ends_with("Monte") {
        let least = file.groups[0].section("Minimum Output Length (bits)")?.parse::<usize>()?.div_ceil(8);
        let most = file.groups[0].section("Maximum Output Length (bits)")?.parse::<usize>()? / 8;
        let mut previous = file.groups[0].get("Msg")?;
        let mut size = most;
        for (i, group) in file.groups[1..].iter().enumerate() {
            let output = group.get("Output")?;
            let request = json!({ "op": "xof chain", "function": function, "seed": previous, "size": size,
                                  "least": least, "most": most });
            cases.push(file.case(i, request, json!({ "output": output })));
            previous = output;
            size = least + last_16_bits(output)? % (most - least + 1);
        }
        ensure!(cases.len() == 100, "{} checkpoints", cases.len());
        return Ok(cases);
    }
    for (i, group) in file.groups.iter().enumerate() {
        let bits =
            if group.has("Outputlen") { group.get("Outputlen")? } else { group.section("Outputlen")? };
        let bits: usize = bits.parse()?;
        let message = group.get("Msg")?;
        let length =
            if group.has("Len") { group.number("Len")? } else { group.section("Input Length")?.parse()? };
        let request =
            json!({ "op": "xof", "function": function, "message": message, "length": length, "bits": bits });
        let expected = json!({ "output": group.get("Output")? });
        // Whole bytes are asked once more with the message and the output in pieces: of one byte, of a block and a byte beside it, of none.
        if file.name.starts_with("SHAKE") && length % 8 == 0 && bits % 8 == 0 {
            let mut cut = request.clone();
            cut["pieces"] = [json!([1]), json!([136, 1, 0, 168]), json!([7, 0, 31])][i % 3].clone();
            let mut case = file.case(i, cut, expected.clone());
            case.id += "/pieces";
            cases.push(case);
        }
        cases.push(file.case(i, request, expected));
    }
    Ok(cases)
}

/// Keys, texts and their codes, of which only the first bytes are given (HMACVS, 5).
fn macs(file: &File) -> Result<Vec<Case>> {
    let mut cases = Vec::new();
    for (i, group) in file.groups.iter().enumerate() {
        let hash = match group.section("L")? {
            "20" => "SHA-1",
            "28" => "SHA-224",
            "32" => "SHA-256",
            "48" => "SHA-384",
            "64" => "SHA-512",
            other => bail!("which hash function has digests of {other} bytes?"),
        };
        let request = json!({ "op": "hmac", "hash": hash, "key": group.get("Key")?, "text": group.get("Msg")?,
                              "bits": 8 * group.number("Tlen")? });
        cases.push(file.case(i, request, json!({ "mac": group.get("Mac")? })));
    }
    Ok(cases)
}

/// Blocks one by one and in CBC mode, encrypted and decrypted: known answers, longer texts, and the last text of 1,000
/// (AESAVS, 6).
fn aes(file: &File) -> Result<Vec<Case>> {
    let is_chain = file.name.contains("MCT");
    let mut cases = Vec::new();
    for (i, group) in file.groups.iter().enumerate() {
        let decrypt = match (group.is_under("ENCRYPT"), group.is_under("DECRYPT")) {
            (true, false) => false,
            (false, true) => true,
            _ => bail!("neither encryption nor decryption: {:?}", group.sections),
        };
        let (from, to) = if decrypt { ("CIPHERTEXT", "PLAINTEXT") } else { ("PLAINTEXT", "CIPHERTEXT") };
        if ["CFB", "OFB"].iter().any(|mode| file.name.starts_with(mode)) {
            let request =
                chained(file, "aes", group.get("KEY")?, group, from, decrypt, is_chain.then_some(1000))?;
            cases.push(file.case(i, request, json!({ "text": bits_of(file, group.get(to)?)?.0 })));
            continue;
        }
        let mut request =
            json!({ "op": "aes", "key": group.get("KEY")?, "text": group.get(from)?, "decrypt": decrypt });
        if file.name.starts_with("CBC") {
            request["op"] = json!("aes-cbc");
            request["iv"] = json!(group.get("IV")?);
        } else {
            ensure!(file.name.starts_with("ECB"), "which mode is `{}`?", file.name);
        }
        if is_chain {
            request["op"] = json!("aes chain");
        }
        cases.push(file.case(i, request, json!({ "text": group.get(to)? })));
    }
    Ok(cases)
}

/// Authenticated encryption, and decryption of texts of which some are not authentic (GCMVS, 6).
fn gcm(file: &File) -> Result<Vec<Case>> {
    let decrypt = file.name.starts_with("gcmDecrypt");
    let mut cases = Vec::new();
    for (i, group) in file.groups.iter().enumerate() {
        let size = group.section("Taglen")?.parse::<usize>()? / 8;
        let mut request = json!({ "op": "aes-gcm", "key": group.get("Key")?, "iv": group.get("IV")?,
                                  "aad": group.get("AAD")?, "tag size": size, "decrypt": decrypt });
        let expected = if decrypt {
            request["text"] = json!(group.get("CT")?);
            request["tag"] = json!(group.get("Tag")?);
            if group.has("FAIL") { no_result() } else { json!({ "text": group.get("PT")? }) }
        } else {
            request["text"] = json!(group.get("PT")?);
            json!({ "text": group.get("CT")?, "tag": group.get("Tag")? })
        };
        cases.push(file.case(i, request, expected));
    }
    Ok(cases)
}

/// Key wrap, with the cipher and with its inverse as the function that wraps (KWVS, 6).
fn key_wrap(file: &File) -> Result<Vec<Case>> {
    let padded = file.name.starts_with("KWP_");
    let decrypt = file.name.contains("_AD_");
    let inverse = file.name.ends_with("_inv");
    let mut cases = Vec::new();
    for (i, group) in file.groups.iter().enumerate() {
        let (from, to) = if decrypt { ("C", "P") } else { ("P", "C") };
        let mut request = json!({ "op": "aes-kw", "key": group.get("K")?, "text": group.get(from)?, "decrypt": decrypt,
                              "inverse": inverse });
        if padded {
            request["op"] = json!("wide cipher");
            request["cipher"] = json!("aes");
            request["mode"] = json!("wrap padded");
        }
        let expected = if group.has("FAIL") { no_result() } else { json!({ "text": group.get(to)? }) };
        cases.push(file.case(i, request, expected));
    }
    Ok(cases)
}

/// A text and how many bits it has: in the files of CFB with segments of one bit each digit is a bit.
fn bits_of(file: &File, text: &str) -> Result<(String, usize)> {
    if !file.name.contains("CFB1") || file.name.contains("CFB128") {
        return Ok((text.to_string(), 4 * text.len()));
    }
    ensure!(text.bytes().all(|b| b == b'0' || b == b'1'), "`{text}` are no bits");
    let bytes = text.as_bytes().chunks(8).map(|bits| {
        let byte = bits.iter().enumerate().map(|(i, bit)| (bit - b'0') << (7 - i)).sum::<u8>();
        format!("{byte:02x}")
    });
    Ok((bytes.collect(), text.len()))
}

/// What a file asks of a mode that chains: a text, or the last of `count` of them, one made of the other.
fn chained(
    file: &File,
    cipher: &str,
    key: &str,
    group: &Group,
    from: &str,
    decrypt: bool,
    count: Option<usize>,
) -> Result<Value> {
    let name = file.name.trim_start_matches('T');
    let modes = [
        ("ECB", "ecb", 0),
        ("CBC", "cbc", 0),
        ("OFB", "ofb", 0),
        ("CFB128", "cfb", 128),
        ("CFB64", "cfb", 64),
        ("CFB8", "cfb", 8),
        ("CFB1", "cfb", 1),
    ];
    let (_, mode, segment) = modes
        .iter()
        .find(|(start, ..)| name.starts_with(start))
        .with_context(|| format!("which mode is `{name}`?"))?;
    let (text, length) = bits_of(file, group.get(from)?)?;
    let mut request = json!({ "op": if count.is_some() { "cipher chain" } else { "block cipher" }, "cipher": cipher, "mode": mode, "key": key,
                              "text": text, "length": length, "decrypt": decrypt });
    if *mode != "ecb" {
        request["iv"] = json!(group.get("IV")?);
    }
    if *segment > 0 {
        request["segment"] = json!(segment);
    }
    if let Some(count) = count {
        request["count"] = json!(count);
        // In the tests of Triple DES that decrypt, and in those of OFB, the next text is another one than in those of AES (TDESVS, 5).
        request["takes the last"] = json!(cipher != "aes" && (decrypt || *mode == "ofb"));
    }
    Ok(request)
}

/// The key of a group of Triple DES: three of eight bytes, or one that is all three.
fn tdes_key(group: &Group) -> Result<String> {
    if group.has("KEYs") {
        return Ok(group.get("KEYs")?.repeat(3));
    }
    let own = |upper: &str, lower: &str| {
        group.get(if group.has(upper) { upper } else { lower }).map(str::to_string)
    };
    Ok(own("KEY1", "Key1")? + &own("KEY2", "Key2")? + &own("KEY3", "Key3")?)
}

/// Triple DES in the modes that chain (TDESVS, 3 to 5): a checkpoint is the last of 10,000.
fn tdes(file: &File) -> Result<Vec<Case>> {
    let mut cases = Vec::new();
    for (i, group) in file.groups.iter().enumerate() {
        let decrypt = match (group.is_under("ENCRYPT"), group.is_under("DECRYPT")) {
            (true, false) => false,
            (false, true) => true,
            _ => bail!("neither encryption nor decryption: {:?}", group.sections),
        };
        let (from, to) = if decrypt { ("CIPHERTEXT", "PLAINTEXT") } else { ("PLAINTEXT", "CIPHERTEXT") };
        let count = file.name.contains("Monte").then_some(10_000);
        let request = chained(file, "des-ede3", &tdes_key(group)?, group, from, decrypt, count)?;
        cases.push(file.case(i, request, json!({ "text": bits_of(file, group.get(to)?)?.0 })));
    }
    Ok(cases)
}

/// CCM (CCMVS, 6). A key and a nonce can stand in a group of their own before those that they are for.
fn ccm(file: &File) -> Result<Vec<Case>> {
    let mut cases = Vec::new();
    let mut shared = std::collections::BTreeMap::new();
    for (i, group) in file.groups.iter().enumerate() {
        if !group.has("Payload") && !group.has("CT") {
            shared.extend(group.values.clone());
            continue;
        }
        let own = |name: &str| -> Result<&str> {
            let value = group.values.get(name).or_else(|| shared.get(name)).map(String::as_str);
            value.with_context(|| format!("a group has no `{name}`"))
        };
        // `[Alen = 0, Plen = 0, Nlen = 7, Tlen = 4]` is a section with four values.
        let size = |name: &str| -> Result<usize> {
            let listed = group
                .sections
                .iter()
                .flat_map(|section| section.split(','))
                .filter_map(|part| part.split_once('='));
            let found =
                listed.filter(|(own, _)| own.trim() == name).map(|(_, value)| value.trim()).next_back();
            Ok(found.map_or_else(|| own(name), Ok)?.parse::<usize>()?)
        };
        let (aad, text, tag) = (size("Alen")?, size("Plen")?, size("Tlen")?);
        // A string of no byte is written as `00`.
        let cut = |value: &str, size: usize| {
            value.get(..2 * size).map(str::to_string).context("a string that is too short")
        };
        let (sealed, all) = (own("CT")?, 2 * (text + tag));
        ensure!(sealed.len() == all, "a ciphertext of {} digits, where {all} were expected", sealed.len());
        let mut request = json!({ "op": "wide cipher", "cipher": "aes", "mode": "ccm", "key": own("Key")?, "iv": own("Nonce")?,
                                  "aad": cut(own("Adata")?, aad)?, "tag size": tag, "text": &sealed[..2 * text], "tag": &sealed[2 * text..],
                                  "decrypt": true });
        let is_right = match group.values.get("Result").map(String::as_str) {
            None | Some("Pass") => true,
            Some("Fail") => false,
            Some(other) => bail!("a result `{other}`"),
        };
        if !is_right {
            cases.push(file.case(i, request, no_result()));
            continue;
        }
        let plain = cut(own("Payload")?, text)?;
        cases.push(file.case(i, request.clone(), json!({ "text": plain })));
        request["decrypt"] = json!(false);
        request["text"] = json!(plain);
        let mut case =
            file.case(i, request, json!({ "text": &sealed[..2 * text], "tag": &sealed[2 * text..] }));
        case.id += "/encrypt";
        cases.push(case);
    }
    Ok(cases)
}

/// CMAC with AES and with Triple DES (CMACVS, 6).
fn cmac(file: &File) -> Result<Vec<Case>> {
    let verify = file.name.starts_with("CMACVer");
    let is_aes = file.name.contains("AES");
    let mut cases = Vec::new();
    for (i, group) in file.groups.iter().enumerate() {
        let (bytes, tag) = (group.number("Mlen")?, group.number("Tlen")?);
        let message = group.get("Msg")?.get(..2 * bytes).context("a message that is too short")?;
        let key = if is_aes { group.get("Key")?.to_string() } else { tdes_key(group)? };
        let mut request = json!({ "op": "cmac", "cipher": if is_aes { "aes" } else { "des-ede3" }, "key": key, "message": message, "bits": 8 * tag });
        let mac = group.get("Mac")?;
        let expected = if verify {
            request["op"] = json!("cmac verify");
            request["mac"] = json!(mac);
            json!({ "valid": group.get("Result")?.starts_with('P') })
        } else {
            json!({ "mac": mac })
        };
        cases.push(file.case(i, request, expected));
    }
    Ok(cases)
}

/// Data units of XTS (XTSVS, 5), whose tweak value is a string of 16 bytes or the number of the data unit.
fn xts(file: &File) -> Result<Vec<Case>> {
    let by_number = file.groups.iter().all(|group| group.has("DataUnitSeqNumber"));
    let mut cases = Vec::new();
    for (i, group) in file.groups.iter().enumerate() {
        let decrypt = group.is_under("DECRYPT");
        ensure!(decrypt != group.is_under("ENCRYPT"), "neither encryption nor decryption");
        let iv = if by_number {
            let number = group.number("DataUnitSeqNumber")? as u128;
            number.to_le_bytes().iter().map(|byte| format!("{byte:02x}")).collect()
        } else {
            group.get("i")?.to_string()
        };
        let (from, to) = if decrypt { ("CT", "PT") } else { ("PT", "CT") };
        let request = json!({ "op": "xts", "cipher": "aes", "key": group.get("Key")?, "iv": iv, "text": group.get(from)?,
                              "length": group.number("DataUnitLen")?, "decrypt": decrypt });
        let mut case = file.case(i, request, json!({ "text": group.get(to)? }));
        // Two directories have files of the same names.
        case.id = format!("xts/{}/{}/{i}", if by_number { "number" } else { "string" }, file.name);
        cases.push(case);
    }
    Ok(cases)
}

/// A number in hexadecimal digits, as the runner answers it: without zeros in front.
pub fn number(hex: &str) -> String {
    let digits = hex.trim_start_matches('0').to_ascii_lowercase();
    if digits.is_empty() { "0".to_string() } else { digits }
}

/// Hexadecimal digits in pairs, as the runner reads bytes: one zero in front of an odd number of them.
pub fn even(hex: &str) -> String {
    if hex.len() % 2 == 1 { format!("0{hex}") } else { hex.to_string() }
}

/// The groups of a file of ECDSA. Some files have a line that lists their sections before the first one, without `#` and
/// without `=`: it is no group. Any other group outside a section is an error.
fn ecdsa_groups(file: &File) -> Result<Vec<&Group>> {
    let mut groups = Vec::new();
    for group in &file.groups {
        if group.sections.is_empty() {
            let is_list = group.values.len() == 1
                && group.values.iter().all(|(name, value)| value.is_empty() && name.contains(",SHA-"));
            ensure!(is_list, "a group outside a section: {:?}", group.values);
        } else {
            groups.push(group);
        }
    }
    Ok(groups)
}

/// The curve and the hash function of a group of NIST's files of ECDSA, from a section such as `P-256,SHA-512224`.
fn curve_and_hash(group: &Group) -> Result<(&str, Option<&'static str>)> {
    let section = group.sections.first().context("no section with the curve")?;
    let (curve, hash) = match section.split_once(',') {
        Some((curve, hash)) => (curve, Some(hash)),
        None => (section.as_str(), None),
    };
    let hash = match hash {
        None => None,
        Some("SHA-1") => Some("SHA-1"),
        Some("SHA-224") => Some("SHA-224"),
        Some("SHA-256") => Some("SHA-256"),
        Some("SHA-384") => Some("SHA-384"),
        Some("SHA-512") => Some("SHA-512"),
        Some("SHA-512224") => Some("SHA-512/224"),
        Some("SHA-512256") => Some("SHA-512/256"),
        Some(other) => bail!("which hash function is `{other}`?"),
    };
    Ok((curve, hash))
}

/// The public keys of private keys (FIPS 186-4, B.4.2).
fn ec_key_pairs(file: &File) -> Result<Vec<Case>> {
    let mut cases = Vec::new();
    for (i, group) in ecdsa_groups(file)?.into_iter().filter(|group| group.has("d")).enumerate() {
        let (curve, _) = curve_and_hash(group)?;
        let request = json!({ "op": "ec public key", "curve": curve, "d": even(group.get("d")?) });
        let expected = json!({ "x": number(group.get("Qx")?), "y": number(group.get("Qy")?) });
        cases.push(file.case(i, request, expected));
    }
    Ok(cases)
}

/// Whether public keys are valid (SEC 1, 3.2.2.1), as `Result` says: P, or F with why.
fn ec_public_keys(file: &File) -> Result<Vec<Case>> {
    let mut cases = Vec::new();
    for (i, group) in ecdsa_groups(file)?.into_iter().enumerate() {
        let (curve, _) = curve_and_hash(group)?;
        let request = json!({ "op": "ec check", "curve": curve, "x": even(group.get("Qx")?), "y": even(group.get("Qy")?) });
        cases.push(file.case(i, request, json!({ "valid": passes(group)? })));
    }
    Ok(cases)
}

/// Whether `Result` says that a test passes.
fn passes(group: &Group) -> Result<bool> {
    match group.get("Result")?.chars().next() {
        Some('P') => Ok(true),
        Some('F') => Ok(false),
        _ => bail!("a result {:?}", group.get("Result")?),
    }
}

/// Signatures with the private key and the number k that the file gives (FIPS 186-5, 6.4.1).
fn ecdsa_signatures(file: &File) -> Result<Vec<Case>> {
    let mut cases = Vec::new();
    for (i, group) in ecdsa_groups(file)?.into_iter().enumerate() {
        let (curve, hash) = curve_and_hash(group)?;
        let request = json!({ "op": "ecdsa sign", "curve": curve, "hash": hash.context("no hash function")?,
                              "d": even(group.get("d")?), "k": even(group.get("k")?), "message": group.get("Msg")? });
        cases.push(file.case(
            i,
            request,
            json!({ "r": number(group.get("R")?), "s": number(group.get("S")?) }),
        ));
    }
    Ok(cases)
}

/// Whether signatures are right (FIPS 186-5, 6.4.2): those of the files of signing all are, the others say so in `Result`.
fn ecdsa_verify(file: &File) -> Result<Vec<Case>> {
    let mut cases = Vec::new();
    for (i, group) in ecdsa_groups(file)?.into_iter().enumerate() {
        let (curve, hash) = curve_and_hash(group)?;
        let request = json!({ "op": "ecdsa verify", "curve": curve, "hash": hash.context("no hash function")?,
                              "x": even(group.get("Qx")?), "y": even(group.get("Qy")?), "message": group.get("Msg")?,
                              "r": even(group.get("R")?), "s": even(group.get("S")?) });
        let valid = if group.has("Result") { passes(group)? } else { true };
        let mut case = file.case(i, request, json!({ "valid": valid }));
        // The signatures of the files of signing are those of the files of the same name with `k`, which `ecdsa_signatures`
        // reads.
        if file.name.starts_with("SigGen") {
            case.id = format!("{}/verify", case.id);
        }
        cases.push(case);
    }
    Ok(cases)
}

/// Shared secrets of ECDH (SEC 1, 3.3.1), and the public keys of the private keys that compute them.
fn ecc_cdh(file: &File) -> Result<Vec<Case>> {
    let mut cases = Vec::new();
    for (i, group) in ecdsa_groups(file)?.into_iter().enumerate() {
        let (curve, _) = curve_and_hash(group)?;
        let d = even(group.get("dIUT")?);
        let request = json!({ "op": "ecdh", "curve": curve, "d": d, "x": even(group.get("QCAVSx")?),
                              "y": even(group.get("QCAVSy")?) });
        cases.push(file.case(i, request, json!({ "secret": group.get("ZIUT")?.to_ascii_lowercase() })));
        let request = json!({ "op": "ec public key", "curve": curve, "d": d });
        let expected = json!({ "x": number(group.get("QIUTx")?), "y": number(group.get("QIUTy")?) });
        let mut case = file.case(i, request, expected);
        case.id = format!("{}/public", case.id);
        cases.push(case);
    }
    Ok(cases)
}

/// Keys of RSA from their primes and e (RFC 8017, 3.2): n = p q, and d = 1/e modulo λ(n).
fn rsa_keys(file: &File) -> Result<Vec<Case>> {
    let mut cases = Vec::new();
    for (i, group) in file.groups.iter().enumerate() {
        if let Some(own) = rsa_primes(file, i, group)? {
            cases.push(own);
        }
        let request = json!({ "op": "rsa key", "p": even(group.get("p")?), "q": even(group.get("q")?),
                              "e": even(group.get("e")?) });
        cases.push(file.case(
            i,
            request,
            json!({ "n": number(group.get("n")?), "d": number(group.get("d")?) }),
        ));
    }
    Ok(cases)
}

/// How the primes of a key were made, where the file has the seed or the numbers of the generator (FIPS 186-4, B.3.2 and B.3.4 to B.3.6). Each key is asked for twice: for what it is, and for where its primes come from.
fn rsa_primes(file: &File, i: usize, group: &Group) -> Result<Option<Case>> {
    let Ok(name) = group.section("PrimeMethod") else { return Ok(None) };
    let (method, draws): (_, &[&str]) = match name {
        "ProvRP" => ("provable", &[]),
        "ProvPC" => ("provable with provable divisors", &[]),
        "BothPC" => ("probable with provable divisors", &["Xp", "Xq"]),
        "ProbPC" => ("probable with probable divisors", &["Xp1", "Xp2", "Xp", "Xq1", "Xq2", "Xq"]),
        // These have the primes and not the numbers that they were drawn from.
        "Probable Random Primes" => return Ok(None),
        other => bail!("which method is `{other}`?"),
    };
    let mut request = json!({ "op": "rsa primes", "method": method, "bits": group.section("mod")?.parse::<u64>()?, "e": even(group.get("e")?), "bases": BASES, "trial division": 2_000 });
    if let Ok(seed) = group.get("seed") {
        request["seed"] = json!(seed);
        request["hash"] = json!(hash(group.section("hash")?)?);
    }
    if method.ends_with("divisors") {
        let lengths = ["bitlen1", "bitlen2", "bitlen3", "bitlen4"].map(|name| group.number(name));
        request["lengths"] = json!(lengths.into_iter().collect::<Result<Vec<_>>>()?);
        // Some are a bit beyond those of the table: 495 bits for two divisors where at most 494 are allowed, and 169 for one where more than 170 are (FIPS 186-4, B.3.1, table B.1).
        request["any lengths"] = json!(true);
    }
    if name == "ProbPC" {
        // The numbers that the auxiliary primes come from can begin with zeros here (docs/open-points.md).
        request["any first bit"] = json!(true);
    }
    request["draws"] =
        json!(draws.iter().map(|name| Ok(even(group.get(name)?))).collect::<Result<Vec<_>>>()?);
    let mut case =
        file.case(i, request, json!({ "p": number(group.get("p")?), "q": number(group.get("q")?) }));
    case.id = format!("{}/primes", case.id);
    Ok(Some(case))
}

/// Whether two numbers of the generator give the primes of a key at once (FIPS 186-4, B.3.3). Where the first is none, the file has 0 for the second, and for a wrong one what went wrong in `Result`.
fn rsa_probable_primes(file: &File) -> Result<Vec<Case>> {
    let mut cases = Vec::new();
    for (i, group) in file.groups.iter().enumerate() {
        let (p, q) = (group.get("prandom")?, group.get("qrandom")?);
        let request = json!({ "op": "rsa primes", "method": "probable", "bits": group.section("mod")?.parse::<u64>()?, "e": even(group.get("e")?),
                              "bases": BASES, "trial division": 2_000, "draws": [even(p), even(q)] });
        let expected = if passes(group)? { json!({ "p": number(p), "q": number(q) }) } else { no_result() };
        cases.push(file.case(i, request, expected));
    }
    Ok(cases)
}

/// Signatures with the padding of X9.31 (FIPS 186-4, 5.4), with the private exponent.
fn rsa_x931_signatures(file: &File) -> Result<Vec<Case>> {
    let mut cases = Vec::new();
    for (i, s) in rsa_signatures(file)?.into_iter().enumerate() {
        let request = json!({ "op": "rsa x931 sign", "n": even(s.n), "d": even(s.d.context("no private exponent")?), "hash": s.hash, "message": s.message()? });
        cases.push(file.case(i, request, json!({ "signature": s.signature()? })));
    }
    Ok(cases)
}

/// Whether signatures with the padding of X9.31 are right.
fn rsa_x931_verify(file: &File) -> Result<Vec<Case>> {
    let mut cases = Vec::new();
    for (i, s) in rsa_signatures(file)?.into_iter().enumerate() {
        let request = json!({ "op": "rsa x931 verify", "n": even(s.n), "e": even(s.e), "hash": s.hash, "message": s.message()?, "signature": s.signature()? });
        cases.push(rsa_verified(file, i, request, s.result)?);
    }
    Ok(cases)
}

/// A signature of RSA with its key. `n` stands above the signatures of a section; `e` and `d` stand there too, or with each
/// signature, or with the first one for all of the section.
struct RsaSignature<'a> {
    n: &'a str,
    e: &'a str,
    d: Option<&'a str>,
    hash: &'static str,
    group: &'a Group,
    /// Whether the file says that it is right, where it says so.
    result: Option<bool>,
}

fn rsa_signatures(file: &File) -> Result<Vec<RsaSignature<'_>>> {
    let (mut n, mut e, mut d) = (None, None, None);
    let mut signatures = Vec::new();
    for group in &file.groups {
        let own = |name: &str| group.values.get(name).map(String::as_str);
        // A key, in one group or in more: a new modulus begins one.
        if let Some(modulus) = own("n") {
            (n, e, d) = (Some(modulus), None, None);
        }
        (e, d) = (own("e").or(e), own("d").or(d));
        let result = if group.has("Result") { Some(passes(group)?) } else { None };
        let Some(name) = own("SHAAlg") else {
            // A result that an empty line separates from its signature.
            if result.is_some() {
                let last: &mut RsaSignature =
                    signatures.last_mut().context("a result without a signature")?;
                ensure!(last.result.is_none(), "two results for a signature");
                last.result = result;
            }
            continue;
        };
        let hash = match name {
            "SHA1" => "SHA-1",
            "SHA224" => "SHA-224",
            "SHA256" => "SHA-256",
            "SHA384" => "SHA-384",
            "SHA512" => "SHA-512",
            "SHA512224" => "SHA-512/224",
            "SHA512256" => "SHA-512/256",
            other => bail!("which hash function is `{other}`?"),
        };
        let (n, e) = (n.context("no modulus")?, e.context("no public exponent")?);
        signatures.push(RsaSignature { n, e, d, hash, group, result });
    }
    Ok(signatures)
}

impl RsaSignature<'_> {
    /// A value of so many bytes, in hexadecimal digits. `SigVer15_186-3.rsp` writes its strings of bytes as numbers, without the
    /// zeros in front, where the other files have them.
    fn bytes(&self, name: &str, length: usize) -> Result<String> {
        let (value, digits) = (self.group.get(name)?, 2 * length);
        ensure!(value.len() <= digits, "`{name}` has {} digits, more than {length} bytes", value.len());
        Ok(format!("{value:0>digits$}").to_ascii_lowercase())
    }

    /// The signature, a string of as many bytes as the modulus has (RFC 8017, 8.1.1 and 8.2.1): with fewer it would be refused for
    /// its length, whatever else is wrong or right with it.
    fn signature(&self) -> Result<String> {
        self.bytes("S", even(&number(self.n)).len() / 2)
    }

    /// The message: all those of the files that are read here have 128 bytes.
    fn message(&self) -> Result<String> {
        self.bytes("Msg", 128)
    }
}

/// The case of a signature that is to be verified: those of the files of signing are all right, and the others say in `Result`
/// whether they are. The former are those of the file of the same name with `d`, which the readers of signatures read.
fn rsa_verified(file: &File, i: usize, request: Value, result: Option<bool>) -> Result<Case> {
    let signing = file.name.starts_with("SigGen");
    ensure!(signing == result.is_none(), "a result in a file of signing, or none in one of verifying");
    let mut case = file.case(i, request, json!({ "valid": result.unwrap_or(true) }));
    if signing {
        case.id = format!("{}/verify", case.id);
    }
    Ok(case)
}

/// Signatures of RSASSA-PKCS1-v1_5 with the private exponent (RFC 8017, 8.2.1).
fn rsa_pkcs1_signatures(file: &File) -> Result<Vec<Case>> {
    let mut cases = Vec::new();
    for (i, s) in rsa_signatures(file)?.into_iter().enumerate() {
        let request = json!({ "op": "rsa pkcs1 sign", "n": even(s.n), "d": even(s.d.context("no private exponent")?),
                              "hash": s.hash, "message": s.message()? });
        cases.push(file.case(i, request, json!({ "signature": s.signature()? })));
    }
    Ok(cases)
}

/// Whether signatures of RSASSA-PKCS1-v1_5 are right (RFC 8017, 8.2.2).
fn rsa_pkcs1_verify(file: &File) -> Result<Vec<Case>> {
    let mut cases = Vec::new();
    for (i, s) in rsa_signatures(file)?.into_iter().enumerate() {
        let request = json!({ "op": "rsa pkcs1 verify", "n": even(s.n), "e": even(s.e), "hash": s.hash,
                              "message": s.message()?, "signature": s.signature()? });
        cases.push(rsa_verified(file, i, request, s.result)?);
    }
    Ok(cases)
}

/// The length of the salt for a signature of RSASSA-PSS, in bytes. Only the comments at the top of a file say it, once for the file
/// as `Salt len: 20`, or for each modulus and hash function as `Mod Size 2048 with SHA-224(Salt len: 15); SHA-256(…);`. Where it is
/// 0, `SaltVal` is `00` all the same.
fn salt_length(comments: &[String], modulus: &str, hash: &str) -> Result<usize> {
    let number = |text: &str| -> Result<usize> {
        let digits: String = text.trim().chars().take_while(char::is_ascii_digit).collect();
        digits.parse().with_context(|| format!("no length of a salt in `{text}`"))
    };
    if let Some(length) = comments.iter().find_map(|comment| comment.strip_prefix("Salt len:")) {
        return number(length);
    }
    let combinations = comments.iter().find_map(|comment| comment.strip_prefix("Combinations selected:"));
    for part in combinations.context("no comment with the salts' lengths")?.split("Mod Size ").skip(1) {
        let (size, hashes) = part.split_once(" with ").context("a size without hash functions")?;
        if size.trim() == modulus {
            let mut lengths = hashes.split(';').filter_map(|entry| entry.trim().split_once("(Salt len:"));
            if let Some((_, length)) = lengths.find(|(name, _)| *name == hash) {
                return number(length);
            }
        }
    }
    bail!("no length of the salt for {modulus} bits and {hash}")
}

/// Signatures of RSASSA-PSS with the private exponent and the salt that the file gives (RFC 8017, 8.1.1), and MGF1 with the hash
/// function of the message.
fn rsa_pss_signatures(file: &File) -> Result<Vec<Case>> {
    let mut cases = Vec::new();
    for (i, s) in rsa_signatures(file)?.into_iter().enumerate() {
        let length = salt_length(&file.comments, s.group.section("mod")?, s.hash)?;
        let salt = if length == 0 { "" } else { s.group.get("SaltVal")? };
        ensure!(
            salt.len() == 2 * length,
            "a salt of {} digits where the file says {length} bytes",
            salt.len()
        );
        let request = json!({ "op": "rsa pss sign", "n": even(s.n), "d": even(s.d.context("no private exponent")?),
                              "hash": s.hash, "mgf": "MGF1", "mgf hash": s.hash, "salt": salt,
                              "message": s.message()? });
        cases.push(file.case(i, request, json!({ "signature": s.signature()? })));
    }
    Ok(cases)
}

/// Whether signatures of RSASSA-PSS are right (RFC 8017, 8.1.2).
fn rsa_pss_verify(file: &File) -> Result<Vec<Case>> {
    let mut cases = Vec::new();
    for (i, s) in rsa_signatures(file)?.into_iter().enumerate() {
        let length = salt_length(&file.comments, s.group.section("mod")?, s.hash)?;
        let request = json!({ "op": "rsa pss verify", "n": even(s.n), "e": even(s.e), "hash": s.hash, "mgf": "MGF1",
                              "mgf hash": s.hash, "salt length": length, "message": s.message()?,
                              "signature": s.signature()? });
        cases.push(rsa_verified(file, i, request, s.result)?);
    }
    Ok(cases)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 063 FR6: the length of a salt is read from either form of the comments, and a file without one is an error.
    #[test]
    fn salts_have_their_lengths() {
        let one = ["Salt len: 20".to_string()];
        assert_eq!(salt_length(&one, "1024", "SHA-1").unwrap(), 20);
        let each = ["Combinations selected:Mod Size 2048 with SHA-224(Salt len: 15); SHA-512/224(Salt len: 0);; Mod Size 3072 with \
                     SHA-224(Salt len: 28);"
            .to_string()];
        assert_eq!(salt_length(&each, "2048", "SHA-224").unwrap(), 15);
        assert_eq!(salt_length(&each, "2048", "SHA-512/224").unwrap(), 0);
        assert_eq!(salt_length(&each, "3072", "SHA-224").unwrap(), 28);
        assert!(
            salt_length(&each, "3072", "SHA-512").is_err() && salt_length(&[], "2048", "SHA-224").is_err()
        );
    }
}
