//! What a file is encrypted with that everybody can open (ISO 32000-2, 7.6): Adobe has published its texts so, with a password for whoever changes them and none for whoever
//! reads, by RC4 with a key of 5 to 16 bytes, which is here; and ISO its own, by the newest way (`crypt`). No file is opened that needs a password.

use anyhow::{Context as _, Result, ensure};

use crate::crypt;
use crate::object::{Dictionary, Object};

/// What a password that is too short goes on with (7.6.4.3.2, step a): all of it stands for no password.
const PADDING: [u8; 32] = [
    0x28, 0xBF, 0x4E, 0x5E, 0x4E, 0x75, 0x8A, 0x41, 0x64, 0x00, 0x4E, 0x56, 0xFF, 0xFA, 0x01, 0x08, 0x2E,
    0x2E, 0x00, 0xB6, 0xD0, 0x68, 0x3E, 0x80, 0x2F, 0x0C, 0xA9, 0xFE, 0x64, 0x53, 0x69, 0x7A,
];

/// The key of a file, by the way in which it is encrypted.
pub enum Key {
    Rc4(OldKey),
    Aes(Box<crypt::Key>),
}

impl Key {
    /// The key by the encryption dictionary and the first identifier of the file, for whoever has this password.
    pub fn of(encryption: &Dictionary, identifier: &[u8], password: &[u8]) -> Result<Key> {
        if password.is_empty() && encryption.get("R").and_then(Object::integer) == Some(6) {
            return Ok(Key::Aes(Box::new(crypt::Key::of(encryption)?)));
        }
        Ok(Key::Rc4(OldKey::of(encryption, identifier, password)?))
    }

    /// The bytes of a string or a stream of an object.
    pub fn plain(&self, data: &[u8], number: u32, generation: u16) -> Vec<u8> {
        match self {
            Key::Rc4(key) => key.plain(data, number, generation),
            Key::Aes(key) => key.open(data),
        }
    }

    /// An object with all strings in it as they are without encryption.
    pub fn plain_object(&self, object: Object, number: u32, generation: u16) -> Object {
        let own = |object: Object| self.plain_object(object, number, generation);
        let entries = |all: Dictionary| all.into_iter().map(|(key, value)| (key, own(value))).collect();
        match object {
            Object::String(bytes) => Object::String(self.plain(&bytes, number, generation)),
            Object::Array(all) => Object::Array(all.into_iter().map(own).collect()),
            Object::Dictionary(all) => Object::Dictionary(entries(all)),
            Object::Stream(mut stream) => {
                stream.dictionary = entries(stream.dictionary);
                Object::Stream(stream)
            }
            other => other,
        }
    }
}

/// A key for RC4.
pub struct OldKey(Vec<u8>);

impl OldKey {
    fn of(encryption: &Dictionary, identifier: &[u8], password: &[u8]) -> Result<OldKey> {
        let number = |key: &str| encryption.get(key).and_then(Object::integer);
        let string = |key: &str| encryption.get(key).and_then(Object::string);
        let handler = encryption.get("Filter").and_then(Object::name).unwrap_or_default();
        ensure!(handler == "Standard", "it is encrypted by `{handler}`");
        let (version, revision) =
            (number("V").unwrap_or(0), number("R").context("an encryption without `R`")?);
        ensure!(
            matches!(version, 1 | 2) && matches!(revision, 2 | 3),
            "it is encrypted in a way that is not read: V {version}, R {revision}"
        );
        // 7.6.4.3.2, step i: always 5 bytes in revision 2. `V` 1 has 40 bits, too (table 20).
        let bits = if version == 1 || revision == 2 { 40 } else { number("Length").unwrap_or(40) };
        let length = usize::try_from(bits / 8).ok().filter(|n| (5..=16).contains(n) && bits % 8 == 0);
        let length = length.with_context(|| format!("a key of {bits} bits"))?;
        let owner = string("O").filter(|own| own.len() == 32).context("an encryption without `O`")?;
        // `P` is a number of 32 bits, which some write without its sign.
        let permissions = number("P").context("an encryption without `P`")? as u32;
        let password = [password, &PADDING].concat();
        let mut key = md5(&[&password[..32], owner, &permissions.to_le_bytes(), identifier].concat());
        if revision == 3 {
            (0..50).for_each(|_| key = md5(&key[..length]));
        }
        let key = OldKey(key[..length].to_vec());
        let user = string("U").filter(|own| own.len() == 32).context("an encryption without `U`")?;
        let (own, count) = key.user(revision, identifier);
        ensure!(own[..count] == user[..count], "it is encrypted, and needs a password");
        Ok(key)
    }

    /// The entry `U` that a password has with its key, and how many of its bytes say something (7.6.4.4.3 and 7.6.4.4.4).
    fn user(&self, revision: i64, identifier: &[u8]) -> (Vec<u8>, usize) {
        if revision == 2 {
            return (rc4(&self.0, &PADDING), 32);
        }
        let first = md5(&[&PADDING[..], identifier].concat());
        let all = (0..20_u8).fold(first.to_vec(), |data, i| {
            rc4(&self.0.iter().map(|byte| byte ^ i).collect::<Vec<_>>(), &data)
        });
        (all, 16)
    }

    /// The bytes of a string or a stream of an object (7.6.3.2). RC4 is the same in both directions.
    fn plain(&self, data: &[u8], number: u32, generation: u16) -> Vec<u8> {
        let of_object = [&self.0[..], &number.to_le_bytes()[..3], &generation.to_le_bytes()].concat();
        rc4(&md5(&of_object)[..(self.0.len() + 5).min(16)], data)
    }
}

/// RC4 (draft-kaukonen-cipher-arcfour-03, 3).
fn rc4(key: &[u8], data: &[u8]) -> Vec<u8> {
    let mut s: [u8; 256] = std::array::from_fn(|i| i as u8);
    let mut j = 0_u8;
    for i in 0..256 {
        j = j.wrapping_add(s[i]).wrapping_add(key[i % key.len()]);
        s.swap(i, usize::from(j));
    }
    let (mut i, mut j) = (0_u8, 0_u8);
    let next = |byte: &u8| {
        i = i.wrapping_add(1);
        j = j.wrapping_add(s[usize::from(i)]);
        s.swap(usize::from(i), usize::from(j));
        byte ^ s[usize::from(s[usize::from(i)].wrapping_add(s[usize::from(j)]))]
    };
    data.iter().map(next).collect()
}

/// How far each step of MD5 turns its sum, by the round (RFC 1321, 3.4).
const TURNS: [[u32; 4]; 4] = [[7, 12, 17, 22], [5, 9, 14, 20], [4, 11, 16, 23], [6, 10, 15, 21]];

/// MD5 (RFC 1321).
pub fn md5(message: &[u8]) -> [u8; 16] {
    let mut data = message.to_vec();
    data.push(0x80);
    while data.len() % 64 != 56 {
        data.push(0);
    }
    data.extend((message.len() as u64 * 8).to_le_bytes());
    let mut state = [0x6745_2301_u32, 0xEFCD_AB89, 0x98BA_DCFE, 0x1032_5476];
    for block in data.as_chunks::<64>().0 {
        let words: [u32; 16] = std::array::from_fn(|i| {
            u32::from_le_bytes([block[4 * i], block[4 * i + 1], block[4 * i + 2], block[4 * i + 3]])
        });
        let [mut a, mut b, mut c, mut d] = state;
        for i in 0..64 {
            let (mixed, word) = match i / 16 {
                0 => (b & c | !b & d, i),
                1 => (b & d | c & !d, 5 * i + 1),
                2 => (b ^ c ^ d, 3 * i + 5),
                _ => (c ^ (b | !d), 7 * i),
            };
            // The table T: 4294967296 times abs(sin(i)), i in radians, without what is behind the point.
            let sine = ((i as f64 + 1.0).sin().abs() * 4_294_967_296.0) as u32;
            let sum = a.wrapping_add(mixed).wrapping_add(words[word % 16]).wrapping_add(sine);
            (a, d, c, b) = (d, c, b, b.wrapping_add(sum.rotate_left(TURNS[i / 16][i % 4])));
        }
        for (own, more) in state.iter_mut().zip([a, b, c, d]) {
            *own = own.wrapping_add(more);
        }
    }
    let mut out = [0; 16];
    out.as_chunks_mut::<4>().0.iter_mut().zip(state).for_each(|(own, word)| *own = word.to_le_bytes());
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::file::File;

    fn digits(bytes: &[u8]) -> String {
        bytes.iter().map(|byte| format!("{byte:02x}")).collect()
    }

    /// spec 004 FR25: the digests of RFC 1321, A.5, and messages around the length of a block.
    #[test]
    fn md5_is_the_rfcs() {
        for (message, digest) in [
            ("", "d41d8cd98f00b204e9800998ecf8427e"),
            ("a", "0cc175b9c0f1b6a831c399e269772661"),
            ("abc", "900150983cd24fb0d6963f7d28e17f72"),
            ("message digest", "f96b697d7cb7938d525a2f31aaf161d0"),
            ("abcdefghijklmnopqrstuvwxyz", "c3fcd3d76192e4007dfb496cca67e13b"),
            (
                "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789",
                "d174ab98d277d9f5a5611c2c9f419d9f",
            ),
            (
                "12345678901234567890123456789012345678901234567890123456789012345678901234567890",
                "57edf4a22be3c955ac49da2e2107b67a",
            ),
        ] {
            assert_eq!(digits(&md5(message.as_bytes())), digest, "{message}");
        }
    }

    /// spec 004 FR25: the first two vectors of draft-kaukonen-cipher-arcfour-03, A.
    #[test]
    fn rc4_is_the_drafts() {
        let key = [0x01, 0x23, 0x45, 0x67, 0x89, 0xAB, 0xCD, 0xEF];
        assert_eq!(digits(&rc4(&key, &[0; 8])), "7494c2e7104b0879");
        assert_eq!(
            digits(&rc4(&[0x61, 0x8A, 0x63, 0xD2, 0xFB], &[0xDC, 0xEE, 0x4C, 0xF9, 0x2C])),
            "f13829c9de"
        );
    }

    fn of_another_program(name: &str, password: &[u8]) -> Result<File> {
        let path = format!("{}/../../subprojects/pdf/tests/encrypted/{name}.pdf", env!("CARGO_MANIFEST_DIR"));
        File::read_with(std::fs::read(path).unwrap(), password)
    }

    /// spec 004 FR25: what another program has encrypted has every string and every stream of the file that it was made from, in both revisions.
    #[test]
    fn what_another_program_encrypted_is_read() {
        let plain = of_another_program("plain", b"").unwrap();
        for name in ["rc4-40", "rc4-128"] {
            let file = of_another_program(name, b"user").unwrap();
            for number in plain.numbers() {
                match (plain.object(number).unwrap(), file.object(number).unwrap()) {
                    (Object::Stream(one), Object::Stream(other)) => {
                        assert_eq!(
                            plain.contents(&one).unwrap(),
                            file.contents(&other).unwrap(),
                            "{name}, {number}"
                        );
                    }
                    (one, other) => assert_eq!(one, other, "{name}, {number}"),
                }
            }
        }
    }

    /// spec 004 FR25: a file that needs a password is not opened without it, nor one that is encrypted in another way, and both say so.
    #[test]
    fn a_password_is_asked_for() {
        for name in ["rc4-40", "rc4-128"] {
            let why = of_another_program(name, b"").err().unwrap();
            assert_eq!(why.to_string(), "it is encrypted, and needs a password", "{name}");
        }
        let why = of_another_program("aes-128", b"user").err().unwrap();
        assert_eq!(why.to_string(), "it is encrypted in a way that is not read: V 4, R 4");
    }
}
