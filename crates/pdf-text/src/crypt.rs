//! What opens a PDF that is encrypted with an empty password (ISO 32000-2, 7.6): the standard security handler of revision 6 with AES-256, as ISO's own files
//! have it. Whoever has such a file can open it, and whether its text may be taken out, it says itself.

use anyhow::{Context as _, Result, ensure};
use sha2::{Digest as _, Sha256, Sha384, Sha512};

use crate::object::{Dictionary, Object};

/// A product in the field of 256 elements (FIPS 197, 4.2).
fn times(a: u8, b: u8) -> u8 {
    let (mut a, mut b, mut product) = (a, b, 0);
    while b > 0 {
        if b & 1 == 1 {
            product ^= a;
        }
        a = (a << 1) ^ if a & 0x80 == 0 { 0 } else { 0x1B };
        b >>= 1;
    }
    product
}

/// AES (FIPS 197) with a key of 16 or 32 bytes.
struct Aes {
    keys: Vec<[u8; 16]>,
    forth: [u8; 256],
    back: [u8; 256],
    /// Products with 14, 11, 13 and 9 (5.3.3).
    products: [[u8; 256]; 4],
}

impl Aes {
    fn new(key: &[u8]) -> Aes {
        let (mut forth, mut back) = ([0; 256], [0; 256]);
        for x in 0..=255_u8 {
            // The inverse of an element is its 254th power (5.1.1).
            let inverse = (0..254).fold(1, |power, _| times(power, x));
            let own = (1..5).fold(inverse ^ 0x63, |own, by| own ^ inverse.rotate_left(by));
            forth[usize::from(x)] = own;
            back[usize::from(own)] = x;
        }
        let count = key.len() / 4;
        let mut words: Vec<[u8; 4]> = key.as_chunks().0.to_vec();
        let mut constant = 1;
        for at in count..4 * (count + 7) {
            let mut own = words[at - 1];
            if at % count == 0 {
                own.rotate_left(1);
                own = own.map(|b| forth[usize::from(b)]);
                own[0] ^= constant;
                constant = times(constant, 2);
            } else if count > 6 && at % count == 4 {
                own = own.map(|b| forth[usize::from(b)]);
            }
            let before = words[at - count];
            words.push(std::array::from_fn(|i| before[i] ^ own[i]));
        }
        let keys =
            words.as_chunks::<4>().0.iter().map(|own| std::array::from_fn(|i| own[i / 4][i % 4])).collect();
        let products = [14, 11, 13, 9].map(|by| std::array::from_fn(|x| times(x as u8, by)));
        Aes { keys, forth, back, products }
    }

    /// The cipher (5.1).
    fn encrypt(&self, block: [u8; 16]) -> [u8; 16] {
        let mut state: [u8; 16] = std::array::from_fn(|i| block[i] ^ self.keys[0][i]);
        for (round, key) in self.keys.iter().enumerate().skip(1) {
            // Row r of the state goes r places to the left.
            state = std::array::from_fn(|i| self.forth[usize::from(state[(i + 4 * (i % 4)) % 16])]);
            if round + 1 < self.keys.len() {
                state = std::array::from_fn(|i| {
                    let of = |by: usize| state[i / 4 * 4 + (i + by) % 4];
                    times(of(0), 2) ^ times(of(1), 3) ^ of(2) ^ of(3)
                });
            }
            state = std::array::from_fn(|i| state[i] ^ key[i]);
        }
        state
    }

    /// The inverse cipher (5.3).
    fn decrypt(&self, block: [u8; 16]) -> [u8; 16] {
        let last = self.keys.len() - 1;
        let mut state: [u8; 16] = std::array::from_fn(|i| block[i] ^ self.keys[last][i]);
        for round in (0..last).rev() {
            state = std::array::from_fn(|i| self.back[usize::from(state[(i + 12 * (i % 4)) % 16])]);
            state = std::array::from_fn(|i| state[i] ^ self.keys[round][i]);
            if round > 0 {
                state = std::array::from_fn(|i| {
                    let of = |by: usize| self.products[by][usize::from(state[i / 4 * 4 + (i + by) % 4])];
                    of(0) ^ of(1) ^ of(2) ^ of(3)
                });
            }
        }
        state
    }

    /// Blocks in a chain (SP 800-38A, 6.2), those after the first one behind the first `start`.
    fn encrypt_chain(&self, start: [u8; 16], data: &[u8]) -> Vec<u8> {
        let mut before = start;
        let blocks = data.as_chunks::<16>().0.iter();
        let one = |block: &[u8; 16]| {
            before = self.encrypt(std::array::from_fn(|i| block[i] ^ before[i]));
            before
        };
        blocks.flat_map(one).collect()
    }

    fn decrypt_chain(&self, start: [u8; 16], data: &[u8]) -> Vec<u8> {
        let mut before = start;
        let mut out = Vec::with_capacity(data.len());
        for block in data.as_chunks::<16>().0 {
            let own = self.decrypt(*block);
            out.extend((0..16).map(|i| own[i] ^ before[i]));
            before = *block;
        }
        out
    }
}

/// The key of a file.
pub struct Key(Aes);

impl Key {
    /// From the dictionary behind `Encrypt`, with the empty password for whoever reads (algorithm 2.A).
    pub fn of(encrypt: &Dictionary) -> Result<Key> {
        let number = |key: &str| encrypt.get(key).and_then(Object::integer);
        let text = |key: &str, count: usize| -> Result<Vec<u8>> {
            let own = encrypt.get(key).and_then(Object::string).filter(|own| own.len() >= count);
            Ok(own.with_context(|| format!("it is encrypted, and has no `{key}`"))?[..count].to_vec())
        };
        ensure!(number("R") == Some(6), "it is encrypted in another way than revision 6");
        let may_copy = number("P").is_some_and(|flags| flags & 16 != 0);
        ensure!(may_copy, "it does not allow that its text is taken out");
        let (user, key) = (text("U", 48)?, text("UE", 32)?);
        ensure!(hash(&user[32..40]) == user[..32], "it asks for a password");
        Ok(Key(Aes::new(&Aes::new(&hash(&user[40..48])).decrypt_chain([0; 16], &key))))
    }

    /// The bytes of a string or a stream: in front stands what the chain begins with, and at the end the number of bytes that are too much (7.6.3.1).
    pub fn open(&self, data: &[u8]) -> Vec<u8> {
        let Some((start, rest)) = data.split_first_chunk::<16>() else { return Vec::new() };
        let mut out = self.0.decrypt_chain(*start, rest);
        let extra = out.last().map_or(0, |last| usize::from(*last));
        if (1..=16).contains(&extra) {
            out.truncate(out.len().saturating_sub(extra));
        }
        out
    }
}

/// The hash of a salt behind an empty password (algorithm 2.B).
fn hash(salt: &[u8]) -> Vec<u8> {
    let mut own = Sha256::digest(salt).to_vec();
    for round in 0_u16.. {
        let (key, start) = (own[..16].to_vec(), own[16..32].try_into().unwrap_or([0; 16]));
        let made = Aes::new(&key).encrypt_chain(start, &own.repeat(64));
        own = match made[..16].iter().map(|b| u32::from(*b)).sum::<u32>() % 3 {
            0 => Sha256::digest(&made).to_vec(),
            1 => Sha384::digest(&made).to_vec(),
            _ => Sha512::digest(&made).to_vec(),
        };
        let last = made.last().map_or(0, |last| u16::from(*last));
        if round >= 63 && last + 32 <= round + 1 {
            break;
        }
    }
    own.truncate(32);
    own
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 004 FR25: the examples of FIPS 197, C.1 and C.3, there and back.
    #[test]
    fn blocks_are_those_of_the_standard() {
        let bytes = |count: u8| (0..count).collect::<Vec<u8>>();
        let plain: [u8; 16] = std::array::from_fn(|i| 17 * i as u8);
        let hex = |own: [u8; 16]| own.iter().map(|b| format!("{b:02x}")).collect::<String>();
        for (count, expected) in
            [(16, "69c4e0d86a7b0430d8cdb78070b4c55a"), (32, "8ea2b7ca516745bfeafc49904b496089")]
        {
            let own = Aes::new(&bytes(count));
            let made = own.encrypt(plain);
            assert_eq!(hex(made), expected);
            assert_eq!(own.decrypt(made), plain);
            let chain = own.encrypt_chain([7; 16], &plain.repeat(3));
            assert_eq!(own.decrypt_chain([7; 16], &chain), plain.repeat(3));
        }
    }
}
