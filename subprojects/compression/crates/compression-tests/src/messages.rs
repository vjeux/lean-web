//! Messages of WebSocket (RFC 7692 §7.2) that nobody wrote, most of them damaged, read here and by zlib (spec 062 FR5, FR12). The suite of
//! published ones is `autobahn.rs`.

use anyhow::{Context as _, Result};
use conformance::Worker;
use serde::{Deserialize, Serialize};
use serde_json::json;

use crate::case::{Format, Hex, answer, crc32};
use crate::compare::{self, Compared, Difference, Options};
use crate::deflate;
use crate::driver::{Driver, ZLIB, unword, word};
use crate::node::{LIMITS, name_of};
use crate::random::{Random, damage, text};

/// The payloads of one side of a connection.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Connection {
    /// How large the window is that was agreed on: 2 to the power of so much.
    bits: usize,
    /// Whether each message begins with an empty one.
    #[serde(rename = "noTakeover")]
    no_takeover: bool,
    payloads: Vec<Hex>,
}

struct Sides {
    ours: Worker,
    theirs: Driver,
}

pub fn run(options: &Options) -> Result<bool> {
    let reference = ZLIB.build(options.input("zlib-source")?)?;
    compare::run(options, || {
        Ok(Sides { ours: Worker::new(options.runner(), LIMITS), theirs: Driver::new(reference.clone()) })
    })
}

impl Sides {
    /// Messages as zlib writes them, with random settings and a window of its own that is no larger. zlib writes none with fewer than 9 bits.
    fn written(
        &mut self,
        random: &mut Random,
        bits: usize,
        no_takeover: bool,
        count: usize,
    ) -> Result<Vec<Vec<u8>>> {
        let inputs: Vec<String> = (0..count).map(|_| word(&text(random))).collect();
        let settings =
            [random.within(9, bits.max(9)), usize::from(no_takeover), random.below(10), random.below(5)];
        let settings = settings.map(|setting| setting.to_string()).join(" ");
        let question = format!("deflate {settings} {} {}", random.within(1, 9), inputs.join(" "));
        self.theirs.ask(&question)?.split(' ').map(unword).collect()
    }
}

/// How a message ends, how many bytes come out, and their check value.
type Read = (String, usize, u32);

/// What the driver says of the messages, with the names that errors have here.
fn read(said: &str) -> Result<Vec<Read>> {
    let message = |message: &str| -> Result<Read> {
        let (ended, output) = message.rsplit_once(' ').context("a message without an output")?;
        let ended = match ended {
            "done" | "needsInput" => ended.to_string(),
            // One that has no name here is a difference, and shown as it is.
            said => {
                format!("error.{}", name_of(Format::Deflate, said).unwrap_or_else(|| format!("`{said}`")))
            }
        };
        let output = unword(output)?;
        Ok((ended, output.len(), crc32(&output)))
    };
    said.split('|').map(message).collect()
}

/// What two answers about some messages come to: how each of them ends, up to the first that is none, and what comes out.
fn judged(ours: &[Read], theirs: &[Read]) -> Compared {
    if ours == theirs {
        let ended = ours.last().map_or("nothing", |(ended, ..)| ended);
        return Compared::Alike(ended.to_string());
    }
    let what = match ours.iter().zip(theirs).find(|(a, b)| a != b) {
        Some((a, b)) if a.0 != b.0 => "end of a message",
        Some(_) => "output of a message",
        None => "number of messages",
    };
    let what = what.to_string();
    Compared::Different(Difference { what, ours: format!("{ours:?}"), theirs: format!("{theirs:?}") })
}

impl compare::Sides for Sides {
    type Case = Connection;

    /// A few messages with one window, whose copies may reach into the ones before.
    fn fresh(&mut self, random: &mut Random) -> Result<(Connection, Compared)> {
        let (bits, no_takeover) = (random.within(8, 15), random.percent(30));
        let count = random.within(1, 4);
        let mut payloads = if random.percent(25) {
            self.written(random, bits, no_takeover, count)?
        } else {
            let mut known = 0;
            let mut message = || {
                let (payload, size) =
                    deflate::message(random, if no_takeover { 0 } else { known }, 1 << bits);
                known += size;
                payload
            };
            (0..count).map(|_| message()).collect()
        };
        if random.percent(35) {
            let i = random.below(payloads.len());
            payloads[i] = damage(random, &payloads[i]);
        }
        let connection = Connection { bits, no_takeover, payloads: payloads.into_iter().map(Hex).collect() };
        let compared = self.compare(&connection)?;
        Ok((connection, compared))
    }

    /// How each message ends, up to the first that is none, and what comes out.
    fn compare(&mut self, connection: &Connection) -> Result<Compared> {
        #[derive(Deserialize)]
        struct Answer {
            messages: Vec<Message>,
        }
        #[derive(Deserialize)]
        struct Message {
            ended: String,
            size: usize,
            crc32: u32,
        }
        let mut request = json!(connection);
        request["format"] = json!("messages");
        request["rules"] = json!("reference");
        let ours: Answer = answer(self.ours.ask(&request)?)?;
        let ours: Vec<Read> = ours.messages.into_iter().map(|m| (m.ended, m.size, m.crc32)).collect();
        let payloads: Vec<String> = connection.payloads.iter().map(|Hex(payload)| word(payload)).collect();
        let no_takeover = u8::from(connection.no_takeover);
        let question = format!("inflate {} {no_takeover} - {}", connection.bits, payloads.join(" "));
        let theirs = read(&self.theirs.ask(&question)?)?;
        Ok(judged(&ours, &theirs))
    }

    fn kind(connection: &Connection) -> String {
        let takeover = if connection.no_takeover { "new for each message" } else { "taken over" };
        format!("{} with {:2} bits {takeover}", connection.payloads.len(), connection.bits)
    }

    /// Those of the last one: most of the time nothing is read after the first difference.
    fn bytes(connection: &mut Connection) -> &mut Vec<u8> {
        if connection.payloads.is_empty() {
            connection.payloads.push(Hex(Vec::new()));
        }
        let last = connection.payloads.len() - 1;
        &mut connection.payloads[last].0
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 062 FR5, FR12: what zlib says of messages has the names of spec 062 FR7.
    #[test]
    fn ends_have_names() {
        let said = "done 48656c6c6f|needsInput -|invalid block type 48";
        let expected = [
            ("done".to_string(), 5, 0xf7d1_8982),
            ("needsInput".to_string(), 0, 0),
            ("error.reservedBlockType".to_string(), 1, crc32(b"H")),
        ];
        assert_eq!(read(said).unwrap(), expected);
    }

    /// spec 062 FR5: a connection is written as it is read, so that `--case` runs what was found.
    #[test]
    fn connections_are_kept_whole() {
        let connection =
            Connection { bits: 9, no_takeover: true, payloads: vec![Hex(vec![0xf2, 0x48]), Hex(vec![])] };
        let text = serde_json::to_string(&connection).unwrap();
        assert_eq!(text, r#"{"bits":9,"noTakeover":true,"payloads":["f248",""]}"#);
        assert_eq!(serde_json::from_str::<Connection>(&text).unwrap(), connection);
    }

    /// spec 004 FR6, spec 062 FR5: of two answers that are the same but for one message this says what is another one: its end, its output, or how many there are.
    #[test]
    fn wrong_messages_are_refused() {
        let ours: Vec<Read> = vec![("done".to_string(), 5, 7), ("needsInput".to_string(), 0, 0)];
        let what = |theirs: &[Read]| match judged(&ours, theirs) {
            Compared::Different(difference) => difference.what,
            _ => "alike".to_string(),
        };
        assert_eq!(what(&ours), "alike");
        for (other, said) in [
            (("done".to_string(), 6, 7), "output of a message"),
            (("done".to_string(), 5, 8), "output of a message"),
            (("needsInput".to_string(), 5, 7), "end of a message"),
            (("error.reservedBlockType".to_string(), 5, 7), "end of a message"),
        ] {
            assert_eq!(what(&[other, ours[1].clone()]), said);
        }
        assert_eq!(what(&ours[..1]), "number of messages");
        assert_eq!(what(&[&ours[..], &ours[..1]].concat()), "number of messages");
        assert_eq!(what(&[]), "number of messages");
    }
}
