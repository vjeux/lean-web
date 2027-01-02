//! Connections that nobody wrote: what both ends are told, what the network does to their datagrams, and what their applications do.

use serde::{Deserialize, Serialize};

use crate::openssl::GROUPS;
use crate::random::Random;

/// The suites that QUIC has with OpenSSL (RFC 9001, 5.3), which takes no other one there.
pub const SUITES: [(u16, &str); 3] = [
    (0x1301, "TLS_AES_128_GCM_SHA256"),
    (0x1302, "TLS_AES_256_GCM_SHA384"),
    (0x1303, "TLS_CHACHA20_POLY1305_SHA256"),
];

/// At most so many of the first datagrams are lost, changed or a second late: each of them costs twice the time of the one before, which is longer when one of them was late, and behind 30 seconds nobody waits for a handshake any more.
const FIRST: usize = 10;
const MOST: usize = 3;
const LATE: u64 = 1_000_000;

const KINDS: [&str; 5] = ["p256", "p384", "ed25519", "rsa", "ml-dsa-44"];

/// What an end speaks.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Told {
    pub suites: Vec<u16>,
    /// A client sends a share for the first one.
    pub groups: Vec<u16>,
    pub protocols: Vec<String>,
}

/// What our end allows and chooses: transport parameters, and choices of `Net.Quic.ConnectionChoices` by their names.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
#[expect(clippy::struct_excessive_bools, reason = "each is a choice by itself")]
pub struct Ours {
    /// The versions that it speaks; a client begins with the first one. OpenSSL speaks only version 1, and its server says so when it gets another one.
    pub versions: Vec<u64>,
    /// For the connection, and for a stream.
    pub most_data: u64,
    pub most_of_a_stream: u64,
    pub most_streams: u64,
    pub most_payload: u64,
    /// How its acknowledgments say how long they took, and how long that is at most, in milliseconds.
    pub exponent: u64,
    pub most_delay: u64,
    pub most_ids: u64,
    pub takes_datagrams: bool,
    pub takes_any_bit: bool,
    /// Every how many packets an acknowledgment goes out, and one of how many numbers is left out.
    pub every: u64,
    pub skips_one_in: u64,
    pub most_datagram: u64,
    pub spins: bool,
    pub hurries: bool,
}

/// What becomes of a datagram.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum Fate {
    Lost,
    /// It comes so much later, in microseconds.
    Late(u64),
    /// It comes again after that.
    Twice(u64),
    /// This bit of it is another one.
    Changed(usize),
}

/// Whose datagram it is, by its number, and what becomes of it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
pub struct Happens {
    pub of_client: bool,
    pub number: usize,
    pub fate: Fate,
}

/// What the application of an end does.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum Act {
    /// It writes so many bytes to a new stream and ends it. What came on one of both directions is answered with as many.
    Ask(usize),
    /// The same on a stream of one direction.
    Tell(usize),
    /// It writes so many bytes to a new stream of both directions, and ends it only when nothing else is left to do.
    Begin(usize),
    /// It gives up sending on its newest stream, with this code.
    Abort(u64),
    /// It does not want to read the newest stream of the other end any more.
    Stop(u64),
    /// New keys.
    Update,
    Ping,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
pub struct Step {
    pub by_client: bool,
    /// How long behind the one before, in microseconds.
    pub after: u64,
    pub act: Act,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
pub struct Case {
    pub seed: u64,
    /// Whether the server is here, and OpenSSL the client.
    pub is_served: bool,
    pub client: Told,
    pub server: Told,
    /// The kind of the server's key.
    pub kind: String,
    pub ours: Ours,
    /// Whether the server wants to see each address first.
    pub retries: bool,
    /// How many connections there are, each with the ticket of the one before.
    pub connections: usize,
    /// How long a datagram takes, in microseconds.
    pub delay: u64,
    pub network: Vec<Happens>,
    /// From which datagram on the client comes from another port, without knowing it. Only for a server that is here: OpenSSL's answers to the old one.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub rebinds: Option<usize>,
    pub steps: Vec<Step>,
    /// Which end closes the connection when all is done, and with which code; with none it ends when nothing has come for long.
    pub closes: Option<(bool, u64)>,
}

impl Case {
    /// Which end is ours, 0 for the client.
    pub fn at(&self) -> usize {
        usize::from(self.is_served)
    }

    /// Whether our limits let no byte come, ever.
    pub fn is_shut(&self) -> bool {
        self.ours.most_data == 0 || self.ours.most_of_a_stream == 0
    }

    /// Whether each stream of the other end can open once the ones before are over.
    pub fn opens(&self) -> bool {
        self.ours.most_streams > 0 && !self.is_shut()
    }
}

/// The names of some groups, as OpenSSL has them.
pub fn group_names(numbers: &[u16]) -> String {
    let name =
        |number: &u16| GROUPS.iter().find(|(own, _)| own == number).map_or("", |(_, name)| *name).to_string();
    numbers.iter().map(name).collect::<Vec<_>>().join(":")
}

pub fn suite_names(numbers: &[u16]) -> String {
    let name =
        |number: &u16| SUITES.iter().find(|(own, _)| own == number).map_or("", |(_, name)| *name).to_string();
    numbers.iter().map(name).collect::<Vec<_>>().join(":")
}

impl Told {
    fn random(random: &mut Random) -> Told {
        let suites: Vec<u16> = SUITES.iter().map(|(own, _)| *own).collect();
        // Finite fields cost more time than they are worth here.
        let groups: Vec<u16> =
            GROUPS.iter().map(|(own, _)| *own).filter(|own| !(256..260).contains(own)).collect();
        let protocols = random.pick(&[
            vec!["h3"],
            vec!["h3"],
            vec!["h3"],
            vec!["h3"],
            vec!["h3"],
            vec!["h3"],
            vec!["h3", "other"],
            vec!["other", "h3"],
            vec!["other"],
        ]);
        Told {
            suites: if random.percent(70) { suites } else { random.some(&SUITES.map(|(own, _)| own)) },
            groups: if random.percent(60) { groups } else { random.some(&groups) },
            protocols: protocols.into_iter().map(str::to_string).collect(),
        }
    }
}

/// Version 2 has a number that nobody would guess (RFC 9369, 3.1).
fn number_of(version: u64) -> u64 {
    if version == 2 { 0x6b33_43cf } else { version }
}

impl Ours {
    fn random(random: &mut Random) -> Ours {
        let most_data = random.pick(&[100_000, 100_000, 1_000_000, 5_000, 100, 0]);
        Ours {
            versions: random
                .pick(&[vec![1], vec![1], vec![1], vec![1, 2], vec![2, 1]])
                .into_iter()
                .map(number_of)
                .collect(),
            most_data,
            most_of_a_stream: random.pick(&[30_000, 30_000, 1_000_000, 1_000, 1, 0]),
            most_streams: random.pick(&[10, 10, 100, 1, 2, 0]),
            most_payload: random.pick(&[65_527, 65_527, 1_200, 1_350, 1_500]),
            exponent: random.pick(&[3, 3, 0, 10, 20]),
            most_delay: random.pick(&[25, 25, 2, 100, 1_000]),
            most_ids: random.pick(&[4, 2, 8]),
            takes_datagrams: random.percent(50),
            takes_any_bit: random.percent(50),
            every: random.pick(&[2, 2, 1, 10]),
            skips_one_in: random.pick(&[256, 256, 0, 3]),
            most_datagram: random.pick(&[1_452, 1_452, 1_200, 1_300, 4_000]),
            spins: random.percent(70),
            hurries: random.percent(70),
        }
    }

    /// What nothing stands in the way of.
    fn plain() -> Ours {
        Ours {
            versions: vec![1],
            most_data: 1_000_000,
            most_of_a_stream: 1_000_000,
            most_streams: 100,
            most_payload: 65_527,
            exponent: 3,
            most_delay: 25,
            most_ids: 4,
            takes_datagrams: true,
            takes_any_bit: false,
            every: 2,
            skips_one_in: 256,
            most_datagram: 1_452,
            spins: false,
            hurries: true,
        }
    }
}

impl Fate {
    fn random(random: &mut Random) -> Fate {
        let later = random.pick(&[1_000, 30_000, 200_000, 1_500_000]);
        match random.below(10) {
            0..=3 => Fate::Lost,
            4 | 5 => Fate::Late(later),
            6 | 7 => Fate::Twice(later),
            _ => Fate::Changed(random.below(8 * 1_200)),
        }
    }
}

impl Act {
    /// The size of what it writes.
    fn size(&mut self) -> Option<&mut usize> {
        match self {
            Act::Ask(size) | Act::Tell(size) | Act::Begin(size) => Some(size),
            _ => None,
        }
    }

    fn random(random: &mut Random) -> Act {
        const SIZES: [usize; 8] = [0, 1, 100, 1_000, 1_300, 20_000, 100_000, 300_000];
        match random.below(14) {
            0..=3 => Act::Ask(random.pick(&SIZES)),
            4..=6 => Act::Tell(random.pick(&SIZES)),
            7 | 8 => Act::Abort(random.pick(&[0, 7, 1 << 40])),
            11 | 12 => Act::Begin(random.pick(&SIZES)),
            9 => Act::Stop(random.pick(&[0, 7, 1 << 40])),
            10 => Act::Update,
            _ => Act::Ping,
        }
    }
}

impl Happens {
    /// Whether a handshake takes longer for it.
    fn is_slow(&self) -> bool {
        let is_late = matches!(self.fate, Fate::Late(time) if time >= LATE);
        self.number < FIRST && (is_late || matches!(self.fate, Fate::Lost | Fate::Changed(_)))
    }
}

impl Case {
    pub fn random(random: &mut Random) -> Case {
        let (client, server) = (Told::random(random), Told::random(random));
        let is_served = random.percent(50);
        let count = random.pick(&[0, 0, 1, 2, 4, 8]);
        let most = random.pick(&[4, 10, 60]);
        let mut network: Vec<Happens> = (0..count)
            .map(|_| Happens {
                of_client: random.percent(50),
                number: random.below(most),
                fate: Fate::random(random),
            })
            .collect();
        let mut first = 0;
        network.retain(|own| {
            first += usize::from(own.is_slow());
            !own.is_slow() || first <= MOST
        });
        let mut steps: Vec<Step> = (0..random.below(6))
            .map(|_| Step {
                by_client: random.percent(60),
                after: random.pick(&[0, 0, 1_000, 50_000, 2_000_000]),
                act: Act::random(random),
            })
            .collect();
        let ours = Ours::random(random);
        // Where our end lets only a few bytes come at once, a hundred times as many are enough.
        let most =
            usize::try_from(100 * ours.most_data.min(ours.most_of_a_stream).max(1)).unwrap_or(usize::MAX);
        for step in &mut steps {
            if let Some(size) = step.act.size() {
                *size = (*size).min(most);
            }
        }
        Case {
            seed: random.next() >> 12,
            is_served,
            client,
            server,
            kind: random.pick(&KINDS).to_string(),
            ours,
            retries: random.percent(30),
            connections: if random.percent(30) { 2 + random.below(2) } else { 1 },
            delay: random.pick(&[100, 10_000, 10_000, 100_000, 400_000]),
            network,
            rebinds: (is_served && random.percent(20)).then(|| random.below(30)),
            steps,
            closes: random.percent(85).then(|| (random.percent(50), random.pick(&[0, 7, 0x100, 1 << 40]))),
        }
    }

    /// The same with less of something, the largest steps first.
    pub fn smaller(&self) -> Vec<Case> {
        let mut out = Vec::new();
        let mut with = |change: &dyn Fn(&mut Case)| {
            let mut own = self.clone();
            change(&mut own);
            if own != *self {
                out.push(own);
            }
        };
        with(&|own| own.connections = 1);
        with(&|own| own.connections = own.connections.min(2));
        with(&|own| own.network.clear());
        with(&|own| own.steps.clear());
        with(&|own| own.ours = Ours::plain());
        with(&|own| own.rebinds = None);
        with(&|own| own.retries = false);
        for i in 0..self.network.len() {
            with(&|own| {
                own.network.remove(i);
            });
        }
        for i in 0..self.steps.len() {
            with(&|own| {
                own.steps.remove(i);
            });
            with(&|own| own.steps[i].after = 0);
            with(&|own| own.steps[i].act.size().into_iter().for_each(|size| *size = (*size).min(1)));
            with(&|own| own.steps[i].act.size().into_iter().for_each(|size| *size /= 2));
        }
        let plain = Ours::plain();
        with(&|own| own.ours.versions.clone_from(&plain.versions));
        with(&|own| own.ours.most_data = plain.most_data);
        with(&|own| own.ours.most_of_a_stream = plain.most_of_a_stream);
        with(&|own| own.ours.most_streams = plain.most_streams);
        with(&|own| own.ours.most_payload = plain.most_payload);
        with(&|own| (own.ours.exponent, own.ours.most_delay) = (plain.exponent, plain.most_delay));
        with(&|own| own.ours.most_ids = plain.most_ids);
        with(&|own| (own.ours.takes_datagrams, own.ours.takes_any_bit) = (true, false));
        with(&|own| own.ours.every = plain.every);
        with(&|own| own.ours.skips_one_in = plain.skips_one_in);
        with(&|own| own.ours.most_datagram = plain.most_datagram);
        with(&|own| (own.ours.spins, own.ours.hurries) = (plain.spins, plain.hurries));
        with(&|own| own.delay = 10_000);
        with(&|own| own.kind = "p256".to_string());
        let all: Vec<u16> = SUITES.iter().map(|(own, _)| *own).collect();
        with(&|own| (own.client.suites, own.server.suites) = (all.clone(), all.clone()));
        with(&|own| (own.client.groups, own.server.groups) = (vec![29], vec![29]));
        with(&|own| {
            (own.client.protocols, own.server.protocols) = (vec!["h3".to_string()], vec!["h3".to_string()]);
        });
        with(&|own| own.closes = Some((true, 0)));
        out
    }
}
