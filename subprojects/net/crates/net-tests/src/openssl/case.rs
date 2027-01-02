//! Connections that nobody wrote: what each side is told, and what happens on them.

use serde::{Deserialize, Serialize};
use serde_json::{Value, json};

use crate::random::Random;

pub const NEW: u16 = 0x0304;
pub const OLD: u16 = 0x0303;

/// The cipher suites of TLS 1.3, and those of TLS 1.2 that a browser can be told to offer: their numbers, and what OpenSSL calls them.
pub const SUITES: [(u16, &str); 30] = [
    (0x1301, "TLS_AES_128_GCM_SHA256"),
    (0x1302, "TLS_AES_256_GCM_SHA384"),
    (0x1303, "TLS_CHACHA20_POLY1305_SHA256"),
    (0x1304, "TLS_AES_128_CCM_SHA256"),
    (0xc02b, "ECDHE-ECDSA-AES128-GCM-SHA256"),
    (0xc02f, "ECDHE-RSA-AES128-GCM-SHA256"),
    (0xc02c, "ECDHE-ECDSA-AES256-GCM-SHA384"),
    (0xc030, "ECDHE-RSA-AES256-GCM-SHA384"),
    (0xcca9, "ECDHE-ECDSA-CHACHA20-POLY1305"),
    (0xcca8, "ECDHE-RSA-CHACHA20-POLY1305"),
    (0x009e, "DHE-RSA-AES128-GCM-SHA256"),
    (0x009f, "DHE-RSA-AES256-GCM-SHA384"),
    (0xccaa, "DHE-RSA-CHACHA20-POLY1305"),
    // From here on they have no AEAD with a new key for each connection, and stand behind the others in a ClientHello (BCP 195).
    (0xc009, "ECDHE-ECDSA-AES128-SHA"),
    (0xc00a, "ECDHE-ECDSA-AES256-SHA"),
    (0xc013, "ECDHE-RSA-AES128-SHA"),
    (0xc014, "ECDHE-RSA-AES256-SHA"),
    (0xc023, "ECDHE-ECDSA-AES128-SHA256"),
    (0xc024, "ECDHE-ECDSA-AES256-SHA384"),
    (0xc027, "ECDHE-RSA-AES128-SHA256"),
    (0xc028, "ECDHE-RSA-AES256-SHA384"),
    (0x009c, "AES128-GCM-SHA256"),
    (0x009d, "AES256-GCM-SHA384"),
    (0x002f, "AES128-SHA"),
    (0x0035, "AES256-SHA"),
    (0x003c, "AES128-SHA256"),
    (0x003d, "AES256-SHA256"),
    (0x0033, "DHE-RSA-AES128-SHA"),
    (0x0039, "DHE-RSA-AES256-SHA"),
    (0x0067, "DHE-RSA-AES128-SHA256"),
];
const NEW_SUITES: usize = 4;
const PREFERRED: usize = 13;

pub fn suite(number: u16) -> &'static str {
    SUITES.iter().find(|(own, _)| *own == number).map_or("", |(_, name)| name)
}

/// The groups, and what OpenSSL calls them.
pub const GROUPS: [(u16, &str); 11] = [
    (4588, "X25519MLKEM768"),
    (29, "X25519"),
    (23, "secp256r1"),
    (24, "secp384r1"),
    (25, "secp521r1"),
    (30, "X448"),
    (256, "ffdhe2048"),
    (257, "ffdhe3072"),
    (258, "ffdhe4096"),
    (4587, "SecP256r1MLKEM768"),
    (4589, "SecP384r1MLKEM1024"),
];

/// The schemes of signatures that a client offers.
pub const SCHEMES: [(u16, &str); 16] = [
    (0x0403, "ecdsa_secp256r1_sha256"),
    (0x0804, "rsa_pss_rsae_sha256"),
    (0x0401, "rsa_pkcs1_sha256"),
    (0x0503, "ecdsa_secp384r1_sha384"),
    (0x0805, "rsa_pss_rsae_sha384"),
    (0x0501, "rsa_pkcs1_sha384"),
    (0x0603, "ecdsa_secp521r1_sha512"),
    (0x0806, "rsa_pss_rsae_sha512"),
    (0x0601, "rsa_pkcs1_sha512"),
    (0x0807, "ed25519"),
    (0x0809, "rsa_pss_pss_sha256"),
    (0x080a, "rsa_pss_pss_sha384"),
    (0x080b, "rsa_pss_pss_sha512"),
    (0x0904, "mldsa44"),
    (0x0905, "mldsa65"),
    (0x0906, "mldsa87"),
];

/// The places for values that mean nothing, as `Net.Run.Tls` calls them.
const PLACES: [&str; 8] = ["suite", "group", "version", "scheme", "mode", "protocol", "first", "last"];

fn names<'a>(numbers: &[u16], of: &'a [(u16, &'a str)]) -> Vec<&'a str> {
    numbers
        .iter()
        .filter_map(|number| of.iter().find(|(own, _)| own == number))
        .map(|(_, name)| *name)
        .collect()
}

/// The keys that a server can have at the same time are of different kinds: OpenSSL has a place for each.
const KINDS: [&[&str]; 5] = [
    &["p256", "p384", "p521"],
    &["rsa"],
    &["rsa-pss"],
    &["ed25519"],
    &["ml-dsa-44", "ml-dsa-65", "ml-dsa-87"],
];

/// The kinds of keys that a client has for itself, each with the first scheme that it signs with, and its group.
const OWN: [(&str, u16, Option<u16>); 5] = [
    ("p256", 0x0403, Some(23)),
    ("p384", 0x0503, Some(24)),
    ("p521", 0x0603, Some(25)),
    ("ed25519", 0x0807, None),
    ("rsa", 0x0804, None),
];

#[expect(clippy::trivially_copy_pass_by_ref, reason = "serde asks with a reference")]
fn is_false(own: &bool) -> bool {
    !own
}

#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
pub struct Client {
    pub versions: Vec<u16>,
    pub suites: Vec<u16>,
    pub groups: Vec<u16>,
    /// Those that it sends a share for.
    pub shares: Vec<u16>,
    pub schemes: Vec<u16>,
    pub protocols: Vec<String>,
    pub name: Option<String>,
    pub takes_tickets: bool,
    pub takes_status: bool,
    pub starts_early: bool,
    pub renegotiates: bool,
    /// Where in its ClientHello values stand that mean nothing (RFC 8701).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub greases: Vec<String>,
    /// Whether a ticket of TLS 1.2 goes out without an ID beside it (RFC 5077, 3.4).
    #[serde(default, skip_serializing_if = "is_false")]
    pub hides_ticket: bool,
    /// Whether it sends before the server's Finished also with a key exchange, a prime or a certificate that RFC 7918, 5.3 does not list.
    #[serde(default, skip_serializing_if = "is_false")]
    pub starts_always: bool,
    /// How many bytes a record for it may have (RFC 8449). OpenSSL does not know this and sends longer ones, so that nothing is asked of it.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub limit: Option<u16>,
    /// The kind of its own key.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub own: Option<String>,
}

impl Client {
    pub fn suite_names(&self) -> String {
        names(&self.suites, &SUITES).join(":")
    }

    /// With a `*` in front of those with a share.
    pub fn group_names(&self) -> String {
        let name = |number: &u16| {
            let mark = if self.shares.contains(number) { "*" } else { "" };
            format!("{mark}{}", names(&[*number], &GROUPS).join(""))
        };
        self.groups.iter().map(name).collect::<Vec<_>>().join(":")
    }

    pub fn scheme_names(&self) -> String {
        names(&self.schemes, &SCHEMES).join(":")
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
pub struct Server {
    pub versions: Vec<u16>,
    pub kinds: Vec<String>,
    pub ciphers: String,
    pub groups: String,
    pub protocols: Vec<String>,
    /// Whether it takes the order of its own suites.
    pub prefers: bool,
    pub has_tickets: bool,
    /// Its OCSP response, which is any bytes.
    pub status: String,
    /// How many bytes its records have at most; 0 for as many as they can.
    pub fragment: usize,
    /// Whether it wants a certificate of the client: `none`, `asked`, or `needed`.
    pub certificate: String,
}

/// What the server here is told, when the client is Node's.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
#[expect(clippy::struct_excessive_bools, reason = "each is a choice by itself")]
pub struct Served {
    /// Whether a HelloRetryRequest has a cookie, whether one goes out each time, and whether the server keeps nothing else of the first ClientHello.
    pub cookies: bool,
    pub proves_address: bool,
    pub forgets: bool,
    /// Whether a group with a share goes before a better one.
    pub saves_round_trip: bool,
    pub tells_groups: bool,
    /// How many tickets go out, and whether they do with its own Finished.
    pub tickets: usize,
    pub is_ahead: bool,
    /// How many zeros stand behind application data, and whether messages share their records.
    pub padding: usize,
    pub coalesces: bool,
    /// In TLS 1.2 how many blocks stand behind a record that it does not need, and by which of the two ways of RFC 5246, 7.4.7.1 a wrong secret is another one.
    pub more_blocks: usize,
    pub hides_version: bool,
}

impl Served {
    fn random(random: &mut Random) -> Served {
        let cookies = random.percent(40);
        Served {
            cookies,
            proves_address: cookies && random.percent(50),
            forgets: cookies && random.percent(70),
            saves_round_trip: random.percent(70),
            tells_groups: random.percent(30),
            tickets: 1 + random.below(3),
            is_ahead: random.percent(30),
            padding: random.pick(&[0, 0, 0, 1, 100, 20_000]),
            coalesces: random.percent(70),
            more_blocks: random.pick(&[0, 0, 0, 1, 15]),
            hides_version: random.percent(30),
        }
    }
}

/// What is done behind the handshake.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum Step {
    /// The client sends so many bytes.
    Send(usize),
    /// The server does.
    Answer(usize),
    /// In TLS 1.3 the client asks for new keys of both.
    Update,
    /// In TLS 1.2 the client begins another handshake.
    Renew,
    /// In TLS 1.2 the server asks for one.
    Asked,
}

/// An end that does not have `encrypt_then_mac`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum End {
    Here,
    There,
}

/// A bit of what the server sends is another one.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct Change {
    pub byte: usize,
    pub bit: u8,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Case {
    /// What the random bytes of the client come from, and where the bytes of the transport are cut.
    pub seed: u64,
    pub client: Client,
    pub server: Server,
    /// How many connections there are, each with the session of the one before.
    pub connections: usize,
    pub steps: Vec<Step>,
    pub change: Option<Change>,
    /// The server is here, and the client is Node's.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub served: Option<Served>,
    /// The end without `encrypt_then_mac`, so that in CBC mode the MAC is encrypted with the content (RFC 7366, 2). Without one it stands behind what is encrypted.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub mac_first: Option<End>,
    /// The end here takes the other way of the MAC in every other handshake of a connection, also back to the one that goes first. No stack here does that (RFC 7366, 3.1), and Node's end goes
    /// along (`DIFFERENCES.md`, "Node").
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub turns: bool,
}

fn protocols(random: &mut Random) -> Vec<String> {
    let all = ["h2", "http/1.1", "webrtc"].map(str::to_string);
    if random.percent(40) { Vec::new() } else { random.some(&all) }
}

fn versions(random: &mut Random) -> Vec<u16> {
    random.pick(&[vec![NEW, OLD], vec![NEW, OLD], vec![OLD], vec![NEW]])
}

impl Case {
    pub fn random(random: &mut Random) -> Case {
        let mut client = Client::random(random);
        let mut server = Server::random(random);
        let served = random.percent(50).then(|| Served::random(random));
        if served.is_some() {
            // What only a client here does.
            client.greases.clear();
            (client.limit, client.starts_early, client.starts_always) = (None, false, false);
            (client.hides_ticket, client.renegotiates, server.fragment) = (false, true, 0);
            if !server.has_suites() {
                let new = server.versions.contains(&NEW);
                let all = if new { &SUITES[..NEW_SUITES] } else { &SUITES[NEW_SUITES..] };
                server.ciphers = format!("{}:{}", random.pick(all).1, server.ciphers);
            }
        }
        let steps = (0..random.below(5)).map(|_| Step::random(random)).collect();
        let change = random.percent(25).then(|| {
            let most = random.pick(&[100, 1_000, 5_000]);
            Change { byte: random.below(most), bit: u8::try_from(random.below(8)).unwrap_or(0) }
        });
        let connections = if change.is_none() && random.percent(40) { 2 + random.below(2) } else { 1 };
        let mac_first = random.percent(30).then(|| random.pick(&[End::Here, End::There]));
        // One that lacks the newer way cannot turn.
        let turns = mac_first != Some(End::There) && random.percent(30);
        Case { seed: random.next(), client, server, connections, steps, change, served, mac_first, turns }
    }

    /// What the end here chooses about the MAC in CBC mode. OpenSSL uses such a suite also where the MAC goes first, which RFC 9325, 4.2 has against it, so that the end here does then too.
    pub fn choices(&self) -> Value {
        json!({ "encryptsFirst": self.mac_first != Some(End::Here), "takesMacFirst": self.mac_first.is_some() })
    }

    /// Whether Node's end leaves out `encrypt_then_mac`.
    pub fn is_mac_first_there(&self) -> bool {
        self.mac_first == Some(End::There)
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
        if let Some(served) = &self.served {
            let change = |to: &dyn Fn(&mut Served)| {
                let mut own = served.clone();
                to(&mut own);
                Some(own)
            };
            with(&|own| own.served = change(&|own| own.forgets = false));
            with(&|own| {
                own.served =
                    change(&|own| (own.cookies, own.proves_address, own.forgets) = (false, false, false))
            });
            with(&|own| own.served = change(&|own| own.saves_round_trip = true));
            with(&|own| own.served = change(&|own| own.tells_groups = false));
            with(&|own| own.served = change(&|own| own.tickets = 1));
            with(&|own| own.served = change(&|own| own.is_ahead = false));
            with(&|own| own.served = change(&|own| own.padding = 0));
            with(&|own| own.served = change(&|own| own.coalesces = true));
            with(&|own| own.served = change(&|own| own.more_blocks = 0));
            with(&|own| own.served = change(&|own| own.hides_version = false));
        }
        with(&|own| own.turns = false);
        with(&|own| own.mac_first = None);
        with(&|own| own.connections = 1);
        with(&|own| own.connections = own.connections.min(2));
        with(&|own| own.steps.clear());
        for i in 0..self.steps.len() {
            with(&|own| {
                own.steps.remove(i);
            });
            with(&|own| match &mut own.steps[i] {
                Step::Send(size) | Step::Answer(size) => *size = (*size).min(1),
                _ => {}
            });
        }
        with(&|own| own.client.own = None);
        with(&|own| own.client.limit = None);
        for i in 0..self.client.greases.len() {
            with(&|own| {
                own.client.greases.remove(i);
            });
        }
        with(&|own| own.client.name = None);
        with(&|own| own.client.protocols.clear());
        with(&|own| own.server.protocols.clear());
        with(&|own| own.server.status.clear());
        with(&|own| own.server.fragment = 0);
        with(&|own| own.server.certificate = "none".to_string());
        with(&|own| own.client.takes_status = false);
        with(&|own| own.client.takes_tickets = true);
        with(&|own| own.client.starts_early = false);
        with(&|own| own.client.starts_always = false);
        with(&|own| own.client.hides_ticket = false);
        with(&|own| own.client.renegotiates = true);
        with(&|own| own.server.has_tickets = true);
        with(&|own| own.server.prefers = false);
        for i in 0..self.client.versions.len() {
            with(&|own| {
                own.client.versions.remove(i);
            });
        }
        for i in 0..self.server.versions.len() {
            with(&|own| {
                own.server.versions.remove(i);
            });
        }
        for i in 0..self.server.kinds.len() {
            with(&|own| {
                own.server.kinds.remove(i);
            });
        }
        for i in 0..self.client.suites.len() {
            with(&|own| {
                own.client.suites.remove(i);
            });
        }
        for i in 0..self.client.groups.len() {
            with(&|own| {
                let group = own.client.groups.remove(i);
                own.client.shares.retain(|own| *own != group);
            });
        }
        for i in 0..self.client.schemes.len() {
            with(&|own| {
                own.client.schemes.remove(i);
            });
        }
        let shorter = |list: &str, i: usize| {
            let all: Vec<&str> = list.split(':').collect();
            let left: Vec<&str> =
                all.iter().enumerate().filter(|(j, _)| *j != i).map(|(_, own)| *own).collect();
            if left.is_empty() { list.to_string() } else { left.join(":") }
        };
        for i in 0..self.server.ciphers.split(':').count() {
            with(&|own| own.server.ciphers = shorter(&own.server.ciphers, i));
        }
        for i in 0..self.server.groups.split(':').count() {
            with(&|own| own.server.groups = shorter(&own.server.groups, i));
        }
        // An offer has something of each, and the suites of its versions.
        out.retain(|own| {
            let client = &own.client;
            let is_new = |suite: &u16| SUITES[..NEW_SUITES].iter().any(|(own, _)| own == suite);
            let can_sign = |kind: &String| {
                let is_one = |(own, scheme, group): &(&str, u16, Option<u16>)| {
                    own == kind
                        && client.schemes.contains(scheme)
                        && group.is_none_or(|own| client.groups.contains(&own))
                };
                OWN.iter().any(is_one)
            };
            client.own.iter().all(can_sign)
                && !client.groups.is_empty()
                && !client.schemes.is_empty()
                && !own.server.kinds.is_empty()
                && !own.server.versions.is_empty()
                && (own.served.is_none() || own.server.has_suites())
                && client.versions.contains(&NEW) == client.suites.iter().any(is_new)
                && client.versions.contains(&OLD) == client.suites.iter().any(|suite| !is_new(suite))
        });
        out
    }
}

impl Client {
    fn random(random: &mut Random) -> Client {
        let versions = versions(random);
        let known = |numbers: &[(u16, &str)]| numbers.iter().map(|(number, _)| *number).collect::<Vec<_>>();
        let mut suites = Vec::new();
        if versions.contains(&NEW) {
            suites.extend(random.some(&known(&SUITES[..NEW_SUITES])));
        }
        if versions.contains(&OLD) {
            let preferred = random.some(&known(&SUITES[NEW_SUITES..PREFERRED]));
            suites.extend(if random.percent(80) { preferred } else { Vec::new() });
            suites.extend(random.some(&known(&SUITES[PREFERRED..])));
        }
        let groups = random.some(&known(&GROUPS));
        // Not more than two at a time, for each costs time.
        let shares: Vec<u16> = match random.below(10) {
            0 => Vec::new(),
            1..=6 => groups[..1].to_vec(),
            _ => groups[..groups.len().min(2)].to_vec(),
        };
        let shares = if versions.contains(&NEW) { shares } else { Vec::new() };
        // Most times all of them: few servers have a key that goes with one of three.
        let schemes = if random.percent(70) { known(&SCHEMES) } else { random.some(&known(&SCHEMES)) };
        // An offer is one that a client means: OpenSSL's own takes out the suites whose keys sign with none of its schemes.
        let is_new = |number: &u16| SUITES[..NEW_SUITES].iter().any(|(own, _)| own == number);
        let is_rsa =
            |scheme: &u16| scheme >> 8 == 8 && !(7..=8).contains(&(scheme & 0xff)) || scheme & 0xff == 1;
        let has_rsa = schemes.iter().any(is_rsa);
        let has_curves = schemes.iter().any(|scheme| !is_rsa(scheme) && scheme >> 8 != 9);
        suites.retain(|own| is_new(own) || if suite(*own).contains("ECDSA") { has_curves } else { has_rsa });
        if versions.contains(&OLD) && suites.iter().all(is_new) {
            suites.extend(if has_rsa { [0xc02f] } else { [0xc02b] });
        }
        // OpenSSL signs with no scheme that it does not take of others, and its server wants the curve of the key among the groups of a client of TLS 1.2.
        let own = random.pick(&OWN);
        let is_one = schemes.contains(&own.1) && own.2.is_none_or(|own| groups.contains(&own));
        let own = (random.percent(50) && is_one).then(|| own.0.to_string());
        Client {
            versions,
            suites,
            groups,
            shares,
            schemes,
            protocols: protocols(random),
            name: random.percent(80).then(|| "localhost".to_string()),
            takes_tickets: random.percent(80),
            takes_status: random.percent(40),
            starts_early: random.percent(20),
            renegotiates: random.percent(80),
            hides_ticket: random.percent(30),
            starts_always: random.percent(40),
            greases: if random.percent(40) { random.some(&PLACES.map(str::to_string)) } else { Vec::new() },
            limit: random.percent(10).then(|| random.pick(&[64, 500, 4_000, 16_385])),
            own,
        }
    }
}

impl Server {
    /// Whether it has a suite for TLS 1.3, if it speaks that, and else one for TLS 1.2.
    fn has_suites(&self) -> bool {
        let is_new = self.versions.contains(&NEW);
        self.ciphers.split(':').any(|name| name.starts_with("TLS_") == is_new)
    }

    fn random(random: &mut Random) -> Server {
        let kinds = random.some(&KINDS).into_iter().map(|own| random.pick(own).to_string()).collect();
        let suites = if random.percent(50) { SUITES.to_vec() } else { random.some(&SUITES) };
        let groups = if random.percent(50) { GROUPS.to_vec() } else { random.some(&GROUPS) };
        let join = |all: &[(u16, &str)]| all.iter().map(|(_, name)| *name).collect::<Vec<_>>().join(":");
        let status = if random.percent(50) {
            let size = 1 + random.below(400);
            random.bytes(size)
        } else {
            Vec::new()
        };
        Server {
            versions: versions(random),
            kinds,
            ciphers: join(&suites),
            groups: join(&groups),
            protocols: protocols(random),
            prefers: random.percent(50),
            has_tickets: random.percent(60),
            status: status.iter().map(|byte| format!("{byte:02x}")).collect(),
            fragment: random.pick(&[0, 0, 0, 512, 1_000, 16_384]),
            certificate: random.pick(&["none", "none", "asked", "needed"]).to_string(),
        }
    }
}

impl Step {
    fn random(random: &mut Random) -> Step {
        const SIZES: [usize; 8] = [1, 2, 100, 1_000, 16_383, 16_384, 16_385, 50_000];
        match random.below(9) {
            0..=2 => Step::Send(random.pick(&SIZES)),
            3..=5 => Step::Answer(random.pick(&SIZES)),
            6 => Step::Update,
            7 => Step::Renew,
            _ => Step::Asked,
        }
    }
}
