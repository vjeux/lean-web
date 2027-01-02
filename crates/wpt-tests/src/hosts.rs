//! The hosts and ports of WPT's server, as its default configuration has them (`tools/serve/serve.py` and `tools/wptrunner/wptrunner/environment.py` at the pinned commit). No name here is one of the internet: `.test` is kept
//! for this (RFC 6761 §6.2).

/// The host of the tests.
pub const HOST: &str = "web-platform.test";

/// Another site, which the tests call `alt`.
const OTHER: &str = "not-web-platform.test";

/// The names in front of a host, and as they stand in an address. A host has each of them, and two of them in a row.
const SUBDOMAINS: [(&str, &str); 5] = [
    ("www", "www"),
    ("www1", "www1"),
    ("www2", "www2"),
    ("天気の良い日", "xn--n8j6ds53lwwkrqhv28a"),
    ("élève", "xn--lve-6lad"),
];

/// One that no server has, so that whoever asks it gets a network error.
const NOBODY: &str = "nonexistent";

const PORTS: [(&str, &[u16]); 13] = [
    ("http", &[8000, 8001]),
    ("http-local", &[8002]),
    ("http-public", &[8003]),
    ("https", &[8443, 8444]),
    ("https-local", &[8445]),
    ("https-public", &[8446]),
    ("ws", &[8888]),
    ("wss", &[8889]),
    ("h2", &[9000]),
    ("webtransport-h3", &[11000]),
    ("websocket-h3", &[11001]),
    ("websocket-h3-https", &[11001]),
    ("dns", &[8053]),
];

/// The name of a host by what a template calls it: `hosts[alt][www]`.
pub fn domain(of: &str, subdomain: &str) -> Option<String> {
    let host = match of {
        "" => HOST,
        "alt" => OTHER,
        _ => return None,
    };
    if subdomain.is_empty() {
        return Some(host.to_string());
    }
    let one = |name: &str| match name {
        NOBODY => Some(NOBODY),
        name => SUBDOMAINS.iter().find(|(own, _)| *own == name).map(|(_, written)| *written),
    };
    let names: Vec<&str> = subdomain.split('.').map(one).collect::<Option<_>>()?;
    (names.len() <= 2).then(|| format!("{}.{host}", names.join(".")))
}

/// The port of a scheme, by its number in the list.
pub fn port(scheme: &str, at: usize) -> Option<u16> {
    PORTS.iter().find(|(own, _)| *own == scheme).and_then(|(_, ports)| ports.get(at)).copied()
}

/// Whether the server answers here, for an address of `http` or `https`.
pub fn is_served(scheme: &str, host: &str, port: u16) -> bool {
    let schemes: &[&str] = match scheme {
        "http" => &["http", "http-local", "http-public"],
        "https" => &["https", "https-local", "https-public", "h2"],
        _ => return false,
    };
    let is_open = PORTS.iter().any(|(own, ports)| schemes.contains(own) && ports.contains(&port));
    let in_front = [OTHER, HOST].iter().find_map(|own| host.strip_suffix(own));
    let is_known = |name: &str| SUBDOMAINS.iter().any(|(_, written)| *written == name);
    let is_host = in_front.is_some_and(|names| {
        let names = names.strip_suffix('.').map(|names| names.split('.').collect::<Vec<_>>());
        names.map_or(host == HOST || host == OTHER, |names| {
            names.len() <= 2 && names.into_iter().all(is_known)
        })
    });
    is_open && is_host
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 004 FR2: the hosts and ports are those of the suite's default configuration, and nobody answers at any other.
    #[test]
    fn hosts_are_those_of_the_suite() {
        assert_eq!(domain("", "").as_deref(), Some("web-platform.test"));
        assert_eq!(domain("alt", "www1.élève").as_deref(), Some("www1.xn--lve-6lad.not-web-platform.test"));
        assert_eq!(domain("", "nonexistent").as_deref(), Some("nonexistent.web-platform.test"));
        assert_eq!([domain("", "www3"), domain("x", ""), domain("", "www.www.www")], [None, None, None]);
        assert_eq!(
            [port("http", 1), port("https", 0), port("http", 2), port("x", 0)],
            [Some(8001), Some(8443), None, None]
        );
        for (scheme, host, port, is) in [
            ("http", "web-platform.test", 8000, true),
            ("http", "www2.www.not-web-platform.test", 8001, true),
            ("https", "xn--lve-6lad.web-platform.test", 9000, true),
            ("http", "nonexistent.web-platform.test", 8000, false),
            ("http", "web-platform.test", 8443, false),
            ("https", "web-platform.test", 443, false),
            ("http", "x-web-platform.test", 8000, false),
            ("http", ".web-platform.test", 8000, false),
            ("ws", "web-platform.test", 8888, false),
            ("http", "example.com", 8000, false),
        ] {
            assert_eq!(is_served(scheme, host, port), is, "{scheme}://{host}:{port}");
        }
    }
}
