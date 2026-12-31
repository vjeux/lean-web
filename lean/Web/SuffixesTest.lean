import Web.Suffixes

/-!
# The algorithm of the Public Suffix List, on hosts

What `Web.Suffixes` gives for hosts of the list's page (`docs/format.md` of its repository, “Example”, with the rules that the pinned file has for them), and for what its “Algorithm” says of a host that no
rule matches and of a trailing dot. The rules are ten thousand, canonicalized by UTS #46 when they are first asked for, which is for compiled code: `#guard` runs it when the module is built. The 78 hosts of the
list's own `tests/test_psl.txt` are a suite (spec 020 FR10).
-/

namespace Web.SuffixesTest

open Web.Suffixes

def s (x : String) : List Nat := Ecma.Utf16.unitsOfString x

/-- The public suffix and the registrable domain of a host. -/
def both (host : String) : List Nat × Option (List Nat) := (publicSuffix (s host), registrableDomain (s host))

/-- spec 020 FR10 (URL §3.2; the list's “Algorithm”): the prevailing rule is the longest that matches, an exception rule wins and loses its leftmost label, and with no rule `*` prevails, so that the last label
is the public suffix. A domain that is its own public suffix has no registrable domain, and a trailing dot stays (Note 3). The page's example has `*.hokkaido.jp` with `!pref.hokkaido.jp`; the file has
`hokkaido.jp` and its towns instead, and `*.kobe.jp` with `!city.kobe.jp`. -/
def rules_prevail_as_the_algorithm_says : Bool :=
  both "a.b.example.com" == (s "com", some (s "example.com")) &&
  both "com" == (s "com", none) &&
  both "foo.bar.hokkaido.jp" == (s "hokkaido.jp", some (s "bar.hokkaido.jp")) &&
  both "b.c.kobe.jp" == (s "c.kobe.jp", some (s "b.c.kobe.jp")) &&
  both "www.city.kobe.jp" == (s "kobe.jp", some (s "city.kobe.jp")) &&
  both "a.b.example.example" == (s "example", some (s "example.example")) &&
  both "example.com." == (s "com.", some (s "example.com."))
#guard rules_prevail_as_the_algorithm_says

/-- spec 020 FR10: the list writes its rules in Unicode, and a host of the URL Standard is in Punycode; the rule `公司.cn` matches `xn--55qx5d.cn` (“lowercase, Punycode (RFC 3492) - prior to being compared”). -/
def rules_are_compared_in_punycode : Bool :=
  both "www.xn--85x722f.xn--55qx5d.cn" == (s "xn--55qx5d.cn", some (s "xn--85x722f.xn--55qx5d.cn"))
#guard rules_are_compared_in_punycode

end Web.SuffixesTest
