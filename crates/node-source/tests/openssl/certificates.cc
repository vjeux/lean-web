// Certificates as `d2i_X509(3)` reads them, and what each says of itself. They are made here from their fields, for the sentences of RFC 5280, 4.1 and 4.2, and nobody has signed them. These calls were written before the Lean. Whoever wrote
// them had read OpenSSL's `x_x509.c`, and `Crypto.Pkix.Certificate`, which is the reader that the Lean will ask.
#include <openssl/objects.h>
#include <openssl/x509.h>
#include <openssl/x509v3.h>

#include <ctime>

#include "said.h"

namespace {

unsigned char der[3000];
int at = 0;

int Digit(char c) { return c <= '9' ? c - '0' : c - 'a' + 10; }

// Octets, each by two digits.
void Put(const char* digits) {
  for (int i = 0; digits[i] != 0; i += 2) der[at++] = static_cast<unsigned char>(Digit(digits[i]) * 16 + Digit(digits[i + 1]));
}

// A tag, and its length in front of all that comes until `Close`.
int Open(int tag) {
  der[at++] = static_cast<unsigned char>(tag);
  return at;
}
void Close(int from) {
  const int n = at - from;
  const int more = n < 128 ? 1 : n < 256 ? 2 : 3;
  for (int i = at - 1; i >= from; i--) der[i + more] = der[i];
  at += more;
  if (more == 1) der[from] = static_cast<unsigned char>(n);
  if (more == 2) der[from] = 0x81;
  if (more == 2) der[from + 1] = static_cast<unsigned char>(n);
  if (more == 3) der[from] = 0x82;
  if (more == 3) der[from + 1] = static_cast<unsigned char>(n >> 8);
  if (more == 3) der[from + 2] = static_cast<unsigned char>(n & 255);
}

// The fields of a certificate (4.1), each with its tag and its length, but for `name`, `validity` and `extensions`, which are what is inside of these.
struct Fields {
  const char* version = "a003020102";
  const char* serial = "020101";
  const char* inner = "300d06092a864886f70d01010b0500";
  // C=SE, O=Orgé, CN=a name
  const char* issuer = "310b3009060355040613025345310e300c060355040a0c054f7267c3a9310f300d0603550403130661206e616d65";
  const char* validity = "170d3236303130323033303430355a170d3336303130323033303430355a";
  const char* subject = "310b3009060355040613025345";
  // The base point of P-256.
  const char* key = "3059301306072a8648ce3d020106082a8648ce3d030107034200046b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c2964fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5";
  const char* identifiers = "";
  // It is one of a CA.
  const char* extensions = "300f0603551d130101ff040530030101ff";
  const char* inside = "";
  const char* outer = "300d06092a864886f70d01010b0500";
  const char* signature = "03050000112233";
  const char* more = "";
};

void Make(const Fields& own) {
  at = 0;
  const int whole = Open(0x30);
  const int inside = Open(0x30);
  Put(own.version);
  Put(own.serial);
  Put(own.inner);
  for (const char* name : {own.issuer, own.validity, own.subject}) {
    const int from = Open(0x30);
    Put(name);
    Close(from);
  }
  Put(own.key);
  Put(own.identifiers);
  if (own.extensions != nullptr) {
    const int outside = Open(0xa3);
    const int from = Open(0x30);
    Put(own.extensions);
    Close(from);
    Close(outside);
  }
  Put(own.inside);
  Close(inside);
  Put(own.outer);
  Put(own.signature);
  Put(own.more);
  Close(whole);
}

void Object(const ASN1_OBJECT* own) {
  char text[80];
  N(OBJ_obj2txt(text, sizeof text, own, 1));
  S(text);
}
void Text(const ASN1_STRING* own) {
  N(ASN1_STRING_type(own));
  const int n = ASN1_STRING_length(own);
  N(n);
  if (n > 0) Bytes(ASN1_STRING_get0_data(own), n);
}
void Name(X509_NAME* own) {
  const int count = X509_NAME_entry_count(own);
  N(count);
  for (int i = 0; i < count; i++) {
    X509_NAME_ENTRY* entry = X509_NAME_get_entry(own, i);
    N(X509_NAME_ENTRY_set(entry));
    Object(X509_NAME_ENTRY_get_object(entry));
    Text(X509_NAME_ENTRY_get_data(entry));
    unsigned char* text = nullptr;
    const int n = ASN1_STRING_to_UTF8(&text, X509_NAME_ENTRY_get_data(entry));
    N(n);
    if (n > 0) Bytes(text, n);
    if (n >= 0) OPENSSL_free(text);
  }
  const unsigned char* whole = nullptr;
  size_t size = 0;
  N(X509_NAME_get0_der(own, &whole, &size));
  N(size);
  End();
}
void Time(const ASN1_TIME* own) {
  N(ASN1_TIME_check(own));
  tm parts;
  memset(&parts, 0, sizeof parts);
  const int done = ASN1_TIME_to_tm(own, &parts);
  N(done);
  if (done == 1) printf(" %d-%d-%d %d:%d:%d %d %d", parts.tm_year, parts.tm_mon, parts.tm_mday, parts.tm_hour, parts.tm_min, parts.tm_sec, parts.tm_wday, parts.tm_yday);
  BIO* bio = BIO_new(BIO_s_mem());
  N(ASN1_TIME_print(bio, own));
  char* text = nullptr;
  const int n = static_cast<int>(BIO_get_mem_data(bio, &text));
  printf(" [%.*s]", n, text);
  BIO_free_all(bio);
}

// What a certificate says, line by line.
void Whole(X509* own) {
  N(X509_get_version(own));
  BIGNUM* serial = ASN1_INTEGER_to_BN(X509_get_serialNumber(own), nullptr);
  char* digits = BN_bn2hex(serial);
  S(digits);
  OPENSSL_free(digits);
  BN_free(serial);
  N(X509_get_signature_nid(own));
  const ASN1_BIT_STRING* signature = nullptr;
  const X509_ALGOR* algorithm = nullptr;
  X509_get0_signature(&signature, &algorithm, own);
  Text(signature);
  const ASN1_OBJECT* object = nullptr;
  int kind = 0;
  const void* value = nullptr;
  X509_ALGOR_get0(&object, &kind, &value, algorithm);
  Object(object);
  N(kind);
  End();
  Time(X509_get0_notBefore(own));
  Time(X509_get0_notAfter(own));
  End();
  Name(X509_get_issuer_name(own));
  Name(X509_get_subject_name(own));
  const int count = X509_get_ext_count(own);
  N(count);
  for (int i = 0; i < count; i++) {
    X509_EXTENSION* one = X509_get_ext(own, i);
    Object(X509_EXTENSION_get_object(one));
    N(X509_EXTENSION_get_critical(one));
    Text(X509_EXTENSION_get_data(one));
  }
  N(X509_get_ext(own, count) == nullptr);
  N(X509_get_ext_by_NID(own, NID_basic_constraints, -1));
  N(X509_get_ext_by_NID(own, NID_basic_constraints, 0));
  End();
  // "i2d_TYPE() encodes the structure": what came in, when nobody has changed it.
  unsigned char* out = nullptr;
  const int n = i2d_X509(own, &out);
  N(n);
  N(n == at && memcmp(out, der, n) == 0);
  OPENSSL_free(out);
  End();
}

// `d2i_X509`: what it gives, and how far it has come. The first time a line says only whether there is a certificate, and how far behind the octets of `Make` it ends, for that much the texts say by themselves.
bool isShort = true;
// Those that the release takes and the texts don't, or the other way round, as the first lines say. What they say of themselves is asked of nobody.
bool IsDisputed(const char* what) {
  for (const char* one : {"extensions-with-nothing", "170b323630313032303330345a170d3336303130323033303430355a", "170d3236313330323033303430355a170d3236303233303033303430355a", "170d3234303232393233353936305a170d3233303232393233353935395a", "3100", "310a30080603550403020105"}) {
    if (strcmp(one, what) == 0) return true;
  }
  return false;
}
void Read(const char* what, int size) {
  if (!isShort && IsDisputed(what)) return;
  S(what);
  const unsigned char* p = der;
  X509* own = d2i_X509(nullptr, &p, size);
  N(own != nullptr);
  if (isShort) {
    if (own != nullptr) N(p - der - at);
    X509_free(own);
    ERR_clear_error();
    End();
    return;
  }
  N(p - der);
  End();
  if (own != nullptr) Whole(own);
  X509_free(own);
}
void Of(const char* what, const Fields& own) {
  Make(own);
  Read(what, at);
}

// 4.1.2.1: "Implementations SHOULD be prepared to accept any version certificate"; 4.1.2.9: extensions are for version 3, and then there is one at least.
void Versions() {
  Fields own;
  Of("as-it-is", own);
  for (const char* version : {"", "a003020100", "a003020101", "a003020103", "a0030201ff", "a00402020002", "a0020200", "a00402010200", "020102"}) {
    own.version = version;
    Of(version[0] == 0 ? "no-version" : version, own);
  }
  own.version = "";
  own.extensions = nullptr;
  Of("version-1", own);
  own.version = "a003020102";
  Of("no-extensions", own);
  own.extensions = "";
  Of("extensions-with-nothing", own);
}

// 4.1.2.2: numbers of up to 20 octets, and "serial numbers that are negative or zero" gracefully.
void Serials() {
  for (const char* serial : {"020100", "020180", "0201ff", "0202ff7f", "02020001", "0200", "02147fababababababababababababababababababab", "021501abababababababababababababababababababab", "0a0101"}) {
    Fields own;
    own.serial = serial;
    Of(serial, own);
  }
}

// 4.1.1.2 and 4.1.2.3: the algorithm stands twice, with or without parameters, and can be one that nobody knows.
void Algorithms() {
  Fields own;
  own.outer = "300d06092a864886f70d01010c0500";
  Of("two-algorithms", own);
  own.inner = "300506032a0304";
  own.outer = own.inner;
  Of("unknown-algorithm", own);
  own.inner = "3000";
  own.outer = own.inner;
  Of("no-algorithm", own);
}

// 4.1.2.5: UTCTime and GeneralizedTime, with seconds and in Greenwich Mean Time. YY from 50 on is 19YY, and below it 20YY.
void Times() {
  for (const char* validity : {"170d3439313233313233353935395a180f32303530303130313030303030305a", "170d3530303130313030303030305a180f39393939313233313233353935395a", "170b323630313032303330345a170d3336303130323033303430355a",
                               "17113236303130323033303430352b30313030170d3336303130323033303430355a", "181132303236303130323033303430352e355a170d3336303130323033303430355a", "130d3236303130323033303430355a170d3336303130323033303430355a",
                               "1700170133", "170d3236313330323033303430355a170d3236303233303033303430355a", "170d3234303232393233353936305a170d3233303232393233353935395a", "170d3236303130323033303430355a", ""}) {
    Fields own;
    own.validity = validity;
    Of(validity[0] == 0 ? "no-validity" : validity, own);
  }
}

// 4.1.2.4 and 4.1.2.6: a name with nothing in it, several attributes in one set, each kind of string, an attribute that nobody knows, and what the grammar has not.
void Names() {
  for (const char* subject : {"", "31143008060355040b13016130080603550403130162310a30080603550403140163", "310d300b06035504031e0400610062", "310d300b06035504031c0400000061", "3112301006092a864886f70d0109011603614062", "310a300806032a03040c0178",
                              "310b3009060355040303020061", "3100", "310730050603550403", "310a300806035504031301ff", "3009060355040613025345", "310a30080603550403020105", "310c300a06035504030c03ffc3a9"}) {
    Fields own;
    own.subject = subject;
    Of(subject[0] == 0 ? "no-subject" : subject, own);
  }
}

// 4.1.2.8, and 4.2: "each extension includes an OID and an ASN.1 structure"; one is there once; whether it is critical is FALSE when nobody says it.
void Inside() {
  Fields own;

  own.identifiers = "810200aa820204b0";
  Of("identifiers", own);
  own = Fields();
  for (const char* extensions : {"300b06032a03040101ff040178300f0603551d130101ff040530030101ff", "300f0603551d130101ff040530030101ff300f0603551d130101ff040530030101ff", "300c0603551d1301010004023000", "300b0603551d130101ff040178", "300f0603551d13010101040530030101ff",
                                 "30090603551d1304023000", "30080603551d130101ff", "30050603551d13", "3006040230000500"}) {
    own.extensions = extensions;
    Of(extensions, own);
  }
}

// 4.1: three fields, and nothing else behind them; the signature is a string of bits, with up to seven that don't count.
void Structure() {
  Fields own;
  own.more = "020101";
  Of("one-more", own);
  own = Fields();
  own.inside = "020101";
  Of("one-more-inside", own);
  own = Fields();
  own.key = "";
  Of("no-key", own);
  for (const char* signature : {"", "030100", "0300", "0303040010", "0303090010", "030304001f", "040400112233"}) {
    own = Fields();
    own.signature = signature;
    Of(signature[0] == 0 ? "no-signature" : signature, own);
  }
}

// 4.1: DER; and d2i_X509(3): "The functions can also understand BER forms". How many octets there are, and that it stops "to the byte following the parsed data".
void Forms() {
  const Fields own;
  Make(own);
  const int whole = at;
  for (int size : {0, 1, 2, 3, 4, 100, whole - 1, whole}) Read("cut", size);
  der[whole] = 5;
  der[whole + 1] = 0;
  Read("something-behind-it", whole + 2);
  der[0] = 0x31;
  Read("another-tag", whole);
  // A length that isn't said, with an end of its own, and one that is said with more octets than it needs. Both are for a certificate of more than 255 octets, whose own length takes three.
  Fields longer;
  longer.identifiers = "810200aa820204b0";
  Make(longer);
  N(der[1] == 0x82);
  End();
  const int all = at;
  der[1] = 0x80;
  for (int i = 2; i < all - 2; i++) der[i] = der[i + 2];
  der[all - 2] = 0;
  der[all - 1] = 0;
  Read("no-length", all);
  Make(longer);
  for (int i = all - 1; i >= 4; i--) der[i + 1] = der[i];
  der[1] = 0x83;
  der[4] = der[3];
  der[3] = der[2];
  der[2] = 0;
  Read("a-long-length", all + 1);
}

// X509_up_ref(3), X509_dup(3), X509_cmp(3) and X509_digest(3).
void Several() {
  Fields own;
  Make(own);
  const unsigned char* p = der;
  X509* one = d2i_X509(nullptr, &p, at);
  X509* other = X509_dup(one);
  N(X509_up_ref(one));
  X509_free(one);
  N(X509_cmp(one, other));
  N(X509_cmp(one, one));
  own.serial = "020102";
  Make(own);
  p = der;
  X509* third = d2i_X509(nullptr, &p, at);
  N(X509_cmp(one, third) != 0);
  N(X509_cmp(one, third) == -X509_cmp(third, one));
  End();
  for (X509* of : {one, other, third}) {
    unsigned char digest[64];
    unsigned int size = 0;
    N(X509_digest(of, EVP_sha256(), digest, &size));
    N(size);
    Bytes(digest, size);
    N(X509_check_issued(one, of));
    End();
    X509_free(of);
  }
  X509_free(nullptr);
}

}  // namespace

void calls() {
  for (bool is : {true, false}) {
    isShort = is;
    Versions();
    Serials();
    Algorithms();
    Times();
    Names();
    Inside();
    Structure();
    Forms();
  }
  Several();
}
