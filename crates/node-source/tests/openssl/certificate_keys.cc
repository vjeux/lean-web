// The key of a certificate and the signature on it: X509_get_pubkey(3), X509_PUBKEY_new(3), X509_check_private_key(3) and X509_verify(3), and for how a key stands in a certificate RFC 3279, 2.3, RFC 5480, 2, RFC 8410, 3 and 4, and RFC 4055,
// 1.2 and 3.1. These calls were written before the Lean.
#include <openssl/pem.h>

#include "certificates.h"
#include "keys.h"

namespace {

// The end of a line without the errors that are there.
void Line() {
  printf("\n");
  fflush(stdout);
}

char info[3000];
// A SubjectPublicKeyInfo: its algorithm, and its key behind the octet that says that no bit is left over.
void Info(const char* algorithm, const char* key) {
  static char bits[2000];
  static char wrapped[2000];
  static char both[3000];
  static char row[1000];
  snprintf(bits, sizeof bits, "00%s", key);
  Wrap(wrapped, sizeof wrapped, "03", bits);
  Wrap(row, sizeof row, "30", algorithm);
  snprintf(both, sizeof both, "%s%s", row, wrapped);
  Wrap(info, sizeof info, "30", both);
}

// RSAPublicKey (RFC 3279, 2.3.1), DSAPublicKey (2.3.2) and Dss-Parms.
void Integer(char* to, size_t size, const char* digits) {
  static char own[1000];
  snprintf(own, sizeof own, "%s%s", Digit(digits[0]) >= 8 ? "00" : "", digits);
  Wrap(to, size, "02", own);
}
char rsa[1000];
void Rsa() {
  static char n[600];
  static char both[700];
  Integer(n, sizeof n, rsa1024_n);
  snprintf(both, sizeof both, "%s%s", n, "0203010001");
  Wrap(rsa, sizeof rsa, "30", both);
}

const char* const kRsa = "06092a864886f70d010101";
const char* const kPss = "06092a864886f70d01010a";
const char* const kDsa = "06072a8648ce380401";
const char* const kCurve = "06072a8648ce3d0201";
const char* const kP256 = "06082a8648ce3d030107";

X509* WithKey() {
  Fields own;
  own.key = info;
  extensions[0] = 0;
  return Certificate(own);
}

// One that the release takes and the text doesn't. What it is, and how it is written again, is asked of nobody.
bool IsDisputed(const char* what) { return strcmp(what, "p256-hybrid") == 0; }

// Whether the key can be had, what it is, and the octets of its information, which "encodes an EVP_PKEY structure using SubjectPublicKeyInfo format".
void Key(const char* what) {
  X509* own = WithKey();
  S(what);
  N(own != nullptr);
  EVP_PKEY* key = X509_get_pubkey(own);
  N(key != nullptr);
  N(X509_get0_pubkey(own) == key);
  Line();
  if (key != nullptr && !IsDisputed(what)) {
    S(EVP_PKEY_get0_type_name(key));
    N(EVP_PKEY_get_bits(key));
  }
  if (IsDisputed(what)) ERR_clear_error();
  End();
  X509_PUBKEY* inside = X509_get_X509_PUBKEY(own);
  unsigned char* octets = nullptr;
  const int n = i2d_X509_PUBKEY(inside, &octets);
  N(n);
  // It stands in the certificate as it was.
  int found = 0;
  for (int i = 0; i + n <= at; i++)
    if (memcmp(der + i, octets, n) == 0) found = 1;
  N(found);
  Line();
  if (IsDisputed(what)) {
    Line();
    Line();
    OPENSSL_free(octets);
    EVP_PKEY_free(key);
    X509_free(own);
    return;
  }
  const unsigned char* p = octets;
  EVP_PKEY* again = d2i_PUBKEY(nullptr, &p, n);
  N(again != nullptr);
  N(p - octets);
  if (again != nullptr && key != nullptr) N(EVP_PKEY_eq(again, key));
  End();
  if (key != nullptr) {
    BIO* bio = BIO_new(BIO_s_mem());
    N(i2d_PUBKEY_bio(bio, key));
    char* text = nullptr;
    const int size = static_cast<int>(BIO_get_mem_data(bio, &text));
    N(size);
    N(size == n && memcmp(text, octets, n) == 0);
    BIO_free_all(bio);
  }
  End();
  OPENSSL_free(octets);
  EVP_PKEY_free(again);
  EVP_PKEY_free(key);
  X509_free(own);
}

void Keys() {
  char algorithm[1000];
  Rsa();
  snprintf(algorithm, sizeof algorithm, "%s0500", kRsa);
  Info(algorithm, rsa);
  Key("rsa");
  // "The parameters field MUST have ASN.1 type NULL for this algorithm identifier" (RFC 3279, 2.3.1).
  Info(kRsa, rsa);
  Key("rsa-without-parameters");
  Info(kPss, rsa);
  Key("rsa-pss");
  // SHA-256, MGF1 with it, and a salt of 32 octets (RFC 4055, 3.1).
  snprintf(algorithm, sizeof algorithm, "%s%s", kPss, "3034a00f300d06096086480165030402010500a11c301a06092a864886f70d010108300d06096086480165030402010500a203020120");
  Info(algorithm, rsa);
  Key("rsa-pss-with-limits");
  Info(algorithm, "3003020105");
  Key("rsa-of-one-number");
  snprintf(algorithm, sizeof algorithm, "%s%s", kCurve, kP256);
  Info(algorithm, p256_pub);
  Key("p256");
  // "The compressed form is indicated by either 0x02 or 0x03" (RFC 5480, 2.2).
  char point[100];
  snprintf(point, sizeof point, "02%.64s", p256_pub + 2);
  Info(algorithm, point);
  Key("p256-compressed");
  snprintf(point, sizeof point, "05%.64s", p256_pub + 2);
  Info(algorithm, point);
  Key("p256-in-no-form");
  char hybrid[200];
  snprintf(hybrid, sizeof hybrid, "%s%.128s", p256_pub[129] % 2 == 0 ? "06" : "07", p256_pub + 2);
  Info(algorithm, hybrid);
  Key("p256-hybrid");
  char off[200];
  snprintf(off, sizeof off, "%.128s01", p256_pub);
  Info(algorithm, off);
  Key("no-point-of-p256");
  Info(kCurve, p256_pub);
  Key("no-curve");
  snprintf(algorithm, sizeof algorithm, "%s06052b81040022", kCurve);
  Info(algorithm, p384_pub);
  Key("p384");
  snprintf(algorithm, sizeof algorithm, "%s06032a0304", kCurve);
  Info(algorithm, p256_pub);
  Key("a-curve-that-nobody-knows");
  // "For all of the OIDs, the parameters MUST be absent" (RFC 8410, 3).
  Info("06032b6570", ed255191_x);
  Key("ed25519");
  Info("06032b65700500", ed255191_x);
  Key("ed25519-with-parameters");
  Info("06032b6570", "0102");
  Key("ed25519-too-short");
  Info("06032b6571", ed4481_x);
  Key("ed448");
  Info("06032b656e", x255191_x);
  Key("x25519");
  Info("06032b656f", x4481_x);
  Key("x448");
  char p[600];
  char q[100];
  char g[600];
  static char both[1500];
  Integer(p, sizeof p, dsa1024_p);
  Integer(q, sizeof q, dsa1024_q);
  Integer(g, sizeof g, dsa1024_g);
  snprintf(both, sizeof both, "%s%s%s", p, q, g);
  Wrap(algorithm, sizeof algorithm, "30", both);
  snprintf(both, sizeof both, "%s%s", kDsa, algorithm);
  char y[600];
  Integer(y, sizeof y, dsa1024_y);
  Info(both, y);
  Key("dsa");
  // "When omitted, the parameters component MUST be omitted entirely" (RFC 3279, 2.3.2).
  Info(kDsa, y);
  Key("dsa-without-parameters");
  Info("06032a0304", "00");
  Key("a-key-that-nobody-knows");
}

// X509_check_private_key(3): "They merely compare the public materials", and for a public key too.
void Pairs() {
  char algorithm[100];
  snprintf(algorithm, sizeof algorithm, "%s%s", kCurve, kP256);
  Info(algorithm, p256_pub);
  X509* own = WithKey();
  for (EVP_PKEY* key : {CurveKey("P-256", p256_pub, p256_d, pair), CurveKey("P-256", p256_pub, nullptr, shown), CurveKey("P-384", p384_pub, p384_d, pair), Rsa1024("RSA", pair)}) {
    N(X509_check_private_key(own, key));
    Line();
    End();
    EVP_PKEY_free(key);
  }
  X509_free(own);
  Info("06032a0304", "00");
  own = WithKey();
  EVP_PKEY* key = CurveKey("P-256", p256_pub, p256_d, pair);
  N(X509_check_private_key(own, key));
  Line();
  End();
  // X509_PUBKEY_set(3) and i2d_X509_PUBKEY_bio, PEM_write_bio_X509_PUBKEY; X509_PUBKEY_set0_param(3).
  X509_PUBKEY* information = nullptr;
  N(X509_PUBKEY_set(&information, key));
  BIO* bio = BIO_new(BIO_s_mem());
  N(i2d_X509_PUBKEY_bio(bio, information));
  N(PEM_write_bio_X509_PUBKEY(bio, information));
  N(X509_PUBKEY_set0_param(information, OBJ_nid2obj(NID_rsaEncryption), V_ASN1_NULL, nullptr, nullptr, 0));
  N(i2d_X509_PUBKEY_bio(bio, information));
  char* text = nullptr;
  const int n = static_cast<int>(BIO_get_mem_data(bio, &text));
  N(n);
  Bytes(reinterpret_cast<unsigned char*>(text), 91);
  End();
  printf("%.*s", n - 91 - 85, text + 91);
  Bytes(reinterpret_cast<unsigned char*>(text) + n - 85, 85);
  End();
  BIO_free_all(bio);
  X509_PUBKEY_free(information);
  EVP_PKEY_free(key);
  X509_free(own);
}

// X509_verify(3): a certificate that is signed here with a key, and looked at with this one and another.
void Sign(const char* what, EVP_PKEY* key, const EVP_MD* digest, const char* algorithm, EVP_PKEY* other, const char* outside) {
  Fields own;
  extensions[0] = 0;
  own.inner = algorithm;
  own.outer = algorithm;
  own.signature = "";
  own.extensions = nullptr;
  Make(own);
  // What is signed stands behind the header of the certificate, and in front of the algorithm outside.
  const int header = der[1] < 128 ? 2 : der[1] == 0x81 ? 3 : 4;
  const int size = at - header - static_cast<int>(strlen(algorithm)) / 2;
  static unsigned char signature[600];
  size_t length = sizeof signature;
  EVP_MD_CTX* context = EVP_MD_CTX_new();
  N(EVP_DigestSignInit(context, nullptr, digest, nullptr, key));
  N(EVP_DigestSign(context, signature, &length, der + header, size));
  EVP_MD_CTX_free(context);
  static char bits[1300];
  static char wrapped[1400];
  snprintf(bits, sizeof bits, "00");
  for (size_t i = 0; i < length; i++) snprintf(bits + 2 + 2 * i, 3, "%02x", signature[i]);
  Wrap(wrapped, sizeof wrapped, "03", bits);
  own.signature = wrapped;
  own.outer = outside;
  Make(own);
  const unsigned char* p = der;
  X509* certificate = d2i_X509(nullptr, &p, at);
  End();
  S(what);
  const int right = X509_verify(certificate, key);
  N(right == 1);
  Line();
  N(right);
  End();
  N(X509_verify(certificate, other) == 1);
  Line();
  End();
  X509_free(certificate);
}
void Signatures() {
  EVP_PKEY* rsa_key = Rsa1024("RSA", pair);
  EVP_PKEY* another = Rsa1031("RSA", shown);
  EVP_PKEY* p256 = CurveKey("P-256", p256_pub, p256_d, pair);
  EVP_PKEY* p384 = CurveKey("P-384", p384_pub, nullptr, shown);
  EVP_PKEY* ed25519 = RawKey("ED25519", ed255191_d, nullptr);
  End();
  const char* const sha256_rsa = "300d06092a864886f70d01010b0500";
  const char* const sha1_rsa = "300d06092a864886f70d0101050500";
  const char* const sha256_ecdsa = "300a06082a8648ce3d040302";
  Sign("rsa-with-sha256", rsa_key, EVP_sha256(), sha256_rsa, another, sha256_rsa);
  Sign("rsa-with-sha1", rsa_key, EVP_sha1(), sha1_rsa, p256, sha1_rsa);
  Sign("rsa-with-another-digest", rsa_key, EVP_sha1(), sha256_rsa, another, sha256_rsa);
  Sign("ecdsa-with-sha256", p256, EVP_sha256(), sha256_ecdsa, p384, sha256_ecdsa);
  Sign("ecdsa-for-an-rsa-key", p256, EVP_sha256(), sha256_rsa, rsa_key, sha256_rsa);
  Sign("ed25519", ed25519, nullptr, "300506032b6570", p256, "300506032b6570");
  // "This field MUST contain the same algorithm identifier as the signature field" (RFC 5280, 4.1.1.2).
  Sign("two-algorithms", rsa_key, EVP_sha256(), sha256_rsa, another, sha1_rsa);
  Sign("an-algorithm-that-nobody-knows", rsa_key, EVP_sha256(), "300506032a0304", another, "300506032a0304");
  for (EVP_PKEY* key : {rsa_key, another, p256, p384, ed25519}) EVP_PKEY_free(key);
}

// RSASSA-PSS (RFC 4055, 3.1): the algorithm says the digest, the mask and the salt, each of them only when it is another one than SHA-1, MGF1 with SHA-1 and 20 octets.
void Limited(const char* what, const EVP_MD* digest, int salt, const char* parameters) {
  EVP_PKEY* key = Rsa1024("RSA", pair);
  Fields own;
  extensions[0] = 0;
  char inside[300];
  char algorithm[400];
  snprintf(inside, sizeof inside, "%s%s", kPss, parameters);
  Wrap(algorithm, sizeof algorithm, "30", inside);
  own.inner = algorithm;
  own.outer = algorithm;
  own.signature = "";
  own.extensions = nullptr;
  Make(own);
  const int header = der[1] < 128 ? 2 : der[1] == 0x81 ? 3 : 4;
  const int size = at - header - static_cast<int>(strlen(algorithm)) / 2;
  unsigned char signature[200];
  size_t length = sizeof signature;
  EVP_MD_CTX* context = EVP_MD_CTX_new();
  EVP_PKEY_CTX* settings = nullptr;
  N(EVP_DigestSignInit(context, &settings, digest, nullptr, key));
  N(EVP_PKEY_CTX_set_rsa_padding(settings, RSA_PKCS1_PSS_PADDING));
  N(EVP_PKEY_CTX_set_rsa_pss_saltlen(settings, salt));
  N(EVP_DigestSign(context, signature, &length, der + header, size));
  EVP_MD_CTX_free(context);
  char bits[500];
  char wrapped[600];
  snprintf(bits, sizeof bits, "00");
  for (size_t i = 0; i < length; i++) snprintf(bits + 2 + 2 * i, 3, "%02x", signature[i]);
  Wrap(wrapped, sizeof wrapped, "03", bits);
  own.signature = wrapped;
  Make(own);
  const unsigned char* p = der;
  X509* certificate = d2i_X509(nullptr, &p, at);
  End();
  S(what);
  const int right = X509_verify(certificate, key);
  N(right == 1);
  Line();
  N(right);
  End();
  X509_free(certificate);
  EVP_PKEY_free(key);
}
void MoreSignatures() {
  const char* const all = "3034a00f300d06096086480165030402010500a11c301a06092a864886f70d010108300d06096086480165030402010500a203020120";
  Limited("pss-with-sha256", EVP_sha256(), 32, all);
  Limited("pss-with-another-salt", EVP_sha256(), 20, all);
  Limited("pss-with-another-digest", EVP_sha1(), 32, all);
  Limited("pss-as-it-is-by-itself", EVP_sha1(), 20, "3000");
  Limited("pss-with-sha256-and-nothing-said", EVP_sha256(), 20, "3000");
  // "When RSASSA-PSS is used in an AlgorithmIdentifier, the parameters MUST employ the RSASSA-PSS-params syntax. The parameters may be either absent or present when used as subject public key information. The parameters MUST be present when
  // used in the algorithm identifier associated with a signature value."
  Limited("pss-without-parameters", EVP_sha1(), 20, "");
  Limited("pss-with-null", EVP_sha1(), 20, "0500");
}

// P-256 by its numbers (RFC 5480, 2.1.1: "This choice MUST NOT be used"), which no text says what to do with when it is there.
void Numbers() {
  char algorithm[1000];
  snprintf(algorithm, sizeof algorithm, "%s%s", kCurve,
           "3081f7020101302c06072a8648ce3d0101022100ffffffff00000001000000000000000000000000ffffffffffffffffffffffff305b0420ffffffff00000001000000000000000000000000fffffffffffffffffffffffc04205ac635d8aa3a93e7b3ebbd55769886bc651d06b0cc53b0f63"
           "bce3c3e27d2604b031500c49d360886e704936a6678e1139d26b7819f7e900441046b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c2964fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5022100ffffffff00000000ffffffffffffffff"
           "bce6faada7179e84f3b9cac2fc632551020101");
  Info(algorithm, p256_pub);
  Key("p256-by-its-numbers");
}

// X509_PUBKEY_set(3) with a key that has no public half, or that is none yet, and with null.
void Lacking() {
  Begin();
  WithText("group", "P-256");
  WithNumber("priv", p256_d);
  EVP_PKEY* secret = Made("EC", pair);
  EVP_PKEY* none = EVP_PKEY_new();
  End();
  for (EVP_PKEY* key : {secret, none, static_cast<EVP_PKEY*>(nullptr)}) {
    X509_PUBKEY* information = nullptr;
    N(X509_PUBKEY_set(&information, key));
    N(information != nullptr);
    End();
    X509_PUBKEY_free(information);
    EVP_PKEY_free(key);
  }
}

}  // namespace

void calls() {
  Keys();
  Pairs();
  Signatures();
  MoreSignatures();
  Numbers();
  Lacking();
}
