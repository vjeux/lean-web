// More calls for certificates, each for a place in the Lean where a breakage by hand changed no line of the other files. What the texts give for them stands beside this file; the Lean was there when they were written.
#include <openssl/pem.h>
#include <openssl/rsa.h>

#include "certificates.h"
#include "keys.h"

namespace {

void Line() {
  printf("\n");
  fflush(stdout);
}

const char* const kCommon = "0603550403";

// A certificate with these alternative names, each of them a value already, and with this subject.
X509* Named(const char* names, const char* subject) {
  extensions[0] = 0;
  if (names != nullptr) {
    char row[1000];
    Wrap(row, sizeof row, "30", names);
    Extend(kSubjectNames, "", row);
  }
  Fields own;
  own.subject = subject;
  return Certificate(own);
}

// X509_check_host(3) for one name of a host.
void Host(const char* pattern, const char* host, size_t size) {
  char name[1000];
  Word(name, sizeof name, "82", pattern);
  X509* own = Named(name, "");
  S(pattern);
  S(host);
  N(X509_check_host(own, host, size, 0, nullptr));
  Line();
  End();
  X509_free(own);
}
void Hosts() {
  Host("*.com", "example.com", 0);
  Host("w*w.example.com", "wxw.example.com", 0);
  Host("xn--a*.example.com", "xn--ab.example.com", 0);
  Host("x*.example.com", "xn--ab.example.com", 0);
  Host("*.example.com", "xn--ab.example.com", 0);
  Host("*.-a.example.com", "b.-a.example.com", 0);
  Host("*-b.example.com", "a-b.example.com", 0);
  Host("a-*.example.com", "a-b.example.com", 0);
  Host("*.example.com", "*.example.com", 0);
  Host("*.example.com", "a_b.example.com", 0);
  Host("*.example.com", "a%b.example.com", 0);
  Host("*.*.example.com", "a.b.example.com", 0);
  Host("www.example.com", "www.example.com", 16);
  Host("", "", 0);
  // An A-label stands in front of the star, or only behind it.
  Host("xn--a*.example.com", "xn--a*.example.com", 0);
  Host("*xn--a.example.com", "bxn--a.example.com", 0);
}

// Names that aren't plain: one with a zero in it, two extensions with names, a mailbox in UTF-8 (the page: "The mailbox syntax of RFC 6531 is supported for SmtpUTF8Mailbox address in subjectAltName"), and a common name that is no text.
void OddNames() {
  X509* own = Named("820e61002e6578616d706c652e636f6d", "");
  N(X509_check_host(own, ".example.com", 0, 0, nullptr));
  End();
  X509_free(own);
  extensions[0] = 0;
  Extend(kSubjectNames, "", "3003820161");
  Extend(kSubjectNames, "", "3003820162");
  Fields twice;
  twice.subject = "310a300806035504030c0163";
  own = Certificate(twice);
  N(X509_check_host(own, "a", 0, 0, nullptr));
  N(X509_check_host(own, "c", 0, 0, nullptr));
  End();
  X509_free(own);
  own = Named("a01206082b06010505070809a0060c04c3a94062", "");
  N(X509_check_email(own, "\xc3\xa9@b", 0, 0));
  N(X509_check_email(own, "e@b", 0, 0));
  Line();
  End();
  X509_free(own);
  own = Named(nullptr, "310b3009060355040303020061");
  N(X509_check_host(own, "a", 0, 0, nullptr));
  Line();
  End();
  X509_free(own);
}

// Certificates that `d2i_X509` takes although RFC 5280 asks more of their version and their times (4.1.2.1, 4.1.2.5): their extensions say the same as those of others (4.2).
void Unusual() {
  Fields all[5];
  all[0].version = "a0030201ff";
  all[1].validity = "1711323630313032303330343035" "2b30313030" "170d3336303130323033303430355a";
  all[2].validity = "170d3236303130323033303430355a" "181132303336303130323033303430352e355a";
  all[3].validity = "170d3236303130323033303430355a" "181332303336303130323033303430352b30313030";
  for (int i = 0; i < 5; i++) {
    Fields own = all[i];
    own.subject = own.issuer;
    own.inner = "300a06082a8648ce3d040302";
    extensions[0] = 0;
    Extend(kSubjectNames, "", "3003820161");
    Extend(kConstraints, kCritical, "30030101ff");
    X509* certificate = Certificate(own);
    N(i);
    N(certificate != nullptr);
    if (certificate != nullptr) {
      N(X509_check_host(certificate, "a", 0, 0, nullptr));
      N(X509_check_host(certificate, "b", 0, 0, nullptr));
      N(X509_check_ca(certificate));
      N(X509_check_issued(certificate, certificate));
    }
    Line();
    End();
    X509_free(certificate);
  }
}

// X509_NAME_print_ex(3) with an indentation and with identifiers, for a name of one character, and for a character that only controls.
void Printed(const char* subject, int indent, unsigned long flags) {
  X509* own = Named(nullptr, subject);
  BIO* bio = BIO_new(BIO_s_mem());
  N(X509_NAME_print_ex(bio, X509_get_subject_name(own), indent, flags) >= 0);
  char* text = nullptr;
  const int n = static_cast<int>(BIO_get_mem_data(bio, &text));
  printf(" ");
  for (int i = 0; i < n; i++) {
    if (text[i] >= 32 && text[i] < 127) {
      printf("%.1s", text + i);
    } else {
      printf("[%02x]", static_cast<unsigned char>(text[i]));
    }
  }
  Line();
  End();
  BIO_free_all(bio);
  X509_free(own);
}
void Texts() {
  Printed("310a300806035504030c0161310a300806035504030c0162", 2, ASN1_STRFLGS_RFC2253 | XN_FLAG_SEP_MULTILINE | XN_FLAG_FN_SN);
  Printed("310a300806035504030c0161310a300806035504030c0162", 2, XN_FLAG_RFC2253);
  Printed("310a300806035504030c0161", 0, ASN1_STRFLGS_RFC2253 | XN_FLAG_SEP_COMMA_PLUS | XN_FLAG_FN_OID);
  Printed("310a300806035504030c017f", 0, XN_FLAG_RFC2253);
  Printed("310a300806035504030c0123", 0, XN_FLAG_RFC2253);
}

// X509_check_issued(3) for names with characters beyond ASCII (RFC 5280, 7.1, and RFC 4518, 2.2, 2.4 and 2.6.1), and for what an authority key identifier says of its issuer.
const char* const kEcdsa = "300a06082a8648ce3d040302";
void Issued(const char* what, const Fields& by, const Fields& of, const char* identifier) {
  extensions[0] = 0;
  X509* one = Certificate(by);
  if (identifier != nullptr) Extend(kIssuerKey, "", identifier);
  X509* other = Certificate(of);
  S(what);
  N(X509_check_issued(one, other));
  Line();
  End();
  X509_free(one);
  X509_free(other);
}
void Pair(const char* what, const char* subject, const char* issuer) {
  Fields by;
  by.subject = subject;
  Fields of;
  of.issuer = issuer;
  of.inner = kEcdsa;
  Issued(what, by, of, nullptr);
}
void Issuers() {
  Pair("another-space", "310d300b06035504030c0461c2a062", "310c300a06035504030c03612062");
  Pair("a-line-separator", "310e300c06035504030c0561e280a862", "310c300a06035504030c03612062");
  Pair("a-mark-behind-a-space", "310e300c06035504030c056120cc8162", "310f300d06035504030c06612020cc8162");
  Pair("a-private-character", "310d300b06035504030c04ee808061", "310d300b06035504030c04ee808041");
  Pair("a-character-of-later", "310c300a06035504030c03c8a161", "310c300a06035504030c03c8a141");
  Fields by;
  Fields of;
  of.issuer = by.subject;
  of.inner = kEcdsa;
  // The issuer of the issuer is C=SE, O=Orgé, CN=a name; another one is C=SE alone.
  Issued("its-issuer's-issuer", by, of, "3034a132a430302e310b3009060355040613025345310e300c060355040a0c054f7267c3a9310f300d0603550403130661206e616d65");
  Issued("another-issuer's-issuer", by, of, "3013a111a40f300d310b3009060355040613025345");
  char key[700];
  char both[800];
  char bits[800];
  char n[600];
  snprintf(both, sizeof both, "00%s", rsa1024_n);
  Wrap(n, sizeof n, "02", both);
  snprintf(both, sizeof both, "%s0203010001", n);
  Wrap(key, sizeof key, "30", both);
  snprintf(both, sizeof both, "00%s", key);
  Wrap(bits, sizeof bits, "03", both);
  char info[900];
  snprintf(both, sizeof both, "300d06092a864886f70d0101010500%s", bits);
  Wrap(info, sizeof info, "30", both);
  Fields rsa;
  rsa.key = info;
  of.inner = "300d06092a864886f70d01010a3000";
  Issued("rsa-for-pss", rsa, of, nullptr);
  of.inner = "300d06092a864886f70d01010b0500";
  Issued("rsa-for-rsa", rsa, of, nullptr);
}

// X509_check_ca(3) for a certificate of version 1 by itself, whose key identifiers say that it is not.
void Authorities() {
  for (const char* identifier : {"300480020102", "300480020103"}) {
    Fields own;
    own.version = "";
    own.inner = kEcdsa;
    own.subject = own.issuer;
    extensions[0] = 0;
    Extend(kSubjectKey, "", "04020102");
    Extend(kIssuerKey, "", identifier);
    X509* certificate = Certificate(own);
    N(X509_check_ca(certificate));
    Line();
    End();
    X509_free(certificate);
  }
}

// Versions of more than 64 bits, and times that are on another day in Greenwich or in no zone (X.680, 46 and 47).
void Numbers() {
  for (const char* version : {"a00b0209010000000000000000", "a00b0209ff7fffffffffffffff", "a00b0209ff0000000000000000", "a00a02087fffffffffffffff", "a00a02088000000000000000"}) {
    Fields own;
    own.version = version;
    extensions[0] = 0;
    X509* certificate = Certificate(own);
    N(certificate != nullptr);
    N(X509_get_version(certificate));
    End();
    X509_free(certificate);
  }
}
void Times() {
  const char* const end = "170d3336303130323033303430355a";
  for (const char* time : {"260101003000+0100", "251231233000-0100", "240228233000-0100", "230301003000+0100"}) {
    char value[100];
    char validity[200];
    Word(value, sizeof value, "17", time);
    snprintf(validity, sizeof validity, "%s%s", value, end);
    Fields own;
    own.validity = validity;
    extensions[0] = 0;
    X509* certificate = Certificate(own);
    S(time);
    tm parts;
    N(ASN1_TIME_to_tm(X509_get0_notBefore(certificate), &parts));
    printf(" %d-%d-%d %d:%d", parts.tm_year, parts.tm_mon, parts.tm_mday, parts.tm_hour, parts.tm_min);
    Line();
    End();
    X509_free(certificate);
  }
  for (const char* time : {"20260102030405", "20260102030405.5"}) {
    char value[100];
    char validity[200];
    Word(value, sizeof value, "18", time);
    snprintf(validity, sizeof validity, "%s%s", value, end);
    Fields own;
    own.validity = validity;
    extensions[0] = 0;
    X509* certificate = Certificate(own);
    S(time);
    N(certificate != nullptr);
    Line();
    if (certificate != nullptr && strlen(time) > 14) N(ASN1_TIME_check(X509_get0_notBefore(certificate)));
    ERR_clear_error();
    End();
    X509_free(certificate);
  }
}

// Identifiers: one that two objects of the library have, and one with a zero in front (X.690, 8.19.2), and an ENUMERATED below zero as parameters.
void Identifiers() {
  for (const char* algorithm : {"300306012b", "300506032a8001", "300806032a03040a01ff"}) {
    Fields own;
    own.outer = algorithm;
    extensions[0] = 0;
    X509* certificate = Certificate(own);
    S(algorithm);
    N(certificate != nullptr);
    Line();
    if (certificate != nullptr) {
      const X509_ALGOR* outer = nullptr;
      X509_get0_signature(nullptr, &outer, certificate);
      const ASN1_OBJECT* object = nullptr;
      int type = 7;
      const void* value = nullptr;
      X509_ALGOR_get0(&object, &type, &value, outer);
      N(OBJ_obj2nid(object));
      N(type);
      if (type != V_ASN1_UNDEF) {
        N(ASN1_STRING_type(static_cast<const ASN1_STRING*>(value)));
        ASN1_TYPE* any = ASN1_TYPE_new();
        N(ASN1_TYPE_set1(any, type, value));
        unsigned char octets[20];
        unsigned char* p = octets;
        N(i2d_ASN1_TYPE(any, &p));
        Bytes(octets, p - octets);
        ASN1_TYPE_free(any);
      }
    }
    End();
    X509_free(certificate);
  }
}

// A length with more zeros in front than a number has octets (X.690, 8.1.3.5), and strings in pieces six deep, with a piece of another kind inside (8.7.3.2).
void Encodings() {
  at = 0;
  Put("048a00000000000000000001aa");
  const unsigned char* p = der;
  long length = 7;
  int tag = 7;
  int class_ = 7;
  N(ASN1_get_object(&p, &length, &tag, &class_, at));
  N(length);
  N(p - der);
  Line();
  End();
  for (const char* value : {"2c0d240b2409240724052403040178", "2c0d240b24092407240524030c0178"}) {
    char pair[100];
    char set[100];
    char subject[100];
    snprintf(pair, sizeof pair, "%s%s", kCommon, value);
    Wrap(set, sizeof set, "30", pair);
    Wrap(subject, sizeof subject, "31", set);
    X509* own = Named(nullptr, subject);
    S(value);
    N(own != nullptr);
    Line();
    ERR_clear_error();
    End();
    X509_free(own);
  }
}

// Octets that are said to be bits: nobody has said how many of the last octet count, so the zeros at the end don't (X.690, 11.2.2).
void Bits() {
  X509_ALGOR* algorithm = X509_ALGOR_new();
  N(X509_ALGOR_set0(algorithm, OBJ_nid2obj(NID_sha256), V_ASN1_NULL, nullptr));
  ASN1_STRING* octets = ASN1_item_pack(algorithm, ASN1_ITEM_rptr(X509_ALGOR), nullptr);
  ASN1_TYPE* any = ASN1_TYPE_new();
  N(ASN1_TYPE_set1(any, V_ASN1_BIT_STRING, octets));
  Line();
  unsigned char encoded[40];
  unsigned char* p = encoded;
  N(i2d_ASN1_TYPE(any, &p));
  Bytes(encoded, p - encoded);
  Line();
  End();
  ASN1_TYPE_free(any);
  ASN1_STRING_free(octets);
  X509_ALGOR_free(algorithm);
}

// The same by its version alone: "3, if it is self-signed X509 v1 certificate".
void Versions() {
  for (const char* version : {"", "a003020100", "a003020101", "a003020102"}) {
    Fields own;
    own.version = version;
    own.inner = kEcdsa;
    own.subject = own.issuer;
    extensions[0] = 0;
    X509* certificate = Certificate(own);
    N(X509_check_ca(certificate));
    Line();
    End();
    X509_free(certificate);
  }
}

// A string in pieces seven deep, of which RFC 5280 says nothing, in a certificate without an algorithm for its signature: it is none, and which error comes first says how deep the release looks.
void Deep() {
  for (const char* value : {"2c0f240d240b2409240724052403040178", "2c0d240b2409240724052403040178"}) {
    char pair[100];
    char set[100];
    char subject[100];
    snprintf(pair, sizeof pair, "%s%s", kCommon, value);
    Wrap(set, sizeof set, "30", pair);
    Wrap(subject, sizeof subject, "31", set);
    Fields own;
    own.subject = subject;
    own.outer = "";
    extensions[0] = 0;
    X509* certificate = Certificate(own);
    S(value);
    N(certificate != nullptr);
    Line();
    End();
    X509_free(certificate);
  }
}

// d2i_X509(3) with an object that is there already, X509_get_ext_d2i(3) from one place on, and ASN1_item_pack(3) into a string that is given.
void Given() {
  Fields own;
  Make(own);
  const unsigned char* p = der;
  X509* first = d2i_X509(nullptr, &p, at);
  X509* const before = first;
  own.serial = "020107";
  Make(own);
  p = der;
  N(d2i_X509(&first, &p, at) == before);
  N(first == before);
  BIGNUM* serial = ASN1_INTEGER_to_BN(X509_get_serialNumber(first), nullptr);
  char* digits = BN_bn2hex(serial);
  S(digits);
  OPENSSL_free(digits);
  BN_free(serial);
  Line();
  End();
  X509_free(first);
  extensions[0] = 0;
  Extend(kExtendedUsage, "", "300506032a0301");
  Extend(kExtendedUsage, kCritical, "300506032a0302");
  X509* twice = Certificate(Fields());
  int index = -1;
  for (int i = 0; i < 3; i++) {
    int critical = 7;
    STACK_OF(ASN1_OBJECT)* all = static_cast<STACK_OF(ASN1_OBJECT)*>(X509_get_ext_d2i(twice, NID_ext_key_usage, &critical, &index));
    N(all != nullptr);
    N(critical);
    N(index);
    sk_ASN1_OBJECT_pop_free(all, ASN1_OBJECT_free);
  }
  Line();
  End();
  // X509v3_get_ext_by_NID(3): the search begins behind the place that is given.
  N(X509_get_ext_by_NID(twice, NID_ext_key_usage, -1));
  N(X509_get_ext_by_NID(twice, NID_ext_key_usage, 0));
  N(X509_get_ext_by_NID(twice, NID_ext_key_usage, 1));
  Line();
  End();
  X509_free(twice);
  X509_ALGOR* algorithm = X509_ALGOR_new();
  N(X509_ALGOR_set0(algorithm, OBJ_nid2obj(NID_mgf1), V_ASN1_NULL, nullptr));
  ASN1_STRING* octets = ASN1_item_pack(algorithm, ASN1_ITEM_rptr(X509_ALGOR), nullptr);
  ASN1_STRING* const same = octets;
  N(X509_ALGOR_set0(algorithm, OBJ_nid2obj(NID_rsassaPss), V_ASN1_UNDEF, nullptr));
  N(ASN1_item_pack(algorithm, ASN1_ITEM_rptr(X509_ALGOR), &octets) == same);
  Bytes(ASN1_STRING_get0_data(octets), ASN1_STRING_length(octets));
  Line();
  End();
  ASN1_STRING_free(octets);
  X509_ALGOR_free(algorithm);
}

// A key on a curve without an identifier that is to be written by one all the same.
void Nameless() {
  Begin();
  WithText("group", "Oakley-EC2N-3");
  WithText("encoding", "named_curve");
  WithOctets("pub", "04000000000000000000000000000000000000007b00000000000000000000000000000000000001c8");
  EVP_PKEY* key = Made("EC", shown);
  End();
  X509_PUBKEY* information = nullptr;
  N(key != nullptr);
  if (key != nullptr) N(X509_PUBKEY_set(&information, key));
  End();
  X509_PUBKEY_free(information);
  EVP_PKEY_free(key);
}

// Two signatures by an algorithm for RSASSA-PSS (RFC 4055, 3.1), with the one digest and with the other one for the mask.
void Masked(const char* algorithm) {
  for (const EVP_MD* mask : {EVP_sha256(), EVP_sha1()}) {
    EVP_PKEY* key = Rsa1024("RSA", pair);
    Fields own;
    extensions[0] = 0;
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
    EVP_DigestSignInit(context, &settings, EVP_sha256(), nullptr, key);
    EVP_PKEY_CTX_set_rsa_padding(settings, RSA_PKCS1_PSS_PADDING);
    EVP_PKEY_CTX_set_rsa_pss_saltlen(settings, 32);
    EVP_PKEY_CTX_set_rsa_mgf1_md(settings, mask);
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
    N(X509_verify(certificate, key) == 1);
    Line();
    ERR_clear_error();
    X509_free(certificate);
    EVP_PKEY_free(key);
  }
}

// A key on a curve that has no identifier, and a signature whose mask is made with another digest than the one that the algorithm says (RFC 4055, 3.1).
void Keys() {
  EVP_PKEY* key = CurveKey("Oakley-EC2N-3", "04000000000000000000000000000000000000007b00000000000000000000000000000000000001c8", nullptr, shown);
  End();
  X509_PUBKEY* information = nullptr;
  N(key != nullptr);
  if (key != nullptr) N(X509_PUBKEY_set(&information, key));
  End();
  // Without an identifier a curve is written by its numbers, as ECParameters (RFC 3279, 2.3.5).
  unsigned char* octets = nullptr;
  const int written = i2d_X509_PUBKEY(information, &octets);
  N(written);
  if (written > 0) Bytes(octets, written);
  Line();
  OPENSSL_free(octets);
  End();
  X509_PUBKEY_free(information);
  EVP_PKEY_free(key);
  Masked("304106092a864886f70d01010a3034a00f300d06096086480165030402010500a11c301a06092a864886f70d010108300d06096086480165030402010500a203020120");
  // The same without the mask, which is MGF1 with SHA-1 then.
  Masked("302306092a864886f70d01010a3016a00f300d06096086480165030402010500a203020120");
}

}  // namespace

void calls() {
  Hosts();
  OddNames();
  Texts();
  Issuers();
  Authorities();
  Numbers();
  Times();
  Identifiers();
  Encodings();
  Given();
  Keys();
  Nameless();
  Unusual();
  Deep();
  Bits();
  Versions();
}
