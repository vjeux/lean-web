// What the extensions of a certificate say, by RFC 5280, 4.2, X509V3_get_d2i(3), X509_check_ca(3) and X509_check_issued(3); values of any type and algorithms, by ASN1_TYPE_get(3), X509_ALGOR_dup(3) and X.690; and certificates that are
// read from a BIO and written to one, by d2i_X509(3), PEM_read_bio_PrivateKey(3) and RFC 7468. These calls were written before the Lean.
#include <openssl/pem.h>
#include <openssl/rsa.h>

#include "certificates.h"

namespace {

// The end of a line without the errors that are there, for what the texts say by themselves. The next line has more, and the errors.
void Line() {
  printf("\n");
  fflush(stdout);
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

// Those that the release takes and the texts don't, as the line before says. What is in them is asked of nobody.
bool IsDisputed(const char* what) {
  for (const char* one : {"x400-without-anything", "none", "no-ia5", "more-behind"}) {
    if (strcmp(one, what) == 0) return true;
  }
  return false;
}
void Rest(const char* what) {
  if (!IsDisputed(what)) return End();
  ERR_clear_error();
  Line();
}

// A general name (4.2.1.6), by its form and by what Node looks at.
void General(const GENERAL_NAME* own) {
  N(own->type);
  if (own->type == GEN_EMAIL) Text(own->d.rfc822Name);
  if (own->type == GEN_DNS) Text(own->d.dNSName);
  if (own->type == GEN_URI) Text(own->d.uniformResourceIdentifier);
  if (own->type == GEN_IPADD) Text(own->d.ip);
  if (own->type == GEN_RID) Object(own->d.rid);
  if (own->type == GEN_DIRNAME) N(X509_NAME_entry_count(own->d.dirn));
  if (own->type == GEN_OTHERNAME) {
    Object(own->d.otherName->type_id);
    N(own->d.otherName->value->type);
    if (own->d.otherName->value->type == V_ASN1_UTF8STRING) Text(own->d.otherName->value->value.utf8string);
    if (own->d.otherName->value->type == V_ASN1_IA5STRING) Text(own->d.otherName->value->value.ia5string);
  }
}

// The names in the extension of a certificate that has only this one.
void Alternatives(const char* what, const char* value) {
  extensions[0] = 0;
  Extend(kSubjectNames, "", value);
  const Fields own;
  X509* certificate = Certificate(own);
  S(what);
  GENERAL_NAMES* names = static_cast<GENERAL_NAMES*>(X509V3_EXT_d2i(X509_get_ext(certificate, 0)));
  N(names != nullptr);
  Line();
  if (names != nullptr) {
    const int count = sk_GENERAL_NAME_num(names);
    if (!IsDisputed(what)) N(count);
    for (int i = 0; i < count; i++)
      if (!IsDisputed(what)) General(sk_GENERAL_NAME_value(names, i));
    sk_GENERAL_NAME_pop_free(names, GENERAL_NAME_free);
  }
  Rest(what);
  X509_free(certificate);
}
void AllAlternatives() {
  Alternatives("other-name", "300ca00a06032a0304a0030c0178");
  Alternatives("other-name-ia5", "300ca00a06032a0304a003160178");
  Alternatives("other-name-octets", "300ca00a06032a0304a003040178");
  Alternatives("mail", "300381016d");
  Alternatives("host", "3003820168");
  Alternatives("x400", "3004a3023000");
  Alternatives("x400-without-anything", "3002a300");
  Alternatives("directory", "3011a40f300d310b3009060355040613025345");
  Alternatives("edi-party", "3007a505a1030c0178");
  Alternatives("uri", "3003860175");
  Alternatives("address", "300687047f000001");
  Alternatives("registered", "300588032a0304");
  Alternatives("several", "300982016882016987017f");
  // "GeneralNames ::= SEQUENCE SIZE (1..MAX) OF GeneralName", nine forms of these, and IA5String has characters up to 127.
  Alternatives("none", "3000");
  Alternatives("no-form", "3003890178");
  Alternatives("no-ia5", "30038201e9");
  Alternatives("no-sequence", "0500");
  Alternatives("cut", "30048201");
  Alternatives("more-behind", "300382016800");
}

// X509V3_get_d2i(3): -2 for an extension that is there several times, -1 for none, 0 and 1 for one that isn't critical or is.
void Purposes(const char* what) {
  const Fields own;
  X509* certificate = Certificate(own);
  S(what);
  int critical = 7;
  STACK_OF(ASN1_OBJECT)* all = static_cast<STACK_OF(ASN1_OBJECT)*>(X509_get_ext_d2i(certificate, NID_ext_key_usage, &critical, nullptr));
  N(critical);
  N(all != nullptr);
  Line();
  if (all != nullptr) {
    const int count = sk_ASN1_OBJECT_num(all);
    if (!IsDisputed(what)) N(count);
    for (int i = 0; i < count; i++) Object(sk_ASN1_OBJECT_value(all, i));
    sk_ASN1_OBJECT_pop_free(all, ASN1_OBJECT_free);
  }
  Rest(what);
  X509_free(certificate);
}
void Usages() {
  extensions[0] = 0;
  Purposes("no-extensions");
  Extend(kConstraints, kCritical, "3000");
  Purposes("another-one");
  Extend(kExtendedUsage, "", "300a06082b06010505070301");
  Purposes("one");
  Extend(kExtendedUsage, kCritical, "300a06082b06010505070302");
  Purposes("twice");
  extensions[0] = 0;
  Extend(kExtendedUsage, kCritical, "301306082b0601050507030106032a030406022a03");
  Purposes("critical");
  // "ExtKeyUsageSyntax ::= SEQUENCE SIZE (1..MAX) OF KeyPurposeId" (4.2.1.12)
  extensions[0] = 0;
  Extend(kExtendedUsage, "", "3000");
  Purposes("none");
  extensions[0] = 0;
  Extend(kExtendedUsage, kCritical, "04");
  Purposes("broken");
}

// 4.2.2.1: "AuthorityInfoAccessSyntax ::= SEQUENCE SIZE (1..MAX) OF AccessDescription", each with how and where.
void Access(const char* what, const char* value) {
  extensions[0] = 0;
  Extend(kInformation, "", value);
  const Fields own;
  X509* certificate = Certificate(own);
  S(what);
  AUTHORITY_INFO_ACCESS* all = static_cast<AUTHORITY_INFO_ACCESS*>(X509V3_EXT_d2i(X509_get_ext(certificate, 0)));
  N(all != nullptr);
  Line();
  if (all != nullptr) {
    const int count = sk_ACCESS_DESCRIPTION_num(all);
    if (!IsDisputed(what)) N(count);
    for (int i = 0; i < count; i++) {
      ACCESS_DESCRIPTION* one = sk_ACCESS_DESCRIPTION_value(all, i);
      Object(one->method);
      General(one->location);
    }
    sk_ACCESS_DESCRIPTION_pop_free(all, ACCESS_DESCRIPTION_free);
  }
  Rest(what);
  X509_free(certificate);
}

// X509_check_ca(3): "return 0, if it is not CA certificate, 1 if it is proper X509v3 CA certificate with basicConstraints extension CA:TRUE, 3, if it is self-signed X509 v1 certificate, 4, if it is certificate with keyUsage extension with
// bit keyCertSign set, but without basicConstraints, and 5 if it has outdated Netscape Certificate Type extension telling that it is CA certificate."
void Authority(const char* what, const Fields& own) {
  X509* certificate = Certificate(own);
  S(what);
  N(X509_check_ca(certificate));
  Line();
  End();
  X509_free(certificate);
}
void Authorities() {
  const Fields own;
  extensions[0] = 0;
  Authority("nothing", own);
  Extend(kConstraints, kCritical, "30030101ff");
  Authority("ca", own);
  Extend(kKeyUsage, kCritical, "03020780");
  Authority("ca-that-signs-no-certificates", own);
  extensions[0] = 0;
  Extend(kConstraints, kCritical, "30030101ff");
  Extend(kKeyUsage, kCritical, "03020204");
  Authority("ca-that-signs-certificates", own);
  extensions[0] = 0;
  Extend(kConstraints, kCritical, "3000");
  Authority("no-ca", own);
  extensions[0] = 0;
  Extend(kKeyUsage, kCritical, "03020204");
  Authority("usage-alone", own);
  extensions[0] = 0;
  Extend("06096086480186f8420101", "", "03020204");
  Authority("netscape", own);
  extensions[0] = 0;
  Extend("06096086480186f8420101", "", "03020640");
  Authority("netscape-client", own);
  extensions[0] = 0;
  Extend(kConstraints, kCritical, "04");
  Authority("broken", own);
  // "[A]t least one of the bits MUST be set to 1" (4.2.1.3)
  extensions[0] = 0;
  Extend(kConstraints, kCritical, "30030101ff");
  Extend(kKeyUsage, kCritical, "030100");
  Authority("usage-of-nothing", own);
  extensions[0] = 0;
  Fields first;
  first.version = "";
  first.inner = "300a06082a8648ce3d040302";
  Authority("version-1-of-another-issuer", first);
  first.subject = first.issuer;
  Authority("version-1-of-itself", first);
}

// X509_check_issued(3), and what each number is by X509_STORE_CTX_get_error(3). `issuer` and `subject` are the extensions of both.
const char* const kOther = "310f300d0603550403130661206e616d65";
void Issued(const char* what, const Fields& by, const char* const* issuer, const Fields& of, const char* const* subject) {
  extensions[0] = 0;
  if (issuer[0] != nullptr) Extend(issuer[0], "", issuer[1]);
  X509* one = Certificate(by);
  extensions[0] = 0;
  if (subject[0] != nullptr) Extend(subject[0], "", subject[1]);
  X509* other = Certificate(of);
  S(what);
  N(X509_check_issued(one, other));
  Line();
  End();
  X509_free(one);
  X509_free(other);
}
void Issuers() {
  const char* const none[] = {nullptr, nullptr};
  Fields by;
  by.subject = kOther;
  Fields of;
  of.issuer = kOther;
  of.inner = "300a06082a8648ce3d040302";
  Issued("its-issuer", by, none, of, none);
  Fields stranger = of;
  stranger.issuer = "310b3009060355040613025345";
  Issued("another-name", by, none, stranger, none);
  // 7.1: "case insensitive", and rows of spaces are one: "A  Name ".
  Fields folded = of;
  folded.issuer = "3111300f06035504030c084120204e616d6520";
  Issued("the-same-name-otherwise", by, none, folded, none);
  const char* const key[] = {kSubjectKey, "04020102"};
  const char* const same[] = {kIssuerKey, "300480020102"};
  const char* const another[] = {kIssuerKey, "300480020103"};
  Issued("the-same-key", by, key, of, same);
  Issued("another-key", by, key, of, another);
  Issued("a-key-that-the-issuer-has-not", by, none, of, same);
  const char* const serial[] = {kIssuerKey, "3003820101"};
  const char* const other_serial[] = {kIssuerKey, "3003820102"};
  Issued("the-same-number", by, none, of, serial);
  Issued("another-number", by, none, of, other_serial);
  const char* const signs[] = {kKeyUsage, "03020204"};
  const char* const signs_no[] = {kKeyUsage, "03020780"};
  Issued("may-sign", by, signs, of, none);
  Issued("may-not-sign", by, signs_no, of, none);
  Fields rsa = of;
  rsa.inner = "300d06092a864886f70d01010b0500";
  Issued("another-algorithm", by, none, rsa, none);
  Fields unknown = of;
  unknown.inner = "300506032a0304";
  Issued("an-algorithm-that-nobody-knows", by, none, unknown, none);
}

// A value of any type out of an algorithm's parameters, and its octets.
void Any(const char* parameters) {
  Fields own;
  char inside[200];
  char outer[200];
  snprintf(inside, sizeof inside, "06032a0304%s", parameters);
  Wrap(outer, sizeof outer, "30", inside);
  own.outer = outer;
  extensions[0] = 0;
  X509* certificate = Certificate(own);
  S(parameters[0] == 0 ? "none" : parameters);
  const X509_ALGOR* algorithm = nullptr;
  X509_get0_signature(nullptr, &algorithm, certificate);
  const ASN1_OBJECT* object = nullptr;
  int type = 7;
  const void* value = nullptr;
  X509_ALGOR_get0(&object, &type, &value, algorithm);
  N(type);
  if (type != V_ASN1_UNDEF) {
    ASN1_TYPE* any = ASN1_TYPE_new();
    N(ASN1_TYPE_set1(any, type, value));
    N(ASN1_TYPE_get(any));
    const int n = i2d_ASN1_TYPE(any, nullptr);
    N(n);
    unsigned char octets[200];
    unsigned char* p = octets;
    N(i2d_ASN1_TYPE(any, &p));
    N(p - octets);
    Bytes(octets, n);
    ASN1_TYPE_free(any);
  }
  End();
  X509_free(certificate);
}
void Anything() {
  for (const char* parameters : {"", "0500", "0101ff", "010100", "020105", "0201ff", "02020080", "06032a0305", "0c0178", "040178", "0303040010", "3000", "3003020105", "3103020105", "a003020105", "800178", "0a0105", "1e0400610062"}) Any(parameters);
}

// The header of a value (X.690, 8.1.2 and 8.1.3): its class and its number, how many octets its contents have, and where they begin. What it returns has 0x20 for one that is constructed, 1 for no length and 0x80 for an error.
void Headers() {
  for (const char* digits : {"020105", "3003020105", "3080", "0280", "a10100", "81810178", "1f810100", "5f1f0100", "df7f0100", "3003", "30", "04820001aa", "04850000000001aa", "0484ffffffff", "04ff", "1f"}) {
    at = 0;
    Put(digits);
    S(digits);
    const unsigned char* p = der;
    long length = 7;
    int tag = 7;
    int class_ = 7;
    const int found = ASN1_get_object(&p, &length, &tag, &class_, at);
    N((found & 0x80) == 0);
    Line();
    N(found);
    if ((found & 0x80) == 0) {
      N(length);
      N(tag);
      N(class_);
      N(p - der);
    }
    End();
  }
}

// ASN1_INTEGER_get_int64(3): a number of 64 bits, and back.
void Integers() {
  for (long value : {0L, 1L, -1L, 127L, 128L, -128L, 256L, 9223372036854775807L, -9223372036854775807L - 1}) {
    ASN1_INTEGER* own = ASN1_INTEGER_new();
    N(ASN1_INTEGER_set_int64(own, value));
    BIGNUM* number = ASN1_INTEGER_to_BN(own, nullptr);
    char* digits = BN_bn2hex(number);
    S(digits);
    OPENSSL_free(digits);
    BN_free(number);
    ASN1_STRING_free(own);
    End();
  }
}

// X509_ALGOR_dup(3): what an algorithm is set to, and its octets.
void Packed(X509_ALGOR* own) {
  ASN1_STRING* octets = ASN1_item_pack(own, ASN1_ITEM_rptr(X509_ALGOR), nullptr);
  N(ASN1_STRING_length(octets));
  Bytes(ASN1_STRING_get0_data(octets), ASN1_STRING_length(octets));
  ASN1_STRING_free(octets);
  End();
}
void Algorithms() {
  X509_ALGOR* own = X509_ALGOR_new();
  N(X509_ALGOR_set0(own, OBJ_nid2obj(NID_rsassaPss), V_ASN1_UNDEF, nullptr));
  Packed(own);
  N(X509_ALGOR_set0(own, OBJ_nid2obj(NID_mgf1), V_ASN1_NULL, nullptr));
  Packed(own);
  for (const EVP_MD* digest : {EVP_sha1(), EVP_sha256(), EVP_sha512()}) {
    X509_ALGOR_set_md(own, digest);
    Packed(own);
  }
  X509_ALGOR_free(own);
  X509_ALGOR_free(nullptr);
}

// The parameters of RSASSA-PSS (RFC 4055, 3.1), into which Node writes by itself: each field stands there only when it isn't the one that holds by itself.
void Limits() {
  RSA_PSS_PARAMS* own = RSA_PSS_PARAMS_new();
  for (int i = 0; i < 4; i++) {
    if (i == 1) {
      own->saltLength = ASN1_INTEGER_new();
      N(ASN1_INTEGER_set_int64(own->saltLength, 32));
    }
    if (i == 2) {
      own->hashAlgorithm = X509_ALGOR_new();
      N(X509_ALGOR_set0(own->hashAlgorithm, OBJ_nid2obj(NID_sha256), V_ASN1_NULL, nullptr));
    }
    if (i == 3) {
      ASN1_STRING* hash = ASN1_item_pack(own->hashAlgorithm, ASN1_ITEM_rptr(X509_ALGOR), nullptr);
      own->maskGenAlgorithm = X509_ALGOR_new();
      N(X509_ALGOR_set0(own->maskGenAlgorithm, OBJ_nid2obj(NID_mgf1), V_ASN1_SEQUENCE, hash));
    }
    ASN1_STRING* octets = ASN1_item_pack(own, ASN1_ITEM_rptr(RSA_PSS_PARAMS), nullptr);
    N(ASN1_STRING_length(octets));
    Bytes(ASN1_STRING_get0_data(octets), ASN1_STRING_length(octets));
    ASN1_STRING_free(octets);
    End();
  }
  RSA_PSS_PARAMS_free(own);
}

// RFC 5280, 7.1: two names match after the string preparation of RFC 4518, which folds letters of every alphabet, takes characters that are made for other programs for the ones that they stand for, and knows no kinds of strings.
void Letters() {
  const char* const none[] = {nullptr, nullptr};
  for (const char* names : {"0c02c389 0c02c3a9", "0c02c3a9 1e0200e9", "0c03efac81 0c026669", "0c0365cc81 0c02c3a9", "0c0161 0c0162"}) {
    char first[40];
    char second[40];
    const char* gap = strstr(names, " ");
    snprintf(first, sizeof first, "%.*s", static_cast<int>(gap - names), names);
    snprintf(second, sizeof second, "%s", gap + 1);
    char pair[100];
    char set[100];
    char subject[100];
    char issuer[100];
    snprintf(pair, sizeof pair, "0603550403%s", first);
    Wrap(set, sizeof set, "30", pair);
    Wrap(subject, sizeof subject, "31", set);
    snprintf(pair, sizeof pair, "0603550403%s", second);
    Wrap(set, sizeof set, "30", pair);
    Wrap(issuer, sizeof issuer, "31", set);
    Fields by;
    by.subject = subject;
    Fields of;
    of.issuer = issuer;
    of.inner = "300a06082a8648ce3d040302";
    Issued(second, by, none, of, none);
  }
}

// What X509_verify_cert_error_string(3) says of each result, and of what is none.
void Results() {
  for (long i = -1; i < 100; i++) {
    N(i);
    S(X509_verify_cert_error_string(i));
    End();
  }
}

// The encoding of a name as a row of values (X.690): each is a set (4.1.2.4).
void Rows() {
  for (const char* digits : {"3000", "300d310b3009060355040613025345", "3006020105020106", "31020500", "30", "3003020105ff"}) {
    at = 0;
    Put(digits);
    S(digits);
    const unsigned char* p = der;
    STACK_OF(ASN1_TYPE)* all = d2i_ASN1_SEQUENCE_ANY(nullptr, &p, at);
    N(all != nullptr);
    Line();
    N(p - der);
    if (all != nullptr) {
      const int count = sk_ASN1_TYPE_num(all);
      N(count);
      for (int i = 0; i < count; i++) N(ASN1_TYPE_get(sk_ASN1_TYPE_value(all, i)));
      sk_ASN1_TYPE_pop_free(all, ASN1_TYPE_free);
    }
    End();
  }
}

// Certificates one behind the other in a BIO, as octets and as text.
int Nothing(char*, int, int, void*) { return 0; }
void Streams() {
  Fields own;
  Make(own);
  for (int size : {at, at - 1, 2, 1, 0}) {
    BIO* bio = BIO_new(BIO_s_mem());
    N(BIO_write(bio, der, size));
    X509* one = d2i_X509_bio(bio, nullptr);
    N(one != nullptr);
    Line();
    N(BIO_pending(bio));
    End();
    X509_free(one);
    BIO_free_all(bio);
  }
  BIO* bio = BIO_new(BIO_s_mem());
  const unsigned char* p = der;
  X509* first = d2i_X509(nullptr, &p, at);
  own.serial = "020102";
  Make(own);
  p = der;
  X509* second = d2i_X509(nullptr, &p, at);
  N(i2d_X509_bio(bio, first));
  N(i2d_X509_bio(bio, second));
  N(BIO_pending(bio));
  End();
  for (int i = 0; i < 3; i++) {
    X509* one = d2i_X509_bio(bio, nullptr);
    N(one == nullptr ? 2 : X509_cmp(one, first) == 0);
    N(BIO_pending(bio));
    End();
    X509_free(one);
  }
  BIO_free_all(bio);
  bio = BIO_new(BIO_s_mem());
  N(PEM_write_bio_X509(bio, first));
  char* text = nullptr;
  const int n = static_cast<int>(BIO_get_mem_data(bio, &text));
  N(n);
  // RFC 7468, 2: "Generators MUST wrap the base64-encoded lines so that each line consists of exactly 64 characters except for the final line", and 5.1 for the label.
  printf(" %.27s %.64s %.25s", text, text + 28, text + n - 26);
  N(text[27]);
  N(text[92]);
  End();
  N(PEM_write_bio_X509(bio, second));
  for (int i = 0; i < 3; i++) {
    X509* one = PEM_read_bio_X509(bio, nullptr, Nothing, nullptr);
    N(one == nullptr ? 2 : X509_cmp(one, first) == 0);
    End();
    X509_free(one);
  }
  BIO_free_all(bio);
  X509_free(first);
  X509_free(second);
}

// X509_get_default_cert_file(3)
void Places() {
  S(X509_get_default_cert_file());
  S(X509_get_default_cert_dir());
  S(X509_get_default_cert_file_env());
  S(X509_get_default_cert_dir_env());
  End();
}

// More of 7.1 and RFC 4518: a letter that only later versions of Unicode fold stays as it is beside one that is folded; U+FFFD is prohibited, and then two names match nothing; a soft hyphen is mapped to nothing; and attributes in one set
// have no order.
void MoreLetters() {
  const char* const none[] = {nullptr, nullptr};
  const char* const names[] = {"310d300b06035504030c04e182a061", "310d300b06035504030c04e182a041", "310d300b06035504030c04efbfbd61", "310d300b06035504030c04efbfbd41", "310d300b06035504030c0461c2ad62", "310b300906035504030c026162",
                               "3114300806035504030c01613008060355040b0c0162", "31143008060355040b0c0142300806035504030c0141", "3109300706035504030c00", "310a300806035504030c0120"};
  for (int i = 0; i < 10; i += 2) {
    Fields by;
    by.subject = names[i];
    Fields of;
    of.issuer = names[i + 1];
    of.inner = "300a06082a8648ce3d040302";
    Issued(names[i + 1], by, none, of, none);
  }
}

// Values of any type that are not well formed (X.690, 8.2 to 8.19), as the parameters of an algorithm and as the value of an attribute: a BOOLEAN of no octet or of two, whole numbers with octets too many or none, a NULL with something in
// it, bits without the first octet, with more than seven left over, and left over of a string that has none (8.6.2.3), identifiers that don't end, and half a
// character. Then strings in pieces: each piece is an OCTET STRING (8.7.3.2), or a BIT STRING (8.6.4.1), and the bits of all pieces are those of the whole.
void Odd() {
  for (const char* value : {"0100", "01020101", "020a", "02020001", "0202ff80", "0200", "0a00", "050100", "0300", "03020861", "030104", "0600", "060180", "06022a80", "06032a8001", "1e0161", "1c03000061", "2403040178", "2c030c0178", "2c03040178",
                            "23080302000103020002", "2303040178", "23080302070103020002", "28800000", "1f8f8f8f8f7f00", "2480248004017800000000"}) {
    char inside[200];
    char outer[200];
    Fields own;
    snprintf(inside, sizeof inside, "06032a0304%s", value);
    Wrap(outer, sizeof outer, "30", inside);
    own.outer = outer;
    extensions[0] = 0;
    X509* certificate = Certificate(own);
    S(value);
    N(certificate != nullptr);
    X509_free(certificate);
    ERR_clear_error();
    Fields other;
    char pair[200];
    snprintf(inside, sizeof inside, "0603550403%s", value);
    Wrap(pair, sizeof pair, "30", inside);
    Wrap(outer, sizeof outer, "31", pair);
    other.subject = outer;
    certificate = Certificate(other);
    N(certificate != nullptr);
    X509_free(certificate);
    Line();
    // The release and the texts don't agree on these, and then there are no errors to compare.
    for (const char* one : {"030104", "2403040178", "2c030c0178", "23080302070103020002", "2480248004017800000000"})
      if (strcmp(one, value) == 0) ERR_clear_error();
    End();
  }
}

// The bits of a signature in two pieces.
void Pieces() {
  Fields own;
  own.signature = "23080302001203020034";
  extensions[0] = 0;
  X509* certificate = Certificate(own);
  N(certificate != nullptr);
  const ASN1_BIT_STRING* bits = nullptr;
  X509_get0_signature(&bits, nullptr, certificate);
  Text(bits);
  Line();
  End();
  X509_free(certificate);
}

// An identifier of 590 octets, which OBJ_obj2txt(3) has no answer for.
void Long() {
  static char id[1300];
  static char inside[1400];
  static char algorithm[1400];
  int n = 0;
  n += snprintf(id, sizeof id, "0682024e2a");
  for (int i = 0; i < 588; i++) n += snprintf(id + n, sizeof id - n, "81");
  n += snprintf(id + n, sizeof id - n, "01");
  Wrap(algorithm, sizeof algorithm, "30", id);
  Fields own;
  own.outer = algorithm;
  extensions[0] = 0;
  X509* certificate = Certificate(own);
  N(certificate != nullptr);
  Line();
  const X509_ALGOR* outer = nullptr;
  X509_get0_signature(nullptr, &outer, certificate);
  const ASN1_OBJECT* object = nullptr;
  X509_ALGOR_get0(&object, nullptr, nullptr, outer);
  N(OBJ_obj2txt(inside, sizeof inside, object, 1));
  N(OBJ_length(object));
  End();
  X509_free(certificate);
}

// Values in a BIO that are no certificate: X.690, 8.1.2.4 for a number above 30, 8.1.3.2 and 8.1.3.5 for lengths, 8.1.5 for the end of contents. The last one is a certificate that says no length, with an empty value of the class
// context-specific and the number 0 in it, which is no end of contents.
void Values() {
  for (const char* digits : {"1f0100", "1f81010178", "1f8181818181810178", "04800000", "0489000000000000000001aa", "3080020101", "30800201010000ff", "0000"}) {
    at = 0;
    Put(digits);
    BIO* bio = BIO_new(BIO_s_mem());
    BIO_write(bio, der, at);
    S(digits);
    X509* one = d2i_X509_bio(bio, nullptr);
    N(one != nullptr);
    Line();
    N(BIO_pending(bio));
    End();
    X509_free(one);
    BIO_free_all(bio);
  }
  Fields own;
  own.inner = "300706032a03048000";
  own.outer = own.inner;
  Make(own);
  const int header = der[1] < 128 ? 2 : der[1] == 0x81 ? 3 : 4;
  const int inside = at - header;
  for (int i = 0; i < inside; i++) der[2 + i] = der[header + i];
  der[1] = 0x80;
  der[2 + inside] = 0;
  der[3 + inside] = 0;
  BIO* bio = BIO_new(BIO_s_mem());
  BIO_write(bio, der, inside + 4);
  X509* one = d2i_X509_bio(bio, nullptr);
  N(one != nullptr);
  Line();
  ERR_clear_error();
  X509_free(one);
  BIO_free_all(bio);
}

}  // namespace

void calls() {
  AllAlternatives();
  Usages();
  Access("one-way", "3011300f06082b060105050730018603783a79");
  Access("two-ways", "301d300c06082b060105050730018600300d06082b06010505073002860178");
  Access("none", "3000");
  Access("no-sequence", "0500");
  Authorities();
  Issuers();
  Anything();
  Headers();
  Integers();
  Algorithms();
  Rows();
  Streams();
  Places();
  Limits();
  Results();
  Letters();
  MoreLetters();
  Values();
  Odd();
  Pieces();
  Long();
}
