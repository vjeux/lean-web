// For which names a certificate is, by X509_check_host(3) and RFC 5280, 7.5, and how a name is printed, by X509_NAME_print_ex(3) and ASN1_STRING_print_ex(3). These calls were written before the Lean, from the pages.
#include "certificates.h"

namespace {

// One attribute of a name in a set of its own.
void Attribute(char* to, size_t size, const char* type, const char* tag, const char* text) {
  char value[1000];
  char both[1000];
  char pair[1000];
  Word(value, sizeof value, tag, text);
  snprintf(both, sizeof both, "%s%s", type, value);
  Wrap(pair, sizeof pair, "30", both);
  Wrap(to, size, "31", pair);
}

const char* const kCommon = "0603550403";
const char* const kMail = "06092a864886f70d010901";

// A certificate with one alternative name, which is a value already, or with none, and with one attribute in its subject, or none.
X509* Named(const char* name, const char* type, const char* text) {
  extensions[0] = 0;
  if (name != nullptr) {
    char names[1000];
    Wrap(names, sizeof names, "30", name);
    Extend(kSubjectNames, "", names);
  }
  Fields own;
  char subject[1000];
  subject[0] = 0;
  if (text != nullptr) Attribute(subject, sizeof subject, type, "16", text);
  own.subject = subject;
  return Certificate(own);
}

void Host(X509* own, const char* name, size_t size, unsigned int flags) {
  S(name);
  N(flags);
  char* peer = nullptr;
  N(X509_check_host(own, name, size, flags, &peer));
  S(peer);
  OPENSSL_free(peer);
  End();
}

// "By default, wildcards are supported and they match only in the left-most label; but they may match part of that label with an explicit prefix or suffix."
void Hosts() {
  for (const char* pattern : {"www.example.com", "*.example.com", "w*.example.com", "*w.example.com"}) {
    char name[1000];
    Word(name, sizeof name, "82", pattern);
    X509* own = Named(name, kCommon, "cn.example.com");
    for (const char* host : {"www.example.com", "WWW.EXAMPLE.COM", "example.com", "a.www.example.com", ".example.com", "w.example.com", "xw.example.com", "www.example.org"}) {
      S(pattern);
      Host(own, host, strlen(host), 0);
    }
    X509_free(own);
  }
}

// Each flag that the page lists, and which of a certificate's names count.
void Flagged(const char* tag, const char* pattern, const char* common, const char* host, unsigned int flags) {
  char name[1000];
  if (pattern != nullptr) Word(name, sizeof name, tag, pattern);
  X509* own = Named(pattern == nullptr ? nullptr : name, kCommon, common);
  S(pattern);
  Host(own, host, strlen(host), flags);
  X509_free(own);
}
void Flags() {
  Flagged("82", "*.example.com", nullptr, "www.example.com", X509_CHECK_FLAG_NO_WILDCARDS);
  Flagged("82", "www.example.com", nullptr, "www.example.com", X509_CHECK_FLAG_NO_WILDCARDS);
  Flagged("82", "w*.example.com", nullptr, "www.example.com", X509_CHECK_FLAG_NO_PARTIAL_WILDCARDS);
  Flagged("82", "*.example.com", nullptr, "www.example.com", X509_CHECK_FLAG_NO_PARTIAL_WILDCARDS);
  Flagged("82", "*.example.com", nullptr, "a.www.example.com", X509_CHECK_FLAG_MULTI_LABEL_WILDCARDS);
  Flagged("82", "w*.example.com", nullptr, "wa.www.example.com", X509_CHECK_FLAG_MULTI_LABEL_WILDCARDS);
  Flagged("82", "www.example.com", nullptr, ".example.com", X509_CHECK_FLAG_SINGLE_LABEL_SUBDOMAINS);
  Flagged("82", "www.sub.example.com", nullptr, ".example.com", X509_CHECK_FLAG_SINGLE_LABEL_SUBDOMAINS);
  Flagged("82", "www.sub.example.com", nullptr, ".example.com", 0);
  for (unsigned int flags : {0u, static_cast<unsigned int>(X509_CHECK_FLAG_ALWAYS_CHECK_SUBJECT), static_cast<unsigned int>(X509_CHECK_FLAG_ALWAYS_CHECK_SUBJECT | X509_CHECK_FLAG_NEVER_CHECK_SUBJECT)})
    Flagged("82", "www.example.com", "cn.example.com", "cn.example.com", flags);
  Flagged("82", nullptr, "cn.example.com", "cn.example.com", 0);
  Flagged("82", nullptr, "cn.example.com", "cn.example.com", X509_CHECK_FLAG_NEVER_CHECK_SUBJECT);
  Flagged("81", "a@example.com", "cn.example.com", "cn.example.com", 0);
  // "zero in which case the length is calculated with strlen(name)", and "-2 if the provided name contains embedded NULs".
  char name[1000];
  Word(name, sizeof name, "82", "www.example.com");
  X509* own = Named(name, kCommon, nullptr);
  Host(own, "www.example.com", 0, 0);
  Host(own, "www.example.com\0x", 17, 0);
  X509_free(own);
}

// RFC 5280, 7.5: "the local-part of each name is an exact match", and the host "using a case-insensitive ASCII comparison".
void Mail(const char* tag, const char* name, const char* subject, const char* address, unsigned int flags) {
  char value[1000];
  if (name != nullptr) Word(value, sizeof value, tag, name);
  X509* own = Named(name == nullptr ? nullptr : value, kMail, subject);
  S(name);
  S(subject);
  S(address);
  N(flags);
  N(X509_check_email(own, address, strlen(address), flags));
  End();
  X509_free(own);
}
void Mails() {
  for (const char* address : {"a@example.com", "a@EXAMPLE.COM", "A@example.com", "b@example.com", "a@example.org", "example.com"}) Mail("81", "a@example.com", nullptr, address, 0);
  Mail("81", nullptr, "s@example.com", "s@example.com", 0);
  Mail("81", nullptr, "s@example.com", "s@example.com", X509_CHECK_FLAG_NEVER_CHECK_SUBJECT);
  Mail("81", "a@example.com", "s@example.com", "s@example.com", 0);
  Mail("81", "a@example.com", "s@example.com", "s@example.com", X509_CHECK_FLAG_ALWAYS_CHECK_SUBJECT);
  Mail("82", "www.example.com", "s@example.com", "s@example.com", 0);
}

// "Only explicitly marked addresses in the certificates are considered; IP addresses stored in DNS names and Common Names are ignored."
void Address(const char* name, const char* common, const char* digits) {
  X509* own = Named(name, kCommon, common);
  unsigned char address[32];
  const int n = static_cast<int>(strlen(digits)) / 2;
  for (int i = 0; i < n; i++) address[i] = static_cast<unsigned char>(Digit(digits[2 * i]) * 16 + Digit(digits[2 * i + 1]));
  S(name);
  S(common);
  S(digits);
  N(X509_check_ip(own, address, n, 0));
  End();
  X509_free(own);
}
void Addresses() {
  for (const char* digits : {"7f000001", "7f000002", "00000000000000000000000000000001", "00000000000000000000ffff7f000001"}) Address("87047f000001", nullptr, digits);
  Address("871000000000000000000000000000000001", nullptr, "00000000000000000000000000000001");
  Address(nullptr, "127.0.0.1", "7f000001");
  Address("82093132372e302e302e31", nullptr, "7f000001");
}

// A name as a text, by what each flag says. What isn't a printable character of ASCII stands in brackets, by its number.
void Printed(const char* subject, unsigned long flags) {
  Fields own;
  own.subject = subject;
  extensions[0] = 0;
  X509* certificate = Certificate(own);
  BIO* bio = BIO_new(BIO_s_mem());
  N(X509_NAME_print_ex(bio, X509_get_subject_name(certificate), 0, flags) >= 0);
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
  End();
  BIO_free_all(bio);
  X509_free(certificate);
}
// What Node asks for (`kX509NameFlagsRFC2253WithinUtf8JSON` and `kX509NameFlagsMultiline` in `deps/ncrypto/ncrypto.cc`), and the three that the page has a name for.
void Names() {
  const unsigned long flags[] = {XN_FLAG_RFC2253, XN_FLAG_RFC2253 & ~ASN1_STRFLGS_ESC_MSB & ~ASN1_STRFLGS_ESC_CTRL, ASN1_STRFLGS_ESC_2253 | ASN1_STRFLGS_ESC_CTRL | ASN1_STRFLGS_UTF8_CONVERT | XN_FLAG_SEP_MULTILINE | XN_FLAG_FN_SN,
                                 XN_FLAG_ONELINE, XN_FLAG_MULTILINE};
  for (unsigned long one : flags) {
    // C=SE, O=Orgé, CN=a name
    Printed("310b3009060355040613025345310e300c060355040a0c054f7267c3a9310f300d0603550403130661206e616d65", one);
    // Each character that RFC 2253 escapes, in the middle, at the beginning and at the end.
    Printed("311830160603550403130f612c622b6322645c653c663e673b68", one);
    Printed("310c300a060355040313032078203109300706035504031300310b3009060355040313022378310a30080603550403130120", one);
    // A character that only controls, and one of 32 bits.
    Printed("310b3009060355040c0c020a78310d300b060355040c0c04f09f9880", one);
    // Two in one set, one that nobody knows, and kinds of strings that are not in UTF-8.
    Printed("31143008060355040b13016130080603550403130162310a300806035504031401e9310a300806032a03040c0178310d300b06035504031e0400e9263a", one);
    Printed("310b3009060355040303020061", one);
    Printed("", one);
  }
}

}  // namespace

void calls() {
  Hosts();
  Flags();
  Mails();
  Addresses();
  Names();
}
