// Blocks of octets with a label in a text, as `PEM_bytes_read_bio(3)` reads them. Each group of calls is for a sentence of RFC 7468 or of the manual. They were written before the Lean, but not from the sentences alone: whoever wrote them had read OpenSSL's `pem_lib.c` that morning.
// From there are the widths about 65 and 254, the byte order mark, what has a colon in it, most forms of the headers, and of the older labels those that RFC 7468 doesn't name; no sentence says that an answer changes at these.
#include <openssl/pem.h>

#include "said.h"

namespace {

char text[3000];

// What Node says when somebody asks for a password and it has none.
int Nothing(char*, int, int, void*) { return 0; }
int Refused(char*, int, int, void*) { return -1; }
int Given(char* to, int size, int isWriting, void* own) {
  N(size);
  N(isWriting);
  const char* from = static_cast<const char*>(own);
  const int n = static_cast<int>(strlen(from));
  memcpy(to, from, n);
  return n;
}

// Every block that is called so, one after the other, and how much of the text is left.
void Blocks(const char* from, int size, const char* label, pem_password_cb* ask, void* own) {
  BIO* bio = BIO_new_mem_buf(from, size);
  for (int i = 0; i < 4; i++) {
    unsigned char* data = nullptr;
    long n = -7;
    char* name = nullptr;
    const int done = PEM_bytes_read_bio(&data, &n, &name, label, bio, ask, own);
    N(done);
    if (done != 1) break;
    S(name);
    N(n);
    if (n < 40) Bytes(data, n);
    OPENSSL_free(name);
    OPENSSL_free(data);
  }
  N(BIO_pending(bio));
  BIO_free_all(bio);
  End();
}

void Each(std::initializer_list<const char*> all) {
  for (const char* from : all) Blocks(from, -1, "A", Nothing, nullptr);
}

// RFC 7468, 2: a block begins with a line that has a label, and ends with one.
void Ends() {
  Each({"-----BEGIN A-----\nAAEC\n-----END A-----\n", "-----BEGIN A-----\nAAEC\n-----END A-----", "-----BEGIN A-----\nAAEC\n", "-----BEGIN A-----\n", "-----BEGIN A-----", "AAEC\n-----END A-----\n", "", "\n",
        "x-----BEGIN A-----\nAAEC\n-----END A-----\n", " -----BEGIN A-----\nAAEC\n-----END A-----\n", "-----BEGIN A-----x\nAAEC\n-----END A-----\n", "-----BEGIN A-----\nAAEC\n-----END A-----x\n",
        "-----BEGIN A-----\nAAEC\n -----END A-----\n", "-----BEGIN A-----\nAAEC-----END A-----\n", "-----BEGIN A-----AAEC\n-----END A-----\n", "-----BEGIN A-----\nAAEC\n-----BEGIN A-----\nAwQF\n-----END A-----\n"});
}

// 2 and 3: between them is base 64, whose last group has one pad, two or none. A second one can stand on a line of its own.
void Data() {
  Each({"-----BEGIN A-----\n-----END A-----\n", "-----BEGIN A-----\nA\n-----END A-----\n", "-----BEGIN A-----\nAA\n-----END A-----\n", "-----BEGIN A-----\nAAE\n-----END A-----\n", "-----BEGIN A-----\nAA==\n-----END A-----\n",
        "-----BEGIN A-----\nAAE=\n-----END A-----\n", "-----BEGIN A-----\nAB==\n-----END A-----\n", "-----BEGIN A-----\nAAF=\n-----END A-----\n", "-----BEGIN A-----\nAAEC=\n-----END A-----\n", "-----BEGIN A-----\nA===\n-----END A-----\n",
        "-----BEGIN A-----\n====\n-----END A-----\n", "-----BEGIN A-----\nAA=\n=\n-----END A-----\n", "-----BEGIN A-----\nAA\n==\n-----END A-----\n", "-----BEGIN A-----\nAA==\nAAEC\n-----END A-----\n", "-----BEGIN A-----\nAA==AAEC\n-----END A-----\n",
        "-----BEGIN A-----\nAAEC\nAA==\n-----END A-----\n", "-----BEGIN A-----\n+/+/\n-----END A-----\n", "-----BEGIN A-----\n-_-_\n-----END A-----\n", "-----BEGIN A-----\nAA\nEC\n-----END A-----\n", "-----BEGIN A-----\nA\nA\nE\nC\n-----END A-----\n"});
}

// 2: what stands before the boundaries, between blocks and behind them is passed over, and a file can have several.
void Around() {
  Each({"some text\n-----BEGIN A-----\nAAEC\n-----END A-----\n", "Subject: CN=x\n\n-----BEGIN A-----\nAAEC\n-----END A-----\n", "-----BEGIN A-----\nAAEC\n-----END A-----\nmore\n-----BEGIN A-----\nAwQF\n-----END A-----\n",
        "-----BEGIN A-----\nAAEC\n-----END A-----\n-----BEGIN A-----\nAwQF\n-----END A-----\nmore", "-----BEGIN B-----\nAAEC\n-----END B-----\n-----BEGIN A-----\nAwQF\n-----END A-----\n",
        "-----BEGIN A-----\nAAEC\n-----END A-----\n-----BEGIN B-----\nAwQF\n-----END B-----\n-----BEGIN A-----\nBgcI\n-----END A-----\n", "-----BEGIN B-----\n*\n-----END B-----\n-----BEGIN A-----\nAwQF\n-----END A-----\n",
        "-----BEGIN B-----\nAAEC\n-----BEGIN A-----\nAwQF\n-----END A-----\n", "\xEF\xBB\xBF-----BEGIN A-----\nAAEC\n-----END A-----\n", "\n\xEF\xBB\xBF-----BEGIN A-----\nAAEC\n-----END A-----\n", "\xEF\xBB\xBF",
        "-----BEGIN A-----\nAAEC\n-----END A-----\n\xEF\xBB\xBF-----BEGIN A-----\nAwQF\n-----END A-----\n"});
}

// 2: whitespace and what is no character of base 64, and lines that end with CRLF, CR or LF.
void Spaces() {
  Each({"-----BEGIN A-----\r\nAAEC\r\n-----END A-----\r\n", "-----BEGIN A-----\rAAEC\r-----END A-----\r", "-----BEGIN A-----\r\nAAEC\n-----END A-----\n", "-----BEGIN A-----\n\rAAEC\n-----END A-----\n",
        "-----BEGIN A----- \nAAEC\n-----END A-----\n", "-----BEGIN A-----\t\nAAEC\n-----END A-----\n", "-----BEGIN A-----\nAAEC \n-----END A-----\n", "-----BEGIN A-----\nAAEC\t \t\n-----END A-----\n", "-----BEGIN A-----\nAAEC\n-----END A----- \n",
        "-----BEGIN A-----\n AAEC\n-----END A-----\n", "-----BEGIN A-----\nAA EC\n-----END A-----\n", "-----BEGIN A-----\nAA\tEC\n-----END A-----\n", "-----BEGIN A-----\nAA\vEC\n-----END A-----\n", "-----BEGIN A-----\nAA\fEC\n-----END A-----\n",
        "-----BEGIN A-----\nAAEC\v\n-----END A-----\n", "-----BEGIN A-----\nAAEC\f\n-----END A-----\n", "-----BEGIN A-----\nAA*EC\n-----END A-----\n", "-----BEGIN A-----\nAAEC*\n-----END A-----\n", "-----BEGIN A-----\n#\nAAEC\n-----END A-----\n",
        "-----BEGIN A-----\nAA\xC3\xA9"
        "EC\n-----END A-----\n",
        "-----BEGIN A-----\nAA\rEC\n-----END A-----\n", "-----BEGIN A-----\nAA-EC\n-----END A-----\n", "-----BEGIN A-----\nAAEC-\n-----END A-----\n"});
  // With a zero in it.
  const char zeros[] = "-----BEGIN A-----\nAA\0EC\n-----END A-----\n-----BEGIN A-----\nAAEC\0\n-----END A-----\n";
  Blocks(zeros, sizeof zeros - 1, "A", Nothing, nullptr);
  const char early[] = "x\0\n-----BEGIN A-----\0\nAAEC\n-----END A-----\0\n";
  Blocks(early, sizeof early - 1, "A", Nothing, nullptr);
}

// 2: empty space between the first line and the data, and elsewhere.
void Empty() {
  Each({"-----BEGIN A-----\n\nAAEC\n-----END A-----\n", "-----BEGIN A-----\n\n\nAAEC\n-----END A-----\n", "-----BEGIN A-----\n \nAAEC\n-----END A-----\n", "-----BEGIN A-----\n\t\n \nAAEC\n-----END A-----\n",
        "-----BEGIN A-----\nAAEC\n\n-----END A-----\n", "-----BEGIN A-----\nAAEC\n\nAwQF\n-----END A-----\n", "-----BEGIN A-----\n\nAAEC\n\n-----END A-----\n", "-----BEGIN A-----\n\nAAEC\nAwQF\n-----END A-----\n", "-----BEGIN A-----\n\n-----END A-----\n"});
}

// 2: a label has any printable characters but hyphens, none too, single spaces and hyphens between them, and capital letters are others than small ones.
void Labels() {
  for (const char* label : {"A", "a", "", "A B", "A  B", "A-B", "A--B", " A", "A ", "-A", "A-", "A\tB", "A:B", "\xC3\xA9"}) {
    int n = snprintf(text, sizeof text, "-----BEGIN %s-----\nAAEC\n-----END %s-----\n", label, label);
    Blocks(text, n, label, Nothing, nullptr);
    Blocks(text, n, "A", Nothing, nullptr);
  }
}

// 2: the label at the end is the one at the beginning, or a reader can pass over that.
void Others() {
  Each({"-----BEGIN A-----\nAAEC\n-----END B-----\n", "-----BEGIN A-----\nAAEC\n-----END AB-----\n", "-----BEGIN A-----\nAAEC\n-----END -----\n", "-----BEGIN A-----\nAAEC\n-----END a-----\n", "-----BEGIN A-----\nAAEC\n-----END A B-----\n"});
}

// 2: one space in front of the label, and five hyphens at either end, no more and no less.
void Hyphens() {
  Each({"-----BEGIN  A-----\nAAEC\n-----END  A-----\n", "-----BEGINA-----\nAAEC\n-----ENDA-----\n", "-----BEGIN\tA-----\nAAEC\n-----END\tA-----\n", "-----BEGIN A-----\nAAEC\n-----END  A-----\n", "-----BEGIN A-----\nAAEC\n-----ENDA-----\n",
        "----BEGIN A-----\nAAEC\n-----END A-----\n", "------BEGIN A-----\nAAEC\n-----END A-----\n", "-----BEGIN A----\nAAEC\n-----END A-----\n", "-----BEGIN A------\nAAEC\n-----END A------\n", "-----BEGIN A-----\nAAEC\n----END A-----\n",
        "-----BEGIN A-----\nAAEC\n------END A-----\n", "-----BEGIN A-----\nAAEC\n-----END A----\n", "-----BEGIN A-----\nAAEC\n-----END A------\n", "-----begin A-----\nAAEC\n-----end A-----\n"});
}

// 2: lines have 64 characters, and a reader can take others.
void Lines() {
  for (bool isBehindAnother : {false, true}) {
    for (int width : {4, 60, 63, 64, 65, 66, 68, 76, 250, 252, 253, 254, 255, 256, 400, 1000}) {
      int n = snprintf(text, sizeof text, "-----BEGIN A-----\n%s", isBehindAnother ? "\n" : "");
      for (int i = 0; i < 1000; i++) {
        text[n++] = 'A';
        if ((i + 1) % width == 0 || i == 999) text[n++] = '\n';
      }
      n += snprintf(text + n, sizeof text - n, "-----END A-----\n");
      Blocks(text, n, "A", Nothing, nullptr);
    }
  }
  // A short line with a longer one behind it, and a long line in front of the block.
  Each({"-----BEGIN A-----\nAAEC\nAAECAwQFBgcI\n-----END A-----\n", "-----BEGIN A-----\n\nAAEC\nAAECAwQFBgcI\n-----END A-----\n", "-----BEGIN A-----\nAAECAwQFBgcI\nAAEC\n-----END A-----\n"});
  for (int width : {252, 253, 254, 255, 508}) {
    memset(text, 'x', width);
    snprintf(text + width, sizeof text - width, "\n-----BEGIN A-----\nAAEC\n-----END A-----\n");
    Blocks(text, -1, "A", Nothing, nullptr);
    snprintf(text + width, sizeof text - width, "-----BEGIN A-----\nAAEC\n-----END A-----\n");
    Blocks(text, -1, "A", Nothing, nullptr);
  }
}

// 5.1, 6, 7 and 8, and PEM_bytes_read_bio(3): older labels that count as others.
void Older() {
  const char* const labels[] = {"CERTIFICATE", "X509 CERTIFICATE", "X.509 CERTIFICATE", "TRUSTED CERTIFICATE", "CERTIFICATE REQUEST", "NEW CERTIFICATE REQUEST", "X509 CRL", "CRL", "PKCS7", "PKCS #7 SIGNED DATA", "CERTIFICATE CHAIN", "CMS", "PRIVATE KEY",
                                "ENCRYPTED PRIVATE KEY", "RSA PRIVATE KEY", "EC PRIVATE KEY", "DSA PRIVATE KEY", "DH PRIVATE KEY", "ED25519 PRIVATE KEY", "X PRIVATE KEY", "PUBLIC KEY", "RSA PUBLIC KEY", "PARAMETERS", "EC PARAMETERS", "DSA PARAMETERS",
                                "DH PARAMETERS", "X9.42 DH PARAMETERS", "RSA PARAMETERS", "ANY PRIVATE KEY"};
  for (const char* wanted : {"CERTIFICATE", "X509 CERTIFICATE", "TRUSTED CERTIFICATE", "CERTIFICATE REQUEST", "X509 CRL", "PKCS7", "CMS", "ANY PRIVATE KEY", "PRIVATE KEY", "PARAMETERS", "DH PARAMETERS", "X9.42 DH PARAMETERS", "PUBLIC KEY"}) {
    S(wanted);
    printf(":");
    for (const char* label : labels) {
      snprintf(text, sizeof text, "-----BEGIN %s-----\nAAEC\n-----END %s-----\n", label, label);
      BIO* bio = BIO_new_mem_buf(text, -1);
      unsigned char* data = nullptr;
      long n = 0;
      if (PEM_bytes_read_bio(&data, &n, nullptr, wanted, bio, Nothing, nullptr) == 1) printf(" [%s]", label);
      OPENSSL_free(data);
      BIO_free_all(bio);
      ERR_clear_error();
    }
    End();
  }
}

// 2 says that there are no headers. By PEM_read_bio_PrivateKey(3), "PEM ENCRYPTION FORMAT", one can say that the data are encrypted, with which cipher and with which vector.
void Headers() {
  Each({"-----BEGIN A-----\nKey: value\n\nAAEC\n-----END A-----\n", "-----BEGIN A-----\nKey: value\nAAEC\n-----END A-----\n", "-----BEGIN A-----\nAAEC\n\nKey: value\n-----END A-----\n", "-----BEGIN A-----\n:\n\nAAEC\n-----END A-----\n",
        "-----BEGIN A-----\nProc-Type: 4,ENCRYPTED\n\nAAEC\n-----END A-----\n", "-----BEGIN A-----\nProc-Type: 4,ENCRYPTED\nDEK-Info: none\n\nAAEC\n-----END A-----\n", "-----BEGIN A-----\nProc-Type: 4,MIC-ONLY\n\nAAEC\n-----END A-----\n",
        "-----BEGIN A-----\nProc-Type: 5,ENCRYPTED\n\nAAEC\n-----END A-----\n", "-----BEGIN A-----\nProc-Type: 4;ENCRYPTED\n\nAAEC\n-----END A-----\n", "-----BEGIN A-----\nProc-Type: 4,ENCRYPTED\nDEK-Inf: AES-128-CBC\n\nAAEC\n-----END A-----\n",
        "-----BEGIN A-----\nDEK-Info: AES-128-CBC,00112233445566778899AABBCCDDEEFF\n\nAAEC\n-----END A-----\n"});
}

// The same place: the key comes from the password by one round of MD5 with 8 octets of the vector, and the vector is as long as the cipher wants it.
void Encrypted() {
  const char password[] = "secret";
  const char another[] = "Secret";
  const char aes[] = "ouyx/RVCWn/xG2Zj2dXW8g==";
  const char des[] = "XsjrtFV0w4TDIb6h8Va98g==";
  for (const char* head : {"Proc-Type: 4,ENCRYPTED\nDEK-Info: AES-128-CBC,00112233445566778899AABBCCDDEEFF", "Proc-Type: 4,ENCRYPTED\nDEK-Info: aes-128-cbc,00112233445566778899aabbccddeeff",
                           "Proc-Type:4,ENCRYPTED\nDEK-Info:AES-128-CBC,00112233445566778899AABBCCDDEEFF", "Proc-Type: 4, ENCRYPTED \nDEK-Info: AES-128-CBC ,00112233445566778899AABBCCDDEEFF",
                           "Proc-Type: 4,ENCRYPTED\nDEK-Info: AES-128-CBC, 00112233445566778899AABBCCDDEEFF", "Proc-Type: 4,ENCRYPTED\nDEK-Info: AES-128-CBC,00112233445566778899AABBCCDDEEFF00",
                           "Proc-Type: 4,ENCRYPTED\nDEK-Info: AES-128-CBC,00112233445566778899AABBCCDDEE", "Proc-Type: 4,ENCRYPTED\nDEK-Info: AES-128-CBC,00112233445566778899AABBCCDDEEFG",
                           "Proc-Type: 4,ENCRYPTED\nDEK-Info: AES-128-CBC,", "Proc-Type: 4,ENCRYPTED\nDEK-Info: AES-128-CBC", "Proc-Type: 4,ENCRYPTED\nDEK-Info: AES-129-CBC,00112233445566778899AABBCCDDEEFF",
                           "Proc-Type: 4,ENCRYPTED\nDEK-Info: AES-128-ECB,00112233445566778899AABBCCDDEEFF", "Proc-Type: 4,ENCRYPTED\nDEK-Info: AES-128-ECB",
                           "Proc-Type: 4,ENCRYPTED\nDEK-Info: AES-128-CBC,00112233445566778899AABBCCDDEEFF\nMore: value", "Key: value\nProc-Type: 4,ENCRYPTED\nDEK-Info: AES-128-CBC,00112233445566778899AABBCCDDEEFF",
                           "Proc-Type: 4,ENCRYPTED\r\nDEK-Info: AES-128-CBC,00112233445566778899AABBCCDDEEFF\r"}) {
    snprintf(text, sizeof text, "-----BEGIN A-----\n%s\n\n%s\n-----END A-----\n", head, aes);
    Blocks(text, -1, "A", Given, const_cast<char*>(password));
  }
  snprintf(text, sizeof text, "-----BEGIN A-----\nProc-Type: 4,ENCRYPTED\nDEK-Info: DES-EDE3-CBC,0011223344556677\n\n%s\n-----END A-----\n", des);
  Blocks(text, -1, "A", Given, const_cast<char*>(password));
  snprintf(text, sizeof text, "-----BEGIN A-----\nProc-Type: 4,ENCRYPTED\nDEK-Info: AES-128-CBC,00112233445566778899AABBCCDDEEFF\n\n%s\n-----END A-----\n", aes);
  Blocks(text, -1, "A", Given, const_cast<char*>(another));
  Blocks(text, -1, "A", Nothing, nullptr);
  Blocks(text, -1, "A", Refused, nullptr);
  // Without a function the last argument is the password itself.
  Blocks(text, -1, "A", nullptr, const_cast<char*>(password));
  Blocks(text, -1, "A", nullptr, const_cast<char*>(another));
}

// More for the sentences of section 2: a file whose lines end with CR alone, two blocks in it, and a CRLF that stands where the library's buffer ends; letters of another alphabet behind a boundary; a block that begins in another one and doesn't end as it began; and labels in small letters.
void More() {
  Each({"-----BEGIN A-----\rAAEC\r-----END A-----\r-----BEGIN A-----\rAwQF\r-----END A-----\r", "x\r-----BEGIN A-----\rAAEC\r-----END A-----\rx\r", "-----BEGIN A-----\xC3\xA9\nAAEC\n-----END A-----\n",
        "-----BEGIN A-----\nAAEC\n-----END A-----\xC3\xA9\n", "-----BEGIN A-----\nAAEC\n-----BEGIN B-----\nAwQF\n-----END A-----\n", "-----BEGIN A-----\nKey: value\n\n\nAAEC\n-----END A-----\n"});
  int n = snprintf(text, sizeof text, "-----BEGIN A-----\r\n");
  for (int i = 0; i < 253; i++) text[n++] = i < 252 ? 'A' : ' ';
  snprintf(text + n, sizeof text - n, "\r\nAAEC\r\n-----END A-----\r\n");
  Blocks(text, -1, "A", Nothing, nullptr);
  for (const char* label : {"rsa PRIVATE KEY", "Ec PRIVATE KEY", "RSA private key"}) {
    snprintf(text, sizeof text, "-----BEGIN %s-----\nAAEC\n-----END %s-----\n", label, label);
    Blocks(text, -1, "ANY PRIVATE KEY", Nothing, nullptr);
  }
}

// What is left in a BIO behind a block, for lines that end in each way, with a line of any length in front: the next call goes on there.
void Left() {
  for (const char* end : {"\n", "\r\n", "\r"}) {
    for (const char* label : {"A", ""}) {
      for (int lead = 0; lead < 16; lead++) {
        memset(text, 'x', lead);
        snprintf(text + lead, sizeof text - lead, "%s-----BEGIN %s-----%sAAEC%s-----END %s-----%s-----BEGIN %s-----%sAwQF%s-----END %s-----%smore", end, label, end, end, label, end, label, end, end, label, end);
        BIO* bio = BIO_new_mem_buf(text, -1);
        for (int i = 0; i < 2; i++) {
          unsigned char* data = nullptr;
          long n = 0;
          N(PEM_bytes_read_bio(&data, &n, nullptr, label, bio, Nothing, nullptr));
          N(BIO_pending(bio));
          OPENSSL_free(data);
        }
        BIO_free_all(bio);
      }
      End();
    }
  }
}

// The same of a file, which is read from its beginning each time: what the second of two readers gets behind the first one.
void InFile() {
  for (const char* end : {"\n", "\r\n", "\r"}) {
    snprintf(text, sizeof text, "x%s-----BEGIN A-----%sAAEC%s-----END A-----%s-----BEGIN A-----%sAwQF%s-----END A-----%smore", end, end, end, end, end, end, end);
    BIO* bio = BIO_new_file("pem", "w");
    N(BIO_write(bio, text, static_cast<int>(strlen(text))));
    BIO_free_all(bio);
    bio = BIO_new_file("pem", "r");
    for (int i = 0; i < 2; i++) {
      unsigned char* data = nullptr;
      long n = 0;
      N(PEM_bytes_read_bio(&data, &n, nullptr, "A", bio, Nothing, nullptr));
      if (n > 0) Bytes(data, n);
      N(BIO_tell(bio));
      OPENSSL_free(data);
    }
    BIO_free_all(bio);
    End();
  }
}

// A BIO of somebody else's kind, as Node has one: it gives the lines of a text.
const char* source = nullptr;
int place = 0;
int Create(BIO* bio) {
  BIO_set_init(bio, 1);
  return 1;
}
int Gets(BIO*, char* to, int size) {
  int n = 0;
  while (n < size - 1 && source[place] != 0) {
    const char c = source[place++];
    to[n++] = c;
    if (c == '\n') break;
  }
  to[n] = 0;
  return n;
}
void Foreign() {
  BIO_METHOD* kind = BIO_meth_new(BIO_TYPE_MEM, "ours");
  N(BIO_meth_set_create(kind, Create));
  N(BIO_meth_set_gets(kind, Gets));
  End();
  for (const char* from : {"x\n-----BEGIN A-----\nAAEC\nAwQF\n-----END A-----\n-----BEGIN A-----\nBgcI\n-----END A-----\n", "x\r\n-----BEGIN A-----\r\nAAEC\r\nAwQF\r\n-----END A-----\r\n-----BEGIN A-----\r\nBgcI\r\n-----END A-----\r\n",
                           "-----BEGIN A-----\r\nProc-Type: 4,ENCRYPTED\r\nDEK-Info: AES-128-CBC,00112233445566778899AABBCCDDEEFF\r\n\r\nouyx/RVCWn/xG2Zj2dXW8g==\r\n-----END A-----\r\n"}) {
    source = from;
    place = 0;
    BIO* bio = BIO_new(kind);
    for (int i = 0; i < 3; i++) {
      unsigned char* data = nullptr;
      long n = 0;
      char password[] = "secret";
      N(PEM_bytes_read_bio(&data, &n, nullptr, "A", bio, nullptr, password));
      if (n > 0) Bytes(data, n);
      OPENSSL_free(data);
    }
    BIO_free_all(bio);
    End();
  }
  // A line without a colon stands in front of a header, and all lines end with CRLF.
  Blocks("-----BEGIN A-----\r\nAAEC\r\nKey: value\r\n\r\nAwQF\r\n-----END A-----\r\n", -1, "A", Nothing, nullptr);
}

// How long a line can be behind an empty one: behind headers, which RFC 7468 doesn't permit, and behind data, where it says that whitespace is passed over.
void Behind() {
  const char data[] = "gGlVC/sfig2dX+tIPsLgrs13p9rn0vBSs16wHIDsvmUkUtVK0NRdJAjg2rdnret+Va4rOffPh69dNrcA58xV4w==";
  for (int first : {60, 63, 64, 65, 88}) {
    snprintf(text, sizeof text, "-----BEGIN A-----\nProc-Type: 4,ENCRYPTED\nDEK-Info: AES-128-CBC,00112233445566778899AABBCCDDEEFF\n\n%.*s\n%s%s-----END A-----\n", first, data, data + first, first == 88 ? "" : "\n");
    char password[] = "secret";
    Blocks(text, -1, "A", nullptr, password);
  }
  Each({"-----BEGIN A-----\nAAEC\n\nAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA\n-----END A-----\n", "-----BEGIN A-----\nAAEC\n\nAAEC\nAAECAwQF\n-----END A-----\n"});
}

// "DEK-Info contains two comma separated values": without the comma, for a cipher with a vector and for one without; and what stands behind the word `ENCRYPTED`.
void Commas() {
  for (const char* head : {"Proc-Type: 4,ENCRYPTED\nDEK-Info: AES-128-CBC 00112233445566778899AABBCCDDEEFF", "Proc-Type: 4,ENCRYPTED\nDEK-Info: AES-128-CBC;00112233445566778899AABBCCDDEEFF", "Proc-Type: 4,ENCRYPTED\nDEK-Info: AES-128-ECB x",
                           "Proc-Type: 4,ENCRYPTEDLY\nDEK-Info: AES-128-CBC,00112233445566778899AABBCCDDEEFF", "Proc-Type: 4,ENCRYPTED x\nDEK-Info: AES-128-CBC,00112233445566778899AABBCCDDEEFF"}) {
    snprintf(text, sizeof text, "-----BEGIN A-----\n%s\n\nouyx/RVCWn/xG2Zj2dXW8g==\n-----END A-----\n", head);
    char password[] = "secret";
    Blocks(text, -1, "A", nullptr, password);
  }
}

// What is left behind a block whose data line has any number of blanks at its end, so that a reader that takes several bytes at once begins the last boundary at any place of them. In `Left` only the line in front varies, and behind the first boundary that says nothing any more.
void Widths() {
  const char blanks[] = "                    ";
  for (const char* end : {"\n", "\r\n", "\r"}) {
    for (int n = 0; n <= 20; n++) {
      snprintf(text, sizeof text, "-----BEGIN -----%sAAEC%.*s%s-----END -----%smore", end, n, blanks, end, end);
      BIO* bio = BIO_new_mem_buf(text, -1);
      unsigned char* data = nullptr;
      long size = 0;
      N(PEM_bytes_read_bio(&data, &size, nullptr, "", bio, Nothing, nullptr));
      N(BIO_pending(bio));
      OPENSSL_free(data);
      BIO_free_all(bio);
    }
    End();
  }
}

}  // namespace

void calls() {
  Ends();
  Data();
  Around();
  Spaces();
  Empty();
  Labels();
  Others();
  Hyphens();
  Lines();
  Older();
  Headers();
  Encrypted();
  More();
  Left();
  InFile();
  Foreign();
  Behind();
  Commas();
  Widths();
}
