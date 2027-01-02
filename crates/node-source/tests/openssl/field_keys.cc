// Keys of DSA and Diffie–Hellman.
#include "keys.h"

namespace {

void Dsa() {
  Whole(FfcKey("DSA", pair, dsa1024_p, dsa1024_q, dsa1024_g, dsa1024_x, dsa1024_y));
  Whole(FfcKey("DSA", shown, dsa2048_p, dsa2048_q, dsa2048_g, nullptr, dsa2048_y));
  Whole(FfcKey("DSA", common, dsa1024_p, dsa1024_q, dsa1024_g, nullptr, nullptr));
  // A public key that isn't the private one's, one that is 1, and one that is larger than the prime.
  Whole(FfcKey("DSA", pair, dsa1024_p, dsa1024_q, dsa1024_g, dsa1024_x, dsa1024_g));
  Whole(FfcKey("DSA", shown, dsa1024_p, dsa1024_q, dsa1024_g, nullptr, "01"));
  Whole(FfcKey("DSA", shown, dsa1024_p, dsa1024_q, dsa1024_g, nullptr, dsa2048_p));
  // No order, and a generator that has another one.
  Whole(FfcKey("DSA", common, dsa1024_p, nullptr, dsa1024_g, nullptr, nullptr));
  Whole(FfcKey("DSA", shown, dsa1024_p, dsa1024_q, "02", nullptr, dsa1024_y));
}

void Dh() {
  Whole(FfcKey("DH", pair, dh512_p, nullptr, dh512_g, dh512_x, dh512_y));
  Whole(FfcKey("DH", shown, dh512_p, nullptr, dh512_g, nullptr, dh512b_y));
  Whole(FfcKey("DH", common, dh512_p, nullptr, dh512_g, nullptr, nullptr));
  Whole(FfcKey("DHX", pair, dsa1024_p, dsa1024_q, dsa1024_g, dsa1024_x, dsa1024_y));
  Whole(FfcKey("DH", pair, dh512_p, nullptr, dh512_g, dh512_x, "01"));
  // Groups with names, and a private key with its length.
  for (const char* name : {"modp_2048", "ffdhe2048", "dh_2048_256", "nothing"}) {
    Begin();
    WithText("group", name);
    Whole(Made("DH", common));
  }
  Begin();
  WithText("group", "modp_2048");
  WithNumber("priv", modp14_x);
  WithNumber("pub", modp14_y);
  Whole(Made("DH", pair));
  Begin();
  WithNumber("p", dh512_p);
  WithNumber("g", dh512_g);
  WithInteger("priv_len", 200);
  Whole(Made("DH", common));
}

}  // namespace

void calls() {
  Count();
  Dsa();
  Dh();
}
