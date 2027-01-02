// An addon for the pinned Node around a file with a function `calls`, which `CALLS` names: what that one prints is what the release answers.
#include <node.h>

#include <cstdio>

#include CALLS

static void Run(const v8::FunctionCallbackInfo<v8::Value>&) {
  calls();
  fflush(stdout);
}

NODE_MODULE_INIT(/* exports, module, context */) { NODE_SET_METHOD(exports, "run", Run); }
