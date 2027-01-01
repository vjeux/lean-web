// Calls of V8, as an addon for the pinned Node: what it prints is what `lean/NodeHost/ApiTest.lean` has to give for the same calls.
#include <node.h>

#include <cstdio>

using namespace v8;

// A value as `String(value)` has it.
struct Text {
  char bytes[200];
  Text(Isolate* isolate, Local<Context> context, MaybeLocal<Value> value) {
    Local<Value> some;
    Local<String> string;
    const char* none = nullptr;
    if (!value.ToLocal(&some)) none = "empty";
    else if (!some->ToString(context).ToLocal(&string)) none = "throws";
    if (none != nullptr) {
      snprintf(bytes, sizeof bytes, "%s", none);
    } else {
      bytes[string->WriteUtf8V2(isolate, bytes, sizeof bytes - 1)] = 0;
    }
  }
};

static void Run(const FunctionCallbackInfo<Value>& args) {
  Isolate* i = args.GetIsolate();
  Local<Context> c = i->GetCurrentContext();
  auto text = [&](MaybeLocal<Value> value) { return Text(i, c, value); };
  auto string = [&](const char* bytes) { return String::NewFromUtf8(i, bytes).ToLocalChecked(); };
  auto number = [&](int n) { return Integer::New(i, n).As<Value>(); };

  printf("integer %d\n", static_cast<int>(number(-7).As<Integer>()->Value()));
  printf("number %d\n", static_cast<int>(2 * Number::New(i, 1.5)->Value()));
  Local<String> word = string("h\xc3\xa9llo\xe2\x82\xac");
  printf("string %d %d %d %s\n", word->Length(), static_cast<int>(word->Utf8LengthV2(i)), word->ContainsOnlyOneByte(),
         text(word).bytes);

  Local<Object> object = Object::New(i);
  Local<String> a = string("a");
  Local<String> b = string("b");
  printf("set %d\n", object->Set(c, a, number(3)).FromJust());
  printf("get %s %s\n", text(object->Get(c, a)).bytes, text(object->Get(c, b)).bytes);
  printf("has %d %d\n", object->Has(c, a).FromJust(), object->Has(c, b).FromJust());
  // C++ doesn't say which argument of a call comes first, so what changes something stands by itself.
  bool is_deleted = object->Delete(c, a).FromJust();
  printf("delete %d %d\n", is_deleted, object->Has(c, a).FromJust());

  Local<Value> items[] = {number(1), a, Null(i)};
  Local<Array> array = Array::New(i, items, 3);
  printf("array %u %s\n", array->Length(), text(array).bytes);
  Local<Map> map = Map::New(i);
  map->Set(c, a, items[0]).ToLocalChecked();
  printf("map %s %s\n", text(map->Get(c, a)).bytes, text(map->Get(c, items[0])).bytes);

  Local<Private> secret = Private::ForApi(i, a);
  object->SetPrivate(c, secret, items[0]).FromJust();
  printf("private %d %d %u\n", object->HasPrivate(c, secret).FromJust(), object->Has(c, a).FromJust(),
         object->GetOwnPropertyNames(c).ToLocalChecked()->Length());

  Local<Value> error = Exception::TypeError(string("broken"));
  printf("error %s %d %d\n", text(error).bytes, error->IsNativeError(), array->IsNativeError());

  Local<ArrayBuffer> buffer = ArrayBuffer::New(i, 8);
  Local<Uint8Array> view = Uint8Array::New(buffer, 2, 5);
  static_cast<unsigned char*>(buffer->Data())[3] = 200;
  printf("bytes %d %d %s\n", static_cast<int>(view->ByteOffset()), static_cast<int>(view->ByteLength()), text(view).bytes);

  printf("equal %d %d %d\n", string("a")->StrictEquals(a), items[2]->Equals(c, Undefined(i)).FromJust(),
         number(1)->StrictEquals(string("1")));
  printf("json %s\n", text(JSON::Stringify(c, array).ToLocalChecked()).bytes);
  Local<Symbol> symbol = Symbol::For(i, a);
  printf("symbol %s %d\n", text(symbol->Description(i)).bytes, symbol->StrictEquals(Symbol::For(i, string("a"))));
  bool is_whole = true;
  long long wrapped = BigInt::NewFromUnsigned(i, 1ull << 63)->Int64Value(&is_whole);
  printf("bigint %lld %d\n", wrapped, is_whole);

  Local<Promise::Resolver> resolver = Promise::Resolver::New(c).ToLocalChecked();
  int before = resolver->GetPromise()->State();
  resolver->Resolve(c, a).FromJust();
  printf("promise %d %d %s\n", before, resolver->GetPromise()->State(), text(resolver->GetPromise()->Result()).bytes);

  {
    TryCatch tries(i);
    bool early = tries.HasCaught();
    bool is_empty = items[2]->ToObject(c).IsEmpty();
    printf("caught %d %d %d %s\n", early, is_empty, tries.HasCaught(), text(tries.Exception()->TypeOf(i)).bytes);
  }

  Local<FunctionTemplate> made_from = FunctionTemplate::New(i);
  made_from->SetClassName(string("Thing"));
  made_from->InstanceTemplate()->SetInternalFieldCount(2);
  made_from->PrototypeTemplate()->Set(a, number(5));
  Local<Function> thing = made_from->GetFunction(c).ToLocalChecked();
  Local<Object> one = thing->NewInstance(c, 0, nullptr).ToLocalChecked();
  printf("class %s %d %d\n", text(thing->Get(c, string("name"))).bytes, thing->IsConstructor(), object->IsConstructor());
  printf("instance %s %d %s\n", text(one->GetConstructorName()).bytes, one->InternalFieldCount(), text(one->Get(c, a)).bytes);
  printf("type %s %s\n", text(thing->TypeOf(i)).bytes, text(one->TypeOf(i)).bytes);
}

NODE_MODULE_INIT() { NODE_SET_METHOD(exports, "run", Run); }
