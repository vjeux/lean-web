// not yet: v8
// The value of a `try` whose block throws is that of its `catch`, and undefined when that has none (§14.15.3). V8 gives the last value that the block had when it was a declaration behind it that threw, also a
// `var`, and not when an expression or a `throw` did.
for (const code of ['try { 1; let a = missing; } catch { }', 'try { 1; var a = missing; } catch (error) { }', 'try { 1; const { b } = null; } catch { }', 'try { 1; class A extends missing { } } catch { } finally { }',
  'try { 1; throw 0; } catch { }', 'try { 1; missing; } catch { }', 'try { 1; let a = missing; } catch { 2; }', 'try { 1; let a = 2; } catch { }']) log(code, eval(code));
/* v8:
"try { 1; let a = missing; } catch { }" 1
"try { 1; var a = missing; } catch (error) { }" 1
"try { 1; const { b } = null; } catch { }" 1
"try { 1; class A extends missing { } } catch { } finally { }" 1
"try { 1; throw 0; } catch { }" undefined
"try { 1; missing; } catch { }" undefined
"try { 1; let a = missing; } catch { 2; }" 2
"try { 1; let a = 2; } catch { }" 1
spidermonkey, javascriptcore, test262:
"try { 1; let a = missing; } catch { }" undefined
"try { 1; var a = missing; } catch (error) { }" undefined
"try { 1; const { b } = null; } catch { }" undefined
"try { 1; class A extends missing { } } catch { } finally { }" undefined
"try { 1; throw 0; } catch { }" undefined
"try { 1; missing; } catch { }" undefined
"try { 1; let a = missing; } catch { 2; }" 2
"try { 1; let a = 2; } catch { }" 1
*/
