// The file is read: a page has loaded behind its last script, and a harness in a window waits for that.
if (self.document) dispatchEvent(new Event("load"));
else done();
