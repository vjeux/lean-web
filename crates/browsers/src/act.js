// What a page gets when somebody is before the browser: what they do, done by the browser itself. The promise is fulfilled when it has dealt with it. All of it is in the address, so that whoever serves the page needs nothing else.
const act = async (...acts) => {
  const said = await (await fetch("/act?" + encodeURIComponent(JSON.stringify(acts)))).text();
  if (said) throw new Error(said);
};
