// A script begins at another host, and comes back to `/back`, which says what was seen there.
async function answer({ first }) {
  location.href = `${first}?${encodeURIComponent(location.origin)}`;
  await new Promise(() => {});
}
