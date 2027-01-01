// not yet: spidermonkey, javascriptcore
// The standard leaves it to the implementation which pairs a sort asks its comparator about (§23.1.3.30.1), and a program sees
// them (docs/open-points.md). V8's are the steps of all profiles, for an array and for a TypedArray: how many calls, a number
// that is made of all pairs, and whether what comes of them is in order and stable. The arrays are of one run and of
// several, which are merged from both sides, with leaps. The other two engines ask about other pairs, and all of them
// give the same order. V8's `toSorted` looks for what is in order already also where there are fewer than 8 values, and its
// `sort` inserts these one by one.
function calls(ranks, make = (values) => values, method = 'sort') {
  let sum = 0, count = 0;
  const sorted = make(ranks.map((_, i) => i))[method]((a, b) => {
    sum = (sum * 31 + a * 257 + b) % 1000000007;
    count += 1;
    return ranks[a] - ranks[b];
  });
  let isInOrder = true;
  for (let i = 1; i < sorted.length; i += 1) {
    const [a, b] = [sorted[i - 1], sorted[i]];
    if (ranks[a] > ranks[b] || ranks[a] === ranks[b] && a > b) isInOrder = false;
  }
  return `${count} ${sum} ${isInOrder}`;
}
const up = (a, n) => Array.from({ length: n }, (_, i) => a + i);
const down = (a, n) => Array.from({ length: n }, (_, i) => a + n - i);
const made = (seed, n, k) => up(0, n).map(() => (seed = (seed * 1103515245 % 2147483648 + 12345) % 2147483648) % k);
for (const ranks of [
  [3, 1, 2, 5, 4], made(1, 8, 5), made(5, 65, 100), made(8, 70, 2), up(184, 29).concat(down(167, 36)), up(0, 64).concat([5]),
  up(0, 23).concat([0, 1], up(0, 11).fill(0), up(0, 32).map((i) => Math.floor(i / 9) + 1)), up(0, 50).concat(down(40, 33), down(0, 80)),
]) log(calls(ranks), calls(ranks, (values) => new Uint8Array(values)));
for (const ranks of [[2, 1], [1, 2, 3], [3, 2, 1], [2, 3, 1], [3, 1, 2, 5, 4], [7, 6, 5, 4, 3, 2, 1], [3, 1, 2, 5, 4, 9, 7, 8]]) {
  log(calls(ranks), calls(ranks, undefined, 'toSorted'), calls(ranks, (values) => new Uint8Array(values), 'toSorted'));
}
/* v8, test262:
"7 303243518 true" "6 760038629 true"
"14 428660853 true" "14 893702403 true"
"303 567679503 true" "313 397702340 true"
"69 111139981 true" "205 871131150 true"
"128 700670035 true" "222 174561868 true"
"71 565794269 true" "199 974590632 true"
"157 386874698 true" "231 329028874 true"
"396 262595511 true" "711 742385875 true"
"1 257 true" "1 257 true" "1 1 true"
"2 8482 true" "2 8482 true" "2 8030 true"
"3 263426 true" "2 8482 true" "3 248962 true"
"3 263456 true" "4 8167681 true" "3 248962 true"
"7 303243518 true" "8 20968643 true" "6 760038629 true"
"14 427489680 true" "6 857365813 true" "11 592600734 true"
"16 362979603 true" "16 362979603 true" "15 422925248 true"
spidermonkey:
"6 38218974 true" "6 38218974 true"
"12 116701241 true" "12 116701241 true"
"374 873672326 true" "374 873672326 true"
"69 532745067 true" "69 532745067 true"
"207 967236945 true" "207 967236945 true"
"71 622612188 true" "71 622612188 true"
"213 48932221 true" "213 48932221 true"
"661 681197097 true" "661 681197097 true"
"1 1 true" "1 1 true" "1 1 true"
"2 290 true" "2 290 true" "2 290 true"
"3 1282 true" "3 1282 true" "3 1282 true"
"3 8992 true" "3 8992 true" "3 8992 true"
"6 38218974 true" "6 38218974 true" "6 38218974 true"
"21 34879166 true" "21 34879166 true" "21 34879166 true"
"11 525952610 true" "11 525952610 true" "11 525952610 true"
javascriptcore:
"7 303243518 true" "7 303243518 true"
"14 428660853 true" "14 428660853 true"
"317 673642809 true" "354 600521314 true"
"69 111139981 true" "69 111139981 true"
"122 773658226 true" "121 556592324 true"
"73 463424262 true" "72 884872653 true"
"248 961147615 true" "248 827317838 true"
"371 45847119 true" "409 42347548 true"
"1 257 true" "1 257 true" "1 257 true"
"2 8482 true" "2 8482 true" "2 8482 true"
"3 263426 true" "3 263426 true" "3 263426 true"
"3 263456 true" "3 263456 true" "3 263456 true"
"7 303243518 true" "7 303243518 true" "7 303243518 true"
"14 427489680 true" "14 427489680 true" "14 427489680 true"
"16 362979603 true" "16 362979603 true" "16 362979603 true"
*/
