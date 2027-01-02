# A zero that is subtracted

- **Standard**: CSS Values and Units Module Level 4, Working Draft of Mar 12 2024, §10.10.1, simplify a calculation tree, step 6.1, against §10.9.1.
- **The problem**: “If _root_'s child is a numeric value, return an equivalent numeric value, but with the value negated (0 - value)”. With IEEE 754, which §10.9.1 asks for, `0 - 0` is 0⁺. So `-1 * 0 - 0`, which becomes the sum of 0⁻ and the negated 0⁺, is 0⁺, and §10.9.1 says: “0⁻ + 0⁻ or 0⁻ - 0⁺ produces 0⁻.”
- **A program**: `z-index: calc(1 / (-1 * 0 - 0))` is −2147483648 in Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 2413, asked on Jan 2 2027, and 2147483647 by the steps.
- **What should be there**: “with the value negated (-1 * value)”.
- **Here**: as in the browsers, by the correction `the-sign-of-a-zero-that-is-subtracted`, also for the sums of `sums-that-are-subtracted`.
- **Profiles**: all.
- **Reported upstream**: not searched yet.
