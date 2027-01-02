# Logarithms whose base is below 1

- **Standard**: CSS Values and Units Module Level 4, Working Draft of Mar 12 2024, §10.5.1.
- **The problem**: “In log(A, B), … If A is 0⁺ or 0⁻, the result is −∞. … If A is +∞, the result is +∞.” That is so for a base above 1. To a base between 0 and 1 the logarithm falls: as A goes to 0 it goes to +∞, and “returns the logarithm base B of the value A” says so.
- **A program**: `z-index: log(0, .5)` is 2147483647 and `z-index: log(infinity, .5)` is −2147483648 in Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 2413, asked on Jan 2 2027.
- **Here**: as in the browsers.
- **Profiles**: all.
- **Reported upstream**: not searched yet.
