# A font size that changes with `monospace`

- **Standard**: CSS Cascading and Inheritance Level 5, Candidate Recommendation Snapshot of Jan 13 2022, §7.2, and CSS Fonts Module Level 4, Working Draft of Dec 3 2026, §2.5 and §2.5.1.
- **Place**: “The inherited value of a property on an element is the computed value of the property on the element's parent element.”
- **Not what anybody does**: `<body><pre>` has 16 pixels in `body` and 13 in `pre`, 12 in Firefox, though no rule gives `pre` a size. “The user agent may fine-tune these values for different fonts” lets a keyword have another size for `monospace`; it says nothing of a size that is inherited.
- **Here**: a computed size knows the keyword that gave it, and whether a length did, in `spec-data/css-fonts-4/20261203/computed.notation` (`AFontSize`, `TheInheritedFontSize`, `TheChangeOfTheFontSizeFor`). Where only one of an element and its parent has the generic `monospace` alone for its family, the size is that of the keyword for the element's own family, or changes by 13/16 or 16/13; with a length it stays.
- **Profiles**: all, with the sizes of Chromium and WebKit.
- **Reported upstream**: not searched yet.
