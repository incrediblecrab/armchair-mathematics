REPORT:

**No counterexample exists in the tested annulus family.** The exact computation certified both one and two layers, every circumference \(n\ge3\), and both a bare hub and a hub with a guard in every cap triangle. Each cell may independently use either ordinary diagonal or either orientation of a guarded two-pole lock, with any path length at least two.

The five-sector belts show why equal-colored poles matter. Of the \(4^{10}=1{,}048{,}576\) two-layer lock-only words, **988,466** had no guarded-cap coloring when every pole pair was required to differ. Removing that restriction left **zero** rejected words. With the hub color fixed, even the least permissive word admitted **3,222** assignments to the three rims. Allowing ordinary cells as well, all \(6^{10}=60{,}466{,}176\) words admitted a rim assignment valid for both caps.

**Why the certificate covers every circumference:** For \(3\le n\le7\), an exact cyclic search covered every word. For each strip length from 8 through 15, a finite-state computation certified every word with the same radial-line colors at both ends. It checked ordinary vertices using colors in their open neighborhoods, ensured each strip supplied the neighbor colors assumed by the next, and required all three non-hub colors on the inner rim. Such strips concatenate, and every \(n\ge8\) is a sum of lengths from 8 through 15. Lock lengths reduce exactly to parity: distinct poles leave two alternating path colors; equal poles leave three colors, allowing either endpoint relation at every length at least two.

This rules out the proposed counterexample mechanism, not a counterexample to Conjecture 1.4 elsewhere.
