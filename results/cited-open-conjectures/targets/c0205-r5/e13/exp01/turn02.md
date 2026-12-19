REPORT:
**The proposed family contains no counterexample.** Of 63,590,400 strongly 3-connected completions, none had more than **one of the five heavy arc orbits** critical. Minimality requires all five.

The enumeration covered all 81 labeled heavy trees and 72 signed forward matchings per tree: 5,832 patterns, or 167 up to relabeling. For each degree-compatible completion, the test counted heavy orbits whose representative was the sole arc from a nonempty shore \(P\) to a nonempty shore \(Q\) after deleting two vertices. In a strongly 3-connected digraph, this is equivalent to criticality.

| Completions | 0 private orbits | 1 | 2 | 3–5 |
|---|---:|---:|---:|---:|
| All 87,120,000 | 86,329,152 | 788,256 | 2,592 | 0 |
| Strongly 3-connected | 63,492,480 | 97,920 | 0 | 0 |

A completion attaining the exact maximum of **34 critical arcs out of 42** has zero-based row masks `(100, 152, 289, 530, 38, 25, 1285, 2570, 1105, 2210, 2372, 1672)`, with bit \(j\) in row \(i\) denoting \(i\to j\). It passed all 79 vertex-deletion tests and has six vertices of \((d^-,d^+)=(4,3)\) and six of \((3,4)\). Its one critical heavy orbit is represented by \(8\to4\): after deleting vertices \(\{5,10\}\) and that arc, the set reachable from 8 is exactly \(\{0,2,6,8\}\). The other four heavy representatives, \(6\to0,\ 6\to2,\ 8\to0,\ 10\to2\), are dispensable, as are their mates under \(i\mapsto i\mathbin{\mathrm{xor}}1\).

This excludes the specified involutive family, not a counterexample to the general \(k\ge3\) conjecture.
