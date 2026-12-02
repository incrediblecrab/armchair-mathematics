REPORT:

**No counterexample.** Every raw/L/R edge labeling of both cores admits a coloring with \(D=2\), and hence also \(D=-2\) by color reversal. Only three labeled cases miss \(D=0\).

| Core | Labelings tested | Attain both \(D=0\) and \(D=2\) | Attain \(D=2\) only among those two | Attain neither |
|---|---:|---:|---:|---:|
| Petersen | 14,348,907 | 14,348,906 | 1 | 0 |
| 22-vertex three-L hub | 5,559,060,566,555,523 | 5,559,060,566,555,521 | 2 | 0 |

The cases missing zero are the undecorated Petersen graph, the undecorated hub, and the hub with **exactly its three hub-incident edges L-decorated** and all other edges raw. Every labeling using even one R decoration attains all three targets.

The computation enforced at most one same-color neighbor per vertex. Direct enumeration at a black parent gave exactly two L-cap colorings, both with opposite port and weight \(-1\); R had four with opposite port and weight \(+1\), and four with same port and weight \(-1\). Using those exact profiles, the Petersen search covered all \(3^{15}\) labelings. For the hub, all \(3^{11}\) single-arm labelings reduced to 47 distinct weight profiles recording whether the hub’s same-color slot was available. Combining three arms while permitting at most one to use that slot covered all \(3^{33}\) labelings.

The proposed counterexample mechanism is **ruled out on both cores**. This supports, but does not prove, Conjecture 1.2.
