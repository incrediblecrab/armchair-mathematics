REPORT:

**No counterexample exists in the specified \((k,n)=(3,16)\) circular-interval family.** Of 251 labelled designs admitting a matching that avoids \((3,3)\) vertices, every one had at least **17 removable heavy arcs**. That lower bound is attained. This rules out the hypothesis, not the general \(k=3\) analogue.

| Cumulative filter | Labelled designs | Up to swaps of equal-start copies |
|---|---:|---:|
| All designs | 1,171,170 | 630,630 |
| Eight columns each of degrees 4 and 5 | 15,377 | 6,816 |
| Strong 3-connectivity by interval expansion | 4,286 | 1,883 |
| Perfect matching using only degree-4–degree-5 edges | 251 | 91 |
| Every heavy arc critical | 0 | 0 |

Exactly **28, 64, 92, 50, 15, 2** labelled designs had **17, 18, 19, 20, 21, 22** removable heavy arcs, respectively. These counts do not depend on which allowed matching is chosen: every heavy edge is unmatched, and after its deletion the same row-expansion test decides strong 3-connectivity for every such matching.

**Certificate attaining 17.** On vertices \(0,\ldots,15\), the successor masks (bit \(j\) denotes an arc to \(j\)) are `[32782, 32780, 105, 97, 97, 464, 400, 1808, 1168, 11520, 14848, 29184, 26624, 20482, 36866, 16398]`. Eight vertices have \((d^+,d^-)=(3,4)\), and eight have \((4,3)\). Direct reachability passed all 137 vertex-deletion sets of size at most two. Of 19 heavy arcs, only \(9\to8\) and \(15\to14\) were critical, with separators \(\{1,14\}\) and \(\{2,3\}\), respectively, after deleting the arc. One failure of minimality is visible directly: after deleting \(0\to3\), the three paths \(0\to1\to3\), \(0\to2\to3\), and \(0\to15\to3\) bypass it through distinct internal vertices.
