REPORT:
**No counterexample. Every ring of \(k\ge3\) sectors in the tested families has a valid coloring**, even with independent reflections, hub choices, and face markings. This rules out the proposed cyclic obstruction for these families, not for near-triangulations in general.

The sectors are the quadrilateral with either diagonal, the quadrilateral with a center joined to all four corners, \(H-7\), the icosahedron minus one vertex, and \(L-4\), with \(H,L\) as labeled in the research log. Each spoke follows the rim from the chosen hub. The quadrilateral sectors use one-edge spokes; the icosahedral and \(L-4\) sectors allow either length 1 or 2 on either side, provided lengths match at each join. Any subset of bounded sector faces may be stellated once.

**Cyclic certificate.** Pin the hub to 0. Use three spoke states indexed by \(i=1,2,3\). A short spoke has endpoint color \(i\) and promises neighbor colors \(\{0,i\}\). A long spoke has colors \((i,i-1)\) outward from the hub and promises \(\{0,i-1\}\) at the middle and \(\{i\}\) at the tip. A vertex already seeing three colors fulfills any promise. For **all six transitions \(i\to j\), \(i\ne j\)**, the computation found a sector coloring that satisfies every private vertex, satisfies the incoming spoke using its promise, and establishes the outgoing promise.

For \(H-7\), all 12,854 realizable untouched-vertex sets passed in all eight orientations, covering all \(2^{28}\) markings. For the icosahedral and \(L-4\) sectors, the minimum numbers of proper-core witnesses across transitions and orientations were respectively \((8,2,2,1)\) and \((57,18,9,2)\) for widths \((1,1),(1,2),(2,1),(2,2)\). These witnesses survive any marking by giving each new center its face’s missing color. To close any ring, choose a cyclic word on \(1,2,3\) using all three symbols with consecutive symbols distinct. The transitions satisfy every shared vertex, and the hub sees all three colors directly.

Full multiplicity counts, **without requiring properness**, gave:

| Unmarked ring | 5 sectors | 7 sectors |
|---|---:|---:|
| Quadrilateral, hub-to-opposite diagonal | 3,600 | 63,504 |
| Icosahedral deletion, two-edge spokes | 16135039926336762780984 | 7082024148022243241200032277704 |
| \(L-4\), hub 3, two-edge spokes | 11788910653365278256256658548927829040 | 4563611243360896631020130443405153786680050794425888 |

Reflections mattered but did not obstruct closure: with the log’s 21-face marking of \(H-7\), each fixed hub gave **4 distinct positive counts** among the 8 five-sector reflection words up to rotation, and **10 distinct positive counts** among the 20 seven-sector words.
