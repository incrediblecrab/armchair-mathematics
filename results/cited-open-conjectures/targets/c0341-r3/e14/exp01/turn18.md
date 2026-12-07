REPORT:
**No counterexample.** The \(3\to4\) strengthening works for most profiles, and every eligible profile it misses in the 2,470 residual orbits has an unscaled \((7:3)\)-coloring. This rules out those orbits as a source of a counterexample; it does not settle Conjecture 1.

The census covers all disconnected, bipartite icosahedral unit-edge skeletons of maximum degree at most two at sizes five and six. Profile counts are **fully labeled**.

| Unit edges | Orbits tested (previously residual) | Eligible profiles | Inherit a certified coloring | No eligible strengthening; colored directly |
|---|---:|---:|---:|---:|
| 5 | 863 (845) | 99,637,025,087,610 | 91,861,340,981,292 | 7,775,684,106,318 |
| 6 | 2,583 (1,625) | 36,719,615,029,385 | 33,045,370,560,640 | 3,674,244,468,745 |

**Simultaneous promotions cannot rescue an ineligible single promotion here.** Its odd cycle of length at most seven traverses at least three core edges, so it cannot use a length-six branch. Any further \(3\to4\) change on that cycle therefore shortens a length-three branch to one, preserving a short odd cycle. Thus testing singles detects exactly whether any nonempty eligible strengthening exists. Six-unit profiles were discharged first, using only certified seven-unit destinations; five-to-six transfers were counted afterward. No connected even-cycle stratum was assumed certified.

For the unpromotable profiles, the exhaustive SAT search used 489,376 terminal colorings, reusing each wherever independently recoloring nonadjacent terminals allowed it. The resulting seven independent color classes certify the threshold for **unrestricted** nonnegative rational weights: their weights sum to \(3W\), and each is at most \(A\), so \(3W\le7A\). This is a threshold certificate for every profile, not a claim that every individual \(\chi_f\) was optimized.

The largest of the 6,892 individually optimized profiles had **\(\chi_f=23/10\)**. To rebuild it, sort the normalized edges of `networkx.icosahedral_graph()` lexicographically from index zero, take labels `144331332343422133342322331133`, and replace each edge labeled \(p\) by internally private paths of lengths \(2p\) and \(9-2p\). The graph is planar with verified odd girth nine. Give unit weight to terminals \(\{0,1,2,4,5,6,7,9,10\}\), to the interiors of the length-two paths on edges \(0,5\), and to the interiors of the length-three paths on edges \(17,18,21,24,25,28\); give all other vertices weight zero. Maximizing over all 1,200 admissible terminal masks and then exactly along each path gives \(W=23,\ A=10\). A matching \((69:30)\)-coloring certifies the upper bound. The witness misses by one: **\(3W-7A=-1\)**.
