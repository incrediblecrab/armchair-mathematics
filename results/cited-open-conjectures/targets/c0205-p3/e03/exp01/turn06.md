REPORT:

**No counterexample exists in the specified \(k=3,\ n=14\) involution family.** Without a diagonal, at most **2 of 6** heavy-arc orbits can be critical simultaneously; with one diagonal, at most **3 of 7** can be. Both bounds are attained. Thus every strongly 3-connected completion has at least four removable heavy-arc orbits and fails minimality.

The exact maxima below cover all 11 trees and all seven possible diagonal positions per tree, counting positions equivalent under a tree automorphism only once.

| Heavy support | No strongly 3-connected completion | Maximum 1 critical orbit | Maximum 2 | Maximum 3 |
|---|---:|---:|---:|---:|
| Tree, no diagonal | 1 | 1 | 9 | 0 |
| Tree, one diagonal | 1 | 1 | 21 | 25 |

The search tested simultaneous blockers in **one intact graph**. In the symmetric matrix with the matching entries added, a blocker for \(i\to t(j)\) is exactly a rectangle \(P\times Q\) whose sole 1 is \((i,j)\) and for which \(|P|+|Q|\ge12\). The matching forces \(P\) and \(t(Q)\) to be disjoint, so deleting the at most two vertices outside them leaves the chosen arc as the only crossing. Intact connectivity was checked by forward and reverse reachability for all 106 deletion sets.

**Rebuildable sharp near-miss.** Number vertices \(0,\ldots,13\), take \(t(i)=i+7\bmod 14\), and let bit \(j\) of row mask \(i\) denote \(i\to j\). The masks are `[2496,660,1298,609,4230,10312,4137,9248,2576,2308,12296,770,9217,5248]`. Vertices \(0\)–\(6\) have \((d^-,d^+)=(3,4)\); vertices \(7\)–\(13\) have \((4,3)\). Exactly **42 of 49 arcs** are critical. The seven removable arcs are \(0\to7,\ 0\to11,\ 1\to9,\ 2\to8,\ 4\to7,\ 5\to13,\ 6\to12\). The intact graph and **each** of these seven single-arc deletions passed all \(1+14+91\) vertex-deletion checks.

This rules out the proposed tree-support construction, not a counterexample to the higher-\(k\) analogue in general.
