REPORT:

No counterexample exists in the oriented-perfect-matching construction at \(k=3\) on 12 or 14 vertices. Even when **every added arc was critical**, at least **8 core arcs** were dispensable at order 12 and **9** at order 14.

| \(n\) | Cubic cores | Cores with an eligible matching | Eligible matchings | Orientations tested | Strongly 3-connected | Strongly 3-connected and every added arc critical | Minimum dispensable core arcs among these |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 12 | 85 | 17 | 11,912 | 381,184 | 127,048 | 2,104 | 8 |
| 14 | 509 | 49 | 471,522 | 30,177,408 | 7,565,648 | 68,976 | 9 |

The search used one representative per core isomorphism class and counted orientations up to global reversal, without quotienting by core automorphisms. The matching filter was exhaustive: if no deletion of at most two vertices separates the endpoints in the core, the bidirected core always supplies a bypass. For every allowed deletion, I tested both directions across every cut formed by unions of surviving core components. For a core arc, I tested whether it was the sole crossing in its direction after a deletion that made its underlying edge a bridge.

Each minimum was attained four times. One 12-vertex minimizer has out-neighbor bitmasks, in vertex order \(0,\ldots,11\) with bit \(j\) denoting head \(j\):
`[1164,2060,11,519,354,208,2224,608,1556,2432,2337,1538]`.
Direct reachability passed all 79 allowed vertex deletions. Its six added arcs were critical, but \(0\to2\), for example, was not: after removing it, the paths \(0\to3\to2\), \(0\to10\to11\to1\to2\), and \(0\to7\to9\to8\to2\) are internally vertex-disjoint.

This rules out the hypothesis at both tested orders, not the construction at larger orders or the general \(k=3\) analogue.
