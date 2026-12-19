REPORT:
**No counterexample identified.** For \(k=3\), the common two-vertex blocker hypothesis is ruled out for all four requested \((n,w)\) pairs. Every joint-free, strongly 3-connected digraph in these templates has a removable heavy arc **off** the prescribed path.

| \(n\) | \(w\) | Joint-free SAT models passing every intact deletion in the first search | Fewest removable heavy arcs observed after reduction |
|---:|---:|---:|---:|
| 16 | 3 | 467 | 14 |
| 16 | 4 | 2,320 | 12 |
| 18 | 3 | 554 | 16 |
| 18 | 4 | 2,815 | 14 |

The last column gives observed minima, not proven optima. The **exclusion** comes from a separate exhaustive cut computation. For \(w=4\), I enumerated all ordered partitions \(L,S,R\) with \(|S|=2\), nonempty shores, and no forced arc from \(L\) to \(R\). Strong 3-connectivity requires selecting an arc across every such cut. An optional heavy arc is critical exactly when it is the sole selected crossing of one. It suffices to retain inclusion-minimal crossing sets: if \(e\) alone hits a set, every smaller crossing set contained in it must also be hit, necessarily by \(e\).

At \(n=16\), the 18,785 partitions reduced to 687 inclusion-minimal crossing sets; at \(n=18\), 35,637 reduced to 813. Requiring all cuts hit, every selected heavy arc critical, and no \((3,3)\) vertex was **UNSAT at both orders**. This also excludes \(w=3\), since every span-three candidate is allowed at span four.

The bidirected wheel controls passed all 137 and 172 intact deletion checks, respectively, and all 60 and 68 arcs had sole-crossing certificates. They retained 15 and 17 joints. Thus the shared blocker does certify the path as intended; it is the simultaneous criticality of the remaining arcs that fails without a joint. This does not settle the unrestricted \(k\ge3\) question.
