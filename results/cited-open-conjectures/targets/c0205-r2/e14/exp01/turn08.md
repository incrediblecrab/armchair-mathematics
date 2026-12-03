REPORT:

**No counterexample exists in either matched-forest family.** At \(k=3,\ n=12,\ |X|=|Y|=6\), every strongly 3-connected completion with the prescribed heavy forest has at least **8 removable arcs** for \((|F|,|H|)=(4,10)\), and at least **7** for \((5,11)\). Both bounds are sharp.

| \((|F|,|H|)\) | Labeled contracted forests | Forest classes | \(F\) classes | Degree-feasible class pairs | Max critical in \(M\) | Max critical in \(H\) | Max critical of 42 arcs |
|---|---:|---:|---:|---:|---:|---:|---:|
| \((4,10)\) | 17,280 | 41 | 4 | 156 | 2 of 6 | 2 of 10 | 34 |
| \((5,11)\) | 41,472 | 91 | 19 | 1,577 | 4 of 6 | 4 of 11 | 35 |

The search allowed all loopless internal completions, not just cycle-based cores. It required each claimed critical arc to be the **unique** arc from a nonempty shore \(L\) to a nonempty shore \(R\), with two vertices outside \(L\cup R\). All witnesses had to hold in the **same** completion. Even without using fragment disjointness, 119 and 983 class pairs lacked an individual witness for some heavy arc; in the remaining 37 and 594 pairs, respectively, simultaneous witnesses for the six matching arcs were already impossible.

**Sharp examples, not counterexamples.** Number vertices \(0,\ldots,11\); bit \(j\) in row \(i\) denotes \(i\to j\). The table gives every critical heavy arc in each example, with one endpoint-avoiding separator after whose deletion the head is unreachable from the tail when the arc is removed.

| Pair | Out-neighbor masks in vertex order | Critical heavy arcs and separators |
|---|---|---|
| \((4,10)\) | `38,21,67,176,552,1048,15,2369,2242,1412,2584,1824` | \(6\to3:\{0,1\}\); \(9\to2:\{7,8\}\) |
| \((5,11)\) | `42,73,304,131,548,2068,149,90,3585,3108,450,1800` | \(6\to2:\{0,4\}\); \(7\to4:\{0,6\}\); \(8\to0:\{3,10\}\); \(11\to3:\{0,10\}\) |

Both examples have \((d^-,d^+)=(4,3)\) on vertices \(0\)–\(5\) and \((3,4)\) on \(6\)–\(11\). Both passed forward and reverse reachability for all 79 vertex deletions of size at most two, **even after removing \(6\to0\)**. Counting exits directly in \(C=D-M\) gave five singleton records naming only two distinct matching arcs in the first example, and eight naming only four in the second.

This exhausts the two prescribed families. It does not settle the general \(k\ge3\) question or challenge the \(k=2\) theorem.
