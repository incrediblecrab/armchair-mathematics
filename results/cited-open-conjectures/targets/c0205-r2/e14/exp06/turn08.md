REPORT:

**No counterexample exists in the tested two-separator family.** At \(k=4,n=14\), releasing converse symmetry, the heavy-forest placement, and both cut shores still did not produce a minimally strongly 4-connected digraph. This rules out the hypothesis, not the higher-\(k\) analogue in general.

With the **original shores**, the exact simultaneous maxima were:

| \(|F|\) | Heavy arcs | Maximum critical heavy arcs | Minimum removable arcs |
|---:|---:|---:|---:|
| 4 | 11 | 2 | 9 |
| 5 | 12 | 3 | 9 |
| 6 | 13 | 4 | 9 |

The maximum at \(|F|=4\) was two both for the prescribed diagonal placement and for unrestricted placement.

With **variable shores** and the two separators retained, there were 4,900 shore types up to ordinary-label permutations, or 2,485 after reversal and \(X/Y\) exchange. Exactly 32 admitted a strongly 4-connected completion with a heavy forest. None admitted private cuts for **all** heavy arcs on the same digraph: for each present \(u\to v\), the joint test required a partition \(L,S,R\) with \(u\in L\), \(v\in R\), \(|S|\le3\), and \(A(L,R)=\{u\to v\}\). The broader maximum was not determined: it lies between 4 and 11, with at most 4 in 30 of the 32 feasible shore types.

**Rebuildable near-miss.** Number \(x_i=i,\ y_i=7+i\). The following outgoing row masks, with bit \(j\) denoting an arc to \(j\), attain four critical heavy arcs at \(|F|=6\):

`[2086,1061,216,338,586,8280,30,4387,11393,397,14852,13856,465,7712]`

All 470 vertex deletions passed strong connectivity. The degree pairs \((d^+,d^-)\) are \((4,5)\) on \(X\) and \((5,4)\) on \(Y\). Exactly 54 of 63 arcs were critical. The four critical heavy arcs and their deletion witnesses were \(7\to5:\{0,1,8\}\), \(9\to0:\{1,7,8\}\), \(9\to3:\{2,5,12\}\), and \(10\to2:\{5,9,12\}\). In contrast, after removing \(7\to0\), four internally disjoint alternatives remain: \(7\to1\to0\), \(7\to8\to0\), \(7\to12\to0\), and \(7\to5\to4\to9\to0\). No three-vertex deletion can destroy them all.
