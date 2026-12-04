REPORT:

No counterexample. Across 56,243 vertex-deletion orbit tests, the largest exact minimum port-majority probability was \(3/16\), attained only by the cube. This is \(5/16\) below the required strict threshold of \(1/2\). Moreover, every tested double admits a \(3/8\)-marginal law, so the construction is ruled out for this census.

| Parent family | Graphs | Deletion orbits | Minimum \(1/16\) | Minimum \(1/8\) | Minimum \(3/16\) |
|---|---:|---:|---:|---:|---:|
| Cubic parents, including the tight rings | 23 | 88 | 16 | 71 | 1 |
| One facial tripod from \(L=8,12,16\) | 24 | 486 | 394 | 92 | 0 |
| Two facial tripods from \(L=8,12,16\) | 1,674 | 55,669 | 43,466 | 12,203 | 0 |

At depth two, the minimum was \(1/8\) exactly when the deleted vertex lay on a 4-cycle, and \(1/16\) otherwise. The lower bounds have short certificates. If \(X\) counts selected ports and \(M=\mathbf1[X\ge2]\), then \(9/8\le\mathbb EX\le1+2\mathbb EM\). On a 4-cycle, two ports \(a,b\) have a surviving common neighbor \(z\); at most \(1+M\) of \(a,b,z\) can be selected, giving \(\mathbb EM\ge1/8\). Exact independent-set distributions attained the applicable bounds.

For the extremal cube, label vertices \(0,\ldots,7\) by binary strings, join pairs differing in one bit, and delete \(0\). Sample vertex masks \(24,36,66,104,130,132,144,150\) with respective multiplicities \(2,2,2,4,1,1,1,3\) out of 16. Each surviving vertex occurs six times; only mask \(150\) selects a majority. Conversely, weight ports \(1,2,4\) by two and the other vertices by one. Every independent set satisfies \(w(I)\le3+4M\), while the marginals require \(\mathbb Ew(I)\ge30/8\). Thus \(3/16\) is exact.

The positive result for the doubles does not rely on treating the majority test as sufficient. Every parent had eight independent sets covering each vertex exactly three times. The three rows containing the deleted vertex miss every port. Among the other five rows, some pair has disjoint port selections: each port forbids only \(\binom32=3\) of the ten pairs, so three ports forbid at most nine. Swap that disjoint pair and match the remaining three rows to the three port-empty rows. This permutation couples the two copies without a matched-port conflict and preserves every \(3/8\) marginal. Hence \(\chi_f\le8/3\) for every tested double; the general conjecture remains unresolved by this experiment.
