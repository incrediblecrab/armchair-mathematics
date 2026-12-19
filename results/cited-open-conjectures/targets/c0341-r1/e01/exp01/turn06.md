REPORT:

**Neither host gives a uniform-weight counterexample, even without rotation symmetry.** In any \((a:b)\)-coloring, each color occurs on at most \(\alpha(G)\) vertices, so \(nb\le a\alpha(G)\). The best lower bounds \(n/\alpha(G)\) obtainable from these hosts are exactly \(26/11\) and \(19/8\), both below \(5/2\).

| Rim size \(m\) | Vertices | Minimum \(\alpha\), threefold symmetry | Minimum \(\alpha\), unrestricted | Unrestricted attaining edge mask |
|---:|---:|---:|---:|---|
| 6 | 26 | 12 | 11 | `0x99068375d543a9aa63` |
| 9 | 38 | 17 | 16 | `0xc52b58839535870ad16b97a7763` |

**Exact checks.** The unrestricted search forbade every triangle and pentagon and encoded independent sets by a dynamic program over consecutive rim sectors. Using the necessary edge-count bounds from the supplied transversal argument, including heptagon support at equality for \(m=6\), SAT returned **UNSAT** for \(\alpha\le10\) and \(\alpha\le15\), respectively. The two masks attain the next integer in each case: vertex SAT found an independent set of the stated size and ruled out one larger. Parity-double-cover BFS gave odd girth exactly seven for both.

To rebuild either mask, label rim vertices \(i=0,\ldots,m-1\) and the upper and lower poles \(4m,4m+1\). Label their spoke midpoints \(m+i,2m+i\), respectively, and the midpoint of rim edge \(i,(i+1)\bmod m\) by \(3m+i\). Bisect all original edges and join the three midpoints of each original face. Sort the host edges lexicographically as \((\min(u,v),\max(u,v))\); retain edge \(j\) exactly when bit \(j\) is set, starting at bit zero.

Breaking symmetry lowers the minimum independence number by one on each host, but a counterexample needs it lower by one **more**. This rules out the proposed uniform-weight obstruction, not a nonuniform-weight obstruction or a counterexample on another host.
