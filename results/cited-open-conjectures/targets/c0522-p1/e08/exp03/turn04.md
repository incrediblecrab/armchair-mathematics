REPORT:

**None of the four disjointness graphs is a counterexample.** The graph from \(K_{3,8}\) is not 6-extendable. The other three are \(k\)-extendable, but deleting **any** edge preserves \(k\)-extendability. This rules out the tested hypothesis, not counterexamples elsewhere.

| Root | \(k\) | \(\delta(G)\) | Residual orbits tested | Orbits failing closure | Minimum matchings avoiding a specified pair |
|---|---:|---:|---:|---:|---:|
| \(K_{3,8}\) | 6 | 14 | 158 | 13 | — |
| \(K_{4,6}\) | 6 | 15 | 452 | 0 | 144 |
| \(K_{5,6}\) | 8 | 20 | 3,461 | 0 | 1,944 |
| \(K_9\) | 9 | 21 | 34,040 | 0 | 30,196 |

For each residual root-edge set \(F\) of size \(\nu-2k\), I counted perfect matchings \(p(F)\) by fixing one root edge and recursively pairing it with each disjoint edge in \(F\). A closure failure means \(p(E(R)\setminus F)>0\) but \(p(F)=0\). For exterior-matchable \(F\), the last column minimizes \(p(F)-p(F\setminus\{a,b\})\) over pairs \(ab\) used by at least one perfect matching of \(F\). A positive minimum means no pair is forced. Thus every \(k\)-matching surviving a deletion still extends; in all three passing graphs, the minimum degree after deletion is at least \(\nu/2\), ensuring connectivity and existence of a \(k\)-matching.

**Reproducible certificates.** For rectangles, each tuple lists column masks of \(F\), with bit \(i\) denoting zero-based row \(i\). For \(K_{3,8}\), \(F=(0,1,1,1,1,3,7,7)\) has **0** perfect matchings and its exterior has **256**: seven residual cells lie in row 0, but six disjoint pairs cover at most six of them. The 13 failing orbits represent 77,616 labeled residuals.

For \(K_{4,6}\) and \(K_{5,6}\), minima are attained at \(F=(1,1,1,1,15,15)\) and \(F=(1,1,1,1,31,31)\), respectively, both with \(a=(0,4)\), \(b=(1,5)\). The counts \((p(F),p(F\setminus\{a,b\}),p(E(R)\setminus F))\) are \((216,72,348)\) and \((2592,648,41409)\). For \(K_9\), index root edge \(\{i,j\}\), \(0\le i<j\le8\), by \(j(j-1)/2+i\). The residual bitmask `0x30618fff` with pair indices \(0,5\) gives \((45294,15098,69354)\), hence exactly **30,196** matchings avoiding that pair.
