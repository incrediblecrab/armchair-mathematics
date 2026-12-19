REPORT:

**No counterexample was found.** With every chosen rank required to survive the shadow deletions, the exact maximum was \(\binom nd-d\) for two opposite-order colex prefixes and \(\binom nd-n\) for three cyclic colex prefixes, in every completed search:

| \(d\) | \(n\), two ranks | \(n\), three ranks |
|---|---|---|
| 4 | 10, 11, 12, 13, 14, 16, 20, 24, 28 | 10, 11, 12, 13, 14 |
| 5 | 12, 13, 14, 28 | 12, 13, 14 |
| 6 | 14, 20, 24 | 14 |
| 7 | 16 | — |
| 8 | 18 | — |
| 9 | 20 | — |

The three-rank search allowed independent cutoffs, including cuts inside block orbits. The orders began at \(1,u+1,v+1\) and wrapped cyclically, with \(2\le u\), \(u+2\le v<n\). At \((10,4)\) and \((11,4)\), respectively, **3,566,289** and **1,285,209,383** cutoff tuples had three surviving ranks and exceeded the size bound. Every one shattered a five-set. The \((15,6)\) three-rank run was incomplete; its best verified size was \(4990\), against \(5005\).

**Two-rank optimizer and trace certificate.** Take \(U=[d+1]\) as the sole upper member and retain every \(d\)-set not contained in \(U\). The raw prefix lengths are \(1,\binom nd\); deleting \(d+1\) lower members gives excess \(-d\). Every \((d+1)\)-probe \(S\ne U\) misses its full trace. On \(S=U\), the trace \(U\setminus\{1\}\) is missing.

**Three-rank optimizer and trace certificate.** Put \(j=n-d\), \(U=[j+1]\), and \(L=\{1,2\}\cup\{d+4,\ldots,n\}\). Use ranks \((j+1,j,j-1)\), cyclic starts \((1,3,d+4)\), and raw prefix lengths \((1,\binom nd-d-1,1)\). The survivors are \(U,L\) and exactly the \(j\)-sets neither contained in \(U\) nor containing \(L\). The two middle-rank deletions are disjoint, of sizes \(j+1\) and \(d+1\), giving excess \(-n\). At \((10,4)\) the surviving rank counts are \((1,198,1)\).

For every \((d+1)\)-probe \(S\ne[n]\setminus L\), the **empty trace** is missing: only \(L\) is small enough to be disjoint from \(S\). On the exceptional probe \(S=[n]\setminus L\), **every singleton trace** is missing: its only possible middle-rank witness would be \(L\) plus that singleton, which was deleted.

Independent middle truncation therefore did not close the gap; the best three-rank deficit was larger than the two-rank deficit throughout the completed overlap. That rules out this construction in the listed cases, not a counterexample to the conjecture elsewhere.
