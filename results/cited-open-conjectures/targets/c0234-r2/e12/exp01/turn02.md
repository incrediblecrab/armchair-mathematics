REPORT:

**The insertion hypothesis succeeds.** Over \(\mathbb F_4\), the words \(B=\texttt{231231}\) and \(A=\texttt{21131}\) give an explicit 82-cycle in both \(D(77,4)\) and \(D(78,4)\). The paper’s lower bound is 82 in both cases, so both girths are **exactly 82**. This supports Conjecture 1; it is not a counterexample.

**Reproducible certificate.** Encode \(2=\omega\), \(3=\omega^2=\omega+1\), where \(\omega^2+\omega+1=0\). Let \(c=BA^7\), with powers denoting word repetition. Multiplying the transfer matrices \(T(c_i)\) in word order gives traces \(z^6,z^5,z^{11},z^{41}\) for \(B,A,BA,BA^7\), respectively, with every lower coefficient zero.

To rebuild the circuit, set \(w_1=1\) and \(w_{i+1}=(c_iw_i)^{-1}\) for \(1\le i<41\). Start at the zero edge and alternately add increments to the left and right colors, left first. Use \(w_1,\ldots,w_{41}\), then a second copy with odd-indexed entries multiplied by \(2\) and even-indexed entries by \(3\); here \((c_{41}w_{41}w_1)^{-1}=2\). At each step keep the opposite endpoint fixed and recover the changed endpoint from (1), imposing \(l_1=l_2\) and \(r_1=0\). At each dimension the walk returned to the zero edge with **41 distinct vertices per side and 82 distinct edges**. The number of nonzero adjacency residuals was **0 of 6,232** at \(k=77\) and **0 of 6,314** at \(k=78\).

The exhaustive search found **70 successful ordered pairs out of 208,500**. Only \(B\)’s last weight was fixed to 1; all scalings of \(A\) were retained. All 70 hits passed the direct circuit checks at both dimensions.

| \((r,b)\) | Pairs tested | Hits | Example \(B\) | Example \(A\) |
|---|---:|---:|---|---|
| \((6,5)\) | 180 | 8 | `231231` | `21131` |
| \((11,2)\) | 462 | 0 | — | — |
| \((13,4)\) | 4,290 | 0 | — | — |
| \((8,11)\) | 13,398 | 28 | `11111111` | `11111121223` |
| \((5,12)\) | 4,380 | 16 | `12131` | `121221212112` |
| \((11,10)\) | 23,100 | 18 | `12132132131` | `1213112131` |
| \((17,8)\) | 162,690 | 0 | — | — |

The first pair also certifies an infinite family: the Cayley–Hamilton recurrence gives \(\operatorname{tr}(BA^{2^s-1})=z^{\,5\cdot2^s+1}\) for every \(s\ge0\). Thus half-lengths \(6,11,21,41,81,\ldots\) follow from the same two words. The three misses exclude only their specified insertion families.
