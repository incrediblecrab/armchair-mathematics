REPORT:
**The exchange ledger and its closure exclude all 14 listed rows. The requested totals are off: there are 120 positive distance tests, not 133, and 12 large-distance contradictions, not 13.** The ledger rejects 92 distances, leaving 16 small and 12 large. The counts by \(k=5,6,7\) are respectively \(21,65,34\) tests: each listed row contributes exactly \(m-k\), since \(1\le p\le m-k\). No counterexample emerged. This supports equality on these rows under the stated reductions, not a proof of the whole conjecture.

In the table, \(r\) is the largest surviving small distance. Each `p:gap` gives a surviving large distance and its strict closure margin \((p-T)(T+1)-Z(D_0)\). The last column is the contradiction margin once all distances are at most \(r\).

| \(k\) | \(m\) | \(d\) | \(r\) | Large `p:gap` | All-close margin |
|---:|---:|---:|---:|:---|---:|
| 5 | 11 | 7 | 1 | — | 14 |
| 5 | 12 | 8 | 2 | 6:5, 7:6 | 9 |
| 5 | 13 | 8 | 1 | 8:10 | 26 |
| 6 | 13 | 8 | 0 | — | 28 |
| 6 | 14 | 9 | 1 | — | 24 |
| 6 | 15 | 9 | 0 | 9:13 | 45 |
| 6 | 15 | 10 | 2 | 9:13 | 18 |
| 6 | 16 | 11 | 3 | 8:6, 9:8, 10:8 | 10 |
| 6 | 17 | 10 | 0 | 10:17, 11:13 | 66 |
| 6 | 17 | 11 | 2 | 10:16, 11:13 | 33 |
| 7 | 14 | 9 | 0 | — | 28 |
| 7 | 15 | 10 | 1 | — | 24 |
| 7 | 16 | 11 | 2 | — | 18 |
| 7 | 17 | 11 | 1 | — | 40 |

**Why the ledger applies to arbitrary repairs.** Put \(o=m-k\), \(L=\binom{k-1}{2}\), \(W=A\cap B\), \(S=V\setminus(A\cup B)\). Orient the repairs so their absent \(F\)-chord counts satisfy \(a\le b\). Each copy contains its repaired edge and otherwise only \(F\)-edges in chord slots. Partitioning the edges of the *same* \(F\) gives the exact identity
\[
Z(D):=(o-p)d+p^2+2(L+1)-D=g+z+a+b+e_F(S),
\]
where \(g\ge0\) is \((o-p)d\) minus the number of edges incident with \(W\).

Let \(I\) be the \(i\) path vertices of the first copy in \(B\setminus A\). Its other \(k-i\) positions lie in \(S\). Their chord slots are absent or counted in \(e_F(S)\), giving \(Z(D)\ge Q(\max(k-p,0))\). Now let \(u,v,h\) count present chords with respectively zero, one and two ends in \(I\). Then \(e_F(S)\ge u\) and \(v+2h\le i(d-p)+z\), since at least \(ip-z\) degree incidences go to \(A\setminus B\). Thus
\[
Z(D)+i(d-p)\ge a+b+u+v+2h=L+b+h\ge L+Q(i).
\]
The last step holds because the absent internal slots number at most \(a\le b\). This proves the second ledger inequality without aligning the two path orders. Exact enumeration of position subsets and chord patterns also recovered both \(Q\)-bounds for all three \(k\). The table uses \(D_0=\binom{m-1}{2}+m-\operatorname{sat}(m,P_k)\); substituting \(D_0\le D\) only weakens the tests.

**Why one third repair suffices.** In every large case, \(p>T\) and \(z\le Z(D_0)<(p-T)(T+1)\). Neither bank can have \(T+1\) vertices of cross-degree at most \(T\): those vertices alone would account for at least \((p-T)(T+1)\) omissions. A vertex of cross-degree \(>T\) therefore has a neighbor of cross-degree \(>T\). Repair **that edge** and fix one copy with outsider set \(C\). Each endpoint has at most \(k-1\) original \(F\)-neighbors inside this copy, so \(C\) meets **each** opposite bank in at least \(T+1-(k-1)=o-P+1\) vertices. Both distances to this same \(C\) are below \(P\), hence at most \(r\). The triangle inequality gives \(p\le2r<P\), a contradiction in all 12 cases.

Finally, with \(u_0=d-k+1-r\) and \(\lambda_0=od+L+1-D_0\), the last column is \(o(u_0+1)-2\lambda_0\). To see why it must be nonpositive, fix a repair bank \(B\) and, for each \(x\in B\), repair an incident edge, preferring an internal one. This uses the isolate-free reduction. The repaired copy has at most \(k-1\) neighbors of \(x\) inside and at most \(r\) outsiders outside \(B\). If the repaired edge is internal, its other endpoint is already inside the copy. Summing gives \(ou_0+j\le U+2e_F(B)\), where \(j\) counts internally nonisolated vertices and \(U=\sum_{x\in B}(d-\deg_F x)\ge(o-j)u_0\). Counting edges incident with \(B\) gives \(U+e_F(B)\le\lambda_0\). Together these imply \(o(u_0+1)\le2\lambda_0\), since \(u_0\ge2\) throughout. Every row violates this bound; the smallest margin is **9**, at \((5,12,8)\).
