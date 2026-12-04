REPORT: All 120 previously open branches are **exactly excluded**. On the freely extended Fano dual at \(a=8\), \(h=6\), with marked heights \((3,3,3)\) or \((3,3,4)\), every integral nef class with \(Q<0\) has \(V=0\). No counterexample was found.

The search regenerated a covering set of marked-triple and maximum-hyperplane orbit branches, enforcing anchor-line lower bounds \(1\) and \(2\), respectively. No timeout or unfinished branch was counted as an exclusion.

| Marked heights | Regenerated branches | Excluded by packing and curve cuts | Remaining branches proved \(Q\ge0\) |
|---|---:|---:|---:|
| \((3,3,3)\) | 576 | 471 | 105 |
| \((3,3,4)\) | 1,620 | 1,479 | 141 |

The curve cuts came from rank-two pencil divisors \(U_\ell\) with heights \(z(F)=\mathbf1_{\ell\subseteq F}\). For each triple of distinct pencils, put \(Z=U_1+U_2+U_3\). Exact Chow multiplication gave 3,220 nonzero products \(C=U_1U_2U_3\), with \(Z^3=6C\) and \(Z\cdot C=0\). The necessary big-nef inequalities \(D\cdot C\ge1\) gave **952 distinct cuts**. After these cuts, integer branching excluded \(Q<0\) in every remaining box. An independent LLPP reconstruction matched all **132,371** nonzero threshold coefficients of the searched Euler polynomial, with no mismatches.

The bound is sharp. Take anchor \(A=124\), marked flats \(123,145,246\), and heights \(z(F)=3\max(0,|F\cap A|-1)+2\mathbf1_{F=E}\). All **1,326** strict intervals passed exact mass checks; Chow multiplication gave \(V=424\), and LLPP gave \(Q=0\). Thus the minimum on the big-nef marked slice is exactly zero. This settles the proposed slice, not Conjecture 1.2 in general.
