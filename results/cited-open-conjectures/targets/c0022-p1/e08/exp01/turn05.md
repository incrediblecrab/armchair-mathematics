REPORT:

No counterexample was found. In both catalogues, **every eligible interior score was strictly below both endpoint scores**. The evidence favors the endpoint conjecture; it does not prove it for all distance-regular graphs.

| Exact reconstruction screen | Distinct half-graph arrays \(H\) | Pairs \((H,k)\) passing integrality and PSD | Reconstructed parent arrays | Eligible interior distances tested | Strict reversals |
|---|---:|---:|---:|---:|---:|
| Classical families, folds, halves, and named graphs | 4,779 | 1,729 | 304 | 2,214 | 0 |
| Generalized polygons, sporadic graphs, and unions of distance relations | 488 | 187 | 53 | 26 | 0 |

The catalogues overlap. Parent diameters reached 65. I tested odd as well as even distances, without filtering on the half-graph’s scores. Comparisons used rational arithmetic with exact radical signs or polynomial root isolation. No reconstructed array passed the strict-reversal test, so none warranted an incidence-matrix search.

The reconstruction also gives a **parameter-free exclusion for every half-graph with classical parameters**. For positive classical base \(b\ge1\), the half-graph deficits \(X_j=1-u_j^H(\eta_1)\) have nonincreasing increments. The exact inequalities show that \(R_{2m}\) beats every eligible interior score for \(m=\operatorname{diam}(H)\), except possibly \(R_{2m-1}\) when the parent diameter is \(2m+1\); in that case at least one of \(R_{2m},R_{2m+1}\) strictly beats it. For negative classical base \(b=-q\le-2\) and \(m\ge3\), there is no parent at all: the half-graph eigenvalue \(-L=-1-b_1^H/q\) forces \(K\ge L(L-1)\) by Gram positivity, whereas the classical intersection numbers give \(K<L(L-1)\). Diameter-two halves were excluded separately, including the exceptional \(C_5\) half, whose only parent is \(C_{10}\).

As a control, the search recovered the realized valency-23 Golay double at \(\theta_1=9\), with
\[
(R_4,R_5,R_6,R_7)=\left(\frac{77}{8},\frac{1925}{141},\frac{63}{4},\frac{343}{23}\right).
\]
Its maximum is at \(6=d-1\), not at the diameter. The test thus detects a genuine endpoint drop without mistaking it for the required interior reversal.
