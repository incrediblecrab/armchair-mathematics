REPORT:

Every positive-endpoint \(p_{24}\)-row at \(K=6\) passes on the \(A_6\) support \((13,35,57,17,37,18)\) in the initial seed \((02,24,04,46,06,68)\). The computation covers **all nonnegative powers**, not a cutoff. Together with the lower-defect and nonnegative-pool certificates in the research log, a failure on this support in this direction now requires **\(K\ge 7\) and a negative pool**.

For one or two negative pools, I kept each deficit \(1\)–\(4\) binomial intact and grouped the full determinant \(M^2-LR\) by marked-subset union sizes and total free-pool shifts. The remaining free-pool parameters were symbolic.

| Negative pools | Nonzero determinant fibers | Positive binomial-basis coefficients | Negative |
|---|---:|---:|---:|
| 3 | 5,551,587 | 53,557,604 | 0 |
| 4 | 3,470,677 | 39,477,426 | 0 |
| 5 | 270,497 | 1,220,269 | 0 |
| 3,4 | 2,132,188 | 3,350,657 | 0 |
| 3,5 | 3,832 | 7,546 | 0 |
| 4,5 | 10,082 | 13,590 | 0 |

Of the 11,438,863 nonzero fibers, 8,338,606 had a negative weight before basis conversion. After clearing a common positive factor in each fiber, exact finite differences gave **97,627,092 positive coefficients and none negative** in the product basis \(\prod_j\binom{v_j}{r_j}\). Since the disagreement parameters \(v_j\) are nonnegative integers, each fiber contributes nonnegatively.

For **three simultaneous deficits**, the bounds left 47 power/deficit tuples before endpoint extraction. Only 13 symbolic triples had both endpoints nonzero for some \(A\): 12 at \((d_3,d_4,d_5)=(1,1,1)\) and one at \((1,2,1)\). Their determinants were eight constants and five quadratics in \(A\), all with nonnegative monomial coefficients.

One reproducible triple-deficit family is \(p_{13}^{A}p_{35}p_{57}p_{37}^{2}p_{18}^{4}\), \(A\ge1\). At Laurent center \((1,-A-2,-2,1,-5,1)\), the consecutive \(p_{24}\)-coefficients are
\[
(L,M,R)=(120+40A,\;410+235A,\;15A),\qquad
M^2-LR=168100+190900A+54625A^2.
\]
At \(A=2\), independent Ptolemy extraction gave \((200,880,30)\) and determinant \(768400\). Across 16 control monomials, Ptolemy extraction matched all **2,369** positive-endpoint negative-pool triples tested, covering all seven profiles. No counterexample was found; this excludes the specified layer, not all of \(A_6\).
