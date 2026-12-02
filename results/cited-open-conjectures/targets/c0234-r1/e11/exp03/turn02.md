REPORT:

**The hypothesis is false: \(g(D(28,7))=32\).** An explicit 16-move half over \(\mathbb F_7\) is
\[
h=(1,1,5,1,6,2,4,4,1,1,1,1,1,2,2,5).
\]
Its increment product is \(u=6\), and exact polynomial multiplication gives \(A_{11}-A_{22}=6s^8\), so \(R=0\).

**Graph certificate.** From the all-zero edge, apply \((h,-h)\) as coordinate-0 increments, alternating left and right, left first. At each move, hold the opposite endpoint fixed and solve (1) in increasing index order, copying \(l_2\) to \(l_1\) as soon as \(l_2\) is set. Both endpoints returned to zero. The 32 updated vertices were distinct with side labels, with **zero cyclic backtracks** and all \(32\cdot27=864\) cyclic incidence residuals zero modulo 7. This gives a 32-cycle; the paper’s lower bound gives equality.

Of all \(6^{14}=78{,}364{,}164{,}096\) halves normalized by \(a_1=b_1=1\), exactly **514,896** passed all six nonzero scalar evaluations. Binning them by \(\lambda=-R'(0)\) gave:

| \(\lambda\) | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Normalized halves | 117,824 | 66,750 | 66,038 | 65,868 | 66,331 | 66,279 | 65,806 |

The scalar tests did miss a nonzero polynomial defect in **397,072** halves, but not in every half. Thus \((28,7)\) confirms the conjecture at this parameter rather than furnishing a counterexample.
