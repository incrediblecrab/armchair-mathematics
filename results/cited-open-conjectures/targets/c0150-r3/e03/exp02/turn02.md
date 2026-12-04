REPORT:

**No counterexample in the tested family.** Among all 32,307 unlabeled cores of orders \(11\) through \(16\), the numbers of unordered Laplacian-cospectral pairs were \(3,3,9,15,24,34\), respectively. Every nonsingleton bucket had exactly two cores. For each \(t=0,1,2,3\), all 88 pairs split at \(q=3\) and again at \(q=9\) modulo \(998244353\). No pair required an integer-polynomial equality certificate.

Writing \(S_T=\operatorname{ps}(X_T)\), the table gives the product of \((S_T(q)-S_{T'}(q))^2\) over the 88 expanded pairs at each \(t\), modulo \(998244353\). Each nonzero product certifies that every factor is nonzero.

| Leaves per subdivision vertex \(t\) | Product at \(q=3\) | Product at \(q=9\) |
|---:|---:|---:|
| 0 | 551290360 | 544467350 |
| 1 | 748742843 | 485096071 |
| 2 | 666603584 | 851309740 |
| 3 | 167162936 | 310374073 |

These are evaluations of the **stable** specialization: for root color \(c\ge0\), the rooted coloring sum is \(F_v(q^c)\), where \(F_v(z)=z\prod_w[L(F_w)-F_w(z)]\) over children \(w\). Summing over the root color gives \(S_T=L(F_{\rm root})\), with \(L(z^k)=(1-q^k)^{-1}\). All denominators through \(k=76\) were invertible at both points.

Matching counts agree by construction, so each observed difference comes from edge subsets containing adjacent edges. The construction is therefore ruled out for the stated core orders and parameters; Conjecture 2.11 itself remains open.
