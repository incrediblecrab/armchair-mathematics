REPORT:

No counterexample was found. The finite fallback certifies Schur positivity for **every \(k\ge1\)** for \(\mu=(4,3,2,1),(4,4,3,2),(4,4,3,2,1)\), including all 44 dominance-allowed targets of the last shape, not just the proposed target. This supports Haglund’s conjecture but does not settle it for arbitrary \(\mu\).

| \(\mu\) | Schur targets | Largest sufficient cutoff \(K\) | Target–\(k\) pairs checked below their cutoff | Coefficients checked through \(D/2\) | Negative |
|---|---:|---:|---:|---:|---:|
| \((4,3,2,1)\) | 20 | 93 | 979 | 283,089 | 0 |
| \((4,4,3,2)\) | 38 | 213 | 3,869 | 3,280,332 | 0 |
| \((4,4,3,2,1)\) | 44 | 226 | 4,824 | 5,142,611 | 0 |

**The proposed uniform bound works, but is too loose for enumeration.** Its largest root lay strictly between \(U-1\) and \(U\), with \(U=280811519999966\) and \(1343666541516714359366\) for the worst targets of the first two shapes. For the designated \(\lambda=(3,3,2,2,1^4)\) of the third shape, \(M=208930,\ c=15\), and \(U=432115556984799656479328\). Keeping the degree chamber in the same \(q=1\) comparison reduced that target’s sufficient cutoff to **111**.

**Exact certificate.** At slopes \(11,17,17\), respectively, I recovered the Schur numerators using (1.1) and (2.1), verified the top coefficient against the cell product, and checked all \(19,37,43\) lower Schur Gram residuals as full polynomial identities after clearing denominators. Each slope exceeded the numerator’s \(q\)-degree bound \(A\), so decoding \(q^{i+(A+1)h}\) uniquely recovered the signed layers \(b_{ih}=[q^it^hs_\lambda]J_\mu\). For all 102 targets, the Taylor terms of total order below \(n\) vanished at \((1,1)\), certifying divisibility by \((1-q)^n\) after specialization. Reciprocity covered degrees above \(D/2\).

For the refined cutoff, write \(d=jk+r\), \(x=r/k\), and \(p=n-1\). For \(k>A\), the chamber polynomial is
\[
\sum_{h\le j,i} b_{ih}\binom{k(j-h+x)-i+p}{p}.
\]
At integer \(r\), only the terms with \(h=j,\ i>r\) need removal; their total correction is bounded exactly by checking \(0\le r<A\). In the degree-\(p\) Bernstein basis on \(0\le x\le1\), every interior chamber had the same strictly positive leading \(k^p\) coefficient as its \(q=1\) product, entry by entry. At each reported cutoff it dominated the adverse lower-order terms and the correction bound; after division by \(k^p\), that bound only decreases. For \(d<k\), every \(b_{i0}\) was nonnegative. Below each cutoff I evaluated the signed-layer quotient directly.

The fallback is therefore **effective without assuming nonnegative forward differences**. The all-column target gave the largest refined cutoff in each shape; none of those cutoffs indicates a negative coefficient.
