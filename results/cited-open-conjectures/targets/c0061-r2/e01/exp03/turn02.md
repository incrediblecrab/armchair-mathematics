REPORT:

**No counterexample from the parity test.** In all four prescribed profiles, every target satisfied \(C(1)\ge |C(-1)|\). The search covered all 102,813 profile–target pairs with at least one nonzero endpoint, not just the 100 largest \(|C(-1)|\) per profile.

The smaller of the even- and odd-degree coefficient sums is \(S=(C(1)-|C(-1)|)/2\). Gaps below are read from the top, with \(\lambda_n=0\).

| \(n\) | Repeated gaps | Targets with a nonzero endpoint | Max \(\lvert C(-1)\rvert\) | Min \(S\) among top 100 | Targets with \(S=0\) among nonzero endpoints |
|---:|:---|---:|---:|---:|---:|
| 8 | \(2\) | 5,302 | 11 | 4 | 157 |
| 8 | \(2,2,3\) | 11,495 | 8 | 20 | 311 |
| 9 | \(2\) | 26,376 | 16 | 8 | 323 |
| 9 | \(2,2,3\) | 59,640 | 13 | 412 | 620 |

I computed \(C(-1)\) by signed straightening of \(\lambda+\pi\delta\) over all \(n!\) permutations, discarding ties, and \(C(1)\) by alternant straightening of \(s_{\lambda-\delta}s_\delta\) in exactly \(n\) variables. For example, at \(\lambda=(14,12,10,8,6,4,2,0)\), the target \(\mu=(8,8,8,8,8,8,4,4)\) gives \(C(-1)=-6\) and \(C(1)=14\): the even-degree coefficients sum to \(4\), and the odd-degree coefficients sum to \(10\).

The endpoint strategy is exhausted for these profiles. Large \(|C(-1)|\) did not expose a negative parity sum; all 400 top-ranked targets had both sums strictly positive. This is consistent with Stanley’s conjecture but does not establish coefficientwise positivity: cancellation within either parity remains invisible.
