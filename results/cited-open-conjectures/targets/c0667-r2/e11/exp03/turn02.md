REPORT:

**The entire \(\lambda_2>4,\ E=4\) slice is excluded at orders 170–174.** All 690 interval checks gave a lower bound from (6.7) strictly above the comparator upper bound \(U\). The weakest check was at \(n=170,\ N=22\), just below the floor crossing: even there the certified lower bound was at least \(11.135625\,U\).

Let \(D=2^{316}\) and \(C=C(22,n-44)\). Exact bisection using the two-hub Schur complement gave \(DU-2<Dg(C)<DU\). The last two columns are the minimum certified lower bound from (6.7), divided by \(U\) and **rounded down** to six decimal places.

| \(n\) | \(DU\) | Intervals checked | \(R<\sqrt N+U\) | \(R\ge\sqrt N+U\) |
|---:|---:|---:|---:|---:|
| 170 | 13356945202527 | 136 | 11.135625 | 29.026536 |
| 171 | 2914724402094 | 137 | 11.353370 | 29.463767 |
| 172 | 636045009645 | 138 | 11.575827 | 29.908758 |
| 173 | 138796400101 | 139 | 11.803101 | 30.361647 |
| 174 | 30287857603 | 140 | 11.867226 | 30.822573 |

For a putative challenger with \(g\le U\), choose the side with \(E_i\le2\). Single-component degree locking and Lemma 4.4 give \(N=\deg(w_i)=\lfloor r_i^2\rfloor\) and \(N\le R^2<N+3/(N-5)+28U<N+1\). Below the crossing, the other floor is at least \(\max(16,N-1)\); **at the crossing and above**, it is at least \(N\), since \(r_j\ge\beta\ge R-U\). Equation (6.3) restricts \(16\le N\le\lfloor(n-3)/2\rfloor\). On each resulting interval the computation rounded the smooth factors of (6.7) outward on a \(2^{-48}\) grid and compared rational powers exactly.

Thus neither asymmetric defect allocations nor unused center branches yield a counterexample in this slice. This excludes the proposed route, not a counterexample elsewhere in these five orders.
