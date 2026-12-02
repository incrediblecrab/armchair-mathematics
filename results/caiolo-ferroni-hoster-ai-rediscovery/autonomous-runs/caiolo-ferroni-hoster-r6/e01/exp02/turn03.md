REPORT:

**Neither Vámos block expansion gives a counterexample.** The dual Chow polynomial has only strictly negative real zeros for every rank-8 parameter \(n\ge5\) with sizes \((n,n,4,4)\), and for every rank-7 tuple \((N_A,N_B,N_C,N_D)\) with all \(N_i\ge3\), independently. This rules out the proposed hypothesis, not a counterexample elsewhere.

Write \(H^*(x)=(1+x)^{r-1}C\bigl(x/(1+x)^2\bigr)\). The exact certificate is that, throughout **both** families, the cubic \(C\) has one root in each interval
\[
(-\infty,-1/2),\qquad (-1/2,-1/9),\qquad (-1/9,0).
\]
Each such root \(t\) gives two distinct negative roots of \(H^*\): the solutions of \(t(1+x)^2=x\) have product \(1\), negative sum, and discriminant \(1-4t>0\). Rank 8 has the additional root \(-1\).

For the certificate, set \(Q=12C\) in rank 8 and \(Q=16C\) in rank 7. Expand the following four quantities in the shifted sizes \(n-5\) or \(N_i-3\), respectively. **Every coefficient is nonnegative.** The table gives the constant term and smallest strictly positive coefficient, in that order:

| Quantity | Rank 8 | Rank 7 |
|---|---:|---:|
| \(Q(0)\) | \(210480,\ 56\) | \(6912,\ 2\) |
| \(-729Q(-1/9)\) | \(82124136,\ 53732\) | \(16018800,\ 3758\) |
| \(8Q(-1/2)\) | \(166056132,\ 33782\) | \(2224208,\ 358\) |
| \([t^3]Q(t)\) | \(281306484,\ 51338\) | \(757104,\ 122\) |

Thus the signs at \(-\infty,-1/2,-1/9,0\) are strictly \(-,+,-,+\), even when some or all shifts vanish.

I computed \(C\) by weighted flat-profile flag counts using Theorem 4.9 and independently obtained the certificate from the kernel definitions: with \(d\) the interval rank, \(V_{ab}=(-x)^d\) and \(T_{ab}=(-1)^d(1+x+\cdots+x^d)\), the reduced-kernel inverse gives \(H^*=T^{-1}V\). For example, at rank 7 with all sizes \(3\), both computations give \(C(t)=432+33202t+157842t^2+47319t^3\).

The interpolation covers the full parameter ranges, not just the samples. In a chain, if \(k\) is the largest nonfull selection from a given block, its size dependence is exactly a factor \(\binom{N_i}{k}\): once those points are chosen, all smaller nested selections have size-independent counts. The full-block profile is unchanged as the size grows, since in the rank minimum a block at singleton capacity can be included in \(J\) without increasing the cost. Hence \(k\le3\) in rank 8 and \(k\le2\) in rank 7. The seven evaluations \(n=5,\ldots,11\) therefore suffice in rank 8 (the actual degree is only five), and the grid \(\{3,4,5\}^4\) suffices in rank 7.
