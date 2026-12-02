REPORT:

**No counterexample occurs in \(\mathcal A_r^k(g)\) for any \(2\le r\le40\), \(0\le k\le r\), or integer \(g\ge2\).** In every case \(H^*\) has exactly \(r-1\) distinct, strictly negative roots. This rules out the hypothesis throughout those ranks, not just at sampled group orders. Larger ranks and Conjecture 7.3 in general remain open.

I counted flats by zero set, nonzero blocks, and phases. If \(N_{b,\ell}\) counts flats whose contraction has rank \(b\) and \(\ell\) marks, the incidence identity \(F^{-1}H^*=Z\) gives the recurrence
\[
H^*_{r,k}=(-1)^{r+1}[r]_x+
\sum_{1\le b<r,\,\ell}(-1)^{r-b+1}N_{b,\ell}[r-b+1]_x H^*_{b,\ell},
\qquad [j]_x=1+\cdots+x^{j-1}.
\]
The same flat counts recovered the stated characteristic polynomial. At \(g=2\), for **every** \(k\), the square-free Sturm variations of \(H^*\) at \((-\infty,0,+\infty)\) were \((8,0,0)\) in rank 9 and \((10,0,0)\) in rank 11. In those ranks the gamma leading coefficient, constant coefficient, and signed principal subresultants all had strictly positive coefficients in \(u=g-2\). Thus there was no exceptional group order to test.

**Certificate for all group orders through rank 40.** The key trend was that changing the marks preserved common rational root separators. In fact \(\Gamma_{r,k}\) is affine in \(k\): each missing mark forbids its own singleton zero set, and with empty zero set it is inherited precisely when its block is a singleton. Summing these contributions in the recurrence gives affineness by induction. It therefore suffices to test the endpoints \(k=0,r\). Their coefficients have \(g\)-degree at most \(r-1\), since a transition to upper rank \(b>0\) has degree at most \(r-b\). I interpolated each endpoint exactly and tested all \(2r\) coefficient polynomials \(C(t)=[u^i]\Gamma_{r,k}(t;2+u)\), \(0\le i<r\).

| Rank | Common separators, from \(0\) toward \(-\infty\) | Minimum signed margins across the \(2r\) rows |
|---|---|---|
| 9 | \(-1/8,-1/2,-1\) | \(40320,\ 190191600,\ 10342212,\ 1227902,\ 1249920\) |
| 11 | \(-1/17,-1/5,-1/2,-2\) | \(3628800,\ 5388846898434,\ 132484439790,\ 14815751664,\ 69045278400,\ 1253750400\) |

The margins are \(C(0)\), the alternating signed evaluations \((-1)^j q^d C(-p/q)\) at successive separators \(j=1,2,\ldots\), and the leading coefficient, where \(d=\lfloor(r-1)/2\rfloor\). The same strict sign test passed at every rank from 2 through 40. Since \(u^i\ge0\) and the two marking endpoints combine with nonnegative weights, the signs persist for every \(g\ge2\) and every \(k\). They force \(d\) distinct negative gamma roots. Each gives two distinct negative reciprocal Chow roots; in even rank the one remaining root is \(-1\).
