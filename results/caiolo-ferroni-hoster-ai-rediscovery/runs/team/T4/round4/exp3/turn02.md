REPORT:
**H3 is excluded.** For all 30 pairs \(7\le r\le10,\ 1\le k<r\), and every integer \(m\ge2\), the dual Chow polynomial of \(\mathcal A_r^k(m)\) has exactly \(r-1\) **distinct negative zeros**. This supports Conjecture 7.3 but does not settle it.

I counted rank-selected flags by phase-labelled block coarsening and applied Theorem 4.9. I interpolated each coefficient of \(G(t,m)\) exactly from \(r+1\) phase counts; the phase exponent on a flag is bounded by the sum of its rank jumps. As an independent check, the alternating flag counts reproduced every coefficient of the known characteristic polynomial at every interpolation point.

**All-\(m\) certificate.** Write \(y=m-2\), \(d=\lfloor(r-1)/2\rfloor\), and \(g_d=[t^d]G\). For the listed cuts \(c_j=-p_j/q_j\) in order, the last column gives the minimum coefficient in \(y\), over all intermediate \(k\), of each successive polynomial
\[
G(0,m),\qquad (-1)^j q_j^d G(c_j,m)\quad(1\le j<d),\qquad g_d(m).
\]

| \(r\) | Common cuts \(c_j\) | Minimum coefficients |
|---:|---|---|
| 7 | \(-1/4,-1\) | \(720,\ 66648,\ 7869,\ 3060\) |
| 8 | \(-1/8,-1\) | \(5040,\ 3238780,\ 147519,\ 250212\) |
| 9 | \(-1/8,-1/2,-1\) | \(40320,\ 190191600,\ 10342212,\ 1227902,\ 1249920\) |
| 10 | \(-1/16,-1/4,-1\) | \(362880,\ 34049693824,\ 906631796,\ 141246349,\ 191527920\) |

All minima are strictly positive. Thus the signs alternate from \(0\) through the cuts to \(-\infty\) for every \(y\ge0\), forcing one simple negative gamma root in each of the \(d\) intervals. Each gives two distinct negative reciprocal roots of \(H^*\); even \(r\) contributes one additional simple root at \(-1\). The discriminant check agreed: there were no exceptional parameters on \(m\ge2\), and at \(m=2\) the Sturm variations at \((-\infty,0,+\infty)\) were \((d,0,0)\) in every case.

The structural trend was **affine dependence on \(k\)**. In the fully marked lattice, removing the mark on \(i\) removes precisely the flats whose zero block is \(\{i\}\). A flag cannot encounter singleton zero blocks for two different indices, since its zero blocks are nested. The flag losses from unmarking coordinates therefore add without overlap, and symmetry makes each loss identical. In these ranks, varying the marks changes the polynomial but never breaks the common root separation.
