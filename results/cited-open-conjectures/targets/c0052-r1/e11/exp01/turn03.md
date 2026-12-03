REPORT:
No counterexample. For **every** two-block multiset \(M=\{1^p,2^r\}\) with \(p\ge2\) even and \(r\ge1\), every admissible row of nominal degree \(d=4\) or \(5\) has \(d\) distinct negative zeros. This rules out the proposed discriminant reversal at all finite parameters, not just at the three growth rates tested.

Write \(i=\lfloor(p+r)/2\rfloor-d\), \(\beta=r\bmod 2\), and \(\widehat S_{M,i}(t)=\sum_{j=0}^2 g_jt^j(1+t)^{d-2j}\). Exact computation gives \(g_0,g_1,g_2>0\) and the following **strict** bounds:

| \(d\) | \(\beta\) | Lower bound \(R\) on \(g_1^2/(4g_0g_2)\) | Positive Newton coefficients of the excess |
|---:|---:|---:|---:|
| 4 | 0 | \(9\) | 377 |
| 4 | 1 | \(5\) | 647 |
| 5 | 0 | \(5\) | 647 |
| 5 | 1 | \(25/9\) | 989 |

**Exact certificate.** Set \(p=2h,\ r=2u+\beta,\ D=d+\beta\), and \(G_j=pr\,g_j\). Apply the stated block transition twice from \((1,0,0)\), retaining prefix grades \(1\le k\le\min(h,D)\). For fixed \(k\), the scaled prefix mass has \(h\)-degree at most \(3k-1\); the second block adds at most \(D-k\) in \(h\) and at most \(D-k+2D\) in \(u\). Thus each \(G_j\) has degree at most \(3D-1\) in each variable on each fixed-grade-range domain.

For \(R=A/B\), expand \(E=BG_1^2-4AG_0G_2\) in the binomial basis by forward differences through order \(6D-2\) in each free variable. Use one strip for each fixed \(1\le h<D\), starting at \(u=\max(1-\beta,d-h)\), and one quadrant starting at \((h,u)=(D,1-\beta)\). The table counts all positive coefficients of \(E\) across those domains; **none were negative, and every domain had a positive constant coefficient**. The same sign check passed for each \(G_j\). Hence the quadratic \(g_0+g_1z+g_2z^2\) has two distinct negative roots. Each gives two distinct negative reciprocal roots under \(z=t/(1+t)^2\); for \(d=5\), the fifth root is \(-1\).

The grade crossover itself was visible. For \(d=5,\beta=1,p=10^6\) at the specified balanced \(\lambda\), the grade-1/grade-6 contribution ratio to \(g_0\) lay in \([10^{-52},10^{-51})\) for \(s=1\), in \([1.000040001,1.000040002)\) for \(s=3\), and in \([10^{30},10^{31})\) for \(s=4\). Thus the dominant grade really does switch, but even at near-exact balance the discriminant margin stays above \(25/9\). Direct enumeration also reproduced every coefficient for \((4,5)\) and \((6,4)\), over 14,014 and 84,084 trees respectively.

The competing-block hypothesis is ruled out for these quadratic \(\gamma\)-rows. This supports, but does not settle, the general conjecture.
