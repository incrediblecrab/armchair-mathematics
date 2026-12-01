REPORT:

**H1 is ruled out.** For every odd prime power \(q\) and every integer \(n\ge h\ge7\), the dual Chow polynomial of \(\operatorname{Tr}_7(Q_7(q)\oplus U_{6,h}\oplus B_{n-h})\) has **six distinct negative real zeros**. This supports Conjecture 7.3 without settling it for other matroids.

For \(q=25,49,125\), I computed the relaxed polynomial from product flats at \(n=0,\ldots,6\), interpolated in \(\binom nj\), and applied the single-hyperplane correction. An independent flag-count computation gave the same result. On each of the 15 requested rays, the cubic gamma discriminant is **strictly positive on the entire admissible real interval**, including its endpoint. Its degree is 20 on \(h=n,n-1,n-7\) and 24 on \((n,h)=(8m,7m),(2m,m)\). The hyperplane removes exactly \(\binom{h-1}{6}\) from the constant term, but produces neither a root collision nor a cubic degree drop.

**Exact certificate for the whole family.** I repeated the flat computation symbolically in \(q\), counting quadratic subspaces by radical dimension and nonsingular type before retaining only those spanned by singular points. Write \(G(t)=g_0+g_1t+g_2t^2+g_3t^3\) and substitute \(u=h-7,\ v=n-h,\ w=q-3\). The exact expansions in \(u,v,w\) gave:

| Polynomial | Nonzero coefficients | Smallest nonzero coefficient |
|---|---:|---:|
| \(g_0\) | 272 | \(1/720\) |
| \(g_1\) | 272 | \(19/240\) |
| \(g_2\) | 271 | \(23/72\) |
| \(g_3\) | 268 | \(61/720\) |
| \(\operatorname{disc}_t G\) | 11,941 | \(92311321/268738560000\) |

All five constant terms are positive. Thus the discriminant is strictly positive throughout \(u,v,w\ge0\), so \(G\) has three distinct real roots; its positive coefficients force all three to be negative. Each such root \(t\) gives two distinct negative reciprocal Chow roots through \(x^2+(2-1/t)x+1=0\).
