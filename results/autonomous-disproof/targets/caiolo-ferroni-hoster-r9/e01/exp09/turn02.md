REPORT:

**The entire proposed family satisfies Conjecture 7.3.** For every integer \(m,n\ge4\), the rank-eight free expansion of the doubled Vámos polymatroid with block sizes \((m,m,n,n)\) has **seven distinct negative dual Chow zeros**. This rules out the family as a source of counterexamples, not counterexamples among other matroids.

Write \(H^*(x)=(1+x)^7G(x/(1+x)^2)\). The exact computation gives one zero of \(G\) in each of
\[
(-1,-1/2),\qquad (-1/2,-1/12),\qquad (-1/12,0).
\]
Here is the uniform sign certificate. In the monomial basis in \(M=m-4,\ N=n-4\), each polynomial below has 32 nonzero coefficients, all positive:

| Polynomial | Constant term | Smallest nonzero coefficient |
|---|---:|---:|
| \(-36G(-1)\) | 35,495,424 | 70 |
| \(36\cdot2^3G(-1/2)\) | 184,825,548 | 1,204 |
| \(-36\cdot12^3G(-1/12)\) | 1,013,030,532 | 9,156 |
| \(36G(0)\) | 221,400 | 2 |

Thus the signs alternate throughout \(M,N\ge0\). Since \(\deg G\le3\), the three sign changes also certify that **no specialization loses degree**. Each negative zero \(t\) of \(G\) gives two distinct negative solutions of \(x/(1+x)^2=t\), one on either side of \(-1\); the seventh zero is \(-1\). Consistently, \(\operatorname{disc}_t(36G)\) has 389 nonzero coefficients in \(M,N\), all positive, so there is no negative-discriminant interval at any fixed \(m\ge4\).

To obtain \(G\), the rank-increase test gave \(1,4,10,20,35,52,58,50,1\) flat types in ranks \(0\) through \(8\). I counted flags using the subflat multiplicities \(\prod_i\binom{v_i}{u_i}\), took the flag \(h\)-vector by inclusion–exclusion, and applied Theorem 4.9 using complements in \([7]\) of stable subsets of \([6]\). Along a flag, each block passes from partial to full at most once, so it contributes at most one size-dependent binomial, of degree at most three. Hence every coefficient of \(G\) has degree at most six **separately** in \(m,n\); exact interpolation on \(\{4,\ldots,10\}^2\) determines the table for the whole family. At \(m=n=4\), for example,
\[
G(t)=6150+951105t+8930292t^2+8971321t^3.
\]
