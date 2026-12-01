REPORT:

**H2 is excluded for every prime power \(q\).** For the rank-twelve free product \((PG(5,q)\setminus p)\mathbin{\square}W\), the gamma polynomial \(G(q,t)\) has exactly one simple root in each of
\[
(-\infty,-1),\quad(-1,-1/3),\quad(-1/3,-1/16),\quad
(-1/16,-1/128),\quad(-1/128,0).
\]
The same separators work for every real \(q\ge2\) in the interpolated polynomial family. Thus the incompatible root ranges of the two minors do not force a collision.

**Exact certificate.** Write \(G(2+z,t)=\sum_{j=0}^{15}C_j(t)z^j\). For each separator \(t=n/d\), the table gives the minimum over all 16 coefficients after clearing the denominator and applying the indicated sign.

| \(n/d\) | Sign \(s\) | \(\min_j s\,d^5 C_j(n/d)\) |
|---:|:---:|---:|
| \(0\) | \(+\) | 792 |
| \(-1/128\) | \(-\) | 37970897031960 |
| \(-1/16\) | \(+\) | 4829001320 |
| \(-1/3\) | \(-\) | 50237460 |
| \(-1\) | \(+\) | 3867590 |

Also, \(\min_j[t^5]C_j(t)=7401240>0\). Hence for \(z\ge0\) the quintic has the displayed alternating signs and is negative near \(-\infty\). The five sign changes account for its entire degree. Each negative gamma root lifts to two distinct negative reciprocal roots of \(H^*\); the remaining root is \(-1\), simple. **All eleven dual Chow roots are therefore strictly negative and distinct.**

I computed \(G\) by Propositions 4.6–4.7 at 16 distinct prime powers. Interpolation is exact because each compressed projected flag in the six-dimensional core has Gaussian flag degree at most \(\binom62=15\); deleting the atom subtracts only flags through that atom. An independent computation using Theorem 4.9 enumerated all 4,096 Witt masks, verified that each five-set belongs to exactly one of the 132 hexads, and counted flags in 106 flat types. At \(q=2\), the exact gamma polynomial is
\[
54564214+54883702884t+2947769902410t^2+28029604468156t^3
+58800631305562t^4+21051040396848t^5,
\]
with Sturm variations \((5,0,0)\) at \((-\infty,0,+\infty)\). This supports Conjecture 7.3 for the entire proposed family, not for matroids in general.
