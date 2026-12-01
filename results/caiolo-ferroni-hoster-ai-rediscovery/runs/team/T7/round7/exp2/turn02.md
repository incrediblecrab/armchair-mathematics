REPORT:

**H2 is ruled out.** For both adjacent and disjoint marked edges of \(K_5\), and every integer \(k\ge1\), the rank-seven free product has **six distinct negative dual Chow zeros**. The two placements give different polynomials for every \(k\ge2\), but the same two rational numbers separate their gamma roots. This supports Conjecture 7.3 without settling it.

Write \(H_k^*(x)=(1+x)^6G_k(x/(1+x)^2)\), with \(G_k(t)=\sum_{j=0}^3\gamma_j(k)t^j\). The table gives each \(\gamma_j(k)\) exactly: a row \((c_0,\ldots,c_4)\) denotes \(\sum_{i=0}^4 c_i\binom{k-1}{i}\).

| \(j\) | Adjacent: \(01,02\) | Disjoint: \(01,23\) |
|---|---|---|
| 0 | (4137, 9053, 9385, 4794, 960) | (4137, 9604, 10913, 6026, 1280) |
| 1 | (259722, 557513, 566374, 282344, 54848) | (259722, 591503, 659209, 355322, 73088) |
| 2 | (1106411, 2346950, 2357779, 1160860, 222208) | (1106411, 2489403, 2743878, 1460654, 295808) |
| 3 | (305500, 642075, 639946, 312394, 59200) | (305500, 680813, 744415, 392856, 78720) |

**Exact root certificate.** For both placements, the table gives
\[
G_k(-1)\ge545326,\qquad 125G_k(-1/5)\le-749370.
\]
Both bounds are attained at \(k=1\). Since \(\gamma_0(k),\gamma_3(k)>0\), the cubic has one root in each of \((-\infty,-1)\), \((-1,-1/5)\), and \((-1/5,0)\). Each lifts to two distinct negative reciprocal zeros of \(H_k^*\). Exact isolation also found **no real parameter zeros** for either degree-16 cubic discriminant. Each leading coefficient \(\gamma_3(k)\) has just two real zeros, one in \((-7,-6)\) and one in \((-1,0)\), so there are no degree drops in the tested domain.

I counted flags by clone multiplicities and applied Theorem 4.9 to the full flag \(h\)-vector. At the last flat with proper Fano part, the clone counts satisfy \((a-1)_++(b-1)_+\le2\); later flats take each class whole or not at all. Thus each flag type depends on \(k\) only through \(\binom{k}{a}\binom{2k}{b}\) with \(a+b\le4\). This makes interpolation at \(k=1,\ldots,5\) exact for the entire families; a separate evaluation at \(k=6\) agreed in all eight coefficients.
