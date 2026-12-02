REPORT:

The reverse-fibre family gives **no counterexample**. For every \(k\ge1\) and \(0\le j\le4k\), the rank-six truncation at \(Q=16^k,\ m=2^j\) has **five distinct negative zeros**. The discriminant stays positive even on the continuous region \(Q\ge16,\ 1\le m\le Q\).

For the requested first test, \(m=1\), exact real-root isolation of the degree-ten polynomial \(\Delta(Q,1)\) returned **no real roots**. At \(Q=16\), the quadratic \(G(t)=A+Bt+Ct^2\) has
\[
(A,B,C)=(664120472338505377780941,\ 224089539184341484353685,\ 14181511691465681898244),
\qquad
\Delta=12543192599809617502015418029989643881034808809.
\]
This is the **minimum of \(\Delta/B^2\)** over the entire region. The normalized discriminant stays close to \(1/4\), not to zero: exact coefficient comparisons give
\[
\frac{249784177}{10^9}<\frac{\Delta}{B^2}<\frac{250398042}{10^9}.
\]

**Computation from the definitions.** The spike subsets generate \(1,12,66,111,60,3\) distinct bad projections in dimensions \(0,\ldots,5\). For each of the 32 proper-rank flag types, I counted the first nonbad extension by inclusion–exclusion over the containing deleted hyperplanes, and subsequent extensions by Gaussian binomials over \(\mathbb F_{16}\). Splitting at the first apex flat gives one height factor \(m^bQ^{d-b}\) for the entire graph prefix. The resulting \(A,B,C\) agreed with a separate direct inversion of the reduced kernel at \((16,1)\) and on a 21-point interpolation grid determining all three bivariate polynomials of total degree at most five.

**All-parameter certificate.** Substitute \(Q=16+u,\ m=(1+Qv)/(1+v)\). After clearing \((1+v)^5\), all 36 coefficients of each of \(A,B,C\) are positive. After clearing \((1+v)^{10}\), all 121 coefficients of \(\Delta\) are positive; the smallest is \(11417101288441776962478058024926036\). This covers \(u,v\ge0\), and the leading coefficient in \(v\) certifies the edge \(m=Q\). Thus \(G\) has two distinct negative roots. Each gives a negative reciprocal pair under \(t=x/(1+x)^2\); the fifth root of \(H^*\) is \(-1\). This rules out the proposed family, not a counterexample elsewhere.
