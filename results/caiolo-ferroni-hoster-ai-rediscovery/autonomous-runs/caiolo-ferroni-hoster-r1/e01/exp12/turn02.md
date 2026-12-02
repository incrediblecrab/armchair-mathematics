REPORT:

**The thickened \(K_{3,3}\) family contains no counterexample.** For every integer \(a,b\ge3\), with size \(a\) on a perfect matching and size \(b\) on the other six edges, the dual Chow polynomial has **five distinct negative zeros**. This rules out the hypothesis, not a counterexample elsewhere.

**Exact certificate.** Write \(H^*(x)=(1+x)^5q\!\left(x/(1+x)^2\right)\), where \(q(t)=\gamma_0+\gamma_1t+\gamma_2t^2\). In the shifted variables \(u=a-3,\ v=b-3\), each \(\gamma_i\) has nonnegative coefficients and positive constant term. The discriminant \(\Delta=\gamma_1^2-4\gamma_0\gamma_2\) has bidegree \((6,10)\) and exactly 56 nonzero coefficients, **all positive**. Its smallest nonzero coefficient is \(18{,}144\), and its constant term is \(248{,}632{,}970{,}404\). Thus the minimum of \(\Delta\) on the whole quadrant is its value at \((a,b)=(3,3)\), where
\[
q(t)=22{,}166+577{,}762t+960{,}660t^2.
\]
There are no negative-discriminant intervals in \(b\ge3\) for any fixed \(a\ge3\). Both roots of \(q\) are distinct and negative. Each has one preimage in \((-\infty,-1)\) and one in \((-1,0)\) under \(x\mapsto x/(1+x)^2\); the fifth zero is \(-1\).

**How the certificate was computed.** Exact matching ranks on the \(3^9\) empty/singleton/full types gave \(1,9,45,138,222,150,1\) flat types in ranks \(0\) through \(6\). I counted flags by weighting each empty-to-singleton transition by its bundle size and every other allowed transition by \(1\). Propositions 4.6–4.7 and, independently, the flag-\(h\) formula of Theorem 4.9 gave the same gamma coefficients on \(\{3,\ldots,6\}\times\{3,\ldots,9\}\). Interpolation on this grid is exact for the entire family: a bundle can enter the singleton state at most once per flag, so each gamma coefficient has bidegree at most \((3,6)\).
