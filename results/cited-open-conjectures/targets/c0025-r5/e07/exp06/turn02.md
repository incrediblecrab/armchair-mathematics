REPORT:
**The \(E_7(2)\) action on unordered opposite \(P_7\)-vertex pairs is not a counterexample.** Elements whose orders are divisible by \(11\), \(19\), \(43\), or \(127\) alone give
\[
\delta(G)\ \ge\ \frac1{11}+\frac1{19}+\frac3{43}+\frac9{127}
=\frac{324342}{1141349}>\frac{89}{325}.
\]
The pointwise stabilizer of an opposite pair is the split Levi \(E_6(2)\); the setwise stabilizer has twice its order. None of the four primes divides that order, so no screened element can fix a pair pointwise or exchange its vertices.

**Exact certificate.** Enumerating \(W(E_7)\) on its rank-seven reflection representation gave the following torus orders \(t=\det(2I-w)\) divisible by a screened prime, with their Weyl multiplicities:
\[
(t,m_t)=(99,241920),\ (127,207360),\ (129,207360),\ (171,161280),\ (297,48384).
\]
Each listed \(t\) contains exactly one screened prime \(p\), to the first power. Thus \(1-1/p\) of that torus has order divisible by \(p\). Since the screen depends only on the semisimple part, maximal-torus averaging gives its **group-level** proportion by weighting each term by \(m_t/|W(E_7)|=m_t/2903040\).

The screen certifies \(D_0=2272676783734816471969722004183135027200\) derangements, with \(325D_0-89|G|=26844586969069174830216284980927424102400>0\). This is a lower bound, not the full derangement count. It rules out this action without the 56-dimensional module test; the universal question remains open.
