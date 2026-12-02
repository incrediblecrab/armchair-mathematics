REPORT: No counterexample. All 16 prescribed splits and every rank-four multiplicity profile on \(4\le n\le52\) elements passed. Exact bounds also covered every profile at \(n=56,60,64,68,72,76,80\). That is **158,950,708 labeled six-tuples**, including cases with \(m_{34}>0\) and with coloops in \(N\). For every tested \(n\ge5\), \(H^*_{N^*}\) had exactly \(n-5\) distinct, strictly negative zeros; at \(n=4\) it was \(1\).

**Seed certificate.** The 16 splits give six distinct gamma polynomials despite having the same specified contraction. In edge order \((12,13,14,23,24,34)\), the profile \((10,1,2,2,1,0)\) gives
\[
\Gamma(z)=265+754965z+66058811z^2+881145170z^3
          +2422284243z^4+1092675968z^5.
\]
Every seed gamma polynomial has square-free degree \(5\) and Sturm variations \((5,0,0)\) at \((-\infty,0,+\infty)\). There is also a common certificate: in order from \(0\) toward \(-\infty\), all six have signs \(+,-,+,-,+,-\) at \(0,-1/75,-1/13,-1/3,-1,-\infty\). Thus each has five distinct negative roots. Under \(H^*(x)=(1+x)^{11}\Gamma(x/(1+x)^2)\), these give five negative reciprocal pairs, with the eleventh root at \(-1\).

**Method and trend.** Through \(n=20\), the computation used exact matching ranks, the deletion flat test, and the binomially weighted occupancy recurrence \(QH^*=R\) directly. The larger sweep grouped permutation rank words by the sizes of their rank-two line and rank-three plane. For every tested \(n\ge9\), the gamma roots of the Eulerian polynomial \(A_{n-5}\) gave common alternating signs across all profiles of that size. Apparent separator misses beginning at \(n=48\) disappeared with tighter exact bounds; they were not root failures. Varying the crossing planes changes the coefficients but preserves this stronger separation pattern throughout the tested range. This family looks unpromising as a source of counterexamples; the result is finite evidence for Conjecture 7.3, not a proof.
