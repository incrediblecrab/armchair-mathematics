REPORT:

**No counterexample.** The pencil at \(t=\tfrac12\) certifies that, for unrestricted \(n=4\) and \(n=5\), the maximum of \(\min(S_1,S_2)\) is exactly \(11/16\). It also excludes every \((m,1,1,1)\) template, for every positive integer \(m\), without restricting Alice’s preparations. This search family is therefore exhausted; unrestricted \(n\ge6\) remains open.

The key was to bound the pencil for **all** decoder axes rather than test more channels. For a unit pencil vector \(w\), let \(T_i u\) be its three correlations between the transposed input observable \((u\cdot\sigma)^T\) and Bob \(i\)’s Pauli observables. For orthogonal unit \(u,v\), anticommutation gives \(\lVert T_1u\rVert^2+\lVert T_2v\rVert^2\le1\). Exchanging receivers shows that the top two eigenvalues of \(C=(T_1^TT_1+T_2^TT_2)/2\) sum to at most one. Consequently, the effective decoder vectors \(h_j=(T_1^To_{1j}+T_2^To_{2j})/2\) lie in one ellipsoid with squared semiaxes \((1-c,c,c)\), \(0\le c\le1/2\). Maximizing over preparations bounds the pencil’s Rayleigh quotient by \(\mathbb E_s\lVert\sum_j s_jh_j\rVert\). Binary POVM identity offsets cancel because each input bit is balanced.

**Exact four-setting result:** \(\mathbb E_s\lVert\sum_{j=1}^4s_jh_j\rVert\le3/2=\beta_4\). For \(c\le1/9\), splitting the sign rows into majority and tie cases gave the symbolic upper bound
\[
\max\!\left\{\frac{3a}{2}+\frac{c}{2a},\sqrt{\frac94-\frac c2}\right\}\le\frac32,\qquad a=\sqrt{1-c}.
\]
For \(1/16\le c\le1/2\), the rational outer-cover computation checked 302,840 vertex multisets across 13 slabs. Its largest certified upper bound was \(784645/524288<3/2\). The ranges overlap. The earlier finite search likewise excluded all \(6^8\) antipodal octahedral preparation templates, including 297,024 certified to permit a strict *single*-receiver advantage.

For four repeated decoder pairs, conditioning on the absolute block sign sums gives four nonnegative weights. Exact enumeration of the scalar signed-sum chambers found only three extreme-ray profiles up to permutation: \((1,0,0,0)\), \((1,1,0,0)\), and \((1,1,1,1)\), with caps \(1,1,3/2\). Convexity within each chamber therefore gives the classical cap \(\beta_n\) for **any four block sizes**. For five unrestricted settings, averaging the five four-setting deletions gives the cap \((5/4)(3/2)=15/8=\beta_5\).

Thus Eq. (61) gives \((S_1+S_2)/2\le11/16\) for both \(n=4,5\). Equality is attained by encoding the majority bit in the computational basis, breaking ties deterministically, using Choi matrix \(J=|000\rangle\langle000|+|111\rangle\langle111|\) in reference–Bob–Bob order, and having both Bobs measure \(Z\). Equality is not a strict hit.
