REPORT:

No counterexample exists in the tested layers of the paired-column family. For both \(r=5,6\), both \(s=0,1\), **every integer gap \(g\ge0\)**, and every split \(u+v=m\le3d\), the coefficient is nonnegative. This favors the joint-positivity conjecture but does not settle it for other minors or higher layers.

The computation also determines exactly which tested coefficients are positive. Take \(d=\binom r2\), \(I=(0,\ldots,r-1)\), \(J_k=k+g(s+\lfloor k/2\rfloor)\), \(D=d+\sum_kJ_k\), and \(H=\det[P_{i+J_k}]\). Then, throughout the tested range,
\[
[a^u b^v]H(1;a,b)>0
\quad\Longleftrightarrow\quad
d\le m\le D-r+\mathbf1_{\{J_0=0\}}.
\]
All other tested coefficients vanish. The upper cutoff comes from the factor \(x\) in every entry except \(P_0\); the computation shows there are no additional zeros inside that support. At \(m=3d\), the first positive integer gap is \(4\) for \(s=0\) and \(2\) for \(s=1\), at both ranks.

**Exact certificate.** For each split up to \(a,b\) symmetry, I divided the coefficient by \(V(J)=\prod_{i<j}(J_j-J_i)>0\), obtaining \(f(g)\). Using the degree bound \(2(m-d)\), I reconstructed \(f\) from exact determinant values at \(g=0,\ldots,4d\) and checked \(g=4d+1\) independently of the interpolation. Across all **1,428** normalized polynomials, the Newton expansions
\[
f(g)=\sum_{k=0}^{2(m-d)}\Delta^k f(0)\binom{g}{k}
\]
had **44,129 positive entries, 2,119 zeros, and no negative entries**. This certifies the sign for unbounded integer \(g\), not just the sampled gaps. Exact real-root isolation found 3,655 negative intervals intersecting the positive real axis, counted across polynomials; none contained a nonnegative integer.

For a reproducible interior coefficient, take \(r=6,s=1,g=2\), so \(I=(0,1,2,3,4,5)\) and \(J=(2,3,6,7,10,11)\). Here \(D=54\), and the original, unnormalized determinant gives
\[
[x^9a^{22}b^{23}]H
=422709718529088359066397373571035618432681376.
\]
