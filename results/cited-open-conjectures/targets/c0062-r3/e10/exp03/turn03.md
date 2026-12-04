REPORT: No counterexample. All 230 requested \((a,b,k)\) triples are ruled out: after complement pruning, deduplication, and prior small-size results, 171 required exact computation. Across those 171 polynomials, **57,004 coefficients were positive, 15,274 were zero, and none were negative**.

I computed \(Y\) by Gaussian branching and used \(T=S-3=\sum_{i\ne j}x_i/x_j\). Subtracting 3 leaves the covariance and variance unchanged. For every computed polynomial \(C\), the division was certified by the identity in \(\mathbb Z[t]\)
\[
C\bigl(M(T^2)M(1)-M(T)^2\bigr)
=H_\lambda\bigl(M(YT)M(1)-M(Y)M(T)\bigr).
\]
Pruning preserves the conclusion, not the normalized coefficient itself: complements share the monic coordinate, and increasing the source parameter from \(r\) to \(r+1\) multiplies its hook product by \([2k+r+2]_t[k+r+1]_t[r]_t\).

Every computed support was a single interval with both endpoint coefficients equal to 1. In the smaller representative’s parameters \(b\le a\), the observed endpoints were
\[
L=\begin{cases}
k(a-1),&b=a,\\
k(3a-2b-2),&b=a-1\text{ or }a-2,
\end{cases}
\qquad
U=k(3a-2)+\binom{3a-b}{2}+\binom b2.
\]
At the proposed boundary \(a=b=5,\ k=5\), for example, \(\lambda=(3^4,2,1)\) and \(\mu=(2^5,1^5)\) gave support \([20,120]\) and \([t^{70}]C=7{,}413{,}675{,}350\). The extra reduced case \((3,1,11)\), outside the cited size-nine check, gave support \([55,105]\) and \([t^{80}]C=22{,}221\).

The subtraction changes the lower edge but produces neither a gap nor a negative coefficient in this scan. This family looks unpromising as a source of counterexamples; the evidence favors Conjecture 1.5 without proving it.
