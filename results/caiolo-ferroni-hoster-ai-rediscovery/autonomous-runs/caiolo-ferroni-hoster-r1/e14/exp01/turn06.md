REPORT:

No counterexample. **Unequal block growth cannot cause a Newton violation for any rank‑14 four-block profile with \(D>0\) in some labeling.** The exact computation covers every integer block size \(n_i\ge f(\{i\})\), not just the proposed rays. It certifies the 84,569 remaining \(D=1\) profiles and, including the previously excluded cases, all **87,478** such profiles up to relabeling: 84,575 with \(D=1\), 2,877 with \(D=2\), and 26 with \(D=3\).

The flat-orbit recurrence gives the exact expansion
\[
G(t)=\sum_e C_e(t)\prod_{i=1}^4\binom{n_i-f(\{i\})}{e_i}.
\]
Across the 96,941,545 nonzero coefficient polynomials \(C_e\), the signs of \(C_e(-z)\) weakly alternate at
\[
z=0,\quad 1/1024,\quad 1/60,\quad 1/12,\quad 2/7,\quad 15/13,\quad +\infty,
\]
starting positive and using the \(z^6\) coefficient at infinity. For every profile, \(C_{\mathbf0}\) has **strict** signs at all seven points. Its binomial weight is always one, and all other weights are nonnegative. Thus \(G(-z)\) has one simple root in each of the six intervening intervals for **every** admissible size tuple. Consequently \(H^*(x)=(1+x)^{13}G(x/(1+x)^2)\) has thirteen distinct negative zeros, including \(-1\).

The Newton inequalities are not close to failing: the six isolating intervals give the uniform exact bound
\[
\frac{b_j^2}{b_{j-1}b_{j+1}}
\;\ge\;\frac{3204526381587}{2477906771968}>\frac54
\qquad(1\le j\le5).
\]
As an independent check, for \(f=(0,5,6,10,5,9,10,14,5,9,10,14,10,13,14,14)\) in bit-mask order and sizes \((5,6,100005,10000000005)\), direct flat containment gave square-free Sturm variations \((6,0)\) for \(G\) and \((13,0)\) for \(H^*\) at \((-\infty,0)\), both with multiplicity one.

The proposed mechanism is ruled out in this scope. Profiles satisfying every Ingleton inequality are not covered by this enumeration; Conjecture 7.3 remains unresolved.
