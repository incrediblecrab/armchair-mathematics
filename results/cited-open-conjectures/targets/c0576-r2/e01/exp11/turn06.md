REPORT:

**No counterexample exists in the proposed marked-weight family.** For every \(q=2^m\) with \(m\ge3\) and every integral \(c\ge1\), the exact computation gives
\[
Q=-\chi_M([L_D^{-1}])\ \ge\ \binom{q+1}{3}>0
\]
on a cone defined by **necessary** nefness conditions. Thus neither the remaining flag tests nor the positive-volume requirement can produce a counterexample in this family. This does not decide the conjecture for other divisors.

Write \(B,T\) for the two affine plane weights and \(u_j\) for the affine line weights. Using the rank-four realization and the point and line blowups in (1.3), the score computed was
\[
Q=\binom{a-1}{3}-\sum_P\binom{b_P}{3}
-\sum_L\left[(a+2q-1-S_L)\binom{w_L}{2}+2q\binom{w_L}{3}\right].
\]
Here \(S_L=\sum_{P\supset L}b_P\): it is \(jB+(q+1-j)T\) on an affine line of type \(j\), and \(qB+2c\) on each marked path edge. Each such line has \(k_L=q+1\). The nefness relaxation retained both sums from the affine-point-to-\(E\) interval: \(a\ge\sum_j n_j u_j\) and \((q+1)a\ge7B+(q^2+q-6)T\), where \(n_j\) are the stated direction counts.

**Exact sign certificate.** If \(\max(B,T)\ge2\), the empty-flag bound gives \(a\ge q\max(B,T)+2c\ge2q+2\). Homogenizing with \(0\le s\le c\) and imposing \(a\ge(2q+2)s\) gave 148 rays. I checked the polarization of the homogenized \(Q-\binom{q+1}{3}\) on all **551,300** unordered ray triples, once at \(q=8\) and once symbolically at \(q=16+t\). Every triple was positive at \(q=8\); every symbolic triple had nonnegative coefficients in \(t\) and positive constant term. This covers all larger powers of two without weight caps. In the remaining integral case, \(B=c=1\), \(T\in\{0,1\}\), and all \(u_j=0\), so \(Q=\binom{a-1}{3}\) with \(a\ge q+2\).

The floor is attained **in the relaxation** at \(a=q+2,\ B=c=1,\ T=0,\ u_j=0\). Its volume is \(q^3+6q^2-q\), giving \((Q,\deg D^3)=(84,888)\) at \(q=8\) and \((680,5616)\) at \(q=16\). Full nefness of these equality tuples is not needed for the exclusion.

If \(c=0\) is allowed, the zero-floor test also passed all 109,736 ray triples for \(T>0\) in each parameterization. For \(c=T=0\), all line weights vanish and \(Q=\binom{a-1}{3}-7q\binom B3\ge0\) for \(a\ge qB,\ a\ge1\).
