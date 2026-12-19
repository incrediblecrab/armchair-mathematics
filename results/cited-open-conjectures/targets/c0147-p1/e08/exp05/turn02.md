REPORT:

**No counterexample exists for \(\mu=(8,7,3)\), \(\lambda=(3^5,2,1)\), at any positive integer \(k\).** The normalized Schur coefficient \(N_k\) is zero for \(k=1,2\). For every \(k\ge3\), its support is exactly \([12,31k+22]\), with coefficient \(1\) at both endpoints and strictly positive integers throughout. This settles the proposed target, not Haglund’s conjecture in general.

Exact three-variable Cauchy projection, using tableau branching to extract the \(P_\mu\) coefficient, gave \(F=[s_\lambda]J_\mu=\sum f_{ai}q^at^i\) with 1,300 nonzero terms and
\[
F(1,t)=1366(1-t)^8(1-t^2)^7(1-t^3)^3.
\]
For \(1\le k\le52\), exact division by \((1-q)^{18}\) gave **21,600 positive and 682 zero** coefficients through the reciprocity midpoint, with no negatives. Every nonzero polynomial in this finite scan was weakly increasing to the midpoint. Divisibility also follows for all \(k\): for each \(0\le r<18\), the sum \(\sum f_{ai}\binom{a+ki}{r}\) has degree at most \(r\) in \(k\) and vanishes at all 52 checked integers.

**Large-\(k\) certificate.** For \(k\ge53\), write \(d=jk+h\), \(0\le h<k\). The exact coefficient is
\[
[q^d]N_k=\sum_{a+ki\le d}f_{ai}\binom{d-a-ki+17}{17}.
\]
For each \(1\le j\le15\), fixing \(h=0,\ldots,51\) gives a polynomial in \(k-53\). For the rest of the strip, use \(u=h-52,\ w=k-1-h\); the active summands are fixed, giving a polynomial of total degree at most 17 in \(u,w\). Exact forward differences at the respective origins, requiring only \(53\le k\le70\), gave **16,605 Newton coefficients, all positive; the minimum was 1,366**. Since the Newton binomial basis is nonnegative on nonnegative integers and its constant term is positive, this certifies every degree \(k\le d<16k\) without root isolation.

Below \(k\), only \(F(q,0)/(1-q)^{18}\) contributes; its numerator is nonnegative and begins with \(q^{12}\). The certified strips reach past the midpoint, and \(N_k(q)=q^{31k+34}N_k(q^{-1})\) supplies the other half.
