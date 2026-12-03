**None of the three hypotheses gives a counterexample.** Buryak’s Gaussian \(n\)-point formula rules out both proposed excesses. At \((g,p)=(20,11)\), it gives an explicit witness against a deficit:
\[
\boxed{11^4\big\langle\tau_{42}\tau_5^4\big\rangle_{20}\equiv 1\pmod{11}.}
\]
All five exponents are at least two, and their sum is \(62=3\cdot20-3+5\), so this is a term in the stated definition of \(D_{20}\).

**The literature construction.** The source is A. Buryak, *Double ramification cycles and the \(n\)-point function for the moduli space of curves* (2017). Its advantage over iterating first KdV or labelled DVV here is that the factorial denominators are visible *before* extracting a descendant. Write \(F_{g,n}\) for the descendant polynomial and \(s=\sum x_i\). In Gaussian variables \(y_i\), Buryak’s formula obtains \(sF_{g,n}\), for \(n\ge2\), by taking the genus-\(g\) part of
\[
\frac{e^{s^3/24}}{\prod_i x_i}\,
\mathcal G\!\left[
\sum_{v}
\frac{\displaystyle\prod_{j=2}^n
\zeta\!\left(x_{v_j}\sum_{\ell<j}x_{v_\ell}(y_{v_\ell}-y_{v_j})\right)}
{\displaystyle\prod_{j=2}^n(y_{v_{j-1}}-y_{v_j})}
\right].
\]
Here \(v\) runs over permutations starting with \(1\), \(\zeta(z)=2\sinh(z/2)\), and \(\mathcal G\) takes independent Gaussian moments \(y_i^{2d}\mapsto(-1)^d(2d-1)!!\,x_i^{-d}\), killing odd powers.

**Why neither excess is possible.** Choose exponential degree \(m\) and powers \(2k_j+1\) from the \(\zeta\) factors. The genus condition is \(m+\sum_j k_j=g\). For \(p\ge5\), the only scalar denominator costs are from \(m!\) and the \((2k_j+1)!\). Legendre’s formula gives
\[
\nu_p((2k+1)!)=\frac{2k+1-s_p(2k+1)}{p-1}\le\frac{2k}{p-1},
\]
where \(s_p\) is the base-\(p\) digit sum. Also \(\nu_p(m!)\le m/(p-1)\). There is no hidden cost from the displayed differences: the permutation sum is polynomial in the \(y_i\) at each homogeneous degree, and its common denominator is primitive, so cancellation introduces no scalar \(p\)-denominator. Gaussian moments are integral, and division by the primitive polynomial \(s\) likewise costs nothing. The one-point formula \(1/(24^g g!)\) satisfies the same bound. Thus
\[
\nu_p(D_g)\le\left\lfloor\frac{2g}{p-1}\right\rfloor .
\]
In particular the KdV multiplier \(121\) cannot produce an exponent \(12\) at genus \(55\), and neither \(I_r\) nor any of its merged genus-\(g\) terms can cross the proposed \(5\)-adic bound.

**The genus-20 certificate.** Take \(n=5\). After multiplying by \(11^4\), a term survives modulo \(11\) only if the factorial bound is an equality. This forces \(m=0\) and \(2k_j+1=11\) for all four factors: equality requires digit sum one, and four copies of \(k_j=5\) exhaust the genus. Each scaled \(\zeta\) coefficient is then \(c=1/(2^{10}10!)\).

Before Gaussian moments, the highest possible power of \(x_1\) is \(43=4\cdot11-1\). Reaching it requires selecting the \(x_1(y_1-y_{v_j})\) term in every factor. The partial-fraction identity
\[
\sum_v\prod_{j=2}^5(y_{v_{j-1}}-y_{v_j})^{-1}
=\prod_{i=2}^5(y_1-y_i)^{-1}
\]
therefore leaves the \(y\)-factor \(\prod_{i=2}^5(y_1-y_i)^{10}\). Only its constant term in \(y_1\) retains degree \(43\) under Gaussian moments. Consequently
\[
[x_1^{43}]\bigl(11^4sF_{20,5}\bigr)
\equiv (c\,9!!)^4(x_2x_3x_4x_5)^5
\equiv (x_2x_3x_4x_5)^5\pmod{11}.
\]
Since \(s\) is monic in \(x_1\), this leading coefficient is the coefficient of \(x_1^{42}\) in \(11^4F_{20,5}\), proving the boxed residue. Hence **\(\nu_{11}(D_{20})=4\)** without a partition search. The argument establishes the upper bound generally, not the matching lower bound for every \((g,p)\).
