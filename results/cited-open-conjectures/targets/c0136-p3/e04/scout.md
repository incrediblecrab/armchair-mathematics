**No counterexample is established. The Liu–Xu \(n\)-point recursion rules out the entire five-point search in genera 13 and 14:** in both genera, every five-point integral has denominator exponent at most **6** at \(5\). The genus-21 and genus-42 proposals remain open here.

**Five points: bound all coefficients at once.** Let \(F_{g,n}\) be the ordinary \(n\)-point polynomial, whose monomial coefficients are the descendant integrals themselves. Write \(S_I=\sum_{i\in I}x_i\) and \(S=\sum_i x_i\). The unnormalized form of the Liu–Xu recursion is
\[
(2g+n-1)F_{g,n}
=\frac{S^3}{12}F_{g-1,n}
+\frac1{2S}\sum_{I\sqcup J=[n]}S_I^2S_J^2
  \sum_{h=0}^g F_{h,|I|}(x_I)F_{g-h,|J|}(x_J),
\]
with ordered, nonempty parts. The useful point is that **division by \(S\) costs no factor of 5**: its Gauss valuation (minimum coefficient valuation, extended multiplicatively to rational functions) is zero.

Thus an upper bound \(B_{g,n}\) on the denominator exponent is given by \(B_{0,n}=0\), \(B_{g,1}=\nu_5(g!)\) from the one-point formula, and, for \(g\ge1,\ n\ge2\),
\[
B_{g,n}=\nu_5(2g+n-1)+
\max\!\left(B_{g-1,n},\
\max_{\substack{1\le k<n\\0\le h\le g}}
   (B_{h,k}+B_{g-h,n-k})\right).
\]
The usual unstable conventions \(F_{0,1}=x^{-2}\) and \(F_{0,2}=1/(x_1+x_2)\) both have valuation zero. This integer recursion gives:

| \(g\) | \(B_{g,1}\) | \(B_{g,2}\) | \(B_{g,3}\) | \(B_{g,4}\) | \(B_{g,5}\) |
|---:|---:|---:|---:|---:|---:|
| 13 | 2 | 4 | 4 | 5 | 6 |
| 14 | 2 | 4 | 5 | 5 | 6 |

In particular, for \((2,3,7,12,17)\), the double-factorial product has valuation \(13\), so the proposed normalized coefficient \(J_a\) **must vanish modulo \(5^7\)**. No Schur coefficient extraction is needed.

**Genus 21: DVV with an independent check.** The string and dilaton equations simplify each identified child exactly:
\[
\langle\tau_0\tau_2^5\tau_A\rangle_h
=\langle\tau_2^5\tau_{A-1}\rangle_h
+5(2h+3)\langle\tau_2^4\tau_A\rangle_h.
\]
This isolates the proposed split for \((h,A)=(10,24),(11,27)\). For the decisive cancellation test, the Liu–Xu recursion above is independent of the choice of DVV pivot: extract the **ordinary monomial coefficient** of the whole parent, with no factorial for repeated exponents. The split valuation alone does not determine that coefficient.

**Genus 42: use a KdV two-point density for marks already present.** An alternative to adjoining two dilatons is the classical Gel'fand–Dikii/KdV construction with \(\Omega_{7,7}=\partial_{t_7}^2F\), taking \(F=\sum_g\hbar^{2g}F_g\). In the normalization \(R_1=u\), construct the density from \(\partial_x\Omega_{7,7}=\partial_{t_7}R_8\) and \(\partial_{t_7}u=\partial_xR_8\). Both targets then admit the direct extraction
\[
I=(a-2)!\,b!\,[\hbar^{84}t_7^{a-2}t_{10}^{b}]
       \,\Omega_{7,7}[u]\big|_{x=0}.
\]
This uses the same two-time string solution but avoids division by the factor \(7^2\) in the dilaton multiplier. It is an independent exact test, not a valuation result for either tuple.
