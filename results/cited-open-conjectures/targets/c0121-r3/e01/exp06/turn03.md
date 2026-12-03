REPORT:

**The octagon triangle family cannot give a counterexample.** For every \(r,s,t\ge0\), the expansion of \(p_{14}^r p_{47}^s p_{17}^t\) in the specified seed is log-concave and unimodal in every coordinate direction. In the comparison seed \((14,47,17,13,46)\), it is a single monomial. This rules out the proposed family, not counterexamples to Question 8.2 in general.

**Exact computation.** For all 343 triples \(0\le r,s,t\le6\), all 294,294 nonzero \(A,B\) slices had interval support and passed all 1,521,352 interior log-concavity inequalities. A further 312 nonempty blocks with unequal powers as large as \(10^6\) passed 609,678 interior inequalities. Direct five-variable Ptolemy expansion independently matched the block formula term-for-term on four triples. For example, at \((r,s,t)=(4,2,1)\) and fixed \((B,C,X,Y)\) exponents \((-5,2,-4,-1)\), the \(A\)-slice is exactly
\[
A^{-4}(1+A)^4(28+6A),
\]
with coefficients \((28,118,192,148,52,6)\).

**Why the result holds for all powers.** Fix \(X^{-h}Y^{-k}\) and put \(d=k+t-h\). After removing \(A^{-r-t}B^{-s}(1+A)^h(1+B)^k\), the supplied Ptolemy sum is homogeneous of degree \(d\) in \(A,B\). Write it as \(\sum_\ell p_\ell A^\ell B^{d-\ell}\). Setting \(B=1\), factoring out \((1+x)^d\), and applying Vandermonde’s identity first to \(j\) and then to \(i\) gives
\[
P(x):=\sum_\ell p_\ell x^\ell
=(1+x)^d\sum_{\ell=0}^{\min(r,h)}
 \binom r\ell\binom{r+t-\ell}{h-\ell}\binom{s+\ell}{k}x^\ell .
\]

The key is that every nonzero \(P\) has **only real, nonpositive roots**, even when \(d<0\). To see this, write \(D^{[m]}=\frac1{m!}\frac{d^m}{dx^m}\) and first omit the factor \(\binom{s+\ell}{k}\) from the sum. The resulting polynomial is
\[
G(x)=x^h\left[D_z^{[r+t-h]}\bigl(z^t(1+z)^r\bigr)\right]_{z=1/x}.
\]
Differentiation preserves real nonpositive roots by Rolle’s theorem, as does reversing the coefficients. Restoring \(\binom{s+\ell}{k}\) gives \(x^{k-s}D^{[k]}(x^sG(x))\), with the same root property. Finally, when \(d<0\), division by \((1+x)^{-d}\) is exact because the original finite Ptolemy sum is polynomial in \(x\); it only removes roots at \(-1\). Thus \((p_\ell)\) is log-concave with interval support.

For a fixed \(B\)-exponent \(b\) **before the monomial shift**, the \(A\)-slice multiplies \(p_\ell\) pointwise by \(\binom{k}{b-d+\ell}\), then convolves with the coefficients of \((1+A)^h\). Both operations preserve log-concavity with interval support. The \(B\)-slices work the same way, using \(\binom{h}{a-\ell}\), reversing the index, and convolving with \((1+B)^k\). Hence every such slice is also unimodal. No direction is missed: \(\alpha_C+\alpha_X-\alpha_Y=-t\), so fixing all but one exponent in any of the \(C,X,Y\) directions leaves at most one nonzero coefficient.
