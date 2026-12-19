I know no explicit counterexample. The closest family I can certify from memory attains deficit **exactly 3**. The most useful literature lead is **symmetric 3-resilient Boolean functions**: a nontrivial example would be a counterexample, not merely an analogy.

Indeed, set \(g(x)=f(x)\mathbin{\oplus}(|x|\bmod 2)\). Multiplying the sign function \((-1)^f\) by parity sends Walsh level \(j\) to level \(n-j\). Thus \(\deg_{\mathbb R}f\le n-4\) exactly when \(g\) is balanced and correlation-immune through order 3. The classical spectral reference is Xiao and Massey (1988). For symmetric \(g\) with profile \(G\), there is an exact integer test: fixing three input bits with \(i\) ones must leave a balanced function, so
\[
\sum_{k=0}^{n-3}\binom{n-3}{k}(-1)^{G(k+i)}=0
\qquad(i=0,1,2,3).
\]
Parity and its complement must be excluded: they give constant \(f\). An *unbalanced* correlation-immune construction does not suffice either.

1. **Five weights: the square family and a product test.** On \(N=4t^2-1\), \(t\ge2\), select \(k,k+1,N-k-1,N-k\), where \(k=2t^2-t-1\). Reflection kills the even centered moments, and \((N-2k)\binom Nk=(N-2k-2)\binom N{k+1}\) kills the first. The centered cubic does not cancel because the two distances from the center differ. For example, \(N=15\), support \(\{5,6,9,10\}\), gives the exact raw moments \((0,0,0,60060)\). For the proposed five-weight extension, classical Lagrange interpolation gives an independent test: ordered weights \(s_0<\cdots<s_4\) work **iff** their parities alternate and \(\binom n{s_i}\prod_{j\ne i}|s_i-s_j|\) is independent of \(i\). This follows because the four-row Vandermonde matrix has kernel spanned by \(1/\prod_{j\ne i}(s_i-s_j)\). It tests the actual masses, which interlacing alone cannot do.

2. **Coset masks: use Lucas’s theorem as an independent sieve.** The quadratic-residue indicator is the order-two prototype for the proposed order-24 construction; neither gives integer cancellation just from cancellation in the construction field. For a different odd prime \(q\) just *below* \(n\), write \(n=q+r<2q\). Lucas’s theorem gives
   \[
   M_j\equiv\sum_{i=0}^{r}(-1)^i\binom ri i^j\,[F(i)-F(q+i)]\pmod q.
   \]
   Thus just \(r+1\) pairs of mask values give four rejection tests, without constructing a large binomial coefficient. Passing is not a certificate.

3. **Periodic cores: the roots-of-unity filter rules out an unchanged template.** For a full parity-balanced period-4 or period-6 mask, the parity Fourier mode is absent and the constant mode contributes zero to all four moments. At most four other modes \(z\) remain. In falling-factorial moment \(j\), their contributions, after dividing by \((n)_j\), are proportional to \((1-z)^n[-z/(1-z)]^j\). The nodes \(-z/(1-z)\) are distinct, so the four moment equations form a Vandermonde system and force every remaining Fourier coefficient to vanish. Consequently **any nonconstant hit in the tail search must change at least one tail bit**. This excludes the full templates, not their independently decoded completions.

These are memory-based leads and exact deductions, not a search of the proposed ranges. They leave the conjecture intact but do not establish it.
