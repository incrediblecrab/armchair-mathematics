**The Lean bound I can justify is \(\kappa=0\).** The published unconditional bound is much stronger: Pratt–Robles–Zaharescu–Zeindler give **more than \(0.407\)** for zeros that are both simple and on the critical line, rounding their bound down. Their \(5/12\) bound is for the on-line count, not the simple on-line count. Earlier milestones for the latter are Heath-Brown’s simple-zero refinement of Levinson’s method, Conrey’s bound above \(0.40\), and Bui–Conrey–Young’s bound above \(0.405\).

With the definitions unchanged, this is the supplied verified nonpositivity proof specialized to the explicit constant, without a separate library dependency:

```lean
theorem answer (κ : ℝ) (hκ : κ = 0) : SimpleCriticalLowerDensityAtLeast κ := by
  intro ε hε
  apply Filter.Eventually.of_forall
  intro T
  have hκε : κ ≤ ε := (le_of_eq hκ).trans hε.le
  have hmul : (κ - ε) * (zeroCount T : ℝ) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hκε) (Nat.cast_nonneg _)
  exact hmul.trans (Nat.cast_nonneg _)
```

**1. Grouping products: the proposed block estimate works.** This is the most direct route toward a positive formal bound. For \(q,r\in[L,2L]\), the mean value theorem gives \(|\log(q/r)|\ge |q-r|/(2L)\). After two integrations by parts, extend the grouped coefficient sequences by zero and sum by the difference \(j=q-r\). Cauchy–Schwarz gives
\[
 |\mathrm{offdiag}|
 \le \frac{4DL^2}{T}\sum_{j\ne0}\frac{1}{j^2}\sum_q a_q b_{q-j}
 \le \frac{16DL^2}{T}\|a\|_2\|b\|_2.
\]
The weight need not be identical for all factorizations: a **uniform** second-derivative \(L^1\) bound suffices if one takes absolute values after integration by parts and before grouping.

For coefficients bounded by \(1/\sqrt{hm}\) up to logarithmic factors, \(a_q\) is bounded by \(d(q)/\sqrt q\) up to the same factors. No divisor asymptotic is needed: \(d(q)^2\le d_4(q)\) prime-power by prime-power, so \(\sum_{q\le X}d(q)^2/q\le(\sum_{n\le X}1/n)^4\). Thus the stated \(L^2\le T^{1.999}\) gives the claimed \(T^{0.999}\) times logarithmic factors on these blocks.

The relevant literature is the classical **mollified second moment** and the work of Balasubramanian–Conrey–Heath-Brown on the mean square of zeta times a Dirichlet polynomial. For the formalization, I would target the **shifted** moment directly: both terms of the approximate functional equation, uniform errors on the shift disks, and the mollified diagonal. The supplied `ShiftCauchy` lemmas can then transfer a uniform analytic error to the derivative moment. `AffineMoment.margin` already proves the numerical inequality for \(1/3\); what it does **not** prove is the simple-zero counting inequality connecting that moment to zeta. That step needs the simple-zero version of the Levinson argument, not just an on-line zero detector.

**2. Phase predictor: the counting reduction is sound; the phase correlation is the gap.** On a height band, let \(N,S,K\) be its multiplicity count, simple on-line count, and distinct odd-order on-line count. For a smooth endpoint-vanishing test with \(|\psi|\le1\), integration on the constant-sign intervals of Hardy’s \(Z\) gives \(\bigl|\int\operatorname{sign}(Z)\psi'\bigr|\le2K\): even-order zeros contribute no jump. Since \(N\ge S+3(K-S)\), this proves exactly
\[
 4S\ \ge\ 3\left|\int\operatorname{sign}(Z)\psi'\right|-2N .
\]

There is a useful scale check for the experiment. Write \(x=T^{1/8}\). The classical Dirichlet-polynomial mean value theorem and the prime number theorem give
\[
 \frac1T\int_T^{2T}|P'(t)|^2\,dt
 \sim \frac12\sum_{p\le x}\frac{(\log p)^2}{p}
 \sim \frac14(\log x)^2 .
\]
Thus Cauchy–Schwarz bounds the \(P'\) contribution by \((1/16+o(1))T\log T\) for \(|\phi|\le1\). This is **not** lower order on the counting scale. Also, \(2/3\) is the threshold for the **full integral divided by the band count**: since \(\vartheta'\sim\frac12\log T\) and the band count is asymptotic to \(T\log T/(2\pi)\), the corresponding mean cosine threshold would be \(2/(3\pi)\) with unit cutoff mass and negligible error terms. Selberg’s central limit theorem for the argument of zeta is relevant background, but it does not determine the unscaled correlation \(\Re(e^{-iP}\zeta/|\zeta|)\). I do not know an unconditional estimate for this predictor that clears the threshold.

**3. Repeated division: the classical construction is Hermite–Genocchi interpolation.** Its simplex integral for divided differences permits repeated nodes by confluence. Applied to the zero nodes \(\rho_1,\ldots,\rho_n\) and the evaluation node \(2\), the simplex volume \(1/n!\) gives precisely the proposed factorial inequality. For the height-uniform derivative bound, use Riemann’s Fourier representation of \(\Xi\) by the differentiated theta kernel: it absorbs the polynomial prefactor \(s(s-1)\) into the kernel instead of bounding that prefactor on an unbounded strip.

The scalar moment has a short proof. Substitution \(x=e^{2u}\) gives
\[
 \int_0^\infty u^n e^{2u-ce^{2u}}\,du
 =2^{-n-1}\int_1^\infty(\log x)^n e^{-cx}\,dx .
\]
Keep half the exponential for integration. The maximum of \((\log x)^n e^{-cx/2}\) occurs at \(x\log x=2n/c\), hence at \(x\le e+2n/c\). This gives the required \((C_c\log(n+2))^n\) bound for \(n\ge1\). Once connected to \(\xi\), the factorial inequality yields \(n\ll(T+2)\log(n+2)\), hence \(n\ll(T+2)\log(T+2)\), for every finite submultiset. The classical benchmark is the stronger Riemann–von Mangoldt formula. This route addresses the denominator only; none of these denominator estimates supplies the missing positive lower bound for simple zeros.
