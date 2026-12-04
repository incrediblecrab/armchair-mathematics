REPORT:

**\(\kappa=0\) is the strongest unconditional density bound verified here.** Turn 5 compiled without `sorry`; the axiom audit for `Problem.answer` returned exactly `propext`, `Classical.choice`, and `Quot.sound`. With the definitions unchanged, the theorem is:

```lean
theorem answer (κ : ℝ) (hκ : κ = 0) : SimpleCriticalLowerDensityAtLeast κ :=
  density_of_nonpos (le_of_eq hκ)
```

This holds at every height, not just eventually: for \(\varepsilon>0\), both counts are nonnegative, so \(-\varepsilon N(T)\le 0\le N_0^*(T)\).

**The pairwise pole cancellation and its mixed derivative both compiled.** Write \(A=\log u\), \(B=\log v\), \(z=\alpha+\beta\), and \(\ell=L-A-B\). The extension used in `PairPole.diagonal` is
\[
D(\alpha,\beta)=\int_0^\ell e^{-\alpha(A+r)-\beta(B+r)}\,dr.
\]
The compiled quotient theorem, with the complex powers in the original numerator, is:

```lean
theorem pair_quotient {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (L : ℝ)
    {α β : ℂ} (hz : α + β ≠ 0) :
    ((u : ℂ)^(-α) * (v : ℂ)^(-β) -
      Complex.exp (-(L : ℂ)*(α+β)) * ((u : ℂ)^β * (v : ℂ)^α)) / (α+β) =
      diagonal (Real.log u) (Real.log v) (L - Real.log (u*v)) α β := by
  rw [product_eq hu hv, product_eq hu hv, Real.log_mul hu.ne' hv.ne']
  simpa only [sub_eq_add_neg, neg_mul] using cancellation (Real.log u) (Real.log v) L hz
```

Indeed, the integrand \(W(r)\) satisfies \(W'(r)=-zW(r)\), with \(W(0)=u^{-\alpha}v^{-\beta}\) and \(W(\ell)=e^{-Lz}u^\beta v^\alpha\). Integration yields \(zD=W(0)-W(\ell)\). `PairPole.jointly_analytic` proves joint analyticity by factoring \(D=e^{-\alpha A-\beta B}J(\alpha+\beta)\), where \(J(z)=\int_0^\ell e^{-zr}\,dr\) is entire by differentiation on the finite interval. Since \(J(0)=\ell\), `PairPole.on_hyperplane` gives \(D(\alpha,-\alpha)=\ell e^{-\alpha A+\alpha B}\), without evaluating a division by zero.

The requested derivative is:

```lean
theorem mixed_at_zero (A B ℓ : ℝ) (d : ℂ) :
    ShiftCauchy.mixed d (fun p => diagonal A B ℓ p.1 p.2) 0 0 =
      ∫ r : ℝ in 0..ℓ, (1 - d * ((A : ℂ) + r)) * (1 - d * ((B : ℂ) + r)) := by
  simpa [wave] using mixed_eq A B ℓ d 0 0
```

Each affine derivative contributes its respective factor \(1-d(B+r)\) or \(1-d(A+r)\). The proof passes both derivatives through the integral using continuity on a compact shift disk times the integration interval. `PairPole.reduced_pair_length` also verifies the cutoff for the actual gcd-reduced integers: \(u=k/\gcd(h,k)\le k\) and \(v=h/\gcd(h,k)\le h\), so \(\log(uv)\le(998/1000)\log T\). With \(t\ge T>0\) and \(L=\log(t/(2\pi))\), this gives \(\ell\ge(2/1000)\log T-\log(2\pi)\).

**What remains.** `PairPole.dslope_bound` gives a way to control the exact dual-factor error: if \(E\) is analytic and bounded by \(M\) on the closed disk of radius \(2R\), \(R>0\), then its extended divided difference between any two points of the radius-\(R\) disk is bounded by \(M/R\). This follows from Cauchy’s derivative bound on radius-\(R\) disks and the mean-value inequality on the segment. If \(E(-\alpha)=0\), `PairPole.dslope_eq_dual_quotient` identifies that divided difference with \(E(\beta)/(\alpha+\beta)\) off the hyperplane. I did not verify these hypotheses for the actual dual-factor error, estimate the remaining regular zeta terms after summation, or derive the simple-zero counting inequality from the moment. The cancellation therefore resolves the local singularity, but does not establish a positive \(\kappa\).
