**The unconditional Lean bound I can give is \(\kappa=0\).** A much stronger literature benchmark for the *same numerator* is Bui–Conrey–Young’s \(40.58\%\) of all zeros simple and on the critical line. Pratt–Robles–Zaharescu–Zeindler subsequently obtained more than \(40.7\%\) for simple critical-line zeros; their larger \(5/12\) bound is for critical-line zeros without the simplicity requirement. I do not have a Lean proof of either positive bound.

With every definition unchanged, this replaces the template and needs no supplementary lemma:

```lean
theorem answer (κ : ℝ) (hκ : κ = 0) : SimpleCriticalLowerDensityAtLeast κ := by
  intro ε hε
  apply Filter.Eventually.of_forall
  intro T
  have hκε : κ - ε ≤ 0 := sub_nonpos.mpr ((le_of_eq hκ).trans hε.le)
  have hmul : (κ - ε) * (zeroCount T : ℝ) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hκε (Nat.cast_nonneg _)
  exact hmul.trans (Nat.cast_nonneg _)
```

**1. Analytic-order selector.** The relevant classical tools are local holomorphic factorization and the Poisson–Jensen formula (equivalently, the zero-counting measure \((2\pi)^{-1}\Delta\log|f|\)). I do not know a published zeta-density estimate for the proposed second difference. The finite-window identity, however, has a direct proof that does not require Jensen. At a real point of order \(m\), let \(d=(m-k)_+\). Every \(F^{(j)}\), \(j\le k\), is divisible as a germ by \((z-r)^d\), and the quotient for \(j=\min(k,m)\) is nonzero at \(r\). After removing \((z-r)^{2d}\) from \(A_k\), its value at \(r\) is therefore a **strictly positive sum of squared moduli**. This gives order \(2d\), including when \(m<k\). Consequently \(A_0A_2/A_1^2\), as a meromorphic germ, has order two at a simple real zero and order zero at every other real point.

For a fixed compact interval with nonzero endpoints, remove those order-two factors. The remaining quotient is holomorphic and nonvanishing on a neighborhood of the interval, so its log modulus contributes \(O(h^2)\) to the integrated symmetric difference. Each removed factor \(z-r\) contributes \(2\pi h+O(h^2)\): write \(\log(1+h^2/x^2)=\int_0^h 2y/(x^2+y^2)\,dy\) almost everywhere and apply Tonelli. The inner integral over the real line is \(2\pi\); the tails omitted by the finite window are \(O(h^2)\) since \(r\) is interior. This justifies the proposed \(4\pi h\) normalization. **The missing estimate is uniformity as the window grows:** the neighborhood free of off-axis zeros and poles can shrink with \(T\).

**2. Band-limited moments.** The construction is the sinc-squared/triangle Fourier-transform pair, or equivalently Plancherel for translates of an interval indicator. With angular frequency, \(\widehat K(\xi)=2\pi X(1-X|\xi|)_+\). For \(1\le m<n\le X\), \(\log(n/m)=\int_m^n dx/x>(n-m)/n\ge1/X\), proving exact diagonality for every translate. For the unweighted window there is already a stronger classical benchmark: the **Montgomery–Vaughan mean-value theorem** gives \((T+O(X))\sum_{n\le X}|a_n|^2\) for the integral over \([T,2T]\). The sinc proof is attractive for formalization because it needs no Hilbert inequality. In either version, \(X\) must bound the length **after multiplying out** the Dirichlet polynomials. It does not bound the dual term or the remainder of an approximate functional equation.

**3. Denominator.** The closest precedent is **Backlund’s argument estimate** in the classical proof of the Riemann–von Mangoldt formula, treated in Titchmarsh’s *The Theory of the Riemann Zeta-function*. The proposed eta variant has the right constants: pairing terms gives \(|\eta(s)|\le |s|/\Re s\), and \(\sum_{n\ge2}n^{-2}\le 1/4+\int_2^\infty x^{-2}\,dx=3/4\) gives \(G_t(2)\ge1/4\). Jensen with the stated radii thus gives \(B\log(7/6)\le\log(16(|t|+4))\). Between consecutive real-part crossings, a nonvanishing curve stays in one half-plane, so its argument increment is at most \(\pi\) in absolute value. Heights with \(\cos(t\log2)<0\) occur with bounded gaps and can avoid zero ordinates; monotonicity of \(N(T)\) then lets one bracket arbitrary heights after the rectangle argument and Stirling estimate.

For a **positive** formal bound, the most directly relevant precedent remains the Levinson–Conrey mollifier method and its simple-zero refinement. The key distinction is concrete: an auxiliary function \(a\zeta+b\zeta'\) vanishes at every multiple zero, so a critical-line zero certified *not* to be its zero is simple. The substantial analytic input is a mollified mean-square estimate strong enough to certify a positive proportion of such zeros. Neither the finite-window selector nor the denominator bound supplies that estimate.
