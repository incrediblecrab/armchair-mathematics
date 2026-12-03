REPORT:

Neither `answer_P` nor `answer_notP` was proved. The finite-deadline reduction works for the smooth Sobolev mild branch: **if the branch survives through \(2H\), it continues globally**, where \(H\) can be chosen from the data alone. The missing step is survival through that deadline.

**Infinite-interval restart cost.** Use \(\widehat g(\xi)=(2\pi)^{-3}\int e^{-ix\cdot\xi}g(x)\,dx\), \(W(g)=\int|\widehat g|\), and \(\chi(g)=\int|\widehat g(\xi)|/|\xi|\,d\xi\). For a restart at \(a\), put
\[
\|u\|_{X_a}=\left(\int_a^\infty W(u(t))^2\,dt\right)^{1/2},
\qquad k=(2\nu)^{-1/2}.
\]
The projected linear evolution \(L\) from \(v(a)\), including the subsequent forcing, satisfies
\[
\boxed{\ \|L\|_{X_a}\le k\left[\chi(v(a))+\int_a^\infty\chi(f(s))\,ds\right].\ }
\]

Indeed, for \(r>0\) the pulse \(K_{r,s}(t)=\mathbf1_{t>s}\,r e^{-\nu r^2(t-s)}\) has squared time norm \(1/(2\nu)\), independently of \(r,s\). On frequencies \(\xi\ne0\), take the positive measure
\[
d\mu(\xi,s)=
\frac{|\widehat{v(a)}(\xi)|}{|\xi|}\,d\xi\,\delta_a(ds)
+\mathbf1_{s>a}\frac{|\widehat f(\xi,s)|}{|\xi|}\,d\xi\,ds .
\]
The Fourier heat formula and the norm-one Leray projection give \(W(L(t))\le\int K_{|\xi|,s}(t)\,d\mu\) for \(t>a\). Squaring and applying Tonelli expresses the squared norm of this majorant as a double mixture of pulse inner products. Each inner product is at most \(k^2\) by Cauchy–Schwarz. Taking the square root gives \(k\mu(\mathrm{univ})\), exactly the claimed bound.

For the projected bilinear term, the divergence multiplier contributes at most \(|\xi|\), giving the same pulse. The Fourier convolution bound and time Cauchy–Schwarz therefore give
\[
\|\mathcal B(u,w)\|_{X_a}
\le k\int_a^\infty W(u(s))W(w(s))\,ds
\le k\|u\|_{X_a}\|w\|_{X_a}.
\]
Consequently the radius-\(2\|L\|_{X_a}\) ball gives a contraction if the bracket in the boxed bound is **strictly below \(\nu/2\)**: then \(4k\|L\|_{X_a}<1\). This extends the *same* branch by the overlap uniqueness and Sobolev continuation argument in the research log. Specifically, subdividing compact overlaps into intervals of small \(X\)-norm gives agreement there; the resulting finite integral of \(W(v)^2\) bounds each \(H^m\) norm by Gronwall on finite intervals, so the local Sobolev branch cannot end there.

**A deadline depending only on the data.** Write \(m=\|g\|_2\), \(d=\|\nabla g\|_2\), using the Hilbert–Schmidt norm for the spatial gradient. Splitting \(\chi\) at radius \(R\), Cauchy–Schwarz uses the two squared weight integrals \(4\pi R\) and \(4\pi/R\). Plancherel thus gives
\[
\chi(g)\le\frac{m\sqrt R+d/\sqrt R}{\sqrt2\,\pi}.
\]
Taking \(R=d/m\) gives \(\chi(g)\le C\sqrt{md}\), \(C=\sqrt2/\pi\). If either norm vanishes, \(g=0\) in \(L^2(\mathbb R^3)\).

For the force, use decay exponent \(6\) for jets of orders zero and one. Since \(1+|x|+t\) dominates both \(1+|x|\) and \(1+t\), each jet is bounded by a constant times \((1+t)^{-3}(1+|x|)^{-3}\). The spatial weight is in \(L^2\), and the spatial gradient norm is at most \(\sqrt3\) times the first jet’s operator norm. Hence there are data constants \(A,A_1\ge0\) with
\[
\|f(t)\|_2\le A(1+t)^{-3},\qquad
\|\nabla f(t)\|_2\le A_1(1+t)^{-3}.
\]
The split at \(R=1\) gives \(\chi(f(t))\le B(1+t)^{-3}\), \(B=(A+A_1)/(\sqrt2\,\pi)\). Its tail from \(a\ge0\) is at most \(B/[2(1+a)^2]\).

On the smooth Sobolev branch let \(E=\|v\|_2^2\), \(G=\|\nabla v\|_2^2\). Its energy identity is \(E'+2\nu G=2\langle v,f\rangle\): the nonlinear term integrates to zero by incompressibility and the projection removes the pressure. Dividing by \(2\sqrt{E+\varepsilon}\), integrating, and letting \(\varepsilon\downarrow0\) gives \(\|v(t)\|_2\le M:=\|u_0\|_2+A/2\). Integrating the identity again gives, on every interval of existence,
\[
\int_0^t G(s)\,ds\le D:=\frac{\|u_0\|_2^2+MA}{2\nu}.
\]
In particular, these budgets do not presume survival to the deadline.

If the branch exists through \(2H\), some \(a\in[H,2H]\) has \(G(a)\le D/H\), since the minimum of the continuous \(G\) there is at most its average. The restart bracket at that slice is at most
\[
C\sqrt M\,(D/H)^{1/4}+\frac{B}{2(1+H)^2}.
\]
Thus any \(H>0\) making this expression less than \(\nu/2\) suffices. One explicit choice is
\[
H=1+\max\left\{0,\frac{C^4M^2D}{(\nu/4)^4},\frac{2B}{\nu}\right\}.
\]
It gives \(C^4M^2D<(\nu/4)^4H\) and \(2B<\nu(1+H)^2\), so each cost is strictly below \(\nu/4\).

**Lean status.** The exact helper proof texts are in turn 5 (`pulse` through `infinite_restart_cost_sq`), turn 6 (`cubic_tail` through `deadline_certificate`), and turn 7 (`jetSize` through `exists_deadline_certificate`). Those declarations received no errors in those versions. In particular, the squared kernel-mixture estimate linking initial data and Duhamel forcing was submitted as:

```lean
theorem infinite_restart_cost_sq {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SFinite μ] {ν : ℝ} (hν : 0 < ν)
    {r s : α → ℝ} (hr : Measurable r) (hs : Measurable s) (hpos : ∀ x, 0 < r x) :
    (∫⁻ t : ℝ, (∫⁻ x, ENNReal.ofReal (pulse ν (r x) (s x) t) ∂μ)^2) ≤
      ENNReal.ofReal (1 / (2 * ν)) * (μ univ)^2 := by
  refine mixture_sq_bound μ (fun x t => ENNReal.ofReal (pulse ν (r x) (s x) t)) ?_ _ ?_
  · exact ENNReal.measurable_ofReal.comp (pulse_joint ν hr hs)
  intro x y
  obtain ⟨hi, hle⟩ := pulse_pair_integral hν (hpos x) (hpos y) (s x) (s y)
  let U := pulse ν (r x) (s x)
  let V := pulse ν (r y) (s y)
  have hu (t : ℝ) : 0 ≤ U t := pulse_nonneg (hpos x).le ν (s x) t
  have hv (t : ℝ) : 0 ≤ V t := pulse_nonneg (hpos y).le ν (s y) t
  calc
    _ = ∫⁻ t : ℝ, ENNReal.ofReal (U t * V t) :=
      lintegral_congr fun t => (ENNReal.ofReal_mul (hu t)).symm
    _ = ENNReal.ofReal (∫ t : ℝ, U t * V t) :=
      (ofReal_integral_eq_lintegral_ofReal hi
        (Filter.Eventually.of_forall fun t => mul_nonneg (hu t) (hv t))).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hle
```

No entire submission compiled cleanly. The supplied library failed before the new declarations: in this Mathlib, `eLpNorm_mono_ae` takes the measurability proof first, so `eLpNorm_mono_ae hmajor` is missing the existing argument `hfmeas`. The Fourier specialization, branch energy identity, and nonlinear continuation above are analytic arguments, not an end-to-end Lean theorem.

The line succeeds as a finite-time reduction but stops at a specific obstruction: the averaging interval must lie **inside** the smooth lifespan. The budgets provide no such lower bound on that lifespan. They neither construct a global witness for every admissible datum nor exclude one for any particular datum.
