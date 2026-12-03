REPORT:

Neither `answer_P` nor `answer_notP` is proved. The line of attack does exclude **every nonzero, divergence-free Schwartz profile of the exact balanced form**
\[
v(x,t)=(T-t)^{-1/2}U\!\left(\frac{x-x_0}{\sqrt{T-t}}\right)
\]
for admissible forcing. The exclusion is analytic. The maximum principle and the differential identity for the head function compiled in Lean; the pressure moment was not fully formalized.

**1. The force imposes a curl condition.** Write \(s=T-t\), \(y=(x-x_0)/\sqrt{s}\), and
\[
R_\nu=\tfrac12(U+y\cdot\nabla U)+(U\cdot\nabla)U-\nu\Delta U.
\]
Substitution into the momentum equation gives \(s^{-3/2}R_\nu(y)=f(x,t)-\nabla_xp(x,t)\). Taking the spatial curl introduces one more factor of \(s^{-1/2}\). Since \(x\mapsto y\) is onto,
\[
\|\operatorname{curl}_x f(\cdot,t)\|_\infty
=s^{-2}\|\operatorname{curl}_yR_\nu\|_\infty .
\]
Force admissibility at \(m=1,K=0\) bounds the left side uniformly for \(0<t<T\). Letting \(t\uparrow T\) gives \(\operatorname{curl}R_\nu=0\).

Thus \(R_\nu=-\nabla Q\) on the simply connected space \(\mathbb R^3\). Since \(R_\nu\) is Schwartz, \(Q\) can be normalized to be Schwartz too: \(Q(r\omega)\) has a limit along each ray by integrability of its radial derivative. Its oscillation on the radius-\(r\) sphere is at most \(\pi r\sup_{|y|=r}|R_\nu(y)|\), so all ray limits agree. After subtracting that limit, the radial tail integral bounds \(Q\) by every inverse power of \(r\); its positive-order derivatives already have this decay.

**2. The maximum principle fixes the sign.** Put
\[
b=U+y/2,\qquad q=Q-|y|^2/8,\qquad
H=q+|b|^2/2=Q+|U|^2/2+y\cdot U/2.
\]
The profile equation becomes \(\nu\Delta b=(b\cdot\nabla)b+\nabla q\). Since \(\operatorname{div}b=3/2\) is constant, taking divergence gives
\(\Delta q=-\sum_{i,j}\partial_i b_j\,\partial_j b_i\).
Expanding \(\Delta H\) and substituting the equation for \(\nu\Delta b\) cancels the transport and pressure-gradient terms, leaving
\[
(\nu\Delta-b\cdot\nabla)H
=\frac{\nu}{2}\sum_{i,j}(\partial_i b_j-\partial_j b_i)^2
=\nu|\operatorname{curl}U|^2\ge0.
\]

Here \(H\to0\) at infinity. If \(H(x_*)=h>0\), take a ball centered at zero with \(x_*\) inside and \(H\le h/2\) on its boundary. On this ball of radius \(r\), choose \(k>0\) with \(\nu k>\sup b_1\). Then \(\phi(y)=e^{k(y_1-r)}\) satisfies \(0<\phi\le1\) and
\[
(\nu\Delta-b\cdot\nabla)\phi=k(\nu k-b_1)\phi>0.
\]
The function \(H+(h/4)\phi\) exceeds \(h\) at \(x_*\) but is at most \(3h/4\) on the boundary. At its interior maximum its gradient vanishes and its Laplacian is nonpositive, contradicting its strictly positive drift-Laplacian. Hence \(H\le0\).

**3. The pressure moment gives the opposite sign.** Taking divergence of the equation for \(U\), using \(\operatorname{div}U=0\), gives
\[
\Delta Q=-\sum_{i,j}\partial_i\partial_j(U_iU_j).
\]
Test against \(w(y)=|y|^2/6\). Since \(\Delta w=1\) and \(\partial_i\partial_jw=\delta_{ij}/3\), two integrations by parts give
\[
\int Q=\int w\Delta Q
=-\sum_{i,j}\int U_iU_j\,\partial_i\partial_j w
=-\tfrac13\int |U|^2.
\]
All boundary terms vanish by the established Schwartz decay. Likewise \(y\cdot U=\operatorname{div}((|y|^2/2)U)\) has integral zero. Consequently
\[
0\ \ge\ \int H
=\left(-\tfrac13+\tfrac12\right)\int |U|^2
=\tfrac16\int |U|^2.
\]
Continuity forces \(U=0\). In particular, for every nonzero shape in this class, \(c_\nu(U):=\|\operatorname{curl}R_\nu\|_\infty\) is finite and **strictly positive**. Any force realizing that exact shape must have curl norm exactly \(c_\nu(U)(T-t)^{-2}\).

**Lean status.** Turns 7 and 8 contain the full proof scripts and both exited 0 without `sorry`. Turn 7 proved the unit-diffusion drift maximum principle on `EuclideanSpace ℝ (Fin 3)` for continuous, not necessarily globally bounded drift. Its concluding lemma was:

```lean
theorem pressure_moment_obstruction {H : X → ℝ} {b : X → X} {E : ℝ}
    (hH : ContDiff ℝ 2 H) (hb : Continuous b)
    (hdec : ∀ a : ℝ, 0 < a → ∃ R : ℝ, ∀ x : X, R ≤ ‖x‖ → H x ≤ a)
    (hsub : ∀ x, 0 ≤ driftTrace H x (b x))
    (hmoment : (∫ x, H x) = E / 6) : E ≤ 0 := by
  have hi : (∫ x, H x) ≤ 0 := integral_nonpos (drift_maximum hH hb hdec hsub)
  linarith
```

Turn 8 proved `BalancedHead.stationary_head_identity` with the following exact conclusion, from the component momentum equation `hm` and pressure Poisson equation `hp`:

```lean
theorem stationary_head_identity {q : X → ℝ} {b : I → X → ℝ}
    (hq : ContDiff ℝ 2 q) (hb : ∀ i, ContDiff ℝ 2 (b i)) (x : X)
    (hm : ∀ j, lap (b j) x = adv b (b j) x + pd j q x)
    (hp : lap q x = -(∑ i, ∑ j, pd i (b j) x * pd j (b i) x)) :
    (∑ i : I, fderiv ℝ (fderiv ℝ (head q b)) x (e i) (e i)) -
      fderiv ℝ (head q b) x (∑ i, b i x • e i) =
      (∑ i, ∑ j, (pd i (b j) x - pd j (b i) x)^2) / 2 := by
  rw [← lap_eq_hessian_trace (head_smooth hq hb)]
  have hadv : fderiv ℝ (head q b) x (∑ i, b i x • e i) = adv b (head q b) x := by
    simp [adv, pd, map_sum, smul_eq_mul]
  rw [hadv]
  have h0 := hm 0
  have h1 := hm 1
  have h2 := hm 2
  simp only [lap, adv, pd2_head hq hb, pd_head hq hb, Fin.sum_univ_three] at hp h0 h1 h2 ⊢
  linear_combination hp + b 0 x * h0 + b 1 x * h1 + b 2 x * h2
```

Turn 9 did **not** compile: the coordinate expansion in `dot_cont` and the final `integral_add` rewrite failed to match the goal functions. That attempt also assumed the pressure Fourier symbol rather than deriving it from the PDE. Thus `hmoment` remains a hypothesis in the checked obstruction, not a checked consequence of `NSGlobalSol`.

The line succeeds as an exact-profile exclusion. It does not show that a finite-time singularity must have a fixed Schwartz shape, so the contradiction neither proves global existence nor supplies data without a global solution.
