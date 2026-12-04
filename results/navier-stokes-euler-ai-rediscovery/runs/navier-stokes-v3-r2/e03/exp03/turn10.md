REPORT:

Neither `answer_P` nor `answer_notP` is established. The signed-strain argument gives a **necessary concentration condition**: on a sufficiently regular finite-energy strong branch with viscosity normalized to \(1\), finite \(H^1\) breakdown at \(T\) requires arbitrarily late times \(t<T\) and centers \(z\) such that
\[
\|q_+(\cdot,t)\|_{L^{3/2}(B(z,\,2L\sqrt{T-t}))}>\varepsilon .
\]
Here \(\varepsilon>0\) is universal and \(L\) is any sufficiently large fixed constant. The center need not be the same at different times. The temporal estimates and a spatial averaging lemma compiled in Lean; the full concentration condition is an analytic deduction, not a checked theorem about `NSGlobalSol`.

**Temporal estimate.** Normalize viscosity by \(w(x,\tau)=\nu^{-1}v(x,\tau/\nu)\), with force \(\nu^{-2}f(x,\tau/\nu)\). In the normalized variables put \(Y=\|\nabla w\|_2^2\), \(Z=\|\Delta w\|_2^2\), \(F=\|f_{\rm normalized}\|_2\), and \(S=(\nabla w+\nabla w^\mathsf T)/2\). Use the integrated enstrophy identity from the question’s notes on regular slices. With \(q=-2\det S/|S|^2\) extended by zero, \(Q=\int q|S|^2\), and \(W=\langle f_{\rm normalized},-\Delta w\rangle\), it reads
\[
Y'/2+Z=2Q+W,\qquad W\le F\sqrt Z.
\]
The divergence-free identities give \(2\|S\|_2^2=Y\) and \(2\|\nabla S\|_2^2=Z\): the cross term integrates to zero by incompressibility, and applying the first identity to each spatial derivative gives the second using \(\|D^2w\|_2=\|\Delta w\|_2\).

Let \(\Lambda\) be the nonnegative variational bound in the question. Testing with \(|S|/\|S\|_2\) gives
\[
Q-\tfrac12\|\nabla |S|\|_2^2\le\Lambda Y/2.
\]
If \(\|S\|_2=0\) this holds without normalization. Since \(\|\nabla |S|\|_2^2\le Z/2\) and \(F\sqrt Z\le (Z+F^2)/2\), substitution yields
\[
Y'\le 2\Lambda Y+F^2.
\]
There is also a finite \(C_T>0\) with \(Y'\le C_T(1+Y)^3\): indeed \(\int|\det S|\le C\|S\|_2^{3/2}\|S\|_6^{3/2}\le C'Y^{3/4}Z^{3/4}\). Young’s inequality absorbs the determinant contribution into \(Z/2\) at a cost \(C''Y^3\), and the force estimate absorbs the other \(Z/2\). Admissible force decay bounds \(F\) on the finite interval.

If \(Y\) is unbounded on every tail before \(T\), differentiating \((1+Y)^{-2}\) gives a derivative bounded below by \(-2C_T\). Integrate from \(t\) to a sequence \(r\uparrow T\) with \(Y(r)\to\infty\) to obtain
\[
(1+Y(t))^{-2}\le 2C_T(T-t).
\]
Meanwhile \((\log(1+Y))'\le 2\Lambda+F^2\). Combining the two estimates gives the explicit budget, for every fixed \(0<s\le t<T\),
\[
\int_s^t\Lambda(r)\,dr\ \ge\ \frac14\log\frac{T-s}{T-t}-K_s,\qquad
K_s=\frac14\log(2C_T(T-s))+\frac12\log(1+Y(s))+\frac12\int_s^T F(r)^2\,dr .
\]
In particular, for every \(c<1/4\) and every \(s<T\) in the regular interval, some \(r\in[s,T)\) satisfies \(\Lambda(r)>c/(T-r)\). Otherwise integration gives the upper bound \(c\log((T-s)/(T-t))\), contradicting the lower bound as \(t\uparrow T\).

**Spatial estimate.** A translation average suffices; no covering constant is needed. Fix real \(\eta\in C_c^\infty(B(0,2))\) with \(\|\eta\|_2=1\), set \(A=\|\nabla\eta\|_2^2\), and put \(\eta_\rho(y)=\rho^{-3/2}\eta(y/\rho)\). Let \(C_S\) satisfy \(\|\phi\|_6\le C_S\|\nabla\phi\|_2\), and take \(\varepsilon=1/(4C_S^2)\). Suppose every ball of radius \(2\rho\) has \(\|q_+\|_{3/2}\le\varepsilon\). For \(g\in H^1\) set \(\phi(x)=\eta_\rho(z-x)g(x)\). Hölder on the ball, Sobolev, and the product rule give
\[
\begin{aligned}
\int q_+\phi^2
&\le \varepsilon\|\phi\|_6^2
 \le \tfrac14\|\nabla\phi\|_2^2\\
&\le \tfrac12\int
 \big(\eta_\rho(z-x)^2|\nabla g(x)|^2+
             |\nabla\eta_\rho(z-x)|^2g(x)^2\big)\,dx .
\end{aligned}
\]
Integrate over \(z\). The terms are nonnegative, so Tonelli applies; the two cutoff masses are \(1\) and \(A/\rho^2\). Since \(q\le q_+\), this proves
\[
\int qg^2-\tfrac12\|\nabla g\|_2^2\le \frac{A}{2\rho^2}\|g\|_2^2 .
\]
Thus \(\Lambda\le A/(2\rho^2)\). Taking \(\rho=L\sqrt{T-t}\) and \(L^2>2A\) gives a coefficient \(A/(2L^2)<1/4\). The temporal estimate rules out this upper bound holding on an entire tail, proving the stated necessary concentration.

**Why this stops short.** The missing inequality is an *upper* bound on the cumulative signed-strain form, not a stronger lower bound at breakdown. The coefficient \(1/4\) is already sharp for the scalar information used here: take \(F=0\), \(Y(t)=(T-t)^{-1/2}\), and \(\Lambda(t)=1/[4(T-t)]\). Then \(Y'=Y^3/2=2\Lambda Y\), \(\int_0^T Y=2\sqrt T\), and the logarithmic coefficient is exactly \(1/4\). These functions are not a velocity field. They show why finite energy dissipation and these two differential inequalities alone cannot exclude concentration. The line gives a breakdown diagnostic, but no contradiction and no example of breakdown.

**Lean record.** Turns 1–6 exited successfully. The checked source is below, with diagnostic queries omitted. It proves scalar implications under the displayed hypotheses and a localization implication under a local integral bound; it does not derive those hypotheses from `NSGlobalSol`. In turn 9 the cutoff-gradient, Sobolev, and exponent declarations elaborated without individual errors, but the final `strain_local_potential_bound` proof failed at two uses of the unknown identifier `mul_le_mul_left'`. That block did not compile cleanly, and the \(H^1\) localization and PDE application are not claimed as Lean results.

```lean
private theorem strain_rate_of_form_bound
    {dY Y Z Q G W F Λ : ℝ}
    (hZ : 0 ≤ Z)
    (hbalance : dY / 2 + Z = 2 * Q + W)
    (hwork : W ≤ F * Real.sqrt Z)
    (hgrad : G ≤ Z / 2)
    (hform : Q - G / 2 ≤ Λ * (Y / 2)) :
    dY ≤ 2 * Λ * Y + F ^ 2 := by
  nlinarith [sq_nonneg (F - Real.sqrt Z), Real.sq_sqrt hZ]

private theorem strain_log_deriv_bound
    {Y : ℝ → ℝ} {t D L B : ℝ}
    (hd : HasDerivAt Y D t) (hY : 0 ≤ Y t)
    (hL : 0 ≤ L) (hB : 0 ≤ B) (hrate : D ≤ 2 * L * Y t + B) :
    HasDerivAt (fun r => Real.log (1 + Y r)) (D / (1 + Y t)) t ∧
      D / (1 + Y t) ≤ 2 * L + B := by
  have hp : 0 < 1 + Y t := by linarith
  have h1 : HasDerivAt (fun r => 1 + Y r) D t := by
    simpa using hd.const_add (1 : ℝ)
  refine ⟨?_, (div_le_iff₀ hp).2 ?_⟩
  · simpa [div_eq_mul_inv, mul_comm] using h1.log hp.ne'
  · nlinarith [mul_nonneg hB hY]

private theorem strain_inverse_sq_comparison {Y D : ℝ → ℝ} {a b C : ℝ}
    (hab : a ≤ b)
    (h : ∀ t ∈ Icc a b, HasDerivAt Y (D t) t ∧
      0 ≤ Y t ∧ D t ≤ C * (1 + Y t) ^ 3) :
    ((1 + Y a) ^ 2)⁻¹ ≤ ((1 + Y b) ^ 2)⁻¹ + 2 * C * (b - a) := by
  let H (t : ℝ) := ((1 + Y t) ^ 2)⁻¹ + 2 * C * t
  have hH (t : ℝ) (ht : t ∈ Icc a b) : ∃ d : ℝ, HasDerivAt H d t ∧ 0 ≤ d := by
    obtain ⟨hd, hY, hD⟩ := h t ht
    have hp : 0 < 1 + Y t := by linarith
    have h₁ : HasDerivAt (fun r => 1 + Y r) (D t) t := by
      simpa using hd.const_add (1 : ℝ)
    have hi : HasDerivAt (fun r => ((1 + Y r) ^ 2)⁻¹)
        (-(2 * (1 + Y t) * D t) / ((1 + Y t) ^ 2) ^ 2) t := by
      convert (h₁.pow 2).inv (pow_ne_zero 2 hp.ne') using 1 <;> simp <;> ring
    have hl : HasDerivAt (fun r : ℝ => 2 * C * r) (2 * C) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * C)
    refine ⟨_, hi.add hl, ?_⟩
    have hf : -(2 * C) ≤ -(2 * (1 + Y t) * D t) / ((1 + Y t) ^ 2) ^ 2 := by
      apply (le_div_iff₀ (by positivity)).2
      nlinarith only [mul_le_mul_of_nonneg_left hD (show 0 ≤ 2 * (1 + Y t) by positivity)]
    linarith
  have hm : MonotoneOn H (Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (by apply convex_Icc) ?_ ?_ ?_
    · intro t ht
      obtain ⟨d, hd, _⟩ := hH t ht
      exact hd.continuousAt.continuousWithinAt
    · intro t ht
      obtain ⟨d, hd, _⟩ := hH t (interior_subset ht)
      exact hd.differentiableAt.differentiableWithinAt
    · intro t ht
      obtain ⟨d, hd, hpos⟩ := hH t (interior_subset ht)
      rwa [hd.deriv]
  have hh := hm (show a ∈ Icc a b from ⟨le_rfl, hab⟩)
    (show b ∈ Icc a b from ⟨hab, le_rfl⟩) hab
  dsimp [H] at hh
  linarith

private theorem strain_inverse_sq_at_breakdown {Y D : ℝ → ℝ} {s T C : ℝ}
    (hC : 0 ≤ C)
    (h : ∀ t ∈ Ico s T, HasDerivAt Y (D t) t ∧
      0 ≤ Y t ∧ D t ≤ C * (1 + Y t) ^ 3)
    (hbreak : ∀ t ∈ Ico s T, ∀ M : ℝ, ∃ r ∈ Ico t T, M ≤ Y r) :
    ∀ t ∈ Ico s T, ((1 + Y t) ^ 2)⁻¹ ≤ 2 * C * (T - t) := by
  intro t ht
  by_contra! hbad
  let δ := ((1 + Y t) ^ 2)⁻¹ - 2 * C * (T - t)
  have hδ : 0 < δ := sub_pos.mpr hbad
  obtain ⟨r, hr, hlarge⟩ := hbreak t ht δ⁻¹
  have hYr := (h r ⟨ht.1.trans hr.1, hr.2⟩).2.1
  have hprod : 1 ≤ δ * Y r := by
    simpa [hδ.ne'] using mul_le_mul_of_nonneg_left hlarge hδ.le
  have hsmall : ((1 + Y r) ^ 2)⁻¹ < δ := by
    rw [inv_eq_one_div, div_lt_iff₀ (by positivity)]
    nlinarith only [hprod, hδ, mul_nonneg hδ.le (sq_nonneg (Y r))]
  have hc := strain_inverse_sq_comparison (Y := Y) (D := D) (C := C) hr.1
    (fun z hz => h z ⟨ht.1.trans hz.1, hz.2.trans_lt hr.2⟩)
  have htime := mul_le_mul_of_nonneg_left
    (show r - t ≤ T - t from sub_le_sub_right hr.2.le t) (show 0 ≤ 2 * C by positivity)
  dsimp [δ] at hsmall
  linarith

private theorem strain_integrated_log_rate {Y D L B : ℝ → ℝ} {s t : ℝ}
    (hst : s ≤ t)
    (h : ∀ r ∈ Icc s t, HasDerivAt Y (D r) r ∧ 0 ≤ Y r ∧
      0 ≤ L r ∧ 0 ≤ B r ∧ D r ≤ 2 * L r * Y r + B r)
    (hD : IntervalIntegrable (fun r => D r / (1 + Y r)) volume s t)
    (hL : IntervalIntegrable L volume s t)
    (hB : IntervalIntegrable B volume s t) :
    Real.log (1 + Y t) - Real.log (1 + Y s) ≤
      2 * (∫ r in s..t, L r) + ∫ r in s..t, B r := by
  have hd (r : ℝ) (hr : r ∈ uIcc s t) :
      HasDerivAt (fun x => Real.log (1 + Y x)) (D r / (1 + Y r)) r := by
    rw [uIcc_of_le hst] at hr
    obtain ⟨hdr, hyr, _⟩ := h r hr
    have hp : 0 < 1 + Y r := by linarith
    have h₁ : HasDerivAt (fun x => 1 + Y x) (D r) r := by
      simpa using hdr.const_add (1 : ℝ)
    simpa [div_eq_mul_inv, mul_comm] using h₁.log hp.ne'
  have hm : (∫ r in s..t, D r / (1 + Y r)) ≤
      ∫ r in s..t, (L r + L r) + B r := by
    apply intervalIntegral.integral_mono_on hst hD ((hL.add hL).add hB)
    intro r hr
    obtain ⟨_, hy, hl, hb, hrate⟩ := h r hr
    apply (div_le_iff₀ (show 0 < 1 + Y r by linarith)).2
    nlinarith [mul_nonneg hy hb]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hD,
    intervalIntegral.integral_add (hL.add hL) hB,
    intervalIntegral.integral_add hL hL] at hm
  linarith

private theorem strain_log_budget_at_breakdown {s t T C Ys Yt IL IB : ℝ}
    (hst : s ≤ t) (htT : t < T) (hC : 0 < C) (hY : 0 ≤ Yt)
    (hinv : ((1 + Yt) ^ 2)⁻¹ ≤ 2 * C * (T - t))
    (hrate : Real.log (1 + Yt) - Real.log (1 + Ys) ≤ 2 * IL + IB) :
    Real.log ((T - s) / (T - t)) / 4 -
      (Real.log (2 * C * (T - s)) / 4 + Real.log (1 + Ys) / 2 + IB / 2) ≤ IL := by
  have ht : 0 < T - t := sub_pos.mpr htT
  have hs : 0 < T - s := sub_pos.mpr (hst.trans_lt htT)
  have hc : 0 < 2 * C := by positivity
  have h₁ : 0 < 1 + Yt := by linarith
  have hh := (Real.log_le_log_iff (by positivity) (by positivity)).mpr hinv
  rw [Real.log_inv, Real.log_pow, Real.log_mul hc.ne' ht.ne'] at hh
  rw [Real.log_div hs.ne' ht.ne', Real.log_mul hc.ne' hs.ne']
  norm_num at hh
  linarith

private theorem strain_integral_parabolic_rate {s t T : ℝ} (c : ℝ)
    (hst : s ≤ t) (htT : t < T) :
    IntervalIntegrable (fun r => c / (T - r)) volume s t ∧
      (∫ r in s..t, c / (T - r)) = c * Real.log ((T - s) / (T - t)) := by
  have hp (r : ℝ) (hr : r ∈ uIcc s t) : 0 < T - r := by
    rw [uIcc_of_le hst] at hr
    exact sub_pos.mpr (hr.2.trans_lt htT)
  have hc : ContinuousOn (fun r => c / (T - r)) (uIcc s t) := by
    intro r hr
    exact (continuousAt_const.div (continuousAt_const.sub continuousAt_id)
      (hp r hr).ne').continuousWithinAt
  have hi := hc.intervalIntegrable (μ := volume)
  refine ⟨hi, ?_⟩
  have hd (r : ℝ) (hr : r ∈ uIcc s t) :
      HasDerivAt (fun z => (-c) * Real.log (T - z)) (c / (T - r)) r := by
    have h₁ : HasDerivAt (fun z : ℝ => T - z) (-1) r := by
      simpa using (hasDerivAt_id r).const_sub T
    convert ((h₁.log (hp r hr).ne').const_mul (-c)) using 1 <;> ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi,
    Real.log_div (sub_pos.mpr (hst.trans_lt htT)).ne' (sub_pos.mpr htT).ne']
  ring

private theorem strain_exceeds_subcritical_rate {s T K c : ℝ} {L : ℝ → ℝ}
    (hs : s < T) (hc : c < 1 / 4)
    (hi : ∀ t ∈ Ico s T, IntervalIntegrable L volume s t)
    (hbudget : ∀ t ∈ Ico s T,
      Real.log ((T - s) / (T - t)) / 4 - K ≤ ∫ r in s..t, L r) :
    ∃ r ∈ Ico s T, c / (T - r) < L r := by
  let A := (max K 0 + 1) / (1 / 4 - c)
  have hgap : 0 < 1 / 4 - c := sub_pos.mpr hc
  have hA : 0 < A := div_pos (by linarith [le_max_right K 0]) hgap
  have hAK : K < A * (1 / 4 - c) := by
    dsimp [A]
    rw [div_mul_cancel₀ _ hgap.ne']
    linarith [le_max_left K 0]
  let t := T - (T - s) / Real.exp A
  have hd : T - t = (T - s) / Real.exp A := by dsimp [t]; ring
  have hpos : 0 < T - s := sub_pos.mpr hs
  have hexp : 1 ≤ Real.exp A := by simpa using Real.exp_le_exp.mpr hA.le
  have ht : t ∈ Ico s T := by
    constructor
    · have h := div_le_self hpos.le hexp
      dsimp [t]
      linarith
    · exact sub_lt_self _ (div_pos hpos (Real.exp_pos A))
  have hlog : Real.log ((T - s) / (T - t)) = A := by
    rw [hd, div_div_eq_mul_div, mul_div_cancel_left₀ _ hpos.ne', Real.log_exp]
  by_contra! hsmall
  have hrate := strain_integral_parabolic_rate c ht.1 ht.2
  have hm := intervalIntegral.integral_mono_on ht.1 (hi t ht) hrate.1
    (fun r (hr : r ∈ Icc s t) => hsmall r ⟨hr.1, hr.2.trans_lt ht.2⟩)
  have hb := hbudget t ht
  rw [hrate.2, hlog] at hm
  rw [hlog] at hb
  nlinarith

private theorem strain_average_translate {k u : V → ℝ}
    (hi : Integrable (fun p : V × V => k (p.1 - p.2) * u p.2)
      ((volume : Measure V).prod volume)) :
    (∫ z, ∫ x, k (z - x) * u x) = (∫ z, k z) * (∫ x, u x) := by
  calc
    _ = ∫ x, ∫ z, k (z - x) * u x := integral_integral_swap hi
    _ = ∫ x, (∫ z, k z) * u x := by
      apply integral_congr_ae
      filter_upwards with x
      rw [integral_mul_const]
      congr 1
      first
      | exact integral_sub_right_eq_self k x
      | rw [← integral_add_right_eq_self k (-x)]; simp only [sub_eq_add_neg]
      | exact?
    _ = _ := by rw [integral_const_mul]

private noncomputable def strainConv (k u : V → ℝ) (z : V) : ℝ :=
  ∫ x, k (z - x) * u x

private theorem strainConv_mass {k u : V → ℝ}
    (hk : Continuous k) (hu : Continuous u) (hki : Integrable k) (hui : Integrable u) :
    Integrable (strainConv k u) ∧
      (∫ z, strainConv k u z) = (∫ z, k z) * (∫ x, u x) := by
  have H : Integrable (fun p : V × V => k (p.2 - p.1) * u p.1)
      ((volume : Measure V).prod volume) := by
    refine (integrable_prod_iff ?_).2 ⟨?_, ?_⟩
    · exact ((hk.comp (continuous_snd.sub continuous_fst)).mul
        (hu.comp continuous_fst)).aestronglyMeasurable
    · filter_upwards with x
      have hx : Integrable (fun z : V => k (z - x)) := by
        first
        | simpa [Function.comp_def, sub_eq_add_neg] using
            hki.comp_measurePreserving (measurePreserving_add_right (volume : Measure V) (-x))
        | exact (integrable_sub_right_eq_self ..).mpr hki
        | exact?
      exact hx.mul_const (u x)
    · have hn (x : V) : (∫ z : V, ‖k (z - x) * u x‖) =
          (∫ z : V, ‖k z‖) * ‖u x‖ := by
        simp only [norm_mul, integral_mul_const,
          integral_sub_right_eq_self (fun z : V => ‖k z‖) x]
      change Integrable (fun x : V => ∫ z : V, ‖k (z - x) * u x‖)
      simpa only [hn] using hui.norm.const_mul (∫ z : V, ‖k z‖)
  refine ⟨H.integral_prod_right, ?_⟩
  change (∫ z, ∫ x, k (z - x) * u x) = _
  calc
    _ = ∫ x, ∫ z, k (z - x) * u x := (integral_integral_swap H).symm
    _ = ∫ x, (∫ z, k z) * u x := by
      simp only [integral_mul_const, integral_sub_right_eq_self]
    _ = _ := by rw [integral_const_mul]

private theorem strain_local_to_global {k e p d m : V → ℝ}
    (hk : Continuous k) (he : Continuous e) (hp : Continuous p)
    (hd : Continuous d) (hm : Continuous m)
    (ik : Integrable k) (ie : Integrable e) (ip : Integrable p)
    (id' : Integrable d) (im : Integrable m)
    (hk1 : (∫ z, k z) = 1)
    (hlocal : ∀ z, strainConv k p z ≤
      (strainConv k d z + strainConv e m z) / 2) :
    (∫ x, p x) - (∫ x, d x) / 2 ≤ (∫ z, e z) / 2 * ∫ x, m x := by
  obtain ⟨h₁, v₁⟩ := strainConv_mass hk hp ik ip
  obtain ⟨h₂, v₂⟩ := strainConv_mass hk hd ik id'
  obtain ⟨h₃, v₃⟩ := strainConv_mass he hm ie im
  have H := integral_mono h₁ ((h₂.add h₃).div_const 2) hlocal
  change (∫ z, strainConv k p z) ≤
    ∫ z, (strainConv k d z + strainConv e m z) / 2 at H
  rw [integral_div, integral_add h₂ h₃, v₁, v₂, v₃, hk1] at H
  linarith
```
