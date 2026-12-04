```lean
open Filter Topology in
theorem PassingCenters.mollified_zeta_passing_center
    {F D A : ℝ → ℝ} {M : ℝ → ℂ} {t h T : ℝ}
    (hF : ∀ u, HasDerivAt F (D u) u) (hD : ∀ u, HasDerivAt D (A u) u)
    (hA : Continuous A) (hM : Differentiable ℝ M)
    (hmod : ∀ u : ℝ, |F u| = ‖M u‖ ^ 2 *
      ‖riemannZeta (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖)
    (hh : 0 < h) (hlo : 0 < t - h) (hhi : t + h ≤ T)
    (hsmall : 2 * |F t| ≤ h * |D t|)
    (hcurv : 4 * h * (∫ v in t-h..t+h, (A v)^2) < (D t)^2) :
    ∃ ρ : ℂ, IsNontrivialZero ρ ∧ ρ.re = 1 / 2 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧
      analyticOrderAt riemannZeta ρ = 1 ∧ ρ.im ∈ Set.Icc (t-h) (t+h) := by
  obtain ⟨x, hx, hx0, hxD⟩ := PassingCenters.two_tests hh hF hD hA hsmall hcurv
  let s (u : ℝ) : ℂ := ((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I
  have hre (u : ℝ) : (s u).re = 1 / 2 := by simp [s, Complex.mul_re]
  have him (u : ℝ) : (s u).im = u := by simp [s, Complex.mul_im]
  have hs : s x ≠ 1 := by
    intro e
    have he := congrArg Complex.re e
    rw [hre] at he
    norm_num at he
  have hd := differentiableAt_riemannZeta hs
  have hline (z : ℂ) :
      HasDerivAt (fun w : ℂ => ((1 / 2 : ℝ) : ℂ) + w * Complex.I) Complex.I z := by
    simpa using ((hasDerivAt_id z).mul_const Complex.I).const_add (((1 / 2 : ℝ) : ℂ))
  have hzline : HasDerivAt (fun u : ℝ => riemannZeta (s u))
      (deriv riemannZeta (s x) * Complex.I) x := by
    simpa [s, Function.comp_def] using
      (hd.hasDerivAt.comp (x : ℂ) (hline (x : ℂ))).comp_ofReal
  let G : ℝ → ℂ := M ^ 2 * fun u => riemannZeta (s u)
  have he (u : ℝ) : ‖F u‖ = ‖G u‖ := by
    simpa [Real.norm_eq_abs, G, s, norm_mul, norm_pow] using hmod u
  have hG0 : G x = 0 := norm_eq_zero.mp (by rw [← he, hx0, norm_zero])
  have hnG : ¬ HasDerivAt G 0 x := by
    intro hflat
    have hsl : (fun y => ‖slope F x y‖) = fun y => ‖slope G x y‖ := by
      funext y
      change ‖(y - x)⁻¹ • (F y - F x)‖ = ‖(y - x)⁻¹ • (G y - G x)‖
      simp only [hx0, hG0, sub_zero, norm_smul, he]
    have hzero : HasDerivAt F 0 x := by
      apply hasDerivAt_iff_tendsto_slope.mpr
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      change Tendsto (fun y => ‖slope F x y‖) _ _
      rw [hsl]
      simpa using (hasDerivAt_iff_tendsto_slope.mp hflat).norm
    exact hxD ((hF x).unique hzero)
  have hjet := (((hM x).hasDerivAt.pow 2).mul hzline)
  have hm : M x ≠ 0 := by
    intro hm0
    apply hnG
    simp [hm0] at hjet
    first
    | exact hjet
    | apply hasDerivAt_iff_tendsto_slope.mpr
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      simpa [G, slope, Function.comp_def, norm_smul] using
        (hasDerivAt_iff_tendsto_slope.mp hjet).norm
  have hz : riemannZeta (s x) = 0 := by
    have hp : M x ^ 2 * riemannZeta (s x) = 0 := by simpa [G] using hG0
    exact (mul_eq_zero.mp hp).resolve_left (pow_ne_zero _ hm)
  have hdz : deriv riemannZeta (s x) ≠ 0 := by
    intro hd0
    apply hnG
    simp [hz, hd0] at hjet
    first
    | exact hjet
    | apply hasDerivAt_iff_tendsto_slope.mpr
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      simpa [G, slope, Function.comp_def, norm_smul] using
        (hasDerivAt_iff_tendsto_slope.mp hjet).norm
  let U : Set ℂ := ({1} : Set ℂ)ᶜ
  have hU : IsOpen U := isOpen_compl_singleton
  have hxU : s x ∈ U := hs
  have hOn : DifferentiableOn ℂ riemannZeta U :=
    fun z hzU => (differentiableAt_riemannZeta (show z ≠ 1 from hzU)).differentiableWithinAt
  have ha : AnalyticAt ℂ riemannZeta (s x) := hOn.analyticAt (hU.mem_nhds hxU)
  have hord := ha.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hz hdz
  refine ⟨s x, ⟨hz, ?_, ?_⟩, hre x, ?_, ?_, hord, ?_⟩
  · rw [hre]; norm_num
  · rw [hre]; norm_num
  · simpa only [him] using hlo.trans_le hx.1
  · simpa only [him] using hx.2.trans hhi
  · simpa only [him] using hx
```
