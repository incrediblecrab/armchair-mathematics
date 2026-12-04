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
  have hd : DifferentiableAt ℂ riemannZeta (s x) := differentiableAt_riemannZeta hs
  have hline (z : ℂ) :
      HasDerivAt (fun w : ℂ => ((1 / 2 : ℝ) : ℂ) + w * Complex.I) Complex.I z := by
    simpa using ((hasDerivAt_id z).mul_const Complex.I).const_add (((1 / 2 : ℝ) : ℂ))
  have hzline : HasDerivAt (fun u : ℝ => riemannZeta (s u))
      (deriv riemannZeta (s x) * Complex.I) x := by
    simpa [s, Function.comp_def] using
      (hd.hasDerivAt.comp (x : ℂ) (hline (x : ℂ))).comp_ofReal
  let G (u : ℝ) : ℂ := M u ^ 2 * riemannZeta (s u)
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
    simpa [G, hm0] using hjet
  have hz : riemannZeta (s x) = 0 :=
    (mul_eq_zero.mp (show M x ^ 2 * riemannZeta (s x) = 0 from hG0)).resolve_left
      (pow_ne_zero _ hm)
  have hdz : deriv riemannZeta (s x) ≠ 0 := by
    intro hd0
    apply hnG
    simpa [G, hz, hd0] using hjet
  have hord : analyticOrderAt riemannZeta (s x) = 1 := by
    let U : Set ℂ := ({1} : Set ℂ)ᶜ
    have hU : IsOpen U := isOpen_compl_singleton
    have hxU : s x ∈ U := hs
    have hnh : U ∈ 𝓝 (s x) := hU.mem_nhds hxU
    have hOn : DifferentiableOn ℂ riemannZeta U :=
      fun z hzU => (differentiableAt_riemannZeta (show z ≠ 1 from hzU)).differentiableWithinAt
    have ha : AnalyticAt ℂ riemannZeta (s x) := hOn.analyticAt hnh
    first
    | exact?
    | have hda : AnalyticAt ℂ (dslope riemannZeta (s x)) (s x) := by
        first
        | exact ha.dslope
        | exact?
        | have hds : DifferentiableOn ℂ (dslope riemannZeta (s x)) U := by exact?
          exact hds.analyticAt hnh
      have hval : dslope riemannZeta (s x) (s x) ≠ 0 := by simpa using hdz
      have hrep : riemannZeta =ᶠ[𝓝 (s x)]
          fun z => (z - s x) ^ 1 • dslope riemannZeta (s x) z := by
        apply Eventually.of_forall
        intro z
        have hprod : (z - s x) • dslope riemannZeta (s x) z =
            riemannZeta z - riemannZeta (s x) := by exact?
        simpa only [pow_one, hz, sub_zero] using hprod.symm
      change analyticOrderAt riemannZeta (s x) = ((1 : ℕ) : WithTop ℕ)
      first
      | exact ha.analyticOrderAt_eq_natCast.mpr ⟨_, hda, hval, hrep⟩
      | exact (analyticOrderAt_eq_natCast ha).mpr ⟨_, hda, hval, hrep⟩
      | exact?
  refine ⟨s x, ⟨hz, ?_, ?_⟩, hre x, ?_, ?_, hord, ?_⟩
  · rw [hre]; norm_num
  · rw [hre]; norm_num
  · simpa only [him] using hlo.trans_le hx.1
  · simpa only [him] using hx.2.trans hhi
  · simpa only [him] using hx
```
