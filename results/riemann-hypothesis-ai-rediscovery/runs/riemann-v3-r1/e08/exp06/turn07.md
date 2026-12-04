```lean
open MeasureTheory Set Filter
open scoped Topology

noncomputable def poissonNewton_phi (x : ℝ) : ℂ :=
  ((1 - Real.exp (-x) : ℝ) : ℂ)

theorem poissonNewton_phi_bounds {x : ℝ} (hx : 0 ≤ x) :
    ‖poissonNewton_phi x‖ ≤ 1 ∧ ‖poissonNewton_phi x‖ ≤ x := by
  have he : Real.exp (-x) ≤ 1 := by
    simpa using Real.exp_le_exp.mpr (show -x ≤ 0 by linarith)
  have hn : ‖poissonNewton_phi x‖ = 1 - Real.exp (-x) := by
    simp [poissonNewton_phi, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr he)]
  rw [hn]
  constructor <;> linarith [Real.exp_pos (-x), Real.add_one_le_exp (-x)]

theorem poissonNewton_phi_deriv (x : ℝ) :
    HasDerivAt poissonNewton_phi (↑(Real.exp (-x)) : ℂ) x := by
  have H := (Complex.hasDerivAt_exp (-(x : ℂ))).comp (x : ℂ)
    (hasDerivAt_id (x : ℂ)).neg
  change HasDerivAt (fun t : ℂ => Complex.exp (-t))
    (Complex.exp (-(x : ℂ)) * (-1)) (x : ℂ) at H
  rw [mul_neg_one] at H
  simpa only [poissonNewton_phi, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_exp, Complex.ofReal_neg, Function.comp_def, neg_neg] using
    H.comp_ofReal.const_sub (1 : ℂ)

theorem poissonNewton_cpow_deriv {x : ℝ} (hx : 0 < x) (w : ℂ) :
    HasDerivAt (fun t : ℝ => (t : ℂ)^w) (w * (x : ℂ)^(w - 1)) x := by
  have h : HasDerivAt (fun t : ℂ => t^w) (w * (x : ℂ)^(w - 1)) (x : ℂ) := by
    simpa only [id_eq, mul_one] using
      ((hasDerivAt_id (x : ℂ)).cpow_const (c := w)
        (Or.inl hx : (x : ℂ) ∈ Complex.slitPlane))
  exact h.comp_ofReal

theorem poissonNewton_phi_convergent {z : ℂ} (hl : 0 < z.re) (hu : z.re < 1) :
    MellinConvergent poissonNewton_phi (-z) := by
  have hc : Continuous poissonNewton_phi := by unfold poissonNewton_phi; fun_prop
  apply mellinConvergent_of_isBigO_rpow (a := 0) (b := -1)
  · first
    | exact hc.locallyIntegrable.locallyIntegrableOn _
    | exact hc.locallyIntegrable.locallyIntegrableOn
    | exact hc.continuousOn.locallyIntegrableOn isOpen_Ioi
    | exact hc.continuousOn.locallyIntegrableOn measurableSet_Ioi
    | exact hc.continuousOn.locallyIntegrableOn isOpen_Ioi.isLocallyClosed
    | exact hc.locallyIntegrableOn _
    | exact?
  · apply Asymptotics.IsBigO.of_bound 1
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    simpa only [neg_zero, Real.rpow_zero, norm_one, one_mul] using
      (poissonNewton_phi_bounds hx).1
  · simpa only [Complex.neg_re] using neg_lt_zero.mpr hl
  · apply Asymptotics.IsBigO.of_bound 1
    filter_upwards [show Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ) from self_mem_nhdsWithin] with x hx
    have hx' : 0 < x := hx
    simpa only [neg_neg, Real.rpow_one, one_mul, Real.norm_eq_abs, abs_of_pos hx'] using
      (poissonNewton_phi_bounds hx'.le).2
  · simpa only [Complex.neg_re] using neg_lt_neg hu

theorem poissonNewton_phi_mellin {z : ℂ} (hl : 0 < z.re) (hu : z.re < 1) :
    mellin poissonNewton_phi (-z) = Complex.Gamma (1 - z) / z := by
  let G (x : ℝ) := (x : ℂ)^(-z) * poissonNewton_phi x
  let g (x : ℝ) := (↑(Real.exp (-x)) : ℂ) * (x : ℂ)^(-z)
  let h (x : ℝ) := (x : ℂ)^(-z - 1) * poissonNewton_phi x
  have hG0 : G 0 = 0 := by simp [G, poissonNewton_phi]
  have hΓpos : 0 < (1 - z).re := by simp only [Complex.sub_re, Complex.one_re]; linarith
  have he : (1 - z) - 1 = -z := by ring
  have hg : IntegrableOn g (Ioi 0) volume := by
    simpa only [g, he] using Complex.GammaIntegral_convergent hΓpos
  have hh : IntegrableOn h (Ioi 0) volume := by
    simpa only [MellinConvergent, smul_eq_mul, h] using poissonNewton_phi_convergent hl hu
  have hd (x : ℝ) (hx : x ∈ Ioi 0) : HasDerivAt G (g x - z * h x) x := by
    convert (poissonNewton_cpow_deriv hx (-z)).mul (poissonNewton_phi_deriv x) using 1 <;>
      dsimp only [g, h, G] <;> ring
  have hpow : 1 - z.re ≠ 0 := (sub_pos.mpr hu).ne'
  have hsmall : ContinuousWithinAt G (Ici 0) 0 := by
    change Tendsto G (𝓝[≥] (0 : ℝ)) (𝓝 (G 0))
    rw [hG0]
    have hc := Real.continuousAt_rpow_const (0 : ℝ) (1 - z.re) (Or.inr (sub_nonneg.mpr hu.le))
    have ht : Tendsto (fun x : ℝ => x ^ (1 - z.re)) (𝓝[≥] (0 : ℝ)) (𝓝 0) := by
      simpa only [Real.zero_rpow hpow] using hc.tendsto.mono_left
        (show 𝓝[≥] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    apply squeeze_zero_norm' _ ht
    filter_upwards [show Ici (0 : ℝ) ∈ 𝓝[≥] (0 : ℝ) from self_mem_nhdsWithin] with x hx
    by_cases hx0 : x = 0
    · subst x
      simp [hG0, Real.zero_rpow hpow]
    · have hp : 0 < x := lt_of_le_of_ne (show 0 ≤ x from hx) hx0.symm
      dsimp only [G]
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hp, Complex.neg_re,
        show 1 - z.re = -z.re + 1 by ring, Real.rpow_add hp, Real.rpow_one]
      exact mul_le_mul_of_nonneg_left (poissonNewton_phi_bounds hp.le).2
        (Real.rpow_nonneg hp.le _)
  have hlarge : Tendsto G atTop (𝓝 0) := by
    have ht : Tendsto (fun x : ℝ => x ^ (-z.re)) atTop (𝓝 0) := by
      first
      | exact tendsto_rpow_neg_atTop hl
      | exact tendsto_rpow_neg_atTop_of_pos hl
      | simpa only [Real.rpow_neg (by positivity)] using
          (tendsto_rpow_atTop hl).inv_tendsto_atTop
      | exact?
    apply squeeze_zero_norm' _ ht
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    dsimp only [G]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.neg_re]
    exact mul_le_of_le_one_right (Real.rpow_nonneg hx.le _) (poissonNewton_phi_bounds hx.le).1
  have hzh : IntegrableOn (fun x => z * h x) (Ioi 0) volume := hh.const_mul z
  have H := integral_Ioi_of_hasDerivAt_of_tendsto hsmall hd (hg.sub hzh) hlarge
  rw [integral_sub hg hzh, integral_const_mul, hG0, sub_self] at H
  have hΓ : (∫ x in Ioi 0, g x) = Complex.Gamma (1 - z) := by
    rw [Complex.Gamma_eq_integral hΓpos]
    simp only [Complex.GammaIntegral, g, he]
  rw [hΓ] at H
  have hz : z ≠ 0 := by rintro rfl; simpa using hl
  change (∫ x in Ioi 0, h x) = Complex.Gamma (1 - z) / z
  apply (eq_div_iff hz).mpr
  linear_combination -H

theorem poissonNewton_dilated_mellin {a : ℝ} (ha : 0 < a) {z : ℂ}
    (hl : 0 < z.re) (hu : z.re < 1) :
    mellin (fun x => poissonNewton_phi (a * x)) (-z) =
      (a : ℂ)^z * (Complex.Gamma (1 - z) / z) := by
  rw [mellin_comp_mul_left _ _ ha, neg_neg, smul_eq_mul, poissonNewton_phi_mellin hl hu]
```
