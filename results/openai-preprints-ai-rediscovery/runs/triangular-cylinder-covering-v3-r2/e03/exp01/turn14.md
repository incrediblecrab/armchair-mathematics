```lean
open scoped ENNReal

theorem capSlice_chart (R D e u v rho : ℝ)
    (hρ : rho^2 = R^2-D^2/2) :
    let k := Real.sqrt 2
    let x := e/4+D/2+rho*u/k
    let y := e/4+rho*v
    let t := 1/2+D/2-rho*u/k
    let p := 1/2-D/2
    let w := rho/k
    x+t = 1/2+e/4+D ∧
    R^2-((x-e/4)^2+(y-e/4)^2+(t-1/2)^2) = rho^2*(1-u^2-v^2) ∧
    1-t = p+w*u ∧
    (t+y)/2 = (1-p+e/4)/2 + w*(-u+k*v)/2 ∧
    (t-y)/2 = (1-p-e/4)/2 + w*(-u-k*v)/2 := by
  dsimp only
  have hk : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hs : (rho*u/Real.sqrt 2)^2 = rho^2*u^2/2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  exact ⟨by ring, by nlinarith only [hs,hρ], by ring,
    by field_simp [hk] <;> ring, by field_simp [hk] <;> ring⟩

-- Use a nonnegative integral, so no separate integrability proof at the
-- singular endpoints is needed. This is also the coordinate marginal
-- calculation for every nondegenerate slice of the certificate ball.
theorem capChord_lintegral (R : ℝ) (hR : 0 < R) :
    (∫⁻ y : ℝ in Ioo (-R) R,
      ENNReal.ofReal (1 / (Real.pi * Real.sqrt (R^2-y^2)))) = 1 := by
  let J := Ioo (-(Real.pi/2)) (Real.pi/2)
  let f := fun θ : ℝ => R * Real.sin θ
  let g := fun y : ℝ => ENNReal.ofReal (1 / (Real.pi * Real.sqrt (R^2-y^2)))
  have hJ : MeasurableSet J := measurableSet_Ioo
  have him : f '' J = Ioo (-R) R := by
    ext y
    constructor
    · rintro ⟨θ,hθ,rfl⟩
      have hc := Real.cos_pos_of_mem_Ioo hθ
      have hs := Real.sin_sq_add_cos_sq θ
      have h₁ : -1 < Real.sin θ := by
        nlinarith only [hs,sq_pos_of_pos hc,sq_nonneg (Real.sin θ+1)]
      have h₂ : Real.sin θ < 1 := by
        nlinarith only [hs,sq_pos_of_pos hc,sq_nonneg (Real.sin θ-1)]
      exact ⟨by simpa [f] using mul_lt_mul_of_pos_left h₁ hR,
        by simpa [f] using mul_lt_mul_of_pos_left h₂ hR⟩
    · intro hy
      have h₁ : -1 < y/R := (lt_div_iff₀ hR).mpr (by linarith [hy.1])
      have h₂ : y/R < 1 := (div_lt_iff₀ hR).mpr (by linarith [hy.2])
      refine ⟨Real.arcsin (y/R),
        ⟨Real.neg_pi_div_two_lt_arcsin.mpr h₁, Real.arcsin_lt_pi_div_two.mpr h₂⟩, ?_⟩
      dsimp [f]
      rw [Real.sin_arcsin h₁.le h₂.le]
      field_simp
  have hinj : InjOn f J := by
    intro x hx y hy hxy
    apply Real.strictMonoOn_sin.injOn (Set.Ioo_subset_Icc_self hx) (Set.Ioo_subset_Icc_self hy)
    exact mul_left_cancel₀ hR.ne' hxy
  have hder (θ : ℝ) (_h : θ ∈ J) :
      HasDerivWithinAt f (R*Real.cos θ) J θ :=
    ((Real.hasDerivAt_sin θ).const_mul R).hasDerivWithinAt
  change (∫⁻ y in Ioo (-R) R, g y) = 1
  rw [← him, lintegral_image_eq_lintegral_abs_deriv_mul hJ hder hinj]
  calc
    _ = ∫⁻ _θ in J, ENNReal.ofReal (1/Real.pi) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem hJ] with θ hθ
      have hc := Real.cos_pos_of_mem_Ioo hθ
      have hd := mul_pos hR hc
      have hsq : R^2-(R*Real.sin θ)^2 = (R*Real.cos θ)^2 := by
        linear_combination -(R^2)*(Real.sin_sq_add_cos_sq θ)
      dsimp [f,g]
      rw [hsq, Real.sqrt_sq hd.le, abs_of_pos hd, ← ENNReal.ofReal_mul hd.le]
      congr 1
      field_simp [hR.ne', hc.ne', Real.pi_ne_zero]
    _ = 1 := by
      rw [lintegral_const, Measure.restrict_apply_univ]
      dsimp only [J]
      rw [Real.volume_Ioo, show Real.pi/2 - -(Real.pi/2) = Real.pi by ring,
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ 1/Real.pi)]
      simp [Real.pi_ne_zero]
```
