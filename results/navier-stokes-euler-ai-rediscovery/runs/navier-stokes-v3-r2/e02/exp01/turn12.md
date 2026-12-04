```lean
private theorem scalar_finite_lifespan_profile :
    ∃ e y z : ℝ → ℝ,
      (∀ t ∈ Ico (0 : ℝ) 1,
        1 ≤ e t ∧ e t ≤ 5 ∧ 1 ≤ y t ∧ y t ^ 2 ≤ e t * z t ∧
        HasDerivAt y (y t ^ 3 / 2) t ∧
        deriv y t / 2 + z t ≤ 2 * (e t * y t) ^ (1 / 4 : ℝ) * z t) ∧
      (∀ t ∈ Ico (0 : ℝ) 1, IntervalIntegrable y volume 0 t ∧
        e t + 2 * (∫ r in (0 : ℝ)..t, y r) = 5) ∧
      (∀ H : ℝ, 1 ≤ H → ∃ t ∈ Ico (0 : ℝ) 1, y t = H) := by
  let g := fun t : ℝ => Real.sqrt (1 - t)
  let e := fun t : ℝ => 1 + 4 * g t
  let y := fun t : ℝ => 1 / g t
  let z := fun t : ℝ => y t ^ 3
  have gp (t : ℝ) (ht : t < 1) : 0 < g t :=
    Real.sqrt_pos.2 (sub_pos.mpr ht)
  have gd (t : ℝ) (ht : t < 1) :
      HasDerivAt g ((1 / (2 * g t)) * (-1)) t := by
    have h := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
    change HasDerivAt (fun r : ℝ => 1 - r) (0 - 1) t at h
    have hinner : HasDerivAt (fun r : ℝ => 1 - r) (-1) t := by
      simpa only [zero_sub] using h
    exact (Real.hasDerivAt_sqrt (sub_pos.mpr ht).ne').comp t hinner
  have yd (t : ℝ) (ht : t < 1) : HasDerivAt y (y t ^ 3 / 2) t := by
    have h := (hasDerivAt_const t (1 : ℝ)).div (gd t ht) (gp t ht).ne'
    convert h using 1 <;> first | rfl | (dsimp only [y]; field_simp [(gp t ht).ne'] <;> ring)
  refine ⟨e, y, z, ?_, ?_, ?_⟩
  · intro t ht
    have hp := gp t ht.2
    have hg₁ : g t ≤ 1 := by
      have hh := Real.sq_sqrt (sub_nonneg.mpr ht.2.le)
      change g t ^ 2 = 1 - t at hh
      nlinarith [ht.1, sq_nonneg (g t - 1)]
    have he : 1 ≤ e t := by dsimp [e]; linarith
    have hy : 1 ≤ y t := (le_div_iff₀ hp).mpr (by linarith)
    have hz : 0 ≤ z t := pow_nonneg (by linarith : 0 ≤ y t) 3
    have hprod : 1 ≤ e t * y t := by
      simpa using mul_le_mul he hy (by norm_num : (0 : ℝ) ≤ 1) (by linarith : 0 ≤ e t)
    have hroot : 1 ≤ (e t * y t) ^ (1 / 4 : ℝ) := by
      simpa using Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) hprod
        (by norm_num : (0 : ℝ) ≤ 1 / 4)
    refine ⟨he, by dsimp [e]; linarith, hy, ?_, yd t ht.2, ?_⟩
    · calc
        y t ^ 2 ≤ z t := by
          dsimp [z]
          nlinarith only [mul_nonneg (sq_nonneg (y t)) (sub_nonneg.mpr hy)]
        _ ≤ e t * z t := by simpa using mul_le_mul_of_nonneg_right he hz
    · rw [(yd t ht.2).deriv]
      change z t / 2 / 2 + z t ≤ _
      nlinarith only [mul_le_mul_of_nonneg_right hroot hz, hz]
  · intro t ht
    have hc : ContinuousOn y (Icc 0 t) :=
      continuousOn_const.div ((Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).continuousOn)
        (fun r hr => (gp r (hr.2.trans_lt ht.2)).ne')
    have hi : IntervalIntegrable y volume 0 t :=
      (show ContinuousOn y (uIcc 0 t) by rwa [uIcc_of_le ht.1]).intervalIntegrable
    have hd (r : ℝ) (hr : r ∈ Ioo 0 t) :
        HasDerivAt (fun u => (-2 : ℝ) * g u) (y r) r := by
      have h := (gd r (hr.2.trans ht.2)).const_mul (-2)
      convert h using 1 <;> first | rfl | (dsimp only [y]; field_simp [(gp r (hr.2.trans ht.2)).ne'] <;> ring)
    have hg : Continuous g := Real.continuous_sqrt.comp (continuous_const.sub continuous_id)
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (continuous_const.mul hg).continuousOn hd hi
    refine ⟨hi, ?_⟩
    rw [heq]
    change 1 + 4 * g t + 2 * (-2 * g t - (-2) * g 0) = 5
    rw [show g 0 = 1 by simp [g]]
    ring
  · intro H hH
    have hp : 0 < H := by linarith
    let u := 1 / H
    have hu : 0 < u := by dsimp [u]; positivity
    have hu₁ : u ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
    refine ⟨1 - u ^ 2, ⟨?_, by nlinarith [sq_pos_of_pos hu]⟩, ?_⟩
    · nlinarith [mul_nonneg (sub_nonneg.mpr hu₁) (by linarith : 0 ≤ 1 + u)]
    · change 1 / Real.sqrt (1 - (1 - u ^ 2)) = H
      rw [show 1 - (1 - u ^ 2) = u ^ 2 by ring, Real.sqrt_sq hu.le]
      simp [u]
```
