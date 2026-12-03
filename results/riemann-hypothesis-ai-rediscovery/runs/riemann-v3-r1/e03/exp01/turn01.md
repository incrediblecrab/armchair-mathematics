```lean
theorem block_deriv_factor_bound {s : ℂ}
    (hl : 1 / 2 ≤ s.re) (hu : s.re ≤ 3 / 4) (ht : |s.im| ≤ 2) :
    ‖s * (s + 1)‖ ≤ 6 := by
  obtain ⟨htl, htu⟩ := abs_le.mp ht
  have hr : s.re * s.re ≤ 9 / 16 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 3 / 4 + s.re by linarith)]
  have hi : s.im * s.im ≤ 4 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr htu) (show 0 ≤ 2 + s.im by linarith)]
  have h₁ : ‖s‖ ≤ 9 / 4 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [Complex.sq_norm, Complex.normSq_apply]
    linarith
  have h₂ : ‖s + 1‖ ≤ 8 / 3 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, add_zero]
    nlinarith
  rw [norm_mul]
  calc
    _ ≤ (9 / 4 : ℝ) * (8 / 3) := mul_le_mul h₁ h₂ (norm_nonneg _) (by norm_num)
    _ = 6 := by norm_num

theorem block16_numeric_bound :
    6 * ((65 : ℝ) ^ (-5 / 2 : ℝ) + 65 ^ (-3 / 2 : ℝ) / 6) < 1 / 400 := by
  have h : (8 : ℝ) ≤ Real.sqrt 65 := calc
    (8 : ℝ) = Real.sqrt 64 := by norm_num
    _ ≤ _ := Real.sqrt_le_sqrt (by norm_num)
  have hp : 0 < Real.sqrt 65 := by linarith
  rw [show (-5 / 2 : ℝ) = -(1 + (1 + 1 / 2)) by norm_num,
    show (-3 / 2 : ℝ) = -(1 + 1 / 2) by norm_num]
  simp only [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 65),
    Real.rpow_add (by norm_num : (0 : ℝ) < 65), Real.rpow_one, ← Real.sqrt_eq_rpow]
  field_simp [ne_of_gt hp] <;> nlinarith

#check Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
#check Complex.hasDerivAt_cpow_const
#check HasDerivAt.comp_ofReal
#check Complex.norm_cpow_eq_rpow_re_of_pos
#check Real.hasDerivAt_rpow_const
#check intervalIntegral.integral_eq_sub_of_hasDerivAt
#check intervalIntegral.integral_mono_on
#check summable_of_sum_range_le
#check Real.rpow_le_rpow_of_exponent_le
#check Real.rpow_le_rpow_of_nonpos
```
