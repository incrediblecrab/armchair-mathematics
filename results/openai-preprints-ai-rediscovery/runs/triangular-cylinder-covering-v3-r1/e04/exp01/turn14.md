```lean
noncomputable section

-- In one folded shadow, s = |a| and |x| ≤ (1-s)/2.
-- The sharp reference probability has density 2 ds dx.
theorem edgeMoment_visible_integral :
    2 * (∫ s : ℝ in 0..1, ∫ x : ℝ in (-(1-s)/2)..((1-s)/2),
      (s^2-1/2)*(s^2-x^2)) = 1/720 := by
  calc
    _ = ∫ s : ℝ in 0..1,
        (-22/12)*s^5 + (18/12)*s^4 + (17/12)*s^3 +
        (-11/12)*s^2 + (-3/12)*s^1 + 1/12 := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro s _
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
          ((continuous_pow 2).intervalIntegrable _ _),
        intervalIntegral.integral_const, integral_pow]
      simp only [smul_eq_mul]
      ring
    _ = _ := by
      simp (disch := apply Continuous.intervalIntegrable <;> fun_prop) only
        [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
         integral_pow, intervalIntegral.integral_const, smul_eq_mul]
      norm_num

theorem edgeMoment_visible_bound {s x : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hx : |x| ≤ (1-s)/2) :
    (s^2-1/2)*(s^2-x^2) ≤ 1/2 := by
  have hs2 : s^2 ≤ 1 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hs') (by linarith : 0 ≤ 1+s)]
  have hx1 : |x| ≤ 1 := by linarith
  have hx2 := pow_le_pow_left₀ (abs_nonneg x) hx1 2
  rw [sq_abs, one_pow] at hx2
  have H := abs_mul (s^2-1/2) (s^2-x^2)
  have h₁ : |s^2-1/2| ≤ 1/2 := abs_le.mpr ⟨by nlinarith only [sq_nonneg s], by linarith⟩
  have h₂ : |s^2-x^2| ≤ 1 := abs_le.mpr ⟨by nlinarith only [hx2,sq_nonneg s],
    by nlinarith only [hs2,sq_nonneg x]⟩
  exact (le_abs_self _).trans (H ▸ (by
    simpa using mul_le_mul h₁ h₂ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1/2)))

theorem edgeMoment_chord_test_bound {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hs : p+q ≤ 1) : p^2*q^2 ≤ 1/16 := by
  have hs2 : (p+q)^2 ≤ 1 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hs) (by linarith : 0 ≤ 1+(p+q))]
  have hprod : p*q ≤ 1/4 := by nlinarith only [hs2,sq_nonneg (p-q)]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hprod)
    (show 0 ≤ 1/4+p*q by positivity)]

end
```
