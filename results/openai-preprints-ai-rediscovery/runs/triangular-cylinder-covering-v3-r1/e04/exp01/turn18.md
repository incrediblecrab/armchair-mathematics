```lean
noncomputable section

-- The two polynomials visible in the folded shadow. Its probability element
-- at saturation is 2 ds dx on 0 ≤ s ≤ 1, |x| ≤ (1-s)/2.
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
      dsimp only
      rw [intervalIntegral.integral_const_mul (s^2-1/2) (fun x : ℝ => s^2-x^2),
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

theorem edgeMoment_curvature_integral :
    2 * (∫ s : ℝ in 0..1, ∫ x : ℝ in (-(1-s)/2)..((1-s)/2),
      (s^2+8*x^2-1/2)*((s^2+2*x^2)/4)) = 13/1440 := by
  calc
    _ = ∫ s : ℝ in 0..1,
        (-122/120)*s^5 + (270/120)*s^4 + (-235/120)*s^3 +
        (125/120)*s^2 + (-45/120)*s^1 + 7/120 := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro s _
      dsimp only
      rw [show (fun x : ℝ => (s^2+8*x^2-1/2)*((s^2+2*x^2)/4)) =
          (fun x : ℝ => (s^4-s^2/2)/4 + ((10*s^2-1)/4)*x^2 + 4*x^4) by
        funext x; ring]
      simp (disch := apply Continuous.intervalIntegrable <;> fun_prop) only
        [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
         integral_pow, intervalIntegral.integral_const, smul_eq_mul]
      ring
    _ = _ := by
      simp (disch := apply Continuous.intervalIntegrable <;> fun_prop) only
        [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
         integral_pow, intervalIntegral.integral_const, smul_eq_mul]
      norm_num

theorem edgeMoment_visible_bound {s x : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hx : |x| ≤ (1-s)/2) :
    (s^2-1/2)*(s^2-x^2) ≤ 1/2 := by
  have hs2 : s^2 ≤ 1 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hs') (by linarith : 0 ≤ 1+s)]
  have hx1 : |x| ≤ 1 := by linarith
  have hx2 := pow_le_pow_left₀ (abs_nonneg x) hx1 2
  rw [sq_abs, one_pow] at hx2
  have h₁ : |s^2-1/2| ≤ 1/2 :=
    abs_le.mpr ⟨by nlinarith only [sq_nonneg s], by linarith⟩
  have h₂ : |s^2-x^2| ≤ 1 := abs_le.mpr
    ⟨by nlinarith only [hx2,sq_nonneg s], by nlinarith only [hs2,sq_nonneg x]⟩
  calc
    _ ≤ |(s^2-1/2)*(s^2-x^2)| := le_abs_self _
    _ ≤ _ := by
      rw [abs_mul]
      simpa using mul_le_mul h₁ h₂ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1/2)

-- H is the cyclic average of the hidden, uncorrected moment tests.
-- The cycle fixes H from the visible integral; chord concavity supplies htest.
theorem edgeMoment_curvature_cap {H γ : ℝ}
    (hcycle : H = 2 * (∫ s : ℝ in 0..1, ∫ x : ℝ in (-(1-s)/2)..((1-s)/2),
      (s^2-1/2)*(s^2-x^2)))
    (htest : H + γ * (2 * (∫ s : ℝ in 0..1, ∫ x : ℝ in (-(1-s)/2)..((1-s)/2),
      (s^2+8*x^2-1/2)*((s^2+2*x^2)/4))) ≤ 0) : γ ≤ -(2/13) := by
  rw [edgeMoment_visible_integral] at hcycle
  rw [edgeMoment_curvature_integral, hcycle] at htest
  linarith only [htest]

end
```
