```lean
theorem corner_left_ball_full_marginal (s c x y : ℝ)
    (hs : 0 ≤ s) (hs' : s ≤ 1/2) (hc : 1/4 ≤ c) (hc' : c ≤ 3/8)
    (hx : 2*x^2 ≤ s^2) :
    let R₂ := (1/2-c)^2 + 1/8
    (s-c)^2 + x^2 ≤ R₂ ∧
      ((s-c)^2 + x^2 + y^2 ≤ R₂ → 2*y^2 ≤ (1-s)^2) := by
  dsimp only
  constructor
  · nlinarith only [hx, mul_nonneg (sub_nonneg.mpr hs')
      (show 0 ≤ 3*s/2+3/4-2*c by linarith)]
  · intro h
    nlinarith only [h, sq_nonneg x, mul_nonneg (sub_nonneg.mpr hs')
      (show 0 ≤ 2*c+1/4-3*s/2 by linarith)]

theorem corner_ball_mix_secant (A d : ℝ) (hd : 0 < d) :
    8 * (Real.sqrt (A+d/4) - Real.sqrt A) / d ≤ 4 / Real.sqrt d := by
  have hr : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd
  have hr₂ := Real.sq_sqrt hd.le
  have h : Real.sqrt (A+d/4) ≤ Real.sqrt A + Real.sqrt d / 2 := by
    by_cases hA : 0 ≤ A
    · have hB : 0 ≤ A+d/4 := by linarith
      nlinarith only [Real.sq_sqrt hA, Real.sq_sqrt hB, hr₂,
        Real.sqrt_nonneg A, Real.sqrt_nonneg (A+d/4), hr.le,
        mul_nonneg (Real.sqrt_nonneg A) hr.le]
    · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hA), zero_add]
      by_cases hB : 0 ≤ A+d/4
      · nlinarith only [Real.sq_sqrt hB, Real.sqrt_nonneg (A+d/4),
          hr₂, hr.le, le_of_not_ge hA]
      · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hB)]
        positivity
  apply (div_le_div_iff₀ hd hr).2
  nlinarith only [mul_le_mul_of_nonneg_right h hr.le,hr₂]

#check integral_rpow
#check integral_ofReal
#check Real.rpow_neg_one
#check Real.sqrt_eq_rpow
#check intervalIntegral.integral_comp_add_mul
#check intervalIntegral.integral_comp_mul_add
#check intervalIntegral.integral_comp_sub_left
#check intervalIntegral.integral_comp_mul_left
```
