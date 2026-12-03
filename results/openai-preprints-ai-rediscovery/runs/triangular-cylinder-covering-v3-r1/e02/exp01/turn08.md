```lean
-- Physical coordinates for a half of the middle cut: 0 ≤ t ≤ 1/2,
-- |x| ≤ sqrt 2 * t, |y| ≤ sqrt 2 * (1-t), with axial coordinate 2*t.
-- The ball of radius 3/4 centered at (3/4,0,0) contains the entire
-- projected base triangle, and its full y-chords over that triangle fit.
theorem cut_middle_shadow_in_ball_disk {t x : ℝ} (ht : t ∈ Icc 0 (1/2 : ℝ))
    (hx : |x| ≤ Real.sqrt 2 * t) :
    (2*t - 3/4)^2 + x^2 ≤ (3/4 : ℝ)^2 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have he : (Real.sqrt 2 * t)^2 = 2*t^2 := by rw [mul_pow, hs]
  have hx' := mul_self_le_mul_self (abs_nonneg x) hx
  rw [← sq, sq_abs, ← sq, he] at hx'
  nlinarith only [hx', mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]

theorem cut_middle_ball_chord_fits {t x y : ℝ} (ht : t ∈ Icc 0 (1/2 : ℝ))
    (hb : (2*t - 3/4)^2 + x^2 + y^2 ≤ (3/4 : ℝ)^2) :
    |y| ≤ Real.sqrt 2 * (1-t) := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have he : (Real.sqrt 2 * (1-t))^2 = 2*(1-t)^2 := by rw [mul_pow, hs]
  have hn : 0 ≤ Real.sqrt 2 * (1-t) :=
    mul_nonneg (Real.sqrt_nonneg _) (by linarith only [ht.2])
  have hg := mul_nonneg (show 0 ≤ 1-2*t by linarith only [ht.2])
    (show 0 ≤ 2-3*t by linarith only [ht.2])
  have hy : |y|^2 ≤ (Real.sqrt 2 * (1-t))^2 := by
    rw [sq_abs, he]
    nlinarith only [hg, hb, sq_nonneg x]
  nlinarith only [hy, hn, abs_nonneg y,
    sq_nonneg (|y| - Real.sqrt 2 * (1-t))]

#check Real.deriv_arcsin
#check Real.integral_inv_sqrt_one_sub_sq
#check integral_inv_sqrt_one_sub_sq
#check intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
#check Measure.restrict_le_self
#check Measure.map_mono
```
