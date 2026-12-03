```lean
-- The smaller piece of every cut parallel to the middle square admits
-- a single ball certificate. Its radius and axial center both equal 3*s/2.
theorem cut_small_cap_disk_and_chords {s t x y : ℝ}
    (hs : s ≤ 1/2) (ht : t ∈ Icc 0 s) :
    (|x| ≤ Real.sqrt 2 * t →
      (2*t - 3*s/2)^2 + x^2 ≤ (3*s/2)^2) ∧
    ((2*t - 3*s/2)^2 + x^2 + y^2 ≤ (3*s/2)^2 →
      |y| ≤ Real.sqrt 2 * (1-t)) := by
  have hs2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  constructor
  · intro hx
    have hh := mul_self_le_mul_self (abs_nonneg x) hx
    rw [← sq, sq_abs, ← sq, mul_pow, hs2] at hh
    nlinarith only [hh, mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  · intro hb
    have ht' := ht.2.trans hs
    have hn : 0 ≤ Real.sqrt 2 * (1-t) :=
      mul_nonneg (Real.sqrt_nonneg _) (by linarith only [ht'])
    have hg := mul_nonneg (show 0 ≤ 1-2*t by linarith only [ht'])
      (show 0 ≤ 2-3*t by linarith only [ht'])
    have hy : |y|^2 ≤ (Real.sqrt 2 * (1-t))^2 := by
      rw [sq_abs, mul_pow, hs2]
      nlinarith only [hg, hb, sq_nonneg x, mul_nonneg ht.1 (sub_nonneg.mpr hs)]
    nlinarith only [hy, hn, abs_nonneg y,
      sq_nonneg (|y| - Real.sqrt 2 * (1-t))]

#check Real.hasDerivAt_arcsin
#check Real.arcsin_neg_one
#check Real.arcsin_one
#check intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
#check intervalIntegral.intervalIntegrable_deriv_of_nonneg
#check intervalIntegrable_deriv_of_nonneg
#check MonotoneOn.intervalIntegrable_deriv
#check intervalIntegral.integral_deriv_eq_sub'
#check intervalIntegral.integral_comp_mul_left
#check intervalIntegral.integral_comp_sub_left
#check Real.sqrt_mul
#check Real.continuous_arcsin
```
