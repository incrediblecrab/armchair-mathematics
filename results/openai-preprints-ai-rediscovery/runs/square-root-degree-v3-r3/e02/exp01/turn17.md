```lean
theorem hl_gain_from_bound {A B : ℝ} (ha : A ≤ 1)
    (hd : (3/2 : ℝ) * A + B ≤ 33/14) :
    A * Real.sqrt (1 + Real.sqrt 2) + B ≤ 152/63 ∧
      (152/63 : ℝ) < 1 + Real.sqrt 2 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hlo : (89/63 : ℝ) < Real.sqrt 2 := by
    by_contra! hn
    have h := mul_self_le_mul_self (Real.sqrt_nonneg 2) hn
    nlinarith only [h, hs]
  have hhi : Real.sqrt 2 ≤ 115/81 := by
    nlinarith only [hs, sq_nonneg (Real.sqrt 2 - 115/81)]
  have hr := Real.sq_sqrt (show 0 ≤ 1 + Real.sqrt 2 by positivity)
  have hrlo : (3/2 : ℝ) ≤ Real.sqrt (1 + Real.sqrt 2) := by
    by_contra! hn
    have h := mul_self_le_mul_self (Real.sqrt_nonneg _) hn.le
    nlinarith only [h, hr, hlo]
  have hrhi : Real.sqrt (1 + Real.sqrt 2) ≤ 14/9 := by
    nlinarith only [hr, hhi, sq_nonneg (Real.sqrt (1 + Real.sqrt 2) - 14/9)]
  have h := mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hrlo)
  constructor
  · linarith only [hd, h, hrhi]
  · linarith only [hlo]
```
