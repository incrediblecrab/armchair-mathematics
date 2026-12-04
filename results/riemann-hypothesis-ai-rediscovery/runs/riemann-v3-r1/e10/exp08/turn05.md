```lean
theorem spline_prime_gap {β : ℝ} (hβ : 1/2 ≤ β) :
    1/50 < Real.log 4 -
      (Real.exp (-β * Real.log 2) + Real.exp (-β * Real.log 3)/2 +
       Real.exp (-β * Real.log 4)/4 + Real.exp (-β * Real.log 5)/2) := by
  have bound (q u : ℝ) (hq : 1 ≤ q) (hu : 0 ≤ u) (hs : q⁻¹ ≤ u^2) :
      Real.exp (-β * Real.log q) ≤ u := by
    have hsq : Real.exp (-β * Real.log q)^2 ≤ q⁻¹ := calc
      _ = Real.exp (-β * Real.log q + -β * Real.log q) := by rw [Real.exp_add, pow_two]
      _ ≤ Real.exp (-Real.log q) := Real.exp_le_exp.mpr (by
        nlinarith only [mul_nonneg (sub_nonneg.mpr hβ) (Real.log_nonneg hq)])
      _ = _ := by rw [Real.exp_neg, Real.exp_log (lt_of_lt_of_le zero_lt_one hq)]
    by_contra! h
    nlinarith only [hsq, hs, mul_self_lt_mul_self hu h]
  have hlog : (70:ℝ)/51 ≤ Real.log 4 := by
    have hp : (51/50:ℝ)^70 ≤ 4 := by norm_num
    have h := Real.log_le_log (by positivity) hp
    rw [Real.log_pow] at h
    have ht := Real.add_one_le_exp (-Real.log (51/50))
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ) < 51/50)] at ht
    norm_num at ht h ⊢
    linarith
  linarith only [hlog,
    bound 2 (708/1000) (by norm_num) (by norm_num) (by norm_num),
    bound 3 (578/1000) (by norm_num) (by norm_num) (by norm_num),
    bound 4 (1/2) (by norm_num) (by norm_num) (by norm_num),
    bound 5 (448/1000) (by norm_num) (by norm_num) (by norm_num)]

open MeasureTheory Set in
theorem spline_arch_integrated (K : ℝ → ℝ)
    (h₁ : IntervalIntegrable K volume 0 (Real.log 2))
    (h₂ : IntervalIntegrable K volume (Real.log 2) (Real.log 3))
    (h₃ : IntervalIntegrable K volume (Real.log 3) (Real.log 6))
    (hl : ∀ v ∈ Icc 0 (Real.log 2), 1/2 ≤ K v)
    (hm : ∀ v ∈ Icc (Real.log 2) (Real.log 3), 0 ≤ K v)
    (hr : ∀ v ∈ Icc (Real.log 3) (Real.log 6), -(1/2) ≤ K v) :
    0 ≤ ∫ v in (0:ℝ)..Real.log 6, K v := by
  have hab : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hbc : Real.log 2 ≤ Real.log 3 := Real.log_le_log (by norm_num) (by norm_num)
  have hcd : Real.log 3 ≤ Real.log 6 := Real.log_le_log (by norm_num) (by norm_num)
  have a := intervalIntegral.integral_mono_on hab
    (intervalIntegrable_const (c := (1/2:ℝ))) h₁ hl
  have b := intervalIntegral.integral_mono_on hbc
    (intervalIntegrable_const (c := (0:ℝ))) h₂ hm
  have c := intervalIntegral.integral_mono_on hcd
    (intervalIntegrable_const (c := (-(1/2):ℝ))) h₃ hr
  simp only [intervalIntegral.integral_const, smul_eq_mul] at a b c
  rw [← intervalIntegral.integral_add_adjacent_intervals (h₁.trans h₂) h₃,
    ← intervalIntegral.integral_add_adjacent_intervals h₁ h₂]
  have he : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  linarith
```
