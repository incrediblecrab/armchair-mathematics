```lean
open scoped Interval
open intervalIntegral

#check intervalIntegral.integral_mono_on
#check intervalIntegral.integral_nonneg
#check intervalIntegral.integral_add_adjacent_intervals
#check intervalIntegral.integral_congr
#check intervalIntegral.integral_const_mul
#check intervalIntegral.integral_sub
#check intervalIntegral.integral_mul_const
#check intervalIntegral.integral_pow
#check Continuous.intervalIntegrable
#check IntervalIntegrable.mono_set
#check Set.uIcc_of_le
#check integral_id
#check integral_pow
#check Continuous.min
#check min_eq_right
#check Fin.sum_univ_three
#check Real.sq_sqrt

/-- A single crossing bounds all prefixes, even if the total masses are unequal. -/
theorem prefix_le_of_single_crossing
    (f h : ℝ → ℝ) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1)
    (hf₀ : IntervalIntegrable f volume 0 x) (hf₁ : IntervalIntegrable f volume x 1)
    (hh₀ : IntervalIntegrable h volume 0 x) (hh₁ : IntervalIntegrable h volume x 1)
    (hcross : ∀ a ∈ Icc (0 : ℝ) x, h a < f a →
      ∀ b ∈ Icc x 1, h b ≤ f b)
    (hmass : (∫ r in (0 : ℝ)..1, f r) ≤ ∫ r in (0 : ℝ)..1, h r) :
    (∫ r in (0 : ℝ)..x, f r) ≤ ∫ r in (0 : ℝ)..x, h r := by
  by_cases hall : ∀ a ∈ Icc (0 : ℝ) x, f a ≤ h a
  · exact intervalIntegral.integral_mono_on hx.1 hf₀ hh₀ hall
  · push_neg at hall
    obtain ⟨a, ha, hlt⟩ := hall
    have htail := intervalIntegral.integral_mono_on hx.2 hh₁ hf₁ (hcross a ha hlt)
    linarith [intervalIntegral.integral_add_adjacent_intervals hf₀ hf₁,
      intervalIntegral.integral_add_adjacent_intervals hh₀ hh₁]
```
