```lean
open MeasureTheory
open scoped Interval

theorem crossing_segment {a b c : ℝ} {σ g v : ℝ → ℝ} (hab : a ≤ b)
    (hσ : ∀ x ∈ Set.Ioo a b, σ x = c)
    (hg : ∀ x ∈ Set.uIcc a b, HasDerivAt g (v x) x)
    (hv : IntervalIntegrable v volume a b) :
    (∫ x in a..b, σ x * v x) = c * (g b - g a) := by
  calc
    (∫ x in a..b, σ x * v x) = ∫ x in a..b, c * v x := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [MeasureTheory.ae_ne volume b] with x hxb hx
      have hx' : x ∈ Set.Ioc a b := by simpa [hab] using hx
      rw [hσ x ⟨hx'.1, lt_of_le_of_ne hx'.2 hxb⟩]
    _ = c * (g b - g a) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_eq_sub_of_hasDerivAt hg hv]

#check intervalIntegral.integral_congr_ae
#check IntervalIntegrable.congr_ae
#check intervalIntegral.integral_add_adjacent_intervals
#check Real.arctan_lt_pi_div_two
#check Real.neg_pi_div_two_lt_arctan
```
