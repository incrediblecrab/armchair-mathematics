```lean
theorem cayley_term_majorant (c : ℕ → ℝ) (hc : ∀ j, 0 ≤ c j)
    {r R : ℝ} (hR : 0 < R) (hrR : r ≤ R) {w : ℂ} (hw : ‖w‖ ≤ r)
    (n k : ℕ) :
    ‖(c (n + k) : ℂ) * w ^ (n + k)‖ ≤
      (r / R) ^ k * (c (n + k) * R ^ (n + k)) := by
  calc
    ‖(c (n + k) : ℂ) * w ^ (n + k)‖ =
        c (n + k) * (‖w‖ ^ n * ‖w‖ ^ k) := by
      simp [norm_mul, norm_pow, pow_add, Real.norm_eq_abs, abs_of_nonneg (hc _)]
    _ ≤ c (n + k) * (R ^ n * r ^ k) := by
      apply mul_le_mul_of_nonneg_left _ (hc _)
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hw.trans hrR) n)
        (pow_le_pow_left₀ (norm_nonneg _) hw k) (by positivity) (by positivity)
    _ = (r / R) ^ k * (c (n + k) * R ^ (n + k)) := by
      rw [div_pow, pow_add]
      field_simp [hR.ne'] <;> ring

#check Summable.of_norm_bounded
#check Summable.sum_add_tsum_nat_add
#check summable_nat_add_iff
#check norm_tsum_le_tsum_norm
#check Summable.tsum_le_tsum
#check completedRiemannZeta₀
#find completedRiemannZeta _ = _
#find riemannZeta (2 * _) = _
```
