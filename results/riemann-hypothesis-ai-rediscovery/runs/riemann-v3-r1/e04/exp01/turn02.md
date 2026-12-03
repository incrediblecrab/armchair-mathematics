```lean
open MeasureTheory Set
open scoped Interval

-- Match the Szegő kernel Gram matrix with Mellin monomials on (0,1).
-- The Mellin vector at w = 1 - 1/(n+1) is (n+1)x^n.
theorem hardy_mellin_monomial_gram (n m : ℕ) :
    (∫ x : ℝ in 0..1, (((n : ℝ) + 1) * x^n) * (((m : ℝ) + 1) * x^m)) =
      (1 - (1 - 1 / ((n : ℝ) + 1)) * (1 - 1 / ((m : ℝ) + 1)))⁻¹ := by
  simp_rw [mul_mul_mul_comm (((n : ℝ) + 1)) _ (((m : ℝ) + 1)) _, ← pow_add]
  rw [intervalIntegral.integral_const_mul, integral_pow]
  simp only [one_pow, zero_pow (Nat.succ_ne_zero (n + m)), sub_zero]
  push_cast
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have hm : (m : ℝ) + 1 ≠ 0 := by positivity
  have hnm : (n : ℝ) + m + 1 ≠ 0 := by positivity
  have hd : 1 - (1 - 1 / ((n : ℝ) + 1)) * (1 - 1 / ((m : ℝ) + 1)) =
      ((n : ℝ) + m + 1) / (((n : ℝ) + 1) * ((m : ℝ) + 1)) := by
    field_simp
    <;> ring
  rw [hd, inv_div]
  ring

#find LSeries _ _ = _ * _
#find riemannZeta _ = _ - _
#check riemannZeta_eq_tsum_one_div_nat_cpow
#check integral_Ioi_rpow_of_lt
#check integrableOn_Ioi_rpow_of_lt
#check MeasureTheory.integral_mono_of_nonneg
#check Int.fract_nonneg
#check Int.fract_lt_one
#check Real.measurable_fract
```
