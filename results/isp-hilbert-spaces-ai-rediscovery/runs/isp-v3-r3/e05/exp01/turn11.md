```lean
open Filter Topology

theorem le_one_of_summable_dyadic_log_bound
    (r : ℝ) (hr : 0 < r) (W : ℕ → ℝ)
    (hs : Summable fun k : ℕ => Real.log (W k) / (2 : ℝ) ^ k)
    (hb : ∀ k : ℕ, r ^ (2 ^ k : ℕ) ≤ W k) : r ≤ 1 := by
  have hlog : Real.log r ≤ 0 := by
    apply le_of_tendsto_of_tendsto' (tendsto_const_nhds (x := Real.log r))
      hs.tendsto_atTop_zero
    intro k
    apply (le_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ k)).mpr
    have h := Real.log_le_log (pow_pos hr _) (hb k)
    rw [Real.log_pow] at h
    simpa [mul_comm] using h
  by_contra! h
  exact (Real.log_pos h).not_ge hlog

#check spectrum.map_pow
#check spectrum.map_inv
#check spectrum.inv_mem_iff
#check spectrum.zero_mem_iff
#check spectrum.map_units_inv
#check Nat.ceil_lt_add_one
#check Nat.le_ceil
#check summable_pow_mul_geometric_of_norm_lt_one
#check summable_norm_pow_mul_geometric_of_norm_lt_one
#check summable_nat_mul_geometric_of_norm_lt_one
#check Summable.of_nonneg_of_le
#check Summable.tendsto_sum_nat_add
#check tendsto_sum_nat_add
#check summable_int_iff_summable_nat_and_neg
#check Real.summable_one_div_nat_pow
#check Real.summable_nat_rpow
#check Real.log_le_log_iff
#check Real.sinc
#check intervalIntegral.integral_exp_mul_complex
#check AddCircle.integral_preimage
```
