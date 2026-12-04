```lean
namespace PoissonBand

theorem log_upper_by_integer_power (n : ℕ) (hn : 0 < n) :
    Real.log (n : ℝ) ≤ (((n ^ 256).log2 + 1 : ℕ) : ℝ) * (694 / 256000) := by
  have hp : (n : ℝ)^256 < (2 : ℝ)^((n^256).log2 + 1) := by
    exact_mod_cast Nat.lt_log2_self (n^256)
  have hl := Real.log_lt_log (pow_pos (Nat.cast_pos.mpr hn) 256) hp
  rw [Real.log_pow, Real.log_pow] at hl
  have h₂ : Real.log 2 ≤ 694 / 1000 := by linarith [Real.log_two_lt_d9]
  have hu := mul_le_mul_of_nonneg_left h₂
    (show 0 ≤ (((n ^ 256).log2 + 1 : ℕ) : ℝ) by positivity)
  linarith only [hl, hu]

def mangoldtMajorant (n : ℕ) : ℚ :=
  if IsPrimePow n then
    (((n.minFac ^ 256).log2 + 1 : ℕ) : ℚ) * (694 / 256000) / (n : ℚ)^2
  else 0

theorem mangoldt_term_le (n : ℕ) (hn : 0 < n) :
    ArithmeticFunction.vonMangoldt n / (n : ℝ)^2 ≤ (mangoldtMajorant n : ℝ) := by
  rw [ArithmeticFunction.vonMangoldt_apply]
  by_cases h : IsPrimePow n
  · simp only [mangoldtMajorant, if_pos h, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast,
      Rat.cast_pow, Rat.cast_ofNat]
    exact div_le_div_of_nonneg_right
      (log_upper_by_integer_power n.minFac (Nat.minFac_pos _)) (sq_nonneg _)
  · simp [mangoldtMajorant, h]

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem mangoldt_rational_certificate :
    (∑ k ∈ Finset.range 1024, mangoldtMajorant (k+1)) +
      (10 * (694 / 1000) + 1) / 1024 < 58 / 100 := by
  decide

set_option maxHeartbeats 0 in
theorem gamma_lower_certificate : (9 / 16 : ℝ) < Real.eulerMascheroniConstant := by
  have h := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant 63
  have hlog : Real.log 64 = 6 * Real.log 2 := by
    calc
      Real.log 64 = Real.log ((2 : ℝ)^6) := by norm_num
      _ = _ := by rw [Real.log_pow]; norm_num
  unfold Real.eulerMascheroniSeq at h
  norm_num [harmonic, Finset.sum_range_succ] at h
  linarith [Real.log_two_lt_d9]

theorem completed_endpoint_certificate :
    3 / 196 + 58 / 100 + (259 / 100) / 2 - Real.log Real.pi / 2 < 4 / 3 := by
  have hp : (2 : ℝ)^13 < Real.pi^8 := calc
    _ < (3.14 : ℝ)^8 := by norm_num
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) Real.pi_gt_d2.le 8
  have hl := Real.log_lt_log (by positivity) hp
  rw [Real.log_pow, Real.log_pow] at hl
  linarith [Real.log_two_gt_d9]

end PoissonBand

#check Real.eulerMascheroniSeq
#check Real.log_le_sub_one_of_pos
#check Rat.cast_def
#check Summable.tsum_le_of_sum_le
#check Real.tsum_le_of_sum_le
#check Finset.sum_range_sub'
#check ArithmeticFunction.vonMangoldt_le_log
#check LSeries_vonMangoldt_eq_deriv_riemannZeta_div
```
