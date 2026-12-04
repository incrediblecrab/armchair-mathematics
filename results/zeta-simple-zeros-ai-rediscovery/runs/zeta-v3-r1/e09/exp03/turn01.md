```lean
namespace PoissonBand

theorem reflected_pair_lower {β : ℝ} (h₀ : 0 < β) (h₁ : β < 1) :
    (4 : ℝ) / 3 ≤ 1 / (2 - β) + 1 / (1 + β) := by
  have ha : 0 < 2 - β := by linarith
  have hb : 0 < 1 + β := by linarith
  rw [div_add_div _ _ ha.ne' hb.ne']
  apply (div_le_div_iff₀ (by norm_num) (mul_pos ha hb)).2
  nlinarith [sq_nonneg (2 * β - 1)]

theorem digamma_summand_le {y n : ℝ} (hy : |y| ≤ 13) (hn : 0 < n) :
    y^2 / (n * (n^2 + y^2)) ≤ 169 / (n * (n^2 + 169)) := by
  have hy₂ : y^2 ≤ 169 := by
    have := mul_self_le_mul_self (abs_nonneg y) hy
    nlinarith [sq_abs y]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  nlinarith only [mul_nonneg (sub_nonneg.mpr hy₂) (pow_nonneg hn.le 3)]

set_option maxHeartbeats 0 in
theorem digamma_endpoint_certificate :
    -(9 / 16 : ℝ) +
      (∑ k ∈ Finset.range 32,
        169 / (((k : ℝ) + 1) * (((k : ℝ) + 1)^2 + 169))) +
      169 / (2 * 32^2) < 259 / 100 := by
  norm_num [Finset.sum_range_succ]

end PoissonBand

#find _ < Real.eulerMascheroniConstant
#find _ ≤ Real.eulerMascheroniConstant
#find ArithmeticFunction.vonMangoldt _ = _
#find Real.log 2 < _
#find _ < 2 ^ (Nat.log2 _ + 1)
```
