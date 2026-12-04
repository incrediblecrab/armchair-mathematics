```lean
open scoped BigOperators

namespace MildCertificate

noncomputable section

def radius (r : ℝ) (i : ℕ) : ℝ := r * 2 ^ i

theorem radius_mass (r : ℝ) (j : ℕ) :
    ∑ i ∈ Finset.range (j + 1), radius r i = 2 * radius r j - r := by
  induction j with
  | zero => simp [radius] <;> ring
  | succ j ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [radius, pow_succ]
    ring

theorem dyadic_defect_budget {K r δ : ℝ} {N : ℕ} (W : ℕ → ℝ)
    (hK : 0 ≤ K) (hr : 0 < r) (hd : δ ≤ r / 4)
    (hcap : K * radius r N ≤ 1 / 16)
    (hw : ∀ i < N, K * W i ≤ 1 / 8) :
    ∀ j < N,
      (δ + ∑ i ∈ Finset.range (j + 1),
        K * (2 * W i * radius r i + (radius r i)^2) ≤ radius r j) ∧
      (∑ i ∈ Finset.range (j + 1),
        (2 * K * (W i + radius r i)) * radius r i ≤ (3 / 4) * radius r j) ∧
      2 * K * (W j + radius r j) < 1 := by
  have hm {i j : ℕ} (hij : i ≤ j) : radius r i ≤ radius r j := by
    unfold radius
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hij) hr.le
  have hl (i : ℕ) (hi : i < N) : 2 * K * (W i + radius r i) ≤ 3 / 8 := by
    have hki := (mul_le_mul_of_nonneg_left (hm hi.le) hK).trans hcap
    nlinarith only [hw i hi, hki]
  intro j hj
  have hs : ∑ i ∈ Finset.range (j + 1),
      (2 * K * (W i + radius r i)) * radius r i ≤ (3 / 4) * radius r j := calc
    _ ≤ ∑ i ∈ Finset.range (j + 1), (3 / 8 : ℝ) * radius r i := by
      apply Finset.sum_le_sum
      intro i hi
      have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      apply mul_le_mul_of_nonneg_right (hl i (lt_of_le_of_lt hij hj))
      unfold radius
      positivity
    _ = (3 / 8) * (2 * radius r j - r) := by rw [← Finset.mul_sum, radius_mass]
    _ ≤ _ := by linarith only [hr]
  refine ⟨?_, hs, lt_of_le_of_lt (hl j hj) (by norm_num)⟩
  have hs' : (∑ i ∈ Finset.range (j + 1),
      K * (2 * W i * radius r i + (radius r i)^2)) ≤
      ∑ i ∈ Finset.range (j + 1), (2 * K * (W i + radius r i)) * radius r i := by
    apply Finset.sum_le_sum
    intro i _
    nlinarith only [mul_nonneg hK (sq_nonneg (radius r i))]
  have hrj : r ≤ radius r j := by
    simpa only [radius, pow_zero, mul_one] using hm (Nat.zero_le j)
  calc
    _ ≤ δ + (3 / 4) * radius r j := add_le_add_left (hs'.trans hs) _
    _ ≤ _ := by linarith only [hd, hrj]

end

end MildCertificate

#check ContractingWith.fixedPoint
#check ContractingWith.fixedPoint_isFixedPt
#check LipschitzWith.of_dist_le_mul
#check dist_pi_le_iff
#check dist_le_pi_dist
#check ContinuousLinearMap.le_opNorm
```
