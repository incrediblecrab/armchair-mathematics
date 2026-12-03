```lean
namespace LinkEntropy

open Finset
variable {V : Type*}

theorem powerset_weight (h : Finset V) (q : ℝ) :
    ∑ j ∈ h.powerset, q ^ j.card = (1 + q) ^ h.card := by
  classical
  symm
  calc
    (1 + q) ^ h.card = ∏ _i ∈ h, (q + 1) := by simp [add_comm]
    _ = _ := by
      rw [Finset.prod_add]
      simp

theorem log_count (h : Finset V) (F : Finset (Finset V))
    (hsub : F ⊆ h.powerset) (hne : F.Nonempty) (μ x : ℝ)
    (hμ : ∑ j ∈ F, (j.card : ℝ) = (F.card : ℝ) * μ) :
    Real.log (F.card : ℝ) ≤ μ * x + (h.card : ℝ) * Real.log (1 + Real.exp (-x)) := by
  classical
  have hp : (0 : ℝ) < F.card := by exact_mod_cast hne.card_pos
  have ht (j : Finset V) :
      Real.exp (-(x * μ)) * (1 + x * (μ - j.card)) ≤ (Real.exp (-x)) ^ j.card := by
    calc
      _ ≤ Real.exp (-(x * μ)) * Real.exp (x * (μ - j.card)) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        linarith [Real.add_one_le_exp (x * (μ - j.card))]
      _ = _ := by
        rw [← Real.exp_add, ← Real.exp_nat_mul]
        congr 1
        ring
  have hc : ∑ j ∈ F, (1 + x * (μ - (j.card : ℝ))) = (F.card : ℝ) := by
    rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, hμ]
    simp [nsmul_eq_mul]
  have hw : Real.exp (-(x * μ)) * (F.card : ℝ) ≤
      (1 + Real.exp (-x)) ^ h.card := by
    calc
      _ = ∑ j ∈ F, Real.exp (-(x * μ)) * (1 + x * (μ - j.card)) := by
        rw [← mul_sum, hc]
      _ ≤ ∑ j ∈ F, (Real.exp (-x)) ^ j.card := sum_le_sum fun j _ => ht j
      _ ≤ ∑ j ∈ h.powerset, (Real.exp (-x)) ^ j.card :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = _ := powerset_weight _ _
  have hl := Real.log_le_log (mul_pos (Real.exp_pos _) hp) hw
  rw [Real.log_mul (Real.exp_pos _).ne' hp.ne', Real.log_exp, Real.log_pow] at hl
  linarith

end LinkEntropy
```
