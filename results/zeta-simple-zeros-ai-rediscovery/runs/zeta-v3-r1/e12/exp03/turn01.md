```lean
namespace TwoRealSamples

noncomputable section

def K (a u : ℝ) : ℝ := a / (a^2 + u^2)

theorem sample_difference (u : ℝ) :
    (10 / 3) * (K 1 u - K 2 u / 2) =
      10 / ((1 + u^2) * (4 + u^2)) := by
  have h₁ : 0 < 1 + u^2 := by positivity
  have h₄ : 0 < 4 + u^2 := by positivity
  norm_num [K] <;> field_simp [h₁.ne', h₄.ne'] <;> ring

theorem unit_majorant (u : ℝ) :
    (if 0 ≤ u ∧ u ≤ 1 then (1 : ℝ) else 0) ≤
      (10 / 3) * (K 1 u - K 2 u / 2) := by
  rw [sample_difference]
  split_ifs with hu
  · have hs : u^2 ≤ 1 := by
      nlinarith only [hu.2, mul_nonneg hu.1 (sub_nonneg.mpr hu.2)]
    have hb := mul_le_mul
      (show 1 + u^2 ≤ 2 by linarith)
      (show 4 + u^2 ≤ 5 by linarith) (by positivity) (by norm_num)
    apply (le_div_iff₀ (by positivity : 0 < (1 + u^2) * (4 + u^2))).mpr
    linarith only [hb]
  · positivity

theorem multiset_majorant (Z : Multiset ℝ) :
    ((Z.filter (fun u => 0 ≤ u ∧ u ≤ 1)).card : ℝ) ≤
      (10 / 3) * ((Z.map (K 1)).sum - (Z.map (K 2)).sum / 2) := by
  classical
  refine Multiset.induction_on Z (by simp) ?_
  intro u s ih
  have hp := unit_majorant u
  by_cases hu : 0 ≤ u ∧ u ≤ 1
  · simp [hu] at hp ⊢
    linarith only [hp, ih]
  · simp [hu] at hp ⊢
    linarith only [hp, ih]

end

end TwoRealSamples
```
