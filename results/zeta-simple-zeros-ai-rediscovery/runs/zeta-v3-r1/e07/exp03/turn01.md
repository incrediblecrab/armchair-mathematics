```lean
namespace LaplaceCutoff

theorem pointwise_minorant (p : Prop) [Decidable p] {g s T : ℝ}
    (hg : 0 ≤ g) (hs : 0 ≤ s) (hscale : s * T = Real.log 32) :
    32 * (if p then Real.exp (-(2 * s * g)) else 0) ≤
      Real.exp (-(s * g)) + 31 * (if p ∧ g ≤ T then 1 else 0) := by
  have hx := (Real.exp_pos (-(s * g))).le
  have hx1 : Real.exp (-(s * g)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hs hg))
  have hsq : Real.exp (-(2 * s * g)) =
      Real.exp (-(s * g)) * Real.exp (-(s * g)) := by
    rw [← Real.exp_add]
    congr 1 <;> ring
  by_cases hp : p
  · by_cases hT : g ≤ T
    · simp only [if_pos hp, if_pos (And.intro hp hT), hsq]
      nlinarith [mul_nonneg (sub_nonneg.mpr hx1)
        (show 0 ≤ 32 * Real.exp (-(s * g)) + 31 by positivity)]
    · have htail : 32 * Real.exp (-(s * g)) ≤ 1 := calc
        32 * Real.exp (-(s * g)) = Real.exp (Real.log 32 - s * g) := by
          rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 32)]
        _ ≤ 1 := Real.exp_le_one_iff.mpr (sub_nonpos.mpr
          (hscale ▸ mul_le_mul_of_nonneg_left (le_of_not_ge hT) hs))
      simp only [if_pos hp, if_neg (fun h : p ∧ g ≤ T => hT h.2), hsq]
      nlinarith [mul_nonneg (sub_nonneg.mpr htail) hx]
  · simp [hp, hx]

theorem finite_minorant {ι : Type*} (F : Finset ι) (g : ι → ℝ)
    (p : ι → Prop) [DecidablePred p] {s T : ℝ}
    (hg : ∀ i ∈ F, 0 ≤ g i) (hs : 0 ≤ s) (hscale : s * T = Real.log 32) :
    32 * (∑ i ∈ F, if p i then Real.exp (-(2 * s * g i)) else 0) ≤
      (∑ i ∈ F, Real.exp (-(s * g i))) +
        31 * (∑ i ∈ F, if p i ∧ g i ≤ T then (1 : ℝ) else 0) := by
  simpa only [Finset.mul_sum, ← Finset.sum_add_distrib] using
    (Finset.sum_le_sum (s := F) fun i hi =>
      pointwise_minorant (p i) (hg i hi) hs hscale)

end LaplaceCutoff

#check Summable.tsum_le_tsum
#check Summable.of_nonneg_of_le
#check MeasureTheory.tendsto_integral_filter_of_dominated_convergence
#check MeasureTheory.integral_tsum
```
