```lean
open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology

namespace ProfileIntegrals

private abbrev X := EuclideanSpace ℝ (Fin 3)

#check MeasureTheory.integral_comp_smul
#check MeasureTheory.integral_comp_smul_of_nonneg
#check MeasureTheory.integral_comp_inv_smul
#check MeasureTheory.integral_sub_right_eq_self
#check MeasureTheory.integral_add_right_eq_self
#check MeasureTheory.integral_const_mul
#check MeasureTheory.integral_mul_const
#check MeasureTheory.norm_integral_le_of_norm_le
#check MeasureTheory.integrable_comp_smul_iff
#check MeasureTheory.Measure.map_addHaar_smul
#check finrank_euclideanSpace
#check abs_real_inner_le_norm
#check Real.hasDerivAt_rpow_const
#check fderiv_const_smul
#check fderiv_const_smul_apply
#check MeasureTheory.integral_comp_comm

theorem work_majorant {U g : X → X} {M : ℝ}
    (hU : Integrable U) (hg : ∀ y, ‖g y‖ ≤ M) :
    |∫ y, ⟪U y, g y⟫_ℝ| ≤ M * ∫ y, ‖U y‖ := by
  calc
    |∫ y, ⟪U y, g y⟫_ℝ| ≤ ∫ y, ‖U y‖ * M := by
      change ‖∫ y, ⟪U y, g y⟫_ℝ‖ ≤ _
      apply norm_integral_le_of_norm_le (hU.norm.mul_const M)
      filter_upwards with y
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (hg y) (norm_nonneg _))
    _ = _ := by rw [integral_mul_const, mul_comm]

example (g : X → ℝ) (r : ℝ) :
    (∫ x, g (r • x)) = |(r ^ Module.finrank ℝ X)⁻¹| • ∫ x, g x := by
  exact?

end ProfileIntegrals
```
