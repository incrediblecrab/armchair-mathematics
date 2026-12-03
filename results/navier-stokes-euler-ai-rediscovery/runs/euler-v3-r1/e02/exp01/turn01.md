```lean
open MeasureTheory Set Filter
open scoped Topology RealInnerProductSpace

#check MeasureTheory.integral_fderiv_eq_zero_of_integrable
#check integral_fderiv_eq_zero_of_integrable
#check integral_fderiv_apply_eq_zero_of_integrable
#check integral_divergence_of_hasFDerivAt_off_countable
#check integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
#check integral_deriv_eq_zero_of_integrable
#check EuclideanSpace.basisFun
#check LinearMap.trace_eq_matrix_trace
#check OrthonormalBasis.sum_repr
#check Real.rpow_add_le_add_rpow
#check Real.add_rpow_le_rpow_add
#check Real.rpow_le_rpow_of_nonpos
#check Real.hasDerivAt_rpow_const
#check hasStrictFDerivAt_norm_sq
#check HasFDerivAt.norm_sq
#check MeasureTheory.tendsto_integral_of_dominated_convergence
#check integrable_one_add_norm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasureSpace E] [IsAddHaarMeasure (volume : Measure E)]

#find ∀ (f : E → ℝ) (v : E), _ → _ → _ → ∫ x, fderiv ℝ f x v = 0
#find ∀ {x y z : ℝ}, _ → _ → _ → _ → (x + y) ^ z ≤ x ^ z + y ^ z
```
