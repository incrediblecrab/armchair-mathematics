```lean
open MeasureTheory Set
open scoped ContDiff

#find (∫ x, fderiv ℝ _ x _) = 0
#find (∫ x, _ (fderiv ℝ _ x _)) = _
#find (∫ x, _ * fderiv ℝ _ x _) = -_
#find (∫ x, lineDeriv ℝ _ x _) = 0
#find (∫ x, deriv _ x) = 0
#check integral_divergence_of_hasFDerivAt_off_countable
#check integral_divergence_of_hasFDerivAt_off_countable_of_equiv
#check integral_eq_zero_of_hasFDerivAt_off_countable_of_integrable
#check HasCompactSupport.fderiv
#check HasCompactSupport.integrable
#check Continuous.integrable_of_hasCompactSupport
#check intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le
#check intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
#check intervalIntegral.integral_eq_sub_of_hasDerivWithinAt
#check LinearMap.trace_eq_matrix_trace
#check LinearMap.trace_eq_sum_diag
#check EuclideanSpace.basisFun
#check EuclideanSpace.basisFun_apply
#check EuclideanSpace.inner_eq_sum_mul
#check OrthonormalBasis.sum_repr
#check PiLp.inner_apply
#check MeasureTheory.integral_integral_swap
#check ContinuousOn.integrableOn_compact
#check HasCompactSupport.smul_left
#check HasCompactSupport.mul_left
#check HasCompactSupport.prod
```
