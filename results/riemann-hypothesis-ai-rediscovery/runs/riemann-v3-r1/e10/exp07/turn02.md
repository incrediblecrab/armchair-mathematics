```lean
open Complex Metric Set Filter
open scoped Topology ComplexConjugate

#check circleIntegral
#check logDeriv
#check analyticOrderAt
#check AnalyticAt.analyticOrderAt_eq_natCast
#check AnalyticAt.exists_eventuallyEq_pow_smul_nonzero_iff
#check AnalyticOnNhd
#check AnalyticOnNhd.divisor
#check AnalyticAt.deriv
#check Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable
#check Complex.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
#check circleIntegral.integral_congr
#check circleIntegral.integral_add
#check circleIntegral.integral_const_mul
#check circleIntegral.integral_sub_inv_of_mem_ball
#find (∮ z in C(_, _), _) = (0 : ℂ)
#find (∮ z in C(_, _), _) = _ • _
#find _ • (∮ z in C(_, _), _) = _
#find _ → (Set.Finite {z : ℂ | z ∈ _ ∧ _ z = 0})
#find AnalyticAt ℂ _ _ → _ → ∃ (_ : ℕ) (g : ℂ → ℂ), _
```
