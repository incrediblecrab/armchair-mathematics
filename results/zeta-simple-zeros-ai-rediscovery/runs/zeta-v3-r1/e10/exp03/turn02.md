```lean
open Complex Set Filter Metric
open scoped Topology

#check Real.circleAverage_mono_on
#check Real.circleAverage_mono
#check Real.circleAverage_const
#find Real.circleAverage _ _ _ ≤ Real.circleAverage _ _ _
#check MeromorphicOn.divisor_apply
#check AnalyticOnNhd.divisor_nonneg
#check AnalyticAt.meromorphicOrderAt_eq
#check AnalyticAt.analyticOrderAt_ne_top
#check analyticOrderAt_eq_zero
#check analyticOrderAt_eq_top
#check meromorphicOrderAt_eq_zero
#check AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
#check AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
#check isPreconnected_closedBall
#check Function.locallyFinsuppWithin.finiteSupport
#check Function.locallyFinsuppWithin.finiteSupport_of_isCompact
#check Function.locallyFinsuppWithin.supportWithinDomain
#check finsum_eq_sum_of_support_subset
#check Finset.sum_le_sum_of_subset_of_nonneg
#check finsum_le_finsum
#check CircleIntegrable.log_norm_meromorphicOn
#check MeromorphicOn.circleIntegrable_log_norm
#check ContinuousOn.circleIntegrable
#check Real.log_le_log
#check HurwitzZeta.expZeta_one_half
#check hasDerivAt_ofReal_cpow_const
#check Complex.hasDerivAt_ofReal_cpow
#find HasDerivAt (fun x : ℝ => (x : ℂ) ^ _) _ _
#check intervalIntegral.norm_integral_le_integral_norm
#check intervalIntegral.integral_eq_sub_of_hasDerivAt
#check Complex.differentiableOn_iff_analyticOnNhd
#check AnalyticAt.eventually_eq_zero_or_eventually_ne_zero
```
