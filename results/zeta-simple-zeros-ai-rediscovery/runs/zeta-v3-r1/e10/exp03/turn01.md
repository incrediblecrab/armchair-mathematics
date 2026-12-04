```lean
open Complex Set Filter Metric
open scoped Topology

#check circleAverage
#check Real.circleAverage
#check circleAverage_mono_on_of_le_circle
#check circleAverage_mono_on
#check circleAverage_const
#check MeromorphicOn.divisor
#check Function.locallyFinsuppWithin
#check AnalyticOnNhd.meromorphicOn
#check MeromorphicOn.circleAverage_log_norm
#check AnalyticOnNhd.circleAverage_log_norm
#find _ → circleAverage (fun z : ℂ => Real.log ‖_ z‖) _ _ = _
#find circleAverage _ _ _ ≤ circleAverage _ _ _
#check DifferentiableOn.norm_le_of_forall_mem_frontier_norm_le
#check Complex.norm_le_of_forall_mem_sphere_norm_le
#check AnalyticAt.exists_eq_mul_sub
#check Complex.hasSum_riemannZeta
#check hasSum_nat_add_one_cpow
#check riemannZeta_eq_tsum
#check Complex.norm_cpow_eq_rpow_re_of_pos
#check Complex.hasDerivAt_ofReal_cpow_const
#check HurwitzZeta.expZeta
#check HurwitzZeta.hasSum_expZeta_of_one_lt_re
#check HurwitzZeta.differentiableAt_expZeta
#check Complex.HardyZ
```
