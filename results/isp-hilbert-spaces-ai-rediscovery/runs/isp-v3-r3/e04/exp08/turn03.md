```lean
open Filter in
example {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hlim : Tendsto g (cocompact ℂ) (nhds 0)) (z : ℂ) : g z = 0 := by
  exact?

#check Differentiable.apply_eq_of_tendsto_cocompact
#check Continuous.bounded_above_of_compact_support
#check Metric.isBounded_range_iff
#check Metric.isBounded_iff_subset_closedBall
#check Filter.tendsto_cocompact_cocompact
#check isCompact_closedBall
#check IsCompact.isBounded
#check IsOpen.eventually_mem
#check DifferentiableAt.congr_of_eventuallyEq
#check ContinuousLinearMap.differentiable
#check ContinuousLinearMap.apply
#check ContinuousLinearMap.flip
#check NormedSpace.operatorNorm_le_bound
#check ContinuousLinearMap.le_opNorm
#check norm_sub_norm_le
#check lp.single
#check lp.norm_apply_le_norm
#check lp.evalCLM
#check lp.mapCLM
#check lp.linearIsometryEquivReindex
```
