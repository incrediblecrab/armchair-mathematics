```lean
open Set Filter Metric
open scoped Topology Laplacian

#check IsLocalMax.deriv_eq_zero
#check IsLocalMax.second_deriv_nonpos
#check IsLocalMax.iteratedDeriv_two_nonpos
#check IsLocalMax.comp_continuous
#check IsCompact.exists_isMaxOn
#check IsMaxOn.isLocalMax
#check isLocalMax_iff
#check strictMonoOn_of_deriv_pos
#check Convex.strictMonoOn_of_deriv_pos
#check Convex.norm_image_sub_le_of_norm_fderiv_le
#check EuclideanSpace.single
#check EuclideanSpace.single_apply
#check InnerProductSpace.laplacian
#check InnerProductSpace.laplacian_eq_sum
#check Real.hasDerivAt_exp
#check Metric.isCompact_closedBall
#check mem_nhds_iff
#check closedBall_mem_nhds
```
