```lean
#check gram_finite_cube_obstruction
#check InnerProductSpace.toDual
#check parallelogram_law_with_norm_sq
#check ContinuousLinearMap.opNorm_comp_le
#check ContinuousLinearMap.comp_sub
#check ContinuousLinearMap.sub_comp
#check ContinuousLinearMap.sum_comp
#check ContinuousLinearMap.le_opNorm
#check ContinuousLinearMap.opNorm_le_bound
#check Finset.sum_apply
#check lp
#check lp.single
#check lp.norm_single
#check lp.norm_eq_tsum_rpow
#check lp.norm_eq_tsum
#check lp.coeFn_add
#check lp.coeFn_smul
#check lp.norm_apply_le_norm
#check Real.rpow_one

section
variable (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
#synth InnerProductSpace ℂ (K →L[ℂ] ℂ)
end
```
