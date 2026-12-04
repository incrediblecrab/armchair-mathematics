```lean
open scoped ENNReal NNReal

private theorem sobolev_26_compact {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {u : V → F} (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) :
    eLpNorm u 6 volume ≤
      (SNormLESNormFDerivOfEqConst F (volume : Measure V) 2 : ℝ≥0∞) *
        eLpNorm (fderiv ℝ u) 2 volume := by
  have H := eLpNorm_le_eLpNorm_fderiv_of_eq (volume : Measure V) hu hc
    (p := (2 : ℝ≥0)) (p' := (6 : ℝ≥0)) (by norm_num)
    (by norm_num [V]) (by norm_num [V])
  simpa using H

#check ENNReal.HolderTriple.mk
#check ENNReal.HolderTriple.of_toReal
#check ENNReal.toReal_eq_toReal
#check ENNReal.toReal_add
#check ENNReal.toReal_le_toReal
#check ENNReal.toReal_mono
#check lpNorm_eq_toReal
#check MemLp.lpNorm_eq_toReal
#check eLpNorm_eq_lintegral_rpow_enorm
#check eLpNorm_norm_rpow
#check eLpNorm_norm_rpow_of_pos
#check eLpNorm_rpow
#check MemLp.norm_rpow
#check MemLp.norm
#check Continuous.memLp_of_hasCompactSupport
#check ContinuousLinearMap.le_opNorm
#check Continuous.clm_apply
#check eLpNorm_norm
#check lintegral_mul_le_Lp_mul_Lq
```

