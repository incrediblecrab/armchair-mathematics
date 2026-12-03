```lean
open scoped ENNReal Interval

#check Real.arcsin_eq_integral
#check Real.integral_inv_sqrt_one_sub_sq
#check Real.hasDerivAt_arcsin
#check intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
#check intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le
#check intervalIntegral.integral_eq_sub_of_hasDerivAt_of_nonneg
#check intervalIntegral.integral_comp_div
#check intervalIntegral.integral_comp_mul_left
#check intervalIntegral.integral_comp_add_mul
#check MeasureTheory.integral_Ioo_eq_Icc
#check MeasureTheory.integral_prod
#check MeasureTheory.Measure.volume_eq_prod
#check MeasureTheory.MeasurePreserving.integral_comp
#check MeasureTheory.MeasurePreserving.prod_shear
#check MeasureTheory.measurePreserving_prod_add
#check Real.map_matrix_volume_pi_eq_smul_volume_pi
#check volume_preserving_finTwoArrow
#check intervalIntegral.integral_of_le
#check ENNReal.ofReal_integral_eq_lintegral_ofReal
#check MeasureTheory.lintegral_prod
#check MeasureTheory.Measure.withDensity_apply
```

