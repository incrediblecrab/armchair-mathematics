```lean
-- The one-dimensional integral controls every projection of the swept
-- ellipse, including both coordinate marginals. Look for an existing
-- arcsine integral before setting up the endpoint limits in Lean.
#check Real.hasDerivAt_arcsin
#check Real.deriv_arcsin
#check Real.continuous_arcsin
#check Real.strictMonoOn_arcsin
#check Real.hasDerivAt_sin
#check Real.sqrt_sq_eq_abs
#check Real.arcsin_one
#check Real.arcsin_neg_one
#check intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
#check intervalIntegral.integral_eq_sub_of_hasDerivAt
#check intervalIntegral.integral_comp_mul_deriv
#check intervalIntegral.integral_comp_mul_deriv'
#check intervalIntegral.integral_comp_sub_mul
#check intervalIntegral.integral_comp_mul_left
#check intervalIntegral.integral_comp_add_right
#check MeasureTheory.integral_ofReal
#check MeasureTheory.ofReal_integral_eq_lintegral_ofReal
#check MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul
#check MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul

example : (∫ x : ℝ in (-1)..1, (Real.sqrt (1-x^2))⁻¹) = Real.pi := by
  exact?
```
