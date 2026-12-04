```lean
open ContDiff Set InnerProductSpace MeasureTheory
open scoped Interval
private abbrev RadE := EuclideanSpace ℝ (Fin 3)

#find HasFDerivAt (fun x => ∫ s in _.._, _ x s) _ _
#find ContDiff ℝ _ (fun x => ∫ s in _.._, _ x s)
#find ContDiffOn ℝ _ (fun x => ∫ s in _.._, _ x s) _
#check hasFDerivAt_integral_of_dominated_of_fderiv_le
#check hasFDerivAt_integral_of_dominated_loc_of_lip
#check intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
#check intervalIntegral.hasFDerivAt_integral_of_contDiff
#check intervalIntegral.contDiff_parametric_intervalIntegral_of_contDiff
#check intervalIntegral.integral_comp_commCLM
#check ContinuousLinearMap.intervalIntegral_comp_comm
#check ContinuousLinearMap.integral_comp_comm
#check intervalIntegral.integral_apply
#check intervalIntegral.integral_eq_sub_of_hasDerivAt
#check intervalIntegral.integral_deriv_eq_sub
#check hasGradientAt_iff_hasFDerivAt
#check InnerProductSpace.toDual_apply
#check HasFDerivAt.comp_hasDerivAt
#check HasDerivAt.inner
#check HasDerivAt.smul_const
#check HasDerivAt.const_smul
#check IsCompact.exists_bound_of_continuousOn
#check ContDiff.continuous_fderiv
#check ContDiffOn.fderivWithin
#check ContDiffOn.fderivWithin_apply
#check IsSymmSndFDerivWithinAt
#check ContDiffAt.isSymmSndFDerivAt

private theorem radial_endpoint_derivative
    {R : RadE → RadE} (hR : ContDiff ℝ 1 R)
    (hs : ∀ y a b, inner ℝ (fderiv ℝ R y a) b = inner ℝ (fderiv ℝ R y b) a)
    (x h : RadE) (s : ℝ) :
    HasDerivAt (fun r : ℝ => r * inner ℝ (R (r • x)) h)
      (inner ℝ (fderiv ℝ R (s • x) (s • h)) x + inner ℝ (R (s • x)) h) s := by
  have ha := ((hR.differentiable one_ne_zero (s • x)).hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_id s).smul_const x))
  have hb := (hasDerivAt_id s).mul (ha.inner ℝ (hasDerivAt_const s h))
  convert hb using 1 <;> simp [real_inner_smul_left, hs (s • x) h x, add_comm]
```

