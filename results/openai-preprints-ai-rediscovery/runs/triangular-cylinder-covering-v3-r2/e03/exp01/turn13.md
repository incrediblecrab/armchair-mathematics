```lean
open scoped ENNReal Interval

#check MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul
#check MeasureTheory.integral_image_eq_integral_abs_deriv_smul
#check intervalIntegral.integral_comp_mul_deriv
#check intervalIntegral.integral_comp_mul_deriv'
#check intervalIntegral.integral_comp_mul_deriv''
#check Real.strictMonoOn_sin
#check Real.sin_arcsin
#check Real.arcsin_lt_pi_div_two
#check Real.neg_pi_div_two_lt_arcsin
#check Real.cos_pos_of_mem_Ioo
#check MeasureTheory.ofReal_integral_eq_lintegral_ofReal
#check MeasureTheory.withDensity_apply
#check MeasureTheory.lintegral_indicator
#check MeasureTheory.lintegral_map
#check MeasureTheory.Measure.map_apply_of_aemeasurable
#check MeasureTheory.MeasurePreserving.lintegral_comp

-- Exact slice chart. At radius rho its first coordinate controls U,
-- and the two rotated coordinates (-u ± sqrt(2)*v)/sqrt(3) control V,W.
-- Thus one uniform disk marginal and planar rotation invariance suffice.
theorem capSlice_chart (R D e u v rho : ℝ)
    (hρ : rho^2 = R^2-D^2/2) :
    let k := Real.sqrt 2
    let x := e/4+D/2+rho*u/k
    let y := e/4+rho*v
    let t := 1/2+D/2-rho*u/k
    let p := 1/2-D/2
    let w := rho/k
    x+t = 1/2+e/4+D ∧
    R^2-((x-e/4)^2+(y-e/4)^2+(t-1/2)^2) = rho^2*(1-u^2-v^2) ∧
    1-t = p+w*u ∧
    (t+y)/2 = (1-p+e/4)/2 + w*(-u+k*v)/2 ∧
    (t-y)/2 = (1-p-e/4)/2 + w*(-u-k*v)/2 := by
  dsimp only
  have hk : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hk' : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨by ring, ?_, by ring, ?_, ?_⟩
  · field_simp [hk]
    linear_combination (norm := ring_nf) (-(Real.sqrt 2)^2)*hρ +
      (rho^2*u^2)*(hk')
  · field_simp [hk] <;> ring
  · field_simp [hk] <;> ring
```
