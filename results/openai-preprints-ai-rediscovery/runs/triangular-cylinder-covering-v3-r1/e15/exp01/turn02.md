```lean
noncomputable def needlePhi (w x : ℝ) : ℝ :=
  x / Real.sqrt (w^2 + x^2)

noncomputable def needleKernel (w x : ℝ) : ℝ :=
  w^2 / (Real.sqrt (w^2 + x^2))^3

theorem needlePhi_derivative {w : ℝ} (hw : 0 < w) (x : ℝ) :
    HasDerivAt (needlePhi w) (needleKernel w x) x := by
  have hp : 0 < w^2 + x^2 := by positivity
  have H := (hasDerivAt_const x (w^2)).add ((hasDerivAt_id x).pow 2)
  change HasDerivAt (fun y : ℝ => w^2 + y^2) _ x at H
  have hq : HasDerivAt (fun y : ℝ => w^2 + y^2) (2*x) x := by
    convert H using 1 <;> norm_num
  have hd := (hasDerivAt_id x).div (hq.sqrt hp.ne') (Real.sqrt_pos.mpr hp).ne'
  change HasDerivAt (needlePhi w) _ x at hd
  convert hd using 1
  simp only [needleKernel, id_eq, one_mul]
  generalize he : Real.sqrt (w^2 + x^2) = r
  have hr : 0 < r := he ▸ Real.sqrt_pos.mpr hp
  have hsq : w^2 = r^2 - x^2 := by rw [← he, Real.sq_sqrt hp.le]; ring
  rw [hsq]
  field_simp [hr.ne'] <;> ring

theorem needleKernel_continuous {w : ℝ} (hw : 0 < w) : Continuous (needleKernel w) := by
  have hq : Continuous (fun x : ℝ => w^2 + x^2) :=
    continuous_const.add (continuous_id.pow 2)
  exact continuous_const.div ((Real.continuous_sqrt.comp hq).pow 3)
    (fun x => pow_ne_zero 3 (Real.sqrt_pos.mpr (by positivity : 0 < w^2 + x^2)).ne')

theorem needleKernel_integral {w : ℝ} (hw : 0 < w) (l r : ℝ) :
    (∫ x in l..r, needleKernel w x) = needlePhi w r - needlePhi w l := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro x _
    exact needlePhi_derivative hw x
  · exact (needleKernel_continuous hw).intervalIntegrable _ _

theorem needleKernel_of_sq_le {w x y : ℝ} (hw : 0 < w) (hxy : x^2 ≤ y^2) :
    needleKernel w y ≤ needleKernel w x := by
  have hp : 0 < Real.sqrt (w^2 + x^2) := Real.sqrt_pos.mpr (by positivity)
  have hr := Real.sqrt_le_sqrt (add_le_add_right hxy (w^2))
  exact div_le_div_of_nonneg_left (sq_nonneg w) (pow_pos hp 3)
    (pow_le_pow_left₀ hp.le hr 3)

theorem needlePhi_odd (w x : ℝ) : needlePhi w (-x) = -needlePhi w x := by
  simp [needlePhi]

#check antitoneOn_of_deriv_nonpos
#check interior_subset
#check convex_Ici
#check HasDerivAt.comp
#check intervalIntegral.integral_mono_on
#check intervalIntegral.integral_comp_add_right
#check intervalIntegral.integral_congr
#check HasDerivAt.const_mul
#check Real.hasDerivAt_sqrt
```
