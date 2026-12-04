```lean
noncomputable def needlePhi (w x : ℝ) : ℝ :=
  x / Real.sqrt (w^2 + x^2)

noncomputable def needleKernel (w x : ℝ) : ℝ :=
  w^2 / (Real.sqrt (w^2 + x^2))^3

theorem needlePhi_derivative {w : ℝ} (hw : 0 < w) (x : ℝ) :
    HasDerivAt (needlePhi w) (needleKernel w x) x := by
  have hpos : 0 < w^2 + x^2 := by positivity
  have hq : HasDerivAt (fun y : ℝ => w^2 + y^2) (2*x) x := by
    simpa using (hasDerivAt_const x (w^2)).add ((hasDerivAt_id x).pow 2)
  have hd := (hasDerivAt_id x).div (hq.sqrt hpos.ne') (Real.sqrt_pos.mpr hpos).ne'
  convert hd using 1
  unfold needleKernel
  dsimp
  generalize he : Real.sqrt (w^2 + x^2) = r
  have hr : 0 < r := he ▸ Real.sqrt_pos.mpr hpos
  have heq : w^2 = r^2 - x^2 := by rw [← he, Real.sq_sqrt hpos.le]; ring
  rw [heq]
  field_simp [hr.ne'] <;> ring

theorem needleKernel_continuous {w : ℝ} (hw : 0 < w) : Continuous (needleKernel w) := by
  unfold needleKernel
  apply Continuous.div continuous_const
  · fun_prop
  · intro x
    exact pow_ne_zero _ (Real.sqrt_pos.mpr (by positivity : 0 < w^2 + x^2)).ne'

theorem needleKernel_integral {w : ℝ} (hw : 0 < w) (l r : ℝ) :
    (∫ x in l..r, needleKernel w x) = needlePhi w r - needlePhi w l := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro x _
    exact needlePhi_derivative hw x
  · exact (needleKernel_continuous hw).intervalIntegrable _ _

theorem needleKernel_antitone {w x y : ℝ} (hw : 0 < w) (hx : 0 ≤ x) (hxy : x ≤ y) :
    needleKernel w y ≤ needleKernel w x := by
  have hpos : 0 < Real.sqrt (w^2 + x^2) := Real.sqrt_pos.mpr (by positivity)
  have hroot : Real.sqrt (w^2 + x^2) ≤ Real.sqrt (w^2 + y^2) :=
    Real.sqrt_le_sqrt (add_le_add_right (pow_le_pow_left₀ hx hxy 2) _)
  exact div_le_div_of_nonneg_left (sq_nonneg w) (pow_pos hpos 3)
    (pow_le_pow_left₀ hpos.le hroot 3)

#check concaveOn_of_deriv
#check concaveOn_of_deriv2_nonpos
#check ConcaveOn.le_map_add
#check intervalIntegral.integral_comp_mul_deriv
#check intervalIntegral.integral_comp_mul_left
#check Real.hasDerivAt_arsinh
```
