```lean
noncomputable def needlePhi (w x : ℝ) : ℝ := x / Real.sqrt (w^2+x^2)
noncomputable def needleKernel (w x : ℝ) : ℝ := w^2 / (Real.sqrt (w^2+x^2))^3
noncomputable def needleLayer (w x : ℝ) : ℝ := 3*w^2*x / (Real.sqrt (w^2+x^2))^5

private theorem needle_sq_deriv (w x : ℝ) :
    HasDerivAt (fun y : ℝ => w^2+y^2) (2*x) x := by
  have H := (hasDerivAt_const x (w^2)).add ((hasDerivAt_id x).pow 2)
  change HasDerivAt (fun y : ℝ => w^2+y^2) _ x at H
  convert H using 1 <;> norm_num

theorem needlePhi_derivative {w : ℝ} (hw : 0 < w) (x : ℝ) :
    HasDerivAt (needlePhi w) (needleKernel w x) x := by
  have hp : 0 < w^2+x^2 := by positivity
  have hd := (hasDerivAt_id x).div ((needle_sq_deriv w x).sqrt hp.ne')
    (Real.sqrt_pos.mpr hp).ne'
  change HasDerivAt (needlePhi w) _ x at hd
  convert hd using 1
  simp only [needleKernel, id_eq, one_mul]
  generalize he : Real.sqrt (w^2+x^2) = r
  have hr : 0 < r := he ▸ Real.sqrt_pos.mpr hp
  have hsq : w^2 = r^2-x^2 := by rw [← he, Real.sq_sqrt hp.le]; ring
  rw [hsq]
  field_simp [hr.ne']

theorem needleLayer_derivative {w : ℝ} (hw : 0 < w) (x : ℝ) :
    HasDerivAt (needleKernel w) (-(needleLayer w x)) x := by
  have hp : 0 < w^2+x^2 := by positivity
  have hr := Real.sqrt_pos.mpr hp
  have H := (hasDerivAt_const x (w^2)).div
    (((needle_sq_deriv w x).sqrt hp.ne').pow 3) (pow_ne_zero 3 hr.ne')
  change HasDerivAt (needleKernel w) _ x at H
  convert H using 1
  unfold needleLayer
  simp only [Pi.pow_apply]
  generalize he : Real.sqrt (w^2+x^2) = r
  have hr' : 0 < r := he ▸ hr
  field_simp [hr'.ne'] <;> ring

theorem needleLayer_continuous {w : ℝ} (hw : 0 < w) : Continuous (needleLayer w) := by
  have hq : Continuous (fun x : ℝ => w^2+x^2) :=
    continuous_const.add (continuous_id.pow 2)
  exact (continuous_const.mul continuous_id).div
    ((Real.continuous_sqrt.comp hq).pow 5)
    (fun x => pow_ne_zero 5 (Real.sqrt_pos.mpr (by positivity : 0 < w^2+x^2)).ne')

theorem needleLayer_representation {w l R : ℝ} (hw : 0 < w) (hl : 0 ≤ l) (hR : l ≤ R) :
    l * needleKernel w R + (∫ r : ℝ in 0..R, min l r * needleLayer w r) =
      needlePhi w l := by
  let M (r : ℝ) := min l r * needleLayer w r
  have hN := needleLayer_continuous hw
  have hM : Continuous M := (continuous_const.min continuous_id).mul hN
  let G (x : ℝ) := needlePhi w x - x * needleKernel w x
  have hG (x : ℝ) : HasDerivAt G (x * needleLayer w x) x := by
    have H := (needlePhi_derivative hw x).sub
      ((hasDerivAt_id x).mul (needleLayer_derivative hw x))
    change HasDerivAt G _ x at H
    convert H using 1 <;> simp only [id_eq] <;> ring
  have h₁ : (∫ r in (0:ℝ)..l, M r) = G l - G 0 := by
    calc
      _ = ∫ r in (0:ℝ)..l, r * needleLayer w r := by
        apply intervalIntegral.integral_congr
        intro r hr
        rw [uIcc_of_le hl] at hr
        simp only [M, min_eq_right hr.2]
      _ = _ := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => hG x) ((continuous_id.mul hN).intervalIntegrable 0 l)
  have h₂ : (∫ r in l..R, M r) = -l * needleKernel w R - -l * needleKernel w l := by
    calc
      _ = ∫ r in l..R, l * needleLayer w r := by
        apply intervalIntegral.integral_congr
        intro r hr
        rw [uIcc_of_le hR] at hr
        simp only [M, min_eq_left hr.1]
      _ = _ := by
        apply intervalIntegral.integral_eq_sub_of_hasDerivAt
        · intro x _
          convert (needleLayer_derivative hw x).const_mul (-l) using 1 <;> ring
        · exact (continuous_const.mul hN).intervalIntegrable l R
  have H := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hM.intervalIntegrable 0 l) (hM.intervalIntegrable l R)
  rw [h₁,h₂] at H
  change l * needleKernel w R + (∫ r in (0:ℝ)..R, M r) = needlePhi w l
  rw [← H]
  simp only [G, needlePhi, zero_div, zero_mul, sub_zero]
  ring

theorem needleLayer_overlap_cap {w l R : ℝ} (hw : 0 < w) (hl : 0 ≤ l) (hR : l ≤ R)
    (overlap : ℝ → ℝ) (hi : IntervalIntegrable (fun r => overlap r * needleLayer w r)
      volume 0 R) (h : ∀ r ∈ Icc 0 R, overlap r ≤ min l r) :
    l * needleKernel w R + (∫ r : ℝ in 0..R, overlap r * needleLayer w r) ≤
      needlePhi w l := by
  rw [← needleLayer_representation hw hl hR]
  refine add_le_add le_rfl ?_
  apply intervalIntegral.integral_mono_on (hl.trans hR) hi
    (((continuous_const.min continuous_id).mul (needleLayer_continuous hw)).intervalIntegrable 0 R)
  intro r hr
  have hr₀ := hr.1
  apply mul_le_mul_of_nonneg_right (h r hr)
  unfold needleLayer
  positivity

theorem needleArsinh_derivative {w : ℝ} (hw : 0 < w) (x : ℝ) :
    HasDerivAt (fun y : ℝ => Real.arsinh (y/w)) (1 / Real.sqrt (w^2+x^2)) x := by
  have hp : 0 < w^2+x^2 := by positivity
  have he : (Real.sqrt (w^2+x^2)/w)^2 = 1+(x/w)^2 := by
    rw [div_pow, Real.sq_sqrt hp.le, div_pow]
    field_simp [hw.ne'] <;> ring
  have hroot : Real.sqrt (1+(x/w)^2) = Real.sqrt (w^2+x^2)/w := by
    rw [← he, Real.sqrt_sq (div_nonneg (Real.sqrt_nonneg _) hw.le)]
  have H := (Real.hasDerivAt_arsinh (x/w)).comp x ((hasDerivAt_id x).div_const w)
  change HasDerivAt (fun y : ℝ => Real.arsinh (y/w)) _ x at H
  convert H using 1
  rw [hroot]
  field_simp [hw.ne', (Real.sqrt_pos.mpr hp).ne']

theorem needle_quadratic_profile_integral {w : ℝ} (hw : 0 < w) (a b : ℝ) :
    (∫ x : ℝ in 0..1, (a+b*x) * needlePhi w x) =
      a*(Real.sqrt (w^2+1)-w) +
        b/2*(Real.sqrt (w^2+1) - w^2*Real.arsinh (1/w)) := by
  let F (x : ℝ) := a*Real.sqrt (w^2+x^2) +
    b/2*(x*Real.sqrt (w^2+x^2) - w^2*Real.arsinh (x/w))
  have hd (x : ℝ) : HasDerivAt F ((a+b*x)*needlePhi w x) x := by
    have hp : 0 < w^2+x^2 := by positivity
    have h := (needle_sq_deriv w x).sqrt hp.ne'
    have H := (h.const_mul a).add
      ((((hasDerivAt_id x).mul h).sub ((needleArsinh_derivative hw x).const_mul (w^2))).const_mul (b/2))
    change HasDerivAt F _ x at H
    convert H using 1
    simp only [needlePhi, id_eq, one_mul]
    generalize he : Real.sqrt (w^2+x^2) = r
    have hr : 0 < r := he ▸ Real.sqrt_pos.mpr hp
    have hs : w^2 = r^2-x^2 := by rw [← he, Real.sq_sqrt hp.le]; ring
    rw [hs]
    field_simp [hr.ne'] <;> ring
  have hPhi : Continuous (needlePhi w) :=
    continuous_iff_continuousAt.mpr fun x => (needlePhi_derivative hw x).continuousAt
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun x _ => hd x)
    (((continuous_const.add (continuous_const.mul continuous_id)).mul hPhi).intervalIntegrable 0 1)
  simpa [F, Real.sqrt_sq hw.le] using H
```
