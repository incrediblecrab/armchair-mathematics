```lean
noncomputable def needlePhi (w x : ℝ) : ℝ := x / Real.sqrt (w^2+x^2)
noncomputable def needleKernel (w x : ℝ) : ℝ := w^2 / (Real.sqrt (w^2+x^2))^3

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
  simp [F, Real.sqrt_sq hw.le] at H
  rw [H, one_div]
  ring

theorem needle_profile_mass {w : ℝ} (hw : 0 < w) (c : ℝ) :
    (∫ x : ℝ in 0..1, (1-c*x+(c-1)*x^2) * needleKernel w x) =
      Real.sqrt (w^2+1) - c*w + (c-1)*w^2*Real.arsinh (1/w) := by
  let p (x : ℝ) := 1-c*x+(c-1)*x^2
  let g (x : ℝ) := (c+2*(1-c)*x) * needlePhi w x
  let k (x : ℝ) := p x * needleKernel w x
  have hp (x : ℝ) : HasDerivAt p (-c+2*(c-1)*x) x := by
    have H := ((hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_id x).const_mul c)).add
      (((hasDerivAt_id x).pow 2).const_mul (c-1))
    change HasDerivAt p _ x at H
    convert H using 1 <;> simp only [id_eq] <;> ring
  have hd (x : ℝ) : HasDerivAt (fun z => p z * needlePhi w z) (k x - g x) x := by
    have H := (hp x).mul (needlePhi_derivative hw x)
    change HasDerivAt (fun z => p z * needlePhi w z) _ x at H
    convert H using 1 <;> dsimp only [k,g] <;> ring
  have hK : Continuous (needleKernel w) := by
    have hq : Continuous (fun x : ℝ => w^2+x^2) :=
      continuous_const.add (continuous_id.pow 2)
    exact continuous_const.div ((Real.continuous_sqrt.comp hq).pow 3)
      (fun x => pow_ne_zero 3 (Real.sqrt_pos.mpr (by positivity : 0 < w^2+x^2)).ne')
  have hk : Continuous k :=
    (continuous_iff_continuousAt.mpr fun x => (hp x).continuousAt).mul hK
  have hg : Continuous g := (continuous_const.add (continuous_const.mul continuous_id)).mul
    (continuous_iff_continuousAt.mpr fun x => (needlePhi_derivative hw x).continuousAt)
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun x _ => hd x) ((hk.sub hg).intervalIntegrable 0 1)
  rw [intervalIntegral.integral_sub (hk.intervalIntegrable 0 1) (hg.intervalIntegrable 0 1)] at H
  have he : p 1 = 0 := by dsimp [p]; ring
  simp only [he, zero_mul, show needlePhi w 0 = 0 by simp [needlePhi],
    mul_zero, sub_zero, sub_eq_zero] at H
  change (∫ x : ℝ in 0..1, k x) = _
  rw [H]
  dsimp only [g]
  rw [needle_quadratic_profile_integral hw]
  ring

theorem needle_cone_profile_mass {w : ℝ} (hw : 0 < w) :
    (∫ x : ℝ in 0..1, (1-x)^2 * needleKernel w x) =
      Real.sqrt (w^2+1) - 2*w + w^2*Real.arsinh (1/w) := by
  convert needle_profile_mass hw 2 using 1
  · apply intervalIntegral.integral_congr
    intro x _
    ring
  · ring

theorem needle_parabolic_profile_mass {w : ℝ} (hw : 0 < w) :
    (∫ x : ℝ in 0..1, (1-x^2) * needleKernel w x) =
      Real.sqrt (w^2+1) - w^2*Real.arsinh (1/w) := by
  simpa only [zero_mul, sub_zero, zero_sub, neg_one_mul, neg_mul,
    add_neg_cancel_right, ← sub_eq_add_neg] using needle_profile_mass hw 0
```
