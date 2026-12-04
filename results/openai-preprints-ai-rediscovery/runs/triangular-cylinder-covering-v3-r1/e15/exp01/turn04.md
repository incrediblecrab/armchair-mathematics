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
  field_simp [hr.ne']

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
  simp [needlePhi] <;> ring

theorem needlePhi_shift_cap {w l : ℝ} (hw : 0 < w) (hl : 0 ≤ l) (s : ℝ) :
    needlePhi w (s+l) - needlePhi w (s-l) ≤ 2 * needlePhi w l := by
  let F (z : ℝ) := needlePhi w (z+l) - needlePhi w (z-l)
  have hd (z : ℝ) :
      HasDerivAt F (needleKernel w (z+l) - needleKernel w (z-l)) z := by
    have hp := (needlePhi_derivative hw (z+l)).comp z ((hasDerivAt_id z).add_const l)
    have hm := (needlePhi_derivative hw (z-l)).comp z ((hasDerivAt_id z).sub_const l)
    have H := hp.sub hm
    change HasDerivAt F _ z at H
    simpa only [mul_one] using H
  have hanti : AntitoneOn F (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici (𝕜 := ℝ) 0)
    · exact (continuous_iff_continuousAt.mpr fun z => (hd z).continuousAt).continuousOn
    · exact fun z _ => (hd z).differentiableAt.differentiableWithinAt
    · intro z hz
      have hz' : 0 ≤ z := interior_subset hz
      rw [(hd z).deriv]
      apply sub_nonpos.mpr (needleKernel_of_sq_le hw _)
      nlinarith only [mul_nonneg hz' hl]
  have hev (z : ℝ) : F (-z) = F z := by
    dsimp only [F]
    rw [show -z+l = -(z-l) by ring, show -z-l = -(z+l) by ring,
      needlePhi_odd, needlePhi_odd]
    ring
  have hpos (z : ℝ) (hz : 0 ≤ z) : F z ≤ F 0 :=
    hanti (by simp : (0 : ℝ) ∈ Ici 0) (show z ∈ Ici 0 from hz) hz
  have H : F s ≤ F 0 := by
    rcases le_total 0 s with h | h
    · exact hpos s h
    · rw [← hev s]
      exact hpos (-s) (neg_nonneg.mpr h)
  simpa only [F, zero_add, zero_sub, needlePhi_odd, sub_neg_eq_add, two_mul] using H

theorem needleKernel_chord {w l d : ℝ} (hw : 0 < w) (hl : 0 ≤ l) (hd₀ : 0 ≤ d)
    (hd : d ≤ Real.sqrt (w^2 + l^2)) (s : ℝ) :
    d * (∫ t : ℝ in 0..1, needleKernel w (s+(2*t-1)*l)) ≤ 1 := by
  by_cases hz : l = 0
  · subst l
    have hd' : d ≤ w := by simpa [Real.sqrt_sq hw.le] using hd
    have hK : needleKernel w s ≤ 1/w := by
      calc
        _ ≤ needleKernel w 0 := needleKernel_of_sq_le hw (by simpa using sq_nonneg s)
        _ = _ := by
          simp only [needleKernel, zero_pow (by decide : 2 ≠ 0), add_zero, Real.sqrt_sq hw.le]
          field_simp [hw.ne']
    simp only [mul_zero, add_zero, intervalIntegral.integral_const, sub_zero, one_smul]
    exact (mul_le_mul_of_nonneg_left hK hd₀).trans (by
      simpa only [div_eq_mul_inv, one_mul] using (div_le_one hw).mpr hd')
  · have hl' : 0 < l := lt_of_le_of_ne hl (Ne.symm hz)
    let f (t : ℝ) := s+(2*t-1)*l
    have hf (t : ℝ) : HasDerivAt f (2*l) t := by
      have H := (((((hasDerivAt_id t).const_mul 2).sub_const 1).mul_const l).const_add s)
      change HasDerivAt f _ t at H
      simpa only [mul_one] using H
    have he := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := 1)
      (fun t _ => hf t) continuousOn_const (needleKernel_continuous hw)
    have h₀ : f 0 = s-l := by dsimp [f]; ring
    have h₁ : f 1 = s+l := by dsimp [f]; ring
    simp only [Function.comp_apply, intervalIntegral.integral_mul_const, h₀, h₁,
      needleKernel_integral hw] at he
    have H : (∫ t in (0:ℝ)..1, needleKernel w (f t)) * (2*l) ≤
        (1 / Real.sqrt (w^2+l^2)) * (2*l) := by
      rw [he]
      convert needlePhi_shift_cap hw hl s using 1 <;> unfold needlePhi <;> ring
    have hi : (∫ t in (0:ℝ)..1, needleKernel w (f t)) ≤ 1 / Real.sqrt (w^2+l^2) := by
      first
      | exact (mul_le_mul_iff_left₀ (show 0 < 2*l by positivity)).mp H
      | exact (mul_le_mul_iff_right₀ (show 0 < 2*l by positivity)).mp H
    exact (mul_le_mul_of_nonneg_left hi hd₀).trans (by
      simpa only [div_eq_mul_inv, one_mul] using
        (div_le_one (Real.sqrt_pos.mpr (by positivity : 0 < w^2+l^2))).mpr hd)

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

theorem needleKernel_second_moment {w : ℝ} (hw : 0 < w) (L : ℝ) :
    (∫ x : ℝ in 0..L, x^2 * needleKernel w x) =
      w^2 * (Real.arsinh (L/w) - needlePhi w L) := by
  let F (x : ℝ) := w^2 * (Real.arsinh (x/w) - needlePhi w x)
  have hd (x : ℝ) : HasDerivAt F (x^2 * needleKernel w x) x := by
    have H := ((needleArsinh_derivative hw x).sub (needlePhi_derivative hw x)).const_mul (w^2)
    change HasDerivAt F _ x at H
    convert H using 1
    unfold needleKernel
    generalize he : Real.sqrt (w^2+x^2) = r
    have hp : 0 < w^2+x^2 := by positivity
    have hr : 0 < r := he ▸ Real.sqrt_pos.mpr hp
    have hs : x^2 = r^2-w^2 := by rw [← he, Real.sq_sqrt hp.le]; ring
    rw [hs]
    field_simp [hr.ne'] <;> ring
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := L)
    (fun x _ => hd x)
    (((continuous_id.pow 2).mul (needleKernel_continuous hw)).intervalIntegrable 0 L)
  simpa [F, needlePhi] using H
```
