```lean
noncomputable def rectArgFlux (F : ℂ → ℂ) (l r b t : ℝ) : ℝ :=
  ((∫ x in l..r, (F ((x : ℂ) + (b : ℂ) * Complex.I)).im) -
   (∫ x in l..r, (F ((x : ℂ) + (t : ℂ) * Complex.I)).im)) +
  ((∫ y in b..t, (F ((r : ℂ) + (y : ℂ) * Complex.I)).re) -
   (∫ y in b..t, (F ((l : ℂ) + (y : ℂ) * Complex.I)).re))

theorem rect_kernel_integral (a b c d : ℝ) (hd : d ≠ 0) :
    (∫ x in a..b, d / ((x - c)^2 + d^2)) =
      Real.arctan ((b - c) / d) - Real.arctan ((a - c) / d) := by
  have hn (x : ℝ) : (x - c)^2 + d^2 ≠ 0 :=
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hd)).ne'
  have H (x : ℝ) : HasDerivAt (fun y : ℝ => Real.arctan ((y - c) / d))
      (d / ((x - c)^2 + d^2)) x := by
    have h := (Real.hasDerivAt_arctan ((x - c) / d)).comp x
      (((hasDerivAt_id x).sub_const c).div_const d)
    change HasDerivAt (fun y : ℝ => Real.arctan ((y - c) / d))
      (1 / (1 + ((x - c) / d)^2) * (1 / d)) x at h
    have he : 1 + ((x - c) / d)^2 = ((x - c)^2 + d^2) / d^2 := by
      rw [div_pow]
      field_simp [hd]
      <;> ring
    rw [he, div_div_eq_mul_div] at h
    convert h using 1
    field_simp [hd, hn x] <;> ring
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => H x)
    ((continuous_const.div (by fun_prop) hn).intervalIntegrable _ _)

theorem rect_pole_flux {l r b t : ℝ} {p : ℂ}
    (hl : l < p.re) (hr : p.re < r) (hb : b < p.im) (ht : p.im < t) :
    rectArgFlux (fun z => (z - p)⁻¹) l r b t = 2 * Real.pi := by
  have hh (x y : ℝ) :
      (((x : ℂ) + (y : ℂ) * Complex.I - p)⁻¹).im =
        (p.im - y) / ((x - p.re)^2 + (p.im - y)^2) := by
    simp [Complex.inv_im, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
    ring_nf
  have hv (x y : ℝ) :
      (((x : ℂ) + (y : ℂ) * Complex.I - p)⁻¹).re =
        (x - p.re) / ((y - p.im)^2 + (x - p.re)^2) := by
    simp [Complex.inv_re, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
    ring_nf
  simp only [rectArgFlux, hh, hv]
  rw [rect_kernel_integral _ _ _ _ (sub_ne_zero.mpr hb.ne'),
      rect_kernel_integral _ _ _ _ (sub_ne_zero.mpr ht.ne),
      rect_kernel_integral _ _ _ _ (sub_ne_zero.mpr hr.ne'),
      rect_kernel_integral _ _ _ _ (sub_ne_zero.mpr hl.ne)]
  have corner {a d : ℝ} (ha : 0 < a) (hd : 0 < d) :
      Real.arctan (a / d) + Real.arctan (d / a) = Real.pi / 2 := by
    have h := Real.arctan_inv_of_pos (div_pos ha hd)
    rw [inv_div] at h
    linarith
  rw [show l - p.re = -(p.re - l) by ring,
      show b - p.im = -(p.im - b) by ring,
      show p.im - t = -(t - p.im) by ring]
  simp only [neg_div, div_neg, neg_neg, Real.arctan_neg]
  linarith [corner (sub_pos.mpr hl) (sub_pos.mpr hb),
    corner (sub_pos.mpr hr) (sub_pos.mpr hb),
    corner (sub_pos.mpr hl) (sub_pos.mpr ht),
    corner (sub_pos.mpr hr) (sub_pos.mpr ht)]
```
