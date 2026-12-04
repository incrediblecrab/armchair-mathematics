```lean
open MeasureTheory Set Filter
open scoped Topology

noncomputable def heightFloorIntegral (s : ℂ) : ℂ :=
  ∫ x in Ioi (1 : ℝ), (Int.fract x : ℂ) * (x : ℂ) ^ (-s - 1)

theorem height_floor_majorant {s : ℂ} {x : ℝ} (hx : 1 < x) :
    ‖(Int.fract x : ℂ) * (x : ℂ) ^ (-s - 1)‖ ≤ x ^ (-s.re - 1) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Int.fract_nonneg x),
    Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : 0 < x)]
  simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]
  exact mul_le_of_le_one_left (Real.rpow_nonneg (by linarith) _)
    (Int.fract_lt_one x).le

theorem height_filled_bound_of_integral {s J : ℂ} (hs : 1 / 2 < s.re)
    (hJ : ‖J‖ ≤ 1 / s.re) :
    ‖1 / s - (s - 1) / s * J‖ < 4 := by
  have hr : 0 < s.re := by linarith
  have hnorm := (Complex.re_le_norm s)
  have hn : 0 < ‖s‖ := hr.trans_le hnorm
  have hlt : ‖s - 1‖ < ‖s‖ := by
    by_contra! h
    have H := pow_le_pow_left₀ (norm_nonneg s) h 2
    rw [Complex.sq_norm, Complex.sq_norm] at H
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, sub_zero] at H
    nlinarith
  have hi : 1 / ‖s‖ ≤ 1 / s.re := by
    simpa only [one_div] using (inv_le_inv₀ hn hr).mpr hnorm
  calc
    _ ≤ ‖1 / s‖ + ‖(s - 1) / s * J‖ := norm_sub_le _ _
    _ = 1 / ‖s‖ + (‖s - 1‖ / ‖s‖) * ‖J‖ := by rw [norm_mul, norm_div, norm_div, norm_one]
    _ ≤ 1 / s.re + 1 / s.re :=
      add_le_add hi ((mul_le_of_le_one_left (norm_nonneg _) ((div_lt_one hn).2 hlt).le).trans hJ)
    _ < 4 := by
      have hh := (div_lt_iff₀ hr).2 (show (1 : ℝ) < 2 * s.re by linarith)
      linarith

#check norm_integral_le_of_norm_le
#check integral_Ioi_rpow_of_lt
#check integrableOn_Ioi_rpow_of_lt
#check Int.fract_lt_one
#find LSeries _ _ = _ * _
#find riemannZeta _ = _ + _
#find (∫ x in Ioi _, x ^ (_ : ℝ)) = _
```
