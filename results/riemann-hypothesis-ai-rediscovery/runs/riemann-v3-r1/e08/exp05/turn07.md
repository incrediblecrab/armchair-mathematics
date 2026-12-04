```lean
open MeasureTheory Set Filter
open scoped Topology

noncomputable def heightFloorIntegral (s : ℂ) : ℂ :=
  ∫ x in Ioi (1 : ℝ), Complex.ofReal (Int.fract x) * (x : ℂ) ^ (-s - 1)

theorem height_floor_majorant {s : ℂ} {x : ℝ} (hx : 1 < x) :
    ‖Complex.ofReal (Int.fract x) * (x : ℂ) ^ (-s - 1)‖ ≤ x ^ (-s.re - 1) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg x),
    Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : 0 < x)]
  simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]
  exact mul_le_of_le_one_left (Real.rpow_nonneg (by linarith) _) (Int.fract_lt_one x).le

theorem height_floor_integral_le {s : ℂ} (hs : 0 < s.re) :
    ‖heightFloorIntegral s‖ ≤ 1 / s.re := by
  have he : -s.re - 1 < -1 := by linarith
  calc
    ‖heightFloorIntegral s‖ ≤ ∫ x in Ioi (1 : ℝ), x ^ (-s.re - 1) := by
      unfold heightFloorIntegral
      apply norm_integral_le_of_norm_le
        (integrableOn_Ioi_rpow_of_lt he (by norm_num : (0 : ℝ) < 1))
      filter_upwards [ae_restrict_mem (μ := volume)
        (measurableSet_Ioi : MeasurableSet (Ioi (1 : ℝ)))] with x hx
      exact height_floor_majorant (s := s) hx
    _ = _ := by rw [integral_Ioi_rpow_of_lt he zero_lt_one] <;> simp

theorem height_norm_sub_one_lt {s : ℂ} (hs : 1 / 2 < s.re) : ‖s - 1‖ < ‖s‖ := by
  by_contra! h
  have H := pow_le_pow_left₀ (norm_nonneg s) h 2
  rw [Complex.sq_norm, Complex.sq_norm] at H
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, sub_zero] at H
  nlinarith

theorem height_integral_model_lt_four {s : ℂ} (hs : 1 / 2 < s.re) :
    ‖1 / s - (s - 1) / s * heightFloorIntegral s‖ < 4 := by
  have hr : 0 < s.re := by linarith
  have hn : 0 < ‖s‖ := hr.trans_le (Complex.re_le_norm s)
  have hi : 1 / ‖s‖ ≤ 1 / s.re := by
    simpa only [one_div] using (inv_le_inv₀ hn hr).mpr (Complex.re_le_norm s)
  have hratio := ((div_lt_one hn).2 (height_norm_sub_one_lt hs)).le
  calc
    _ ≤ ‖1 / s‖ + ‖(s - 1) / s * heightFloorIntegral s‖ := norm_sub_le _ _
    _ = 1 / ‖s‖ + (‖s - 1‖ / ‖s‖) * ‖heightFloorIntegral s‖ := by
      rw [norm_mul, norm_div, norm_div, norm_one]
    _ ≤ 1 / s.re + 1 / s.re := add_le_add hi
      ((mul_le_of_le_one_left (norm_nonneg _) hratio).trans (height_floor_integral_le hr))
    _ < 4 := by
      have hh := (div_lt_iff₀ hr).2 (show (1 : ℝ) < 2 * s.re by linarith)
      linarith

theorem height_zeta_lower_of_reconstruction {s A : ℂ} {T ε L : ℝ}
    (hT : 0 < T) (ht : T ≤ s.im) (hs : 1 / 2 < s.re)
    (herr : ‖(s - 1) * riemannZeta s / s ^ 2 - A‖ ≤ ε)
    (hA : ε + L / T < ‖A‖) : L < ‖riemannZeta s‖ := by
  let F := (s - 1) * riemannZeta s / s ^ 2
  change ‖F - A‖ ≤ ε at herr
  have htri := norm_sub_le F (F - A)
  rw [show F - (F - A) = A by ring] at htri
  have hF : L / T < ‖F‖ := by linarith
  have hTn : T ≤ ‖s‖ := ht.trans ((le_abs_self _).trans (Complex.abs_im_le_norm s))
  have hn := hT.trans_le hTn
  have hscale : T * ‖F‖ ≤ ‖riemannZeta s‖ := by
    dsimp only [F]
    rw [norm_div, norm_mul, norm_pow, ← mul_div_assoc, div_le_iff₀ (pow_pos hn 2)]
    calc
      _ ≤ ‖s‖ * (‖s‖ * ‖riemannZeta s‖) :=
        mul_le_mul hTn (mul_le_mul_of_nonneg_right (height_norm_sub_one_lt hs).le (norm_nonneg _))
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
      _ = _ := by ring
  exact ((div_lt_iff₀ hT).mp hF).trans_le ((mul_comm ‖F‖ T).le.trans hscale)
```
