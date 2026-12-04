```lean
open MeasureTheory Set

noncomputable def pickBandB₂ (x : ℝ) : ℝ :=
  1 / 6 - Int.fract x * (1 - Int.fract x)

noncomputable def pickBandRem (s : ℂ) : ℂ :=
  ∫ x in Ioi (4 : ℝ), (pickBandB₂ x : ℂ) * (x : ℂ) ^ (-s - 2)

theorem pick_band_rem_bound {s : ℂ} (hre : s.re = 1 / 2) :
    ‖pickBandRem s‖ ≤ 1 / 72 := by
  let b : ℝ := -5 / 2
  have hb : b < -1 := by norm_num [b]
  have he : b + 1 = -(3 : ℝ) / 2 := by norm_num [b]
  have hp : (4 : ℝ) ^ (-(3 : ℝ) / 2) = 1 / 8 := by
    rw [show -(3 : ℝ) / 2 = (1/2 : ℝ) * (-3 : ℝ) by norm_num,
      Real.rpow_mul (by norm_num : 0 ≤ (4 : ℝ)), ← Real.sqrt_eq_rpow]
    norm_num
  have hpoly (x : ℝ) : |pickBandB₂ x| ≤ 1/6 := by
    have h := mul_nonneg (Int.fract_nonneg x) (sub_nonneg.mpr (Int.fract_lt_one x).le)
    unfold pickBandB₂
    exact abs_le.mpr ⟨by nlinarith only [sq_nonneg (Int.fract x - 1/2)], by linarith⟩
  have hexp : (-s - 2).re = b := by norm_num [Complex.sub_re, hre, b]
  have hi := integrableOn_Ioi_rpow_of_lt hb (by norm_num : 0 < (4 : ℝ))
  calc
    ‖pickBandRem s‖ ≤ ∫ x in Ioi (4 : ℝ), (1/6 : ℝ) * x ^ b := by
      apply norm_integral_le_of_norm_le (hi.const_mul _)
      filter_upwards [ae_restrict_mem (μ := volume)
        (measurableSet_Ioi : MeasurableSet (Ioi (4 : ℝ)))] with x hx
      have hx0 : 0 < x := lt_trans (by norm_num : 0 < (4 : ℝ)) hx
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_cpow_eq_rpow_re_of_pos hx0, hexp]
      exact mul_le_mul_of_nonneg_right (hpoly x) (Real.rpow_nonneg hx0.le _)
    _ = _ := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt hb (by norm_num : 0 < (4 : ℝ))]
      simp only [he, hp]
      norm_num [b]

theorem pick_band_bound_of_em_four {s : ℂ} (hre : s.re = 1 / 2)
    (hl : 14 ≤ |s.im|) (hu : |s.im| ≤ 15)
    (hem : riemannZeta s = 1 + (2 : ℂ)^(-s) + (3 : ℂ)^(-s) +
      (4 : ℂ)^(-s) * (4/(s-1) + 1/2 + s/48) - s*(s+1)/2 * pickBandRem s) :
    ‖riemannZeta s‖ < 5 := by
  have hn : ‖s‖ ≤ 16 := (Complex.norm_le_abs_re_add_abs_im s).trans (by
    rw [hre]; norm_num; linarith)
  have hn' : ‖s + 1‖ ≤ 17 := (norm_add_le s 1).trans (by rw [norm_one]; linarith)
  have hden : 14 ≤ ‖s - 1‖ := hl.trans (by
    simpa [Complex.sub_im] using Complex.abs_im_le_norm (s - 1))
  have hrat : ‖(4 : ℂ)/(s-1)‖ ≤ 2/7 := by
    rw [norm_div, show ‖(4 : ℂ)‖ = 4 by norm_num, div_le_iff₀ (by linarith only [hden])]
    linarith
  have hpow (x : ℝ) (hx : 0 < x) : ‖(x : ℂ)^(-s)‖ = (Real.sqrt x)⁻¹ := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.neg_re, hre,
      Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow]
  have hb (x : ℝ) (hx : 2 ≤ x) : ‖(x : ℂ)^(-s)‖ ≤ 3/4 := by
    have hp : 0 < x := by linarith
    have hh : 4/3 ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by linarith)
    rw [hpow x hp, ← one_div, div_le_iff₀ (Real.sqrt_pos.2 hp)]
    linarith
  have h₂ : ‖(2 : ℂ)^(-s)‖ ≤ 3/4 := by simpa using hb 2 (by norm_num)
  have h₃ : ‖(3 : ℂ)^(-s)‖ ≤ 3/4 := by simpa using hb 3 (by norm_num)
  have h₄ : ‖(4 : ℂ)^(-s)‖ = 1/2 := by
    convert hpow 4 (by norm_num) using 1 <;> norm_num
  let A : ℂ := 1 + (2 : ℂ)^(-s) + (3 : ℂ)^(-s)
  have hA : ‖A‖ ≤ 5/2 := by
    dsimp only [A]
    have h := norm_add_le (1 : ℂ) ((2 : ℂ)^(-s))
    rw [norm_one] at h
    linarith only [h, h₂, h₃, norm_add_le (1 + (2 : ℂ)^(-s)) ((3 : ℂ)^(-s))]
  let U : ℂ := 4/(s-1) + 1/2 + s/48
  have hU : ‖U‖ ≤ 2/7 + 1/2 + 16/48 := by
    have h := norm_add_le ((4 : ℂ)/(s-1)) (1/2)
    have h' := norm_add_le ((4 : ℂ)/(s-1) + 1/2) (s/48)
    rw [show ‖(1/2 : ℂ)‖ = 1/2 by norm_num [norm_div]] at h
    rw [norm_div, show ‖(48 : ℂ)‖ = 48 by norm_num] at h'
    change ‖4/(s-1) + 1/2 + s/48‖ ≤ _
    linarith only [h, h', hrat, hn]
  have hR : ‖s*(s+1)/2 * pickBandRem s‖ ≤ (16*17/2)*(1/72) := calc
    _ = ‖s‖ * ‖s+1‖ / 2 * ‖pickBandRem s‖ := by norm_num [norm_mul, norm_div]
    _ ≤ _ := mul_le_mul (by gcongr) (pick_band_rem_bound hre) (norm_nonneg _) (by norm_num)
  change riemannZeta s = A + (4 : ℂ)^(-s) * U - s*(s+1)/2 * pickBandRem s at hem
  rw [hem]
  have hm := norm_add_le A ((4 : ℂ)^(-s) * U)
  rw [norm_mul, h₄] at hm
  linarith only [norm_sub_le (A + (4 : ℂ)^(-s) * U) (s*(s+1)/2 * pickBandRem s),
    hA, hm, hU, hR]
```
