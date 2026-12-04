```lean
namespace ProductOscillation

open MeasureTheory

noncomputable def wave (ω t : ℝ) : ℂ :=
  Complex.exp (((ω : ℂ) * Complex.I) * (t : ℂ))

private theorem wave_deriv (ω t : ℝ) :
    HasDerivAt (wave ω) (((ω : ℂ) * Complex.I) * wave ω t) t := by
  let c : ℂ := (ω : ℂ) * Complex.I
  have hl : HasDerivAt (fun z : ℂ => c * z) c (t : ℂ) := by
    simpa using (hasDerivAt_id (t : ℂ)).const_mul c
  have h : HasDerivAt (fun z : ℂ => Complex.exp (c * z))
      (Complex.exp (c * (t : ℂ)) * c) (t : ℂ) :=
    (Complex.hasDerivAt_exp _).comp _ hl
  first
  | simpa [wave, c, Function.comp_def, mul_comm] using h.comp_ofReal
  | simpa [wave, c, Function.comp_def, mul_comm] using h.comp_ofReal t

theorem norm_wave (ω t : ℝ) : ‖wave ω t‖ = 1 := by
  simp [wave, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

private theorem parts {a b : ℝ} {c : ℂ} {f g e : ℝ → ℂ}
    (hf : ∀ t, HasDerivAt f (g t) t) (hg : Continuous g)
    (he : ∀ t, HasDerivAt e (c * e t) t) (ha : f a = 0) (hb : f b = 0) :
    c * (∫ t in a..b, f t * e t) = -(∫ t in a..b, g t * e t) := by
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt
  have hec : Continuous e := continuous_iff_continuousAt.mpr fun t => (he t).continuousAt
  have h₁ : Continuous (fun t => g t * e t) := hg.mul hec
  have h₂ : Continuous (fun t => c * (f t * e t)) := continuous_const.mul (hfc.mul hec)
  have hd (t : ℝ) : HasDerivAt (fun x => f x * e x)
      (g t * e t + c * (f t * e t)) t := by
    convert (hf t).mul (he t) using 1 <;> ring
  have H : (∫ t in a..b, g t * e t) + c * (∫ t in a..b, f t * e t) = 0 := by
    calc
      _ = ∫ t in a..b, g t * e t + c * (f t * e t) := by
        rw [intervalIntegral.integral_add (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
          intervalIntegral.integral_const_mul]
      _ = f b * e b - f a * e a :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
          ((h₁.add h₂).intervalIntegrable _ _)
      _ = 0 := by simp [ha, hb]
  linear_combination H

theorem twice_parts {a b : ℝ} (hab : a ≤ b) (ω : ℝ) {W V A : ℝ → ℂ}
    (hW : ∀ t, HasDerivAt W (V t) t) (hV : ∀ t, HasDerivAt V (A t) t)
    (hA : Continuous A) (hWa : W a = 0) (hWb : W b = 0)
    (hVa : V a = 0) (hVb : V b = 0) :
    ω^2 * ‖∫ t in a..b, W t * wave ω t‖ ≤ ∫ t in a..b, ‖A t‖ := by
  let c : ℂ := (ω : ℂ) * Complex.I
  have hVc : Continuous V := continuous_iff_continuousAt.mpr fun t => (hV t).continuousAt
  have h₁ := parts hW hVc (wave_deriv ω) hWa hWb
  have h₂ := parts hV hA (wave_deriv ω) hVa hVb
  have hid : c^2 * (∫ t in a..b, W t * wave ω t) = ∫ t in a..b, A t * wave ω t := by
    change c * _ = _ at h₁ h₂
    rw [pow_two, mul_assoc, h₁, mul_neg, h₂, neg_neg]
  have hc : ‖c‖^2 = ω^2 := by simp [c, norm_mul, Real.norm_eq_abs]
  calc
    _ = ‖c^2 * (∫ t in a..b, W t * wave ω t)‖ := by rw [norm_mul, norm_pow, hc]
    _ = ‖∫ t in a..b, A t * wave ω t‖ := congrArg _ hid
    _ ≤ ∫ t in a..b, ‖A t * wave ω t‖ := intervalIntegral.norm_integral_le_integral_norm hab
    _ = _ := by simp only [norm_mul, norm_wave, mul_one]

private theorem one_sided_gap {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    y - x ≤ y * (Real.log y - Real.log x) := by
  have hy := hx.trans_le hxy
  have h := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at h
  have hh := mul_le_mul_of_nonneg_right h hy.le
  simp only [sub_mul, div_mul_cancel₀ _ hy.ne', one_mul] at hh
  linarith only [hh]

theorem log_gap {x y L : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hxL : x ≤ 2*L) (hyL : y ≤ 2*L) :
    |x-y| ≤ 2*L*|Real.log x - Real.log y| := by
  calc
    _ ≤ max x y * |Real.log x - Real.log y| := by
      rcases le_total x y with h | h
      · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h),
          abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log hx h))]
        linarith only [one_sided_gap hx h]
      · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h),
          abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hy h))]
        exact one_sided_gap hy h
    _ ≤ _ := mul_le_mul_of_nonneg_right (max_le hxL hyL) (abs_nonneg _)

theorem product_kernel {a b x y L D T : ℝ} (hab : a ≤ b)
    (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y) (hxL : x ≤ 2*L) (hyL : y ≤ 2*L)
    {W V A : ℝ → ℂ} (hW : ∀ t, HasDerivAt W (V t) t)
    (hV : ∀ t, HasDerivAt V (A t) t) (hA : Continuous A)
    (hWa : W a = 0) (hWb : W b = 0) (hVa : V a = 0) (hVb : V b = 0)
    (hD : (∫ t in a..b, ‖A t‖) ≤ D/T) :
    ‖∫ t in a..b, W t * wave (Real.log x - Real.log y) t‖ ≤
      (4*D*L^2/T)/(x-y)^2 := by
  let ω := Real.log x - Real.log y
  let I := ∫ t in a..b, W t * wave ω t
  have hI : ω^2 * ‖I‖ ≤ D/T :=
    (twice_parts hab ω hW hV hA hWa hWb hVa hVb).trans hD
  have hg : |x-y| ≤ 2*L*|ω| := log_gap hx hy hxL hyL
  have hs : (x-y)^2 ≤ (2*L)^2 * ω^2 := by
    calc
      _ = |x-y|^2 := (sq_abs _).symm
      _ ≤ (2*L*|ω|)^2 := by
        simpa only [pow_two] using mul_self_le_mul_self (abs_nonneg _) hg
      _ = _ := by rw [mul_pow, sq_abs]
  change ‖I‖ ≤ _
  apply (le_div_iff₀ (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))).mpr
  calc
    _ ≤ ‖I‖ * ((2*L)^2 * ω^2) := mul_le_mul_of_nonneg_left hs (norm_nonneg I)
    _ = (2*L)^2 * (ω^2 * ‖I‖) := by ring
    _ ≤ (2*L)^2 * (D/T) := mul_le_mul_of_nonneg_left hI (sq_nonneg _)
    _ = _ := by ring

end ProductOscillation
```
