```lean
namespace ProductOscillation

open MeasureTheory Set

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
  change HasDerivAt (fun y : ℝ => Complex.exp (c * (y : ℂ)))
    (c * Complex.exp (c * (t : ℂ))) t
  rw [mul_comm c (Complex.exp (c * (t : ℂ)))]
  exact h.comp_ofReal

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
  have hc : ‖c‖^2 = ω^2 := by simp [c, Real.norm_eq_abs]
  calc
    _ = ‖c^2 * (∫ t in a..b, W t * wave ω t)‖ := by rw [norm_mul, norm_pow, hc]
    _ = ‖∫ t in a..b, A t * wave ω t‖ := congrArg _ hid
    _ ≤ ∫ t in a..b, ‖A t * wave ω t‖ := intervalIntegral.norm_integral_le_integral_norm hab
    _ = _ := by simp only [norm_mul, norm_wave, mul_one]

private theorem mean_gap_right {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    2*(y-x) ≤ (y+x)*(Real.log y - Real.log x) := by
  rcases hxy.eq_or_lt with rfl | hxy
  · simp
  let F := fun z : ℝ => (z+x)*(Real.log z - Real.log x) - 2*(z-x)
  let G := fun z : ℝ => (Real.log z - Real.log x) + (x/z - 1)
  have hd {z : ℝ} (hz : 0 < z) : HasDerivAt F (G z) z := by
    have ha : HasDerivAt (fun u : ℝ => u+x) 1 z := (hasDerivAt_id z).add_const x
    have hb := (Real.hasDerivAt_log hz.ne').sub_const (Real.log x)
    have hc : HasDerivAt (fun u : ℝ => u-x) 1 z := (hasDerivAt_id z).sub_const x
    convert (ha.mul hb).sub (hc.const_mul (2 : ℝ)) using 1 <;>
      first | rfl | (dsimp [G]; field_simp [hz.ne'] <;> ring)
  have hc : ContinuousOn F (Icc x y) :=
    fun z hz => (hd (hx.trans_le hz.1)).continuousAt.continuousWithinAt
  obtain ⟨z, hz, he⟩ := exists_hasDerivAt_eq_slope F G hxy hc
    (fun z hz => hd (hx.trans hz.1))
  have hzp := hx.trans hz.1
  have hl := Real.log_le_sub_one_of_pos (div_pos hx hzp)
  rw [Real.log_div hx.ne' hzp.ne'] at hl
  have hg : 0 ≤ G z := by dsimp [G]; linarith only [hl]
  have hs := (eq_div_iff (sub_ne_zero.mpr hxy.ne')).mp he
  rw [show F x = 0 by simp [F], sub_zero] at hs
  have hFy : 0 ≤ F y := hs ▸ mul_nonneg hg (sub_nonneg.mpr hxy.le)
  exact sub_nonneg.mp hFy

theorem mean_log_gap {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    2*|x-y| ≤ (x+y)*|Real.log x - Real.log y| := by
  rcases le_total x y with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h),
      abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log hx h))]
    simpa only [neg_sub, add_comm y x] using mean_gap_right hx h
  · rw [abs_of_nonneg (sub_nonneg.mpr h),
      abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hy h))]
    exact mean_gap_right hy h

theorem scaled_kernel {x y M B : ℝ} (hx : 0 < x) (hy : 0 < y) (hM : 0 ≤ M)
    (hω : (Real.log x - Real.log y)^2 * M ≤ B) :
    4*(x-y)^2*M ≤ (x+y)^2*B := by
  let ω := Real.log x - Real.log y
  have hs : 4*(x-y)^2 ≤ (x+y)^2 * ω^2 := by
    calc
      _ = (2*|x-y|)^2 := by rw [mul_pow, sq_abs] <;> ring
      _ ≤ ((x+y)*|ω|)^2 := by
        simpa only [pow_two] using
          (mul_self_le_mul_self (show 0 ≤ 2*|x-y| by positivity) (mean_log_gap hx hy))
      _ = _ := by rw [mul_pow, sq_abs]
  calc
    _ ≤ ((x+y)^2*ω^2)*M := mul_le_mul_of_nonneg_right hs hM
    _ = (x+y)^2*(ω^2*M) := mul_assoc _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hω (sq_nonneg _)

theorem product_kernel {a b x y L D T : ℝ} (hab : a ≤ b)
    (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y) (hxL : x ≤ 2*L) (hyL : y ≤ 2*L)
    {W V A : ℝ → ℂ} (hW : ∀ t, HasDerivAt W (V t) t)
    (hV : ∀ t, HasDerivAt V (A t) t) (hA : Continuous A)
    (hWa : W a = 0) (hWb : W b = 0) (hVa : V a = 0) (hVb : V b = 0)
    (hD : (∫ t in a..b, ‖A t‖) ≤ D/T) :
    ‖∫ t in a..b, W t * wave (Real.log x - Real.log y) t‖ ≤
      (4*D*L^2/T)/(x-y)^2 := by
  have h := (twice_parts hab (Real.log x - Real.log y) hW hV hA hWa hWb hVa hVb).trans hD
  have hs := scaled_kernel hx hy (norm_nonneg _) h
  have hC := (mul_nonneg (sq_nonneg _) (norm_nonneg _)).trans h
  have hb : (x+y)^2 ≤ (4*L)^2 := by
    simpa only [pow_two] using
      mul_self_le_mul_self (add_pos hx hy).le (show x+y ≤ 4*L by linarith)
  have hh := hs.trans (mul_le_mul_of_nonneg_right hb hC)
  apply (le_div_iff₀ (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))).mpr
  linarith only [hh]

theorem hyperbolic_kernel {x y M B P : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hxy : x ≠ y) (hP : x*y ≤ P) (hM : 0 ≤ M)
    (hω : (Real.log x - Real.log y)^2 * M ≤ B) :
    M ≤ B*(1/4 + P/(x-y)^2) := by
  have hB := (mul_nonneg (sq_nonneg _) hM).trans hω
  have hsq : (x+y)^2 ≤ (x-y)^2 + 4*P := by nlinarith only [hP]
  have hh := (scaled_kernel hx hy hM hω).trans (mul_le_mul_of_nonneg_right hsq hB)
  have hd := sq_pos_of_ne_zero (sub_ne_zero.mpr hxy)
  calc
    _ ≤ (((x-y)^2+4*P)*B)/(4*(x-y)^2) := by
      apply (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) hd)).mpr
      rw [mul_comm M]
      exact hh
    _ = _ := by field_simp [sub_ne_zero.mpr hxy] <;> ring

theorem hyperbolic_row (s : Finset ℕ) (K : ℕ → ℝ) {P : ℝ}
    (hP : 0 ≤ P) (hcard : (s.card : ℝ) ≤ P) (hK : ∑ r ∈ s, K r ≤ 4) :
    (∑ r ∈ s, (1/4 + P*K r)) ≤ (17/4)*P := by
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  linarith only [hcard, mul_le_mul_of_nonneg_left hK hP]

theorem answer (κ : ℝ) (hκ : κ = 0) : SimpleCriticalLowerDensityAtLeast κ :=
  density_of_nonpos (le_of_eq hκ)

end ProductOscillation
```
