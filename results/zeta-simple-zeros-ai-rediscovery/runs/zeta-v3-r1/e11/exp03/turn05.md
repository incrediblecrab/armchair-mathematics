```lean
namespace WeilAxis

open MeasureTheory Set
open scoped FourierTransform

noncomputable section

def H (x : ℝ) : ℝ := ∫ u in (0:ℝ)..1, (1-u)^2 * Real.cos (x*u)

theorem closed_form (x : ℝ) : x^3 * H x = 2*(x-Real.sin x) := by
  let F := fun u : ℝ => (x^2*(1-u)^2-2)*Real.sin (x*u) -
    2*x*(1-u)*Real.cos (x*u)
  have hd (u : ℝ) : HasDerivAt F (x^3*((1-u)^2*Real.cos (x*u))) u := by
    have ht : HasDerivAt (fun v : ℝ => 1-v) (-1) u := by
      simpa using (hasDerivAt_id u).const_sub 1
    have hl : HasDerivAt (fun v : ℝ => x*v) x u := by
      simpa using (hasDerivAt_id u).const_mul x
    have hs := (Real.hasDerivAt_sin (x*u)).comp u hl
    have hc := (Real.hasDerivAt_cos (x*u)).comp u hl
    convert (((((ht.pow 2).const_mul (x^2)).sub_const 2).mul hs).sub
      ((ht.const_mul (2*x)).mul hc)) using 1 <;> first | rfl | (dsimp [F]; ring)
  have hi : Continuous (fun u : ℝ => x^3*((1-u)^2*Real.cos (x*u))) := by fun_prop
  have hr := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 1)
    (fun u _ => hd u) (hi.intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at hr
  simpa [H, F] using hr.trans (show F 1 - F 0 = 2*(x-Real.sin x) by simp [F]; ring)

theorem abs_le_one (x : ℝ) : |H x| ≤ 1 := by
  have hc : Continuous (fun u : ℝ => (1-u)^2 * Real.cos (x*u)) := by fun_prop
  have hb (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
      |(1-u)^2 * Real.cos (x*u)| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    have hs : (1-u)^2 ≤ 1 := by
      nlinarith [mul_nonneg hu.1 (sub_nonneg.mpr hu.2), hu.1]
    simpa using mul_le_mul hs
      (abs_le.mpr ⟨Real.neg_one_le_cos (x*u), Real.cos_le_one _⟩)
      (abs_nonneg _) (zero_le_one : (0:ℝ) ≤ 1)
  apply abs_le.mpr
  constructor
  · calc
      -(1:ℝ) = ∫ _u in (0:ℝ)..1, (-1:ℝ) := by simp
      _ ≤ H x := intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
        (hc.intervalIntegrable _ _) (fun u hu => (abs_le.mp (hb u hu)).1)
  · calc
      H x ≤ ∫ _u in (0:ℝ)..1, (1:ℝ) :=
        intervalIntegral.integral_mono_on zero_le_one (hc.intervalIntegrable _ _)
          intervalIntegrable_const (fun u hu => (abs_le.mp (hb u hu)).2)
      _ = 1 := by simp

theorem decay (x : ℝ) : |H x| ≤ 5/(1+x^2) := by
  apply (le_div_iff₀ (by positivity : 0 < 1+x^2)).mpr
  have hb : x^2 * |H x| ≤ 4 := by
    by_cases hx : x = 0
    · simp [hx]
    have hd (u : ℝ) : HasDerivAt (fun v : ℝ => Real.sin (x*v)) (Real.cos (x*u)*x) u := by
      have hl : HasDerivAt (fun v : ℝ => x*v) x u := by
        simpa using (hasDerivAt_id u).const_mul x
      exact (Real.hasDerivAt_sin (x*u)).comp u hl
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (fun u : ℝ => Real.sin (x*u))
      (fun u => Real.cos (x*u)*x) (by norm_num : (0:ℝ) < 1)
      (by fun_prop) (fun u _ => hd u)
    simp only [mul_one, mul_zero, Real.sin_zero, sub_zero, div_one] at hc
    have he : x^2 * H x = 2*(1-Real.cos (x*c)) := by
      apply mul_left_cancel₀ hx
      calc
        x*(x^2*H x) = x^3*H x := by ring
        _ = 2*(x-Real.sin x) := closed_form x
        _ = _ := by rw [← hc]; ring
    have hn := sub_nonneg.mpr (Real.cos_le_one (x*c))
    have he' := congrArg abs he
    rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (mul_nonneg (by norm_num) hn)] at he'
    linarith [Real.neg_one_le_cos (x*c)]
  nlinarith only [hb, abs_le_one x]

theorem integrable_dilate {a : ℝ} (ha : 1 ≤ a) : Integrable (fun x : ℝ => H (a*x)) := by
  have ha0 : a ≠ 0 := by linarith
  have hne : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
    apply ae_iff.mpr
    simp
  have he : (fun x : ℝ => H (a*x)) =ᵐ[volume]
      fun x : ℝ => 2*(a*x-Real.sin (a*x))/(a*x)^3 := by
    filter_upwards [hne] with x hx
    apply (eq_div_iff (pow_ne_zero 3 (mul_ne_zero ha0 hx))).mpr
    simpa only [mul_comm (H (a*x))] using closed_form (a*x)
  have hm : Measurable (fun x : ℝ => 2*(a*x-Real.sin (a*x))/(a*x)^3) := by fun_prop
  have hi : Integrable (fun x : ℝ => (1+x^2)⁻¹) := integrable_inv_one_add_sq
  apply (hi.const_mul 5).mono' (hm.aestronglyMeasurable.congr he.symm)
  apply Filter.Eventually.of_forall
  intro x
  have ha2 : 1 ≤ a^2 := by nlinarith only [ha, sq_nonneg (a-1)]
  have hs : 1+x^2 ≤ 1+(a*x)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right ha2 (sq_nonneg x)]
  have hd := (decay (a*x)).trans
    (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 5) (by positivity) hs)
  simpa only [Real.norm_eq_abs, div_eq_mul_inv] using hd

theorem integrable_H : Integrable H := by
  simpa using (integrable_dilate (le_refl (1:ℝ)))

def bump (u : ℝ) : ℂ := ((max (1-|u|) 0 : ℝ) : ℂ)^2

theorem fourier_bump (w : ℝ) :
    𝓕 bump w = ((2*H (2*Real.pi*w) : ℝ) : ℂ) := by
  let x := 2*Real.pi*w
  let W := fun u : ℝ => Complex.exp (((-(x*u) : ℝ) : ℂ)*Complex.I) * bump u
  have hc : Continuous W := by dsimp [W, bump]; fun_prop
  have hreal : 𝓕 bump w = ∫ u : ℝ, W u := by
    rw [Real.fourier_eq]
    apply integral_congr_ae
    filter_upwards with u
    change Complex.exp _ * bump u = Complex.exp _ * bump u
    congr 2
    simp [x, RCLike.inner_apply] <;> push_cast <;> ring
  have hout (u : ℝ) (hu : u ∉ Ioc (-1:ℝ) 1) : W u = 0 := by
    have h : 1 ≤ |u| := by
      by_contra! h
      exact hu ⟨(abs_lt.mp h).1, (abs_lt.mp h).2.le⟩
    simp [W, bump, max_eq_right (sub_nonpos.mpr h)]
  have hrestrict : (∫ u : ℝ, W u) = ∫ u in (-1:ℝ)..1, W u := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
      ← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    filter_upwards with u
    by_cases hu : u ∈ Ioc (-1:ℝ) 1 <;> simp [hu, Set.indicator, hout]
  have hneg : (∫ u in (0:ℝ)..1, W (-u)) = ∫ u in (-1:ℝ)..0, W u := by
    rw [intervalIntegral.integral_comp_neg]
    simp
  have hexp (r : ℝ) : Complex.exp ((r : ℂ)*Complex.I) =
      (Real.cos r : ℂ) + (Real.sin r : ℂ)*Complex.I := by
    simp only [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hpair (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
      W (-u) + W u = ((2*((1-u)^2 * Real.cos (x*u)) : ℝ) : ℂ) := by
    simp only [W, hexp, bump, abs_neg, abs_of_nonneg hu.1, max_eq_left (sub_nonneg.mpr hu.2),
      mul_neg, neg_neg, Real.cos_neg, Real.sin_neg]
    push_cast <;> ring
  have hcast (f : ℝ → ℝ) :
      (∫ u in (0:ℝ)..1, (f u : ℂ)) = ((∫ u in (0:ℝ)..1, f u : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    first | exact integral_complex_ofReal | simp | exact?
  have hwi : IntervalIntegrable (fun u : ℝ => W (-u)) volume 0 1 :=
    (hc.comp continuous_neg).intervalIntegrable _ _
  rw [hreal, hrestrict, ← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (-1) 0) (hc.intervalIntegrable 0 1), ← hneg]
  calc
    _ = ∫ u in (0:ℝ)..1, W (-u) + W u :=
      (intervalIntegral.integral_add hwi (hc.intervalIntegrable 0 1)).symm
    _ = ∫ u in (0:ℝ)..1, ((2*((1-u)^2*Real.cos (x*u)) : ℝ) : ℂ) := by
      apply intervalIntegral.integral_congr
      intro u hu
      exact hpair u (by simpa only [uIcc_of_le zero_le_one] using hu)
    _ = _ := by
      rw [hcast (fun u => 2*((1-u)^2*Real.cos (x*u))), intervalIntegral.integral_const_mul]
      <;> rfl

theorem spectral_identity (r : ℝ) :
    𝓕⁻ (fun w : ℝ => ((2*H (2*Real.pi*w) : ℝ) : ℂ)) r = bump r := by
  have hc : Continuous bump := by unfold bump; fun_prop
  have hs : Function.support bump ⊆ Icc (-1:ℝ) 1 := by
    intro u hu
    by_contra hn
    have ha : 1 ≤ |u| := by
      by_contra! h
      exact hn ⟨(abs_lt.mp h).1.le, (abs_lt.mp h).2.le⟩
    exact hu (by simp [bump, max_eq_right (sub_nonpos.mpr ha)])
  have hk : HasCompactSupport bump := by
    change IsCompact (closure (Function.support bump))
    exact isCompact_Icc.of_isClosed_subset isClosed_closure (closure_minimal hs isClosed_Icc)
  have hb := hc.integrable_of_hasCompactSupport hk
  have hi := integrable_dilate (show 1 ≤ 2*Real.pi by linarith [Real.pi_gt_three])
  have hr : Integrable (fun w : ℝ => 2*H (2*Real.pi*w)) := hi.const_mul 2
  have he := funext fourier_bump
  have hf : Integrable (𝓕 bump) := by
    rw [he]
    first | exact hr.ofReal | exact Complex.ofRealCLM.integrable_comp hr | exact?
  rw [← he]
  exact hb.fourierInv_fourier_eq hf hc.continuousAt

theorem prime_power_cutoff {T : ℝ} (hT : 2 ≤ T) {n : ℕ} (hn : 2 ≤ n) :
    𝓕⁻ (fun w : ℝ => ((2*H (2*Real.pi*w) : ℝ) : ℂ)) (T*Real.log n) = 0 := by
  rw [spectral_identity]
  have hl : (1/2:ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹)
    rw [Real.log_inv] at h
    linarith
  have hn' : (2:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have hu : 1 ≤ T*Real.log (n:ℝ) := calc
    1 = (2:ℝ)*(1/2) := by norm_num
    _ ≤ _ := mul_le_mul hT (hl.trans (Real.log_le_log (by norm_num) hn'))
      (by norm_num) (by linarith)
  simp [bump, abs_of_nonneg (zero_le_one.trans hu), max_eq_right (sub_nonpos.mpr hu)]

theorem mass : (∫ x : ℝ, H x) = Real.pi := by
  have hh := spectral_identity 0
  rw [Real.fourierInv_eq] at hh
  have hh' : (∫ w : ℝ, ((2*H (2*Real.pi*w) : ℝ) : ℂ)) = (1:ℂ) := by
    simpa [bump] using hh
  have hc (f : ℝ → ℝ) : (∫ w : ℝ, (f w : ℂ)) = ((∫ w : ℝ, f w : ℝ) : ℂ) := by
    first | exact integral_complex_ofReal | simp | exact?
  rw [hc (fun w => 2*H (2*Real.pi*w))] at hh'
  have hr : (∫ w : ℝ, 2*H (2*Real.pi*w)) = 1 := by exact_mod_cast hh'
  have hs : (∫ w : ℝ, H ((2*Real.pi)*w)) =
      |(2*Real.pi)⁻¹| • (∫ w : ℝ, H w) := by
    first
    | exact integral_comp_mul_left H (2*Real.pi)
    | exact integral_comp_mul_left (2*Real.pi) H
    | rw [integral_comp_mul_left] <;> simp [Real.norm_eq_abs, abs_inv, smul_eq_mul]
    | exact?
  rw [integral_const_mul, hs, abs_of_pos (inv_pos.mpr (by positivity)), smul_eq_mul] at hr
  field_simp [Real.pi_ne_zero] at hr
  linarith

end
end WeilAxis
```
