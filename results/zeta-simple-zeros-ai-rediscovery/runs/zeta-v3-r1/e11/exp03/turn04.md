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
  calc
    |H x| ≤ ∫ u in (0:ℝ)..1, |(1-u)^2 * Real.cos (x*u)| := by
      simpa only [H, Real.norm_eq_abs] using
        (intervalIntegral.norm_integral_le_integral_norm (μ := volume)
          (f := fun u : ℝ => (1-u)^2 * Real.cos (x*u)) (by norm_num : (0:ℝ) ≤ 1))
    _ ≤ ∫ _u in (0:ℝ)..1, (1:ℝ) := by
      apply intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 1)
        (hc.abs.intervalIntegrable _ _) intervalIntegrable_const
      intro u hu
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      have hs : (1-u)^2 ≤ 1 := by
        nlinarith [mul_nonneg hu.1 (sub_nonneg.mpr hu.2), hu.1]
      simpa using mul_le_mul hs
        (abs_le.mpr ⟨Real.neg_one_le_cos (x*u), Real.cos_le_one _⟩)
        (abs_nonneg _) (zero_le_one : (0:ℝ) ≤ 1)
    _ = _ := by simp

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

theorem integrable_H : Integrable H := by
  have hne : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
    apply ae_iff.mpr
    simp
  have he : H =ᵐ[volume] fun x : ℝ => 2*(x-Real.sin x)/x^3 := by
    filter_upwards [hne] with x hx
    apply (eq_div_iff (pow_ne_zero 3 hx)).mpr
    simpa only [mul_comm (H x)] using closed_form x
  have hm : Measurable (fun x : ℝ => 2*(x-Real.sin x)/x^3) := by fun_prop
  have hi : Integrable (fun x : ℝ => (1+x^2)⁻¹) := by
    first | exact integrable_inv_one_add_sq | exact Real.integrable_inv_one_add_sq | exact?
  apply (hi.const_mul 5).mono' (hm.aestronglyMeasurable.congr he.symm)
  exact Filter.Eventually.of_forall fun x => by
    simpa only [Real.norm_eq_abs, div_eq_mul_inv] using decay x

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
    simp [x, RCLike.inner_apply, real_inner_comm] <;> push_cast <;> ring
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
  have hpair (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
      W (-u) + W u = ((2*((1-u)^2 * Real.cos (x*u)) : ℝ) : ℂ) := by
    simp [W, bump, abs_of_nonneg hu.1, max_eq_left (sub_nonneg.mpr hu.2),
      Complex.exp_mul_I] <;> push_cast <;> ring
  have hcast (f : ℝ → ℝ) :
      (∫ u in (0:ℝ)..1, (f u : ℂ)) = ((∫ u in (0:ℝ)..1, f u : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    first | exact integral_complex_ofReal | simp | exact?
  rw [hreal, hrestrict, ← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (-1) 0) (hc.intervalIntegrable 0 1), ← hneg,
    ← intervalIntegral.integral_add ((hc.comp continuous_neg).intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)]
  calc
    _ = ∫ u in (0:ℝ)..1, ((2*((1-u)^2*Real.cos (x*u)) : ℝ) : ℂ) := by
      apply intervalIntegral.integral_congr
      intro u hu
      exact hpair u (by simpa only [uIcc_of_le zero_le_one] using hu)
    _ = _ := by rw [hcast, intervalIntegral.integral_const_mul]; rfl

end
end WeilAxis
```
