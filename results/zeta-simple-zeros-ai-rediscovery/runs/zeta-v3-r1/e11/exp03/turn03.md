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
        (intervalIntegral.norm_integral_le_integral_norm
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
    have hn : 0 ≤ 1-Real.cos (x*c) := sub_nonneg.mpr (Real.cos_le_one _)
    have he' := congrArg abs he
    rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (mul_nonneg (by norm_num) hn)] at he'
    linarith [Real.neg_one_le_cos (x*c)]
  nlinarith only [hb, abs_le_one x]

theorem integrable_H : Integrable H := by
  have he : H =ᵐ[volume] fun x : ℝ => 2*(x-Real.sin x)/x^3 := by
    filter_upwards [ae_neq (μ := volume) (0:ℝ)] with x hx
    apply (eq_div_iff (pow_ne_zero 3 hx)).mpr
    simpa only [mul_comm (H x)] using closed_form x
  have hm : Measurable (fun x : ℝ => 2*(x-Real.sin x)/x^3) := by fun_prop
  have hi : Integrable (fun x : ℝ => (1+x^2)⁻¹) := by
    first | exact integrable_inv_one_add_sq | exact Real.integrable_inv_one_add_sq | exact?
  apply (hi.const_mul 5).mono' (hm.aestronglyMeasurable.congr he.symm)
  exact Filter.Eventually.of_forall fun x => by
    simpa only [Real.norm_eq_abs, div_eq_mul_inv] using decay x

end

#check Real.fourier_eq
#check Real.fourierInv_eq

example (f : ℝ → ℂ) (hf : Integrable f) (hF : Integrable (𝓕 f)) (x : ℝ)
    (hc : ContinuousAt f x) : 𝓕⁻ (𝓕 f) x = f x := by exact?

end WeilAxis
```
