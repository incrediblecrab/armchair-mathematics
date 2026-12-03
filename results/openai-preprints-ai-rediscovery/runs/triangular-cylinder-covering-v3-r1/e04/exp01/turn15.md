```lean
noncomputable section

theorem edgeMoment_visible_integral :
    2 * (∫ s : ℝ in 0..1, ∫ x : ℝ in (-(1-s)/2)..((1-s)/2),
      (s^2-1/2)*(s^2-x^2)) = 1/720 := by
  calc
    _ = ∫ s : ℝ in 0..1,
        (-22/12)*s^5 + (18/12)*s^4 + (17/12)*s^3 +
        (-11/12)*s^2 + (-3/12)*s^1 + 1/12 := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro s _
      dsimp only
      rw [intervalIntegral.integral_const_mul (s^2-1/2) (fun x : ℝ => s^2-x^2),
        intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
          ((continuous_pow 2).intervalIntegrable _ _),
        intervalIntegral.integral_const, integral_pow]
      simp only [smul_eq_mul]
      ring
    _ = _ := by
      simp (disch := apply Continuous.intervalIntegrable <;> fun_prop) only
        [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
         integral_pow, intervalIntegral.integral_const, smul_eq_mul]
      norm_num

-- The cost lost on an unsaturated chart is controlled by its missing mass,
-- even when the visible test changes sign.
theorem edgeMoment_deficit_transfer {α : Type*} [MeasurableSpace α]
    (ν τ : Measure α) [IsFiniteMeasure ν] [IsFiniteMeasure τ]
    (hle : ν ≤ τ) {f : α → ℝ} {M : ℝ} (hi : Integrable f τ)
    (hb : ∀ᵐ x ∂ν, f x ≤ M) :
    (∫ x, f x ∂τ) - (∫ x, f x ∂ν) ≤
      M * ((τ Set.univ).toReal - (ν Set.univ).toReal) := by
  have hpos : 0 ≤ᵐ[ν] (fun x => M - f x) := by
    filter_upwards [hb] with x hx using sub_nonneg.mpr hx
  have h := integral_mono_measure hle hpos ((integrable_const M).sub hi)
  rw [integral_sub (integrable_const _) (hi.mono_measure hle),
    integral_sub (integrable_const _) hi, integral_const, integral_const] at h
  simp only [smul_eq_mul, Measure.real] at h
  linarith only [h]

theorem edgeMoment_chord_test_bound {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hs : p+q ≤ 1) : p^2*q^2 ≤ 1/16 := by
  have hs2 : (p+q)^2 ≤ 1 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hs) (by linarith : 0 ≤ 1+(p+q))]
  have hprod : p*q ≤ 1/4 := by nlinarith only [hs2,sq_nonneg (p-q)]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hprod)
    (show 0 ≤ 1/4+p*q by positivity)]

-- With the quartic test normalized as in the clipped-chord lemma, a
-- nonnegative correction of scale eight fits below the unit chart budget.
theorem edgeMoment_chart_price_nonneg (f₁ f₂ f₃ V E : ℝ)
    (h₁ : f₁ ≤ 1/16) (h₂ : f₂ ≤ 1/16) (h₃ : f₃ ≤ 1/16)
    (hV : V ≤ 1/2) (hE : 0 ≤ E) :
    0 ≤ 1 - 8*((f₁+f₂+5*f₃)/4) + 8*(1/30240 : ℝ)^2*(E-V) := by
  linarith only [h₁,h₂,h₃,hV,hE]

example : 1 + 8*(1/30240 : ℝ)^2*(28/30240 - 1/720) =
    1 - 1/246903552000 := by norm_num

end
```
