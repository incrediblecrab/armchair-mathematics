```lean
namespace SwirlThickness

theorem dilate_integral {φ : ℝ → ℝ} (cφ : Continuous φ) {d : ℝ} (hd : d ≠ 0) (h : ℝ) :
    (∫ z in 0..d*h, φ (z / d)) = d * (∫ z in 0..h, φ z) := by
  let P := fun t : ℝ => ∫ y in 0..t, φ y
  have hp (t : ℝ) : HasDerivAt P (φ t) t :=
    intervalIntegral.integral_hasDerivAt_right (cφ.intervalIntegrable 0 t)
      cφ.stronglyMeasurable.stronglyMeasurableAtFilter cφ.continuousAt
  have hc : Continuous (fun z : ℝ => φ (z / d)) := cφ.comp (continuous_id.div_const d)
  have D (z : ℝ) : HasDerivAt (fun x => d * P (x / d)) (φ (z / d)) z := by
    have H : HasDerivAt (fun x => d * P (x / d)) (d * (φ (z / d) * (1 / d))) z :=
      ((hp _).comp z ((hasDerivAt_id z).div_const d)).const_mul d
    rwa [show d * (φ (z / d) * (1 / d)) = φ (z / d) by field_simp [hd]] at H
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => D z) (hc.intervalIntegrable _ _)]
  simp [P, hd]

theorem column_energy {V W : ℝ → ℝ} (cV : Continuous V) (cW : Continuous W)
    {d : ℝ} (hd : d ≠ 0) (h H L σ : ℝ) :
    (∫ z in 0..d*h, (σ * H * W (z / d)) ^ 2 + (σ * L * (d * V (z / d))) ^ 2) =
      σ ^ 2 * (d * (H ^ 2 * ∫ z in 0..h, (W z) ^ 2) +
        d ^ 3 * (L ^ 2 * ∫ z in 0..h, (V z) ^ 2)) := by
  have i₁ : IntervalIntegrable (fun z : ℝ => (σ * H) ^ 2 * (W (z / d)) ^ 2) volume 0 (d*h) :=
    (continuous_const.mul ((cW.comp (continuous_id.div_const d)).pow 2)).intervalIntegrable _ _
  have i₂ : IntervalIntegrable (fun z : ℝ => (σ * L * d) ^ 2 * (V (z / d)) ^ 2) volume 0 (d*h) :=
    (continuous_const.mul ((cV.comp (continuous_id.div_const d)).pow 2)).intervalIntegrable _ _
  have eW := dilate_integral (φ := fun z => W z ^ 2) (cW.pow 2) hd h
  have eV := dilate_integral (φ := fun z => V z ^ 2) (cV.pow 2) hd h
  calc
    _ = ∫ z in 0..d*h, (σ * H) ^ 2 * (W (z / d)) ^ 2 +
          (σ * L * d) ^ 2 * (V (z / d)) ^ 2 := by
      apply intervalIntegral.integral_congr
      intro z _
      dsimp
      ring
    _ = _ := by
      rw [intervalIntegral.integral_add i₁ i₂, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, eW, eV]
      ring

theorem normalize_energy {σ A B E dmax : ℝ} (hE : 0 < E) (hm : 0 < dmax)
    (fits : E ≤ σ ^ 2 * (dmax * A + dmax ^ 3 * B)) :
    ∃ d ∈ Ioc 0 dmax, σ ^ 2 * (d * A + d ^ 3 * B) = E := by
  let en := fun d : ℝ => σ ^ 2 * (d * A + d ^ 3 * B)
  have ce : Continuous en := by dsimp [en]; fun_prop
  have ez : en 0 = 0 := by simp [en]
  have he : E ∈ Icc (en 0) (en dmax) := ⟨ez.symm ▸ hE.le, fits⟩
  obtain ⟨d, hd, de⟩ := intermediate_value_Icc hm.le ce.continuousOn he
  refine ⟨d, ⟨lt_of_le_of_ne hd.1 ?_, hd.2⟩, de⟩
  intro e
  subst d
  linarith only [ez, de, hE]

-- After column integration, the profile H + σ G' has the same moments
-- for every σ, including when its common moment is strictly negative.
theorem fixed_signed_moments {G G₁ H f : ℝ → ℝ} {a b g : ℝ}
    (cf : Continuous f) (cH : ContinuousOn H (uIcc a b))
    (dG : ∀ r ∈ uIcc a b, HasDerivAt G (G₁ r) r)
    (c₁ : ContinuousOn G₁ (uIcc a b)) (ends : G a = G b)
    (plateau : ∀ r ∈ uIcc a b, H r ≠ 0 → G r = g) (σ : ℝ) :
    (∫ r in a..b, f (G r) * (H r + σ * G₁ r)) = f g * (∫ r in a..b, H r) := by
  let P := fun u : ℝ => ∫ y in 0..u, f y
  have dp (u : ℝ) : HasDerivAt P (f u) u :=
    intervalIntegral.integral_hasDerivAt_right (cf.intervalIntegrable 0 u)
      cf.stronglyMeasurable.stronglyMeasurableAtFilter cf.continuousAt
  have dc (r : ℝ) (hr : r ∈ uIcc a b) :
      HasDerivAt (fun v => P (G v)) (f (G r) * G₁ r) r :=
    (dp _).comp r (dG r hr)
  have cG : ContinuousOn G (uIcc a b) :=
    fun r hr => (dG r hr).continuousAt.continuousWithinAt
  have cg₁ : ContinuousOn (fun r => f (G r) * G₁ r) (uIcc a b) :=
    (cf.comp_continuousOn cG).mul c₁
  have cancel := intervalIntegral.integral_eq_sub_of_hasDerivAt dc
    (cg₁.intervalIntegrable (μ := volume))
  have iz : (∫ r in a..b, f (G r) * G₁ r) = 0 := by
    simpa only [ends, sub_self] using cancel
  calc
    _ = ∫ r in a..b, f g * H r + σ * (f (G r) * G₁ r) := by
      apply intervalIntegral.integral_congr
      intro r hr
      change f (G r) * (H r + σ * G₁ r) = f g * H r + σ * (f (G r) * G₁ r)
      have eqH : f (G r) * H r = f g * H r := by
        by_cases hz : H r = 0
        · simp [hz]
        · rw [plateau r hr hz]
      rw [mul_add, eqH]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_add (f := fun r => f g * H r)
        (g := fun r => σ * (f (G r) * G₁ r)) (continuousOn_const.mul cH).intervalIntegrable
        (continuousOn_const.mul cg₁).intervalIntegrable,
        intervalIntegral.integral_const_mul (f g), intervalIntegral.integral_const_mul σ,
        iz, mul_zero, add_zero]

end SwirlThickness
```
