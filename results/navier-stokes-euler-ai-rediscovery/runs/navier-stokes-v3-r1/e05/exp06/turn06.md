```lean
open MeasureTheory Set

theorem rms_radial_square {a b k : ℝ} (hab : a ≤ b)
    {u w : ℝ → ℝ} (hu : ∀ r, HasDerivAt u (w r) r) (hw : Continuous w) :
    (k*a^3-a) * (u a)^2 - (k*b^3-b) * (u b)^2 ≤
      ∫ r in a..b, r^2 * (w r)^2 + (k^2*r^4 + 2 - 5*k*r^2) * (u r)^2 := by
  let G := fun r : ℝ => r^2 * (w r)^2 + (k^2*r^4 + 2 - 5*k*r^2) * (u r)^2
  let B := fun r : ℝ => (k*r^3-r) * (u r)^2
  let H := fun r : ℝ => (3*k*r^2-1) * (u r)^2 + (k*r^3-r) * (2*u r*w r)
  have hc : Continuous u := continuous_iff_continuousAt.mpr fun r => (hu r).continuousAt
  have hcG : Continuous G := by dsimp [G]; fun_prop
  have hcH : Continuous H := by dsimp [H]; fun_prop
  have hB (r : ℝ) : HasDerivAt B (H r) r := by
    have h₁ : HasDerivAt (fun z : ℝ => k*z^3-z) (3*k*r^2-1) r := by
      convert ((((hasDerivAt_id r).pow 3).const_mul k).sub (hasDerivAt_id r)) using 1
      all_goals first | rfl | (simp [id, Pi.pow_apply, Pi.sub_apply] <;> ring)
    have h₂ : HasDerivAt (fun z : ℝ => (u z)^2) (2*u r*w r) r := by
      convert (hu r).pow 2 using 1 <;> ring
    exact h₁.mul h₂
  have hFTC : ∫ r in a..b, H r = B b - B a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hB r)
      (hcH.intervalIntegrable a b)
  have hnon : 0 ≤ ∫ r in a..b, G r + H r := by
    apply intervalIntegral.integral_nonneg hab
    intro r _
    dsimp [G, H]
    nlinarith only [sq_nonneg (r*w r + (k*r^2-1)*u r)]
  rw [intervalIntegral.integral_add (hcG.intervalIntegrable a b) (hcH.intervalIntegrable a b),
    hFTC] at hnon
  change B a - B b ≤ ∫ r in a..b, G r
  linarith only [hnon]

theorem rms_oscillator_product {E D I : ℝ} (hD : 0 < D)
    (h : ∀ k : ℝ, 5*k*E ≤ I + k^2*D) :
    25*E^2 ≤ 4*I*D := by
  have hk := h (5*E/(2*D))
  field_simp [hD.ne'] at hk
  nlinarith only [hk, hD]
```
