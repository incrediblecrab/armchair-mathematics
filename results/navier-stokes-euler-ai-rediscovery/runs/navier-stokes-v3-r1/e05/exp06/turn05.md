```lean
open MeasureTheory Set

-- Radial estimate for the sharper uncertainty inequality on divergence-free fields.
-- On a Fourier ray the two angular derivatives contribute at least 2 u² after
-- integration in angle. Completing the radial square then gives the constant 5.
theorem rms_radial_oscillator {a b k : ℝ} (hab : a ≤ b)
    {u w : ℝ → ℝ} (hu : ∀ r, HasDerivAt u (w r) r) (hw : Continuous w)
    (ha : u a = 0) (hb : u b = 0) :
    0 ≤ ∫ r in a..b,
      r^2 * (w r)^2 + (k^2 * r^4 + 2 - 5*k*r^2) * (u r)^2 := by
  let G := fun r : ℝ => r^2 * (w r)^2 + (k^2 * r^4 + 2 - 5*k*r^2) * (u r)^2
  let B := fun r : ℝ => (k*r^3-r) * (u r)^2
  let H := fun r : ℝ => (3*k*r^2-1) * (u r)^2 + (k*r^3-r) * (2*u r*w r)
  have hc : Continuous u := continuous_iff_continuousAt.mpr fun r => (hu r).continuousAt
  have hcG : Continuous G := by dsimp [G]; fun_prop
  have hcH : Continuous H := by dsimp [H]; fun_prop
  have hB (r : ℝ) : HasDerivAt B (H r) r := by
    have h₁ : HasDerivAt (fun z : ℝ => k*z^3-z) (3*k*r^2-1) r := by
      convert ((((hasDerivAt_id r).pow 3).const_mul k).sub (hasDerivAt_id r)) using 1 <;> ring
    have h₂ : HasDerivAt (fun z : ℝ => (u z)^2) (2*u r*w r) r := by
      convert (hu r).pow 2 using 1 <;> ring
    exact h₁.mul h₂
  have hFTC : ∫ r in a..b, H r = B b - B a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hB r) hcH.intervalIntegrable
  have hzero : (∫ r in a..b, H r) = 0 := by simp [hFTC, B, ha, hb]
  have hnon : 0 ≤ ∫ r in a..b, G r + H r := by
    apply intervalIntegral.integral_nonneg hab
    intro r _
    dsimp [G, H]
    nlinarith only [sq_nonneg (r*w r + (k*r^2-1)*u r)]
  rwa [intervalIntegral.integral_add hcG.intervalIntegrable hcH.intervalIntegrable,
    hzero, add_zero] at hnon

#check intervalIntegral.integral_eq_sub_of_hasDerivAt
#check Continuous.intervalIntegrable
```
