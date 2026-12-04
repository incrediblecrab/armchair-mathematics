```lean
open MeasureTheory

namespace RadialHelicity

theorem centered_moment {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (w r : X → ℝ) (hA : Integrable w μ)
    (hZ : Integrable (fun x => w x * r x) μ)
    (hD : Integrable (fun x => w x * (r x)^2) μ) (k : ℝ) :
    Integrable (fun x => w x * (r x - k)^2) μ ∧
    (∫ x, w x * (r x - k)^2 ∂μ) =
      (∫ x, w x * (r x)^2 ∂μ) - (2*k) * (∫ x, w x * r x ∂μ) +
        k^2 * (∫ x, w x ∂μ) := by
  have hc : Integrable (fun x => (2*k) * (w x * r x)) μ := hZ.const_mul _
  have hk : Integrable (fun x => k^2 * w x) μ := hA.const_mul _
  have hs : Integrable (fun x => w x * (r x)^2 - (2*k) * (w x * r x)) μ :=
    hD.sub hc
  have hex (x : X) : w x * (r x - k)^2 =
      (w x * (r x)^2 - (2*k) * (w x * r x)) + k^2 * w x := by ring
  simp_rw [hex]
  refine ⟨hs.add hk, ?_⟩
  rw [integral_add hs hk, integral_sub hD hc]
  simp only [integral_const_mul]

-- A division-free annulus estimate, valid even for an absent sector.
theorem annular_moments {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (w r : X → ℝ) {l h : ℝ} (hl : 0 ≤ l) (hlh : l ≤ h)
    (hw : ∀ᵐ x ∂μ, 0 ≤ w x)
    (hsupp : ∀ᵐ x ∂μ, w x = 0 ∨ (l ≤ r x ∧ r x ≤ h))
    (hA : Integrable w μ) (hZ : Integrable (fun x => w x * r x) μ)
    (hD : Integrable (fun x => w x * (r x)^2) μ) :
    4*l*h*(∫ x, w x ∂μ)*(∫ x, w x * (r x)^2 ∂μ) ≤
      (l+h)^2*(∫ x, w x * r x ∂μ)^2 := by
  let A := ∫ x, w x ∂μ
  let Z := ∫ x, w x * r x ∂μ
  let D := ∫ x, w x * (r x)^2 ∂μ
  have hi₁ : Integrable (fun x => (l+h) * (w x * r x)) μ := hZ.const_mul _
  have hi₂ : Integrable (fun x => (l*h) * w x) μ := hA.const_mul _
  have hb : (∫ x, w x * (r x)^2 ∂μ) ≤
      ∫ x, (l+h) * (w x * r x) - (l*h) * w x ∂μ := by
    apply integral_mono_ae hD (hi₁.sub hi₂)
    filter_upwards [hw, hsupp] with x hx hxr
    rcases hxr with hz | ⟨hx₁, hx₂⟩
    · simp [hz]
    · nlinarith only [mul_nonneg hx
        (mul_nonneg (sub_nonneg.mpr hx₁) (sub_nonneg.mpr hx₂))]
  rw [integral_sub hi₁ hi₂] at hb
  simp only [integral_const_mul] at hb
  change D ≤ (l+h)*Z - (l*h)*A at hb
  have hAn : 0 ≤ A := integral_nonneg_of_ae hw
  have hDn : 0 ≤ D := by
    apply integral_nonneg_of_ae
    filter_upwards [hw] with x hx
    exact mul_nonneg hx (sq_nonneg _)
  have hlo : 0 ≤ D + l*h*A :=
    add_nonneg hDn (mul_nonneg (mul_nonneg hl (hl.trans hlh)) hAn)
  have hhi : D + l*h*A ≤ (l+h)*Z := by linarith only [hb]
  have hsq := pow_le_pow_left₀ hlo hhi 2
  change 4*l*h*A*D ≤ (l+h)^2*Z^2
  nlinarith only [hsq, sq_nonneg (D - l*h*A)]

theorem width_of_annular_moments {l h A Z D : ℝ}
    (hl : 0 < l) (hlh : l ≤ h) (hA : 0 < A) (hD : 0 < D)
    (hm : 4*l*h*A*D ≤ (l+h)^2*Z^2) :
    1 - Z^2/(A*D) ≤ ((h-l)/(l+h))^2 := by
  have hs : 0 < l+h := by linarith
  have hAD : 0 < A*D := mul_pos hA hD
  rw [div_pow]
  apply (le_div_iff₀ (pow_pos hs 2)).2
  rw [sub_mul, one_mul, div_mul_eq_mul_div]
  apply (le_div_iff₀ hAD).2 (a := (l+h)^2 - (h-l)^2) |>.mpr
  nlinarith only [hm]

end RadialHelicity
```
