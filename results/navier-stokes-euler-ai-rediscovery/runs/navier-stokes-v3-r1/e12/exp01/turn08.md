```lean
open MeasureTheory

namespace HelicalRestriction

-- If F is the radial L²(S²) profile on a middle band, the sphere
-- extension estimate costs ∫ F. This lemma retains the radial width.
theorem weighted_radial_cost {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (F p : X → ℝ) (hp : ∀ᵐ x ∂μ, 0 < p x)
    (hF : Integrable F μ) (hw : Integrable (fun x => p x * (F x)^2) μ)
    (hi : Integrable (fun x => (p x)⁻¹) μ) {J L : ℝ}
    (hJ : (∫ x, p x * (F x)^2 ∂μ) ≤ J) (hL : (∫ x, (p x)⁻¹ ∂μ) ≤ L)
    (hpos : 0 < L) : (∫ x, F x ∂μ)^2 ≤ J*L := by
  let m := ∫ x, F x ∂μ
  have H (c : ℝ) : 2*c*m ≤ J + c^2*L := by
    have hc : Integrable (fun x => c^2 * (p x)⁻¹) μ := hi.const_mul _
    have hab : (∫ x, (2*c)*F x ∂μ) ≤
        ∫ x, p x*(F x)^2 + c^2*(p x)⁻¹ ∂μ := by
      apply integral_mono_ae (hF.const_mul _) (hw.add hc)
      filter_upwards [hp] with x hx
      change (2*c)*F x ≤ p x*(F x)^2 + c^2*(p x)⁻¹
      have he : p x*(F x)^2 + c^2*(p x)⁻¹ - (2*c)*F x =
          (p x*F x-c)^2 / p x := by field_simp [hx.ne'] <;> ring
      exact sub_nonneg.mp (he.symm ▸ div_nonneg (sq_nonneg _) hx.le)
    rw [integral_add hw hc] at hab
    simp only [integral_const_mul] at hab
    exact hab.trans (add_le_add hJ (mul_le_mul_of_nonneg_left hL (sq_nonneg c)))
  change m^2 ≤ J*L
  apply (div_le_iff₀ hpos).mp
  have he : 2*(m/L)*m - (m/L)^2*L = m^2/L := by field_simp [hpos.ne'] <;> ring
  linarith only [he, H (m/L)]

-- The normalization k = Z/A gives D*(1-ρ²) = k²*A exactly.
theorem narrow_scale {A D k ρ : ℝ} (hD : 0 ≤ D)
    (hρ : ρ^2 ≤ 1/2) (hc : D*(1-ρ^2) = k^2*A) : D ≤ 2*k^2*A := by
  nlinarith only [hc, mul_nonneg hD (sub_nonneg.mpr hρ)]

theorem band_weight {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (w r : X → ℝ) {k ρ A D : ℝ} (hk : 0 < k) (hρ : 0 < ρ)
    (hw : ∀ᵐ x ∂μ, 0 ≤ w x) (hr : ∀ᵐ x ∂μ, |r x| ≤ 2*k)
    (hi : Integrable w μ) (hd : Integrable (fun x => w x*(r x)^2) μ)
    (he : Integrable (fun x => w x*(r x-k)^2) μ)
    (hwd : Integrable (fun x => (1+(r x-k)^2/(k^2*ρ^2))*(w x*(r x)^2)) μ)
    (hA : (∫ x, w x ∂μ) ≤ A) (hD : (∫ x, w x*(r x)^2 ∂μ) ≤ D)
    (hE : (∫ x, w x*(r x-k)^2 ∂μ) ≤ D*ρ^2) (hscale : D ≤ 2*k^2*A) :
    (∫ x, (1+(r x-k)^2/(k^2*ρ^2))*w x ∂μ) ≤ 3*A ∧
    (∫ x, (1+(r x-k)^2/(k^2*ρ^2))*(w x*(r x)^2) ∂μ) ≤ 5*D := by
  let c := (k^2*ρ^2)⁻¹
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hc' : c*(D*ρ^2) = D/k^2 := by dsimp [c]; field_simp [hk.ne', hρ.ne']
  have hl : D/k^2 ≤ 2*A := (div_le_iff₀ (sq_pos_of_pos hk)).2 (by linarith only [hscale])
  have hi₁ : Integrable (fun x => c*(w x*(r x-k)^2)) μ := he.const_mul c
  have hi₂ : Integrable (fun x => (4/ρ^2)*(w x*(r x-k)^2)) μ := he.const_mul _
  constructor
  · have H (x : X) : (1+(r x-k)^2/(k^2*ρ^2))*w x =
        w x + c*(w x*(r x-k)^2) := by dsimp [c]; ring
    simp_rw [H]
    rw [integral_add hi hi₁, integral_const_mul]
    linarith only [hA, mul_le_mul_of_nonneg_left hE hc, hc', hl]
  · have H : (∫ x, (1+(r x-k)^2/(k^2*ρ^2))*(w x*(r x)^2) ∂μ) ≤
        ∫ x, w x*(r x)^2 + (4/ρ^2)*(w x*(r x-k)^2) ∂μ := by
      apply integral_mono_ae hwd (hd.add hi₂)
      filter_upwards [hw, hr] with x hx hxr
      change (1+(r x-k)^2/(k^2*ρ^2))*(w x*(r x)^2) ≤
        w x*(r x)^2 + (4/ρ^2)*(w x*(r x-k)^2)
      have hr₂ : (r x)^2 ≤ (2*k)^2 := by
        simpa using pow_le_pow_left₀ (abs_nonneg (r x)) hxr 2
      have hh := mul_le_mul_of_nonneg_left hr₂ (mul_nonneg hx (sq_nonneg (r x-k)))
      have hp : 0 < k^2*ρ^2 := by positivity
      have hx' : (r x-k)^2/(k^2*ρ^2)*(w x*(r x)^2) ≤ (4/ρ^2)*(w x*(r x-k)^2) := by
        rw [div_mul_eq_mul_div]
        apply (div_le_iff₀ hp).2
        have hcancel : (4/ρ^2)*(w x*(r x-k)^2)*(k^2*ρ^2) =
            (2*k)^2*(w x*(r x-k)^2) := by field_simp [hρ.ne'] <;> ring
        rw [hcancel]
        nlinarith only [hh]
      linarith only [hx']
    rw [integral_add hd hi₂, integral_const_mul] at H
    have H' := mul_le_mul_of_nonneg_left hE (show 0 ≤ 4/ρ^2 by positivity)
    have H'' : (4/ρ^2)*(D*ρ^2) = 4*D := by field_simp [hρ.ne']
    linarith only [H, H', H'', hD]

end HelicalRestriction

#check MeasureTheory.integral_add_right_eq_self
#check MeasureTheory.integral_sub_right_eq_self
#check MeasureTheory.integral_comp_mul_left
#check MeasureTheory.integral_comp_mul_right
#check Real.integral_inv_one_add_sq
#check Real.integral_comp_mul_left
```
