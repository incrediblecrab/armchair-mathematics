```lean
open MeasureTheory

namespace HelicalConcentration

-- On the complement of [k/2,2k] the same residual controls both
-- the velocity and its first Fourier derivative.
theorem off_band {r k : ℝ} (hk : 0 < k) (hr : 0 ≤ r)
    (hout : r ≤ k/2 ∨ 2*k ≤ r) :
    k ≤ 2*|r-k| ∧ r ≤ 2*|r-k| := by
  rcases hout with h | h
  · rw [abs_of_nonpos (by linarith : r-k ≤ 0)]
    constructor <;> linarith
  · rw [abs_of_nonneg (by linarith : 0 ≤ r-k)]
    constructor <;> linarith

-- μ may already be restricted to the middle band. The full-space
-- residual bound is inherited by restriction since the integrand is nonnegative.
theorem middle_weight {X : Type*} [MeasurableSpace X] {μ : Measure X}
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
  have hc' : c*(D*ρ^2) = D/k^2 := by dsimp [c]; field_simp; ring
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
      field_simp [hk.ne', hρ.ne']
      nlinarith only [hh]
    rw [integral_add hd hi₂, integral_const_mul] at H
    have H' := mul_le_mul_of_nonneg_left hE (show 0 ≤ 4/ρ^2 by positivity)
    have H'' : (4/ρ^2)*(D*ρ^2) = 4*D := by field_simp
    linarith only [H, H', H'', hD]

-- Interpolate the L² and L⁴ bounds for a Fourier piece. With U of
-- order k⁻¹ᐟ² and V of order k¹ᐟ²ρ, the cube bound gains a full ρ.
theorem cube_interpolate {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (g : X → ℝ) (hg : AEStronglyMeasurable g μ) (hn : ∀ᵐ x ∂μ, 0 ≤ g x)
    (h₂ : Integrable (fun x => (g x)^2) μ) (h₄ : Integrable (fun x => (g x)^4) μ)
    {U V : ℝ} (hU : 0 < U) (hV : 0 < V)
    (hb₂ : (∫ x, (g x)^2 ∂μ) ≤ U^2) (hb₄ : (∫ x, (g x)^4 ∂μ) ≤ V^2) :
    Integrable (fun x => (g x)^3) μ ∧ (∫ x, (g x)^3 ∂μ) ≤ U*V := by
  have h₃ : Integrable (fun x => (g x)^3) μ := by
    apply (h₂.add h₄).mono' (hg.pow 3)
    filter_upwards [hn] with x hx
    change ‖(g x)^3‖ ≤ (g x)^2 + (g x)^4
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hx 3)]
    nlinarith only [sq_nonneg (g x - (g x)^2), sq_nonneg (g x), sq_nonneg ((g x)^2)]
  refine ⟨h₃, ?_⟩
  have hi₁ : Integrable (fun x => V^2*(g x)^2) μ := h₂.const_mul _
  have hi₂ : Integrable (fun x => U^2*(g x)^4) μ := h₄.const_mul _
  have H : (∫ x, (2*U*V)*(g x)^3 ∂μ) ≤
      ∫ x, V^2*(g x)^2 + U^2*(g x)^4 ∂μ := by
    apply integral_mono (h₃.const_mul _) (hi₁.add hi₂)
    intro x
    change (2*U*V)*(g x)^3 ≤ V^2*(g x)^2 + U^2*(g x)^4
    nlinarith only [sq_nonneg (V*g x - U*(g x)^2)]
  rw [integral_add hi₁ hi₂] at H
  simp only [integral_const_mul] at H
  apply le_of_mul_le_mul_left (a := 2*U*V) _ (by positivity)
  nlinarith only [H, mul_le_mul_of_nonneg_left hb₂ (sq_nonneg V),
    mul_le_mul_of_nonneg_left hb₄ (sq_nonneg U)]

end HelicalConcentration
```
