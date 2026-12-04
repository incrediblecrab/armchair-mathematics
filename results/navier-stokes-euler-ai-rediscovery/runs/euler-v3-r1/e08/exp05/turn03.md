```lean
namespace MaterialTurn

open VortexTube

theorem transport_turn
    (F : X → X) (ω₀ ω₁ : X → X) (x : ℝ → X) (S : ℝ)
    (R : ℝ → X ≃ₗᵢ[ℝ] X)
    (hinj : Function.Injective F)
    (heqv : ∀ θ y, F (R θ y) = R θ (F y))
    (hF : ∀ q ∈ uIcc 0 S, DifferentiableAt ℝ F (x q))
    (hpush : ∀ q ∈ uIcc 0 S, fderiv ℝ F (x q) (ω₀ (x q)) = ω₁ (F (x q)))
    (hx : ∀ q ∈ uIcc 0 S, HasDerivAt x (ω₀ (x q)) q) :
    (∀ q ∈ uIcc 0 S, HasDerivAt (F ∘ x) (ω₁ (F (x q))) q) ∧
    (∀ q θ, F (x q) = R θ (F (x 0)) ↔ x q = R θ (x 0)) := by
  constructor
  · intro q hq
    rw [← hpush q hq]
    exact (hF q hq).hasFDerivAt.comp_hasDerivAt q (hx q hq)
  · intro q θ
    rw [← heqv θ (x 0)]
    exact hinj.eq_iff

theorem projected_period
    (r z Γr Γz : ℝ → ℝ) (S : ℝ)
    (hr : ∀ q ∈ uIcc 0 S, 0 < r q)
    (hreg : ∀ q ∈ uIcc 0 S, 0 < Γr q ^ 2 + Γz q ^ 2)
    (hcurl : ∀ q ∈ uIcc 0 S,
      deriv r q = -(Γz q) / r q ∧ deriv z q = Γr q / r q) :
    (∫ q in 0..S, r q * Real.sqrt ((deriv r q) ^ 2 + (deriv z q) ^ 2) /
      Real.sqrt (Γr q ^ 2 + Γz q ^ 2)) = S := by
  calc
    _ = ∫ _q in (0 : ℝ)..S, (1 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro q hq
      change r q * Real.sqrt ((deriv r q) ^ 2 + (deriv z q) ^ 2) /
        Real.sqrt (Γr q ^ 2 + Γz q ^ 2) = 1
      obtain ⟨dr, dz⟩ := hcurl q hq
      have hp := hr q hq
      have hg := hreg q hq
      have hs : (-(Γz q) / r q) ^ 2 + (Γr q / r q) ^ 2 =
          (Γr q ^ 2 + Γz q ^ 2) / r q ^ 2 := by
        field_simp [hp.ne'] <;> ring
      rw [dr, dz, hs, Real.sqrt_div hg.le, Real.sqrt_sq hp.le]
      field_simp [hp.ne', (Real.sqrt_pos.mpr hg).ne'] <;> ring
    _ = S := by simp

theorem period_radius_length_bound
    {r speed grad : ℝ → ℝ} {a b d R : ℝ}
    (hab : a ≤ b) (hd : 0 < d) (hR : 0 ≤ R)
    (hs : IntervalIntegrable speed volume a b)
    (hi : IntervalIntegrable (fun q => r q * speed q / grad q) volume a b)
    (bounds : ∀ q ∈ Icc a b, r q ≤ R ∧ 0 ≤ speed q ∧ d ≤ grad q) :
    (∫ q in a..b, r q * speed q / grad q) ≤ (R / d) * ∫ q in a..b, speed q := by
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hab hi (hs.const_mul _)
  intro q hq
  obtain ⟨hr, hv, hg⟩ := bounds q hq
  change r q * speed q / grad q ≤ R / d * speed q
  apply (div_le_iff₀ (hd.trans_le hg)).2
  calc
    r q * speed q ≤ R * speed q := mul_le_mul_of_nonneg_right hr hv
    _ = (R / d * speed q) * d := by field_simp [hd.ne']
    _ ≤ (R / d * speed q) * grad q :=
      mul_le_mul_of_nonneg_left hg (mul_nonneg (div_nonneg hR hd.le) hv)

end MaterialTurn
```
