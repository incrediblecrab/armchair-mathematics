```lean
namespace MaterialTurn

open VortexTube

theorem turn_volume_jacobian {r Γr Γz rg zg rq zq : ℝ} (hr : 0 < r)
    (hlevel : Γr * rg + Γz * zg = 1)
    (hqr : rq = -Γz / r) (hqz : zq = Γr / r) :
    r * (rg * zq - rq * zg) = 1 := by
  calc
    _ = Γr * rg + Γz * zg := by
      rw [hqr, hqz]
      field_simp [hr.ne'] <;> ring
    _ = 1 := hlevel

theorem near_axis_band_budget {A : Type*} [MeasurableSpace A]
    (μ : Measure A) [IsFiniteMeasure μ] (v : A → X) (Γ r W : A → ℝ)
    {g ρ Ω E : ℝ} (hg : 0 ≤ g) (hΩ : 0 ≤ Ω)
    (hcore : ∀ᵐ x ∂μ, g ≤ |Γ x| ∧ |Γ x| ≤ r x * ‖v x‖ ∧ r x ≤ ρ)
    (hv : Integrable (fun x => ‖v x‖ ^ 2) μ)
    (hE : (∫ x, ‖v x‖ ^ 2 ∂μ) ≤ E)
    (hW : Integrable W μ) (hpeak : ∀ᵐ x ∂μ, W x ≤ Ω) :
    μ.real univ * g ^ 2 ≤ ρ ^ 2 * E ∧
      (∫ x, W x ∂μ) * g ^ 2 ≤ Ω * (ρ ^ 2 * E) := by
  have hp : ∀ᵐ x ∂μ, g ^ 2 ≤ ρ ^ 2 * ‖v x‖ ^ 2 := by
    filter_upwards [hcore] with x hx
    have h := hx.1.trans (hx.2.1.trans
      (mul_le_mul_of_nonneg_right hx.2.2 (norm_nonneg _)))
    simpa only [mul_pow] using pow_le_pow_left₀ hg h 2
  have hm : μ.real univ * g ^ 2 ≤ ρ ^ 2 * E := calc
    _ = ∫ _x : A, g ^ 2 ∂μ := by simp only [integral_const, smul_eq_mul]
    _ ≤ ∫ x, ρ ^ 2 * ‖v x‖ ^ 2 ∂μ :=
      integral_mono_ae (integrable_const _) (hv.const_mul _) hp
    _ = ρ ^ 2 * (∫ x, ‖v x‖ ^ 2 ∂μ) := by rw [integral_const_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hE (sq_nonneg _)
  have hw : (∫ x, W x ∂μ) ≤ μ.real univ * Ω := by
    simpa only [integral_const, smul_eq_mul] using
      (integral_mono_ae hW (integrable_const Ω) hpeak)
  refine ⟨hm, ?_⟩
  calc
    _ ≤ (μ.real univ * Ω) * g ^ 2 := mul_le_mul_of_nonneg_right hw (sq_nonneg _)
    _ = Ω * (μ.real univ * g ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hm hΩ

end MaterialTurn
```
