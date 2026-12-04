```lean
open Set

theorem trial_absorb {ν k X dX D g r : ℝ}
    (hν : 0 < ν) (hD : 0 ≤ D) (hsmall : k * Real.sqrt X ≤ ν / 2)
    (h : dX / 2 + ν * D ≤ g * X + k * Real.sqrt X * D + r * Real.sqrt D) :
    dX + ν / 2 * D ≤ 2 * g * X + 2 * (r ^ 2 / ν) := by
  have hy : r * Real.sqrt D - ν / 4 * D ≤ r ^ 2 / ν := by
    apply (le_div_iff₀ hν).2
    have hs : ν ^ 2 * (Real.sqrt D) ^ 2 = ν ^ 2 * D := by
      rw [Real.sq_sqrt hD]
    nlinarith only [sq_nonneg (ν * Real.sqrt D - 2 * r), hs]
  linarith only [h, hy, mul_le_mul_of_nonneg_right hsmall hD]

theorem trial_signed_integrating_factor {T : ℝ} {X G F g q : ℝ → ℝ}
    (hcX : ContinuousOn X (Icc 0 T)) (hcG : ContinuousOn G (Icc 0 T))
    (hcF : ContinuousOn F (Icc 0 T))
    (hdX : ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ X t)
    (hdG : ∀ t ∈ Ioo 0 T, HasDerivAt G (g t) t)
    (hdF : ∀ t ∈ Ioo 0 T, HasDerivAt F (Real.exp (-2 * G t) * q t) t)
    (he : ∀ t ∈ Ioo 0 T, deriv X t ≤ 2 * g t * X t + q t) :
    ∀ t ∈ Icc 0 T, Real.exp (-2 * G t) * X t ≤
      Real.exp (-2 * G 0) * X 0 + F t - F 0 := by
  let B : ℝ → ℝ := fun t => Real.exp (-2 * G t)
  let H : ℝ → ℝ := fun t => B t * X t - F t
  have hcB : ContinuousOn B (Icc 0 T) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hcG)
  have hcH : ContinuousOn H (Icc 0 T) := (hcB.mul hcX).sub hcF
  have hH (t : ℝ) (ht : t ∈ Ioo 0 T) :
      HasDerivAt H (B t * (deriv X t - 2 * g t * X t - q t)) t := by
    have hb₀ := ((hasDerivAt_const t (-2 : ℝ)).mul (hdG t ht)).exp
    have hb : HasDerivAt B (B t * (-2 * g t)) t := by
      simpa [B, mul_comm, mul_left_comm, mul_assoc] using hb₀
    have hm := (hb.mul (hdX t ht).hasDerivAt).sub (hdF t ht)
    change HasDerivAt H _ t at hm
    convert hm using 1 <;> dsimp only [B] <;> ring
  have ha : AntitoneOn H (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hcH
    · intro t ht
      rw [interior_Icc] at ht
      exact (hH t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hH t ht).deriv]
      apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      linarith only [he t ht]
  intro t ht
  have hz : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have hh := ha hz ht ht.1
  change B t * X t - F t ≤ B 0 * X 0 - F 0 at hh
  change B t * X t ≤ B 0 * X 0 + F t - F 0
  linarith only [hh]
```
