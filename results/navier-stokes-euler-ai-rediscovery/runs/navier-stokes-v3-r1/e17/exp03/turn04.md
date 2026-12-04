```lean
open Set

namespace AngularCriterion

theorem primitive_gronwall {T : ℝ} {U B H : ℝ → ℝ}
    (hcU : ContinuousOn U (Icc 0 T)) (hcB : ContinuousOn B (Icc 0 T))
    (hcH : ContinuousOn H (Icc 0 T)) (hB0 : B 0 = 0)
    (hB : ∀ t ∈ Ioo 0 T, 0 ≤ B t)
    (hder : ∀ t ∈ Ioo 0 T, ∃ u b h : ℝ,
      HasDerivAt U u t ∧ HasDerivAt B b t ∧ HasDerivAt H h t ∧
      0 ≤ h ∧ u ≤ b * U t + h) :
    ∀ t ∈ Icc 0 T, U t ≤ (U 0 + H t - H 0) * Real.exp (B t) := by
  let V (t : ℝ) := Real.exp (-(B t)) * U t - H t
  have hdV (t : ℝ) (ht : t ∈ Ioo 0 T) :
      ∃ v : ℝ, HasDerivAt V v t ∧ v ≤ 0 := by
    obtain ⟨u, b, h, du, db, dh, hh, hbal⟩ := hder t ht
    have dn : HasDerivAt (fun s => -(B s)) (-b) t := db.neg
    have de : HasDerivAt (fun s => Real.exp (-(B s))) (Real.exp (-(B t)) * (-b)) t :=
      (Real.hasDerivAt_exp (-(B t))).comp t dn
    have dv := (de.mul du).sub dh
    refine ⟨_, dv, ?_⟩
    change Real.exp (-(B t)) * (-b) * U t + Real.exp (-(B t)) * u - h ≤ 0
    have he : Real.exp (-(B t)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hB t ht))
    nlinarith only [mul_le_mul_of_nonneg_left hbal (Real.exp_pos (-(B t))).le,
      mul_le_mul_of_nonneg_right he hh]
  have hm : AntitoneOn V (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
    · exact ((Real.continuous_exp.comp_continuousOn hcB.neg).mul hcU).sub hcH
    · intro t ht
      rw [interior_Icc] at ht
      obtain ⟨v, hv, _⟩ := hdV t ht
      exact hv.differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      obtain ⟨v, hv, hv'⟩ := hdV t ht
      exact hv.deriv.symm ▸ hv'
  intro t ht
  have hle := hm (show (0 : ℝ) ∈ Icc 0 T from ⟨le_rfl, ht.1.trans ht.2⟩) ht ht.1
  change Real.exp (-(B t)) * U t - H t ≤ Real.exp (-(B 0)) * U 0 - H 0 at hle
  rw [hB0, neg_zero, Real.exp_zero, one_mul, Real.exp_neg] at hle
  apply (div_le_iff₀ (Real.exp_pos (B t))).mp
  rw [div_eq_mul_inv, mul_comm (U t)]
  linarith only [hle]

theorem rescaled_balance_pair {ν E Z D S t : ℝ} {l : ℝ → ℝ}
    (hE : E ≠ 0) (hS : S ≠ 0) (hl : l t ≠ 0)
    (dl : HasDerivAt l (2 * ν * Z / E * l t ^ 3) t) :
    let A := ν * (D + Z^2 / E) / S
    HasDerivAt (fun s => A^2 * E / l s) (-2 * ν * (A^2 * Z * l t)) t ∧
    HasDerivAt (fun s => A^2 * Z * l s)
      (2 * (A^3 * S * l t^3 - ν * (A^2 * D * l t^3))) t := by
  let A := ν * (D + Z^2 / E) / S
  constructor
  · convert (hasDerivAt_const t (A^2 * E)).div dl hl using 1 <;>
      dsimp [A] <;> field_simp [hl, hE, hS] <;> ring
  · convert (hasDerivAt_const t (A^2 * Z)).mul dl using 1 <;>
      dsimp [A] <;> field_simp [hE, hS] <;> ring

end AngularCriterion
```
