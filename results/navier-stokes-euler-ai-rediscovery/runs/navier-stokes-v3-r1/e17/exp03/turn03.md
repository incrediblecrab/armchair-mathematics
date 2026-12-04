```lean
open Set

namespace AngularCriterion

theorem absorb_enstrophy {ν K Q Z D H S dZ : ℝ}
    (hν : 0 < ν) (hQ : 0 ≤ Q) (hZ : 0 ≤ Z) (hD : 0 ≤ D) (hH : 0 ≤ H)
    (hS : S^2 ≤ K^2 * Q * Z * D)
    (hbal : dZ + 2 * ν * D ≤ 2 * S + 2 * Real.sqrt H * Real.sqrt D) :
    dZ + ν * D ≤ 2 * (K^2 * Q * Z + H) / ν := by
  let B := K^2 * Q * Z
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg (sq_nonneg K) hQ) hZ
  have hS' : S ≤ Real.sqrt B * Real.sqrt D := calc
    S ≤ |S| := le_abs_self _
    _ = Real.sqrt (S^2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (B * D) := Real.sqrt_le_sqrt hS
    _ = _ := Real.sqrt_mul hB D
  have young (A : ℝ) (hA : 0 ≤ A) :
      4 * ν * (Real.sqrt A * Real.sqrt D) ≤ ν^2 * D + 4 * A := calc
    _ ≤ ν^2 * (Real.sqrt D)^2 + 4 * (Real.sqrt A)^2 := by
      nlinarith only [sq_nonneg (ν * Real.sqrt D - 2 * Real.sqrt A)]
    _ = _ := by rw [Real.sq_sqrt hD, Real.sq_sqrt hA]
  apply (le_div_iff₀ hν).2
  change (dZ + ν * D) * ν ≤ 2 * (B + H)
  nlinarith only [mul_le_mul_of_nonneg_left hbal hν.le,
    mul_le_mul_of_nonneg_left hS' hν.le, young B hB, young H hH]

theorem primitive_gronwall {T : ℝ} {U B H : ℝ → ℝ}
    (hcU : ContinuousOn U (Icc 0 T)) (hcB : ContinuousOn B (Icc 0 T))
    (hcH : ContinuousOn H (Icc 0 T)) (hB0 : B 0 = 0)
    (hB : ∀ t ∈ Ioo 0 T, 0 ≤ B t)
    (hder : ∀ t ∈ Ioo 0 T, ∃ u b h : ℝ,
      HasDerivAt U u t ∧ HasDerivAt B b t ∧ HasDerivAt H h t ∧
      0 ≤ h ∧ u ≤ b * U t + h) :
    ∀ t ∈ Icc 0 T, U t ≤ (U 0 + H t - H 0) * Real.exp (B t) := by
  let V := fun t => Real.exp (-B t) * U t - H t
  have hdV (t : ℝ) (ht : t ∈ Ioo 0 T) :
      ∃ v : ℝ, HasDerivAt V v t ∧ v ≤ 0 := by
    obtain ⟨u, b, h, du, db, dh, hh, hbal⟩ := hder t ht
    refine ⟨_, ((((Real.hasDerivAt_exp (-B t)).comp t db.neg).mul du).sub dh), ?_⟩
    change Real.exp (-B t) * -b * U t + Real.exp (-B t) * u - h ≤ 0
    have he : Real.exp (-B t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hB t ht))
    nlinarith only [mul_le_mul_of_nonneg_left hbal (Real.exp_pos (-B t)).le,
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
      simpa only [hv.deriv] using hv'
  intro t ht
  have hle := hm (show (0 : ℝ) ∈ Icc 0 T from ⟨le_rfl, ht.1.trans ht.2⟩) ht ht.1
  simp only [V, hB0, neg_zero, Real.exp_zero, one_mul] at hle
  apply (div_le_iff₀ (Real.exp_pos (B t))).mp
  rw [Real.exp_neg] at hle
  rw [div_eq_mul_inv]
  linarith only [hle, mul_comm (U t) (Real.exp (B t))⁻¹]

end AngularCriterion
```
