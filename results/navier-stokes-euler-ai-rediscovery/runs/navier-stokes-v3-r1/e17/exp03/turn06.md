```lean
open Set
open scoped BigOperators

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
    have de := (Real.hasDerivAt_exp (-(B t))).comp t dn
    have dv := (de.mul du).sub dh
    change HasDerivAt V
      (Real.exp (-(B t)) * (-b) * U t + Real.exp (-(B t)) * u - h) t at dv
    refine ⟨_, dv, ?_⟩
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
      rw [hv.deriv]
      exact hv'
  intro t ht
  have hle := hm (show (0 : ℝ) ∈ Icc 0 T from ⟨le_rfl, ht.1.trans ht.2⟩) ht ht.1
  change Real.exp (-(B t)) * U t - H t ≤ Real.exp (-(B 0)) * U 0 - H 0 at hle
  rw [hB0, neg_zero, Real.exp_zero, one_mul, Real.exp_neg] at hle
  apply (div_le_iff₀ (Real.exp_pos (B t))).mp
  rw [div_eq_mul_inv, mul_comm (U t)]
  linarith only [hle]

def dot3 (u v : Fin 3 → ℝ) : ℝ := ∑ i, u i * v i

-- For the stretching kernel, c is the normalized cross product of the
-- two directions, n is the first direction, and e is the separation direction.
theorem kernel_direction_factor (e n c : Fin 3 → ℝ)
    (he : dot3 e e = 1) (hn : dot3 n n = 1) (hc : dot3 c c = 1)
    (hnc : dot3 n c = 0) : |dot3 e n * dot3 e c| ≤ 1 / 2 := by
  let a := dot3 e n
  let b := dot3 e c
  have hexp : (∑ i, (e i - a * n i - b * c i)^2) =
      dot3 e e - 2*a*dot3 e n - 2*b*dot3 e c +
      a^2*dot3 n n + 2*a*b*dot3 n c + b^2*dot3 c c := by
    simp only [dot3, Fin.sum_univ_succ]
    ring
  have hp := Finset.sum_nonneg (s := Finset.univ)
    (fun (i : Fin 3) _ => sq_nonneg (e i - a * n i - b * c i))
  rw [hexp, he, hn, hc, hnc] at hp
  change 0 ≤ 1 - 2*a*a - 2*b*b + a^2*1 + 2*a*b*0 + b^2*1 at hp
  change |a*b| ≤ 1 / 2
  exact abs_le.mpr ⟨by nlinarith only [hp, sq_nonneg (a+b)],
    by nlinarith only [hp, sq_nonneg (a-b)]⟩

theorem scale_angular_primitive {q k t : ℝ} {l : ℝ → ℝ}
    (hk : k ≠ 0) (hl : l t ≠ 0) (dl : HasDerivAt l (k * l t ^ 3) t) :
    HasDerivAt (fun s => (q / k) * Real.log (l s)) (q * l t ^ 2) t := by
  have dh := (hasDerivAt_const t (q/k)).mul (dl.log hl)
  convert dh using 1 <;> field_simp [hk, hl] <;> ring

end AngularCriterion
```
