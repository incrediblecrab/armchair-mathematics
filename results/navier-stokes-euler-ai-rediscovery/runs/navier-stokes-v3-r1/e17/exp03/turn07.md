```lean
open scoped BigOperators

namespace AngularCriterion

private abbrev V := EuclideanSpace ℝ (Fin 3)

def coordDot (u v : V) : ℝ := ∑ i, u i * v i

def crossSquare (u v : V) : ℝ :=
  (u 1 * v 2 - u 2 * v 1)^2 +
  (u 2 * v 0 - u 0 * v 2)^2 +
  (u 0 * v 1 - u 1 * v 0)^2

noncomputable def angularPair (u v : V) : ℝ :=
  crossSquare u v / (‖u‖ * ‖v‖)

private theorem lagrange_three (u v : V) :
    crossSquare u v + (coordDot u v)^2 = ‖u‖^2 * ‖v‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq u, EuclideanSpace.real_norm_sq_eq v]
  simp only [crossSquare, coordDot, Fin.sum_univ_succ]
  ring

private theorem diff_sq_three (u v : V) :
    ‖u-v‖^2 = ‖u‖^2 + ‖v‖^2 - 2 * coordDot u v := by
  rw [EuclideanSpace.real_norm_sq_eq (u-v), EuclideanSpace.real_norm_sq_eq u,
    EuclideanSpace.real_norm_sq_eq v]
  change (∑ i, (u i - v i)^2) =
    (∑ i, u i ^ 2) + (∑ i, v i ^ 2) - 2 * coordDot u v
  simp only [coordDot, Fin.sum_univ_succ]
  ring

theorem angular_increment_defect (u v : V) :
    angularPair u v + (‖u‖ - ‖v‖)^2 +
      (‖u‖ * ‖v‖ - coordDot u v)^2 / (‖u‖ * ‖v‖) = ‖u-v‖^2 := by
  by_cases hu : u = 0
  · subst u
    simp [angularPair]
  by_cases hv : v = 0
  · subst v
    simp [angularPair]
  have hp := mul_ne_zero (norm_ne_zero_iff.mpr hu) (norm_ne_zero_iff.mpr hv)
  have hdiv :
      (crossSquare u v + (‖u‖ * ‖v‖ - coordDot u v)^2) / (‖u‖ * ‖v‖) =
        2 * (‖u‖ * ‖v‖ - coordDot u v) := by
    apply (div_eq_iff hp).2
    linear_combination lagrange_three u v
  calc
    _ = (‖u‖ - ‖v‖)^2 +
        (crossSquare u v + (‖u‖ * ‖v‖ - coordDot u v)^2) / (‖u‖ * ‖v‖) := by
      rw [add_div]
      unfold angularPair
      ring
    _ = _ := by rw [hdiv, diff_sq_three]; ring

theorem angular_pair_bounds (u v : V) :
    0 ≤ angularPair u v ∧ angularPair u v ≤ min (‖u-v‖^2) (‖u‖ * ‖v‖) := by
  constructor
  · unfold angularPair crossSquare
    positivity
  apply le_min
  · linarith only [angular_increment_defect u v, sq_nonneg (‖u‖ - ‖v‖),
      div_nonneg (sq_nonneg (‖u‖ * ‖v‖ - coordDot u v))
        (mul_nonneg (norm_nonneg u) (norm_nonneg v))]
  · by_cases h : ‖u‖ * ‖v‖ = 0
    · simp [angularPair, h]
    have hp : 0 < ‖u‖ * ‖v‖ :=
      lt_of_le_of_ne (mul_nonneg (norm_nonneg u) (norm_nonneg v)) (Ne.symm h)
    unfold angularPair
    apply (div_le_iff₀ hp).2
    nlinarith only [lagrange_three u v, sq_nonneg (coordDot u v)]

theorem angular_split_radius {Q Z D : ℝ} (hZ : 0 < Z) (hD : 0 < D)
    (hsplit : ∀ R : ℝ, 0 < R → Q ≤ 4 * Real.pi * (D * R / 3 + Z / R)) :
    Q ≤ 8 * Real.pi * Real.sqrt (Z * D / 3) := by
  let R := Real.sqrt (3 * Z / D)
  have hR : 0 < R := Real.sqrt_pos.2 (by positivity)
  have hR2 : R^2 = 3 * Z / D := Real.sq_sqrt (by positivity)
  have he : R^2 * D = 3 * Z := (eq_div_iff hD.ne').mp hR2
  have he' : Z / R = D * R / 3 := by
    apply (div_eq_iff hR.ne').2
    linarith only [he]
  have hs : (D * R / 3)^2 = Z * D / 3 := by
    linear_combination D / 9 * he
  have hroot : Real.sqrt (Z * D / 3) = D * R / 3 := by
    rw [← hs, Real.sqrt_sq (by positivity)]
  calc
    Q ≤ 4 * Real.pi * (D * R / 3 + Z / R) := hsplit R hR
    _ = _ := by rw [he', hroot]; ring

end AngularCriterion
```
