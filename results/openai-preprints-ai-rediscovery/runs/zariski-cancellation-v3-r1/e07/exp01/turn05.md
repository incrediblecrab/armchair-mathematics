```lean
namespace SixFields
open MvPolynomial
noncomputable section

abbrev S := MvPolynomial (Fin 7) ℂ
abbrev v (i : Fin 7) : S := X i

-- Generator order: x, y, z, h, T, U, V.
def a : S := v 0 * v 2 - v 1 * v 1
def b : S := v 0 * v 3 * v 3 - (v 1 + v 1) * v 2 * v 3 + v 2 * v 2 * v 2
def r : S := v 0 * v 3 - v 1 * v 2
def F : S := a * v 5 + b * v 6 - v 4 - r * v 4 * v 4

inductive Move
  | dt | dv | dh | lower | upper | cross

def axis : Move → Fin 7
  | .cross => 6
  | _ => 5

def den : Move → S
  | .cross => b
  | _ => a

def speed : Move → Fin 7 → S
  | .dt    => ![0, 0, 0, 0, 1, 0, 0]
  | .dv    => ![0, 0, 0, 0, 0, 0, 1]
  | .dh    => ![0, 0, 0, 1, 0, 0, 0]
  | .lower => ![0, v 0, v 1 + v 1, 0, 0, 0, 0]
  | .upper => ![v 1 + v 1, v 2, 0, 0, 0, 0, 0]
  | .cross => ![v 2 + v 2, v 3, 0, 0, 0, 0, 0]

def raw (m : Move) : Derivation ℂ S S := mkDerivation ℂ (speed m)

theorem raw_X (m : Move) (j : Fin 7) : raw m (X j) = speed m j :=
  mkDerivation_X _ _ _

theorem raw_den (m : Move) : raw m (den m) = 0 := by
  cases m <;>
    simp [den, a, b, v, Derivation.leibniz, smul_eq_mul, raw_X, speed] <;> ring

theorem partial_den (m : Move) : pderiv (axis m) (den m) = 0 := by
  cases m <;>
    norm_num [axis, den, a, b, v, Derivation.leibniz, smul_eq_mul, pderiv_X, Pi.single_apply]

theorem partial_F (m : Move) : pderiv (axis m) F = den m := by
  cases m <;>
    norm_num [axis, den, F, a, b, r, v, Derivation.leibniz, smul_eq_mul,
      pderiv_X, Pi.single_apply] <;> ring

theorem speed_free (m : Move) (j : Fin 7) : pderiv (axis m) (speed m j) = 0 := by
  cases m <;> fin_cases j <;> norm_num [axis, speed, v, pderiv_X, Pi.single_apply]

theorem raw_axis (m : Move) : raw m (X (axis m)) = 0 := by
  rw [raw_X]
  cases m <;> rfl

theorem partial_raw (m : Move) (p : S) :
    pderiv (axis m) (raw m p) = raw m (pderiv (axis m) p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    have hc (D : Derivation ℂ S S) : D (C c) = 0 := D.map_algebraMap c
    simp only [hc, map_zero]
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp =>
    have hj : pderiv (axis m) (raw m (X j)) = raw m (pderiv (axis m) (X j)) := by
      rw [raw_X, speed_free, pderiv_X]
      by_cases he : j = axis m <;> simp [Pi.single_apply, he, Ne.symm, eq_comm]
    simp only [Derivation.leibniz, smul_eq_mul, map_add, hp, hj]
    ring

def lift (m : Move) : Derivation ℂ S S :=
  den m • raw m - raw m F • pderiv (axis m)

theorem lift_apply (m : Move) (p : S) :
    lift m p = den m * raw m p - raw m F * pderiv (axis m) p := rfl

theorem lift_F (m : Move) : lift m F = 0 := by
  rw [lift_apply, partial_F]
  ring

theorem lift_den (m : Move) : lift m (den m) = 0 := by
  simp [lift_apply, raw_den, partial_den]

theorem lift_axis (m : Move) : lift m (X (axis m)) = -raw m F := by
  simp [lift_apply, raw_axis, pderiv_X]

theorem axis_speed_free (m : Move) : pderiv (axis m) (raw m F) = 0 := by
  rw [partial_raw, partial_F, raw_den]

end
end SixFields
```
