import Mathlib

namespace Problem

def IsCoordinate (n : ℕ) (F : MvPolynomial (Fin n) ℂ) : Prop :=
  ∃ (φ : MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ) (i : Fin n), φ (MvPolynomial.X i) = F

def QuotientIsPolynomialRing (n : ℕ) (F : MvPolynomial (Fin n) ℂ) : Prop :=
  Nonempty ((MvPolynomial (Fin n) ℂ ⧸ Ideal.span {F}) ≃ₐ[ℂ] MvPolynomial (Fin (n - 1)) ℂ)

def P : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ F : MvPolynomial (Fin n) ℂ, QuotientIsPolynomialRing n F → IsCoordinate n F


open Polynomial

theorem plateau_degree_obstruction {R : Type*} [CommRing R] [IsDomain R]
    {m : ℕ} (hm : 0 < m) (x y z : Polynomial R) (hz : z ≠ 0)
    (h : (x + (y + z * x ^ m) ^ 2).natDegree = 1) :
    y.natDegree = z.natDegree + m * x.natDegree ∧ m ≤ y.natDegree := by
  let w := y + z * x ^ m
  let f := x + w ^ 2
  have hf : f.natDegree = 1 := h
  have hx : x = f - w ^ 2 := by dsimp [f]; ring
  have hp : (w ^ 2).natDegree = 2 * w.natDegree := by rw [natDegree_pow]
  have hwx : w.natDegree < x.natDegree := by
    by_cases hw : w.natDegree = 0
    · have hlt : (w ^ 2).natDegree < f.natDegree := by omega
      rw [hx, natDegree_sub_eq_left_of_natDegree_lt hlt]
      omega
    · have hlt : f.natDegree < (w ^ 2).natDegree := by omega
      rw [hx, natDegree_sub_eq_right_of_natDegree_lt hlt]
      omega
  have hxn : x ≠ 0 := by
    intro he
    simp [he] at hwx
  have hd : (z * x ^ m).natDegree = z.natDegree + m * x.natDegree := by
    rw [natDegree_mul hz (pow_ne_zero _ hxn), natDegree_pow]
  have h₁ : x.natDegree ≤ m * x.natDegree := by
    simpa using Nat.mul_le_mul_right x.natDegree hm
  have h₂ : m ≤ m * x.natDegree := by
    have hpos : 1 ≤ x.natDegree := by omega
    simpa using Nat.mul_le_mul_left m hpos
  have hlt : w.natDegree < (z * x ^ m).natDegree := by omega
  have hy : y = w - z * x ^ m := by dsimp [w]; ring
  have hdeg : y.natDegree = (z * x ^ m).natDegree := by
    rw [hy, natDegree_sub_eq_right_of_natDegree_lt hlt]
  omega

theorem plateau_sharp_orbit_degree {m : ℕ} (hm : 0 < m) :
    IsLeast {d : ℕ | ∃ x y z : Polynomial ℂ, z.eval 0 = 1 ∧
      x + (y + z * x ^ m) ^ 2 = X ∧ y.natDegree = d} m := by
  constructor
  · refine ⟨X, -(X ^ m), 1, ?_, ?_, ?_⟩ <;> simp
  · rintro d ⟨x, y, z, hz, h, rfl⟩
    have hn : z ≠ 0 := by rintro rfl; simp at hz
    exact (plateau_degree_obstruction hm x y z hn (by rw [h, natDegree_X])).2

#check Polynomial.coeff_iterate_derivative
#check Polynomial.coeff_derivative
#check Polynomial.natDegree_lt_iff_coeff_eq_zero
#check Polynomial.as_sum_range_C_mul_X_pow
#check Function.iterate_succ_apply
#check Function.iterate_succ_apply'
#check Derivation.leibniz
#check Derivation.map_one_eq_zero
#check MvPolynomial.pderiv
#check MvPolynomial.totalDegree_mul_le



end Problem
