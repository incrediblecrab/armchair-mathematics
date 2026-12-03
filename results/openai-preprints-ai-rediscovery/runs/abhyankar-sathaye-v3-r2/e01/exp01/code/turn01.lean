import Mathlib

namespace Problem

def IsCoordinate (n : ℕ) (F : MvPolynomial (Fin n) ℂ) : Prop :=
  ∃ (φ : MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ) (i : Fin n), φ (MvPolynomial.X i) = F

def QuotientIsPolynomialRing (n : ℕ) (F : MvPolynomial (Fin n) ℂ) : Prop :=
  Nonempty ((MvPolynomial (Fin n) ℂ ⧸ Ideal.span {F}) ≃ₐ[ℂ] MvPolynomial (Fin (n - 1)) ℂ)

def P : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ F : MvPolynomial (Fin n) ℂ, QuotientIsPolynomialRing n F → IsCoordinate n F


open Polynomial

theorem plateau_time_degree (x w : Polynomial ℂ) (h : x + w ^ 2 = X) :
    x.natDegree = if w.natDegree = 0 then 1 else 2 * w.natDegree := by
  have hx : x = X - w ^ 2 := by rw [← h]; ring
  have hp : (w ^ 2).natDegree = 2 * w.natDegree := by
    rw [natDegree_pow] <;> omega
  rw [hx]
  split_ifs with hw
  · have hlt : (w ^ 2).natDegree < (X : Polynomial ℂ).natDegree := by
      simp [hp, hw]
    rw [natDegree_sub_eq_left_of_natDegree_lt hlt, natDegree_X]
  · have hlt : (X : Polynomial ℂ).natDegree < (w ^ 2).natDegree := by
      rw [natDegree_X, hp]
      omega
    rw [natDegree_sub_eq_right_of_natDegree_lt hlt, hp]

theorem plateau_orbit_bound {m : ℕ} (hm : 0 < m) (x y z : Polynomial ℂ)
    (hz : z ≠ 0) (h : x + (y + z * x ^ m) ^ 2 = X) :
    y.natDegree = z.natDegree + m * x.natDegree ∧ m ≤ y.natDegree := by
  let w := y + z * x ^ m
  have hx := plateau_time_degree x w h
  have hwx : w.natDegree < x.natDegree := by
    split_ifs at hx <;> omega
  have hxn : x ≠ 0 := by
    intro he
    simp [he] at hwx
  have hprod : (z * x ^ m).natDegree = z.natDegree + m * x.natDegree := by
    rw [natDegree_mul hz (pow_ne_zero _ hxn), natDegree_pow] <;> simp [Nat.mul_comm]
  have h₁ : x.natDegree ≤ m * x.natDegree := by
    simpa using Nat.mul_le_mul_right x.natDegree hm
  have h₂ : m ≤ m * x.natDegree := by
    have hpos : 1 ≤ x.natDegree := by omega
    simpa using Nat.mul_le_mul_left m hpos
  have hlt : w.natDegree < (z * x ^ m).natDegree := by omega
  have hy : y = w - z * x ^ m := by dsimp [w]; ring
  have hdeg : y.natDegree = (z * x ^ m).natDegree := by
    rw [hy]
    exact natDegree_sub_eq_right_of_natDegree_lt hlt
  constructor <;> omega

#check MvPolynomial.algHom_ext
#check MvPolynomial.aeval_X
#check AlgEquiv.ofAlgHom



end Problem
