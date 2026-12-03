import Mathlib

namespace Problem

def IsCoordinate (n : ℕ) (F : MvPolynomial (Fin n) ℂ) : Prop :=
  ∃ (φ : MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ) (i : Fin n), φ (MvPolynomial.X i) = F

def QuotientIsPolynomialRing (n : ℕ) (F : MvPolynomial (Fin n) ℂ) : Prop :=
  Nonempty ((MvPolynomial (Fin n) ℂ ⧸ Ideal.span {F}) ≃ₐ[ℂ] MvPolynomial (Fin (n - 1)) ℂ)

def P : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ F : MvPolynomial (Fin n) ℂ, QuotientIsPolynomialRing n F → IsCoordinate n F


open Polynomial

def calForward {R : Type*} [CommRing R] (m : ℕ) (p : R × R × R) : R × R × R :=
  let w := p.2.2 + p.1 ^ m
  let v := p.2.1 + w ^ m
  (w, v, p.1 + v ^ m)

def calBackward {R : Type*} [CommRing R] (m : ℕ) (p : R × R × R) : R × R × R :=
  let x := p.2.2 - p.2.1 ^ m
  (x, p.2.1 - p.1 ^ m, p.1 - x ^ m)

theorem calBackward_forward {R : Type*} [CommRing R] (m : ℕ) (p : R × R × R) :
    calBackward m (calForward m p) = p := by
  rcases p with ⟨x, y, z⟩
  simp [calBackward, calForward]

theorem calForward_backward {R : Type*} [CommRing R] (m : ℕ) (p : R × R × R) :
    calForward m (calBackward m p) = p := by
  rcases p with ⟨w, v, t⟩
  simp [calBackward, calForward]

theorem calSectionDegrees (m : ℕ) (hm : 2 ≤ m) (x y z : Polynomial ℂ)
    (hs : x + (y + (z + x ^ m) ^ m) ^ m = X)
    (hx : x.natDegree < m) (hz : z.natDegree < m) :
    x.natDegree = 1 ∧ y.natDegree = m * m := by
  let w := z + x ^ m
  let v := y + w ^ m
  have he : x + v ^ m = X := hs
  have he' : v ^ m = X - x := by rw [← he] <;> ring
  have hsmall : (v ^ m).natDegree < m := by
    rw [he']
    apply lt_of_le_of_lt (natDegree_sub_le _ _)
    apply max_lt_iff.mpr
    exact ⟨by rw [natDegree_X]; omega, hx⟩
  have hv : v.natDegree = 0 := by
    by_contra hn
    have hpos : 1 ≤ v.natDegree := by omega
    have hle : m ≤ (v ^ m).natDegree := by
      simpa only [natDegree_pow, Nat.mul_one, Nat.one_mul, Nat.mul_comm] using
        Nat.mul_le_mul_left m hpos
    omega
  have hvp : (v ^ m).natDegree = 0 := by simp [natDegree_pow, hv]
  have hx' : x = X - v ^ m := by rw [← he] <;> ring
  have hxone : x.natDegree = 1 := by
    have hlt : (v ^ m).natDegree < (X : Polynomial ℂ).natDegree := by
      rw [hvp, natDegree_X]; decide
    rw [hx', natDegree_sub_eq_left_of_natDegree_lt hlt, natDegree_X]
  have hxp : (x ^ m).natDegree = m := by simp [natDegree_pow, hxone]
  have hw : w.natDegree = m := by
    have hlt : z.natDegree < (x ^ m).natDegree := by simpa only [hxp] using hz
    change (z + x ^ m).natDegree = m
    rw [natDegree_add_eq_right_of_natDegree_lt hlt, hxp]
  have hwp : (w ^ m).natDegree = m * m := by simp [natDegree_pow, hw]
  have hy : y = v - w ^ m := by dsimp [v]; ring
  have hmpos : 0 < m := by omega
  have hlt : v.natDegree < (w ^ m).natDegree := by
    rw [hv, hwp]
    exact Nat.mul_pos hmpos hmpos
  refine ⟨hxone, ?_⟩
  rw [hy, natDegree_sub_eq_right_of_natDegree_lt hlt, hwp]



end Problem
