import Mathlib

namespace Problem

def IsCoordinate (n : ℕ) (F : MvPolynomial (Fin n) ℂ) : Prop :=
  ∃ (φ : MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ) (i : Fin n), φ (MvPolynomial.X i) = F

def QuotientIsPolynomialRing (n : ℕ) (F : MvPolynomial (Fin n) ℂ) : Prop :=
  Nonempty ((MvPolynomial (Fin n) ℂ ⧸ Ideal.span {F}) ≃ₐ[ℂ] MvPolynomial (Fin (n - 1)) ℂ)

def P : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ F : MvPolynomial (Fin n) ℂ, QuotientIsPolynomialRing n F → IsCoordinate n F


open Polynomial

theorem calOptimalSectionProfile {K : Type*} [Field K] (m : ℕ) (hm : 2 ≤ m)
    (x y z w v : Polynomial K) (hw : z + x ^ m = w) (hv : y + w ^ m = v)
    (hf : x + v ^ m = X) :
    (x.natDegree ≤ m ∧ y.natDegree ≤ m ∧ z.natDegree ≤ m) ↔
      v.natDegree = 0 ∧ w.natDegree ≤ 1 ∧ x.natDegree = 1 ∧ z.natDegree = m := by
  have hm₁ : 1 ≤ m := by omega
  have hm₀ : 0 < m := by omega
  have powdeg (p : Polynomial K) : (p ^ m).natDegree = m * p.natDegree := by
    simp only [natDegree_pow, Nat.mul_comm]
  have rootbound (p : Polynomial K) (h : (p ^ m).natDegree ≤ m) :
      p.natDegree ≤ 1 := by
    by_contra! hbig
    have hlt : m < m * p.natDegree := by
      simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left hbig hm₀
    rw [powdeg] at h
    omega
  have ev : v ^ m = X - x := by rw [← hf]; ring
  have ew : w ^ m = v - y := by rw [← hv]; ring
  have ex : x ^ m = w - z := by rw [← hw]; ring
  constructor
  · rintro ⟨hx, hy, hz⟩
    have hv₁ := rootbound v (by
      rw [ev]
      exact (natDegree_sub_le _ _).trans
        (max_le (by simpa only [natDegree_X] using hm₁) hx))
    have hw₁ := rootbound w (by
      rw [ew]
      exact (natDegree_sub_le _ _).trans (max_le (hv₁.trans hm₁) hy))
    have hx₁ := rootbound x (by
      rw [ex]
      exact (natDegree_sub_le _ _).trans (max_le (hw₁.trans hm₁) hz))
    have hv₀ : v.natDegree = 0 := by
      have h : (v ^ m).natDegree ≤ 1 := by
        rw [ev]
        exact (natDegree_sub_le _ _).trans (max_le (by simp) hx₁)
      by_contra hn
      have hpos : 1 ≤ v.natDegree := by omega
      have hle : m ≤ m * v.natDegree := by
        simpa only [Nat.mul_one] using Nat.mul_le_mul_left m hpos
      rw [powdeg] at h
      omega
    have hxexact : x.natDegree = 1 := by
      have hlt : (v ^ m).natDegree < (X : Polynomial K).natDegree := by
        simp [powdeg, hv₀]
      have he : x = X - v ^ m := by rw [← hf]; ring
      rw [he, natDegree_sub_eq_left_of_natDegree_lt hlt, natDegree_X]
    have hxp : (x ^ m).natDegree = m := by rw [powdeg, hxexact, Nat.mul_one]
    have hlt : w.natDegree < (x ^ m).natDegree := by rw [hxp]; omega
    have he : z = w - x ^ m := by rw [← hw]; ring
    refine ⟨hv₀, hw₁, hxexact, ?_⟩
    rw [he, natDegree_sub_eq_right_of_natDegree_lt hlt, hxp]
  · rintro ⟨hv₀, hw₁, hxexact, hzexact⟩
    refine ⟨hxexact.le.trans hm₁, ?_, hzexact.le⟩
    have hwp : (w ^ m).natDegree ≤ m := by
      rw [powdeg]
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left m hw₁
    have he : y = v - w ^ m := by rw [← hv]; ring
    rw [he]
    exact (natDegree_sub_le _ _).trans (max_le (hv₀.le.trans (Nat.zero_le _)) hwp)



end Problem
