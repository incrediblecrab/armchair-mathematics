import Mathlib

namespace Problem

def P : Prop :=
  ∀ (n : ℕ) (A : Type) [CommRing A] [Algebra ℂ A], Algebra.FiniteType ℂ A →
    Nonempty (Polynomial A ≃ₐ[ℂ] MvPolynomial (Fin (n + 1)) ℂ) →
      Nonempty (A ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ)


open Polynomial in
theorem kr_cusp_line_contact (k : ℕ) (p q R S : Polynomial ℂ)
    (hp : X ∣ p) (hS : S.eval 0 ≠ 0)
    (h : p + p ^ (k + 2) * q + (X ^ 2 * R) ^ 2 + (X * S) ^ 3 = 0) :
    ∃ U : Polynomial ℂ, p = X ^ 3 * U ∧ U.eval 0 ≠ 0 := by
  obtain ⟨A, hA⟩ := hp
  let B : Polynomial ℂ := -(p ^ k * A ^ 2 * q + X ^ 2 * R ^ 2 + X * S ^ 3)
  have he : p = -(p ^ k * p ^ 2 * q + (X ^ 2 * R) ^ 2 + (X * S) ^ 3) := by
    rw [pow_add] at h
    linear_combination h
  have hB : p = X ^ 2 * B := calc
    p = _ := he
    _ = X ^ 2 * B := by dsimp [B]; rw [hA]; ring
  let U : Polynomial ℂ := -(X * p ^ k * B ^ 2 * q + X * R ^ 2 + S ^ 3)
  refine ⟨U, ?_, ?_⟩
  · calc
      p = _ := he
      _ = X ^ 3 * U := by dsimp only [U]; nth_rw 2 [hB]; ring
  · simpa [U] using pow_ne_zero 3 hS

#check MvPolynomial.totalDegree
#check MvPolynomial.aeval_X
#check Polynomial.X_dvd_iff
#check Polynomial.natDegree_le_of_dvd
#check MvPolynomial.totalDegree_le_iff
#check Polynomial.natDegree_comp_le



end Problem
