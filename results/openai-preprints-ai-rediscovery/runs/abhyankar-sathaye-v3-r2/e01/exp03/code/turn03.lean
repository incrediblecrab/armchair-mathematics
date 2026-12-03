import Mathlib

namespace Problem

def IsCoordinate (n : ℕ) (F : MvPolynomial (Fin n) ℂ) : Prop :=
  ∃ (φ : MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ) (i : Fin n), φ (MvPolynomial.X i) = F

def QuotientIsPolynomialRing (n : ℕ) (F : MvPolynomial (Fin n) ℂ) : Prop :=
  Nonempty ((MvPolynomial (Fin n) ℂ ⧸ Ideal.span {F}) ≃ₐ[ℂ] MvPolynomial (Fin (n - 1)) ℂ)

def P : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ F : MvPolynomial (Fin n) ℂ, QuotientIsPolynomialRing n F → IsCoordinate n F


section
variable {A B : Type*} [CommRing A] [CommRing B] [IsDomain A]

theorem divLift_eval_injective
    (π : A →+* B) (σ : B →+* A) (F : A)
    (hσ : ∀ b, π (σ b) = b) (hF : π F = 0) (hn : F ≠ 0) :
    Function.Injective (Polynomial.eval₂ σ F) := by
  have residue (p : Polynomial B) : π (p.eval₂ σ F) = p.coeff 0 := by
    refine Polynomial.recOnHorner
      (M := fun q => π (q.eval₂ σ F) = q.coeff 0) p ?_ ?_ ?_
    · simp
    · intro q b _ _ ih
      simp [Polynomial.eval₂_add, Polynomial.coeff_add, ih, hσ]
    · intro q _ _
      simp [Polynomial.eval₂_mul, hF]
  have ker (p : Polynomial B) : p.eval₂ σ F = 0 → p = 0 := by
    refine Polynomial.recOnHorner
      (M := fun q => q.eval₂ σ F = 0 → q = 0) p ?_ ?_ ?_
    · exact fun _ => rfl
    · intro q b hq hb _ he
      have hh := residue (q + Polynomial.C b)
      rw [he, map_zero] at hh
      exact (hb (by simpa [Polynomial.coeff_add, hq] using hh.symm)).elim
    · intro q _ ih he
      have hz : q.eval₂ σ F * F = 0 := by
        simpa [Polynomial.eval₂_mul] using he
      rw [ih ((mul_eq_zero.mp hz).resolve_right hn), zero_mul]
  intro p q he
  apply sub_eq_zero.mp
  apply ker
  change (Polynomial.eval₂RingHom σ F) (p - q) = 0
  rw [map_sub]
  exact sub_eq_zero.mpr he

end

#check MvPolynomial.induction_on
#check MvPolynomial.finSuccEquiv_X_zero
#check Polynomial.divX_mul_X_add
#check Polynomial.natDegree_divX



end Problem
