import Mathlib

namespace Problem

def IsCoordinate (n : ℕ) (F : MvPolynomial (Fin n) ℂ) : Prop :=
  ∃ (φ : MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ) (i : Fin n), φ (MvPolynomial.X i) = F

def QuotientIsPolynomialRing (n : ℕ) (F : MvPolynomial (Fin n) ℂ) : Prop :=
  Nonempty ((MvPolynomial (Fin n) ℂ ⧸ Ideal.span {F}) ≃ₐ[ℂ] MvPolynomial (Fin (n - 1)) ℂ)

def P : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ F : MvPolynomial (Fin n) ℂ, QuotientIsPolynomialRing n F → IsCoordinate n F


open MvPolynomial

#check Algebra.trdeg
#check MvPolynomial.trdeg
#check MvPolynomial.trdeg_eq
#check AlgEquiv.trdeg_eq
#check AlgEquiv.lift_trdeg_eq
#check Ideal.quotientBotAlgEquiv
#check Ideal.Quotient.botAlgEquiv
#check Ideal.span_singleton_zero
#check Cardinal.mk_fin

example (m : ℕ) :
    Algebra.trdeg ℂ (MvPolynomial (Fin m) ℂ) = (m : Cardinal) := by
  exact?

example (n m : ℕ) (e : MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin m) ℂ) :
    Algebra.trdeg ℂ (MvPolynomial (Fin n) ℂ) =
      Algebra.trdeg ℂ (MvPolynomial (Fin m) ℂ) := by
  exact?



end Problem
