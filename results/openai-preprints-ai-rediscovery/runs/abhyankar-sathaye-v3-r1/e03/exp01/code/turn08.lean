import Mathlib

namespace Problem

def IsCoordinate (n : ℕ) (F : MvPolynomial (Fin n) ℂ) : Prop :=
  ∃ (φ : MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ) (i : Fin n), φ (MvPolynomial.X i) = F

def QuotientIsPolynomialRing (n : ℕ) (F : MvPolynomial (Fin n) ℂ) : Prop :=
  Nonempty ((MvPolynomial (Fin n) ℂ ⧸ Ideal.span {F}) ≃ₐ[ℂ] MvPolynomial (Fin (n - 1)) ℂ)

def P : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ F : MvPolynomial (Fin n) ℂ, QuotientIsPolynomialRing n F → IsCoordinate n F


open MvPolynomial

#check MvPolynomial.isTranscendenceBasis_X
#check MvPolynomial.algebraicIndependent_X
#check IsTranscendenceBasis.trdeg_eq
#check IsTranscendenceBasis.mk_eq_trdeg
#check IsTranscendenceBasis.cardinalMk_eq_trdeg
#check Cardinal.natCast_inj
#check AlgEquiv.ofBijective
#check Ideal.Quotient.mk_surjective
#check Ideal.Quotient.mk_injective
#check Ideal.Quotient.mkₐ
#check Ideal.Quotient.nontrivial
#check Ideal.IsPrime.ne_top
#check Ideal.span_singleton_eq_top

example (m : ℕ) :
    IsTranscendenceBasis ℂ (X : Fin m → MvPolynomial (Fin m) ℂ) := by
  exact?

example (m : ℕ) (h : IsTranscendenceBasis ℂ (X : Fin m → MvPolynomial (Fin m) ℂ)) :
    Cardinal.mk (Fin m) = Algebra.trdeg ℂ (MvPolynomial (Fin m) ℂ) := by
  exact?



end Problem
