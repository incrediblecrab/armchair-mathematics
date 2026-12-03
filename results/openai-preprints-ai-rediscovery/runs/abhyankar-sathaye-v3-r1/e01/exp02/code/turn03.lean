import Mathlib

namespace Problem

def IsCoordinate (n : ℕ) (F : MvPolynomial (Fin n) ℂ) : Prop :=
  ∃ (φ : MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ) (i : Fin n), φ (MvPolynomial.X i) = F

def QuotientIsPolynomialRing (n : ℕ) (F : MvPolynomial (Fin n) ℂ) : Prop :=
  Nonempty ((MvPolynomial (Fin n) ℂ ⧸ Ideal.span {F}) ≃ₐ[ℂ] MvPolynomial (Fin (n - 1)) ℂ)

def P : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ F : MvPolynomial (Fin n) ℂ, QuotientIsPolynomialRing n F → IsCoordinate n F


#check calSectionDegrees
#check calEquiv
#check MvPolynomial.degreeOf
#check MvPolynomial.degreeOf_eq_sup
#check MvPolynomial.degreeOf_monomial_le
#check MvPolynomial.le_degreeOf_of_mem_support
#check MvPolynomial.degreeOf_X
#check MvPolynomial.degreeOf_pow
#check MvPolynomial.degreeOf_sub_le
#check MvPolynomial.degreeOf_add_le
#check MvPolynomial.as_sum
#check MvPolynomial.aeval_monomial
#check MvPolynomial.aeval_X
#check Finsupp.prod
#check Finset.prod_eq_single
#check Polynomial.natDegree_C_mul_le
#check Polynomial.natDegree_mul_le
#check Polynomial.natDegree_prod_le
#check Polynomial.natDegree_sum_le_of_forall_le
#check Polynomial.natDegree_X_pow
#check Finset.le_sup
#check AlgEquiv.symm_apply_apply



end Problem
