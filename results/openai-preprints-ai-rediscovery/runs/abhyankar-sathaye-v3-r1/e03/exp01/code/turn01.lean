import Mathlib

namespace Problem

def IsCoordinate (n : ℕ) (F : MvPolynomial (Fin n) ℂ) : Prop :=
  ∃ (φ : MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ) (i : Fin n), φ (MvPolynomial.X i) = F

def QuotientIsPolynomialRing (n : ℕ) (F : MvPolynomial (Fin n) ℂ) : Prop :=
  Nonempty ((MvPolynomial (Fin n) ℂ ⧸ Ideal.span {F}) ≃ₐ[ℂ] MvPolynomial (Fin (n - 1)) ℂ)

def P : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ F : MvPolynomial (Fin n) ℂ, QuotientIsPolynomialRing n F → IsCoordinate n F


#check MvPolynomial.isUnit_iff
#check MvPolynomial.isUnit_iff_totalDegree_of_isReduced
#check MvPolynomial.totalDegree_mul
#check MvPolynomial.totalDegree_mul_of_ne_zero
#check MvPolynomial.totalDegree_le_of_dvd
#check MvPolynomial.totalDegree_sub
#check MvPolynomial.totalDegree_add
#check MvPolynomial.totalDegree_C
#check MvPolynomial.totalDegree_eq_zero_iff
#check MvPolynomial.C_eq_coe_nat
#check Ideal.Quotient.mkₐ
#check Ideal.Quotient.eq
#check Ideal.Quotient.eq_zero_iff_mem
#check Ideal.mem_span_singleton
#check Ideal.Quotient.isDomain_iff_prime
#check Ideal.isPrime_iff_prime
#check Ideal.span_singleton_prime
#check prime_iff_isPrime_span
#check Prime.irreducible
#check Irreducible
#check irreducible_iff
#check IsUnit.of_mul_eq_one
#check isUnit_of_mul_isUnit_left
#check isUnit_of_mul_isUnit_right
#check AlgEquiv.commutes
#check MvPolynomial.algebraMap_eq



end Problem
