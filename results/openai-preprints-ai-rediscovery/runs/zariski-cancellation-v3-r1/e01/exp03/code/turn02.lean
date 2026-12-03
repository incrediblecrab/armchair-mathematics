import Mathlib

namespace Problem

def P : Prop :=
  ∀ (n : ℕ) (A : Type) [CommRing A] [Algebra ℂ A], Algebra.FiniteType ℂ A →
    Nonempty (Polynomial A ≃ₐ[ℂ] MvPolynomial (Fin (n + 1)) ℂ) →
      Nonempty (A ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ)


#check MvPolynomial.totalDegree
#check MvPolynomial.le_totalDegree
#check MvPolynomial.degreeOf_le_totalDegree
#check MvPolynomial.as_sum
#check MvPolynomial.support
#check MvPolynomial.mem_support_iff
#check MvPolynomial.aeval_monomial
#check MvPolynomial.eval₂_monomial
#check MvPolynomial.aeval_X
#check MvPolynomial.aeval_C
#check MvPolynomial.pderiv
#check MvPolynomial.pderiv_monomial
#check MvPolynomial.induction_on
#check Finsupp.prod_fintype
#check Finsupp.sum_fintype
#check Fin.sum_univ_succ
#check Nat.add_mul_mod_self_left
#check Nat.add_mul_div_left
#check Polynomial.coeff_X_pow
#check Polynomial.coeff_C_mul
#check Polynomial.coeff_sum
#check Polynomial.eq_C_of_derivative_eq_zero
#check Finset.sum_eq_single



end Problem
