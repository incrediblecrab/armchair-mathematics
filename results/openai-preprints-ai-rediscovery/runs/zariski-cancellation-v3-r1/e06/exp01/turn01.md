```lean
namespace TranslationDescent
open Polynomial

#check Derivation.iterate_leibniz
#check Derivation.leibniz
#check Derivation.leibniz_pow
#check Function.iterate_succ_apply'
#check Function.iterate_succ_apply
#check Polynomial.coeff_mul_add_eq_of_natDegree_le
#check Polynomial.coeff_mul_degree_add_degree
#check Polynomial.coeff_mul_X_pow
#check Polynomial.coeff_C_mul
#check Polynomial.natDegree_le_iff_coeff_eq_zero
#check Polynomial.natDegree_le_iff_degree_le
#check Polynomial.natDegree_le_pred
#check Polynomial.eraseLead_add_monomial_natDegree_leadingCoeff
#check Polynomial.induction_with_natDegree_le
#check Polynomial.induction_on'
#check Polynomial.sum_monomial_eq
#check Algebra.FiniteType.out
#check Algebra.adjoin_induction
#check Derivation.mk'
#check Polynomial.mapCoeffs
#check Polynomial.derivationToAlg
#check Polynomial.mkDerivation
#check Polynomial.coeff_derivative
#check MvPolynomial.pderiv_eq_zero
#check MvPolynomial.eq_C_of_pderiv_eq_zero
#check MvPolynomial.pderiv_monomial
#check Polynomial.eq_C_of_derivative_eq_zero
#check Fin.sum_univ_two
#check Nat.findGreatest_spec
#check Nat.findGreatest_is_greatest
#check Finset.sum_eq_single
#check Nat.choose_pos

end TranslationDescent
```
