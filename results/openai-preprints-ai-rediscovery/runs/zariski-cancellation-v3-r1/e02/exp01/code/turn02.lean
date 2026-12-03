import Mathlib

namespace Problem

def P : Prop :=
  ∀ (n : ℕ) (A : Type) [CommRing A] [Algebra ℂ A], Algebra.FiniteType ℂ A →
    Nonempty (Polynomial A ≃ₐ[ℂ] MvPolynomial (Fin (n + 1)) ℂ) →
      Nonempty (A ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ)


-- from e01/library/l00
open Polynomial in
theorem kr_line_degree_bound (d M : ℕ) (p q r s : Polynomial ℂ)
    (hp : 4 ≤ p.natDegree) (hq : 1 ≤ q.natDegree)
    (hpM : p.natDegree ≤ M) (hrM : r.natDegree ≤ M) (hsM : s.natDegree ≤ M)
    (h : p + p ^ d * q + r ^ 2 + s ^ 3 = 0) :
    4 * d + 1 ≤ 3 * M := by
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp
  have hq0 : q ≠ 0 := by rintro rfl; simp at hq
  have he : p ^ d * q = -(p + r ^ 2 + s ^ 3) := by linear_combination h
  have hn := congrArg Polynomial.natDegree he
  rw [natDegree_mul (pow_ne_zero d hp0) hq0, natDegree_pow, natDegree_neg] at hn
  have h₁ := natDegree_add_le p (r ^ 2)
  have h₂ := natDegree_add_le (p + r ^ 2) (s ^ 3)
  simp only [natDegree_pow] at h₁ h₂
  have h₃ := Nat.mul_le_mul_left d hp
  simp only [Nat.mul_comm d] at h₃ hn
  omega

open MvPolynomial
#check MvPolynomial.totalDegree_monomial
#check MvPolynomial.le_totalDegree
#check MvPolynomial.totalDegree_finset_sum
#check MvPolynomial.totalDegree_sum
#check MvPolynomial.totalDegree_add
#check MvPolynomial.totalDegree_X
#check MvPolynomial.totalDegree_mul
#check MvPolynomial.totalDegree
#check MvPolynomial.degreeOf
#check MvPolynomial.restrictTotalDegree
#check MvPolynomial.mem_restrictTotalDegree
#check MvPolynomial.mem_restrictTotalDegree_iff
#check Finsupp.sum_sub_single
#check Finsupp.sum_add_index'
#check Finsupp.prod_X_pow_eq_monomial
#check MvPolynomial.X_pow_eq_monomial
#check MvPolynomial.monomial_add
#check MvPolynomial.monomial_single_one
#check MvPolynomial.totalDegree_eq_zero_iff
#check MvPolynomial.eq_C_of_totalDegree_zero
#check MvPolynomial.homogeneousComponent
#check MvPolynomial.pderiv_X
#check MvPolynomial.mkDerivation_X
#check Derivation.compAlgHom
#check Derivation.compAlgebraMap
#check Derivation.restrictScalars
#check Derivation.map_algebraMap
#check AlgEquiv.conjDerivation
#check Derivation.congr
#check Derivation.lieEquivMap
#check Polynomial.eq_C_of_derivative_eq_zero
#check Polynomial.derivative_eq_zero
#check Polynomial.derivative_sub
#check Polynomial.algEquivAevalXAddC
#check Polynomial.algEquivAevalXAddC_apply
#check Polynomial.algEquivAevalXAddC_symm
#check Polynomial.evalAlgHom
#check Polynomial.CAlgHom
#check Polynomial.algHom_ext'
#check Polynomial.algHom_ext_of_eq_on_X
#check Polynomial.eval₂_at_apply
#check Polynomial.induction_on'
#check MvPolynomial.eval₂Hom_X
#check MvPolynomial.aeval_C
#check MvPolynomial.eval_eq'
#check Submodule.exists_le_ker_of_notMem
#check LinearMap.pi
#check LinearMap.proj
#check LinearMap.lsum
#check Pi.basisFun
#check Pi.single
#check Finset.univ_sum_single
#check Finset.sum_pi_single
#check Finset.sum_ite_eq'



end Problem
