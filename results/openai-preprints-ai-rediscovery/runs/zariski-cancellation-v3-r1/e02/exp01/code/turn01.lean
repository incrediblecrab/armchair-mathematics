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
#check MvPolynomial.pderiv
#check MvPolynomial.mkDerivation
#check MvPolynomial.mkDerivation_apply
#check MvPolynomial.derivation_ext
#check MvPolynomial.totalDegree_pderiv
#check MvPolynomial.pderiv_monomial
#check MvPolynomial.induction_on_monomial
#check MvPolynomial.totalDegree_le_iff
#check MvPolynomial.as_sum
#check MvPolynomial.sum_monomial_eq
#check MvPolynomial.pderiv_aeval
#check MvPolynomial.finSuccEquiv
#check MvPolynomial.finSuccEquiv_apply
#check MvPolynomial.aeval_X
#check MvPolynomial.aeval_eq_bind₁
#check Polynomial.derivative
#check Polynomial.derivativeAlg
#check Polynomial.derivative'
#check Polynomial.eval₂AlgHom
#check Polynomial.aeval
#check Polynomial.algHom_ext
#check MvPolynomial.algHom_ext
#check MvPolynomial.aeval_unique
#check LinearMap.range_dualMap_eq_dualAnnihilator_ker
#check Submodule.exists_le_ker_of_notMem
#check Subspace.exists_le_ker_of_notMem
#check Fin.succAbove
#check Fin.succAboveCases
#check Equiv.swap
#check MvPolynomial.renameEquiv



end Problem
