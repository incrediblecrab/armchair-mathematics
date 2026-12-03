import Mathlib

namespace Problem

def P : Prop :=
  ∀ (n : ℕ) (A : Type) [CommRing A] [Algebra ℂ A], Algebra.FiniteType ℂ A →
    Nonempty (Polynomial A ≃ₐ[ℂ] MvPolynomial (Fin (n + 1)) ℂ) →
      Nonempty (A ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ)


private abbrev FourPoly := MvPolynomial (Fin 4) ℂ

private noncomputable def sliceChart (N : ℕ) : FourPoly ≃ₐ[ℂ] FourPoly := by
  let x : Fin 4 → FourPoly := MvPolynomial.X
  let a := x 1 + x 0 ^ N
  let b := x 2 + a ^ N
  let f : FourPoly →ₐ[ℂ] FourPoly :=
    MvPolynomial.aeval ![x 0, x 1 - x 0 ^ N, x 2 - x 1 ^ N, x 3 - x 2 ^ N]
  let g : FourPoly →ₐ[ℂ] FourPoly :=
    MvPolynomial.aeval ![x 0, a, b, x 3 + b ^ N]
  apply AlgEquiv.ofAlgHom f g <;> apply MvPolynomial.algHom_ext <;> intro i <;>
    fin_cases i <;> simp [f, g, a, b, x]

#check MvPolynomial.finSuccEquiv
#check MvPolynomial.finSuccEquiv_X_zero
#check MvPolynomial.finSuccEquiv_X_succ
#check Polynomial.derivative_map
#check Polynomial.iterate_derivative_eq_zero
#check Polynomial.iterate_derivative_eq_zero_of_natDegree_lt
#check Polynomial.mapAlgHom
#check MvPolynomial.totalDegree_sub
#check MvPolynomial.totalDegree_pow
#check AlgEquiv.ofAlgHom_apply
#check AlgEquiv.ofAlgHom_symm_apply
#check MvPolynomial.pderiv_C
#check MvPolynomial.pderiv_X_self
#check MvPolynomial.pderiv_X_of_ne
#check MvPolynomial.pderiv_pow



end Problem
