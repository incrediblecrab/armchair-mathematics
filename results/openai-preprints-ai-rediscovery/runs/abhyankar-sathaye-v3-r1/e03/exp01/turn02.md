```lean
open MvPolynomial

example {σ : Type*} (p q : MvPolynomial σ ℂ) (hp : p ≠ 0) (hq : q ≠ 0) :
    (p * q).totalDegree = p.totalDegree + q.totalDegree := by
  exact?

example {σ : Type*} (p : MvPolynomial σ ℂ) (hp : p.totalDegree = 0) :
    C (p.coeff 0) = p := by
  exact?

#check MvPolynomial.eq_C_of_totalDegree_zero
#check MvPolynomial.totalDegree_eq_zero_iff_eq_C
#check MvPolynomial.totalDegree_mul_of_isDomain
#check MvPolynomial.totalDegree_mul_of_ne_zero
#check RingEquiv.isDomain
#check Function.Injective.isDomain
#check Ideal.Quotient.mkₐ_apply
#check Ideal.Quotient.algebraMap_eq
#check MvPolynomial.C_injective
#check MvPolynomial.C_eq_zero
#check IsUnit.map
#check AlgHom.commutes
```
