```lean
open MvPolynomial Polynomial

#check Matrix.det_map
#check RingHom.map_det
#check Matrix.map_mul
#check Matrix.mulVec_mulVec
#check Matrix.nonsing_inv_mul
#check Matrix.isUnit_iff_isUnit_det
#check Matrix.map_apply
#check Polynomial.evalRingHom
#check MvPolynomial.adjoin_range_X
#check AlgHom.range_eq_top
#check MvPolynomial.coeff_map
#check Polynomial.funext
#check Irreducible.isUnit_or_isUnit
#check MulEquiv.irreducible_iff
#check MvPolynomial.coeff_C

example {n : ℕ} (f : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ)
    (hf : Function.Surjective f) : Function.Injective f := by
  exact?
```
