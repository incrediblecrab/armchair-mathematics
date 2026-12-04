```lean
theorem graphCubic_twoPoint (x y z u v w : ℝ) :
    x*y*z * (u*v + u*w + v*w) - u*v*w * (x*y + x*z + y*z) =
      (x-u)*(v*w)*(y*z) + (y-v)*(u*w)*(x*z) + (z-w)*(u*v)*(x*y) := by
  ring

theorem graphCubic_supportSquares (x y z u v w : ℝ) :
    (u*v + u*w + v*w) * (u*(y*z)^2 + v*(x*z)^2 + w*(x*y)^2) -
      u*v*w*(x*y + x*z + y*z)^2 =
      w*(u*(y*z)-v*(x*z))^2 + v*(u*(y*z)-w*(x*y))^2 +
        u*(v*(x*z)-w*(x*y))^2 := by
  ring

#check Matrix.exists_mulVec_eq_zero_iff
#check Matrix.mulVec_injective_iff_isUnit
#check Matrix.PosSemidef
#check Matrix.posSemidef_iff_eq_transpose_mul_self
#check Matrix.posSemidef_iff_eq_conjTranspose_mul_self
#check Matrix.PosSemidef.dotProduct_mulVec_nonneg
#check IsLocalization.exist_integer_multiples
#check IsLocalization.surj
#check MvPolynomial.pderiv
#check Derivation.leibniz
#check MvPolynomial.pderiv_X
#check MvPolynomial.pderiv_C
#check MvPolynomial.funext
#check Polynomial.eval₂_at_apply
```
