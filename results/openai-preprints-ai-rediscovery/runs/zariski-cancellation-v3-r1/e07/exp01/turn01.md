```lean
namespace SixLND
open MvPolynomial

-- Rank calculation in the coordinate order (T,V,h,x,y,z), after the
-- first three equations have killed the T,V,h components of a covector.
theorem rank_three {K : Type*} [Field K] [CharZero K]
    (x y z h dx dy dz : K) (hy : y ≠ 0) (hm : z^2 - y*h ≠ 0)
    (e₁ : x*dy + 2*y*dz = 0)
    (e₂ : 2*y*dx + z*dy = 0)
    (e₃ : 2*z*dx + h*dy = 0) :
    dx = 0 ∧ dy = 0 ∧ dz = 0 := by
  have E : (z^2 - y*h)*dy = 0 := by linear_combination z*e₂ - y*e₃
  have Y := (mul_eq_zero.mp E).resolve_left hm
  have X : (2*y)*dx = 0 := by simpa [Y] using e₂
  have Z : (2*y)*dz = 0 := by simpa [Y] using e₁
  exact ⟨(mul_eq_zero.mp X).resolve_left (mul_ne_zero (by norm_num) hy), Y,
    (mul_eq_zero.mp Z).resolve_left (mul_ne_zero (by norm_num) hy)⟩

theorem point_minor :
    Matrix.det (!![(0:ℂ),2,2; 2,1,0; 2,0,0] : Matrix (Fin 3) (Fin 3) ℂ) = -4 := by
  norm_num [Matrix.det_fin_three]

#check MvPolynomial.coeff_pderiv
#check MvPolynomial.pderiv_monomial
#check MvPolynomial.coeff_C
#check Derivation.mk'
#check Derivation.IsLocallyNilpotent
#check MvPolynomial.mkDerivation
#check Derivation.iterate_leibniz

end SixLND
```
