```lean
namespace Sixfold

section
variable {S : Type} [CommRing S]

theorem cd_identity (x z a b r t : S) (hr : r^2 = x*b - z^2*a) :
    (1+r*t)*(1-r*t) = 1 + a*(z^2*t^2) + b*(-x*t^2) := by
  linear_combination -t^2 * hr

theorem cylinder_forward (a b c d p q u v w : S)
    (h : c*d = 1 + a*p + b*q) :
    let t := a*u+b*v
    let U := c*u+b*w
    let V := c*v-a*w
    let W := p*v-q*u-d*w
    a*U+b*V = c*t ∧ d*U-p*t+b*W = u ∧
      d*V-q*t-a*W = v ∧ p*V-q*U-c*W = w := by
  dsimp only
  refine ⟨by ring, ?_, ?_, ?_⟩
  · linear_combination u * h
  · linear_combination v * h
  · linear_combination w * h

theorem cylinder_backward (a b c d p q t U V W : S)
    (h : c*d = 1 + a*p + b*q) (hF : a*U+b*V = c*t) :
    let u := d*U-p*t+b*W
    let v := d*V-q*t-a*W
    let w := p*V-q*U-c*W
    a*u+b*v = t ∧ c*u+b*w = U ∧ c*v-a*w = V ∧
      p*v-q*u-d*w = W := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination d * hF + t * h
  · linear_combination U * h + p * hF
  · linear_combination V * h + q * hF
  · linear_combination W * h

end

#check Ideal.Quotient.liftₐ
#check Ideal.Quotient.mkₐ
#check Ideal.Quotient.algHom_ext
#check Ideal.Quotient.eq_zero_iff_mem
#check Ideal.span_le
#check AlgHom.comp_algebraMap
#check Polynomial.eval₂AlgHom
#check Polynomial.algHom_ext'
#check MvPolynomial.sumAlgEquiv
#check MvPolynomial.finSuccEquiv
#check MvPolynomial.renameEquiv
#check MvPolynomial.aeval_X
#check Algebra.FiniteType.of_surjective

end Sixfold
```
