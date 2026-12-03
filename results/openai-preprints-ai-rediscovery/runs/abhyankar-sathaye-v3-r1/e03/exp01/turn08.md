```lean
open MvPolynomial

#check MvPolynomial.isTranscendenceBasis_X
#check MvPolynomial.algebraicIndependent_X
#check IsTranscendenceBasis.trdeg_eq
#check IsTranscendenceBasis.mk_eq_trdeg
#check IsTranscendenceBasis.cardinalMk_eq_trdeg
#check Cardinal.natCast_inj
#check AlgEquiv.ofBijective
#check Ideal.Quotient.mk_surjective
#check Ideal.Quotient.mk_injective
#check Ideal.Quotient.mkₐ
#check Ideal.Quotient.nontrivial
#check Ideal.IsPrime.ne_top
#check Ideal.span_singleton_eq_top

example (m : ℕ) :
    IsTranscendenceBasis ℂ (X : Fin m → MvPolynomial (Fin m) ℂ) := by
  exact?

example (m : ℕ) (h : IsTranscendenceBasis ℂ (X : Fin m → MvPolynomial (Fin m) ℂ)) :
    Cardinal.mk (Fin m) = Algebra.trdeg ℂ (MvPolynomial (Fin m) ℂ) := by
  exact?
```
