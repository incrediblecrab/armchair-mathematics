```lean
namespace AffineFlow

def transported {A R : Type} [CommRing A] [Algebra ℂ A] [CommRing R] [Algebra ℂ R]
    (e : Polynomial A ≃ₐ[ℂ] R) (u : R) : R :=
  e (Polynomial.derivative (e.symm u))

theorem descend_other_slice {A B R : Type}
    [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B] [CommRing R] [Algebra ℂ R]
    [IsAddTorsionFree A]
    (e : Polynomial A ≃ₐ[ℂ] R) (E : R ≃ₐ[ℂ] Polynomial B) (u : R)
    (hu : transported e u = 1) (hE : E u = Polynomial.X) :
    Nonempty (A ≃ₐ[ℂ] B) := by
  let p := e.symm u - Polynomial.X
  have hd : Polynomial.derivative (e.symm u) = 1 := by
    apply e.injective
    simpa [transported] using hu
  have hp : Polynomial.derivative p = 0 := by
    simp [p, Polynomial.derivative_sub, hd]
  let a := p.coeff 0
  have hc : e.symm u - Polynomial.X = Polynomial.C a :=
    Polynomial.eq_C_of_derivative_eq_zero hp
  have hs : Polynomial.X + Polynomial.C a = e.symm u := by linear_combination -hc
  let T := (Polynomial.algEquivAevalXAddC a).restrictScalars ℂ
  apply qc_descend ((T.trans e).trans E)
  change E (e (Polynomial.algEquivAevalXAddC a Polynomial.X)) = Polynomial.X
  rw [Polynomial.algEquivAevalXAddC_apply, Polynomial.aeval_X, hs, e.apply_symm_apply, hE]

end AffineFlow

#check Submodule.smithNormalForm
#check Submodule.exists_smithNormalForm
#check Module.Basis.smithNormalForm
#check Module.Basis.smithNormalFormCoeffs
#check Module.Free.chooseBasis
#check Module.finBasis
#check Module.finrank_prod
#check MvPolynomial.finSuccEquiv
#check MvPolynomial.commAlgEquiv
#check MvPolynomial.mapAlgEquiv
#check SymmetricAlgebra.equivMvPolynomial
#check SymmetricAlgebra.congr
#check Matrix.rank
#check Matrix.rank_eq_finrank_range_toLin
#check Polynomial.eq_C_of_derivative_eq_zero
```


