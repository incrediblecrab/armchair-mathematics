```lean
open MvPolynomial

def cyclicDiff {A : Type*} [CommRing A] [Algebra ℂ A] (s : A →ₐ[ℂ] A) : Ideal A :=
  Ideal.span (Set.range fun a => s a - a)

theorem cyclicDiff_presentation {A ι : Type*} [CommRing A] [Algebra ℂ A]
    (s : A →ₐ[ℂ] A) (q : MvPolynomial ι ℂ →ₐ[ℂ] A) (hq : Function.Surjective q) :
    cyclicDiff s = Ideal.span (Set.range fun i => s (q (X i)) - q (X i)) := by
  let J : Ideal A := Ideal.span (Set.range fun i => s (q (X i)) - q (X i))
  let p := Ideal.Quotient.mkₐ ℂ J
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨a, rfl⟩
    obtain ⟨f, rfl⟩ := hq a
    have h : (p.comp s).comp q = p.comp q := by
      apply MvPolynomial.algHom_ext
      intro i
      exact Ideal.Quotient.eq.mpr (Ideal.subset_span ⟨i, rfl⟩)
    exact Ideal.Quotient.eq.mp (DFunLike.congr_fun h f : p (s (q f)) = p (q f))
  · apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact Ideal.subset_span ⟨q (X i), rfl⟩

#check MvPolynomial.X_ne_C
#check MvPolynomial.totalDegree_X
#check MvPolynomial.irreducible_X
#check MvPolynomial.prime_X
#check Irreducible.associated_of_dvd
#check Irreducible.isUnit_or_isUnit
#check associated_iff_dvd_dvd
#check Ideal.mem_span_singleton
#check MvPolynomial.aeval_X
#check AlgEquiv.ofAlgHom
#check MvPolynomial.isUnit_iff_totalDegree_of_isReduced
```

