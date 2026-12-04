```lean
namespace SliceResidue

open MvPolynomial

private theorem int_kernel_maximal {K : Type} [Field K] (n : ℕ)
    (f : MvPolynomial (Fin n) ℤ →+* K) (hm : (RingHom.ker f).IsMaximal) :
    (RingHom.ker (Int.castRingHom K)).IsMaximal := by
  induction n with
  | zero =>
    let e := MvPolynomial.isEmptyAlgEquiv ℤ (Fin 0)
    have h := Ideal.comap_isMaximal_of_equiv e.symm.toRingEquiv (p := RingHom.ker f)
      (hp := hm)
    have he : Ideal.comap e.symm.toRingEquiv (RingHom.ker f) =
        RingHom.ker (Int.castRingHom K) := by
      ext z
      change f (e.symm z) = 0 ↔ (z : K) = 0
      rw [show e.symm z = (z : MvPolynomial (Fin 0) ℤ) by
        simpa using map_intCast e.symm z, map_intCast]
    rwa [he] at h
  | succ n ih =>
    let e := MvPolynomial.finSuccEquiv ℤ n
    let P := Ideal.comap e.symm.toRingEquiv (RingHom.ker f)
    letI : P.IsMaximal :=
      Ideal.comap_isMaximal_of_equiv e.symm.toRingEquiv (hp := hm)
    let g := (f.comp e.symm.toRingEquiv.toRingHom).comp Polynomial.C
    apply ih g
    exact Polynomial.isMaximal_comap_C_of_isJacobsonRing P

#check MvPolynomial.isEmptyAlgEquiv
#check MvPolynomial.finSuccEquiv
#check Ideal.bot_not_isMaximal
#check Ideal.bot_isMaximal
#check RingHom.ker_eq_bot
#check CharP.castEquiv
#check ZMod.algebra
#check Algebra.FiniteType.of_restrictScalars_finiteType
#check Algebra.FiniteType.of_restrictScalars
#check Algebra.FiniteType.of_surjective
#check Algebra.FiniteType.iff_quotient_mvPolynomial''
#check Ideal.isMaximal_ker
#check RingHom.ker_isMaximal_of_surjective
#check Ideal.Quotient.mk_surjective
#check Algebra.finiteType_of_finite
#check finiteDimensional_of_finiteType
#find Module.Finite _ _ ↔ Algebra.FiniteType _ _
#find Algebra.FiniteType _ _ → Module.Finite _ _
#find IsField _ ↔ (⊥ : Ideal _).IsMaximal
#find ∃ I : Ideal _, I.IsMaximal

example {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra.FiniteType k K] :
    Module.Finite k K := by exact?

end SliceResidue
```
