```lean
#check finite_of_finite_type_of_isJacobsonRing
#check Algebra.IsIntegral.isField
#check isField_of_isIntegral_of_isField
#check RingHom.injective_int_iff_charZero
#check RingHom.ker_eq_bot
#check Algebra.isIntegral_of_finite
#check Algebra.IsIntegral.isUnit_iff
#check Int.not_isField
#check Module.Finite.of_restrictScalars_finite
#check Module.Finite.of_surjective
#check Module.Finite.of_equiv
#check ZMod.intCast_surjective
#check ZMod.ringHom_surjective
#find ∀ {R S : Type} [CommRing R] [Field S] [Algebra R S] [Algebra.IsIntegral R S],
  Function.Injective (algebraMap R S) → IsField R
#find ∀ {R S : Type} [CommRing R] [CommRing S] [Algebra R S] [Algebra.IsIntegral R S],
  Function.Injective (algebraMap R S) → IsField S → IsField R
#find ∀ {R S : Type} [CommRing R] [CommRing S] [Algebra R S] [Algebra.IsIntegral R S]
  {x : R}, Function.Injective (algebraMap R S) → IsUnit (algebraMap R S x) → IsUnit x
#find ¬ IsField ℤ
#find ∀ {R S M : Type} [CommRing R] [CommRing S] [AddCommGroup M] [Algebra R S]
  [Module S M] [Module R M] [IsScalarTower R S M] [Module.Finite R M], Module.Finite S M
#check Algebra.FiniteType.adjoin_of_finite
#check Subalgebra.fg_adjoin_finset
#check Subalgebra.fg_iff_finiteType
#check MvPolynomial.map_injective
#check MvPolynomial.mem_range_map_iff_coeffs_subset
#check MvPolynomial.mem_range_map_iff_coeff
#check MvPolynomial.coeffs
#check MvPolynomial.map_aeval
#check MvPolynomial.aeval_map
#check MvPolynomial.aeval_bind₁
#check MvPolynomial.map_bind₁
#check MvPolynomial.eval₂Hom_congr
#check MvPolynomial.eval₂Hom_map
#check MvPolynomial.map_eval₂Hom
#check MvPolynomial.bind₁
#check MvPolynomial.eval₂_eq
#check MvPolynomial.as_sum
#check IsPrimitiveRoot.ne_one
#check Complex.isPrimitiveRoot_exp
#check Complex.exists_primitiveRoot

example (K : Type) [Field K] [Algebra.FiniteType ℤ K] [CharZero K] : False := by
  letI : Module.Finite ℤ K := finite_of_finite_type_of_isJacobsonRing ℤ K
  have hinj : Function.Injective (algebraMap ℤ K) := Int.cast_injective
  have h : IsField ℤ := by exact?
  exact?

example (K : Type) [Field K] [Module.Finite ℤ K] (p : ℕ) [Fact (Nat.Prime p)] [CharP K p] :
    Finite K := by
  letI := ZMod.algebra K p
  haveI : Module.Finite (ZMod p) K := by exact?
  exact Module.finite_of_finite (ZMod p)
```
