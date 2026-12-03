```lean
#check IsJacobsonRing
#check Ideal.exists_maximal
#check Ideal.exists_le_maximal
#check Ideal.Quotient.field
#check Ideal.comap_isMaximal_of_isIntegral_of_isMaximal
#check Algebra.FiniteType
#check Algebra.FiniteType.trans
#check Algebra.FiniteType.of_surjective
#check Algebra.FiniteType.of_finite
#check Algebra.FiniteType.out
#check Algebra.IsIntegral
#check Algebra.IsIntegral.finite
#check Module.Finite.of_finite_type
#check Module.finite_of_finite
#check Module.Finite.finite
#check Int.ideal_span_isMaximal_of_prime
#check Ideal.quotientEquivAlgOfEq
#check CharP.exists
#check CharP.char_is_prime_or_zero
#check ZMod.algebra
#check ZMod.fintype
#find ∀ {R K : Type} [CommRing R] [Field K] [Algebra R K] [IsJacobsonRing R]
  [Algebra.FiniteType R K], Algebra.IsIntegral R K
#find ∀ {R K : Type} [CommRing R] [Field K] [Algebra R K]
  [IsJacobsonRing R] [Algebra.FiniteType R K], Module.Finite R K
#find ∀ {K : Type} [Field K] [Algebra.FiniteType ℤ K], Finite K
#find ∀ {K : Type} [Field K] [Module.Finite ℤ K], Finite K
#find ∀ {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
  [Finite R] [Module.Finite R M], Finite M

example (K : Type) [Field K] [Algebra.FiniteType ℤ K] : Algebra.IsIntegral ℤ K := by
  exact?
```
