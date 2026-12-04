```lean
theorem probe_square_identity {A : Type*} [CommRing A] (c t₁ t₂ : A) :
    let g := fun t : A => (t + c)^2 - t^2 - t
    4 * (t₁ * g t₂ - t₂ * g t₁) - (2*c + 1) * (g t₁ - g t₂) = t₁ - t₂ := by
  dsimp
  ring

theorem probe_square_mem {A : Type*} [CommRing A] (I : Ideal A) (c t₁ t₂ : A)
    (h₁ : (t₁ + c)^2 - t₁^2 - t₁ ∈ I) (h₂ : (t₂ + c)^2 - t₂^2 - t₂ ∈ I) :
    t₁ - t₂ ∈ I := by
  rw [← probe_square_identity c t₁ t₂]
  exact I.sub_mem
    (I.mul_mem_left _ (I.sub_mem (I.mul_mem_left _ h₂) (I.mul_mem_left _ h₁)))
    (I.mul_mem_left _ (I.sub_mem h₁ h₂))

#check Ideal.exists_le_prime_disjoint
#check Ideal.exists_le_prime
#check Ideal.Quotient.mk
#check Ideal.Quotient.eq_zero_iff_mem
#check FractionRing
#check IsFractionRing.injective
#check AlgebraicIndependent
#check algebraicIndependent_iff_injective_aeval
#check IsTranscendenceBasis
#check Algebra.trdeg
#check MvPolynomial.map_eq_zero_iff
#check MvPolynomial.map_injective
```
