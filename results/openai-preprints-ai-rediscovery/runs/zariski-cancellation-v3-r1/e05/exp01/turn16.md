```lean
namespace SliceResidue

#find IsJacobsonRing ℤ
#find IsJacobsonRing _
#check IsJacobsonRing.mk
#find IsJacobsonRing _ ↔ _
#find _ ↔ IsJacobsonRing _
#find Ideal.jacobson _ = ⊥
#find _ ∈ Ideal.jacobson _ ↔ _
#find _ → (Ideal.span {_}).IsMaximal
#find _ ≠ ⊥ → Ideal.IsPrime _ → Ideal.IsMaximal _
#check Ring.DimensionLEOne.maximalOfPrime
#check Int.isUnit_iff
#check Ideal.IsMaximal.jacobson_eq
#check Ideal.jacobson_bot
#check Ideal.jacobson_le
#check Ideal.mem_jacobson_bot
#check Nat.exists_infinite_primes
#check Ideal.mem_span_singleton

private theorem finite_field_aux (K : Type) [Field K] [IsJacobsonRing ℤ]
    [Algebra.FiniteType ℤ K] : Finite K := by
  letI : Module.Finite ℤ K := finite_of_finite_type_of_isJacobsonRing ℤ K
  have hn : ringChar K ≠ 0 := by
    intro hz
    haveI : CharP K 0 := hz ▸ ringChar.charP K
    haveI : CharZero K := CharP.charP_to_charZero
    have hm : (Ideal.under ℤ (⊥ : Ideal K)).IsMaximal :=
      Ideal.IsMaximal.under ℤ ⊥
    have he : Ideal.under ℤ (⊥ : Ideal K) = ⊥ := by
      ext z
      change ((z : K) = 0) ↔ z = 0
      exact Int.cast_eq_zero
    rw [he] at hm
    exact Int.not_isField (Ring.isField_iff_maximal_bot.mpr hm)
  letI : NeZero (ringChar K) := ⟨hn⟩
  letI : Algebra (ZMod (ringChar K)) K := ZMod.algebra K _
  letI : Module.Finite (ZMod (ringChar K)) K :=
    Module.Finite.of_restrictScalars_finite ℤ _ _
  exact Module.finite_of_finite (ZMod (ringChar K))

private theorem exists_reduction_aux (B : Type) [CommRing B] [Nontrivial B]
    [Algebra.FiniteType ℤ B] [IsJacobsonRing ℤ] :
    ∃ (K : Type) (_ : Field K) (_ : Finite K), Nonempty (B →+* K) := by
  obtain ⟨I, hI⟩ := Ideal.exists_maximal B
  letI := hI
  let K := B ⧸ I
  let fK : Field K := Ideal.Quotient.field I
  letI : Field K := fK
  have hft : Algebra.FiniteType ℤ K :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℤ I) (Ideal.Quotient.mkₐ_surjective ℤ I)
  have hfin : Finite K := @finite_field_aux K fK ‹IsJacobsonRing ℤ› hft
  exact ⟨K, fK, hfin, ⟨Ideal.Quotient.mk I⟩⟩

end SliceResidue
```
