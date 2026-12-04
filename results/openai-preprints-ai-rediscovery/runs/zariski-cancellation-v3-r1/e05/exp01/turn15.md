```lean
namespace SliceResidue

#synth IsJacobsonRing ℤ
#find ¬ IsField ℤ
#find Module.Finite _ _ → Module.Finite _ _
#check Module.Finite.of_restrictScalars_finite
#check ringChar.charP
#check CharP.charP_to_charZero
#check Ideal.under
#check Algebra.FiniteType.of_subalgebra
#check Subalgebra.fg_iff_finiteType
#check Ideal.Quotient.mkₐ
#check Ideal.Quotient.mkₐ_surjective
#find CharZero _ ↔ ringChar _ = 0

theorem finite_field_of_finite_type_int (K : Type) [Field K] [Algebra.FiniteType ℤ K] :
    Finite K := by
  letI : Module.Finite ℤ K := finite_of_finite_type_of_isJacobsonRing ℤ K
  have hn : ringChar K ≠ 0 := by
    intro hz
    haveI : CharP K 0 := hz ▸ ringChar.charP K
    haveI : CharZero K := by exact?
    have hm : (Ideal.under ℤ (⊥ : Ideal K)).IsMaximal :=
      Ideal.IsMaximal.under ℤ ⊥
    have he : Ideal.under ℤ (⊥ : Ideal K) = ⊥ := by
      ext z
      change ((z : K) = 0) ↔ z = 0
      exact Int.cast_eq_zero
    rw [he] at hm
    have hf := Ring.isField_iff_maximal_bot.mpr hm
    have hnf : ¬ IsField ℤ := by exact?
    exact hnf hf
  letI : NeZero (ringChar K) := ⟨hn⟩
  letI : Algebra (ZMod (ringChar K)) K := ZMod.algebra K _
  letI : Module.Finite (ZMod (ringChar K)) K := by
    exact Module.Finite.of_restrictScalars_finite ℤ _ _
  exact Module.finite_of_finite (ZMod (ringChar K))

theorem exists_finite_reduction (B : Type) [CommRing B] [Nontrivial B]
    [Algebra.FiniteType ℤ B] :
    ∃ (K : Type) (_ : Field K) (_ : Finite K), Nonempty (B →+* K) := by
  obtain ⟨I, hI⟩ := Ideal.exists_maximal B
  letI := hI
  letI := Ideal.Quotient.field I
  letI : Algebra.FiniteType ℤ (B ⧸ I) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℤ I) Ideal.Quotient.mk_surjective
  exact ⟨B ⧸ I, inferInstance, finite_field_of_finite_type_int _, ⟨Ideal.Quotient.mk I⟩⟩

end SliceResidue
```
