```lean
namespace FilteredDivision

theorem adjoin_of_filtered_representatives
    {A : Type} [CommRing A] [Algebra ℂ A]
    (B : Subalgebra ℂ A) (f : A) (d : A → ℕ)
    (hf : 0 < d f)
    (hmul : ∀ q : A, q ≠ 0 → d (f * q) = d f + d q)
    (hsub : ∀ a b : A, d (a - b) ≤ max (d a) (d b))
    (hrep : ∀ a : A, ∃ b ∈ B, d b ≤ d a ∧ f ∣ a - b) :
    B ⊔ Algebra.adjoin ℂ {f} = ⊤ := by
  let S := B ⊔ Algebra.adjoin ℂ {f}
  have hfS : f ∈ S := (show Algebra.adjoin ℂ {f} ≤ S from le_sup_right)
    (Algebra.subset_adjoin (Set.mem_singleton f))
  have aux (k : ℕ) : ∀ a : A, d a = k → a ∈ S := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro a ha
      obtain ⟨b, hb, hba, q, he⟩ := hrep a
      have hbS : b ∈ S := (show B ≤ S from le_sup_left) hb
      by_cases hq : q = 0
      · subst q
        have hab : a = b := sub_eq_zero.mp (by simpa using he)
        exact hab ▸ hbS
      have hle := hsub a b
      rw [he, hmul q hq, max_eq_left hba] at hle
      have hqS := ih (d q) (by omega) q rfl
      rw [show a = b + f * q by linear_combination he]
      exact S.add_mem hbS (S.mul_mem hfS hqS)
  exact top_unique fun a _ => aux (d a) a rfl

theorem finite_field_extension {K : Type} [Field K] [Algebra ℂ K]
    [Algebra.FiniteType ℂ K] : Module.Finite ℂ K := by
  exact?

theorem residue_representatives {A : Type} [CommRing A] [Algebra ℂ A]
    [Algebra.FiniteType ℂ A] (f : A) (hm : (Ideal.span {f}).IsMaximal) :
    ∀ a : A, ∃ c : ℂ, f ∣ a - algebraMap ℂ A c := by
  let I : Ideal A := Ideal.span {f}
  letI : I.IsMaximal := hm
  letI := Ideal.Quotient.field I
  letI : Algebra.FiniteType ℂ (A ⧸ I) := by infer_instance
  letI := finite_field_extension (K := A ⧸ I)
  have hs := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := ℂ) (K := A ⧸ I)).2
  intro a
  obtain ⟨c, hc⟩ := hs (Ideal.Quotient.mk I a)
  refine ⟨c, Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp ?_)⟩
  rw [map_sub, sub_eq_zero]
  exact hc.symm

theorem nonscalar {A : Type} [CommRing A] [Algebra ℂ A] {f : A}
    (hf : f ≠ 0) (hu : ¬ IsUnit f) (c : ℂ) : algebraMap ℂ A c ≠ f := by
  rintro rfl
  by_cases hc : c = 0
  · simp [hc] at hf
  · exact hu ((isUnit_iff_ne_zero.mpr hc).map (algebraMap ℂ A))

theorem filtered_surjective {A : Type} [CommRing A] [Algebra ℂ A]
    {ι : Type} (F : A →ₐ[ℂ] MvPolynomial ι ℂ) (hF : Function.Injective F)
    (f : A) (hf : f ≠ 0) (hu : ¬ IsUnit f)
    (hrep : ∀ a : A, ∃ c : ℂ, f ∣ a - algebraMap ℂ A c) :
    Function.Surjective (Polynomial.aeval f) := by
  let d := fun a : A => (F a).totalDegree
  have hn {a : A} (h : a ≠ 0) : F a ≠ 0 := fun he => h (hF (he.trans F.map_zero.symm))
  have hpos : 0 < d f := by
    by_contra! h
    have he := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h)
    exact nonscalar hf hu _ (hF ((F.commutes _).trans he.symm))
  have hg := adjoin_of_filtered_representatives (⊥ : Subalgebra ℂ A) f d hpos
    (by intro q hq; simpa [d, map_mul] using
          MvPolynomial.totalDegree_mul_of_isDomain (hn hf) (hn hq))
    (by intro a b; simpa [d] using MvPolynomial.totalDegree_sub (F a) (F b))
    (by
      intro a
      obtain ⟨c, hc⟩ := hrep a
      exact ⟨algebraMap ℂ A c, (⊥ : Subalgebra ℂ A).algebraMap_mem c,
        by simp [d, F.commutes, MvPolynomial.algebraMap_eq], hc⟩)
  rw [bot_sup_eq, Algebra.adjoin_singleton_eq_range_aeval] at hg
  exact fun a => (show a ∈ (Polynomial.aeval f).range from hg.symm ▸ Subalgebra.mem_top)

example {A : Type} [CommRing A] [IsDomain A] [Algebra ℂ A] {f : A}
    (hf : f ≠ 0) (hu : ¬ IsUnit f) : Transcendental ℂ f := by
  intro ha
  apply hu
  exact?

theorem dim_one {A : Type} [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
    (e : Polynomial A ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ) : ringKrullDim A = 1 := by
  letI := Algebra.FiniteType.isNoetherianRing ℂ A
  have h := e.toRingEquiv.ringKrullDim
  rw [Polynomial.ringKrullDim_of_isNoetherianRing,
      MvPolynomial.ringKrullDim_of_isNoetherianRing] at h
  have he : ringKrullDim A + 1 = 2 := by simpa using h
  cases hd : ringKrullDim A with
  | bot => simp [hd] at he
  | coe x =>
    cases x using ENat.recTopCoe with
    | top => simp [hd] at he
    | coe n =>
      rw [hd] at he
      norm_cast at he ⊢
      omega

#check MvPolynomial.uniqueAlgEquiv
#check Polynomial.prime_C_iff
#check Polynomial.prime_C_iff_of_isDomain
#check MulEquiv.prime_iff
#check MulEquiv.isUnit_map
#check Polynomial.isUnit_C
#check Polynomial.natDegree_le_of_dvd
#check Function.Injective.isDomain
#check Ring.KrullDimLE
#check Ring.krullDimLE_iff
#check ringKrullDim_le_iff
#check ringKrullDim_eq_zero_of_isField
#check IsField.toField
#check not_isField_iff_exists_prime
#check not_isField_iff_exists_nonunit
#check Field.finite_of_finite_type
#find Ring.DimensionLEOne _ ↔ _
#find Ring.KrullDimLE 1 _ ↔ _
#find _ ↔ Ring.DimensionLEOne _
#find ringKrullDim _ < ringKrullDim _
#find ringKrullDim (_ ⧸ _) < _
#find IsField _ ↔ _
end FilteredDivision
```
