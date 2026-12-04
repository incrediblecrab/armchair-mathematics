```lean
def probePrimitive (T : Type) : Submonoid (MvPolynomial T ℤ) where
  carrier := {p | ∀ (K : Type) [Field K], MvPolynomial.map (Int.castRingHom K) p ≠ 0}
  one_mem' := by intro K _; simp
  mul_mem' := by
    intro f g hf hg K inst
    rw [map_mul]
    exact mul_ne_zero (hf K) (hg K)

theorem probe_certificate_iff {B A : Type} [CommRing B] [CommRing A]
    (j : B →+* A) (S : Submonoid B) (I : Ideal A) :
    (∃ b ∈ S, j b ∈ I) ↔
      ¬ ∃ (K : Type) (_ : Field K) (φ : A →+* K),
          I ≤ RingHom.ker φ ∧ ∀ b ∈ S, φ (j b) ≠ 0 := by
  classical
  constructor
  · rintro ⟨b, hb, hi⟩ ⟨K, inst, φ, hI, hφ⟩
    exact hφ b hb (hI hi)
  · intro hn
    by_contra h
    let U : Submonoid A := S.map j.toMonoidHom
    have hIU : Disjoint (I : Set A) (U : Set A) := by
      apply Set.disjoint_left.mpr
      intro x hx hU
      obtain ⟨b, hb, rfl⟩ := hU
      exact h ⟨b, hb, hx⟩
    obtain ⟨q, hq, hIq, hqU⟩ := Ideal.exists_le_prime_disjoint I U hIU
    letI : q.IsPrime := hq
    let K := FractionRing (A ⧸ q)
    let ι := algebraMap (A ⧸ q) K
    let φ := ι.comp (Ideal.Quotient.mk q)
    apply hn
    refine ⟨K, inferInstance, φ, ?_, ?_⟩
    · intro x hx
      change ι (Ideal.Quotient.mk q x) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hIq hx), map_zero]
    · intro b hb he
      have hz : Ideal.Quotient.mk q (j b) = 0 := by
        apply IsFractionRing.injective (A ⧸ q) K
        simpa [φ, ι] using he
      exact Set.disjoint_left.mp hqU (Ideal.Quotient.eq_zero_iff_mem.mp hz)
        (show j b ∈ U from ⟨b, hb, rfl⟩)

#check CharP.cast_eq_zero_iff
#check Int.cast_zmod_eq_zero_iff_dvd
#check MvPolynomial.coeff_map
#check MvPolynomial.as_sum
#check Int.gcd
#check Subfield.primeSubfield
#check IntermediateField.adjoin
#check algebraicIndependent_iff
#check AlgebraicIndependent.aeval_injective
#check IsTranscendenceBasis.cardinalMk_eq_trdeg
#check Algebra.trdeg_le_cardinalMk
#check IsLocalization.integerNormalization
```
