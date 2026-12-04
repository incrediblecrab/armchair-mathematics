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

#find ringKrullDim (Polynomial _) = _
#find ringKrullDim (MvPolynomial _ _) = _
#find ringKrullDim (Polynomial _) ≤ _
#find ringKrullDim _ + 1 ≤ ringKrullDim (Polynomial _)
#find Algebra.trdeg _ (MvPolynomial _ _) = _
#find Algebra.trdeg _ (Polynomial _) = _
#find Algebra.trdeg _ _ ≤ Algebra.trdeg _ _
#find Algebra.trdeg _ _ < Algebra.trdeg _ _
#find Ring.DimensionLEOne _
#find Algebra.IsIntegral _ _
#check MvPolynomial.finSuccEquiv
#check MvPolynomial.finOneEquiv
#check MvPolynomial.eq_C_of_totalDegree_zero
#check MvPolynomial.totalDegree_eq_zero_iff_eq_C
#check IsAlgClosed.mem_range_of_isIntegral
#check IsAlgClosed.exists_algebraMap_eq_of_isIntegral
#check Polynomial.aeval_range
#check Algebra.adjoin_singleton_eq_range_aeval
#check transcendental_iff_injective
#check transcendental_iff_injective_aeval
#check AlgebraicIndependent.option_iff_transcendental
#check AlgebraicIndependent.finSucc_iff
#check Ideal.span_singleton_prime
#check Ideal.Quotient.eq_zero_iff_mem
#check Polynomial.isUnit_iff
#check RingEquiv.ringKrullDim
#check ringKrullDim_eq_of_ringEquiv
end FilteredDivision
```
