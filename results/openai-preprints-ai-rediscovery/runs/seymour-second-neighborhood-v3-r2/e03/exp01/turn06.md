```lean
namespace BallFiveIndex

theorem enumerate {V : Type} [DecidableEq V] (v : V) (A B : Finset V)
    (hA : A.card = 5) (hd : Disjoint A B) :
    ∃ f : ℕ → V,
      (∀ i < 5, f i ∈ A) ∧ (∀ j < B.card, f (5+j) ∈ B) ∧
      (Finset.range (5+B.card)).image f = A ∪ B ∧
      Set.InjOn f (↑(Finset.range (5+B.card)) : Set ℕ) := by
  classical
  let a : Fin 5 ≃ ↥A := (Finset.equivFinOfCardEq hA).symm
  let b : Fin B.card ≃ ↥B := (Finset.equivFinOfCardEq rfl).symm
  let f (i : ℕ) : V :=
    if hi : i < 5 then (a ⟨i, hi⟩).val
    else if hj : i-5 < B.card then (b ⟨i-5, hj⟩).val else v
  have fa (i : Fin 5) : f i.val = (a i).val := by simp [f, i.isLt]
  have fb (j : Fin B.card) : f (5+j.val) = (b j).val := by simp [f, j.isLt]
  have ha (i : ℕ) (hi : i < 5) : f i ∈ A := by
    rw [fa (⟨i, hi⟩ : Fin 5)]
    exact (a _).property
  have hb (j : ℕ) (hj : j < B.card) : f (5+j) ∈ B := by
    rw [fb (⟨j, hj⟩ : Fin B.card)]
    exact (b _).property
  have eqim : (Finset.range (5+B.card)).image f = A ∪ B := by
    ext z
    constructor
    · intro hz
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
      have hi' := Finset.mem_range.mp hi
      by_cases h : i < 5
      · exact Finset.mem_union.mpr (.inl (ha i h))
      · have hj : i-5 < B.card := by omega
        have he : 5+(i-5) = i := by omega
        exact Finset.mem_union.mpr (.inr (he ▸ hb (i-5) hj))
    · intro hz
      rcases Finset.mem_union.mp hz with h | h
      · let i := a.symm (⟨z, h⟩ : ↥A)
        apply Finset.mem_image.mpr
        exact ⟨i.val, Finset.mem_range.mpr (by have := i.isLt; omega),
          (fa i).trans (by simp [i])⟩
      · let j := b.symm (⟨z, h⟩ : ↥B)
        apply Finset.mem_image.mpr
        exact ⟨5+j.val, Finset.mem_range.mpr (by have := j.isLt; omega),
          (fb j).trans (by simp [j])⟩
  refine ⟨f, ha, hb, eqim, ?_⟩
  apply Finset.card_image_iff.mp
  rw [eqim, Finset.card_union_of_disjoint hd, hA, Finset.card_range]

end BallFiveIndex

#check BallFive.feasible
#check prefixBall_compression_bound
#check BitVec.ule_iff_toNat_le
#check BitVec.ult_iff_toNat_lt
#check BitVec.toNat_ofNatLT
#check Finset.card_image_of_injOn
#check Nat.forall_lt_succ
#check Nat.exists_lt_succ
```
