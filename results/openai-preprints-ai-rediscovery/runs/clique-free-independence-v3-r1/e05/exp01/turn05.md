```lean
namespace IncScreen

theorem pair_budget {ι β : Type*} [DecidableEq β]
    (A : Finset ι) (B : Finset β) (N : ι → Finset β)
    (hsub : ∀ i ∈ A, N i ⊆ B)
    (hrect : ∀ i ∈ A, ∀ j ∈ A, i ≠ j →
      ∀ x ∈ N i, ∀ y ∈ N i, x ≠ y → x ∈ N j → y ∉ N j) :
    ∑ i ∈ A, (N i).card.choose 2 ≤ B.card.choose 2 := by
  classical
  let F := fun i => (N i).powersetCard 2
  have hd : (A : Set ι).PairwiseDisjoint F := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro S hSi hSj
    obtain ⟨hSi', hc⟩ := Finset.mem_powersetCard.mp hSi
    obtain ⟨hSj', _⟩ := Finset.mem_powersetCard.mp hSj
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (show 1 < S.card by omega)
    exact hrect i hi j hj hij x (hSi' hx) y (hSi' hy) hxy (hSj' hx) (hSj' hy)
  have hu : A.biUnion F ⊆ B.powersetCard 2 := by
    intro S hS
    obtain ⟨i,hi,hSi⟩ := Finset.mem_biUnion.mp hS
    obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hSi
    exact Finset.mem_powersetCard.mpr ⟨fun x hx => hsub i hi (hs hx), hc⟩
  have := Finset.card_le_card hu
  rwa [Finset.card_biUnion hd, Finset.card_powersetCard] at this
    <;> simpa only [F, Finset.card_powersetCard] using this

#check Nat.choose_two_right
#check Nat.choose_two_right_mul_two
#check Nat.choose_succ_succ
#check Finset.card_biUnion
#check Finset.sum_mul_sq_le_sq_mul_sq
#check Finset.sq_sum_le_card_mul_sum_sq

end IncScreen
```
