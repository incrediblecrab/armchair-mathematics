```lean
-- If a two-target affine form hits on >1/2 of its inputs, unequal
-- absolute increments are excluded by scPairHits. Eight equal nonzero
-- increments are excluded too: the two largest levels have size 126/256.
theorem scEightEqualHits {α : Type*} [Fintype α] [DecidableEq α]
    (hn : Fintype.card α = 8) (t c : ℝ) (hc : c ≠ 0)
    (targets : Finset ℝ) (ht : targets.card ≤ 2) :
    (Finset.univ.filter (fun s : Finset α => t + c * (s.card : ℝ) ∈ targets)).card ≤ 126 := by
  classical
  let W := (Finset.range 9).filter (fun k : ℕ => t + c * (k : ℝ) ∈ targets)
  let F := fun k : ℕ => t + c * (k : ℝ)
  have hi : Function.Injective F := by
    intro x y he
    have h : c * (x : ℝ) = c * (y : ℝ) := add_left_cancel he
    exact_mod_cast (mul_left_cancel₀ hc h)
  have hw : W.card ≤ 2 := calc
    W.card = (W.image F).card := (Finset.card_image_of_injective W hi).symm
    _ ≤ targets.card := by
      apply Finset.card_le_card
      intro z hz
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hz
      exact (Finset.mem_filter.mp hk).2
    _ ≤ 2 := ht
  have hsub : (Finset.univ.filter (fun s : Finset α =>
      t + c * (s.card : ℝ) ∈ targets)) ⊆
      W.biUnion (fun k => (Finset.univ : Finset α).powersetCard k) := by
    intro s hs
    have h8 : s.card ≤ 8 := hn ▸ Finset.card_le_univ s
    apply Finset.mem_biUnion.mpr
    refine ⟨s.card, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      (Finset.mem_filter.mp hs).2⟩, ?_⟩
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩
  have hlevel (k : ℕ) (hk : k ∈ W) :
      Nat.choose 8 k ≤ 56 + (if k = 4 then 14 else 0) := by
    have hk' := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
    interval_cases k <;> decide
  calc
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ k ∈ W, ((Finset.univ : Finset α).powersetCard k).card :=
      Finset.card_biUnion_le
    _ = ∑ k ∈ W, Nat.choose 8 k := by simp [hn]
    _ ≤ ∑ k ∈ W, (56 + (if k = 4 then 14 else 0)) := Finset.sum_le_sum hlevel
    _ ≤ 126 := by
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.sum_ite_eq']
      split_ifs <;> omega
```
