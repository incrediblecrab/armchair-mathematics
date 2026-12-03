```lean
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
      simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, Finset.sum_ite_eq']
      split_ifs <;> omega

-- At the sharp 3/2 threshold the budget for a missing selector has no slack.
-- In particular its derivative has exactly minimum global support, not just
-- small support. Locally the inactive pairs are singletons and the active
-- pairs have precisely four hits with no overlaps.
theorem scBudgetRigidity {Y : Type*} [Fintype Y] (S D : Y → ℤ)
    (hs : ∀ y, 2 ≤ S y) (hd : ∀ y, D y ≤ S y)
    (hgap : ∀ y, D y = 0 ∨ 4 ≤ D y)
    (hmin : 2 * (Fintype.card Y : ℤ) ≤ ∑ y, D y)
    (hmax : ∑ y, S y ≤ 3 * (Fintype.card Y : ℤ)) :
    (∑ y, D y) = 2 * (Fintype.card Y : ℤ) ∧
    ∀ y, (S y = 2 ∧ D y = 0) ∨ (S y = 4 ∧ D y = 4) := by
  classical
  let E := fun y => 2 * S y - 4 - D y
  have he (y : Y) : 0 ≤ E y := by
    dsimp [E]
    rcases hgap y with h | h <;> linarith [hs y, hd y]
  have hid : (∑ y, E y) = 2 * (∑ y, S y) -
      4 * (Fintype.card Y : ℤ) - ∑ y, D y := by
    simp [E, Finset.sum_sub_distrib, ← Finset.mul_sum, mul_comm 4]
  have hz : (∑ y, E y) = 0 :=
    le_antisymm (by linarith only [hid, hmin, hmax]) (Finset.sum_nonneg fun y _ => he y)
  constructor
  · linarith only [hid, hz, hmin, hmax]
  · intro y
    have hy := (Finset.sum_eq_zero_iff_of_nonneg (fun z _ => he z)).mp hz y (Finset.mem_univ y)
    change 2 * S y - 4 - D y = 0 at hy
    rcases hgap y with h | h
    · left; omega
    · right
      have := hd y
      omega
```
