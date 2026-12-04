```lean
noncomputable section
open Classical

theorem qf_shell_fiber {ι : Type*} (u v : Finset ι) (hd : Disjoint u v)
    (k j : ℕ) (hj : j ≤ k) :
    (((u ∪ v).powersetCard k).filter (fun t => (t ∩ u).card = j)).card =
      u.card.choose j * v.card.choose (k - j) := by
  have separate (x y : Finset ι) (hx : x ⊆ u) (hy : y ⊆ v) :
      (x ∪ y) ∩ u = x ∧ (x ∪ y) ∩ v = y := by
    constructor <;> ext i <;> simp only [Finset.mem_inter, Finset.mem_union]
    all_goals
      have h₁ : i ∈ x → i ∈ u := fun h => hx h
      have h₂ : i ∈ y → i ∈ v := fun h => hy h
      have h₃ : i ∈ u → i ∈ v → False := fun h => Finset.disjoint_left.mp hd h
      tauto
  have part (t : Finset ι) (ht : t ⊆ u ∪ v) : t ∩ u ∪ t ∩ v = t := by
    ext i
    have h : i ∈ t → i ∈ u ∨ i ∈ v := fun h => Finset.mem_union.mp (ht h)
    simp only [Finset.mem_inter, Finset.mem_union]
    tauto
  rw [← Finset.card_powersetCard j u, ← Finset.card_powersetCard (k - j) v,
    ← Finset.card_product]
  apply Finset.card_bij' (fun t _ => (t ∩ u, t ∩ v)) (fun p _ => p.1 ∪ p.2)
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at ht
    have hdis : Disjoint (t ∩ u) (t ∩ v) :=
      hd.mono Finset.inter_subset_right Finset.inter_subset_right
    have hcard := Finset.card_union_of_disjoint hdis
    rw [part t ht.1.1] at hcard
    simp only [Finset.mem_product, Finset.mem_powersetCard]
    exact ⟨⟨Finset.inter_subset_right, ht.2⟩,
      ⟨Finset.inter_subset_right, by omega⟩⟩
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_powersetCard] at hp
    have hdis := hd.mono hp.1.1 hp.2.1
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.union_subset_union hp.1.1 hp.2.1, ?_⟩, ?_⟩
    · rw [Finset.card_union_of_disjoint hdis, hp.1.2, hp.2.2]
      omega
    · rw [(separate _ _ hp.1.1 hp.2.1).1, hp.1.2]
  · intro t ht
    exact part t (Finset.mem_powersetCard.mp (Finset.mem_filter.mp ht).1).1
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_powersetCard] at hp
    exact Prod.ext (separate _ _ hp.1.1 hp.2.1).1 (separate _ _ hp.1.1 hp.2.1).2

theorem qf_shell_kernel {ι : Type*} (u v : Finset ι) (hd : Disjoint u v) (k : ℕ) :
    (∑ t ∈ (u ∪ v).powersetCard k, (-1 : ℤ) ^ (t ∩ u).card) =
      q13K (u.card + v.card) k u.card := by
  calc
    _ = ∑ t ∈ (u ∪ v).powersetCard k, ∑ j ∈ Finset.range (k + 1),
          if (t ∩ u).card = j then (-1 : ℤ)^j else 0 := by
      apply Finset.sum_congr rfl
      intro t ht
      have h₁ : (t ∩ u).card ≤ t.card := Finset.card_le_card Finset.inter_subset_left
      have h₂ := (Finset.mem_powersetCard.mp ht).2
      have h₃ : (t ∩ u).card ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
      simp [h₃]
    _ = ∑ j ∈ Finset.range (k + 1),
          (-1 : ℤ)^j * (u.card.choose j : ℤ) * (v.card.choose (k - j) : ℤ) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_range.mp hj
      rw [← Finset.sum_filter, Finset.sum_const, qf_shell_fiber u v hd k j (by omega)]
      push_cast
      simp [nsmul_eq_mul]
      <;> ring
    _ = _ := by
      unfold q13K
      rw [← List.sum_toFinset _ List.nodup_range]
      simp

end
```
