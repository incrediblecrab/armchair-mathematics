```lean
theorem tripartite_gap_lt_direction_cap
    {V : Type} [Fintype V] [Nonempty V] {r : V → V → Prop}
    (hr : IsOriented r) (c : V → Fin 3)
    (proper : ∀ {x y}, r x y → c x ≠ c y)
    (k : ℕ) (hk : 0 < k)
    (cap : ∀ x, c x = 0 →
      ((firstNeighbors r x).filter (fun y => c y = 1)).card ≤ k) :
    ∃ v, (firstNeighbors r v).card < (secondNeighbors r v).card + k := by
  have third : ∀ i j z s : Fin 3, i ≠ j → z ≠ i → z ≠ j →
      s ≠ i → s ≠ j → z = s := by decide
  classical
  let F := firstNeighbors r
  let S := secondNeighbors r
  let Min (v : V) := ∀ t, (F v).card ≤ (F t).card
  change ∃ v, (F v).card < (S v).card + k
  by_contra! bad
  have memF (v x : V) : x ∈ F v ↔ r v x := by simp [F, firstNeighbors]
  have cover {v x : V} (e : r v x) : F x ⊆ F v ∪ S v := by
    intro z hz
    by_cases h : r v z
    · exact Finset.mem_union_left _ ((memF _ _).mpr h)
    · apply Finset.mem_union_right
      have ex := (memF _ _).mp hz
      have hn : z ≠ v := by rintro rfl; exact hr.asymmetric e ex
      simpa only [S, secondNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
        using (show z ≠ v ∧ ¬ r v z ∧ ∃ t, r v t ∧ r t z from ⟨hn, h, x, e, ex⟩)
  have budget {v x : V} (e : r v x) :
      (F x).card ≤ (F v ∩ F x).card + (S v).card := by
    have sub : F x ⊆ (F v ∩ F x) ∪ S v := by
      intro z hz
      rcases Finset.mem_union.mp (cover e hz) with h | h
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨h, hz⟩)
      · exact Finset.mem_union_right _ h
    exact (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have internal {v x : V} (hm : Min v) (e : r v x) :
      k ≤ (F v ∩ F x).card := by
    have h₁ := budget e
    have h₂ := hm x
    have h₃ := bad v
    omega
  have colorOf {v x z : V} {s : Fin 3} (e : r v x)
      (hs : s ≠ c v) (ht : s ≠ c x) (hz : z ∈ F v ∩ F x) : c z = s := by
    obtain ⟨h₁, h₂⟩ := Finset.mem_inter.mp hz
    exact third _ _ _ _ (proper e) (Ne.symm (proper ((memF _ _).mp h₁)))
      (Ne.symm (proper ((memF _ _).mp h₂))) hs ht
  have child {v : V} {s : Fin 3} (hm : Min v) (hs : s ≠ c v) :
      ∃ x, r v x ∧ c x = s := by
    have hpos : 0 < (F v).card := by have := bad v; omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
    have e := (memF _ _).mp hx
    by_cases he : c x = s
    · exact ⟨x, e, he⟩
    · obtain ⟨z, hz⟩ := Finset.card_pos.mp (hk.trans_le (internal hm e))
      exact ⟨z, (memF _ _).mp (Finset.mem_inter.mp hz).1, colorOf e hs (Ne.symm he) hz⟩
  have noZero {v : V} (hm : Min v) (hv : c v = 0) : False := by
    obtain ⟨x, hvx, hx⟩ := child (s := 1) hm (by rw [hv]; decide)
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (hk.trans_le (internal hm hvx))
    obtain ⟨hyv, hyx⟩ := Finset.mem_inter.mp hy
    have hvy := (memF _ _).mp hyv
    have hxy := (memF _ _).mp hyx
    have sub : F v ∩ F y ⊆ (F v).filter (fun z => c z = 1) := by
      intro z hz
      exact Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hz).1,
        colorOf hvy (by rw [hv]; decide) (by simpa only [hx] using proper hxy) hz⟩
    have eqn := Finset.eq_of_subset_of_card_le sub ((cap v hv).trans (internal hm hvy))
    have hx' : x ∈ F v ∩ F y := by
      rw [eqn]
      exact Finset.mem_filter.mpr ⟨(memF _ _).mpr hvx, hx⟩
    exact hr.asymmetric hxy ((memF _ _).mp (Finset.mem_inter.mp hx').2)
  obtain ⟨v, _, hmin⟩ := Finset.exists_min_image Finset.univ
    (fun t : V => (F t).card) Finset.univ_nonempty
  have hm : Min v := fun t => hmin t (Finset.mem_univ _)
  by_cases hv0 : c v = 0
  · exact noZero hm hv0
  obtain ⟨x, hvx, hx⟩ := child (s := 0) hm (Ne.symm hv0)
  by_cases hv1 : c v = 1
  · obtain ⟨y, hy⟩ := Finset.card_pos.mp (hk.trans_le (internal hm hvx))
    obtain ⟨hyv, hyx⟩ := Finset.mem_inter.mp hy
    have hvy := (memF _ _).mp hyv
    have hxy := (memF _ _).mp hyx
    have sub : F x ∩ F y ⊆ (F x).filter (fun z => c z = 1) := by
      intro z hz
      exact Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hz).1,
        colorOf hxy (by simpa only [hv1] using proper hvx)
          (by simpa only [hv1] using proper hvy) hz⟩
    have hsmall := (Finset.card_le_card sub).trans (cap x hx)
    have hlt : F x ∪ F y < F v ∪ S v := by
      apply lt_of_le_of_ne (Finset.union_subset (cover hvx) (cover hvy))
      intro eqn
      have hmem : x ∈ F v ∪ S v := Finset.mem_union_left _ ((memF _ _).mpr hvx)
      rw [← eqn] at hmem
      rcases Finset.mem_union.mp hmem with h | h
      · exact hr.loopless x ((memF _ _).mp h)
      · exact hr.asymmetric hxy ((memF _ _).mp h)
    have h₁ := Finset.card_lt_card hlt
    have h₂ := Finset.card_union_le (F v) (S v)
    have h₃ := Finset.card_union_add_card_inter (F x) (F y)
    have h₄ := hm x
    have h₅ := hm y
    have h₆ := bad v
    omega
  · have sub : F v ∩ F x ⊆ (F x).filter (fun z => c z = 1) := by
      intro z hz
      exact Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hz).2,
        colorOf hvx (Ne.symm hv1) (by rw [hx]; decide) hz⟩
    have h₁ := (Finset.card_le_card sub).trans (cap x hx)
    have h₂ := budget hvx
    have h₃ := bad v
    have hle : (F x).card ≤ (F v).card := by omega
    exact noZero (v := x) (fun t => hle.trans (hm t)) hx
```
