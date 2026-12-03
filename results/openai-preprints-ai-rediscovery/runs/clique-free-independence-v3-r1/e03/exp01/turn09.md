```lean
theorem thinning_cliqueFree_induce {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W U : Finset V) (t : ℕ)
    (hUW : U ⊆ W) (hfree : ∀ C ∈ (G.cliqueFinset t).filter (· ⊆ W), ¬ C ⊆ U) :
    (G.induce (U : Set V)).CliqueFree t := by
  classical
  intro C hC
  let e : ↥U ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hCU : C.map e ⊆ U := by
    intro x hx
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx
    exact a.property
  have hcl : G.IsNClique t (C.map e) := by
    rw [SimpleGraph.isNClique_iff] at hC ⊢
    refine ⟨?_, by simpa using hC.2⟩
    intro x hx y hy hne
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
    have hab : (G.induce (U : Set V)).Adj a b :=
      hC.1 ha hb (fun he => hne (congrArg e he))
    exact hab
  exact hfree _ (Finset.mem_filter.mpr
    ⟨SimpleGraph.mem_cliqueFinset_iff.mpr hcl, fun _ hx => hUW (hCU hx)⟩) hCU

theorem thinning_degree_induce {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (v : ↥U) :
    (G.induce (U : Set V)).degree v = (U.filter (G.Adj v.val)).card := by
  classical
  let H := G.induce (U : Set V)
  let e : ↥U ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have he : (H.neighborFinset v).map e = U.filter (G.Adj v.val) := by
    ext x
    constructor
    · intro hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
      exact Finset.mem_filter.mpr ⟨a.property, (SimpleGraph.mem_neighborFinset H v a).mp ha⟩
    · intro hx
      obtain ⟨hxU, hAdj⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_map.mpr ⟨⟨x, hxU⟩,
        (SimpleGraph.mem_neighborFinset H v ⟨x, hxU⟩).mpr hAdj, rfl⟩
  have hc := congrArg Finset.card he
  simpa only [Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree] using hc

theorem thinning_peel {V : Type*} [DecidableEq V]
    (F : Finset (Finset V)) (L : ℕ) (W : Finset V) :
    ∃ U ⊆ W,
      (∀ v ∈ U, L < (F.filter (fun C => C ⊆ U ∧ v ∈ C)).card) ∧
      (F.filter (fun C => C ⊆ W ∧ ¬ C ⊆ U)).card ≤ L * (W.card - U.card) := by
  classical
  by_cases hall : ∀ v ∈ W, L < (F.filter (fun C => C ⊆ W ∧ v ∈ C)).card
  · exact ⟨W, fun _ hx => hx, hall, by simp⟩
  push_neg at hall
  obtain ⟨v, hv, hlow⟩ := hall
  obtain ⟨U, hU, hrich, hlost⟩ := thinning_peel F L (W.erase v)
  have hc := Finset.card_le_card hU
  have he := Finset.card_erase_add_one hv
  have hdiff : W.card - U.card = ((W.erase v).card - U.card) + 1 := by omega
  refine ⟨U, fun _ hx => Finset.mem_of_mem_erase (hU hx), hrich, ?_⟩
  have hsplit : F.filter (fun C => C ⊆ W ∧ ¬ C ⊆ U) ⊆
      (F.filter (fun C => C ⊆ W.erase v ∧ ¬ C ⊆ U)) ∪
        F.filter (fun C => C ⊆ W ∧ v ∈ C) := by
    intro C hC
    obtain ⟨hCF, hCW, hnot⟩ := Finset.mem_filter.mp hC
    by_cases h : v ∈ C
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hCF, hCW, h⟩))
    · apply Finset.mem_union.mpr
      left
      refine Finset.mem_filter.mpr ⟨hCF, ?_, hnot⟩
      intro x hx
      exact Finset.mem_erase.mpr ⟨by rintro rfl; exact h hx, hCW hx⟩
  have h := (Finset.card_le_card hsplit).trans (Finset.card_union_le _ _)
  rw [hdiff, Nat.mul_add, Nat.mul_one]
  exact h.trans (Nat.add_le_add hlost hlow)
termination_by W.card
decreasing_by
  have := Finset.card_erase_add_one hv
  omega

theorem thinning_large_core {V : Type*} [DecidableEq V]
    (F : Finset (Finset V)) (W : Finset V) (L m : ℕ)
    (hn : ∀ C ∈ F, C.Nonempty)
    (hsmall : ∀ A ⊆ W, (F.filter (fun C => C ⊆ A)).card ≤ L * A.card →
      A.card ≤ m) :
    ∃ U ⊆ W, (W \ U).card ≤ m ∧
      ∀ v ∈ U, L < (F.filter (fun C => C ⊆ U ∧ v ∈ C)).card := by
  classical
  obtain ⟨U, hUW, hrich, hlost⟩ := thinning_peel F L W
  refine ⟨U, hUW, hsmall (W \ U) (fun _ hx => (Finset.mem_sdiff.mp hx).1) ?_, hrich⟩
  rw [Finset.card_sdiff_of_subset hUW]
  apply le_trans (Finset.card_le_card ?_) hlost
  intro C hC
  obtain ⟨hCF, hsub⟩ := Finset.mem_filter.mp hC
  obtain ⟨v, hv⟩ := hn C hCF
  exact Finset.mem_filter.mpr ⟨hCF, fun _ hx => (Finset.mem_sdiff.mp (hsub hx)).1,
    fun h => (Finset.mem_sdiff.mp (hsub hv)).2 (h hv)⟩
```
