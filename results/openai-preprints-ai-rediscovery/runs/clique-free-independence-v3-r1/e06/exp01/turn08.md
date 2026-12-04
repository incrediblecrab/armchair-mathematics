```lean
section
variable {V : Type*} (G : SimpleGraph V)

noncomputable def exchangeBlockers (I A : Finset V) : Finset V := by
  classical
  exact I.filter (fun x => ∃ y ∈ A, G.Adj x y)

theorem mem_exchangeBlockers {I A : Finset V} {x : V} :
    x ∈ exchangeBlockers G I A ↔ x ∈ I ∧ ∃ y ∈ A, G.Adj x y := by
  classical
  simp only [exchangeBlockers, Finset.mem_filter]

def ExchangeMaximum (W I : Finset V) : Prop :=
  I ⊆ W ∧ G.IsIndepSet (I : Set V) ∧
    ∀ K ⊆ W, G.IsIndepSet (K : Set V) → K.card ≤ I.card

theorem exchange_swap_indep [DecidableEq V] {I A : Finset V}
    (hi : G.IsIndepSet (I : Set V)) (ha : G.IsIndepSet (A : Set V)) :
    G.IsIndepSet (((I \ exchangeBlockers G I A) ∪ A : Finset V) : Set V) := by
  intro x hx y hy hne hxy
  rcases Finset.mem_union.mp hx with hx | hx <;>
    rcases Finset.mem_union.mp hy with hy | hy
  · exact hi (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hy).1 hne hxy
  · obtain ⟨hxi, hxb⟩ := Finset.mem_sdiff.mp hx
    exact hxb ((mem_exchangeBlockers G).mpr ⟨hxi, y, hy, hxy⟩)
  · obtain ⟨hyi, hyb⟩ := Finset.mem_sdiff.mp hy
    exact hyb ((mem_exchangeBlockers G).mpr ⟨hyi, x, hx, G.symm hxy⟩)
  · exact ha hx hy hne hxy

theorem exchange_hall {W I A : Finset V} (hi : ExchangeMaximum G W I)
    (hAW : A ⊆ W) (hdis : Disjoint I A) (ha : G.IsIndepSet (A : Set V)) :
    A.card ≤ (exchangeBlockers G I A).card := by
  classical
  have hb : exchangeBlockers G I A ⊆ I :=
    fun x hx => ((mem_exchangeBlockers G).mp hx).1
  have hd : Disjoint (I \ exchangeBlockers G I A) A :=
    hdis.mono_left Finset.sdiff_subset
  have hw : (I \ exchangeBlockers G I A) ∪ A ⊆ W :=
    Finset.union_subset (Finset.sdiff_subset.trans hi.1) hAW
  have h := hi.2.2 _ hw (exchange_swap_indep G hi.2.1 ha)
  rw [Finset.card_union_of_disjoint hd, Finset.card_sdiff_of_subset hb] at h
  have := Finset.card_le_card hb
  omega

theorem exchange_blockers_of_maxima [DecidableEq V] {W I J : Finset V}
    (hi : ExchangeMaximum G W I) (hj : ExchangeMaximum G W J) :
    exchangeBlockers G I (J \ I) = I \ J := by
  classical
  have hcard : I.card = J.card :=
    le_antisymm (hj.2.2 I hi.1 hi.2.1) (hi.2.2 J hj.1 hj.2.1)
  have hsub : exchangeBlockers G I (J \ I) ⊆ I \ J := by
    intro x hx
    obtain ⟨hxi, y, hy, hxy⟩ := (mem_exchangeBlockers G).mp hx
    exact Finset.mem_sdiff.mpr ⟨hxi, fun hxj =>
      hj.2.1 hxj (Finset.mem_sdiff.mp hy).1 (G.ne_of_adj hxy) hxy⟩
  have hd : Disjoint I (J \ I) := Finset.disjoint_left.mpr
    (fun x hx hy => (Finset.mem_sdiff.mp hy).2 hx)
  have ha : G.IsIndepSet ((J \ I : Finset V) : Set V) :=
    fun _ hx _ hy hne => hj.2.1 (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hy).1 hne
  have h := exchange_hall G hi (Finset.sdiff_subset.trans hj.1) hd ha
  have hdiff : (I \ J).card = (J \ I).card := by
    have h₁ := Finset.card_sdiff_add_card_inter I J
    have h₂ := Finset.card_sdiff_add_card_inter J I
    rw [Finset.inter_comm J I] at h₂
    omega
  exact Finset.eq_of_subset_of_card_le hsub (hdiff ▸ h)

end
#check Finset.all_card_le_biUnion_card_iff_existsInjective'
#check Finset.all_card_le_biUnion_card_iff_existsInjective
#check Fintype.all_card_le_rel_image_card_iff_exists_injective
#check SimpleGraph.Reachable
#check SimpleGraph.ConnectedComponent
```
