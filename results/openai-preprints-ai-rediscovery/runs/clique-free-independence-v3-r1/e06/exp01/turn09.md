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
    exact hyb ((mem_exchangeBlockers G).mpr ⟨hyi, x, hx, G.adj_symm hxy⟩)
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

theorem exchange_matching_into {W I A : Finset V} (hi : ExchangeMaximum G W I)
    (hAW : A ⊆ W) (hdis : Disjoint I A) (ha : G.IsIndepSet (A : Set V)) :
    ∃ f : A → V, Function.Injective f ∧ ∀ y, f y ∈ I ∧ G.Adj (f y) y.val := by
  classical
  let t : A → Finset V := fun y => I.filter (fun x => G.Adj x y.val)
  have hall : ∀ s : Finset A, s.card ≤ (s.biUnion t).card := by
    intro s
    let U : Finset V := s.image Subtype.val
    have hc : U.card = s.card := Finset.card_image_of_injective s Subtype.val_injective
    have hUA : U ⊆ A := by
      intro y hy
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
      exact i.property
    have hu := exchange_hall G hi (hUA.trans hAW) (hdis.mono_right hUA)
      (show G.IsIndepSet (U : Set V) from
        fun _ hx _ hy hne => ha (hUA hx) (hUA hy) hne)
    have hsub : exchangeBlockers G I U ⊆ s.biUnion t := by
      intro x hx
      obtain ⟨hxi, y, hy, hxy⟩ := (mem_exchangeBlockers G).mp hx
      obtain ⟨i, his, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_biUnion.mpr ⟨i, his, Finset.mem_filter.mpr ⟨hxi, hxy⟩⟩
    exact hc ▸ hu.trans (Finset.card_le_card hsub)
  obtain ⟨f, hf, hft⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  exact ⟨f, hf, fun y => Finset.mem_filter.mp (hft y)⟩

theorem exchange_perfect_matching [DecidableEq V] {W I J : Finset V}
    (hi : ExchangeMaximum G W I) (hj : ExchangeMaximum G W J) :
    ∃ f : ↥(J \ I) → V, Function.Injective f ∧
      (∀ y, G.Adj (f y) y.val) ∧ Finset.univ.image f = I \ J := by
  classical
  have hd : Disjoint I (J \ I) := Finset.disjoint_left.mpr
    (fun x hx hy => (Finset.mem_sdiff.mp hy).2 hx)
  have ha : G.IsIndepSet ((J \ I : Finset V) : Set V) :=
    fun _ hx _ hy hne => hj.2.1 (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hy).1 hne
  obtain ⟨f, hf, hfa⟩ := exchange_matching_into G hi (Finset.sdiff_subset.trans hj.1) hd ha
  refine ⟨f, hf, fun y => (hfa y).2, Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro x hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
    have hxy := (hfa y).2
    exact Finset.mem_sdiff.mpr ⟨(hfa y).1, fun hjx =>
      hj.2.1 hjx (Finset.mem_sdiff.mp y.property).1 (G.ne_of_adj hxy) hxy⟩
  · rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_coe]
    have hc : I.card = J.card :=
      le_antisymm (hj.2.2 I hi.1 hi.2.1) (hi.2.2 J hj.1 hj.2.1)
    have h₁ := Finset.card_sdiff_add_card_inter I J
    have h₂ := Finset.card_sdiff_add_card_inter J I
    rw [Finset.inter_comm J I] at h₂
    omega

end
```
