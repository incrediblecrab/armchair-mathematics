```lean
section
variable {V : Type*} (G : SimpleGraph V)

def ExchangeMaximum (W I : Finset V) : Prop :=
  I ⊆ W ∧ G.IsIndepSet (I : Set V) ∧
    ∀ K ⊆ W, G.IsIndepSet (K : Set V) → K.card ≤ I.card

def exchangeSplice [DecidableEq V] (C I J : Finset V) : Finset V :=
  (I \ C) ∪ (J ∩ C)

theorem exchangeSplice_indep [DecidableEq V] {C I J : Finset V}
    (hi : G.IsIndepSet (I : Set V)) (hj : G.IsIndepSet (J : Set V))
    (hclosed : ∀ x ∈ I \ J, ∀ y ∈ J \ I, G.Adj x y → (x ∈ C ↔ y ∈ C)) :
    G.IsIndepSet (exchangeSplice C I J : Set V) := by
  have hcross {x y : V} (hx : x ∈ I \ C) (hy : y ∈ J ∩ C) (hxy : G.Adj x y) :
      False := by
    obtain ⟨hxi, hxc⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hyj, hyc⟩ := Finset.mem_inter.mp hy
    have hxj : x ∉ J := fun h => hj h hyj (G.ne_of_adj hxy) hxy
    have hyi : y ∉ I := fun h => hi hxi h (G.ne_of_adj hxy) hxy
    exact hxc ((hclosed x (Finset.mem_sdiff.mpr ⟨hxi, hxj⟩)
      y (Finset.mem_sdiff.mpr ⟨hyj, hyi⟩) hxy).mpr hyc)
  intro x hx y hy hne hxy
  rcases Finset.mem_union.mp hx with hx | hx <;>
    rcases Finset.mem_union.mp hy with hy | hy
  · exact hi (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hy).1 hne hxy
  · exact hcross hx hy hxy
  · exact hcross hy hx (G.adj_symm hxy)
  · exact hj (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hy).1 hne hxy

theorem exchangeSplice_card [DecidableEq V] (C I J : Finset V) :
    (exchangeSplice C I J).card = (I \ C).card + (J ∩ C).card := by
  apply Finset.card_union_of_disjoint
  exact Finset.disjoint_left.mpr
    (fun x hx hy => (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mp hy).2)

theorem exchangeSplice_maximum [DecidableEq V] {W C I J : Finset V}
    (hi : ExchangeMaximum G W I) (hj : ExchangeMaximum G W J)
    (hclosed : ∀ x ∈ I \ J, ∀ y ∈ J \ I, G.Adj x y → (x ∈ C ↔ y ∈ C)) :
    ExchangeMaximum G W (exchangeSplice C I J) ∧ (I ∩ C).card = (J ∩ C).card := by
  have hs := exchangeSplice_indep G hi.2.1 hj.2.1 hclosed
  have hs' := exchangeSplice_indep G hj.2.1 hi.2.1
    (fun y hy x hx hyx => (hclosed x hx y hy (G.adj_symm hyx)).symm)
  have incl {A B : Finset V} (ha : A ⊆ W) (hb : B ⊆ W) : exchangeSplice C A B ⊆ W :=
    Finset.union_subset (Finset.sdiff_subset.trans ha) (Finset.inter_subset_left.trans hb)
  have h₁ := hi.2.2 _ (incl hi.1 hj.1) hs
  have h₂ := hj.2.2 _ (incl hj.1 hi.1) hs'
  rw [exchangeSplice_card] at h₁ h₂
  have h₃ := Finset.card_sdiff_add_card_inter I C
  have h₄ := Finset.card_sdiff_add_card_inter J C
  have he : (I ∩ C).card = (J ∩ C).card := by omega
  refine ⟨⟨incl hi.1 hj.1, hs, ?_⟩, he⟩
  intro K hK hk
  rw [exchangeSplice_card, ← he, h₃]
  exact hi.2.2 K hK hk

def ExchangePath (D : Finset V) (v u : V) : Prop :=
  Relation.ReflTransGen (fun a b => a ∈ D ∧ b ∈ D ∧ G.Adj a b) v u

noncomputable def exchangeComponent (D : Finset V) (v : V) : Finset V := by
  classical
  exact D.filter (ExchangePath G D v)

theorem mem_exchangeComponent {D : Finset V} {v u : V} :
    u ∈ exchangeComponent G D v ↔ u ∈ D ∧ ExchangePath G D v u := by
  classical
  simp only [exchangeComponent, Finset.mem_filter]

theorem connected_exchange_of_omission [DecidableEq V] {W I J : Finset V} {v : V}
    (hi : ExchangeMaximum G W I) (hj : ExchangeMaximum G W J) (hv : v ∈ I \ J) :
    let D := (I \ J) ∪ (J \ I)
    let C := exchangeComponent G D v
    v ∈ C ∧ v ∉ exchangeSplice C I J ∧ ExchangeMaximum G W (exchangeSplice C I J) ∧
      (I ∩ C).card = (J ∩ C).card := by
  let D := (I \ J) ∪ (J \ I)
  let C := exchangeComponent G D v
  change v ∈ C ∧ v ∉ exchangeSplice C I J ∧ ExchangeMaximum G W (exchangeSplice C I J) ∧ _
  have hvC : v ∈ C := (mem_exchangeComponent G).mpr ⟨Finset.mem_union_left _ hv, .refl⟩
  have closed : ∀ x ∈ I \ J, ∀ y ∈ J \ I, G.Adj x y → (x ∈ C ↔ y ∈ C) := by
    intro x hx y hy hxy
    have hxd : x ∈ D := Finset.mem_union_left _ hx
    have hyd : y ∈ D := Finset.mem_union_right _ hy
    constructor
    · intro h
      exact (mem_exchangeComponent G).mpr ⟨hyd,
        ((mem_exchangeComponent G).mp h).2.tail ⟨hxd, hyd, hxy⟩⟩
    · intro h
      exact (mem_exchangeComponent G).mpr ⟨hxd,
        ((mem_exchangeComponent G).mp h).2.tail ⟨hyd, hxd, G.adj_symm hxy⟩⟩
  refine ⟨hvC, ?_, exchangeSplice_maximum G hi hj closed⟩
  intro h
  rcases Finset.mem_union.mp h with h | h
  · exact (Finset.mem_sdiff.mp h).2 hvC
  · exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_inter.mp h).1

end
```
