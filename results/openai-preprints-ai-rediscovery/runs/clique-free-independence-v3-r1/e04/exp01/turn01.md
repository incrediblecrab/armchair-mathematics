```lean
namespace BookFlag

def Indep {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y

noncomputable def faces {V : Type} (G : SimpleGraph V) (S : Finset V) :
    Finset (Finset V) := by
  classical
  exact S.powerset.filter (Indep G)

noncomputable def available {V : Type} (G : SimpleGraph V) (T S : Finset V) :
    Finset V := by
  classical
  exact S.filter (fun x => ∀ y ∈ T, ¬ G.Adj x y)

theorem restrict_iff {V : Type} [DecidableEq V] (G : SimpleGraph V)
    (T S J : Finset V) (hT : Indep G T) :
    J ⊆ S ∧ Indep G (T ∪ J) ↔ J ∈ faces G (available G T S) := by
  classical
  simp only [faces, Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨hJS, hI⟩
    constructor
    · intro x hx
      exact Finset.mem_filter.mpr ⟨hJS hx, fun y hy =>
        hI x (Finset.mem_union_right _ hx) y (Finset.mem_union_left _ hy)⟩
    · intro x hx y hy
      exact hI x (Finset.mem_union_right _ hx) y (Finset.mem_union_right _ hy)
  · rintro ⟨hJA, hJ⟩
    have ha : ∀ x ∈ J, x ∈ S ∧ ∀ y ∈ T, ¬ G.Adj x y :=
      fun x hx => Finset.mem_filter.mp (hJA hx)
    refine ⟨fun x hx => (ha x hx).1, ?_⟩
    intro x hx y hy
    rcases Finset.mem_union.mp hx with hx | hx <;>
      rcases Finset.mem_union.mp hy with hy | hy
    · exact hT x hx y hy
    · exact fun h => (ha y hy).2 x hx (G.symm h)
    · exact (ha x hx).2 y hy
    · exact hJ x hx y hy

theorem faces_eq {V : Type} [DecidableEq V] (G : SimpleGraph V)
    (C E : Finset V) (hC : Indep G C)
    (hE : ∀ u ∈ E, ∀ v ∈ E, u ≠ v → G.Adj u v)
    (hCE : ∀ x ∈ C, ∀ u ∈ E, G.Adj x u) :
    faces G (C ∪ E) = C.powerset ∪ E.image (fun u => ({u} : Finset V)) := by
  classical
  ext J
  simp only [faces, Finset.mem_filter, Finset.mem_powerset, Finset.mem_union,
    Finset.mem_image]
  constructor
  · rintro ⟨hsub, hInd⟩
    by_cases h : ∃ u ∈ E, u ∈ J
    · obtain ⟨u, hu, huJ⟩ := h
      refine Or.inr ⟨u, hu, Finset.Subset.antisymm ?_ ?_⟩
      · simpa only [Finset.singleton_subset_iff] using huJ
      · intro x hx
        have hxu : x = u := by
          by_contra hn
          rcases Finset.mem_union.mp (hsub hx) with hxC | hxE
          · exact hInd x hx u huJ (hCE x hxC u hu)
          · exact hInd x hx u huJ (hE x hxE u hu hn)
        exact Finset.mem_singleton.mpr hxu
    · refine Or.inl (fun x hx => ?_)
      exact (Finset.mem_union.mp (hsub hx)).resolve_right (fun he => h ⟨x, he, hx⟩)
  · rintro (hJC | ⟨u, hu, rfl⟩)
    · exact ⟨fun x hx => Finset.mem_union_left _ (hJC hx),
        fun x hx y hy => hC x (hJC hx) y (hJC hy)⟩
    · constructor
      · exact Finset.singleton_subset_iff.mpr (Finset.mem_union_right _ hu)
      · intro x hx y hy
        obtain rfl := Finset.mem_singleton.mp hx
        obtain rfl := Finset.mem_singleton.mp hy
        simp

theorem partition_count {V : Type} [DecidableEq V] (G : SimpleGraph V)
    (C E : Finset V) (hC : Indep G C)
    (hE : ∀ u ∈ E, ∀ v ∈ E, u ≠ v → G.Adj u v)
    (hCE : ∀ x ∈ C, ∀ u ∈ E, G.Adj x u) :
    (faces G (C ∪ E)).card = 2 ^ C.card + E.card := by
  classical
  have hd : Disjoint C.powerset (E.image (fun u => ({u} : Finset V))) := by
    refine Finset.disjoint_left.mpr ?_
    intro J hJC hJE
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hJE
    have huC := Finset.singleton_subset_iff.mp (Finset.mem_powerset.mp hJC)
    simpa using hCE u huC u hu
  rw [faces_eq G C E hC hE hCE, Finset.card_union_of_disjoint hd,
    Finset.card_powerset, Finset.card_image_of_injective]
  intro u v huv
  simpa using huv

end BookFlag
```
