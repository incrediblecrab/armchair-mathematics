```lean
namespace HallJoint

noncomputable def cover {V : Type} [Fintype V] (r : V → V → Prop)
    (U : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter (fun w => w ∈ U ∨ ∃ u ∈ U, r u w)

theorem mem_cover {V : Type} [Fintype V] {r : V → V → Prop} {U : Finset V} {w : V} :
    w ∈ cover r U ↔ w ∈ U ∨ ∃ u ∈ U, r u w := by
  classical
  simp [cover]

theorem cover_mono_rel {V : Type} [Fintype V] {r q : V → V → Prop}
    (hsub : ∀ u w, q u w → r u w) (U : Finset V) : cover q U ⊆ cover r U := by
  intro w hw
  rcases mem_cover.mp hw with hw | ⟨u, hu, huw⟩
  · exact mem_cover.mpr (Or.inl hw)
  · exact mem_cover.mpr (Or.inr ⟨u, hu, hsub u w huw⟩)

theorem cover_card {V : Type} [Fintype V] {r : V → V → Prop}
    (hr : IsOriented r) (v : V) :
    (cover r (firstNeighbors r v)).card =
      (firstNeighbors r v).card + (secondNeighbors r v).card := by
  classical
  have he : cover r (firstNeighbors r v) = firstNeighbors r v ∪ secondNeighbors r v := by
    ext w
    simp only [mem_cover, firstNeighbors, secondNeighbors, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro (hw | ⟨u, hvu, huw⟩)
      · exact Or.inl hw
      · by_cases hw : r v w
        · exact Or.inl hw
        · exact Or.inr ⟨fun e => hr.asymmetric hvu (e ▸ huw), hw, u, hvu, huw⟩
    · rintro (hw | ⟨_, _, hp⟩)
      · exact Or.inl hw
      · exact Or.inr hp
  rw [he, Finset.card_union_of_disjoint]
  apply Finset.disjoint_left.mpr
  intro w hw hs
  simp only [firstNeighbors, secondNeighbors, Finset.mem_filter, Finset.mem_univ, true_and] at hw hs
  exact hs.2.1 hw

def EdgeMinimal {V : Type} [Fintype V] (r : V → V → Prop) : Prop :=
  ∀ q : V → V → Prop, (∀ u w, q u w → r u w) → (∃ u w, r u w ∧ ¬ q u w) →
    ∃ v, (firstNeighbors q v).card ≤ (secondNeighbors q v).card

theorem simultaneous_loss_bound {V : Type} [Fintype V] [DecidableEq V]
    {r q : V → V → Prop} (hr : IsOriented r)
    (hb : ∀ v, (secondNeighbors r v).card < (firstNeighbors r v).card)
    (hmin : EdgeMinimal r) (hsub : ∀ u w, q u w → r u w)
    (hstrict : ∃ u w, r u w ∧ ¬ q u w) :
    ∃ v, firstNeighbors q v ≠ firstNeighbors r v ∧
      2 * (firstNeighbors q v).card +
        (cover r (firstNeighbors q v) \ cover q (firstNeighbors q v)).card ≤
        (cover r (firstNeighbors q v)).card := by
  classical
  obtain ⟨v, hv⟩ := hmin q hsub hstrict
  have hq : IsOriented q :=
    ⟨fun u huu => hr.loopless u (hsub u u huu),
     fun {u w} huw hwu => hr.asymmetric (hsub u w huw) (hsub w u hwu)⟩
  have hsize : 2 * (firstNeighbors q v).card ≤ (cover q (firstNeighbors q v)).card := by
    rw [cover_card hq]
    omega
  have hs := cover_mono_rel hsub (firstNeighbors q v)
  have hc := Finset.card_le_card hs
  refine ⟨v, ?_, ?_⟩
  · intro he
    rw [he] at hsize hc
    rw [cover_card hr] at hc
    have := hb v
    omega
  · have he : (cover r (firstNeighbors q v) \ cover q (firstNeighbors q v)).card +
        (cover q (firstNeighbors q v)).card = (cover r (firstNeighbors q v)).card :=
      Finset.card_sdiff_add_card_eq_card hs
    omega

theorem no_closed_blockers {V : Type} [Fintype V] {r q : V → V → Prop}
    (hr : IsOriented r)
    (hb : ∀ v, (secondNeighbors r v).card < (firstNeighbors r v).card)
    (hmin : EdgeMinimal r) (hsub : ∀ u w, q u w → r u w)
    (hstrict : ∃ u w, r u w ∧ ¬ q u w)
    (htight : ∀ v, firstNeighbors q v ≠ firstNeighbors r v →
      (cover r (firstNeighbors q v)).card = 2 * (firstNeighbors q v).card)
    (hblock : ∀ v, firstNeighbors q v ≠ firstNeighbors r v →
      ∃ w, w ∉ firstNeighbors q v ∧
        (∃ u ∈ firstNeighbors q v, r u w) ∧ (∀ u ∈ firstNeighbors q v, ¬ q u w)) :
    False := by
  classical
  obtain ⟨v, hv, hl⟩ := simultaneous_loss_bound hr hb hmin hsub hstrict
  obtain ⟨w, hw, hreach, hlost⟩ := hblock v hv
  have hgone : w ∈ cover r (firstNeighbors q v) \ cover q (firstNeighbors q v) := by
    refine Finset.mem_sdiff.mpr ⟨mem_cover.mpr (Or.inr hreach), ?_⟩
    intro h
    rcases mem_cover.mp h with h | ⟨u, hu, huw⟩
    · exact hw h
    · exact hlost u hu huw
  have hp := Finset.card_pos.mpr ⟨w, hgone⟩
  rw [htight v hv] at hl
  omega

end HallJoint
```
