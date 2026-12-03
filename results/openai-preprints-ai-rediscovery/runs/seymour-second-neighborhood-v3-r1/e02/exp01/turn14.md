```lean
namespace HallBlocker

noncomputable def cover {V : Type} [Fintype V] (r : V → V → Prop)
    (T : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter (fun w => w ∈ T ∨ ∃ u ∈ T, r u w)

theorem mem_cover {V : Type} [Fintype V] {r : V → V → Prop} {T : Finset V} {w : V} :
    w ∈ cover r T ↔ w ∈ T ∨ ∃ u ∈ T, r u w := by
  classical
  simp [cover]

theorem mem_first {V : Type} [Fintype V] {r : V → V → Prop} {v u : V} :
    u ∈ firstNeighbors r v ↔ r v u := by
  classical
  simp [firstNeighbors]

theorem cover_size {V : Type} [Fintype V] {r : V → V → Prop}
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

noncomputable def retained {V : Type} [Fintype V] (r : V → V → Prop) (d : V → V)
    (v : V) : Finset V := by
  classical
  exact (firstNeighbors r v).erase (d v)

theorem mem_retained {V : Type} [Fintype V] {r : V → V → Prop} {d : V → V} {v u : V} :
    u ∈ retained r d v ↔ u ≠ d v ∧ r v u := by
  classical
  simp [retained, mem_first]

def Blocks {V : Type} [Fintype V] (r : V → V → Prop) (d : V → V) (v u : V) : Prop :=
  u ∈ retained r d v ∧ d u ∉ retained r d v ∧ r u (d u) ∧
    ∀ z ∈ retained r d v, r z (d u) → z = u

def EdgeMinimal {V : Type} [Fintype V] (r : V → V → Prop) : Prop :=
  ∀ q : V → V → Prop, (∀ a b, q a b → r a b) → (∃ a b, r a b ∧ ¬ q a b) →
    ∃ v, (firstNeighbors q v).card ≤ (secondNeighbors q v).card

theorem blocker_degeneracy {V : Type} [Fintype V] {r : V → V → Prop}
    (hr : IsOriented r)
    (hb : ∀ v, (secondNeighbors r v).card < (firstNeighbors r v).card)
    (hmin : EdgeMinimal r)
    (d : V → V) (A : Finset V) (hne : A.Nonempty) (hd : ∀ u ∈ A, r u (d u)) :
    ∃ v ∈ A, ∃ B : Finset V, (∀ u, u ∈ B ↔ u ∈ A ∧ Blocks r d v u) ∧
      B.card ≤ 1 ∧
      (B.Nonempty → (firstNeighbors r v).card = (secondNeighbors r v).card + 1 ∧
        cover r (retained r d v) = cover r (firstNeighbors r v)) := by
  classical
  let q : V → V → Prop := fun u w => r u w ∧ (u ∈ A → w ≠ d u)
  obtain ⟨a, ha⟩ := hne
  obtain ⟨v, hgood⟩ := hmin q (fun _ _ h => h.1)
    ⟨a, d a, hd a ha, fun h => h.2 ha rfl⟩
  have hq : IsOriented q :=
    ⟨fun u h => hr.loopless u h.1, fun h h' => hr.asymmetric h.1 h'.1⟩
  have h₂ : 2 * (firstNeighbors q v).card ≤ (cover q (firstNeighbors q v)).card := by
    rw [cover_size hq]
    omega
  have hsub (T : Finset V) : cover q T ⊆ cover r T := by
    intro w hw
    rcases mem_cover.mp hw with h | ⟨u, hu, huw⟩
    · exact mem_cover.mpr (Or.inl h)
    · exact mem_cover.mpr (Or.inr ⟨u, hu, huw.1⟩)
  have hv : v ∈ A := by
    by_contra hn
    have e : firstNeighbors q v = firstNeighbors r v := by
      ext w
      simp only [mem_first, q, hn, false_implies, and_true]
    rw [e] at h₂
    have h := h₂.trans (Finset.card_le_card (hsub _))
    rw [cover_size hr] at h
    have := hb v
    omega
  let T := retained r d v
  let F := firstNeighbors r v
  have he : firstNeighbors q v = T := by
    ext w
    rw [mem_first]
    change q v w ↔ w ∈ retained r d v
    rw [mem_retained]
    exact ⟨fun h => ⟨h.2 hv, h.1⟩, fun h => ⟨h.2, fun _ => h.1⟩⟩
  rw [he] at h₂
  have hT : T ⊆ F := fun _ h => mem_first.mpr (mem_retained.mp h).2
  have hTF : cover r T ⊆ cover r F := by
    intro w hw
    rcases mem_cover.mp hw with h | ⟨u, hu, huw⟩
    · exact mem_cover.mpr (Or.inl (hT h))
    · exact mem_cover.mpr (Or.inr ⟨u, hT hu, huw⟩)
  let B := A.filter (Blocks r d v)
  have hB (u : V) : u ∈ B ↔ u ∈ A ∧ Blocks r d v u := Finset.mem_filter
  have hinj : B.card ≤ (cover r T \ cover q T).card := by
    apply Finset.card_le_card_of_injOn d
    · intro u hu
      obtain ⟨hua, hut, hdt, hrd, huniq⟩ := (hB u).mp hu
      refine Finset.mem_sdiff.mpr ⟨mem_cover.mpr (Or.inr ⟨u, hut, hrd⟩), ?_⟩
      intro hw
      rcases mem_cover.mp hw with h | ⟨z, hz, hzw⟩
      · exact hdt h
      · obtain rfl := huniq z hz hzw.1
        exact hzw.2 hua rfl
    · intro u hu z hz e
      obtain ⟨_, hut, _, hrd, _⟩ := (hB u).mp hu
      obtain ⟨_, _, _, _, huniq⟩ := (hB z).mp hz
      exact huniq u hut (e ▸ hrd)
  have hsum := Finset.card_sdiff_add_card_eq_card (hsub T)
  have hle := Finset.card_le_card hTF
  have hs : (cover r F).card = F.card + (secondNeighbors r v).card := cover_size hr v
  have hc : T.card = F.card - 1 :=
    Finset.card_erase_of_mem (mem_first.mpr (hd v hv))
  have hbad : (secondNeighbors r v).card < F.card := hb v
  refine ⟨v, hv, B, hB, by omega, fun hpos => ?_⟩
  have hp := Finset.card_pos.mpr hpos
  have hrev : (cover r F).card ≤ (cover r T).card := by omega
  exact ⟨by change F.card = _; omega, Finset.eq_of_subset_of_card_le hTF hrev⟩

theorem cycle_forces_supported_mark {V : Type} [Fintype V] {r : V → V → Prop}
    (hr : IsOriented r)
    (hb : ∀ v, (secondNeighbors r v).card < (firstNeighbors r v).card)
    (hmin : EdgeMinimal r) (d : V → V) (A : Finset V) (hne : A.Nonempty)
    (hd : ∀ u ∈ A, r u (d u))
    (hcycle : ∀ v ∈ A, ∃ u ∈ A, Blocks r d v u) :
    ∃ v ∈ A, (firstNeighbors r v).card = (secondNeighbors r v).card + 1 ∧
      ∀ w, (w = d v ∨ w ∈ secondNeighbors r v) →
        ∃ z, z ≠ d v ∧ r v z ∧ r z w := by
  classical
  obtain ⟨v, hv, B, hB, _, hfull⟩ := blocker_degeneracy hr hb hmin d A hne hd
  obtain ⟨u, hu, hblock⟩ := hcycle v hv
  obtain ⟨hgap, he⟩ := hfull ⟨u, (hB u).mpr ⟨hu, hblock⟩⟩
  refine ⟨v, hv, hgap, fun w hw => ?_⟩
  have hmem : w ∈ cover r (firstNeighbors r v) ∧ w ∉ retained r d v := by
    rcases hw with rfl | hs
    · exact ⟨mem_cover.mpr (Or.inl (mem_first.mpr (hd v hv))),
        fun h => (mem_retained.mp h).1 rfl⟩
    · have hp : w ≠ v ∧ ¬ r v w ∧ ∃ z, r v z ∧ r z w := by
        simpa [secondNeighbors] using hs
      obtain ⟨z, hz, hzw⟩ := hp.2.2
      exact ⟨mem_cover.mpr (Or.inr ⟨z, mem_first.mpr hz, hzw⟩),
        fun h => hp.2.1 (mem_retained.mp h).2⟩
  have h := hmem.1
  rw [← he] at h
  obtain ⟨z, hz, hzw⟩ := (mem_cover.mp h).resolve_left hmem.2
  exact ⟨z, (mem_retained.mp hz).1, (mem_retained.mp hz).2, hzw⟩

end HallBlocker
```
