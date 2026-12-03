```lean
namespace HallAttack

def Bad {V : Type} [Fintype V] (r : V → V → Prop) : Prop :=
  ∀ v, (secondNeighbors r v).card < (firstNeighbors r v).card

def prune {V : Type} (r : V → V → Prop) (v : V) (T : Finset V) (a b : V) : Prop :=
  r a b ∧ (a = v → b ∈ T)

noncomputable def closedRange {V : Type} [Fintype V] (r : V → V → Prop)
    (T : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter (fun w => w ∈ T ∨ ∃ u ∈ T, r u w)

theorem memFirst {V : Type} [Fintype V] {r : V → V → Prop} {a b : V} :
    b ∈ firstNeighbors r a ↔ r a b := by
  classical
  simp [firstNeighbors]

theorem memSecond {V : Type} [Fintype V] {r : V → V → Prop} {a b : V} :
    b ∈ secondNeighbors r a ↔ b ≠ a ∧ ¬ r a b ∧ ∃ c, r a c ∧ r c b := by
  classical
  simp [secondNeighbors]

theorem memRange {V : Type} [Fintype V] {r : V → V → Prop} {T : Finset V} {w : V} :
    w ∈ closedRange r T ↔ w ∈ T ∨ ∃ u ∈ T, r u w := by
  classical
  simp [closedRange]

theorem prune_oriented {V : Type} {r : V → V → Prop} (hr : IsOriented r)
    (v : V) (T : Finset V) : IsOriented (prune r v T) :=
  ⟨fun a haa => hr.loopless a haa.1, fun hab hba => hr.asymmetric hab.1 hba.1⟩

theorem prune_elsewhere {V : Type} [Fintype V] {r : V → V → Prop}
    {v a : V} (ha : a ≠ v) (T : Finset V) :
    firstNeighbors (prune r v T) a = firstNeighbors r a ∧
    secondNeighbors (prune r v T) a ⊆ secondNeighbors r a := by
  constructor
  · ext b
    simp [memFirst, prune, ha]
  · intro b hb
    obtain ⟨hne, hn, c, hac, hcb⟩ := memSecond.mp hb
    exact memSecond.mpr ⟨hne, fun hab => hn ⟨hab, fun h => (ha h).elim⟩,
      c, hac.1, hcb.1⟩

theorem prune_at_source {V : Type} [Fintype V] [DecidableEq V] {r : V → V → Prop}
    (hr : IsOriented r) {v : V} {T : Finset V} (hT : T ⊆ firstNeighbors r v) :
    firstNeighbors (prune r v T) v = T ∧
    closedRange r T = T ∪ secondNeighbors (prune r v T) v := by
  classical
  have ht (u : V) (hu : u ∈ T) := memFirst.mp (hT hu)
  have he (u : V) : prune r v T v u ↔ u ∈ T :=
    ⟨fun h => h.2 rfl, fun hu => ⟨ht u hu, fun _ => hu⟩⟩
  constructor
  · ext u
    exact memFirst.trans (he u)
  · ext w
    rw [memRange, Finset.mem_union, memSecond]
    constructor
    · rintro (hw | ⟨u, hu, huw⟩)
      · exact Or.inl hw
      · by_cases hw : w ∈ T
        · exact Or.inl hw
        · have huv : u ≠ v := fun h => hr.loopless v (h ▸ ht u hu)
          exact Or.inr ⟨fun h => hr.asymmetric (ht u hu) (h ▸ huw),
            fun h => hw ((he w).mp h), u, (he u).mpr hu, huw,
            fun h => (huv h).elim⟩
    · rintro (hw | ⟨_, _, u, hvu, huw⟩)
      · exact Or.inl hw
      · exact Or.inr ⟨u, (he u).mp hvu, huw.1⟩

theorem subset_inequality {V : Type} [Fintype V] {r : V → V → Prop}
    (hr : IsOriented r) (hb : Bad r) {v : V} {T : Finset V}
    (hT : T ⊆ firstNeighbors r v) (hmin : ¬ Bad (prune r v T)) :
    2 * T.card ≤ (closedRange r T).card := by
  classical
  have hv : (firstNeighbors (prune r v T) v).card ≤
      (secondNeighbors (prune r v T) v).card := by
    by_contra! h
    apply hmin
    intro a
    by_cases ha : a = v
    · simpa only [ha] using h
    · obtain ⟨he, hs⟩ := prune_elsewhere (r := r) ha T
      rw [he]
      exact lt_of_le_of_lt (Finset.card_le_card hs) (hb a)
  obtain ⟨he, hs⟩ := prune_at_source hr hT
  have hd : Disjoint T (secondNeighbors (prune r v T) v) := by
    refine Finset.disjoint_left.mpr fun w hw hsw => ?_
    have hw' : w ∈ firstNeighbors (prune r v T) v := by rwa [he]
    exact (memSecond.mp hsw).2.1 (memFirst.mp hw')
  rw [hs, Finset.card_union_of_disjoint hd]
  rw [he] at hv
  omega

theorem double_representatives {V : Type} [Fintype V] {r : V → V → Prop}
    {T : Finset V} (h : ∀ U ⊆ T, 2 * U.card ≤ (closedRange r U).card) :
    ∃ f : (↥T × Bool) → V, Function.Injective f ∧
      ∀ a, f a = a.1.val ∨ r a.1.val (f a) := by
  classical
  let p (a : ↥T × Bool) : V := a.1.val
  let t (a : ↥T × Bool) := Finset.univ.filter (fun w => w = p a ∨ r (p a) w)
  have hall : (∀ s : Finset (↥T × Bool), s.card ≤ (s.biUnion t).card) ↔
      ∃ f : (↥T × Bool) → V, Function.Injective f ∧ ∀ a, f a ∈ t a := by
    exact?
  have hc (s : Finset (↥T × Bool)) : s.card ≤ (s.biUnion t).card := by
    let U := s.image p
    have hu : U ⊆ T := by
      intro u hmem
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hmem
      exact a.1.property
    have hs : s.card ≤ (U ×ˢ (Finset.univ : Finset Bool)).card := by
      apply Finset.card_le_card_of_injOn (fun a : ↥T × Bool => (p a, a.2))
      · intro a ha
        exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ ha, Finset.mem_univ _⟩
      · intro a _ b _ he
        exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) (congrArg Prod.snd he)
    have hsub : closedRange r U ⊆ s.biUnion t := by
      intro w hw
      rcases memRange.mp hw with hw | ⟨u, hu', huw⟩
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hw
        exact Finset.mem_biUnion.mpr ⟨a, ha, by simp [t]⟩
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu'
        exact Finset.mem_biUnion.mpr ⟨a, ha, by simp [t, huw]⟩
    calc
      s.card ≤ (U ×ˢ (Finset.univ : Finset Bool)).card := hs
      _ = 2 * U.card := by simp [Nat.mul_comm]
      _ ≤ (closedRange r U).card := h U hu
      _ ≤ (s.biUnion t).card := Finset.card_le_card hsub
  obtain ⟨f, hf, hm⟩ := hall.mp hc
  exact ⟨f, hf, fun a => by simpa [t, p] using hm a⟩

end HallAttack
```
