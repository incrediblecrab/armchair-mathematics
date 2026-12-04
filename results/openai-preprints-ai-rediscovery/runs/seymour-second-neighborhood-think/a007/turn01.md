```lean
/-- A counterexample search with independent integer capacities on the arcs.
For a fixed oriented support these are linear inequalities: `T i j` must
dominate `A i j` and each `A k j` with `i → k`. The construction makes
all these sets prefixes of the same fiber, so their union costs only their
maximum, not their sum. A concrete feasible pair `A,T` is still needed. -/
theorem notP_of_prefix_capacities {I : Type} [Fintype I] [Nonempty I]
    (A T : I → I → ℕ)
    (anti : ∀ i j, 0 < A i j → A j i = 0)
    (direct : ∀ i j, A i j ≤ T i j)
    (step : ∀ i k j, 0 < A i k → A k j ≤ T i j)
    (gap : ∀ i, (∑ j, T i j) < 2 * (∑ j, A i j)) : ¬ P := by
  classical
  let U := Σ _ : I, ℕ
  let box (f : I → ℕ) : Finset U :=
    Finset.univ.sigma fun j => Finset.range (f j)
  have mem_box (f : I → ℕ) (z : U) : z ∈ box f ↔ z.2 < f z.1 := by
    obtain ⟨j, n⟩ := z
    simp [box]
  have card_box (f : I → ℕ) : (box f).card = ∑ j, f j := by
    simp [box, Finset.card_sigma]

  let room : Finset U :=
    box (fun _ => 1) ∪ Finset.univ.biUnion (fun i : I => box (A i))
  have fits (i : I) : box (A i) ⊆ room := by
    intro z hz
    exact Finset.mem_union.mpr (Or.inr
      (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hz⟩))
  let W := ↥room
  letI : Nonempty W := by
    let z : U := ⟨Classical.choice (inferInstance : Nonempty I), 0⟩
    have hz : z ∈ box (fun _ => 1) := (mem_box _ z).mpr Nat.zero_lt_one
    exact ⟨⟨z, Finset.mem_union.mpr (Or.inl hz)⟩⟩
  let e : W ↪ U := ⟨fun z => z.val, fun _ _ h => Subtype.ext h⟩
  let R (a b : W) : Prop := b.val.2 < A a.val.1 b.val.1
  have active {a b : W} (h : R a b) : 0 < A a.val.1 b.val.1 :=
    lt_of_le_of_lt (Nat.zero_le b.val.2) h
  have oriented : IsOriented R := by
    constructor
    · intro a ha
      exact (active ha).ne' (anti _ _ (active ha))
    · intro a b hab hba
      exact (active hba).ne' (anti _ _ (active hab))

  have first_image (a : W) : (firstNeighbors R a).map e = box (A a.val.1) := by
    apply Finset.ext
    intro z
    constructor
    · intro hz
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hz
      have hab : R a b := by simpa [firstNeighbors] using hb
      exact (mem_box _ _).mpr hab
    · intro hz
      let b : W := ⟨z, fits a.val.1 hz⟩
      have hab : R a b := (mem_box _ z).mp hz
      exact Finset.mem_map.mpr ⟨b, by simpa [firstNeighbors] using hab, rfl⟩
  have ball_image (a : W) :
      (firstNeighbors R a ∪ secondNeighbors R a).map e ⊆ box (T a.val.1) := by
    intro z hz
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hz
    apply (mem_box _ _).mpr
    rcases Finset.mem_union.mp hb with hf | hs
    · have hab : R a b := by simpa [firstNeighbors] using hf
      exact lt_of_lt_of_le hab (direct _ _)
    · simp only [secondNeighbors, Finset.mem_filter, Finset.mem_univ, true_and] at hs
      obtain ⟨_, _, c, hac, hcb⟩ := hs
      exact lt_of_lt_of_le hcb (step a.val.1 c.val.1 b.val.1 (active hac))

  intro hp
  obtain ⟨a, hgood⟩ := hp W R oriented
  have dis : Disjoint (firstNeighbors R a) (secondNeighbors R a) := by
    apply Finset.disjoint_left.mpr
    intro b hf hs
    simp only [firstNeighbors, Finset.mem_filter, Finset.mem_univ, true_and] at hf
    simp only [secondNeighbors, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    exact hs.2.1 hf
  have bound := Finset.card_le_card (ball_image a)
  rw [Finset.card_map, Finset.card_union_of_disjoint dis, card_box] at bound
  have count : (firstNeighbors R a).card = ∑ j, A a.val.1 j := by
    simpa only [Finset.card_map, card_box] using
      congrArg (fun s : Finset U => s.card) (first_image a)
  have hgap := gap a.val.1
  omega
```
