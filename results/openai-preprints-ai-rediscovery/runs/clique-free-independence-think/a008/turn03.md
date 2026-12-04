```lean
/-- Reserve `M` as distinct witnesses for the first independent batch `R`.
A second independent batch can be assigned injectively without reusing `M`.
Every assignment is an actual edge to a fresh blocker or to a vertex of `R`,
except for at most `|B| - |R|` slots, where `B` is the blocker union of `R`.
In particular, when the first batch is Hall-tight there are no exceptions. -/
theorem reserved_batch_blocker_matching
    {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (I R A : Finset V)
    (hi : G.IsIndepSet (I : Set V))
    (hm : ∀ J : Finset V, G.IsIndepSet (J : Set V) → J.card ≤ I.card)
    (hr : G.IsIndepSet (R : Set V)) (ha : G.IsIndepSet (A : Set V))
    (hir : Disjoint I R) (haIR : Disjoint A (I ∪ R)) :
    let B := R.biUnion (fun y => I.filter (G.Adj y))
    ∀ M ⊆ B, M.card = R.card →
      ∃ f : ↥A ↪ V, ∀ a,
        f a ∈ B \ M ∨
          (f a ∈ (I \ B) ∪ R ∧ G.Adj a.val (f a)) := by
  classical
  let B := R.biUnion (fun y => I.filter (G.Adj y))
  intro M hMB hsize
  let J := (I \ B) ∪ R
  let D := B \ M
  have hBI : B ⊆ I := by
    intro z hz
    obtain ⟨y, _, hy⟩ := Finset.mem_biUnion.mp hz
    exact (Finset.mem_filter.mp hy).1
  have hsep {x y : V} (hx : x ∈ I \ B) (hy : y ∈ R) : ¬ G.Adj x y := by
    intro h
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_biUnion.mpr
      ⟨y, hy, Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hx).1, h.symm⟩⟩)
  have hj : G.IsIndepSet (J : Set V) := by
    intro x hx y hy hne
    rcases Finset.mem_union.mp hx with hx | hx <;>
      rcases Finset.mem_union.mp hy with hy | hy
    · exact hi (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hy).1 hne
    · exact hsep hx hy
    · exact fun h => hsep hy hx h.symm
    · exact hr hx hy hne
  have hJR : Disjoint (I \ B) R := Finset.disjoint_left.mpr
    (fun _ hx hy => Finset.disjoint_left.mp hir (Finset.mem_sdiff.mp hx).1 hy)
  have hJD : Disjoint J D := by
    apply Finset.disjoint_left.mpr
    intro z hz hd
    rcases Finset.mem_union.mp hz with hz | hz
    · exact (Finset.mem_sdiff.mp hz).2 (Finset.mem_sdiff.mp hd).1
    · exact Finset.disjoint_left.mp hir (hBI (Finset.mem_sdiff.mp hd).1) hz
  have hcap : I.card = J.card + D.card := by
    change I.card = ((I \ B) ∪ R).card + (B \ M).card
    rw [Finset.card_union_of_disjoint hJR, Finset.card_sdiff_of_subset hBI,
      Finset.card_sdiff_of_subset hMB]
    have := Finset.card_le_card hBI
    have := Finset.card_le_card hMB
    omega
  have hJsub : J ⊆ I ∪ R := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mp hz).1
    · exact Finset.mem_union_right _ hz
  let inc : ↥A ↪ V := ⟨Subtype.val, fun _ _ h => Subtype.ext h⟩
  let N := fun a : ↥A => J.filter (G.Adj a.val)
  let L := fun a : ↥A => N a ∪ D
  have hall (S : Finset ↥A) : S.card ≤ (S.biUnion L).card := by
    rcases S.eq_empty_or_nonempty with hs | ⟨b, hb⟩
    · simp [hs]
    let W := S.map inc
    let C := S.biUnion N
    have hWA : W ⊆ A := by
      intro x hx
      obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx
      exact a.property
    have hCJ : C ⊆ J := by
      intro z hz
      obtain ⟨a, _, h⟩ := Finset.mem_biUnion.mp hz
      exact (Finset.mem_filter.mp h).1
    have hd : Disjoint W (J \ C) := Finset.disjoint_left.mpr
      (fun _ hx hy => Finset.disjoint_left.mp haIR (hWA hx)
        (hJsub (Finset.mem_sdiff.mp hy).1))
    have cross {x y : V} (hx : x ∈ W) (hy : y ∈ J \ C) : ¬ G.Adj x y := by
      obtain ⟨a, has, rfl⟩ := Finset.mem_map.mp hx
      intro h
      exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_biUnion.mpr
        ⟨a, has, Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hy).1, h⟩⟩)
    have hnew : G.IsIndepSet ((W ∪ (J \ C) : Finset V) : Set V) := by
      intro x hx y hy hne
      rcases Finset.mem_union.mp hx with hx | hx <;>
        rcases Finset.mem_union.mp hy with hy | hy
      · exact ha (hWA hx) (hWA hy) hne
      · exact cross hx hy
      · exact fun h => cross hy hx h.symm
      · exact hj (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hy).1 hne
    have hc := hm _ hnew
    rw [Finset.card_union_of_disjoint hd, Finset.card_sdiff_of_subset hCJ] at hc
    have hw : W.card = S.card := by simp [W]
    have hle := Finset.card_le_card hCJ
    have hdef : S.card ≤ C.card + D.card := by omega
    have hCD : Disjoint C D := Finset.disjoint_left.mpr
      (fun _ hx hy => Finset.disjoint_left.mp hJD (hCJ hx) hy)
    have hsub : C ∪ D ⊆ S.biUnion L := by
      intro z hz
      rcases Finset.mem_union.mp hz with hz | hz
      · obtain ⟨a, has, hn⟩ := Finset.mem_biUnion.mp hz
        exact Finset.mem_biUnion.mpr ⟨a, has, Finset.mem_union_left _ hn⟩
      · exact Finset.mem_biUnion.mpr ⟨b, hb, Finset.mem_union_right _ hz⟩
    exact hdef.trans (by
      rw [← Finset.card_union_of_disjoint hCD]
      exact Finset.card_le_card hsub)
  obtain ⟨f, hf, hfL⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' L).mp hall
  refine ⟨⟨f, hf⟩, fun a => ?_⟩
  rcases Finset.mem_union.mp (hfL a) with hn | hd
  · exact Or.inr (Finset.mem_filter.mp hn)
  · exact Or.inl hd
```
