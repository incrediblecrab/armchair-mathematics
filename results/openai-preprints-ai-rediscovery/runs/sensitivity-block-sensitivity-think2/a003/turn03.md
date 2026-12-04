```lean
namespace CriticalRows

def packing {I : Type} (f : (I → Bool) → Bool) (x : I → Bool)
    (G : Finset (Finset I)) : Prop :=
  (∀ A ∈ G, f (flip x A) ≠ f x) ∧
  (∀ A ∈ G, ∀ B ∈ G, A ≠ B → Disjoint A B)

private theorem shrink_family {I : Type} {f : (I → Bool) → Bool} {x : I → Bool}
    {G H : Finset (Finset I)} (hg : packing f x G) (hh : H ⊆ G) :
    packing f x H :=
  ⟨fun A hA => hg.1 A (hh hA),
   fun A hA B hB => hg.2 A (hh hA) B (hh hB)⟩

private theorem member_nonempty {I : Type} {f : (I → Bool) → Bool} {x : I → Bool}
    {G : Finset (Finset I)} (hg : packing f x G) {A : Finset I} (hA : A ∈ G) :
    A.Nonempty := by
  classical
  by_contra hn
  have he := Finset.not_nonempty_iff_eq_empty.mp hn
  have hz : flip x A = x := by funext i; simp [he, flip]
  exact hg.1 A hA (congrArg f hz)

/-- Tighten any packing without increasing its support. At every input, either
the sum of the sizes of the row-local packings is strictly below the original
packing size, or every local packing is precisely the original whole row.
In particular, splitting one row into `k ≥ 2` disjoint sensitive subblocks
forces at least `k` other rows to have completely monochromatic fibers. -/
theorem critical_row_rigidity {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) (blocks : Finset (Finset I))
    (hb : packing f x blocks) :
    ∃ (y : I → Bool) (G : Finset (Finset I)),
      packing f y G ∧ G.card = blocks.card ∧ G.biUnion id ⊆ blocks.biUnion id ∧
      ∀ (z : I → Bool) (Q : Finset I → Finset (Finset I)),
        (∀ A ∈ G, packing f z (Q A)) →
        (∀ A ∈ G, ∀ T ∈ Q A, T ⊆ A) →
        (∑ A ∈ G, (Q A).card) < G.card ∨ (∀ A ∈ G, Q A = {A}) := by
  classical
  let V := blocks.biUnion id
  let feasible := fun U : Finset I =>
    ∃ (y : I → Bool) (G : Finset (Finset I)),
      packing f y G ∧ G.card = blocks.card ∧ G.biUnion id ⊆ U
  let F := V.powerset.filter feasible
  have hV : V ∈ F := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (by rfl), x, blocks, hb, rfl, by rfl⟩
  obtain ⟨U, hU, hmin⟩ := Finset.exists_min_image F Finset.card ⟨V, hV⟩
  have hUV : U ⊆ V := Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1
  obtain ⟨y, G, hg, hgc, hGU⟩ := (Finset.mem_filter.mp hU).2
  have critical (z : I → Bool) (H : Finset (Finset I)) (hh : packing f z H)
      (hbig : blocks.card ≤ H.card) (hHU : H.biUnion id ⊆ U) :
      U ⊆ H.biUnion id := by
    obtain ⟨T, hTH, hTc⟩ := Finset.exists_subset_card_eq hbig
    have ht : T.biUnion id ⊆ H.biUnion id := by
      intro i hi
      obtain ⟨A, hA, hiA⟩ := Finset.mem_biUnion.mp hi
      exact Finset.mem_biUnion.mpr ⟨A, hTH hA, hiA⟩
    have hm : H.biUnion id ∈ F := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (hHU.trans hUV), z, T, shrink_family hh hTH, hTc, ht⟩
    have he := Finset.eq_of_subset_of_card_le hHU (hmin _ hm)
    rw [he]
  refine ⟨y, G, hg, hgc, hGU.trans hUV, ?_⟩
  intro z
  have coverage (Q : Finset I → Finset (Finset I))
      (hp : ∀ A ∈ G, packing f z (Q A))
      (hs : ∀ A ∈ G, ∀ T ∈ Q A, T ⊆ A)
      (hn : G.card ≤ ∑ A ∈ G, (Q A).card) :
      ∀ A ∈ G, ∀ i ∈ A, ∃ T ∈ Q A, i ∈ T := by
    let H := G.biUnion Q
    have hc : H.card = ∑ A ∈ G, (Q A).card := by
      apply Finset.card_biUnion
      intro A hA B hB hne
      apply Finset.disjoint_left.mpr
      intro T hTA hTB
      obtain ⟨i, hi⟩ := member_nonempty (hp A hA) hTA
      exact Finset.disjoint_left.mp (hg.2 A hA B hB hne)
        (hs A hA T hTA hi) (hs B hB T hTB hi)
    have hH : packing f z H := by
      constructor
      · intro T hT
        obtain ⟨A, hA, hTA⟩ := Finset.mem_biUnion.mp hT
        exact (hp A hA).1 T hTA
      · intro T hT S hS hne
        obtain ⟨A, hA, hTA⟩ := Finset.mem_biUnion.mp hT
        obtain ⟨B, hB, hSB⟩ := Finset.mem_biUnion.mp hS
        by_cases he : A = B
        · subst B
          exact (hp A hA).2 T hTA S hSB hne
        · exact Finset.disjoint_left.mpr fun i hiT hiS =>
            Finset.disjoint_left.mp (hg.2 A hA B hB he)
              (hs A hA T hTA hiT) (hs B hB S hSB hiS)
    have hHU : H.biUnion id ⊆ U := by
      intro i hi
      obtain ⟨T, hT, hiT⟩ := Finset.mem_biUnion.mp hi
      obtain ⟨A, hA, hTA⟩ := Finset.mem_biUnion.mp hT
      exact hGU (Finset.mem_biUnion.mpr ⟨A, hA, hs A hA T hTA hiT⟩)
    have hback := critical z H hH (hgc ▸ hc.symm ▸ hn) hHU
    intro A hA i hi
    have hiH : i ∈ H.biUnion id := hback (hGU (Finset.mem_biUnion.mpr ⟨A, hA, hi⟩))
    obtain ⟨T, hT, hiT⟩ := Finset.mem_biUnion.mp hiH
    obtain ⟨B, hB, hTB⟩ := Finset.mem_biUnion.mp hT
    by_cases he : A = B
    · subst B
      exact ⟨T, hTB, hiT⟩
    · exact False.elim (Finset.disjoint_left.mp (hg.2 A hA B hB he)
        hi (hs B hB T hTB hiT))
  intro Q hp hs
  by_cases hlt : (∑ A ∈ G, (Q A).card) < G.card
  · exact Or.inl hlt
  right
  have hcov := coverage Q hp hs (le_of_not_gt hlt)
  have hnon (A : Finset I) (hA : A ∈ G) : (Q A).Nonempty := by
    obtain ⟨i, hi⟩ := member_nonempty hg hA
    obtain ⟨T, hT, _⟩ := hcov A hA i hi
    exact ⟨T, hT⟩
  have rigid (A : Finset I) (hA : A ∈ G) (T : Finset I) (hT : T ∈ Q A) :
      T = A := by
    let R := fun B : Finset I => if B = A then {T} else Q B
    have hRQ (B : Finset I) : R B ⊆ Q B := by
      by_cases he : B = A
      · subst B
        simp [R, hT]
      · simp [R, he]
    have hsize : G.card ≤ ∑ B ∈ G, (R B).card := calc
      G.card = ∑ _B ∈ G, 1 := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro B hB
        apply Finset.card_pos.mpr
        by_cases he : B = A
        · simp [R, he]
        · simpa [R, he] using hnon B hB
    have hcover := coverage R (fun B hB => shrink_family (hp B hB) (hRQ B))
      (fun B hB S hS => hs B hB S (hRQ B hS)) hsize
    apply le_antisymm (hs A hA T hT)
    intro i hi
    obtain ⟨S, hS, hiS⟩ := hcover A hA i hi
    have he : S = T := by simpa [R] using hS
    simpa [he] using hiS
  intro A hA
  obtain ⟨T, hT⟩ := hnon A hA
  ext S
  constructor
  · exact fun hS => Finset.mem_singleton.mpr (rigid A hA S hS)
  · intro hS
    have he := Finset.mem_singleton.mp hS
    simpa only [he, rigid A hA T hT] using hT

end CriticalRows
```
