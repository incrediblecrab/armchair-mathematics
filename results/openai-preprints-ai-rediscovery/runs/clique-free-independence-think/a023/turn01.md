```lean
/-- Each axis partitions the vertices into lines. On each line, join two
vertices when their labels are adjacent in `H`. This certificate makes every
`k`-set contain an edge. `admissible` can restrict the labellings, for example
to those with a prescribed edge budget. The entropy cost counts independent
set templates of `H`, not all independent sets of `H`. -/
set_option maxHeartbeats 800000 in
theorem template_line_overlay_certificate
    {V I L A C : Type*}
    [Fintype V] [Fintype I] [Fintype L] [Fintype A] [Fintype C]
    (H : SimpleGraph A) (line : I → V → L) (T : C → Finset A)
    (a k : ℕ) (hsize : ∀ j, (T j).card ≤ a)
    (hcover : ∀ D : Finset A,
      (∀ x ∈ D, ∀ y ∈ D, ¬ H.Adj x y) → ∃ j, D ⊆ T j)
    (admissible : Finset (V → I → A))
    (hbudget :
      (Fintype.card V).choose k * Fintype.card (I × L → C) *
        ((a ^ Fintype.card I) ^ k *
          (Fintype.card (I → A)) ^ (Fintype.card V - k)) <
        admissible.card) :
    ∃ f ∈ admissible, ∀ S : Finset V, S.card = k →
      ∃ x ∈ S, ∃ y ∈ S, ∃ i : I,
        line i x = line i y ∧ H.Adj (f x i) (f y i) := by
  classical
  let cell (w : I × L → C) (v : V) : Finset (I → A) :=
    Fintype.piFinset (fun i => T (w (i, line i v)))
  let box (S : Finset V) (w : I × L → C) : Finset (V → I → A) :=
    Fintype.piFinset (fun v => if v ∈ S then cell w v else Finset.univ)
  have hc (w : I × L → C) (v : V) :
      (cell w v).card ≤ a ^ Fintype.card I := by
    calc
      _ = ∏ i : I, (T (w (i, line i v))).card := by simp [cell]
      _ ≤ ∏ _i : I, a := by
        apply Finset.prod_le_prod'
        intro i _
        exact hsize _
      _ = _ := by simp
  have hb (S : Finset V) (w : I × L → C) :
      (box S w).card ≤ (a ^ Fintype.card I) ^ S.card *
        (Fintype.card (I → A)) ^ (Fintype.card V - S.card) := by
    have hyes : (Finset.univ.filter (fun v : V => v ∈ S)) = S := by
      ext v
      simp
    have hno : (Finset.univ.filter (fun v : V => v ∉ S)) = Finset.univ \ S := by
      ext v
      simp
    calc
      _ = ∏ v : V, (if v ∈ S then cell w v else Finset.univ).card := by
        simp [box]
      _ ≤ ∏ v : V, if v ∈ S then a ^ Fintype.card I else Fintype.card (I → A) := by
        apply Finset.prod_le_prod'
        intro v _
        by_cases hv : v ∈ S
        · simpa only [if_pos hv] using hc w v
        · simp [hv]
      _ = _ := by
        rw [Finset.prod_ite, hyes, hno]
        simp [Finset.card_sdiff_of_subset (Finset.subset_univ S)]
  let sets := (Finset.univ : Finset V).powersetCard k
  let bad := sets.biUnion (fun S =>
    (Finset.univ : Finset (I × L → C)).biUnion (box S))
  let K := (a ^ Fintype.card I) ^ k *
    (Fintype.card (I → A)) ^ (Fintype.card V - k)
  have hbad : bad.card ≤
      (Fintype.card V).choose k * Fintype.card (I × L → C) * K := by
    calc
      _ ≤ ∑ S ∈ sets, ((Finset.univ : Finset (I × L → C)).biUnion (box S)).card := by
        apply Finset.card_biUnion_le
      _ ≤ ∑ _S ∈ sets, ∑ _w : I × L → C, K := by
        apply Finset.sum_le_sum
        intro S hS
        have hSk : S.card = k := (Finset.mem_powersetCard.mp hS).2
        calc
          _ ≤ ∑ w : I × L → C, (box S w).card := by apply Finset.card_biUnion_le
          _ ≤ _ := by
            apply Finset.sum_le_sum
            intro w _
            simpa only [K, hSk] using hb S w
      _ = _ := by simp [sets, Finset.card_powersetCard, nsmul_eq_mul, Nat.mul_assoc]
  obtain ⟨f, hf, hout⟩ : ∃ f ∈ admissible, f ∉ bad := by
    by_contra! hall
    exact (not_le_of_gt (hbad.trans_lt hbudget))
      (Finset.card_le_card (fun f hf => hall f hf))
  refine ⟨f, hf, ?_⟩
  intro S hSk
  by_contra hnone
  let colors (p : I × L) : Finset A :=
    (S.filter (fun v => line p.1 v = p.2)).image (fun v => f v p.1)
  have hind (p : I × L) : ∀ x ∈ colors p, ∀ y ∈ colors p, ¬ H.Adj x y := by
    intro x hx y hy hxy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨huS, hue⟩ := Finset.mem_filter.mp hu
    obtain ⟨hvS, hve⟩ := Finset.mem_filter.mp hv
    exact hnone ⟨u, huS, v, hvS, p.1, hue.trans hve.symm, hxy⟩
  choose w hw using fun p => hcover (colors p) (hind p)
  apply hout
  refine Finset.mem_biUnion.mpr ⟨S, ?_, ?_⟩
  · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hSk⟩
  · refine Finset.mem_biUnion.mpr ⟨w, Finset.mem_univ _, ?_⟩
    change f ∈ Fintype.piFinset (fun v => if v ∈ S then cell w v else Finset.univ)
    apply Fintype.mem_piFinset.mpr
    intro v
    by_cases hv : v ∈ S
    · rw [if_pos hv]
      apply Fintype.mem_piFinset.mpr
      intro i
      apply hw (i, line i v)
      exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, rfl⟩, rfl⟩
    · simp [hv]
```
