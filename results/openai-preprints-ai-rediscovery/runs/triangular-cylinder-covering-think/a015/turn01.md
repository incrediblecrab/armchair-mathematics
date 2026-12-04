```lean
open scoped ENNReal in
/-- After fixing the tilted cylinders, suppose the holes at height `t` are the
rectangles `Xᵢ(t) × Yᵢ(t)`. The cheapest two-rail completion is attained by
measurable bases, simultaneously at every height. Its slice price is computed
by trying the finite masks: buy the union of the selected X sections and the
union of the complementary Y sections. The rectangles need not be disjoint. -/
theorem twoRail_exact_mask_completion {n : ℕ}
    (X Y : Fin n → Set (ℝ × ℝ))
    (hX : ∀ i, MeasurableSet (X i)) (hY : ∀ i, MeasurableSet (Y i)) :
    ∃ B C : Set (ℝ × ℝ), MeasurableSet B ∧ MeasurableSet C ∧
      ∀ t : ℝ,
        (∃ s : Finset (Fin n),
          Prod.mk t ⁻¹' B = Prod.mk t ⁻¹' (⋃ i ∈ s, X i) ∧
          Prod.mk t ⁻¹' C = Prod.mk t ⁻¹' (⋃ i ∈ sᶜ, Y i)) ∧
        ∀ U V : Set ℝ,
          (∀ (i : Fin n) (x y : ℝ), (t, x) ∈ X i → (t, y) ∈ Y i →
            x ∈ U ∨ y ∈ V) →
          volume (Prod.mk t ⁻¹' B) + volume (Prod.mk t ⁻¹' C) ≤
            volume U + volume V := by
  classical
  let sec (t : ℝ) (Z : Set (ℝ × ℝ)) : Set ℝ := Prod.mk t ⁻¹' Z
  let A (s : Finset (Fin n)) : Set (ℝ × ℝ) := ⋃ i ∈ s, X i
  let D (s : Finset (Fin n)) : Set (ℝ × ℝ) := ⋃ i ∈ sᶜ, Y i
  let price (B C : Set (ℝ × ℝ)) (t : ℝ) : ℝ≥0∞ :=
    volume (sec t B) + volume (sec t C)
  have hA (s : Finset (Fin n)) : MeasurableSet (A s) :=
    MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => hX i
  have hD (s : Finset (Fin n)) : MeasurableSet (D s) :=
    MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => hY i
  have hsec (Z : Set (ℝ × ℝ)) (hZ : MeasurableSet Z) :
      Measurable (fun t : ℝ => volume (sec t Z)) := by
    change Measurable (fun t : ℝ => (volume : Measure ℝ) (Prod.mk t ⁻¹' Z))
    first
    | exact measurable_measure_prodMk_left hZ
    | exact measurable_measure_prodMk_left (volume : Measure ℝ) hZ
    | exact?
  have hp (B C : Set (ℝ × ℝ)) (hB : MeasurableSet B) (hC : MeasurableSet C) :
      Measurable (price B C) := (hsec B hB).add (hsec C hC)
  have select (S : Finset (Finset (Fin n))) :
      ∃ B C : Set (ℝ × ℝ), MeasurableSet B ∧ MeasurableSet C ∧
        ∀ t : ℝ,
          (∃ s : Finset (Fin n), sec t B = sec t (A s) ∧ sec t C = sec t (D s)) ∧
          ∀ s ∈ S, price B C t ≤ price (A s) (D s) t := by
    induction S using Finset.induction_on with
    | empty =>
      exact ⟨A ∅, D ∅, hA ∅, hD ∅, fun t => ⟨⟨∅, rfl, rfl⟩, by simp⟩⟩
    | @insert s S _ ih =>
      obtain ⟨B, C, hB, hC, hbest⟩ := ih
      let g : Set ℝ := {t | price (A s) (D s) t ≤ price B C t}
      have hg : MeasurableSet g :=
        measurableSet_le (hp _ _ (hA s) (hD s)) (hp B C hB hC)
      let mix (Z W : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
        ((Prod.fst ⁻¹' g) ∩ Z) ∪ ((Prod.fst ⁻¹' gᶜ) ∩ W)
      have hm (Z W : Set (ℝ × ℝ)) (hZ : MeasurableSet Z) (hW : MeasurableSet W) :
          MeasurableSet (mix Z W) :=
        ((measurable_fst hg).inter hZ).union ((measurable_fst hg.compl).inter hW)
      have hs (t : ℝ) (Z W : Set (ℝ × ℝ)) :
          sec t (mix Z W) = if t ∈ g then sec t Z else sec t W := by
        ext x
        by_cases ht : t ∈ g <;> simp [sec, mix, ht]
      refine ⟨mix (A s) B, mix (D s) C, hm _ _ (hA s) hB, hm _ _ (hD s) hC, ?_⟩
      intro t
      obtain ⟨hshape, hmin⟩ := hbest t
      by_cases ht : t ∈ g
      · have hle : price (A s) (D s) t ≤ price B C t := ht
        simp only [price, hs, if_pos ht]
        refine ⟨⟨s, rfl, rfl⟩, ?_⟩
        intro r hr
        rcases Finset.mem_insert.mp hr with rfl | hr
        · exact le_rfl
        · exact hle.trans (hmin r hr)
      · have hn : ¬ price (A s) (D s) t ≤ price B C t := ht
        simp only [price, hs, if_neg ht]
        refine ⟨hshape, ?_⟩
        intro r hr
        rcases Finset.mem_insert.mp hr with rfl | hr
        · exact (lt_of_not_ge hn).le
        · exact hmin r hr
  obtain ⟨B, C, hB, hC, hbest⟩ := select Finset.univ
  refine ⟨B, C, hB, hC, ?_⟩
  intro t
  obtain ⟨hshape, hmin⟩ := hbest t
  refine ⟨hshape, ?_⟩
  intro U V hcover
  let r := Finset.univ.filter (fun i : Fin n => sec t (X i) ⊆ U)
  have hrow : sec t (A r) ⊆ U := by
    intro x hx
    change (t, x) ∈ (⋃ i ∈ r, X i) at hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨hir, hx⟩ := Set.mem_iUnion.mp hi
    have hsub : sec t (X i) ⊆ U := (Finset.mem_filter.mp hir).2
    exact hsub hx
  have hcol : sec t (D r) ⊆ V := by
    intro y hy
    change (t, y) ∈ (⋃ i ∈ rᶜ, Y i) at hy
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy
    obtain ⟨hir, hy⟩ := Set.mem_iUnion.mp hi
    have hn : ¬ sec t (X i) ⊆ U := by
      intro hsub
      exact (Finset.mem_compl.mp hir)
        (show i ∈ r from Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub⟩)
    obtain ⟨x, hx, hxU⟩ := Set.not_subset.mp hn
    exact (hcover i x y hx hy).resolve_left hxU
  exact (hmin r (Finset.mem_univ r)).trans
    (add_le_add (measure_mono hrow) (measure_mono hcol))
```
