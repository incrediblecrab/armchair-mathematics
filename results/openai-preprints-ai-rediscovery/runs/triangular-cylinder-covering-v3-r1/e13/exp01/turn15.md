```lean
open scoped ENNReal Pointwise

-- Cut a planar union of boxes along every box wall. A sign pattern is
-- assigned its entire cell or the empty set; boundary points are not lost.
theorem mesh_disjoint_convex_atoms
    {E ι : Type*} [AddCommGroup E] [Module ℝ E] [MeasurableSpace E] [Fintype ι]
    (μ : Measure E) (sign : E → ι → Bool) (U : Set E)
    (hc : ∀ i b, Convex ℝ {x | sign x i = b})
    (hm : ∀ i b, MeasurableSet {x | sign x i = b})
    (hs : ∀ x ∈ U, ∀ y, sign x = sign y → y ∈ U) :
    ∃ C : (ι → Bool) → Set E,
      (∀ k, Convex ℝ (C k) ∧ MeasurableSet (C k)) ∧
      (⋃ k, C k) = U ∧ ∑ k, μ (C k) = μ U := by
  classical
  let A (k : ι → Bool) : Set E := ⋂ i, {x | sign x i = k i}
  have hA (k : ι → Bool) (x : E) : x ∈ A k ↔ sign x = k := by
    constructor
    · exact fun h => funext (Set.mem_iInter.mp h)
    · exact fun h => Set.mem_iInter.mpr fun i => congrFun h i
  let C (k : ι → Bool) := if (A k ∩ U).Nonempty then A k else ∅
  have H (k) : Convex ℝ (C k) ∧ MeasurableSet (C k) := by
    dsimp only [C]
    split_ifs
    · exact ⟨convex_iInter fun i => hc i (k i), MeasurableSet.iInter fun i => hm i (k i)⟩
    · exact ⟨convex_empty, MeasurableSet.empty⟩
  have hmem (k) (x : E) : x ∈ C k ↔ sign x = k ∧ x ∈ U := by
    constructor
    · intro hx
      by_cases h : (A k ∩ U).Nonempty
      · obtain ⟨y, hy, hyU⟩ := h
        have hx' : sign x = k := (hA k x).mp (by simpa [C,h] using hx)
        exact ⟨hx', hs y hyU x (((hA k y).mp hy).trans hx'.symm)⟩
      · simpa [C,h] using hx
    · rintro ⟨he,hx⟩
      have ha := (hA k x).mpr he
      have h : (A k ∩ U).Nonempty := ⟨x, ha, hx⟩
      simpa only [C, if_pos h] using ha
  have hU : (⋃ k, C k) = U := by
    ext x
    simp only [Set.mem_iUnion, hmem]
    exact ⟨fun ⟨k, _, hx⟩ => hx, fun hx => ⟨sign x, rfl, hx⟩⟩
  have hdis : Pairwise (Disjoint on C) := by
    intro k l hkl
    exact Set.disjoint_left.mpr fun x hk hl =>
      hkl (((hmem k x).mp hk).1.symm.trans ((hmem l x).mp hl).1)
  refine ⟨C,H,hU,?_⟩
  rw [← hU, measure_iUnion hdis (fun k => (H k).2), tsum_fintype]

-- This lets neighboring half-open atoms be enlarged independently to
-- genuine open convex cylinders for Lebesgue-number mesh refinement.
theorem mesh_convex_outer
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {C : Set E} (hc : Convex ℝ C) (hb : Bornology.IsBounded C)
    {r : ℝ≥0∞} (hr : volume C < r) :
    ∃ W : Set E, C ⊆ W ∧ IsOpen W ∧ Convex ℝ W ∧ volume W < r := by
  classical
  have hnull : volume (frontier C) = 0 := by
    first | exact hc.addHaar_frontier volume | exact hc.addHaar_frontier | exact?
  have hsub : closure C ⊆ C ∪ frontier C := by
    intro x hx
    by_cases h : x ∈ C
    · exact Or.inl h
    · exact Or.inr ⟨hx, fun hi => h (interior_subset hi)⟩
  have hlim : volume (closure C) < r := by
    have H := (measure_mono (μ := volume) hsub).trans (measure_union_le C (frontier C))
    rw [hnull, add_zero] at H
    exact H.trans_lt hr
  obtain ⟨O, hO, ho, hp⟩ := (closure C).exists_isOpen_lt_of_lt volume hlim
  have hK : IsCompact (closure C) := by
    first | exact hb.isCompact_closure | exact isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure,hb.closure⟩
  have hcov : closure C ⊆ ⋃ _ : Unit, O := by simpa using hO
  obtain ⟨ε, hε, hball⟩ := lebesgue_number_lemma_of_metric hK (fun _ : Unit => ho) hcov
  let W := closure C + Metric.ball (0 : E) ε
  have hW : W ⊆ O := by
    rintro z ⟨x,hx,y,hy,rfl⟩
    obtain ⟨i,hi⟩ := hball x hx
    apply hi
    simpa [Metric.mem_ball, dist_eq_norm] using hy
  refine ⟨W, ?_, ?_, hc.closure.add (convex_ball _ _), (measure_mono hW).trans_lt hp⟩
  · intro x hx
    exact ⟨x, subset_closure hx, 0, Metric.mem_ball_self hε, add_zero x⟩
  · first | exact Metric.isOpen_ball.add_left | exact IsOpen.add_left Metric.isOpen_ball | exact?
```
