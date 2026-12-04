```lean
theorem plank_residual_mass
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {ι : Type*} [Fintype ι] (μ : Measure E) [μ.IsAddRightInvariant]
    (K Q : Set E) (hK : MeasurableSet K) (v : ι → E) (b : ι → ℝ)
    (hv : ∀ i, v i ≠ 0)
    (hfit : ∀ x ∈ Q, ∀ s : Finset ι, x + (∑ j ∈ s, v j) ∈ K) :
    μ Q ≤ μ (K \ ⋃ i, {y : E | |2 * (inner ℝ y (v i) - b i)| < ‖v i‖ ^ 2}) := by
  classical
  let w (s : Finset ι) : E := ∑ j ∈ s, v j
  let C (s : Finset ι) : Set E := K ∩ ⋂ i,
    if i ∈ s then {y : E | ‖v i‖ ^ 2 ≤ 2 * (inner ℝ y (v i) - b i)}
    else {y : E | 2 * (inner ℝ y (v i) - b i) ≤ -(‖v i‖ ^ 2)}
  have hm (s : Finset ι) : MeasurableSet (C s) := by
    apply hK.inter
    apply MeasurableSet.iInter
    intro i
    split_ifs <;> apply measurableSet_le <;> fun_prop
  have hsign (s : Finset ι) (y : E) (hy : y ∈ C s) (i : ι) :
      (i ∈ s → ‖v i‖ ^ 2 ≤ 2 * (inner ℝ y (v i) - b i)) ∧
      (i ∉ s → 2 * (inner ℝ y (v i) - b i) ≤ -(‖v i‖ ^ 2)) := by
    have H := Set.mem_iInter.mp hy.2 i
    constructor
    · intro hi
      simpa only [if_pos hi, Set.mem_setOf_eq] using H
    · intro hi
      simpa only [if_neg hi, Set.mem_setOf_eq] using H
  have hd : Pairwise (fun s t : Finset ι => Disjoint (C s) (C t)) := by
    intro s t hst
    apply Set.disjoint_left.mpr
    intro y hs ht
    apply hst
    ext i
    have H := hsign s y hs i
    have J := hsign t y ht i
    have hp := pow_pos (norm_pos_iff.mpr (hv i)) 2
    constructor
    · intro hi
      by_contra hn
      linarith only [H.1 hi, J.2 hn, hp]
    · intro hi
      by_contra hn
      linarith only [J.1 hi, H.2 hn, hp]
  have hcov : Q ⊆ ⋃ s : Finset ι, (fun x : E => x + w s) ⁻¹' C s := by
    intro x hx
    let energy (s : Finset ι) := ‖x + w s‖ ^ 2 - 2 * (∑ j ∈ s, b j)
    obtain ⟨s, _, hs⟩ := Finset.exists_max_image
      (Finset.univ : Finset (Finset ι)) energy Finset.univ_nonempty
    apply Set.mem_iUnion.mpr
    refine ⟨s, hfit x hx s, Set.mem_iInter.mpr ?_⟩
    intro i
    by_cases hi : i ∈ s
    · rw [if_pos hi]
      change ‖v i‖ ^ 2 ≤ 2 * (inner ℝ (x + w s) (v i) - b i)
      have he : x + w (s.erase i) = (x + w s) - v i := by
        apply eq_sub_iff_add_eq.mpr
        simpa only [w, add_assoc] using
          congrArg (fun z : E => x + z) (Finset.sum_erase_add s v hi)
      have H := hs (s.erase i) (Finset.mem_univ _)
      dsimp only [energy] at H
      rw [he, norm_sub_sq_real] at H
      linarith only [H, Finset.sum_erase_add s b hi]
    · rw [if_neg hi]
      change 2 * (inner ℝ (x + w s) (v i) - b i) ≤ -(‖v i‖ ^ 2)
      have he : x + w (insert i s) = (x + w s) + v i := by
        simp only [w, Finset.sum_insert hi]
        abel
      have H := hs (insert i s) (Finset.mem_univ _)
      dsimp only [energy] at H
      rw [he, norm_add_sq_real, Finset.sum_insert hi] at H
      linarith only [H]
  have hsafe : (⋃ s : Finset ι, C s) ⊆
      K \ ⋃ i, {y : E | |2 * (inner ℝ y (v i) - b i)| < ‖v i‖ ^ 2} := by
    intro y hy
    obtain ⟨s, hs⟩ := Set.mem_iUnion.mp hy
    refine ⟨hs.1, ?_⟩
    intro h
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
    change |2 * (inner ℝ y (v i) - b i)| < ‖v i‖ ^ 2 at hi
    obtain ⟨hl, hu⟩ := abs_lt.mp hi
    by_cases hmem : i ∈ s
    · exact (not_lt_of_ge ((hsign s y hs i).1 hmem)) hu
    · exact (not_lt_of_ge ((hsign s y hs i).2 hmem)) hl
  calc
    μ Q ≤ μ (⋃ s : Finset ι, (fun x : E => x + w s) ⁻¹' C s) := measure_mono hcov
    _ ≤ ∑' s : Finset ι, μ ((fun x : E => x + w s) ⁻¹' C s) := measure_iUnion_le _
    _ = ∑' s : Finset ι, μ (C s) := by
      apply tsum_congr
      intro s
      have ht : MeasurePreserving (fun x : E => x + w s) μ μ := by
        first
        | exact measurePreserving_add_right μ (w s)
        | exact measurePreserving_add_right (μ := μ) (w s)
        | exact?
      rw [← Measure.map_apply ht.measurable (hm s), ht.map_eq]
    _ = μ (⋃ s : Finset ι, C s) := (measure_iUnion hd hm).symm
    _ ≤ _ := measure_mono hsafe

/-- If each plank-width vector is a fraction `a i` of a chord of a convex
section `K`, its uncovered part has at least the mass of a translated copy
of `K` scaled by `1 - ∑ i, a i`. The chord endpoints may be different for
every plank. -/
theorem plank_residual_homothet
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {ι : Type*} [Fintype ι] (μ : Measure E) [μ.IsAddRightInvariant]
    (K : Set E) (hK : MeasurableSet K) (hc : Convex ℝ K)
    (v : ι → E) (b a : ι → ℝ) (p q : ι → E)
    (hv : ∀ i, v i ≠ 0) (ha : ∀ i, 0 ≤ a i) (hs : ∑ i, a i ≤ 1)
    (hp : ∀ i, p i ∈ K) (hq : ∀ i, q i ∈ K)
    (hchord : ∀ i, v i = a i • (q i - p i)) :
    μ ((fun x : E => (1 - ∑ i, a i) • x + ∑ i, a i • p i) '' K) ≤
      μ (K \ ⋃ i, {y : E | |2 * (inner ℝ y (v i) - b i)| < ‖v i‖ ^ 2}) := by
  classical
  apply plank_residual_mass μ K _ hK v b hv
  rintro _ ⟨x, hx, rfl⟩ s
  let z (i : ι) : E := if i ∈ s then q i else p i
  let W : Option ι → ℝ
    | none => 1 - ∑ i, a i
    | some i => a i
  let Z : Option ι → E
    | none => x
    | some i => z i
  have hW : ∀ j ∈ (Finset.univ : Finset (Option ι)), 0 ≤ W j := by
    intro j _
    cases j with
    | none => exact sub_nonneg.mpr hs
    | some i => exact ha i
  have hW₁ : (∑ j, W j) = 1 := by
    simp [Fintype.sum_option, W]
  have hZ : ∀ j ∈ (Finset.univ : Finset (Option ι)), Z j ∈ K := by
    intro j _
    cases j with
    | none => exact hx
    | some i =>
      by_cases hi : i ∈ s
      · simpa [Z, z, hi] using hq i
      · simpa [Z, z, hi] using hp i
  have H : (∑ j, W j • Z j) ∈ K := hc.sum_mem hW hW₁ hZ
  rw [Fintype.sum_option] at H
  change (1 - ∑ i, a i) • x + ∑ i, a i • z i ∈ K at H
  have he : (∑ i, a i • z i) = (∑ i, a i • p i) + ∑ i ∈ s, v i := by
    calc
      _ = ∑ i, (a i • p i + (if i ∈ s then v i else 0)) := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : i ∈ s
        · simp only [z, if_pos hi, hchord i, smul_sub]
          abel
        · simp [z, hi]
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter]
        simp
  rw [he, ← add_assoc] at H
  exact H
```
