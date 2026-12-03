```lean
theorem edgeFiber_capacity {l d : ℝ} (hl : 0 ≤ l) (hld : l ≤ d)
    {F G : Set ℝ} (hF : F ⊆ Icc 0 l)
    (hG : ∀ t ∈ G, t ≤ d / 2 ∧ l - t ≤ d / 2) :
    volume F + volume G ≤ ENNReal.ofReal d := by
  have hG' : G ⊆ Icc (l - d / 2) (d / 2) := by
    intro t ht
    obtain ⟨h₁, h₂⟩ := hG t ht
    exact ⟨by linarith, h₁⟩
  calc
    volume F + volume G ≤ volume (Icc (0 : ℝ) l) +
        volume (Icc (l - d / 2) (d / 2)) :=
      add_le_add (measure_mono hF) (measure_mono hG')
    _ = ENNReal.ofReal d := by
      simp only [Real.volume_Icc, sub_zero]
      rw [← ENNReal.ofReal_add hl (by linarith)]
      congr 1
      ring

noncomputable def edgeTet (b : AffineBasis (Fin 4) ℝ Space) : Set Space :=
  convexHull ℝ (range b)

noncomputable def edgeCore (b : AffineBasis (Fin 4) ℝ Space) : Set Space :=
  {x ∈ edgeTet b | ∀ i, b.coord i x ≤ 1 / 2}

/-- All of a tetrahedron outside the central core is accounted for by four
half-size copies. The copies are expressed as preimages to use Haar scaling. -/
theorem edgeTet_subset_core_union (b : AffineBasis (Fin 4) ℝ Space) :
    edgeTet b ⊆ edgeCore b ∪ ⋃ i, (fun x : Space => (2 : ℝ) • x - b i) ⁻¹' edgeTet b := by
  classical
  intro x hx
  by_cases hc : ∀ i, b.coord i x ≤ 1 / 2
  · exact Or.inl ⟨hx, hc⟩
  · push_neg at hc
    obtain ⟨i, hi⟩ := hc
    refine Or.inr (mem_iUnion.mpr ⟨i, ?_⟩)
    change (2 : ℝ) • x - b i ∈ convexHull ℝ (range b)
    rw [b.convexHull_eq_nonneg_coord]
    change ∀ j, 0 ≤ b.coord j ((2 : ℝ) • x - b i)
    intro j
    have H : b.coord j ((2 : ℝ) • x - b i) =
        2 * b.coord j x - b.coord j (b i) := by
      have h := (b.coord j).map_lineMap (b i) x (2 : ℝ)
      simpa [AffineMap.lineMap_apply_module, two_smul, sub_eq_add_neg, add_comm,
        add_left_comm, add_assoc, two_mul] using h
    rw [H]
    have hn : ∀ k, 0 ≤ b.coord k x := by
      simpa [edgeTet, b.convexHull_eq_nonneg_coord] using hx
    by_cases hij : i = j
    · subst j
      simp only [AffineBasis.coord_apply_same]
      linarith
    · have hzero : b.coord j (b i) = 0 := by simp [hij, Ne.symm hij]
      rw [hzero]
      linarith [hn j]

theorem edgeTet_corner_volume (b : AffineBasis (Fin 4) ℝ Space) (i : Fin 4) :
    volume ((fun x : Space => (2 : ℝ) • x - b i) ⁻¹' edgeTet b) =
      ENNReal.ofReal (1 / 8) * volume (edgeTet b) := by
  change volume ((fun x : Space => (2 : ℝ) • x) ⁻¹'
    ((fun y : Space => y + -b i) ⁻¹' edgeTet b)) = _
  rw [Measure.addHaar_preimage_smul volume (by norm_num : (2 : ℝ) ≠ 0),
    measure_preimage_add_right]
  congr 2
  norm_num [Space]

#check AffineBasis.sum_coord_apply_eq_one
#check AffineBasis.coord_apply
#check AffineMap.map_lineMap
#check AffineMap.lineMap_apply_module
#check AffineMap.map_vadd
#check AffineMap.linearMap_vsub
#check finrank_euclideanSpace
#check MeasureTheory.Measure.euclideanHausdorffMeasure
#check MeasureTheory.Measure.euclideanHausdorffMeasure_eq_volume
#check MeasureTheory.Measure.prod_apply
#check LinearIsometryEquiv.measurePreserving
#check Submodule.orthogonalDecomposition
#check Isometry.measurePreserving_euclideanHausdorffMeasure
```
