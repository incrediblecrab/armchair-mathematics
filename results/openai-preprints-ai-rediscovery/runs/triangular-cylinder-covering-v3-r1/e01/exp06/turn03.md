```lean
theorem compactCountableUnion_measurable {S : Set Space} (hS : IsSigmaCompact S) :
    MeasurableSet S := by
  obtain ⟨A, hA, hU⟩ := hS
  first
  | rw [← hU]
  | rw [hU]
  exact MeasurableSet.iUnion fun n => (hA n).isClosed.measurableSet

theorem openSubset_sigmaCompact {U : Set Space} (hU : IsOpen U) : IsSigmaCompact U := by
  letI : LocallyCompactSpace U := by
    first | exact hU.locallyCompactSpace | exact?
  have h : IsSigmaCompact (Set.univ : Set U) := by exact?
  have him := IsSigmaCompact.image (f := ((↑) : U → Space)) continuous_subtype_val h
  simpa using him

theorem compact_diff_closed_sigmaCompact {K F : Set Space} (hK : IsCompact K)
    (hF : IsClosed F) : IsSigmaCompact (K \ F) := by
  obtain ⟨A, hA, hU⟩ := openSubset_sigmaCompact hF.isOpen_compl
  refine ⟨fun n => K ∩ A n, fun n => hK.inter_right (hA n).isClosed, ?_⟩
  first
  | simpa only [← Set.inter_iUnion, hU, Set.diff_eq] 
  | simp only [← Set.inter_iUnion, ← hU, Set.diff_eq]

theorem projected_residual_measurable {K F : Set Space} (hK : IsCompact K)
    (hF : IsClosed F) (u : Space) : MeasurableSet (projection u '' (K \ F)) := by
  have hc : Continuous (projection u) := by unfold projection; fun_prop
  exact compactCountableUnion_measurable
    (IsSigmaCompact.image hc (compact_diff_closed_sigmaCompact hK hF))

#check IsOpen.isOpenEmbedding_subtypeVal
#check IsOpenEmbedding.locallyCompactSpace
#check isSigmaCompact_univ
#check isCompact_iff_compactSpace
#check isSigmaCompact_iff_sigmaCompactSpace
#check Isometry.measureHausdorffMeasure_image
#check Isometry.euclideanHausdorffMeasure_image
#check Measure.euclideanHausdorffMeasure_eq_volume
#check IsCompact.measure_lt_top
#check Submodule.finrank_orthogonal_add_finrank
#check Submodule.finrank_orthogonal_span_singleton
#check Set.Finite.isClosed_biUnion
#check isClosed_iUnion_of_finite
```
