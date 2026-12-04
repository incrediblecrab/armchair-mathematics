```lean
-- Normalize an oblique plane chart by its own Haar measure. Its scale
-- need not be computed if both the cell and the tetrahedron use it.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    Measure.euclideanHausdorffMeasure (Module.finrank ℝ E) = (volume : Measure E) := by
  exact?

example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (e : E →ₗᵢ[ℝ] Space) (S : Set E) :
    Measure.euclideanHausdorffMeasure 2 (e '' S) =
      Measure.euclideanHausdorffMeasure 2 S :=
  e.isometry.euclideanHausdorffMeasure_image S

example (μ : Measure (ℝ × ℝ)) [μ.IsAddHaarMeasure] :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ μ = c • volume := by
  exact?

#check MeasureTheory.Measure.isAddHaarMeasure_map
#check MeasureTheory.Measure.IsAddHaarMeasure.map
#check MeasureTheory.Measure.addHaarScalarFactor
#check MeasureTheory.Measure.addHaarMeasure_unique
#check MeasureTheory.Measure.isAddLeftInvariant_eq_smul
#check MeasureTheory.Measure.addHaarMeasure_unique_of_isAddHaarMeasure
#check ContinuousLinearEquiv.toHomeomorph
#check MeasureTheory.Measure.map_apply_of_injective
#check MeasureTheory.Measure.map_apply
#check MeasurableEquiv.map_apply
#check MeasureTheory.Measure.volume_eq_prod

-- Abstract last step: different test directions and even different
-- height-coordinate charts can be used on each cell, provided the chart
-- weights are expressed in the *same* normalized seam quotient measure.
lemma fan_excludes_under_chart_laws {m : ℕ} (K : Set Space) (c : Fin m → Cylinder)
    (shadow medial cell : Fin m → ℝ)
    (hs : ∀ i, shadow i = shadowArea K (c i).axis)
    (hm : ∀ i, 0 ≤ medial i)
    (hmedial : 1/2 ≤ ∑ i, medial i)
    (hchart : ∀ i, medial i * shadow i ≤ cell i)
    (hbase : ∀ i, cell i ≤ area (c i).base) :
    minShadowArea K / 2 ≤ totalArea c := by
  have hn : ∀ u, 0 ≤ shadowArea K u := fun _ => ENNReal.toReal_nonneg
  have hl (i : Fin m) : minShadowArea K ≤ shadow i := by
    apply csInf_le
    · exact ⟨0,fun _ ⟨u,_,h⟩ => h ▸ hn u⟩
    · exact ⟨(c i).axis,(c i).unit_axis,hs i⟩
  have hne : Nonempty (Fin m) := by
    by_contra hn'
    letI : IsEmpty (Fin m) := ⟨fun i => hn' ⟨i⟩⟩
    simp at hmedial
    linarith
  obtain ⟨j⟩ := hne
  have hmin : 0 ≤ minShadowArea K := by
    apply le_csInf
    · exact ⟨_,(c j).axis,(c j).unit_axis,rfl⟩
    · exact fun _ ⟨u,_,h⟩ => h ▸ hn u
  calc
    _ = (1/2)*minShadowArea K := by ring
    _ ≤ (∑ i, medial i)*minShadowArea K := mul_le_mul_of_nonneg_right hmedial hmin
    _ = ∑ i, medial i * minShadowArea K := Finset.sum_mul
    _ ≤ totalArea c := Finset.sum_le_sum fun i _ =>
      ((mul_le_mul_of_nonneg_left (hl i) (hm i)).trans (hchart i)).trans (hbase i)
```
