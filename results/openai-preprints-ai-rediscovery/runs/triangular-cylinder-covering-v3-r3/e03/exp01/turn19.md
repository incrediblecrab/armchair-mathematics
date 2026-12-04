```lean
-- The same scale applies to every measurable or nonmeasurable set in
-- an oblique plane chart. Thus cell/full-shadow ratios are chart invariant.
lemma fan_oblique_plane_units {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
    (hdim : Module.finrank ℝ H = 2) (e : (ℝ × ℝ) ≃L[ℝ] H)
    (j : H →ₗᵢ[ℝ] Space) :
    ∃ g : NNReal, ∀ S : Set (ℝ × ℝ),
      Measure.euclideanHausdorffMeasure 2 (j '' (e '' S)) =
        (g : ENNReal) * (volume.prod volume) S := by
  let m := e.symm.toHomeomorph.toMeasurableEquiv
  let μ : Measure (ℝ × ℝ) := Measure.map m (volume : Measure H)
  letI : μ.IsAddHaarMeasure :=
    Measure.isAddHaarMeasure_map (volume : Measure H)
      e.symm.toLinearEquiv.toAddEquiv.toAddMonoidHom e.symm.continuous e.symm.surjective (by
        first
        | exact e.symm.toHomeomorph.tendsto_cocompact
        | exact e.symm.toHomeomorph.isClosedEmbedding.tendsto_cocompact
        | exact?)
  refine ⟨μ.addHaarScalarFactor volume, ?_⟩
  intro S
  rw [j.isometry.euclideanHausdorffMeasure_image, ← hdim,
    InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
  have hS : m ⁻¹' S = e '' S := by
    ext x
    change e.symm x ∈ S ↔ x ∈ e '' S
    constructor
    · exact fun hx => ⟨e.symm x, hx, e.apply_symm_apply x⟩
    · rintro ⟨z,hz,rfl⟩
      simpa using hz
  calc
    _ = μ S := by
      change _ = (Measure.map m (volume : Measure H)) S
      rw [m.map_apply, hS]
    _ = ((μ.addHaarScalarFactor volume) • (volume : Measure (ℝ × ℝ))) S :=
      congrArg (fun ν : Measure (ℝ × ℝ) => ν S) (Measure.isAddLeftInvariant_eq_smul μ volume)
    _ = _ := by
      first | rfl | rw [Measure.smul_apply, ← Measure.volume_eq_prod] <;> rfl

lemma fan_excludes_under_chart_laws {m : ℕ} (K : Set Space) (c : Fin m → Cylinder)
    (medial cell : Fin m → ℝ)
    (hm : ∀ i, 0 ≤ medial i)
    (hmedial : 1/2 ≤ ∑ i, medial i)
    (hchart : ∀ i, medial i * shadowArea K (c i).axis ≤ cell i)
    (hbase : ∀ i, cell i ≤ area (c i).base) :
    minShadowArea K / 2 ≤ totalArea c := by
  have hn : ∀ u, 0 ≤ shadowArea K u := fun _ => ENNReal.toReal_nonneg
  have hl (i : Fin m) : minShadowArea K ≤ shadowArea K (c i).axis := by
    apply csInf_le
    · exact ⟨0,fun _ ⟨u,_,h⟩ => h ▸ hn u⟩
    · exact ⟨(c i).axis,(c i).unit_axis,rfl⟩
  have hne : Nonempty (Fin m) := by
    by_contra hn'
    let _ : IsEmpty (Fin m) := ⟨fun i => hn' ⟨i⟩⟩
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
    _ = ∑ i, medial i * minShadowArea K := Finset.sum_mul _ _ _
    _ ≤ totalArea c := Finset.sum_le_sum fun i _ =>
      ((mul_le_mul_of_nonneg_left (hl i) (hm i)).trans (hchart i)).trans (hbase i)
```
