```lean
open scoped ENNReal
open Set MeasureTheory

#check PiLp.volume_preserving_toLp
#check PiLp.volume_preserving_ofLp
#check PiLp.volumePreserving_toLp
#check EuclideanSpace.volume_preserving_equiv
#check EuclideanSpace.volume_preserving_symm_measurableEquiv
#check MeasurePreserving.measure_image
#check MeasurePreserving.measure_image_equiv
#check Isometry.add_left
#check isometry_add_left
#check OrthonormalBasis.reindex
#check finCongr
#check Submodule.mem_orthogonal_singleton_iff_inner_left
#check Submodule.mem_orthogonal_singleton_iff_inner_right
#check Submodule.mem_orthogonal'
#check LinearMap.det_toMatrix'
#check OrthonormalBasis.inner_eq_ite
#check OrthonormalBasis.repr_apply_apply
#check inner_self_eq_norm_sq_to_K
#check real_inner_self_eq_norm_sq
#check EuclideanSpace.finrank
#check EuclideanSpace.basisFun_repr
#check Matrix.toLin'_apply
#check MeasureTheory.measure_preimage_add
#check ENNReal.toReal_sum
#check ENNReal.toReal_le_toReal
#check MeasureTheory.measure_iUnion_fintype_le

abbrev MedianE := EuclideanSpace ℝ (Fin 2)

theorem median_chart_exists (u : Space) (hu : ‖u‖ = 1) :
    ∃ e : MedianE →ₗᵢ[ℝ] Space, Set.range e = {z | inner ℝ u z = 0} := by
  let W := (ℝ ∙ u)ᗮ
  haveI : Fact (Module.finrank ℝ Space = 2+1) := ⟨by simp [Space]⟩
  have hn : u ≠ 0 := by intro h; simp [h] at hu
  have hd : Module.finrank ℝ W = 2 :=
    Submodule.finrank_orthogonal_span_singleton hn
  let b := (stdOrthonormalBasis ℝ W).reindex (finCongr hd)
  let e : MedianE →ₗᵢ[ℝ] Space := W.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry
  refine ⟨e, ?_⟩
  ext z
  change (∃ x : MedianE, ((b.repr.symm x : W) : Space) = z) ↔ inner ℝ u z = 0
  constructor
  · rintro ⟨x, rfl⟩
    exact (Submodule.mem_orthogonal_singleton_iff_inner_left.mp (b.repr.symm x).property)
  · intro h
    let w : W := ⟨z, Submodule.mem_orthogonal_singleton_iff_inner_left.mpr h⟩
    exact ⟨b.repr w, by simp [w]⟩

theorem median_chart_area (e : MedianE →ₗᵢ[ℝ] Space)
    (F : MedianE →ₗ[ℝ] MedianE) (a : MedianE) (S : Set MedianE) :
    Measure.euclideanHausdorffMeasure 2 ((fun p => e (a + F p)) '' S) =
      ENNReal.ofReal |LinearMap.det F| * volume S := by
  change Measure.euclideanHausdorffMeasure 2
    (((fun p => e (a+p)) ∘ F) '' S) = _
  rw [Set.image_comp, (e.isometry.comp (isometry_add_left a)).euclideanHausdorffMeasure_image,
    EuclideanSpace.euclideanHausdorffMeasure_eq_volume, Measure.addHaar_image_linearMap]

theorem median_cover_transfer {m : ℕ} (c : Fin m → Cylinder)
    (K : Set Space) (hcov : Covers K c) (S : Set MedianE)
    (sheet : MedianE → Space) (hS : ∀ p ∈ S, sheet p ∈ K)
    (e : Fin m → MedianE →ₗᵢ[ℝ] Space) (F : Fin m → MedianE →ₗ[ℝ] MedianE)
    (a : Fin m → MedianE)
    (hproj : ∀ i p, projection (c i).axis (sheet p) = e i (a i + F i p))
    (L : ℝ≥0∞) (hL : ∀ i, L ≤ ENNReal.ofReal |LinearMap.det (F i)|) :
    L * volume S ≤ ∑ i, Measure.euclideanHausdorffMeasure 2 (c i).base := by
  let U := fun i : Fin m => {p ∈ S | sheet p ∈ (c i).carrier}
  have hs : S ⊆ ⋃ i, U i := by
    intro p hp
    obtain ⟨i, hi⟩ := hcov _ (hS p hp)
    exact Set.mem_iUnion.mpr ⟨i, hp, hi⟩
  have hi (i : Fin m) : (fun p => e i (a i + F i p)) '' U i ⊆ (c i).base := by
    rintro z ⟨p, hp, rfl⟩
    obtain ⟨b, hb, r, hr⟩ := hp.2
    rw [← hproj, projection, hr]
    simpa [inner_add_right, inner_smul_right, (c i).perpendicular b hb,
      real_inner_self_eq_norm_sq, (c i).unit_axis] using hb
  calc
    _ ≤ L * (∑ i, volume (U i)) := mul_le_mul_left' ((measure_mono hs).trans
      (measure_iUnion_fintype_le volume U)) _
    _ = ∑ i, L * volume (U i) := Finset.mul_sum ..
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      exact (mul_le_mul_right' (hL i) _).trans
        ((median_chart_area (e i) (F i) (a i) (U i)).symm.le.trans (measure_mono (hi i)))
```
