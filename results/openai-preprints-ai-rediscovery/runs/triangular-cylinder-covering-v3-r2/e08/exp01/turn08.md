```lean
open Set MeasureTheory
open scoped ENNReal

namespace Shift13Plane

abbrev E2 := EuclideanSpace ℝ (Fin 2)

theorem frame_preimage_volume (J : E2 → Space) (hJ : Isometry J)
    (B : Set Space) (hsub : B ⊆ range J) :
    volume (J ⁻¹' B) = Measure.euclideanHausdorffMeasure 2 B := by
  calc
    volume (J ⁻¹' B) = Measure.euclideanHausdorffMeasure 2 (J ⁻¹' B) := by
      rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
    _ = Measure.euclideanHausdorffMeasure 2 (J '' (J ⁻¹' B)) :=
      (hJ.euclideanHausdorffMeasure_image _).symm
    _ = _ := by rw [image_preimage_eq_of_subset hsub]

theorem coordinate_base_volume (p : VoxelPlane → E2)
    (hp : MeasurePreserving p volume volume) (J : E2 → Space) (hJ : Isometry J)
    (M : Matrix (Fin 2) (Fin 2) ℝ) (hd : M.det ≠ 0)
    (B : Set Space) (hB : MeasurableSet B) (hsub : B ⊆ range J) :
    volume ((fun x => J (p (M.toLin' x))) ⁻¹' B) =
      ENNReal.ofReal |M.det⁻¹| * Measure.euclideanHausdorffMeasure 2 B := by
  let S := p ⁻¹' (J ⁻¹' B)
  have hm := hB.preimage hJ.continuous.measurable
  have hS : MeasurableSet S := hm.preimage hp.measurable
  change volume (M.toLin' ⁻¹' S) = _
  rw [← Measure.map_apply M.toLin'.continuous_of_finiteDimensional.measurable hS,
    Real.map_matrix_volume_pi_eq_smul_volume_pi hd, smul_apply, smul_eq_mul]
  congr 1
  exact (hp.measure_preimage hm.nullMeasurableSet).trans (frame_preimage_volume J hJ B hsub)

-- In the mesh coordinates every axis has a coordinate equal to ±1. Condition on
-- that coordinate: the other two give the same planar fundamental square F,
-- translated by an amount depending only on the conditioned coordinate.
theorem translated_count {G : Type*} [AddGroup G] [Countable G]
    [AddAction G VoxelPlane] [MeasurableConstVAdd G VoxelPlane]
    [VAddInvariantMeasure G VoxelPlane volume]
    {F : Set VoxelPlane} (hF : IsAddFundamentalDomain G F volume)
    (a : VoxelPlane) (B : Set VoxelPlane) (hB : MeasurableSet B) :
    (∫⁻ y in F, ∑' g : G,
      B.indicator (fun _ => (1 : ℝ≥0∞)) ((-g +ᵥ y) + a)) = volume B := by
  let T := fun y : VoxelPlane => y + a
  have ht : MeasurePreserving T volume volume := by
    first | exact measurePreserving_add_right volume a | exact measurePreserving_add_right a volume
  have hb := hB.preimage ht.measurable
  have he := latticeShift_periodized_count hF hb (MeasurePreserving.id (volume.restrict F))
  calc
    _ = volume (T ⁻¹' B) := by
      simpa only [T, id_eq, Set.indicator, Set.mem_preimage] using he
    _ = volume B := ht.measure_preimage hB.nullMeasurableSet

end Shift13Plane

#check WithLp.toLp
#check EuclideanSpace.measurableEquiv
#check EuclideanSpace.volume_preserving_measurableEquiv
#check PiLp.volume_preserving_ofLp
#check measurePreserving_add_right
#check lintegral_prod
#check measurePreserving_piCongrLeft
#check measurePreserving_piFinSuccAbove
#check measurePreserving_finTwoArrow
#check ZSpan.fundamentalDomain
```
