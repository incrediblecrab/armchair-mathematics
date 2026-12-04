```lean
open Set MeasureTheory
open scoped ENNReal

namespace Shift13Plane

abbrev E2 := EuclideanSpace ℝ (Fin 2)
abbrev stdBasis := Pi.basisFun ℝ (Fin 2)
abbrev Lattice := ↥(Submodule.span ℤ (range ⇑stdBasis))
noncomputable def square := ZSpan.fundamentalDomain stdBasis

theorem square_eq : square = Set.pi univ (fun _ : Fin 2 => Ico (0 : ℝ) 1) := by
  ext x
  simp [square, ZSpan.fundamentalDomain, Set.mem_pi]

theorem frame_preimage_volume (J : E2 → Space) (hJ : Isometry J)
    (B : Set Space) (hsub : B ⊆ range J) :
    volume (J ⁻¹' B) = Measure.euclideanHausdorffMeasure 2 B := by
  calc
    volume (J ⁻¹' B) = Measure.euclideanHausdorffMeasure 2 (J ⁻¹' B) := by
      rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
    _ = Measure.euclideanHausdorffMeasure 2 (J '' (J ⁻¹' B)) :=
      (hJ.euclideanHausdorffMeasure_image _).symm
    _ = _ := by rw [image_preimage_eq_of_subset hsub]

theorem coordinate_base_volume (J : E2 → Space) (hJ : Isometry J)
    (M : Matrix (Fin 2) (Fin 2) ℝ) (hd : M.det ≠ 0)
    (B : Set Space) (hB : MeasurableSet B) (hsub : B ⊆ range J) :
    volume ((fun x => J (WithLp.toLp 2 (M.toLin' x))) ⁻¹' B) =
      ENNReal.ofReal |M.det⁻¹| * Measure.euclideanHausdorffMeasure 2 B := by
  have hp : MeasurePreserving (WithLp.toLp 2 : VoxelPlane → E2) volume volume :=
    PiLp.volume_preserving_toLp (Fin 2)
  let S := (WithLp.toLp 2 : VoxelPlane → E2) ⁻¹' (J ⁻¹' B)
  have hm := hB.preimage hJ.continuous.measurable
  have hS : MeasurableSet S := hm.preimage hp.measurable
  change volume (M.toLin' ⁻¹' S) = _
  rw [← Measure.map_apply M.toLin'.continuous_of_finiteDimensional.measurable hS,
    Real.map_matrix_volume_pi_eq_smul_volume_pi hd, smul_apply, smul_eq_mul]
  congr 1
  exact (hp.measure_preimage hm.nullMeasurableSet).trans (frame_preimage_volume J hJ B hsub)

noncomputable def count (B : Set VoxelPlane) (a y : VoxelPlane) : ℝ≥0∞ :=
  ∑' g : Lattice, B.indicator (fun _ => (1 : ℝ≥0∞)) ((-g +ᵥ y) + a)

theorem translated_count (a : VoxelPlane) (B : Set VoxelPlane) (hB : MeasurableSet B) :
    (∫⁻ y in square, count B a y) = volume B := by
  classical
  let T := fun y : VoxelPlane => y + a
  have ht : MeasurePreserving T volume volume := measurePreserving_add_right volume a
  have hb := hB.preimage ht.measurable
  have he := latticeShift_periodized_count (ZSpan.isAddFundamentalDomain stdBasis volume)
    hb (MeasurePreserving.id (volume.restrict square))
  have hind (x : VoxelPlane) : (T ⁻¹' B).indicator (fun _ => (1 : ℝ≥0∞)) x =
      B.indicator (fun _ => 1) (x+a) := by
    by_cases h : x+a ∈ B
    · exact (indicator_of_mem (show x ∈ T ⁻¹' B from h) _).trans (indicator_of_mem h _).symm
    · exact (indicator_of_notMem (show x ∉ T ⁻¹' B from h) _).trans (indicator_of_notMem h _).symm
  calc
    _ = volume (T ⁻¹' B) := by simpa only [count, id_eq, hind, square] using he
    _ = volume B := ht.measure_preimage hB.nullMeasurableSet

theorem common_shift_count {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    (η : Measure ℝ) [IsProbabilityMeasure η]
    (p : Ω → ℝ × VoxelPlane)
    (hp : MeasurePreserving p ν (η.prod (volume.restrict square)))
    (a : ℝ → VoxelPlane) (ha : Measurable a)
    (B : Set VoxelPlane) (hB : MeasurableSet B) :
    (∫⁻ ω, count B (a (p ω).1) (p ω).2 ∂ν) = volume B := by
  let f (z : ℝ × VoxelPlane) := count B (a z.1) z.2
  have hm : Measurable f := by
    apply Measurable.ennreal_tsum
    intro g
    apply (measurable_const.indicator hB).comp
    exact ((measurable_const_vadd (-g)).comp measurable_snd).add (ha.comp measurable_fst)
  calc
    _ = ∫⁻ z, f z ∂η.prod (volume.restrict square) := hp.lintegral_comp hm
    _ = ∫⁻ t, volume B ∂η := by
      rw [lintegral_prod _ hm.aemeasurable]
      exact lintegral_congr fun t => translated_count (a t) B hB
    _ = _ := by simp

end Shift13Plane

#check MeasurePreserving.restrict_preimage
#check MeasurePreserving.restrict
#check Measure.pi_restrict
#check Measure.restrict_pi_pi
#check PiLp.volume_preserving_toLp
#check MeasurableEquiv.piFinSuccAbove
```
