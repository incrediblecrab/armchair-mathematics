```lean
open Set MeasureTheory
open scoped ENNReal

namespace Shift13Plane
noncomputable section

abbrev E2 := EuclideanSpace ℝ (Fin 2)
abbrev stdBasis := Pi.basisFun ℝ (Fin 2)
abbrev Lattice := ↥(Submodule.span ℤ (range ⇑stdBasis))
def square := ZSpan.fundamentalDomain stdBasis
def uniform := (volume : Measure ℝ).restrict (Ico 0 1)
def cubeLaw := Measure.pi (fun _ : Fin 3 => uniform)

instance : IsProbabilityMeasure uniform := by
  constructor
  simp [uniform, Real.volume_Ico]

theorem square_eq : square = Set.pi univ (fun _ : Fin 2 => Ico (0 : ℝ) 1) := by
  ext x
  simp [square, ZSpan.fundamentalDomain, Set.mem_pi]

theorem split_law (i : Fin 3) :
    MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i)
      cubeLaw (uniform.prod (volume.restrict square)) := by
  have he : (volume : Measure VoxelPlane).restrict square =
      Measure.pi (fun _ : Fin 2 => uniform) := by
    rw [square_eq]
    exact Measure.restrict_pi_pi (fun _ : Fin 2 => (volume : Measure ℝ)) _
  rw [he]
  exact measurePreserving_piFinSuccAbove (fun _ : Fin 3 => uniform) i

local instance lattice_invariant : VAddInvariantMeasure Lattice VoxelPlane volume := by
  constructor
  intro g S hS
  exact (measurePreserving_add_left (volume : Measure VoxelPlane) (g : VoxelPlane)).measure_preimage
    hS.nullMeasurableSet

def count (B : Set VoxelPlane) (a y : VoxelPlane) : ℝ≥0∞ :=
  ∑' g : Lattice, B.indicator (fun _ => (1 : ℝ≥0∞)) ((-g +ᵥ y) + a)

theorem translated_count (a : VoxelPlane) (B : Set VoxelPlane) (hB : MeasurableSet B) :
    (∫⁻ y in square, count B a y) = volume B := by
  classical
  let T := fun y : VoxelPlane => y + a
  let one : VoxelPlane → ℝ≥0∞ := fun _ => 1
  have ht : MeasurePreserving T volume volume := measurePreserving_add_right volume a
  have he := latticeShift_periodized_count (ZSpan.isAddFundamentalDomain stdBasis volume)
    (hB.preimage ht.measurable) (MeasurePreserving.id (volume.restrict square))
  have hind (x : VoxelPlane) : (T ⁻¹' B).indicator one x = B.indicator one (x+a) := by
    by_cases h : x+a ∈ B
    · exact (indicator_of_mem (show x ∈ T ⁻¹' B from h) one).trans (indicator_of_mem h one).symm
    · exact (indicator_of_notMem (show x ∉ T ⁻¹' B from h) one).trans
        (indicator_of_notMem h one).symm
  calc
    _ = volume (T ⁻¹' B) := by
      change (∫⁻ y in square, ∑' g : Lattice, B.indicator one ((-g +ᵥ y) + a)) = _
      change (∫⁻ y in square, ∑' g : Lattice, (T ⁻¹' B).indicator one (-g +ᵥ y)) = _ at he
      simpa only [hind] using he
    _ = volume B := ht.measure_preimage hB.nullMeasurableSet

theorem cube_count (i : Fin 3) (a : ℝ → VoxelPlane) (ha : Measurable a)
    (B : Set VoxelPlane) (hB : MeasurableSet B) :
    (∫⁻ ω, count B (a (ω i)) (fun j => ω (i.succAbove j)) ∂cubeLaw) = volume B := by
  let f (z : ℝ × VoxelPlane) := count B (a z.1) z.2
  have hm : Measurable f := by
    apply Measurable.tsum
    intro g
    apply (measurable_const.indicator hB).comp
    exact ((measurable_const_vadd (-g)).comp measurable_snd).add (ha.comp measurable_fst)
  calc
    _ = ∫⁻ z, f z ∂uniform.prod (volume.restrict square) := (split_law i).lintegral_comp hm
    _ = ∫⁻ _ : ℝ, volume B ∂uniform := by
      rw [lintegral_prod _ hm.aemeasurable]
      exact lintegral_congr fun t => translated_count (a t) B hB
    _ = _ := by simp

theorem physical_count (i : Fin 3) (a : ℝ → VoxelPlane) (ha : Measurable a)
    (J : E2 → Space) (hJ : Isometry J) (M : Matrix (Fin 2) (Fin 2) ℝ) (hd : M.det ≠ 0)
    (B : Set Space) (hB : MeasurableSet B) (hsub : B ⊆ range J) :
    let S := (fun x => J (WithLp.toLp 2 (M.toLin' x))) ⁻¹' B
    (∫⁻ ω, count S (a (ω i)) (fun j => ω (i.succAbove j)) ∂cubeLaw) =
      ENNReal.ofReal |M.det⁻¹| * Measure.euclideanHausdorffMeasure 2 B := by
  dsimp only
  have hp := PiLp.volume_preserving_toLp (Fin 2)
  have hm := hB.preimage hJ.continuous.measurable
  have hS := (hm.preimage hp.measurable).preimage M.toLin'.continuous_of_finiteDimensional.measurable
  rw [cube_count i a ha _ hS]
  change volume (M.toLin' ⁻¹' ((WithLp.toLp 2 : VoxelPlane → E2) ⁻¹' (J ⁻¹' B))) = _
  rw [← Measure.map_apply M.toLin'.continuous_of_finiteDimensional.measurable
    (hm.preimage hp.measurable), Real.map_matrix_volume_pi_eq_smul_volume_pi hd,
    smul_apply, smul_eq_mul, hp.measure_preimage hm.nullMeasurableSet]
  congr 1
  calc
    volume (J ⁻¹' B) = Measure.euclideanHausdorffMeasure 2 (J ⁻¹' B) := by
      rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
    _ = Measure.euclideanHausdorffMeasure 2 (J '' (J ⁻¹' B)) :=
      (hJ.euclideanHausdorffMeasure_image _).symm
    _ = _ := by rw [image_preimage_eq_of_subset hsub]

end
end Shift13Plane
```
