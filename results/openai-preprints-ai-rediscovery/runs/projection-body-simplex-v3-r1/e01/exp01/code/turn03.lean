import Mathlib

open Set MeasureTheory
open scoped RealInnerProductSpace

namespace Problem

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

noncomputable def simplex (d : ℕ) : Set (E d) :=
  convexHull ℝ (insert 0 (range fun i : Fin d => EuclideanSpace.single i (1 : ℝ)))

def IsConvexBody {d : ℕ} (K : Set (E d)) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty

noncomputable def project {d : ℕ} (u : E d) : E d →L[ℝ] E d :=
  (ℝ ∙ u)ᗮ.starProjection

noncomputable def projectionVolume {d : ℕ} (K : Set (E d)) (u : E d) : ℝ :=
  (Measure.euclideanHausdorffMeasure (d - 1) (project u '' K)).toReal

def projectionBody {d : ℕ} (K : Set (E d)) : Set (E d) :=
  {x | ∀ u : E d, ‖u‖ = 1 → ⟪u, x⟫ ≤ projectionVolume K u}

noncomputable def bodyVolume {d : ℕ} (K : Set (E d)) : ℝ := (volume K).toReal

noncomputable def ratio {d : ℕ} (K : Set (E d)) : ℝ :=
  bodyVolume (projectionBody K) / bodyVolume K ^ (d - 1)

def P : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ K : Set (E d), IsConvexBody K → ratio K ≤ ratio (simplex d)


open scoped Pointwise

private theorem hausdorffVolumeOnSpace {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    (s : Set V) :
    Measure.euclideanHausdorffMeasure (Module.finrank ℝ V) s = volume s := by
  let e := (stdOrthonormalBasis ℝ V).repr
  rw [← e.isometry.euclideanHausdorffMeasure_image s,
    EuclideanSpace.euclideanHausdorffMeasure_eq_volume,
    ← e.measurePreserving.map_eq, e.toHomeomorph.toMeasurableEquiv.measurableEmbedding.map_apply]
  simp [e.injective.preimage_image]

theorem projectionVolume_eq_baseVolume {d : ℕ} (u : E d) (hu : ‖u‖ = 1) (K : Set (E d)) :
    projectionVolume K u = (volume ((ℝ ∙ u)ᗮ.orthogonalProjectionOnto '' K)).toReal := by
  let L := ℝ ∙ u
  have hne : u ≠ 0 := by intro h; simp [h] at hu
  have hd := L.finrank_add_finrank_orthogonal
  have hone : Module.finrank ℝ L = 1 := finrank_span_singleton hne
  have hdim : Module.finrank ℝ (E d) = d := by simp [E, finrank_euclideanSpace]
  have hr : Module.finrank ℝ Lᗮ = d - 1 := by omega
  have him : project u '' K =
      Lᗮ.subtypeₗᵢ '' (Lᗮ.orthogonalProjectionOnto '' K) := by
    rw [Set.image_image]
    rfl
  unfold projectionVolume
  rw [him, Lᗮ.subtypeₗᵢ.isometry.euclideanHausdorffMeasure_image,
    ← hr, hausdorffVolumeOnSpace]

theorem split_preserves_volume {d : ℕ} (u : E d) :
    MeasurePreserving (WithLp.ofLp ∘ (ℝ ∙ u).orthogonalDecomposition)
      volume (volume.prod volume) :=
  (WithLp.volume_preserving_ofLp _ _).comp (ℝ ∙ u).orthogonalDecomposition.measurePreserving

#check IsCompact.exists_isLeast
#check IsCompact.exists_isGreatest
#check Convex.ordConnected
#check Set.OrdConnected.out
#check Set.Icc_add_Icc
#check IsCompact.preimage
#check Topology.IsClosedEmbedding.isCompact_preimage
#check Set.image_prod
#check IsCompact.add
#check Convex.preimage
#check MeasureTheory.lintegral_add_left
#check MeasureTheory.lintegral_indicator
#check MeasureTheory.measurable_measure_prodMk_left
#check LinearIsometryEquiv.toSpanSingleton
#check LinearIsometry.toSpanSingleton

example : ((11 : ℝ) * 10^10 / (Nat.factorial 10 : ℝ))^2 >
    (21 : ℝ) * 20^20 / (Nat.factorial 20 : ℝ) := by norm_num [Nat.factorial]



end Problem
