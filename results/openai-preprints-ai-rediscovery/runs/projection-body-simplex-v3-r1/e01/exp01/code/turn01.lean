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


#check Measure.euclideanHausdorffMeasure
#check Measure.hausdorffMeasure
#check Submodule.finrank_orthogonal_add_finrank
#check finrank_euclideanSpace
#check finrank_span_singleton
#check MeasureTheory.Measure.prod_apply
#check MeasureTheory.Measure.prod_apply_symm
#check MeasureTheory.MeasurePreserving.measure_preimage
#check LinearIsometryEquiv.measurePreserving
#check Submodule.orthogonalDecomposition
#check Submodule.orthogonalProjectionOnto
#check Submodule.starProjection
#check Submodule.subtypeₗᵢ
#check Isometry.measurableEmbedding
#find Measure.euclideanHausdorffMeasure _ = volume
#find _ → Measure.euclideanHausdorffMeasure _ (_ '' _) = _
#find _ → Measure.hausdorffMeasure _ (_ '' _) = _
#find MeasurePreserving _ (volume.prod volume) volume



end Problem
