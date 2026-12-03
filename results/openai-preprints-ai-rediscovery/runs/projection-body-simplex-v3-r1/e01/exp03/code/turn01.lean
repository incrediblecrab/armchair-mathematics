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


#check Submodule.starProjection_orthogonal
#check Submodule.starProjection_orthogonal_apply
#check Submodule.starProjection_apply
#check Submodule.starProjection_unit_singleton
#find (ℝ ∙ _)ᗮ.starProjection _ = _
#find (ℝ ∙ _).starProjection _ = _
#check EuclideanSpace.inner_single_left
#check EuclideanSpace.inner_single_right
#check LinearMap.image_convexHull
#check Measure.addHaar_image_linearMap
#check Measure.addHaar_image_linearEquiv
#check LinearMap.det_comp
#check MeasureTheory.volume_Icc_pi
#check Real.volume_Icc_pi
#check volume_pi
#check PiLp.volume_preserving_ofLp
#check EuclideanSpace.volume_preserving_measurableEquiv
#find MeasurePreserving (WithLp.ofLp : E _ → (Fin _ → ℝ)) volume volume
#find volume (Set.Icc (_ : Fin _ → ℝ) _) = _
#check MeasureTheory.measure_iUnion₀
#check MeasureTheory.measure_iUnion
#check Finset.measure_biUnion
#check ContinuousLinearMap.measure_preimage_singleton
#check Measure.addHaar_submodule
#check Submodule.addHaar_eq_zero_of_ne_top
#find volume (↑(_ : Submodule ℝ (Fin _ → ℝ)) : Set (Fin _ → ℝ)) = 0
#check Measure.euclideanHausdorffMeasure
#find Measure.euclideanHausdorffMeasure _ (_ '' _) = _
#find volume (simplex _) = _



end Problem
