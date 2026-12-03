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


#check PiLp.continuousLinearEquiv
#check PiLp.continuous_apply
#check PiLp.volume_preserving_ofLp
#check PiLp.volume_preserving_toLp
#check EuclideanSpace.volume_preserving_measurableEquiv
#check MeasureTheory.measurePreserving_piCongrLeft
#check MeasureTheory.Measure.measurePreserving_piCongrLeft
#check MeasurableEquiv.piCongrLeft
#check Equiv.Perm.sort
#check Tuple.sort
#check Tuple.monotone_sort
#check Fintype.card_perm
#check MeasureTheory.volume_Icc_pi
#check Real.volume_Icc_pi
#check MeasureTheory.measure_iUnion₀
#check MeasureTheory.MeasurePreserving.measure_preimage
#check Homeomorph.isCompact_preimage
#check isClosed_setOf_forall
#check isOpen_setOf_forall
#check IsOpen.subset_interior
#check isClosed_le
#check isOpen_lt
#check Filter.EventuallyEq.measure_eq
#check MeasureTheory.measure_zero_hyperplane
#check MeasureTheory.Measure.addHaar_affineSubspace
#check MeasureTheory.Measure.addHaar_submodule
#check MeasureTheory.volume_stdSimplex
#check Real.volume_stdSimplex
#check MeasureTheory.Measure.euclideanHausdorffMeasure_eq_volume
#check MeasureTheory.Measure.euclideanHausdorffMeasure
#check LinearIsometry.measurePreserving
#check LinearIsometryEquiv.measurePreserving



end Problem
