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


#check Isometry.hausdorffMeasure_image
#check Isometry.euclideanHausdorffMeasure_image
#check LinearMap.hausdorffMeasure_image
#check Submodule.finrank_add_finrank_orthogonal
#check EuclideanSpace.euclideanHausdorffMeasure_eq_volume
#check LinearIsometryEquiv.ofFinrankEq
#check stdOrthonormalBasis
#check OrthonormalBasis.equivFun
#check MeasurePreserving.measure_image_equiv
#check WithLp.volume_preserving_ofLp
#check WithLp.volume_preserving_toLp
#check WithLp.measurePreserving_ofLp
#check WithLp.measurableEquiv
#check Submodule.orthogonalDecomposition_apply
#check Submodule.starProjection_apply
#check Submodule.coe_orthogonalProjectionOnto_apply

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [MeasurableSpace W] [BorelSpace W]
  [FiniteDimensional ℝ W]

example (f : V →ₗᵢ[ℝ] W) (n : ℕ) (s : Set V) :
    Measure.euclideanHausdorffMeasure n (f '' s) =
      Measure.euclideanHausdorffMeasure n s := by
  unfold Measure.euclideanHausdorffMeasure
  trace_state
  simp only [Measure.smul_apply]
  congr 1
  exact?

example (n : ℕ) (h : Module.finrank ℝ V = n) :
    Nonempty (V ≃ₗᵢ[ℝ] E n) := by
  have hh : Module.finrank ℝ V = Module.finrank ℝ (E n) := by
    simpa [E, finrank_euclideanSpace] using h
  exact?

example : MeasurePreserving (WithLp.ofLp : WithLp 2 (V × W) → V × W) volume
    (volume.prod volume) := by
  exact?



end Problem
