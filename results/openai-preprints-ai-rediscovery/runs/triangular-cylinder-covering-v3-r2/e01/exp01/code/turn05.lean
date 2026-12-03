import Mathlib

open Set MeasureTheory

namespace Problem

abbrev Space := EuclideanSpace ℝ (Fin 3)

def IsConvexBody (K : Set Space) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty

noncomputable def projection (u z : Space) : Space := z - (inner ℝ u z) • u

noncomputable def area (B : Set Space) : ℝ := (Measure.euclideanHausdorffMeasure 2 B).toReal

noncomputable def shadowArea (K : Set Space) (u : Space) : ℝ := area (projection u '' K)

noncomputable def minShadowArea (K : Set Space) : ℝ :=
  sInf {a : ℝ | ∃ u : Space, ‖u‖ = 1 ∧ a = shadowArea K u}

structure Cylinder where
  axis : Space
  base : Set Space
  unit_axis : ‖axis‖ = 1
  perpendicular : ∀ z ∈ base, inner ℝ axis z = 0
  measurable : MeasurableSet base
  finite_area : Measure.euclideanHausdorffMeasure 2 base ≠ ⊤

def Cylinder.carrier (c : Cylinder) : Set Space :=
  {z | ∃ b ∈ c.base, ∃ r : ℝ, z = b + r • c.axis}

def Covers (K : Set Space) {m : ℕ} (c : Fin m → Cylinder) : Prop :=
  ∀ z ∈ K, ∃ i : Fin m, z ∈ (c i).carrier

noncomputable def totalArea {m : ℕ} (c : Fin m → Cylinder) : ℝ :=
  ∑ i : Fin m, area (c i).base

def P : Prop :=
  ∀ K : Set Space, IsConvexBody K → ∀ (m : ℕ) (c : Fin m → Cylinder),
    Covers K c → minShadowArea K / 2 ≤ totalArea c


abbrev CertPlane := EuclideanSpace ℝ (Fin 2)
abbrev CertProduct := WithLp 2 (CertPlane × ℝ)

example (f : CertPlane → Space) (hf : Isometry f) (s : Set CertPlane) :
    Measure.euclideanHausdorffMeasure 2 (f '' s) = volume s := by
  rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume 2]
  first
  | exact hf.euclideanHausdorffMeasure_image s
  | exact hf.euclideanHausdorffMeasure_image _ _
  | unfold Measure.euclideanHausdorffMeasure
    simp only [Measure.smul_apply, smul_eq_mul]
    congr 1
    first | exact hf.hausdorffMeasure_image _ _ | exact hf.hausdorffMeasure_image _ | exact?

#check LinearIsometryEquiv.ofFinrankEq
#check FiniteDimensional.finrank_prod
#check WithLp.linearEquiv
#check Submodule.reflection
#check Submodule.reflection_apply
#check reflection_sub
#check reflection_sub_of_norm_eq
#check Submodule.reflection_orthogonal
#check Submodule.reflection_singleton_apply
#check WithLp.volume_preserving_ofLp
#check WithLp.measurableEquiv
#check WithLp.prod_norm_sq_eq_of_L2
#check WithLp.prod_continuousLinearEquiv
#check Isometry.measurableEmbedding
#check MeasureTheory.MeasurePreserving.lintegral_comp

example (a b : Space) (h : ‖a‖ = ‖b‖) : ∃ f : Space ≃ₗᵢ[ℝ] Space, f a = b := by
  exact?

example : Nonempty (CertProduct ≃ₗᵢ[ℝ] Space) := by
  apply LinearIsometryEquiv.nonempty_of_finrank_eq
  simp [CertProduct, CertPlane, Space]



end Problem
