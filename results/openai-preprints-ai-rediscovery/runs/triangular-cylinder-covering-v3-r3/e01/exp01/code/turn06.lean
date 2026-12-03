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


noncomputable def fiberLength (S : Set (ℝ × ℝ)) (t : ℝ) : ℝ :=
  (volume (Prod.mk t ⁻¹' S)).toReal

lemma fiberLength_fubini {S : Set (ℝ × ℝ)} (hm : MeasurableSet S) (hf : volume S ≠ ⊤) :
    Integrable (fiberLength S) ∧ (∫ t, fiberLength S t) = (volume S).toReal := by
  have hprod : volume S = ∫⁻ t : ℝ, volume (Prod.mk t ⁻¹' S) := by
    rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_apply hm]
  have hmeas := (measurable_measure_prodMk_left (ν := (volume : Measure ℝ)) hm).aemeasurable
      (μ := (volume : Measure ℝ))
  have hfin : (∫⁻ t : ℝ, volume (Prod.mk t ⁻¹' S)) ≠ ⊤ := hprod ▸ hf
  have hae : ∀ᵐ t : ℝ, volume (Prod.mk t ⁻¹' S) < ⊤ := by
    first | exact ae_lt_top' hmeas hfin | exact ae_lt_top' hmeas (lt_top_iff_ne_top.mpr hfin)
  unfold fiberLength
  refine ⟨?_, ?_⟩
  · first
    | exact integrable_toReal_of_lintegral_ne_top hmeas hfin
    | exact ENNReal.integrable_toReal hmeas hfin
    | refine ⟨(ENNReal.measurable_toReal.comp_aemeasurable hmeas).aestronglyMeasurable, ?_⟩
      change (∫⁻ t : ℝ, ‖(volume (Prod.mk t ⁻¹' S)).toReal‖ₑ) < ⊤
      apply lt_of_le_of_lt (lintegral_mono (g := fun t : ℝ => volume (Prod.mk t ⁻¹' S)) ?_)
        (lt_top_iff_ne_top.mpr hfin)
      intro t
      rw [Real.enorm_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.ofReal_toReal_le
  · rw [integral_toReal hmeas hae, ← hprod]

lemma fiberLength_interval {S : Set (ℝ × ℝ)} (hm : MeasurableSet S) (hf : volume S ≠ ⊤)
    {a b : ℝ} (hab : a ≤ b) (hs : ∀ p ∈ S, p.1 ∈ Icc a b) :
    (∫ t in a..b, fiberLength S t) = (volume S).toReal := by
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact (fiberLength_fubini hm hf).2
  · intro t ht
    have he : Prod.mk t ⁻¹' S = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro y hy
      exact ht (hs (t,y) hy)
    simp [fiberLength, he]

example : (Measure.euclideanHausdorffMeasure 2 : Measure (EuclideanSpace ℝ (Fin 2))) =
    volume := by
  have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  rw [← hd]
  exact?

#check intervalIntegral.integral_comp_mul_add
#check intervalIntegral.integral_comp_add_mul
#check intervalIntegral.integral_comp_mul_left
#check intervalIntegral.integral_comp_add_right
#check Integrable.intervalIntegrable
#check MeasurableEquiv.finTwoArrow
#check EuclideanSpace.volume_preserving_measurableEquiv



end Problem
