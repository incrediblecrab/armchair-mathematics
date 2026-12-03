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


#check MeasureTheory.Measure.exists_measurable_le_rnDeriv
#check MeasureTheory.Measure.rnDeriv_le_one
#check MeasureTheory.Measure.rnDeriv_le_rnDeriv
#check MeasureTheory.Measure.rnDeriv_self
#check MeasureTheory.Measure.withDensity_rnDeriv_eq
#check MeasureTheory.integral_withDensity_eq_integral_toReal_smul₀
#check MeasureTheory.integral_withDensity_eq_integral_toReal_smul
#check MeasureTheory.integrable_withDensity_iff_integrable_smul
#check MeasureTheory.integrable_withDensity_iff_integrable_smul₀
#check MeasureTheory.Measure.eq_of_le_of_measure_univ_eq
#check MeasureTheory.Measure.le_restrict
#check MeasureTheory.Measure.restrict_eq_self_of_ae_mem
#check MeasureTheory.integral_mono_measure
#check MeasureTheory.integral_map
#check MeasureTheory.Integrable.of_bound
#check MeasureTheory.Measure.ext_of_charFun
#check MeasureTheory.Measure.ext_of_charFunDual
#check MeasureTheory.charFun_apply
#check MeasureTheory.charFunDual_apply
#check MeasureTheory.charFun_map
#check MeasureTheory.charFun_map_eq
#check MeasureTheory.Measure.ext_of_map_eq
#check ProbabilityTheory.cramerWold
#check ProbabilityTheory.cramer_wold
#check MeasureTheory.integral_eq_zero_iff_of_nonneg_ae
#check MeasureTheory.ae_restrict_mem
#check MeasureTheory.Measure.restrict_mono
#check Real.volume_Icc
#check MeasureTheory.setIntegral_const
#check MeasureTheory.integral_congr_ae

theorem middle_trace_rotation (μ : Measure (ℝ × ℝ))
    (a b : ℝ) (hu : a ^ 2 + b ^ 2 = 1)
    (h₁ : Integrable (fun p : ℝ × ℝ => (a * p.1 + b * p.2) ^ 2) μ)
    (h₂ : Integrable (fun p : ℝ × ℝ => (-b * p.1 + a * p.2) ^ 2) μ)
    (hx : Integrable (fun p : ℝ × ℝ => p.1 ^ 2) μ)
    (hy : Integrable (fun p : ℝ × ℝ => p.2 ^ 2) μ) :
    (∫ p, (a * p.1 + b * p.2) ^ 2 ∂μ) + (∫ p, (-b * p.1 + a * p.2) ^ 2 ∂μ) =
      (∫ p, p.1 ^ 2 ∂μ) + (∫ p, p.2 ^ 2 ∂μ) := by
  rw [← integral_add h₁ h₂, ← integral_add hx hy]
  apply integral_congr_ae
  filter_upwards with p
  calc
    _ = (a ^ 2 + b ^ 2) * (p.1 ^ 2 + p.2 ^ 2) := by ring
    _ = _ := by rw [hu, one_mul]



end Problem
