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


open scoped Interval
open intervalIntegral

#check intervalIntegral.integral_mono_on
#check intervalIntegral.integral_nonneg
#check intervalIntegral.integral_add_adjacent_intervals
#check intervalIntegral.integral_congr
#check intervalIntegral.integral_const_mul
#check intervalIntegral.integral_sub
#check intervalIntegral.integral_mul_const
#check intervalIntegral.integral_pow
#check Continuous.intervalIntegrable
#check IntervalIntegrable.mono_set
#check Set.uIcc_of_le
#check integral_id
#check integral_pow
#check Continuous.min
#check min_eq_right
#check Fin.sum_univ_three
#check Real.sq_sqrt

/-- A single crossing bounds all prefixes, even if the total masses are unequal. -/
theorem prefix_le_of_single_crossing
    (f h : ℝ → ℝ) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1)
    (hf₀ : IntervalIntegrable f volume 0 x) (hf₁ : IntervalIntegrable f volume x 1)
    (hh₀ : IntervalIntegrable h volume 0 x) (hh₁ : IntervalIntegrable h volume x 1)
    (hcross : ∀ a ∈ Icc (0 : ℝ) x, h a < f a →
      ∀ b ∈ Icc x 1, h b ≤ f b)
    (hmass : (∫ r in (0 : ℝ)..1, f r) ≤ ∫ r in (0 : ℝ)..1, h r) :
    (∫ r in (0 : ℝ)..x, f r) ≤ ∫ r in (0 : ℝ)..x, h r := by
  by_cases hall : ∀ a ∈ Icc (0 : ℝ) x, f a ≤ h a
  · exact intervalIntegral.integral_mono_on hx.1 hf₀ hh₀ hall
  · push_neg at hall
    obtain ⟨a, ha, hlt⟩ := hall
    have htail := intervalIntegral.integral_mono_on hx.2 hh₁ hf₁ (hcross a ha hlt)
    linarith [intervalIntegral.integral_add_adjacent_intervals hf₀ hf₁,
      intervalIntegral.integral_add_adjacent_intervals hh₀ hh₁]



end Problem
