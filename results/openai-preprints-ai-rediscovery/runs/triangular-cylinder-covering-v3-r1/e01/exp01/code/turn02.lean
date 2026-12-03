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


noncomputable def rectHalf (a b p q w : ℝ) : ℝ :=
  max 0 (min (min (1-2*w) a) ((1-2*w+a)/2-p*w) +
         min (min (1+2*w) b) ((1+2*w+b)/2-q*w) - (1+2*w))

noncomputable def rectCap (a b d w : ℝ) : ℝ :=
  max 0 (min (min a b) ((a+b)/2-d*w))

theorem rectHalf_le_cap (a b p q w : ℝ) (hw : 0 ≤ w) :
    rectHalf a b p q w ≤ rectCap a b (p+q+2) w := by
  unfold rectHalf rectCap
  apply max_le_max_left
  let r := min (min (1-2*w) a) ((1-2*w+a)/2-p*w)
  let s := min (min (1+2*w) b) ((1+2*w+b)/2-q*w)
  change r+s-(1+2*w) ≤ _
  have hr₁ : r ≤ 1-2*w := (min_le_left ..).trans (min_le_left ..)
  have hr₂ : r ≤ a := (min_le_left ..).trans (min_le_right ..)
  have hr₃ : r ≤ (1-2*w+a)/2-p*w := min_le_right .. 
  have hs₁ : s ≤ 1+2*w := (min_le_left ..).trans (min_le_left ..)
  have hs₂ : s ≤ b := (min_le_left ..).trans (min_le_right ..)
  have hs₃ : s ≤ (1+2*w+b)/2-q*w := min_le_right ..
  exact le_min (le_min (by linarith) (by linarith)) (by linarith)

#check intervalIntegral.integral_mono_interval
#check intervalIntegral.integral_mono_on
#check intervalIntegral.integral_add_adjacent_intervals
#check intervalIntegral.integral_congr
#check intervalIntegral.integral_const
#check intervalIntegral.integral_sub
#check intervalIntegral.integral_id
#check intervalIntegral.integral_const_mul
#check integral_id
#check Set.uIcc_of_le
#check Continuous.intervalIntegrable



end Problem
