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


theorem fiberProfile_cross {H : ℝ → ℝ}
    (hH : ConcaveOn ℝ (Icc (0 : ℝ) 1) H) (h1 : 0 ≤ H 1)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    H x * (1 - y) ≤ H y * (1 - x) := by
  by_cases he : x = 1
  · have he' : y = 1 := by linarith
    simp [he, he']
  have hd : 0 < 1 - x := by
    have := lt_of_le_of_ne (hxy.trans hy) he
    linarith
  let a := (1 - y) / (1 - x)
  let b := (y - x) / (1 - x)
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hy) hd.le
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hxy) hd.le
  have hab : a + b = 1 := by
    dsimp [a, b]
    field_simp [hd.ne'] <;> ring
  have hz : a * x + b * 1 = y := by
    dsimp [a, b]
    field_simp [hd.ne'] <;> ring
  have h := hH.2 (show x ∈ Icc (0 : ℝ) 1 from ⟨hx, hxy.trans hy⟩)
    (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩) ha hb hab
  simp only [smul_eq_mul, hz] at h
  apply (div_le_iff₀ hd).mp
  calc
    H x * (1 - y) / (1 - x) = a * H x := by dsimp [a]; ring
    _ ≤ a * H x + b * H 1 := le_add_of_nonneg_right (mul_nonneg hb h1)
    _ ≤ H y := h

#check intervalIntegral.integral_mono_on
#check intervalIntegral.integral_add_adjacent_intervals
#check intervalIntegral.integral_const_mul
#check ContinuousOn.intervalIntegrable
#check intervalIntegral.integral_sub
#check integral_pow
#check intervalIntegral.integral_congr



end Problem
