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


noncomputable def quarterGridObjectives : Set ℝ :=
  {x | ∃ a b c d e f : ℝ,
    x = 4*a + 12*b + 4*c + 16*d + 24*e + 4*f ∧
    (0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧ 0 ≤ e ∧ 0 ≤ f) ∧
    (2*a + 2*b ≤ 4 ∧ 2*d + e ≤ 4 ∧ 2*f ≤ 4 ∧ 2*b + c ≤ 4 ∧
     2*e ≤ 4 ∧ f ≤ 4 ∧ 2*b ≤ 4 ∧ d ≤ 4 ∧ a ≤ 4 ∧ 2*c ≤ 4 ∧
     e ≤ 4 ∧ b ≤ 4) ∧
    (4*e ≤ 4*Real.sqrt 2 ∧ b+c+f ≤ 4*Real.sqrt 2 ∧
     2*d ≤ 4*Real.sqrt 2 ∧ a ≤ 4*Real.sqrt 2 ∧
     2*e ≤ 4*Real.sqrt 2 ∧ b ≤ 4*Real.sqrt 2)}

theorem quarterGrid_exact :
    IsGreatest quarterGridObjectives (64 + 16*Real.sqrt 2) ∧
    64 + 16*Real.sqrt 2 < 96 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hi : Real.sqrt 2 < 2 := by
    nlinarith only [hs, sq_nonneg (Real.sqrt 2 - 1)]
  have lo : 5 ≤ 4*Real.sqrt 2 := by
    by_contra! h
    nlinarith only [h, hs,
      mul_nonneg (sub_nonneg.mpr h.le) (Real.sqrt_nonneg 2)]
  refine ⟨⟨?_, ?_⟩, by linarith only [hi]⟩
  · refine ⟨1, 1, 2, 2 - Real.sqrt 2 / 2, Real.sqrt 2, 2, ?_⟩
    repeat' apply And.intro
    all_goals linarith only [hi, lo]
  · rintro x ⟨a, b, c, d, e, f, hx, _, ⟨h₁, h₂, h₃, h₄, _⟩, ⟨h₅, _⟩⟩
    linarith only [hx, h₁, h₂, h₃, h₄, h₅]



end Problem
