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


theorem certificate_sine_jacobian {r s : ℝ} (hr : 0 < r)
    (hs : s ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    |r * Real.cos s| * (1 / (Real.pi * Real.sqrt (r ^ 2 - (r * Real.sin s) ^ 2))) =
      1 / Real.pi := by
  have hc : 0 < Real.cos s := Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1], hs.2⟩
  have he : r ^ 2 - (r * Real.sin s) ^ 2 = (r * Real.cos s) ^ 2 := by
    linear_combination -(r ^ 2) * Real.sin_sq_add_cos_sq s
  rw [he, Real.sqrt_sq_eq_abs, abs_of_pos (mul_pos hr hc)]
  field_simp [Real.pi_ne_zero, hr.ne', hc.ne']

theorem certificate_sine_image {r : ℝ} (hr : 0 < r) :
    (fun s : ℝ => r * Real.sin s) '' Ioo (-(Real.pi / 2)) (Real.pi / 2) =
      Ioo (-r) r := by
  ext x
  constructor
  · rintro ⟨s, hs, rfl⟩
    have hc : 0 < Real.cos s := Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1], hs.2⟩
    have hl : -1 < Real.sin s := lt_of_le_of_ne (Real.neg_one_le_sin s) (by
      intro h
      have he := Real.sin_sq_add_cos_sq s
      rw [← h] at he
      nlinarith [sq_pos_of_pos hc])
    have hu : Real.sin s < 1 := lt_of_le_of_ne (Real.sin_le_one s) (by
      intro h
      have he := Real.sin_sq_add_cos_sq s
      rw [h] at he
      nlinarith [sq_pos_of_pos hc])
    exact ⟨by linarith [mul_lt_mul_of_pos_left hl hr],
      by linarith [mul_lt_mul_of_pos_left hu hr]⟩
  · intro hx
    have hl : -1 < x / r := (lt_div_iff₀ hr).2 (by linarith [hx.1])
    have hu : x / r < 1 := (div_lt_iff₀ hr).2 (by linarith [hx.2])
    have hsin := Real.sin_arcsin hl.le hu.le
    refine ⟨Real.arcsin (x / r), ⟨?_, ?_⟩, ?_⟩
    · apply lt_of_le_of_ne
      · linarith [Real.neg_pi_div_two_le_arcsin (x / r)]
      · intro h
        rw [← h, Real.sin_neg, Real.sin_pi_div_two] at hsin
        linarith
    · apply lt_of_le_of_ne (Real.arcsin_le_pi_div_two _)
      intro h
      rw [h, Real.sin_pi_div_two] at hsin
      linarith
    · rw [hsin]
      field_simp

#check MeasureTheory.integral_image_eq_integral_abs_deriv_smul
#check MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul
#check Real.strictMonoOn_sin
#check Real.volume_Ioo



end Problem
