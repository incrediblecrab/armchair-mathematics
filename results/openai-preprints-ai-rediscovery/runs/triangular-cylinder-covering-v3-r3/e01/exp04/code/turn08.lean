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


theorem middle_section_square (x y z t : ℝ) (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) :
    t^2 / (x * (x+y) * (x+y+z)) - (t-x)^2 / (x * y * (y+z)) =
      1 / (x+2*y+z) -
        ((x+2*y+z)*t - (x+y)*(x+y+z))^2 /
          ((x+2*y+z)*(x+y)*(x+y+z)*y*(y+z)) := by
  have ha : 0 < x+y := by positivity
  have hb : 0 < x+y+z := by positivity
  have hc : 0 < y+z := by positivity
  have hd : 0 < x+2*y+z := by positivity
  field_simp
  ring

theorem middle_section_maximum (x y z : ℝ) (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) :
    IsGreatest ((fun t : ℝ =>
      t^2 / (x*(x+y)*(x+y+z)) - (t-x)^2 / (x*y*(y+z))) '' Icc x (x+y))
      (1 / (x+2*y+z)) := by
  have hm : 0 < x+2*y+z := by positivity
  let t := (x+y)*(x+y+z)/(x+2*y+z)
  constructor
  · refine ⟨t, ⟨(le_div_iff₀ hm).2 ?_, (div_le_iff₀ hm).2 ?_⟩, ?_⟩
    · nlinarith [mul_pos hy hz, sq_nonneg y]
    · nlinarith [mul_pos hx hy, sq_nonneg y]
    · change _ - _ = _
      rw [middle_section_square x y z t hx hy hz]
      have ht : (x+2*y+z)*t = (x+y)*(x+y+z) := by
        dsimp [t]
        field_simp
      simp [ht]
  · rintro _ ⟨s, _, rfl⟩
    change _ - _ ≤ _
    rw [middle_section_square x y z s hx hy hz]
    exact sub_le_self _ (by positivity)

noncomputable def tripleScore (x y z : ℝ) : ℝ :=
  min |x| (min |(4*x + 8*y + z)/9| |(4*x - 8*y + z)/9|)

theorem tripleScore_maximum :
    IsGreatest {r : ℝ | ∃ x y z : ℝ, |x| ≤ 1 ∧ |y| ≤ 1 ∧ |z| ≤ 1 ∧
        r = tripleScore x y z} (9/13) := by
  constructor
  · refine ⟨9/13, 1, -1, ?_⟩
    norm_num [tripleScore, min_def]
  · rintro _ ⟨x, y, z, hx, hy, hz, rfl⟩
    rw [abs_le] at hx hy hz
    by_contra! h
    simp only [tripleScore, lt_min_iff, lt_abs] at h
    rcases h with ⟨h₁, h₂, h₃⟩
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;>
      rcases h₃ with h₃ | h₃ <;> linarith

theorem tripleScore_gap : (18/13 : ℝ) < Real.sqrt 2 := by
  have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  nlinarith [Real.sqrt_nonneg 2]

noncomputable def regularBrightness (x y z : ℝ) : ℝ :=
  |x+y+z| + |x-y-z| + |-x+y-z| + |-x-y+z|

theorem regularBrightness_minimum :
    IsLeast {r : ℝ | ∃ x y z : ℝ, x^2+y^2+z^2 = 1 ∧ r = regularBrightness x y z}
      (2 * Real.sqrt 2) := by
  have hroot := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  constructor
  · refine ⟨Real.sqrt 2 / 2, Real.sqrt 2 / 2, 0, by nlinarith, ?_⟩
    unfold regularBrightness
    have hr := Real.sqrt_nonneg 2
    rw [abs_of_nonneg (by linarith : 0 ≤ Real.sqrt 2/2 + Real.sqrt 2/2 + 0),
        abs_of_nonneg (by linarith : 0 ≤ Real.sqrt 2/2 - Real.sqrt 2/2 - 0),
        abs_of_nonneg (by linarith : 0 ≤ -(Real.sqrt 2/2) + Real.sqrt 2/2 - 0),
        abs_of_nonpos (by linarith : -(Real.sqrt 2/2) - Real.sqrt 2/2 + 0 ≤ 0)]
    ring
  · rintro _ ⟨x,y,z,hu,rfl⟩
    set W := regularBrightness x y z with hW
    have p := le_abs_self (x+y+z)
    have p' := neg_le_abs (x+y+z)
    have q := le_abs_self (x-y-z)
    have q' := neg_le_abs (x-y-z)
    have r := le_abs_self (-x+y-z)
    have r' := neg_le_abs (-x+y-z)
    have s := le_abs_self (-x-y+z)
    have s' := neg_le_abs (-x-y+z)
    unfold regularBrightness at hW
    have hx : 4*|x| ≤ W := by
      rcases abs_cases x with h|h <;> rw [h.1] <;> linarith
    have hy : 4*|y| ≤ W := by
      rcases abs_cases y with h|h <;> rw [h.1] <;> linarith
    have hz : 4*|z| ≤ W := by
      rcases abs_cases z with h|h <;> rw [h.1] <;> linarith
    have hsum : 2*(|x|+|y|+|z|) ≤ W := by
      rcases abs_cases x with a|a <;> rcases abs_cases y with b|b <;>
        rcases abs_cases z with c|c <;> rw [a.1,b.1,c.1] <;> linarith
    have hw : 0 ≤ W := by linarith [abs_nonneg x]
    have hs (v : ℝ) (h : 4*|v| ≤ W) : 4*v^2 ≤ W*|v| := by
      nlinarith only [mul_le_mul_of_nonneg_right h (abs_nonneg v), sq_abs v]
    by_contra! h
    have hc := mul_self_lt_mul_self hw h
    nlinarith only [hc, hroot, hu, hs x hx, hs y hy, hs z hz,
      mul_le_mul_of_nonneg_left hsum hw]



end Problem
