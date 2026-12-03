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

theorem prefix_le_of_single_crossing
    (f h : ℝ → ℝ) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1)
    (hf : IntervalIntegrable f volume 0 1) (hh : IntervalIntegrable h volume 0 1)
    (hcross : ∀ a ∈ Icc (0 : ℝ) x, h a < f a →
      ∀ b ∈ Icc x 1, h b ≤ f b)
    (hmass : (∫ r in (0 : ℝ)..1, f r) ≤ ∫ r in (0 : ℝ)..1, h r) :
    (∫ r in (0 : ℝ)..x, f r) ≤ ∫ r in (0 : ℝ)..x, h r := by
  have sub₀ : uIcc (0 : ℝ) x ⊆ uIcc 0 1 := by
    rw [uIcc_of_le hx.1, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact Icc_subset_Icc le_rfl hx.2
  have sub₁ : uIcc x (1 : ℝ) ⊆ uIcc 0 1 := by
    rw [uIcc_of_le hx.2, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact Icc_subset_Icc hx.1 le_rfl
  by_cases hall : ∀ a ∈ Icc (0 : ℝ) x, f a ≤ h a
  · exact intervalIntegral.integral_mono_on hx.1 (hf.mono_set sub₀) (hh.mono_set sub₀) hall
  · push Not at hall
    obtain ⟨a, ha, hlt⟩ := hall
    have htail := intervalIntegral.integral_mono_on hx.2
      (hh.mono_set sub₁) (hf.mono_set sub₁) (hcross a ha hlt)
    linarith [intervalIntegral.integral_add_adjacent_intervals
        (hf.mono_set sub₀) (hf.mono_set sub₁),
      intervalIntegral.integral_add_adjacent_intervals
        (hh.mono_set sub₀) (hh.mono_set sub₁)]

theorem concave_cone_cross {g : ℝ → ℝ}
    (hg : ConcaveOn ℝ (Icc (0 : ℝ) 1) g) (hend : 0 ≤ g 1)
    {a b k : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hstart : k * (1 - a) ≤ g a) : k * (1 - b) ≤ g b := by
  rcases eq_or_lt_of_le (hab.trans hb) with he | h
  · have hb' : b = 1 := by linarith
    simpa [hb'] using hend
  let t := (1 - b) / (1 - a)
  have ht : 0 < 1 - a := sub_pos.mpr h
  have ht₀ : 0 ≤ t := div_nonneg (sub_nonneg.mpr hb) ht.le
  have ht₁ : t ≤ 1 := (div_le_one ht).2 (by linarith)
  have htval : t * (1 - a) = 1 - b := div_mul_cancel₀ _ ht.ne'
  have harg : t • a + (1 - t) • (1 : ℝ) = b := by
    simp only [smul_eq_mul]
    linarith [htval]
  have hc := hg.2 (show a ∈ Icc (0 : ℝ) 1 from ⟨ha, h.le⟩)
    (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨by norm_num, le_rfl⟩)
    ht₀ (sub_nonneg.mpr ht₁) (show t + (1 - t) = 1 by ring)
  rw [harg] at hc
  simp only [smul_eq_mul] at hc
  calc
    k * (1 - b) = t * (k * (1 - a)) := by rw [← htval]; ring
    _ ≤ t * g a := mul_le_mul_of_nonneg_left hstart ht₀
    _ ≤ t * g a + (1 - t) * g 1 :=
      le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr ht₁) hend)
    _ ≤ g b := hc

theorem cone_mass (k x : ℝ) :
    (∫ r in (0 : ℝ)..x, 2 * r * (k * (1 - r))) =
      k * (x ^ 2 - (2 / 3 : ℝ) * x ^ 3) := by
  have hi₁ : IntervalIntegrable (fun r : ℝ => r) volume 0 x :=
    continuous_id.intervalIntegrable 0 x
  have hi₂ : IntervalIntegrable (fun r : ℝ => r ^ 2) volume 0 x :=
    (show Continuous (fun r : ℝ => r ^ 2) by fun_prop).intervalIntegrable 0 x
  calc
    _ = ∫ r in (0 : ℝ)..x, (2 * k) * (r - r ^ 2) := by
      apply intervalIntegral.integral_congr
      intro r _
      ring
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub hi₁ hi₂, integral_id, integral_pow]
      norm_num <;> ring

theorem concave_prefix_concentration {g : ℝ → ℝ}
    (hg : ConcaveOn ℝ (Icc (0 : ℝ) 1) g) (hend : 0 ≤ g 1)
    (hi : IntervalIntegrable (fun r => 2 * r * g r) volume 0 1)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (∫ r in (0 : ℝ)..x, 2 * r * g r) ≤
      (3 * x ^ 2 - 2 * x ^ 3) * ∫ r in (0 : ℝ)..1, 2 * r * g r := by
  let M := ∫ r in (0 : ℝ)..1, 2 * r * g r
  let k := 3 * M
  have hcont : Continuous (fun r : ℝ => 2 * r * (k * (1 - r))) := by fun_prop
  have hp := prefix_le_of_single_crossing _ _ x hx hi (hcont.intervalIntegrable 0 1)
    (by
      intro a ha hlt b hb
      have hstart : k * (1 - a) ≤ g a := by
        by_contra! hc
        exact (not_lt_of_ge (mul_le_mul_of_nonneg_left hc.le (by linarith [ha.1]))) hlt
      exact mul_le_mul_of_nonneg_left
        (concave_cone_cross hg hend ha.1 (ha.2.trans hb.1) hb.2 hstart)
        (by linarith [hx.1, hb.1]))
    (by
      change M ≤ ∫ r in (0 : ℝ)..1, 2 * r * (k * (1 - r))
      rw [cone_mass]
      dsimp only [k]
      linarith)
  rw [cone_mass] at hp
  change _ ≤ (3 * x ^ 2 - 2 * x ^ 3) * M
  dsimp only [k] at hp
  linarith

theorem concave_prefix_le_capped_cone {g : ℝ → ℝ} {L k x : ℝ}
    (hg : ConcaveOn ℝ (Icc (0 : ℝ) 1) g) (hend : 0 ≤ g 1)
    (hcap : ∀ r ∈ Icc (0 : ℝ) 1, g r ≤ L)
    (hi : IntervalIntegrable (fun r => 2 * r * g r) volume 0 1)
    (hx : x ∈ Icc (0 : ℝ) 1)
    (hm : (∫ r in (0 : ℝ)..1, 2 * r * g r) ≤
      ∫ r in (0 : ℝ)..1, 2 * r * min L (k * (1 - r))) :
    (∫ r in (0 : ℝ)..x, 2 * r * g r) ≤
      ∫ r in (0 : ℝ)..x, 2 * r * min L (k * (1 - r)) := by
  have hc : Continuous (fun r : ℝ => 2 * r * min L (k * (1 - r))) := by fun_prop
  apply prefix_le_of_single_crossing _ _ x hx hi (hc.intervalIntegrable 0 1) _ hm
  intro a ha hlt b hb
  have hstart : k * (1 - a) ≤ g a := by
    by_contra! h
    have hle := le_min (hcap a ⟨ha.1, ha.2.trans hx.2⟩) h.le
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_left hle (by linarith [ha.1]))) hlt
  exact mul_le_mul_of_nonneg_left
    ((min_le_right L _).trans
      (concave_cone_cross hg hend ha.1 (ha.2.trans hb.1) hb.2 hstart))
    (by linarith [hx.1, hb.1])



end Problem
