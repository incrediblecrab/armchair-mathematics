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

theorem cap_flat_integral (a b k : ℝ) :
    (∫ r in a..b, 2 * r * k) = k * (b ^ 2 - a ^ 2) := by
  calc
    _ = ∫ r in a..b, (2 * k) * r := by
      apply intervalIntegral.integral_congr
      intro r _
      ring
    _ = _ := by rw [intervalIntegral.integral_const_mul, integral_id]; ring

theorem cap_slope_integral (a b : ℝ) :
    (∫ r in a..b, 2 * r * (1 - r)) =
      (b ^ 2 - a ^ 2) - (2 / 3 : ℝ) * (b ^ 3 - a ^ 3) := by
  have hi : IntervalIntegrable (fun r : ℝ => r) volume a b :=
    continuous_id.intervalIntegrable a b
  have hj : IntervalIntegrable (fun r : ℝ => r ^ 2) volume a b :=
    (show Continuous (fun r : ℝ => r ^ 2) by fun_prop).intervalIntegrable a b
  calc
    _ = ∫ r in a..b, 2 * (r - r ^ 2) := by
      apply intervalIntegral.integral_congr
      intro r _
      ring
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hi hj,
        integral_id, integral_pow]
      ring

theorem capped_cone_integral {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    (∫ r in (0 : ℝ)..x, 2 * r * min (1 - t) (1 - r)) =
      if x ≤ t then (1 - t) * x ^ 2 else x ^ 2 - (2 / 3 : ℝ) * x ^ 3 - t ^ 3 / 3 := by
  have flat (z : ℝ) (hz : 0 ≤ z) (hzt : z ≤ t) :
      (∫ r in (0 : ℝ)..z, 2 * r * min (1 - t) (1 - r)) = (1 - t) * z ^ 2 := by
    calc
      _ = ∫ r in (0 : ℝ)..z, 2 * r * (1 - t) := by
        apply intervalIntegral.integral_congr
        intro r hr
        rw [uIcc_of_le hz] at hr
        change 2 * r * min (1 - t) (1 - r) = 2 * r * (1 - t)
        rw [min_eq_left (by linarith [hr.2] : 1 - t ≤ 1 - r)]
      _ = _ := by rw [cap_flat_integral]; ring
  split_ifs with h
  · exact flat x hx h
  · have htx : t ≤ x := le_of_lt (lt_of_not_ge h)
    have hc : Continuous (fun r : ℝ => 2 * r * min (1 - t) (1 - r)) := by fun_prop
    have slope : (∫ r in t..x, 2 * r * min (1 - t) (1 - r)) =
        ∫ r in t..x, 2 * r * (1 - r) := by
      apply intervalIntegral.integral_congr
      intro r hr
      rw [uIcc_of_le htx] at hr
      change 2 * r * min (1 - t) (1 - r) = 2 * r * (1 - r)
      rw [min_eq_right (by linarith [hr.1] : 1 - r ≤ 1 - t)]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 t) (hc.intervalIntegrable t x),
      flat t ht le_rfl, slope, cap_slope_integral]
    ring

noncomputable def capPrefix (t x : ℝ) : ℝ :=
  if x ≤ t then 3 * (1 - t) * x ^ 2 / (1 - t ^ 3)
  else (3 * x ^ 2 - 2 * x ^ 3 - t ^ 3) / (1 - t ^ 3)

theorem normalized_capped_cone_integral {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    (∫ r in (0 : ℝ)..x, 2 * r * ((3 / (1 - t ^ 3)) * min (1 - t) (1 - r))) =
      capPrefix t x := by
  calc
    _ = ∫ r in (0 : ℝ)..x, (3 / (1 - t ^ 3)) * (2 * r * min (1 - t) (1 - r)) := by
      apply intervalIntegral.integral_congr
      intro r _
      ring
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, capped_cone_integral hx ht]
      unfold capPrefix
      split_ifs <;> ring

theorem capPrefix_one {t : ℝ} (ht₀ : 0 ≤ t) (ht : t < 1) : capPrefix t 1 = 1 := by
  have h : t ^ 3 < 1 := by
    calc
      _ < (1 : ℝ) ^ 3 := by gcongr
      _ = _ := by norm_num
  rw [capPrefix, if_neg (not_le.mpr ht)]
  field_simp [ne_of_gt (sub_pos.mpr h)]
  ring

theorem capPrefix_tangent {x t q : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t)
    (ht₁ : t < 1) (htq : t ≤ q) :
    capPrefix t x ≤ ((3 - 3 * q) * x ^ 2 + q ^ 3 - t ^ 3) / (1 - t ^ 3) := by
  have hd : 0 ≤ 1 - t ^ 3 := by
    have h : t ^ 3 ≤ (1 : ℝ) ^ 3 := by gcongr <;> linarith
    linarith
  rw [capPrefix]
  split_ifs with h
  · apply div_le_div_of_nonneg_right _ hd
    have ha := mul_nonneg (sq_nonneg (q - t)) (show 0 ≤ q + 2 * t by linarith)
    have hb := mul_nonneg (sub_nonneg.mpr htq)
      (mul_nonneg (sub_nonneg.mpr h) (add_nonneg ht hx))
    nlinarith only [ha, hb]
  · apply div_le_div_of_nonneg_right _ hd
    nlinarith only [mul_nonneg (sq_nonneg (x - q)) (show 0 ≤ 2 * x + q by linarith)]

theorem three_cap_price {t q : ℝ} (x : Fin 3 → ℝ)
    (ht : 0 ≤ t) (htq : t ≤ q) (hq : q < 1) (hq₂ : 6 * q ^ 2 = 1)
    (hthreshold : 1 / 2 - q ≤ 2 * t ^ 3) (hx : ∀ i, 0 ≤ x i)
    (hcover : 1 ≤ ∑ i, capPrefix t (x i)) :
    1 / 2 ≤ ∑ i, (x i) ^ 2 := by
  have ht₁ := lt_of_le_of_lt htq hq
  have hd : 0 < 1 - t ^ 3 := by
    have h : t ^ 3 < (1 : ℝ) ^ 3 := by gcongr
    linarith
  have bound (i : Fin 3) := (le_div_iff₀ hd).mp (capPrefix_tangent (hx i) ht ht₁ htq)
  rw [Fin.sum_univ_three] at hcover ⊢
  by_contra! hsmall
  have hgap := mul_lt_mul_of_pos_left hsmall (show 0 < 3 - 3 * q by linarith)
  have hc := mul_le_mul_of_nonneg_right hcover hd.le
  have hcube := congrArg (fun z : ℝ => z * q) hq₂
  dsimp only at hcube
  nlinarith only [bound 0, bound 1, bound 2, hgap, hc, hcube, hthreshold]



end Problem
