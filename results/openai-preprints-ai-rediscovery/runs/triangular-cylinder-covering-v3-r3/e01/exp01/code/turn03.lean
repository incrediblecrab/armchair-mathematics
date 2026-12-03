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

lemma slice_tent_lower {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Icc (-1 : ℝ) 1) f)
    (hl : 0 ≤ f (-1)) (hr : 0 ≤ f 1) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    (1 - |t|) * f 0 ≤ f t := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by constructor <;> norm_num
  have hL : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by constructor <;> norm_num
  have hR : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by constructor <;> norm_num
  rcases le_total 0 t with hp | hn
  · have h := hf.2 h0 hR (sub_nonneg.mpr ht.2) hp (by ring : (1 - t) + t = 1)
    simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at h
    rw [abs_of_nonneg hp]
    linarith [mul_nonneg hp hr]
  · have ha : 0 ≤ 1 + t := by linarith [ht.1]
    have hb : 0 ≤ -t := neg_nonneg.mpr hn
    have h := hf.2 h0 hL ha hb (by ring : (1 + t) + -t = 1)
    simp only [smul_eq_mul, mul_zero, mul_neg, mul_one, neg_neg, zero_add] at h
    rw [abs_of_nonpos hn, sub_neg_eq_add]
    linarith [mul_nonneg hb hl]

lemma slice_reflection_upper {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Icc (-1 : ℝ) 1) f)
    {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) : f t + f (-t) ≤ 2 * f 0 := by
  have hn : -t ∈ Icc (-1 : ℝ) 1 := by constructor <;> linarith [ht.1, ht.2]
  have h := hf.2 ht hn (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (0 : ℝ) ≤ 1/2)
    (by norm_num : (1/2 : ℝ) + 1/2 = 1)
  simp only [smul_eq_mul] at h
  rw [show (1 / 2 : ℝ) * t + 1 / 2 * -t = 0 by ring] at h
  linarith

lemma slice_integral_upper {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Icc (-1 : ℝ) 1) f)
    (hi : IntervalIntegrable f volume (-1) 1)
    (hr : IntervalIntegrable (fun t => f (-t)) volume (-1) 1) :
    (∫ t in (-1 : ℝ)..1, f t) ≤ 2 * f 0 := by
  have h := intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
    (hi.add hr) (g := fun _ => 2 * f 0) (by exact intervalIntegrable_const)
    (fun t ht => slice_reflection_upper hf ht)
  change (∫ t in (-1 : ℝ)..1, f t + f (-t)) ≤ (∫ _ in (-1 : ℝ)..1, 2 * f 0) at h
  rw [intervalIntegral.integral_add hi hr, intervalIntegral.integral_comp_neg,
    intervalIntegral.integral_const] at h
  simp only [neg_neg, smul_eq_mul] at h
  linarith

lemma slice_tent_integral : (∫ t in (-1 : ℝ)..1, 1 - |t|) = 1 := by
  have hc : Continuous (fun t : ℝ => 1 - |t|) := continuous_const.sub continuous_abs
  have hpos : (∫ t in (0 : ℝ)..1, 1 - |t|) = 1 / 2 := by
    calc
      _ = ∫ t in (0 : ℝ)..1, 1 - t := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
        change 1 - |t| = 1 - t
        rw [abs_of_nonneg ht.1]
      _ = (∫ _ in (0 : ℝ)..1, (1 : ℝ)) - (∫ t in (0 : ℝ)..1, t) :=
        intervalIntegral.integral_sub (f := fun _ : ℝ => (1 : ℝ)) (g := fun t : ℝ => t)
          intervalIntegrable_const (continuous_id.intervalIntegrable _ _)
      _ = 1 / 2 := by
        rw [intervalIntegral.integral_const, integral_id]
        norm_num
  have hneg := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1)
    (fun t : ℝ => 1 - |t|)
  simp only [abs_neg, neg_zero] at hneg
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (-1) 0) (hc.intervalIntegrable 0 1), ← hneg, hpos]
  norm_num

lemma slice_profiles_half {D : Type*} (F : D → ℝ → ℝ) (cost : ℝ → ℝ) (A : ℝ)
    (hconc : ∀ d, ConcaveOn ℝ (Icc (-1 : ℝ) 1) (F d))
    (hends : ∀ d, 0 ≤ F d (-1) ∧ 0 ≤ F d 1)
    (hint : ∀ d, IntervalIntegrable (F d) volume (-1) 1)
    (hrefl : ∀ d, IntervalIntegrable (fun t => F d (-t)) volume (-1) 1)
    (hshadow : ∀ d, A ≤ ∫ t in (-1 : ℝ)..1, F d t)
    (hcost : IntervalIntegrable cost volume (-1) 1)
    (hplank : ∀ t ∈ Icc (-1 : ℝ) 1, ∀ b : ℝ, (∀ d, b ≤ F d t) → b ≤ cost t) :
    A / 2 ≤ ∫ t in (-1 : ℝ)..1, cost t := by
  have hmid (d : D) : A / 2 ≤ F d 0 := by
    linarith [hshadow d, slice_integral_upper (hconc d) (hint d) (hrefl d)]
  have hc : Continuous (fun t : ℝ => A / 2 * (1 - |t|)) :=
    continuous_const.mul (continuous_const.sub continuous_abs)
  have h := intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
    (hc.intervalIntegrable (-1) 1) hcost (fun t ht => by
      apply hplank t ht
      intro d
      have ha : 0 ≤ 1 - |t| := sub_nonneg.mpr (abs_le.mpr ⟨ht.1, ht.2⟩)
      calc
        A / 2 * (1 - |t|) ≤ F d 0 * (1 - |t|) := mul_le_mul_of_nonneg_right (hmid d) ha
        _ = (1 - |t|) * F d 0 := mul_comm _ _
        _ ≤ F d t := slice_tent_lower (hconc d) (hends d).1 (hends d).2 ht)
  simpa only [intervalIntegral.integral_const_mul, slice_tent_integral, mul_one] using h

lemma slice_width_concave {S : Set (ℝ × ℝ)} (hS : Convex ℝ S)
    {I : Set ℝ} (hI : Convex ℝ I) {w : ℝ → ℝ}
    (hatt : ∀ t ∈ I, ∃ l r : ℝ, (t, l) ∈ S ∧ (t, r) ∈ S ∧ r - l = w t)
    (hub : ∀ t ∈ I, ∀ l r : ℝ, (t, l) ∈ S → (t, r) ∈ S → r - l ≤ w t) :
    ConcaveOn ℝ I w := by
  refine ⟨hI, ?_⟩
  intro x hx y hy a b ha hb hab
  obtain ⟨lx, rx, hxl, hxr, ex⟩ := hatt x hx
  obtain ⟨ly, ry, hyl, hyr, ey⟩ := hatt y hy
  have hlo : (a*x + b*y, a*lx + b*ly) ∈ S := hS hxl hyl ha hb hab
  have hhi : (a*x + b*y, a*rx + b*ry) ∈ S := hS hxr hyr ha hb hab
  have ht : a*x + b*y ∈ I := hI hx hy ha hb hab
  change a * w x + b * w y ≤ w (a*x + b*y)
  rw [← ex, ← ey]
  calc
    _ = (a*rx + b*ry) - (a*lx + b*ly) := by ring
    _ ≤ _ := hub _ ht _ _ hlo hhi



end Problem
