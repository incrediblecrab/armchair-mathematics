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


private theorem slice_midpoint_pair
    {w v : ℝ → ℝ} (hw : ConcaveOn ℝ (Icc 0 1) w)
    (hv : ConcaveOn ℝ (Icc 0 1) v) (h0 : 0 ≤ w 0) (h1 : 0 ≤ w 1)
    (hm : v (1/2) = w (1/2)) {t : ℝ} (ht : t ∈ Icc 0 (1/2 : ℝ)) :
    4*t*w (1/2) ≤ w t + w (1-t) ∧ v t + v (1-t) ≤ 2*w (1/2) := by
  obtain ⟨ht0, ht1⟩ := ht
  have hz : (0 : ℝ) ∈ Icc 0 1 := ⟨by norm_num, by norm_num⟩
  have ho : (1 : ℝ) ∈ Icc 0 1 := ⟨by norm_num, by norm_num⟩
  have hh : (1/2 : ℝ) ∈ Icc 0 1 := ⟨by norm_num, by norm_num⟩
  have ha : 0 ≤ 1-2*t := by linarith
  have hb : 0 ≤ 2*t := by linarith
  have hl := hw.2 hz hh ha hb (by ring)
  have hr := hw.2 ho hh ha hb (by ring)
  simp only [smul_eq_mul] at hl hr
  rw [show (1-2*t)*0 + 2*t*(1/2) = t by ring] at hl
  rw [show (1-2*t)*1 + 2*t*(1/2) = 1-t by ring] at hr
  have htl : t ∈ Icc (0 : ℝ) 1 := ⟨ht0, by linarith⟩
  have htr : 1-t ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hmid := hv.2 htl htr (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul] at hmid
  rw [show 1/2*t + 1/2*(1-t) = (1/2 : ℝ) by ring, hm] at hmid
  constructor
  · linarith only [hl, hr, mul_nonneg ha h0, mul_nonneg ha h1]
  · linarith only [hmid]

private theorem slice_reflect_integral (f : ℝ → ℝ) (a b d : ℝ) :
    (∫ t in a..b, f (d-t)) = ∫ t in (d-b)..(d-a), f t := by
  first | apply intervalIntegral.integral_comp_sub_left | exact?

private theorem slice_fold_integral (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ t in (0:ℝ)..(1/2:ℝ), f t + f (1-t)) = ∫ t in (0:ℝ)..1, f t := by
  have hrev := slice_reflect_integral f 0 (1/2) 1
  rw [show (1:ℝ)-1/2 = 1/2 by norm_num, sub_zero] at hrev
  have cf : Continuous (fun t : ℝ => f (1-t)) :=
    hf.comp (continuous_const.sub continuous_id)
  rw [intervalIntegral.integral_add (hf.intervalIntegrable _ _)
    (cf.intervalIntegrable _ _), hrev]
  exact intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)

-- w is minimum slice width; v is width in a fixed transverse direction
-- minimizing width at the middle slice. Their integrals are respectively
-- strip-cover cost and a single projection area, in normalized height.
theorem shared_slice_integral_half_bound
    {w v : ℝ → ℝ} (cw : Continuous w) (cv : Continuous v)
    (hw : ConcaveOn ℝ (Icc 0 1) w) (hv : ConcaveOn ℝ (Icc 0 1) v)
    (h0 : 0 ≤ w 0) (h1 : 0 ≤ w 1) (hm : v (1/2) = w (1/2)) :
    (∫ t in (0:ℝ)..1, v t) / 2 ≤ ∫ t in (0:ℝ)..1, w t := by
  let A (t : ℝ) := w t + w (1-t)
  have cA : Continuous A := cw.add (cw.comp (continuous_const.sub continuous_id))
  have cr : Continuous (fun t : ℝ => A (1/2-t)) :=
    cA.comp (continuous_const.sub continuous_id)
  have cV : Continuous (fun t : ℝ => v t + v (1-t)) :=
    cv.add (cv.comp (continuous_const.sub continuous_id))
  have hmono : (∫ t in (0:ℝ)..(1/2:ℝ), v t + v (1-t)) ≤
      ∫ t in (0:ℝ)..(1/2:ℝ), A t + A (1/2-t) := by
    apply intervalIntegral.integral_mono_on (by norm_num) (cV.intervalIntegrable _ _)
      ((cA.add cr).intervalIntegrable _ _)
    intro t ht
    have h := slice_midpoint_pair hw hv h0 h1 hm ht
    have ht' : 1/2-t ∈ Icc (0:ℝ) (1/2) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have h' := (slice_midpoint_pair hw hv h0 h1 hm ht').1
    dsimp only [A]
    linarith only [h.1, h.2, h']
  have hrev := slice_reflect_integral A 0 (1/2) (1/2)
  rw [sub_self, sub_zero] at hrev
  have hA : (∫ t in (0:ℝ)..(1/2:ℝ), A t) = ∫ t in (0:ℝ)..1, w t :=
    slice_fold_integral w cw
  rw [slice_fold_integral v cv, intervalIntegral.integral_add
    (cA.intervalIntegrable _ _) (cr.intervalIntegrable _ _), hrev, hA] at hmono
  linarith only [hmono]



end Problem
