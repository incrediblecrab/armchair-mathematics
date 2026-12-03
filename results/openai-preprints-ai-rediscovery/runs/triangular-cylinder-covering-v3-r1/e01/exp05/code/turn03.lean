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


namespace Coplanar

def sectionAt (K : Set Space) (n : Space) (t : ℝ) : Set Space :=
  K ∩ {x | inner ℝ n x = t}

def gaps (S : Set Space) (v : Space) : Set ℝ :=
  (fun p : Space × Space => inner ℝ v p.1 - inner ℝ v p.2) '' (S ×ˢ S)

noncomputable def width (S : Set Space) (v : Space) : ℝ := sSup (gaps S v)

noncomputable def W (K : Set Space) (n v : Space) (t : ℝ) : ℝ :=
  width (sectionAt K n t) v

def fiber (B : Set Space) (n v : Space) (t : ℝ) : Set ℝ :=
  (fun z : Space => inner ℝ v z) '' sectionAt B n t

theorem compact_sectionAt {K : Set Space} (hK : IsCompact K) (n : Space) (t : ℝ) :
    IsCompact (sectionAt K n t) := by
  apply hK.inter_right
  exact isClosed_eq (by fun_prop : Continuous (fun x : Space => inner ℝ n x)) continuous_const

theorem compact_gaps {S : Set Space} (hS : IsCompact S) (v : Space) :
    IsCompact (gaps S v) := by
  apply (hS.prod hS).image
  fun_prop

theorem nonempty_gaps {S : Set Space} (hS : S.Nonempty) (v : Space) :
    (gaps S v).Nonempty := by
  obtain ⟨x, hx⟩ := hS
  exact ⟨_, ⟨(x, x), ⟨hx, hx⟩, rfl⟩⟩

theorem gap_le_width {S : Set Space} (hS : IsCompact S) (v : Space)
    {x y : Space} (hx : x ∈ S) (hy : y ∈ S) :
    inner ℝ v x - inner ℝ v y ≤ width S v := by
  apply le_csSup (compact_gaps hS v).bddAbove
  exact ⟨(x, y), ⟨hx, hy⟩, rfl⟩

theorem width_attained {S : Set Space} (hc : IsCompact S) (hne : S.Nonempty)
    (v : Space) : ∃ x ∈ S, ∃ y ∈ S, inner ℝ v x - inner ℝ v y = width S v := by
  obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, h⟩ :=
    (compact_gaps hc v).sSup_mem (nonempty_gaps hne v)
  exact ⟨x, hx, y, hy, h⟩

theorem mix_mem {K : Set Space} (hc : Convex ℝ K) {n : Space}
    {x y : Space} {p q a b : ℝ} (hx : x ∈ sectionAt K n p)
    (hy : y ∈ sectionAt K n q) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a • x + b • y ∈ sectionAt K n (a*p + b*q) := by
  refine ⟨hc hx.1 hy.1 ha hb hab, ?_⟩
  change inner ℝ n (a • x + b • y) = a*p + b*q
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hx.2, hy.2]

theorem width_mix {K : Set Space} (hk : IsCompact K) (hc : Convex ℝ K)
    (n v : Space) {p q a b : ℝ} (hp : (sectionAt K n p).Nonempty)
    (hq : (sectionAt K n q).Nonempty) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * W K n v p + b * W K n v q ≤ W K n v (a*p + b*q) := by
  obtain ⟨x, hx, y, hy, hxy⟩ := width_attained (compact_sectionAt hk n p) hp v
  obtain ⟨z, hz, w, hw, hzw⟩ := width_attained (compact_sectionAt hk n q) hq v
  have H := gap_le_width (compact_sectionAt hk n (a*p+b*q)) v
    (mix_mem hc hx hz ha hb hab) (mix_mem hc hy hw ha hb hab)
  simp only [inner_add_right, real_inner_smul_right] at H
  unfold W
  rw [← hxy, ← hzw]
  linarith only [H]

theorem section_nonempty_normalized {K : Set Space} (hc : Convex ℝ K) (n : Space)
    {d r s : ℝ} (hl : (sectionAt K n (d-r)).Nonempty)
    (hr : (sectionAt K n (d+r)).Nonempty) (hs : s ∈ Icc (-1 : ℝ) 1) :
    (sectionAt K n (d+s*r)).Nonempty := by
  obtain ⟨x, hx⟩ := hl
  obtain ⟨y, hy⟩ := hr
  have H := mix_mem hc hx hy (a := (1-s)/2) (b := (1+s)/2)
    (by linarith [hs.2]) (by linarith [hs.1]) (by ring)
  rw [show (1-s)/2*(d-r)+(1+s)/2*(d+r) = d+s*r by ring] at H
  exact ⟨_, H⟩

theorem width_tent_and_pair {K : Set Space} (hk : IsCompact K) (hc : Convex ℝ K)
    (n v : Space) {d r s : ℝ} (hl : (sectionAt K n (d-r)).Nonempty)
    (hr : (sectionAt K n (d+r)).Nonempty) (hs : s ∈ Icc (-1 : ℝ) 1) :
    (1-|s|) * W K n v d ≤ W K n v (d+s*r) ∧
    W K n v (d+s*r) + W K n v (d-s*r) ≤ 2 * W K n v d := by
  have hmid : (sectionAt K n d).Nonempty := by
    simpa using section_nonempty_normalized hc n hl hr (s := 0) (by constructor <;> norm_num)
  have hn : -s ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hpos := section_nonempty_normalized hc n hl hr hs
  have hneg : (sectionAt K n (d-s*r)).Nonempty := by
    simpa only [neg_mul, ← sub_eq_add_neg] using section_nonempty_normalized hc n hl hr hn
  have nonneg {t : ℝ} (ht : (sectionAt K n t).Nonempty) : 0 ≤ W K n v t := by
    obtain ⟨x, hx⟩ := ht
    simpa [W] using gap_le_width (compact_sectionAt hk n t) v hx hx
  constructor
  · rcases le_or_gt 0 s with h | h
    · rw [abs_of_nonneg h]
      have H := width_mix hk hc n v hmid hr (a := 1-s) (b := s)
        (by linarith [hs.2]) h (by ring)
      rw [show (1-s)*d+s*(d+r) = d+s*r by ring] at H
      linarith only [H, mul_nonneg h (nonneg hr)]
    · rw [abs_of_neg h]
      have H := width_mix hk hc n v hmid hl (a := 1- -s) (b := -s)
        (by linarith [hs.1]) (by linarith) (by ring)
      rw [show (1- -s)*d + -s*(d-r) = d+s*r by ring] at H
      linarith only [H, mul_nonneg (neg_nonneg.mpr h.le) (nonneg hl)]
  · have H := width_mix hk hc n v hpos hneg (a := 1/2) (b := 1/2)
      (by norm_num) (by norm_num) (by norm_num)
    rw [show (1/2)*(d+s*r)+(1/2)*(d-s*r) = d by ring] at H
    linarith only [H]

theorem covers_section {K : Set Space} {m : ℕ} {c : Fin m → Cylinder}
    (h : Covers K c) {n : Space} (hn : ∀ i, inner ℝ n (c i).axis = 0)
    (v : Fin m → Space) (hv : ∀ i, inner ℝ (v i) (c i).axis = 0)
    {z : Space} {t : ℝ} (hz : z ∈ sectionAt K n t) :
    ∃ i, inner ℝ (v i) z ∈ fiber (c i).base n (v i) t := by
  obtain ⟨i, b, hb, r, hr⟩ := h z hz.1
  have ht := hz.2
  change inner ℝ n z = t at ht
  rw [hr, inner_add_right, real_inner_smul_right, hn i, mul_zero, add_zero] at ht
  refine ⟨i, b, ⟨hb, ht⟩, ?_⟩
  rw [hr, inner_add_right, real_inner_smul_right, hv i, mul_zero, add_zero]

theorem projection_fiber (K : Set Space) {u n v : Space}
    (hn : inner ℝ n u = 0) (hv : inner ℝ v u = 0) (t : ℝ) :
    fiber (projection u '' K) n v t = fiber K n v t := by
  have eqcoord (a : Space) (ha : inner ℝ a u = 0) (x : Space) :
      inner ℝ a (projection u x) = inner ℝ a x := by
    simp [projection, inner_sub_right, real_inner_smul_right, ha]
  ext q
  constructor
  · rintro ⟨z, ⟨⟨x, hx, rfl⟩, ht⟩, hq⟩
    exact ⟨x, ⟨hx, (eqcoord n hn x).symm.trans ht⟩, (eqcoord v hv x).symm.trans hq⟩
  · rintro ⟨x, ⟨hx, ht⟩, hq⟩
    exact ⟨projection u x, ⟨⟨x, hx, rfl⟩, (eqcoord n hn x).trans ht⟩,
      (eqcoord v hv x).trans hq⟩

theorem volume_fiber {K : Set Space} (hk : IsCompact K) (hc : Convex ℝ K)
    (n v : Space) (t : ℝ) (hne : (sectionAt K n t).Nonempty) :
    volume (fiber K n v t) = ENNReal.ofReal (W K n v t) := by
  obtain ⟨x, hx, y, hy, hxy⟩ := width_attained (compact_sectionAt hk n t) hne v
  have hconv : Convex ℝ (fiber K n v t) := by
    rintro a ⟨z, hz, rfl⟩ b ⟨w, hw, rfl⟩ p q hp hq hpq
    refine ⟨p • z + q • w, ?_, ?_⟩
    · have h := mix_mem hc hz hw hp hq hpq
      rwa [← add_mul, hpq, one_mul] at h
    · simp [inner_add_right, real_inner_smul_right]
  have hi : inner ℝ v x ∈ fiber K n v t := ⟨x, hx, rfl⟩
  have lo : inner ℝ v y ∈ fiber K n v t := ⟨y, hy, rfl⟩
  have heq : fiber K n v t = Icc (inner ℝ v y) (inner ℝ v x) := by
    apply Subset.antisymm
    · rintro q ⟨z, hz, rfl⟩
      have h₁ := gap_le_width (compact_sectionAt hk n t) v hx hz
      have h₂ := gap_le_width (compact_sectionAt hk n t) v hz hy
      exact ⟨by linarith only [h₁, hxy], by linarith only [h₂, hxy]⟩
    · exact hconv.ordConnected.out lo hi
  rw [heq, Real.volume_Icc, hxy]
  rfl

end Coplanar



end Problem
