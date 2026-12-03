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


def fiberBarySimplex : Set (Fin 4 → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

noncomputable def fiberBaryOffset (w : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun i => max 0 (-w i)

theorem fiberBary_overlap (w : Fin 4 → ℝ) (hw : ∑ i, w i = 0)
    (hk : 0 < 1 - ∑ i, fiberBaryOffset w i) :
    fiberBarySimplex ∩ (fun x => x + w) ⁻¹' fiberBarySimplex =
      (fun y => fiberBaryOffset w + (1 - ∑ i, fiberBaryOffset w i) • y) ''
        fiberBarySimplex := by
  let b := fiberBaryOffset w
  let k := 1 - ∑ i, b i
  have hk' : 0 < k := hk
  ext x
  constructor
  · rintro ⟨⟨hx, hs⟩, hxw⟩
    have hl (i : Fin 4) : b i ≤ x i := by
      have hi : 0 ≤ x i + w i := hxw.1 i
      exact max_le (hx i) (by linarith)
    refine ⟨fun i => (x i - b i) / k, ⟨fun i => div_nonneg (sub_nonneg.mpr (hl i)) hk'.le,
      ?_⟩, ?_⟩
    · rw [← Finset.sum_div, Finset.sum_sub_distrib, hs]
      exact div_self hk'.ne'
    · funext i
      change b i + k * ((x i - b i) / k) = x i
      field_simp [hk'.ne']; ring
  · rintro ⟨y, ⟨hy, hs⟩, rfl⟩
    have hsum : ∑ i, (b i + k * y i) = 1 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hs, mul_one]
      dsimp only [k]
      ring
    have hn (i : Fin 4) : 0 ≤ k * y i := mul_nonneg hk'.le (hy i)
    refine ⟨⟨fun i => add_nonneg (le_max_left _ _) (hn i), hsum⟩, ⟨?_, ?_⟩⟩
    · intro i
      change 0 ≤ b i + k * y i + w i
      have hi : -w i ≤ b i := le_max_right _ _
      linarith [hn i]
    · change ∑ i, (b i + k * y i + w i) = 1
      rw [Finset.sum_add_distrib, hsum, hw, add_zero]

theorem fiberTetra_overlap (F : (Fin 4 → ℝ) →ₗ[ℝ] Space)
    (hinj : InjOn F {x : Fin 4 → ℝ | ∑ i, x i = 1})
    (w : Fin 4 → ℝ) (hw : ∑ i, w i = 0)
    (hk : 0 < 1 - ∑ i, fiberBaryOffset w i) :
    (F '' fiberBarySimplex) ∩ (fun z => z + F w) ⁻¹' (F '' fiberBarySimplex) =
      (fun z => F (fiberBaryOffset w) + (1 - ∑ i, fiberBaryOffset w i) • z) ''
        (F '' fiberBarySimplex) := by
  have he : F '' (fiberBarySimplex ∩ (fun x => x + w) ⁻¹' fiberBarySimplex) =
      (F '' fiberBarySimplex) ∩ (fun z => z + F w) ⁻¹' (F '' fiberBarySimplex) := by
    ext z
    constructor
    · rintro ⟨x, ⟨hx, hxw⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, ⟨x + w, hxw, F.map_add x w⟩⟩
    · rintro ⟨⟨x, hx, rfl⟩, y, hy, heq⟩
      have hsum : ∑ i, (x + w) i = 1 := by
        simp only [Pi.add_apply, Finset.sum_add_distrib, hx.2, hw, add_zero]
      have heq' : F y = F x + F w := heq
      have hxy : y = x + w := hinj hy.2 hsum (heq'.trans (F.map_add x w).symm)
      have hxw : x + w ∈ fiberBarySimplex := by simpa only [← hxy] using hy
      exact ⟨x, ⟨hx, hxw⟩, rfl⟩
  rw [← he, fiberBary_overlap w hw hk]
  simp only [Set.image_image, map_add, map_smul]

theorem fiberBary_scale (w : Fin 4 → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    fiberBaryOffset (t • w) = t • fiberBaryOffset w := by
  funext i
  change max 0 (-(t * w i)) = t * max 0 (-w i)
  rcases le_total (w i) 0 with hi | hi
  · simp only [max_eq_right (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos ht hi)),
      max_eq_right (neg_nonneg.mpr hi), mul_neg]
  · simp only [max_eq_left (neg_nonpos.mpr (mul_nonneg ht hi)),
      max_eq_left (neg_nonpos.mpr hi), mul_zero]

theorem fiberBary_scaledMass (w : Fin 4 → ℝ) (hn : ∑ i, fiberBaryOffset w i = 1)
    {t : ℝ} (ht : 0 ≤ t) : ∑ i, fiberBaryOffset (t • w) i = t := by
  rw [fiberBary_scale w ht]
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hn, mul_one]

theorem fiberBary_fullChord (w : Fin 4 → ℝ) (hw : ∑ i, w i = 0)
    (hn : ∑ i, fiberBaryOffset w i = 1) :
    fiberBaryOffset w ∈ fiberBarySimplex ∧
      fiberBaryOffset w + w ∈ fiberBarySimplex := by
  refine ⟨⟨fun i => le_max_left _ _, hn⟩, ⟨?_, ?_⟩⟩
  · intro i
    have hi : -w i ≤ fiberBaryOffset w i := le_max_right _ _
    change 0 ≤ fiberBaryOffset w i + w i
    linarith
  · simp only [Pi.add_apply, Finset.sum_add_distrib, hn, hw, add_zero]

theorem fiberBary_noLonger (w : Fin 4 → ℝ) (hn : ∑ i, fiberBaryOffset w i = 1)
    {t : ℝ} (ht : 0 ≤ t) {x : Fin 4 → ℝ}
    (hx : x ∈ fiberBarySimplex) (he : x + t • w ∈ fiberBarySimplex) : t ≤ 1 := by
  calc
    t = ∑ i, fiberBaryOffset (t • w) i := (fiberBary_scaledMass w hn ht).symm
    _ ≤ ∑ i, x i := by
      apply Finset.sum_le_sum
      intro i _
      have hi : 0 ≤ x i + (t • w) i := he.1 i
      exact max_le (hx.1 i) (by linarith)
    _ = 1 := hx.2

theorem fiberTetra_tentLevels (F : (Fin 4 → ℝ) →ₗ[ℝ] Space)
    (hinj : InjOn F {x : Fin 4 → ℝ | ∑ i, x i = 1})
    (w : Fin 4 → ℝ) (hw : ∑ i, w i = 0) (hn : ∑ i, fiberBaryOffset w i = 1)
    (u : Space) {t : ℝ} (ht : 0 ≤ t) (ht₁ : t < 1) :
    projection u '' ((F '' fiberBarySimplex) ∩
        (fun z => z + t • F w) ⁻¹' (F '' fiberBarySimplex)) =
      (fun z => t • projection u (F (fiberBaryOffset w)) + (1 - t) • z) ''
        (projection u '' (F '' fiberBarySimplex)) := by
  have hs : ∑ i, (t • w) i = 0 := by
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hw, mul_zero]
  have hm := fiberBary_scaledMass w hn ht
  have h := fiberTetra_overlap F hinj (t • w) hs (by rw [hm]; exact sub_pos.mpr ht₁)
  rw [hm, fiberBary_scale w ht] at h
  simp only [map_smul] at h
  have hp (p q : Space) (a b : ℝ) :
      projection u (a • p + b • q) = a • projection u p + b • projection u q := by
    simp only [projection, inner_add_right, inner_smul_right]
    module
  rw [h]
  simp only [Set.image_image, hp]

theorem fiberBary_vertex_full (w : Fin 4 → ℝ) (hw : ∑ i, w i = 0)
    (hn : ∑ i, fiberBaryOffset w i = 1) (j : Fin 4)
    {t : ℝ} (ht : 0 < t)
    (hv : (fun i => (if i = j then 1 else 0) + t * w i) ∈ fiberBarySimplex) :
    (fun i => (if i = j then 1 else 0) + w i) ∈ fiberBarySimplex := by
  have hb : fiberBaryOffset w j ≤ 1 := by
    rw [← hn]
    exact Finset.single_le_sum (fun i _ => (le_max_left 0 (-w i))) (Finset.mem_univ j)
  refine ⟨?_, ?_⟩
  · intro i
    by_cases hij : i = j
    · subst i
      simp only [if_pos rfl]
      have hj : -w j ≤ fiberBaryOffset w j := le_max_right _ _
      linarith
    · have hi : 0 ≤ (if i = j then 1 else 0) + t * w i := hv.1 i
      rw [if_neg hij, zero_add] at hi
      simp only [if_neg hij, zero_add]
      by_contra! hneg
      exact (not_lt_of_ge hi) (mul_neg_of_pos_of_neg ht hneg)
  · simp [Finset.sum_add_distrib, hw]



end Problem
