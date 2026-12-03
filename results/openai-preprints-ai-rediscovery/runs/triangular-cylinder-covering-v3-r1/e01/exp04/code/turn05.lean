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


theorem slab_interval_bound (a b p q FL FR GL GR : ℝ)
    (hab : a ≤ b) (hp : p ≤ b) (hq : a ≤ q) (hpq : p ≤ q)
    (hL : 0 ≤ GL) (hR : 0 ≤ GR) :
    min (FR - FL + a * (GR - GL)) (FR - FL + b * (GR - GL)) ≤
      FR + q * GR - (FL + p * GL) := by
  have hs : max a p ≤ q := max_le hq hpq
  have ht : max a p ≤ b := max_le hab hp
  have hr := mul_le_mul_of_nonneg_right hs hR
  have hl := mul_le_mul_of_nonneg_right (le_max_right a p) hL
  have hm : FR - FL + max a p * (GR - GL) ≤
      FR + q * GR - (FL + p * GL) := by linarith only [hr, hl]
  apply le_trans _ hm
  rcases le_total GL GR with h | h
  · apply le_trans (min_le_left _ _)
    exact add_le_add_left
      (mul_le_mul_of_nonneg_right (le_max_left a p) (sub_nonneg.mpr h)) _
  · apply le_trans (min_le_right _ _)
    exact add_le_add_left
      (mul_le_mul_of_nonpos_right ht (sub_nonpos.mpr h)) _

theorem slab_middle_peak_bound (a b t : ℝ) (ha : 0 ≤ a)
    (hab : a < b) (hb : b ≤ 1) :
    1 - ((b-t)^2/b + (t-a)^2/(1-a))/(b-a) ≤ 1/(1+b-a) := by
  have h₁ : 0 < b := by linarith
  have h₂ : 0 < 1-a := by linarith
  have h₃ : 0 < b-a := by linarith
  have h₄ : 0 < 1+b-a := by linarith
  have he :
      1/(1+b-a) - (1 - ((b-t)^2/b + (t-a)^2/(1-a))/(b-a)) =
        ((1-a)*(b-t)-b*(t-a))^2 / (b*(1-a)*(b-a)*(1+b-a)) := by
    field_simp [ne_of_gt h₁, ne_of_gt h₂, ne_of_gt h₃, ne_of_gt h₄] <;> ring
  apply sub_nonneg.mp
  rw [he]
  positivity

theorem slab_partition_certificate (n k : ℕ) (δ : ℝ) (F G C : ℕ → ℝ)
    (hk : k ≤ n) (hδ : 0 ≤ δ) (hF : F n - F 0 = 1) (hG : G n = 0)
    (hup : ∀ i < k, G i ≤ G (i+1))
    (hdown : ∀ i, k ≤ i → i < n → G (i+1) ≤ G i)
    (hc : ∀ i < n, min (F (i+1) - F i)
      (F (i+1) - F i + δ * (G (i+1) - G i)) ≤ C i)
    (hpeak : G k ≤ 1/(1+δ)) :
    1/(1+δ) ≤ ∑ i ∈ Finset.range n, C i := by
  let V (i : ℕ) := F i + if i ≤ k then 0 else δ * (G i - G k)
  have vl (i : ℕ) (hi : i ≤ k) : V i = F i := by simp [V, hi]
  have vr (i : ℕ) (hi : k ≤ i) : V i = F i + δ * (G i - G k) := by
    rcases eq_or_lt_of_le hi with h | h
    · subst i
      simp [V]
    · simp [V, not_le.mpr h]
  have step (i : ℕ) (hi : i < n) : V (i+1) - V i ≤ C i := by
    apply le_trans _ (hc i hi)
    by_cases h : i < k
    · rw [vl (i+1) (by omega), vl i (by omega)]
      have hz := mul_nonneg hδ (sub_nonneg.mpr (hup i h))
      exact le_min le_rfl (by linarith only [hz])
    · have hi' : k ≤ i := by omega
      rw [vr (i+1) (by omega), vr i hi']
      have hz := mul_nonpos_of_nonneg_of_nonpos hδ (sub_nonpos.mpr (hdown i hi' hi))
      apply le_min <;> linarith only [hz]
  have partial_sum : ∀ j ≤ n, V j - V 0 ≤ ∑ i ∈ Finset.range j, C i := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      have h₁ := ih (by omega)
      have h₂ := step j (by omega)
      rw [Finset.sum_range_succ]
      linarith only [h₁, h₂]
  have H := partial_sum n le_rfl
  rw [vr n hk, vl 0 (Nat.zero_le k), hG] at H
  have h₁ := mul_le_mul_of_nonneg_left hpeak hδ
  have hd : 0 < 1+δ := by linarith
  have h₂ : 1/(1+δ) + δ*(1/(1+δ)) = 1 := by
    field_simp [ne_of_gt hd] <;> ring
  linarith only [H, hF, h₁, h₂]



end Problem
