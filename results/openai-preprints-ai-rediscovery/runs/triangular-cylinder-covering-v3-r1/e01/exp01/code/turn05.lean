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


theorem slice_cover_iff {α β : Type*} (X U R : Set α) (Y V S : Set β) :
    (∀ x ∈ X, ∀ y ∈ Y, x ∈ U ∨ y ∈ V ∨ (x ∈ R ∧ y ∈ S)) ↔
      X ⊆ U ∨ Y ⊆ V ∨ ((X \ R) ⊆ U ∧ (Y \ S) ⊆ V) := by
  classical
  constructor
  · intro h
    by_cases hX : ∀ x ∈ X, x ∈ U
    · exact Or.inl hX
    by_cases hY : ∀ y ∈ Y, y ∈ V
    · exact Or.inr (Or.inl hY)
    push_neg at hX hY
    obtain ⟨x, hx, hxu⟩ := hX
    obtain ⟨y, hy, hyv⟩ := hY
    right; right
    constructor
    · intro z hz
      rcases h z hz.1 y hy with hu | hv | hrs
      · exact hu
      · exact (hyv hv).elim
      · exact (hz.2 hrs.1).elim
    · intro z hz
      rcases h x hx z hz.1 with hu | hv | hrs
      · exact (hxu hu).elim
      · exact hv
      · exact (hz.2 hrs.2).elim
  · intro h x hx y hy
    rcases h with hu | hv | ⟨hu, hv⟩
    · exact Or.inl (hu hx)
    · exact Or.inr (Or.inl (hv hy))
    · by_cases hr : x ∈ R
      · by_cases hs : y ∈ S
        · exact Or.inr (Or.inr ⟨hr, hs⟩)
        · exact Or.inr (Or.inl (hv ⟨hy, hs⟩))
      · exact Or.inl (hu ⟨hx, hr⟩)

theorem slice_saving_eq (l k r s : ℝ) :
    min l k - min (min l k) (l+k-r-s) = max 0 (r+s-max l k) := by
  simp only [min_def, max_def]
  split_ifs <;> linarith

noncomputable def rectOverlapLen (l a x : ℝ) : ℝ :=
  max 0 (min (l/2) (x+a/2) - max (-(l/2)) (x-a/2))

theorem rectOverlapLen_eq (l a x : ℝ) :
    rectOverlapLen l a x = max 0 (min (min l a) ((l+a)/2-|x|)) := by
  unfold rectOverlapLen
  apply congrArg (max (0 : ℝ))
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    simp only [min_def, max_def]
    split_ifs <;> linarith
  · rw [abs_of_nonpos hx]
    simp only [min_def, max_def]
    split_ifs <;> linarith

theorem slice_remove_clamps (r s L : ℝ) (hr : r ≤ L) (hs : s ≤ L) (hL : 0 ≤ L) :
    max 0 (max 0 r + max 0 s - L) = max 0 (r+s-L) := by
  simp only [max_def]
  split_ifs <;> linarith

noncomputable def rectHalf (a b p q w : ℝ) : ℝ :=
  max 0 (min (min (1-2*w) a) ((1-2*w+a)/2-p*w) +
         min (min (1+2*w) b) ((1+2*w+b)/2-q*w) - (1+2*w))

theorem rectHalf_from_endpoints (a b p q w : ℝ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hw : 0 ≤ w) :
    max 0 (rectOverlapLen (1-2*w) a (p*w) +
           rectOverlapLen (1+2*w) b (q*w) - (1+2*w)) = rectHalf a b p q w := by
  simp only [rectOverlapLen_eq, abs_mul, abs_of_nonneg hp, abs_of_nonneg hq, abs_of_nonneg hw]
  unfold rectHalf
  apply slice_remove_clamps
  · have h : min (min (1-2*w) a) ((1-2*w+a)/2-p*w) ≤ 1-2*w :=
      (min_le_left ..).trans (min_le_left ..)
    exact h.trans (by linarith)
  · exact (min_le_left ..).trans (min_le_left ..)
  · linarith



end Problem
