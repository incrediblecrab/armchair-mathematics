import Mathlib

open Set MeasureTheory
open scoped RealInnerProductSpace

namespace Problem

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

noncomputable def simplex (d : ℕ) : Set (E d) :=
  convexHull ℝ (insert 0 (range fun i : Fin d => EuclideanSpace.single i (1 : ℝ)))

def IsConvexBody {d : ℕ} (K : Set (E d)) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty

noncomputable def project {d : ℕ} (u : E d) : E d →L[ℝ] E d :=
  (ℝ ∙ u)ᗮ.starProjection

noncomputable def projectionVolume {d : ℕ} (K : Set (E d)) (u : E d) : ℝ :=
  (Measure.euclideanHausdorffMeasure (d - 1) (project u '' K)).toReal

def projectionBody {d : ℕ} (K : Set (E d)) : Set (E d) :=
  {x | ∀ u : E d, ‖u‖ = 1 → ⟪u, x⟫ ≤ projectionVolume K u}

noncomputable def bodyVolume {d : ℕ} (K : Set (E d)) : ℝ := (volume K).toReal

noncomputable def ratio {d : ℕ} (K : Set (E d)) : ℝ :=
  bodyVolume (projectionBody K) / bodyVolume K ^ (d - 1)

def P : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ K : Set (E d), IsConvexBody K → ratio K ≤ ratio (simplex d)


def coordSimplex (m : ℕ) (r : ℝ) : Set (E m) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ r}

noncomputable def posPart {m : ℕ} (v : E m) : E m :=
  WithLp.toLp 2 (fun i => max (v i) 0)

noncomputable def gamma {m : ℕ} (v : E m) : ℝ :=
  max (∑ i, max (v i) 0) (∑ i, max (-(v i)) 0)

theorem coordSimplex_overlap {m : ℕ} (v : E m) :
    coordSimplex m 1 ∩ ((fun y : E m => v + y) '' coordSimplex m 1) =
      (fun y : E m => posPart v + y) '' coordSimplex m (1 - gamma v) := by
  ext x
  have shift_mem (w : E m) (r : ℝ) :
      x ∈ (fun y : E m => w + y) '' coordSimplex m r ↔
        x - w ∈ coordSimplex m r := by
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
    · intro h
      exact ⟨x - w, h, by abel⟩
  rw [Set.mem_inter_iff, shift_mem, shift_mem]
  change (((∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1) ∧
    ((∀ i, 0 ≤ x i - v i) ∧ ∑ i, (x i - v i) ≤ 1)) ↔
    ((∀ i, 0 ≤ x i - max (v i) 0) ∧
      ∑ i, (x i - max (v i) 0) ≤ 1 - gamma v)
  have hs : ∑ i, v i = (∑ i, max (v i) 0) - ∑ i, max (-(v i)) 0 := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rcases le_total (v i) 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
      ring
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
      ring
  simp only [Finset.sum_sub_distrib, hs, gamma]
  constructor
  · rintro ⟨⟨hx, hX⟩, ⟨hz, hZ⟩⟩
    refine ⟨fun i => sub_nonneg.mpr (max_le (sub_nonneg.mp (hz i)) (hx i)), ?_⟩
    rcases le_total (∑ i, max (v i) 0) (∑ i, max (-(v i)) 0) with h | h
    · rw [max_eq_right h]
      linarith
    · rw [max_eq_left h]
      linarith
  · rintro ⟨hy, hY⟩
    have hc (i) := max_le_iff.mp (sub_nonneg.mp (hy i))
    have hP := le_max_left (∑ i, max (v i) 0) (∑ i, max (-(v i)) 0)
    have hN := le_max_right (∑ i, max (v i) 0) (∑ i, max (-(v i)) 0)
    exact ⟨⟨fun i => (hc i).2, by linarith⟩,
      ⟨fun i => sub_nonneg.mpr (hc i).1, by linarith⟩⟩

#check Convex.sum_mem
#check Convex.sum_mem_of_le_one
#check EuclideanSpace.single_apply
#check PiLp.sum_apply
#check convexHull_min
#check convex_convexHull



end Problem
