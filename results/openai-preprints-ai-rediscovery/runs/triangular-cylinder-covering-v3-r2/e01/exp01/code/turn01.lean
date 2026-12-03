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


theorem weighted_cover_bound {K : Set Space} {m : ℕ} (c : Fin m → Cylinder)
    (hc : Covers K c) (μ : Measure Space)
    (hμ : ∀ i, μ (c i).carrier ≤ Measure.euclideanHausdorffMeasure 2 (c i).base) :
    (μ K).toReal ≤ totalArea c := by
  have h : μ K ≤ ∑ i, Measure.euclideanHausdorffMeasure 2 (c i).base := calc
    μ K ≤ μ (⋃ i, (c i).carrier) :=
      measure_mono (fun x hx => Set.mem_iUnion.mpr (hc x hx))
    _ ≤ ∑' i, μ (c i).carrier := measure_iUnion_le _
    _ = ∑ i, μ (c i).carrier := tsum_fintype _
    _ ≤ ∑ i, Measure.euclideanHausdorffMeasure 2 (c i).base :=
      Finset.sum_le_sum (fun i _ => hμ i)
  have hf : (∑ i, Measure.euclideanHausdorffMeasure 2 (c i).base) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr (fun i _ => (c i).finite_area)
  unfold totalArea area
  rw [← ENNReal.toReal_sum (fun (i : Fin m) _ => (c i).finite_area)]
  exact (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top hf h) hf).2 h

theorem lower_triangle_in_certificate_disk {n y t : ℝ} (hn : 2 ≤ n)
    (ht : t ≤ 1 / 2) (hy : |y| ≤ n * t / 2) :
    y ^ 2 + (t - 1 / 2) ^ 2 ≤ (n / 4) ^ 2 := by
  have hd : 0 ≤ 1 / 2 - t := sub_nonneg.mpr ht
  have hs : |y| + (1 / 2 - t) ≤ n / 4 := by
    nlinarith [mul_nonneg hd (show 0 ≤ n / 2 - 1 by linarith)]
  have hs₂ := mul_self_le_mul_self (add_nonneg (abs_nonneg y) hd) hs
  rw [← sq_abs y]
  nlinarith [mul_nonneg (abs_nonneg y) hd]

theorem lower_certificate_chord_fits {n x y t : ℝ} (hn : 2 ≤ n)
    (ht : t ≤ 1 / 2)
    (hball : x ^ 2 + y ^ 2 + (t - 1 / 2) ^ 2 ≤ (n / 4) ^ 2) :
    |x| ≤ n * (1 - t) / 2 := by
  have hx : |x| ≤ n / 4 := by
    by_contra! h
    have hp : 0 < (|x| - n / 4) * (|x| + n / 4) :=
      mul_pos (sub_pos.mpr h) (by linarith [abs_nonneg x])
    nlinarith [sq_abs x, sq_nonneg y, sq_nonneg (t - 1 / 2)]
  nlinarith [mul_nonneg (show 0 ≤ n by linarith) (sub_nonneg.mpr ht)]



end Problem
