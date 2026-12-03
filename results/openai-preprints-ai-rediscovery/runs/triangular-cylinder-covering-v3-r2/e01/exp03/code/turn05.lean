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


theorem fiberMass_sumTangent {m : ℕ} (f : Fin m → ℝ)
    (hf : ∀ i, 0 ≤ f i)
    (hv : 1 ≤ ∑ i, (3 * f i - 2 * f i * Real.sqrt (f i)))
    {a : ℝ} (ha : 0 ≤ a) :
    1 ≤ 3 * (1 - a) * (∑ i, f i) + (m : ℝ) * a ^ 3 := by
  calc
    1 ≤ _ := hv
    _ ≤ ∑ i, (3 * (1 - a) * f i + a ^ 3) := by
      apply Finset.sum_le_sum
      intro i _
      have hx := Real.sq_sqrt (hf i)
      have hd := mul_nonneg (sq_nonneg (Real.sqrt (f i) - a))
        (show 0 ≤ 2 * Real.sqrt (f i) + a by positivity)
      nlinarith only [hd, hx, congrArg (fun t : ℝ => t * Real.sqrt (f i)) hx,
        congrArg (fun t : ℝ => t * a) hx]
    _ = _ := by simp [Finset.sum_add_distrib, Finset.mul_sum]

theorem fiberMass_cubicBudget {m : ℕ} (hm : 0 < m) (f : Fin m → ℝ)
    (hf : ∀ i, 0 ≤ f i)
    (hv : 1 ≤ ∑ i, (3 * f i - 2 * f i * Real.sqrt (f i))) :
    let S := ∑ i, f i
    0 ≤ 3 * S - 1 ∧ 4 * S ^ 3 ≤ (m : ℝ) * (3 * S - 1) ^ 2 := by
  let S := ∑ i, f i
  change 0 ≤ 3 * S - 1 ∧ 4 * S ^ 3 ≤ (m : ℝ) * (3 * S - 1) ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => hf i
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  let a := Real.sqrt (S / (m : ℝ))
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hsqrt : a ^ 2 = S / (m : ℝ) := Real.sq_sqrt (div_nonneg hS hm'.le)
  have ha₂ : a ^ 2 * (m : ℝ) = S := (eq_div_iff hm'.ne').mp hsqrt
  have ht := fiberMass_sumTangent f hf hv ha
  change 1 ≤ 3 * (1 - a) * S + (m : ℝ) * a ^ 3 at ht
  have hb : 2 * a * S ≤ 3 * S - 1 := by
    nlinarith only [ht, congrArg (fun t : ℝ => t * a) ha₂]
  have hpos : 0 ≤ 2 * a * S := by positivity
  refine ⟨hpos.trans hb, ?_⟩
  calc
    4 * S ^ 3 = 4 * S ^ 2 * (a ^ 2 * (m : ℝ)) := by rw [ha₂]; ring
    _ = (m : ℝ) * ((2 * a * S) * (2 * a * S)) := by ring
    _ ≤ (m : ℝ) * ((3 * S - 1) * (3 * S - 1)) :=
      mul_le_mul_of_nonneg_left (mul_self_le_mul_self hpos hb) hm'.le
    _ = _ := by ring

theorem fiberMass_individualBudget {m : ℕ} (f : Fin m → ℝ)
    (hf : ∀ i, 0 ≤ f i)
    (hv : 1 ≤ ∑ i, (3 * f i - 2 * f i * Real.sqrt (f i))) (i : Fin m) :
    2 * f i * Real.sqrt (f i) ≤ 3 * (∑ j, f j) - 1 := by
  have h := Finset.single_le_sum
    (f := fun j : Fin m => 2 * f j * Real.sqrt (f j))
    (fun j _ => mul_nonneg (mul_nonneg (by norm_num) (hf j)) (Real.sqrt_nonneg _))
    (Finset.mem_univ i)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hv
  linarith

theorem fiberMass_twoDirectionHalf {m : ℕ} (hm : m ≤ 2) (f : Fin m → ℝ)
    (hf : ∀ i, 0 ≤ f i)
    (hv : 1 ≤ ∑ i, (3 * f i - 2 * f i * Real.sqrt (f i))) :
    1 / 2 ≤ ∑ i, f i := by
  have h := fiberMass_sumTangent f hf hv (a := 1 / 2) (by norm_num)
  have hm' : (m : ℝ) ≤ 2 := by exact_mod_cast hm
  linarith

theorem fiberMass_threeDirectionObstruction :
    ∃ f : Fin 3 → ℝ, (∀ i, f i ∈ Icc (0 : ℝ) 1) ∧
      1 ≤ ∑ i, (3 * f i - 2 * f i * Real.sqrt (f i)) ∧
      (∑ i, f i) < 1 / 2 := by
  refine ⟨fun _ => 4 / 25, fun _ => ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · have hs : Real.sqrt (4 / 25 : ℝ) = 2 / 5 := by
      rw [show (4 / 25 : ℝ) = (2 / 5 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2 / 5)]
    norm_num [hs, Finset.sum_const]
  · norm_num



end Problem
