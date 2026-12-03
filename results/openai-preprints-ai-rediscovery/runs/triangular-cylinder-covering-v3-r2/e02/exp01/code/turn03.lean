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


-- from e01/library/l00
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

theorem coplanar_fiber_compact {S : Set (ℝ × ℝ)} (hS : IsCompact S) (t : ℝ) :
    IsCompact (Prod.mk t ⁻¹' S) := by
  apply (hS.image continuous_snd).of_isClosed_subset
  · exact hS.isClosed.preimage (continuous_const.prodMk continuous_id)
  · intro y hy
    exact ⟨(t, y), hy, rfl⟩

theorem coplanar_fiber_convex {S : Set (ℝ × ℝ)} (hS : Convex ℝ S) (t : ℝ) :
    Convex ℝ (Prod.mk t ⁻¹' S) := by
  intro x hx y hy c d hc hd hcd
  have he : c • (t, x) + d • (t, y) = (t, c • x + d • y) := by
    apply Prod.ext
    · change c * t + d * t = t
      rw [← add_mul, hcd, one_mul]
    · rfl
  change (t, c • x + d • y) ∈ S
  rw [← he]
  exact hS hx hy hc hd hcd

theorem coplanar_fiber_interval {S : Set (ℝ × ℝ)} (hk : IsCompact S)
    (hc : Convex ℝ S) {t : ℝ} (ht : t ∈ Prod.fst '' S) :
    ∃ l r : ℝ, l ≤ r ∧ Prod.mk t ⁻¹' S = Icc l r := by
  rcases ht with ⟨⟨t, y⟩, hy, rfl⟩
  have hn : (Prod.mk t ⁻¹' S).Nonempty := ⟨y, hy⟩
  obtain ⟨l, hl⟩ := (coplanar_fiber_compact hk t).exists_isLeast hn
  obtain ⟨r, hr⟩ := (coplanar_fiber_compact hk t).exists_isGreatest hn
  refine ⟨l, r, hl.2 hr.1, Subset.antisymm (fun x hx => ⟨hl.2 hx, hr.2 hx⟩) ?_⟩
  exact (coplanar_fiber_convex hc t).ordConnected.out hl.1 hr.1

#check Real.volume_Icc
#check MeasureTheory.integral_indicator_one
#check MeasureTheory.setIntegral_one
#check MeasureTheory.integral_prod
#check MeasureTheory.Integrable.integral_prod_left
#check MeasureTheory.Integrable.integral_prod_right
#check MeasureTheory.Measure.volume_eq_prod
#check MeasureTheory.volume_prod
#check MeasureTheory.Measure.prod_apply
#check MeasureTheory.integrable_indicator_iff
#check MeasureTheory.integrableOn_const
#check IsCompact.measure_lt_top
#check intervalIntegral.integral_of_le
#check MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
#check MeasureTheory.integral_indicator
#check MeasureTheory.Integrable.intervalIntegrable
#check MeasureTheory.Measure.real
#check Set.OrdConnected.out



end Problem
