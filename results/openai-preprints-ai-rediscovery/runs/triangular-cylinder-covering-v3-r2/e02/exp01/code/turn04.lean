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

theorem coplanar_width_concave {S : Set (ℝ × ℝ)} (hk : IsCompact S)
    (hS : Convex ℝ S) {a b : ℝ} (hproj : Icc a b ⊆ Prod.fst '' S) :
    ConcaveOn ℝ (Icc a b) (fun t => volume.real (Prod.mk t ⁻¹' S)) := by
  refine ⟨convex_Icc a b, ?_⟩
  intro t ht u hu c d hc hd hcd
  let v : ℝ := c • t + d • u
  have hv : v ∈ Icc a b := convex_Icc a b ht hu hc hd hcd
  obtain ⟨l, r, hlr, h₁⟩ := coplanar_fiber_interval hk hS (hproj ht)
  obtain ⟨p, q, hpq, h₂⟩ := coplanar_fiber_interval hk hS (hproj hu)
  obtain ⟨j, k, hjk, h₃⟩ := coplanar_fiber_interval hk hS (hproj hv)
  have mix {x y : ℝ} (hx : x ∈ Icc l r) (hy : y ∈ Icc p q) :
      c • x + d • y ∈ Icc j k := by
    have hx' : x ∈ Prod.mk t ⁻¹' S := h₁.symm ▸ hx
    have hy' : y ∈ Prod.mk u ⁻¹' S := h₂.symm ▸ hy
    rw [← h₃]
    exact hS (show (t, x) ∈ S from hx') (show (u, y) ∈ S from hy') hc hd hcd
  have hL := (mix (show l ∈ Icc l r from ⟨le_rfl, hlr⟩)
    (show p ∈ Icc p q from ⟨le_rfl, hpq⟩)).1
  have hR := (mix (show r ∈ Icc l r from ⟨hlr, le_rfl⟩)
    (show q ∈ Icc p q from ⟨hpq, le_rfl⟩)).2
  change c * volume.real (Prod.mk t ⁻¹' S) + d * volume.real (Prod.mk u ⁻¹' S) ≤
    volume.real (Prod.mk v ⁻¹' S)
  rw [h₁, h₂, h₃]
  simp only [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hlr),
    ENNReal.toReal_ofReal (sub_nonneg.mpr hpq), ENNReal.toReal_ofReal (sub_nonneg.mpr hjk)]
  simp only [smul_eq_mul] at hL hR
  linarith only [hL, hR]

theorem coplanar_fiber_fubini {S : Set (ℝ × ℝ)} (hS : MeasurableSet S)
    (hfin : volume S ≠ ⊤) :
    Integrable (fun t => volume.real (Prod.mk t ⁻¹' S)) ∧
    (∫ t : ℝ, volume.real (Prod.mk t ⁻¹' S)) = volume.real S := by
  classical
  let F : ℝ × ℝ → ℝ := S.indicator 1
  have hf : Integrable F ((volume : Measure ℝ).prod volume) := by
    rw [← Measure.volume_eq_prod ℝ ℝ]
    exact (integrable_indicator_iff hS).2 (integrableOn_const (C := (1 : ℝ)) hfin)
  have e (t : ℝ) : (∫ y : ℝ, F (t, y)) = volume.real (Prod.mk t ⁻¹' S) := by
    have ef : (fun y => F (t, y)) = (Prod.mk t ⁻¹' S).indicator (1 : ℝ → ℝ) := by
      funext y
      by_cases h : (t, y) ∈ S <;> simp [F, Set.indicator, Set.mem_preimage, h]
    rw [ef]
    exact integral_indicator_one (hS.preimage (measurable_const.prodMk measurable_id))
  constructor
  · simpa only [e] using hf.integral_prod_left
  · calc
      _ = ∫ t : ℝ, ∫ y : ℝ, F (t, y) := by simp only [e]
      _ = ∫ z, F z ∂(volume : Measure ℝ).prod volume := (integral_prod F hf).symm
      _ = volume.real S := by
        rw [← Measure.volume_eq_prod ℝ ℝ]
        exact integral_indicator_one hS



end Problem
