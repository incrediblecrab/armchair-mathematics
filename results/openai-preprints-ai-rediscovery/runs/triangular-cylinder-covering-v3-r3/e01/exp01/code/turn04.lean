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


noncomputable def fiberLength (S : Set (ℝ × ℝ)) (t : ℝ) : ℝ :=
  (volume (Prod.mk t ⁻¹' S)).toReal

lemma compact_verticalFiber {S : Set (ℝ × ℝ)} (hS : IsCompact S) (t : ℝ) :
    IsCompact (Prod.mk t ⁻¹' S) := by
  have hc : IsClosed (Prod.fst ⁻¹' ({t} : Set ℝ) : Set (ℝ × ℝ)) :=
    isClosed_singleton.preimage continuous_fst
  have he : Prod.snd '' (S ∩ Prod.fst ⁻¹' ({t} : Set ℝ)) = Prod.mk t ⁻¹' S := by
    ext y
    constructor
    · rintro ⟨⟨x, z⟩, ⟨hxz, hx⟩, rfl⟩
      change x = t at hx
      subst x
      exact hxz
    · intro hy
      exact ⟨(t, y), ⟨hy, rfl⟩, rfl⟩
  rw [← he]
  exact (hS.inter_right hc).image continuous_snd

lemma convex_verticalFiber {S : Set (ℝ × ℝ)} (hS : Convex ℝ S) (t : ℝ) :
    Convex ℝ (Prod.mk t ⁻¹' S) := by
  intro x hx y hy a b ha hb hab
  have h : (a*t + b*t, a*x + b*y) ∈ S := hS hx hy ha hb hab
  rwa [← add_mul, hab, one_mul] at h

lemma fiberLength_endpoints {S : Set (ℝ × ℝ)} (hc : IsCompact S) (hv : Convex ℝ S)
    {t : ℝ} (ht : (Prod.mk t ⁻¹' S).Nonempty) :
    ∃ l r : ℝ, (t,l) ∈ S ∧ (t,r) ∈ S ∧
      Prod.mk t ⁻¹' S = Icc l r ∧ r - l = fiberLength S t := by
  have hf := compact_verticalFiber hc t
  obtain ⟨l, hl⟩ := hf.exists_isLeast ht
  obtain ⟨r, hr⟩ := hf.exists_isGreatest ht
  have hlr : l ≤ r := hl.2 hr.1
  have he : Prod.mk t ⁻¹' S = Icc l r := by
    apply Subset.antisymm
    · intro x hx
      exact ⟨hl.2 hx, hr.2 hx⟩
    · exact (convex_verticalFiber hv t).ordConnected.out hl.1 hr.1
  refine ⟨l, r, hl.1, hr.1, he, ?_⟩
  simp [fiberLength, he, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hlr)]

#check Measure.prod_apply
#check Measure.measurable_measure_prodMk_left
#check measurable_measure_prodMk_left
#check integral_toReal
#check Measure.volume_eq_prod
#check MeasureTheory.volume_prod
#check IsCompact.measure_lt_top
#check Measure.euclideanHausdorffMeasure_eq_volume
#check Isometry.euclideanHausdorffMeasure_image



end Problem
