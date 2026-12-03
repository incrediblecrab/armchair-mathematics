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

lemma fiberLength_concave {S : Set (ℝ × ℝ)} (hc : IsCompact S) (hv : Convex ℝ S)
    {I : Set ℝ} (hI : Convex ℝ I) (hn : ∀ t ∈ I, (Prod.mk t ⁻¹' S).Nonempty) :
    ConcaveOn ℝ I (fiberLength S) := by
  refine ⟨hI, ?_⟩
  intro x hx y hy a b ha hb hab
  obtain ⟨lx, rx, hxl, hxr, _, ex⟩ := fiberLength_endpoints hc hv (hn x hx)
  obtain ⟨ly, ry, hyl, hyr, _, ey⟩ := fiberLength_endpoints hc hv (hn y hy)
  have ht : a*x + b*y ∈ I := hI hx hy ha hb hab
  obtain ⟨l, r, _, _, he, et⟩ := fiberLength_endpoints hc hv (hn _ ht)
  have hlo : a*lx + b*ly ∈ Prod.mk (a*x + b*y) ⁻¹' S := hv hxl hyl ha hb hab
  have hhi : a*rx + b*ry ∈ Prod.mk (a*x + b*y) ⁻¹' S := hv hxr hyr ha hb hab
  rw [he] at hlo hhi
  change a * fiberLength S x + b * fiberLength S y ≤ fiberLength S (a*x + b*y)
  rw [← ex, ← ey, ← et]
  linarith [hlo.1, hhi.2]

lemma fiberLength_fubini {S : Set (ℝ × ℝ)} (hm : MeasurableSet S) (hf : volume S ≠ ⊤) :
    Integrable (fiberLength S) ∧ (∫ t, fiberLength S t) = (volume S).toReal := by
  have hprod : volume S = ∫⁻ t : ℝ, volume (Prod.mk t ⁻¹' S) := by
    rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_apply hm]
  have hmeas := (measurable_measure_prodMk_left (ν := (volume : Measure ℝ)) hm).aemeasurable
      (μ := (volume : Measure ℝ))
  have hfin : (∫⁻ t : ℝ, volume (Prod.mk t ⁻¹' S)) ≠ ⊤ := hprod ▸ hf
  have hae : ∀ᵐ t : ℝ, volume (Prod.mk t ⁻¹' S) < ⊤ := by
    first | exact ae_lt_top' hmeas hfin | exact ae_lt_top' hmeas (lt_top_iff_ne_top.mpr hfin)
  refine ⟨?_, ?_⟩
  · exact integrable_toReal hmeas hfin
  · unfold fiberLength
    rw [integral_toReal hmeas hae, ← hprod]

#check setIntegral_eq_integral_of_forall_compl_eq_zero
#check integral_Icc_eq_integral_Ioc
#check intervalIntegral.integral_of_le
#check MeasurePreserving.integrable_comp_emb
#check Measure.measurePreserving_neg
#check intervalIntegral.integral_mono_ae
#check Integrable.comp_neg



end Problem
