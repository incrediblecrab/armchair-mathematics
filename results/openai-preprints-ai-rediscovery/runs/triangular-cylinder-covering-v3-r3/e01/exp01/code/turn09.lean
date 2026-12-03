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


abbrev SlicePlane := EuclideanSpace ℝ (Fin 2)

noncomputable def planeLift (p : ℝ × ℝ) : SlicePlane :=
  WithLp.toLp 2 ((MeasurableEquiv.finTwoArrow (α := ℝ)).symm p)

lemma planeLift_preserving : MeasurePreserving planeLift volume volume := by
  have h : MeasurePreserving (MeasurableEquiv.finTwoArrow (α := ℝ)).symm volume volume :=
    (volume_preserving_finTwoArrow ℝ).symm
  exact (PiLp.volume_preserving_toLp (Fin 2)).comp h

noncomputable def framePoint (n d : Space) (x : SlicePlane) : Space :=
  x 0 • n + x 1 • d

lemma framePoint_isometry {n d : Space} (hn : ‖n‖ = 1) (hd : ‖d‖ = 1)
    (hnd : inner ℝ n d = 0) : Isometry (framePoint n d) := by
  have hnn : inner ℝ n n = 1 := by simp [hn]
  have hdd : inner ℝ d d = 1 := by simp [hd]
  have hdn : inner ℝ d n = 0 := (real_inner_comm _ _).trans hnd
  have hInner (x : SlicePlane) :
      inner ℝ (framePoint n d x) (framePoint n d x) = inner ℝ x x := by
    calc
      _ = x 0 * x 0 + x 1 * x 1 := by
        simp only [framePoint, inner_add_left, inner_add_right, real_inner_smul_left,
          real_inner_smul_right, hnd, hdn, hnn, hdd, mul_zero, mul_one, add_zero, zero_add]
        <;> ring
      _ = inner ℝ x x := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]
        first | rfl | simp [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, pow_two]
  rw [isometry_iff_dist_eq]
  intro x y
  have hdiff : framePoint n d x - framePoint n d y = framePoint n d (x - y) := by
    change x 0 • n + x 1 • d - (y 0 • n + y 1 • d) =
      (x 0 - y 0) • n + (x 1 - y 1) • d
    rw [sub_smul, sub_smul]
    abel
  rw [dist_eq_norm, dist_eq_norm, hdiff]
  have h := hInner (x - y)
  simp only [real_inner_self_eq_norm_sq] at h
  nlinarith only [h, norm_nonneg (framePoint n d (x-y)), norm_nonneg (x-y)]

noncomputable def frameCoords (n d z : Space) : ℝ × ℝ :=
  (inner ℝ n z, inner ℝ d z)

lemma frameCoords_framePoint {n d : Space} (hn : ‖n‖ = 1) (hd : ‖d‖ = 1)
    (hnd : inner ℝ n d = 0) (x : SlicePlane) :
    frameCoords n d (framePoint n d x) = (x 0, x 1) := by
  have hdn : inner ℝ d n = 0 := (real_inner_comm _ _).trans hnd
  simp [frameCoords, framePoint, inner_add_right, real_inner_smul_right, hnd, hdn, hn, hd]

lemma frameCoords_image {n d : Space} (hn : ‖n‖ = 1) (hd : ‖d‖ = 1)
    (hnd : inner ℝ n d = 0) {T : Set Space} (hs : T ⊆ range (framePoint n d)) :
    frameCoords n d '' T = planeLift ⁻¹' (framePoint n d ⁻¹' T) := by
  have he (x : SlicePlane) : planeLift (x 0, x 1) = x := by
    ext i
    fin_cases i <;> rfl
  ext p
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨x, rfl⟩ := hs hz
    change framePoint n d (planeLift (frameCoords n d (framePoint n d x))) ∈ T
    rwa [frameCoords_framePoint hn hd hnd, he]
  · intro hp
    refine ⟨framePoint n d (planeLift p), hp, ?_⟩
    rw [frameCoords_framePoint hn hd hnd]
    exact Prod.ext rfl rfl

lemma measure_frameCoords {n d : Space} (hn : ‖n‖ = 1) (hd : ‖d‖ = 1)
    (hnd : inner ℝ n d = 0) {T : Set Space} (hm : MeasurableSet T)
    (hs : T ⊆ range (framePoint n d)) :
    MeasurableSet (frameCoords n d '' T) ∧
      Measure.euclideanHausdorffMeasure 2 T = volume (frameCoords n d '' T) := by
  have hg := framePoint_isometry hn hd hnd
  have hm' := hm.preimage hg.continuous.measurable
  rw [frameCoords_image hn hd hnd hs]
  refine ⟨hm'.preimage planeLift_preserving.measurable, ?_⟩
  have him : framePoint n d '' (framePoint n d ⁻¹' T) = T := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hz
      obtain ⟨x, rfl⟩ := hs hz
      exact ⟨x, hz, rfl⟩
  calc
    _ = Measure.euclideanHausdorffMeasure 2 (framePoint n d '' (framePoint n d ⁻¹' T)) := by rw [him]
    _ = Measure.euclideanHausdorffMeasure 2 (framePoint n d ⁻¹' T) :=
      hg.euclideanHausdorffMeasure_image _
    _ = volume (framePoint n d ⁻¹' T) := by
      rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume 2]
    _ = (Measure.map planeLift volume) (framePoint n d ⁻¹' T) := by
      rw [planeLift_preserving.map_eq]
    _ = _ := Measure.map_apply planeLift_preserving.measurable hm'

noncomputable def fiberLength (S : Set (ℝ × ℝ)) (t : ℝ) : ℝ :=
  (volume (Prod.mk t ⁻¹' S)).toReal

lemma fiberLength_fubini {S : Set (ℝ × ℝ)} (hm : MeasurableSet S) (hf : volume S ≠ ⊤) :
    Integrable (fiberLength S) ∧ (∫ t, fiberLength S t) = (volume S).toReal := by
  have hprod : volume S = ∫⁻ t : ℝ, volume (Prod.mk t ⁻¹' S) := by
    rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_apply hm]
  have hmeas := (measurable_measure_prodMk_left (ν := (volume : Measure ℝ)) hm).aemeasurable
      (μ := (volume : Measure ℝ))
  have hfin : (∫⁻ t : ℝ, volume (Prod.mk t ⁻¹' S)) ≠ ⊤ := hprod ▸ hf
  have hae : ∀ᵐ t : ℝ, volume (Prod.mk t ⁻¹' S) < ⊤ := ae_lt_top' hmeas hfin
  unfold fiberLength
  refine ⟨integrable_toReal_of_lintegral_ne_top hmeas hfin, ?_⟩
  rw [integral_toReal hmeas hae, ← hprod]

lemma area_section_formula {n d : Space} (hn : ‖n‖ = 1) (hd : ‖d‖ = 1)
    (hnd : inner ℝ n d = 0) {T : Set Space} (hm : MeasurableSet T)
    (hs : T ⊆ range (framePoint n d)) (hf : Measure.euclideanHausdorffMeasure 2 T ≠ ⊤) :
    Integrable (fiberLength (frameCoords n d '' T)) ∧
      (∫ t, fiberLength (frameCoords n d '' T) t) = area T := by
  obtain ⟨hm', hv⟩ := measure_frameCoords hn hd hnd hm hs
  obtain ⟨hi, he⟩ := fiberLength_fubini hm' (hv ▸ hf)
  exact ⟨hi, he.trans (congrArg ENNReal.toReal hv.symm)⟩

lemma totalArea_section_formula {m : ℕ} (c : Fin m → Cylinder) (n : Space) (d : Fin m → Space)
    (hn : ‖n‖ = 1) (hd : ∀ i, ‖d i‖ = 1) (hnd : ∀ i, inner ℝ n (d i) = 0)
    (hs : ∀ i, (c i).base ⊆ range (framePoint n (d i))) :
    totalArea c = ∑ i : Fin m, ∫ t, fiberLength (frameCoords n (d i) '' (c i).base) t := by
  unfold totalArea
  apply Finset.sum_congr rfl
  intro i _
  exact (area_section_formula hn (hd i) (hnd i) (c i).measurable (hs i) (c i).finite_area).2.symm

lemma shadowArea_section_formula {u n d : Space}
    (hn : ‖n‖ = 1) (hd : ‖d‖ = 1) (hnd : inner ℝ n d = 0)
    (hnu : inner ℝ n u = 0) (hdu : inner ℝ d u = 0)
    {K : Set Space} (hc : IsCompact K) (hs : projection u '' K ⊆ range (framePoint n d)) :
    Integrable (fiberLength (frameCoords n d '' K)) ∧
      (∫ t, fiberLength (frameCoords n d '' K) t) = shadowArea K u := by
  have hp : IsCompact (projection u '' K) := hc.image (by unfold projection; fun_prop)
  have he : frameCoords n d '' (projection u '' K) = frameCoords n d '' K := by
    rw [Set.image_image]
    congr 1
    funext z
    simp [frameCoords, projection, inner_sub_right, real_inner_smul_right, hnu, hdu]
  obtain ⟨hm, hv⟩ := measure_frameCoords hn hd hnd hp.measurableSet hs
  rw [he] at hm hv
  have hcmp : IsCompact (frameCoords n d '' K) := hc.image (by unfold frameCoords; fun_prop)
  obtain ⟨hi, hi'⟩ := fiberLength_fubini hm hcmp.measure_lt_top.ne
  exact ⟨hi, hi'.trans (congrArg ENNReal.toReal hv.symm)⟩

lemma minShadowArea_le_sectionIntegral {u n d : Space} (hu : ‖u‖ = 1)
    (hn : ‖n‖ = 1) (hd : ‖d‖ = 1) (hnd : inner ℝ n d = 0)
    (hnu : inner ℝ n u = 0) (hdu : inner ℝ d u = 0)
    {K : Set Space} (hc : IsCompact K) (hs : projection u '' K ⊆ range (framePoint n d)) :
    minShadowArea K ≤ ∫ t, fiberLength (frameCoords n d '' K) t := by
  rw [(shadowArea_section_formula hn hd hnd hnu hdu hc hs).2]
  unfold minShadowArea
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro a ⟨v, _, rfl⟩
    exact ENNReal.toReal_nonneg
  · exact ⟨u, hu, rfl⟩



end Problem
