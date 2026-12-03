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


abbrev CertPlane := EuclideanSpace ℝ (Fin 2)
abbrev CertProduct := WithLp 2 (CertPlane × ℝ)

theorem cert_projection_add (u b : Space) (hu : ‖u‖ = 1)
    (hb : inner ℝ u b = 0) (t : ℝ) : projection u (b + t • u) = b := by
  simp [projection, inner_add_right, real_inner_smul_right, hb,
    real_inner_self_eq_norm_sq, hu]

theorem cert_carrier_eq (c : Cylinder) :
    c.carrier = projection c.axis ⁻¹' c.base := by
  ext z
  constructor
  · rintro ⟨b, hb, t, rfl⟩
    change projection c.axis (b + t • c.axis) ∈ c.base
    rwa [cert_projection_add _ _ c.unit_axis (c.perpendicular b hb)]
  · intro h
    exact ⟨_, h, inner ℝ c.axis z, (sub_add_cancel _ _).symm⟩

theorem cert_carrier_measurable (c : Cylinder) : MeasurableSet c.carrier := by
  rw [cert_carrier_eq]
  apply c.measurable.preimage
  unfold projection
  fun_prop

theorem cert_cylinder_bound_chart (c : Cylinder) (ρ : Space → ENNReal) (hm : Measurable ρ)
    (hl : ∀ b : Space, (∫⁻ t : ℝ, ρ (b + t • c.axis)) ≤ 1)
    (L : CertPlane → Space) (hi : Isometry L)
    (ho : ∀ p, inner ℝ c.axis (L p) = 0)
    (hp : MeasurePreserving (fun z : CertPlane × ℝ => L z.1 + z.2 • c.axis) volume volume) :
    (volume.withDensity ρ) c.carrier ≤ Measure.euclideanHausdorffMeasure 2 c.base := by
  let F := fun z : CertPlane × ℝ => L z.1 + z.2 • c.axis
  let B := L ⁻¹' c.base
  have hB : MeasurableSet B := c.measurable.preimage hi.continuous.measurable
  have hcar := cert_carrier_measurable c
  have hf : Measurable (c.carrier.indicator ρ) := hm.indicator hcar
  have hF : Measurable F := hp.measurable
  calc
    _ = ∫⁻ z, c.carrier.indicator ρ z := by
      rw [lintegral_indicator hcar, MeasureTheory.withDensity_apply _ hcar]
    _ = ∫⁻ z : CertPlane × ℝ, c.carrier.indicator ρ (F z) :=
      (hp.lintegral_comp hf).symm
    _ = ∫⁻ p : CertPlane, ∫⁻ t : ℝ, c.carrier.indicator ρ (L p + t • c.axis) := by
      exact lintegral_prod _ (hf.comp hF).aemeasurable
    _ ≤ ∫⁻ p : CertPlane, B.indicator (fun _ => (1 : ENNReal)) p := by
      apply lintegral_mono
      intro p
      by_cases h : L p ∈ c.base
      · rw [Set.indicator_of_mem (show p ∈ B from h)]
        exact le_trans (lintegral_mono fun t => Set.indicator_le_self _ _ _) (hl _)
      · rw [Set.indicator_of_notMem (show p ∉ B from h)]
        have hn (t : ℝ) : L p + t • c.axis ∉ c.carrier := by
          rw [cert_carrier_eq, Set.mem_preimage, cert_projection_add _ _ c.unit_axis (ho p)]
          exact h
        simp only [Set.indicator_of_notMem (hn _), lintegral_zero, le_refl]
    _ = volume B := by simp [lintegral_indicator hB]
    _ = Measure.euclideanHausdorffMeasure 2 (L '' B) := by
      rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume 2]
      exact (hi.euclideanHausdorffMeasure_image B).symm
    _ ≤ _ := measure_mono (Set.image_preimage_subset _ _)

#check stdOrthonormalBasis
#check OrthonormalBasis.reindex
#check OrthonormalBasis.repr
#check LinearEquiv.finrank_eq
#check Module.finrank_prod
#check WithLp.prodContinuousLinearEquiv
#check WithLp.prod_continuous_toLp
#check WithLp.prod_inner_apply
#check WithLp.toLp_add
#check WithLp.toLp_smul
#check MeasureTheory.MeasurePreserving.symm
#check WithLp.prodHomeomorph
#check WithLp.volume_preserving_toLp
#check WithLp.volume_preserving_ofLp



end Problem
