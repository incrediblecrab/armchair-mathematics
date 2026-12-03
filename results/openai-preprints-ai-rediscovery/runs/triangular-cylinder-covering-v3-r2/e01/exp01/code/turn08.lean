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

theorem cert_rotate (v u : Space) (hvu : ‖v‖ = ‖u‖) :
    ∃ G : Space ≃ₗᵢ[ℝ] Space, G v = u := by
  by_cases h : v + u = 0
  · refine ⟨LinearIsometryEquiv.neg ℝ, ?_⟩
    change -v = u
    calc
      -v = -v + (v + u) := by rw [h, add_zero]
      _ = u := by abel
  · refine ⟨(Submodule.span ℝ ({v + u} : Set Space)).reflection, ?_⟩
    have hr : inner ℝ (v + u) v / ‖v + u‖ ^ 2 = 1 / 2 := by
      apply (div_eq_iff (pow_ne_zero 2 (norm_ne_zero_iff.mpr h))).2
      rw [inner_add_left, real_inner_self_eq_norm_sq, norm_add_sq_real,
        real_inner_comm u v, hvu]
      ring
    rw [Submodule.reflection_singleton_apply]
    change 2 • ((inner ℝ (v + u) v / ‖v + u‖ ^ 2) • (v + u)) - v = u
    rw [hr, two_smul, ← add_smul]
    norm_num

theorem cert_exists_chart (u : Space) (hu : ‖u‖ = 1) :
    ∃ L : CertPlane → Space, Isometry L ∧ (∀ p, inner ℝ u (L p) = 0) ∧
      MeasurePreserving (fun z : CertPlane × ℝ => L z.1 + z.2 • u) volume volume := by
  have hd : Module.finrank ℝ CertProduct = 3 := calc
    _ = Module.finrank ℝ (CertPlane × ℝ) := (WithLp.linearEquiv 2 ℝ _).finrank_eq
    _ = 3 := by simp [Module.finrank_prod, CertPlane]
  let E : CertProduct ≃ₗᵢ[ℝ] Space :=
    ((stdOrthonormalBasis ℝ CertProduct).reindex (finCongr hd)).repr
  let k : CertProduct := WithLp.toLp 2 ((0 : CertPlane), (1 : ℝ))
  have hk2 : ‖k‖ ^ 2 = ‖(0 : CertPlane)‖ ^ 2 + ‖(1 : ℝ)‖ ^ 2 :=
    WithLp.prod_norm_sq_eq_of_L2 k
  obtain ⟨G, hG⟩ := cert_rotate (E k) u (by
    rw [E.norm_map, hu]
    simp at hk2
    rcases hk2 with h | h <;> linarith [norm_nonneg k])
  let T := E.trans G
  have hTk : T k = u := hG
  let j := fun p : CertPlane => WithLp.toLp 2 (p, (0 : ℝ))
  have hj (p : CertPlane) : ‖j p‖ = ‖p‖ := by
    have h : ‖j p‖ ^ 2 = ‖p‖ ^ 2 + ‖(0 : ℝ)‖ ^ 2 :=
      WithLp.prod_norm_sq_eq_of_L2 (j p)
    simp only [norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero] at h
    have hz : (‖j p‖ - ‖p‖) * (‖j p‖ + ‖p‖) = 0 := by nlinarith only [h]
    rcases mul_eq_zero.mp hz with hz | hz <;> linarith [norm_nonneg (j p), norm_nonneg p]
  have hji : Isometry j := by
    apply Isometry.of_dist_eq
    intro p q
    rw [dist_eq_norm, dist_eq_norm]
    have he : j p - j q = j (p - q) := by
      dsimp [j]
      rw [← WithLp.toLp_sub]
      exact congrArg (WithLp.toLp 2) (Prod.ext rfl (sub_self _))
    rw [he, hj]
  refine ⟨fun p => T (j p), T.isometry.comp hji, ?_, ?_⟩
  · intro p
    rw [← hTk, T.inner_map_map, WithLp.prod_inner_apply]
    change inner ℝ (0 : CertPlane) p + inner ℝ (1 : ℝ) 0 = 0
    simp
  · have he : (fun z : CertPlane × ℝ => T (j z.1) + z.2 • u) = T ∘ WithLp.toLp 2 := by
      funext z
      have hz : (z.1, (0 : ℝ)) + z.2 • ((0, 1) : CertPlane × ℝ) = z := by
        apply Prod.ext <;> simp
      change T (j z.1) + z.2 • u = T (WithLp.toLp 2 z)
      calc
        _ = T (WithLp.toLp 2 ((z.1, (0 : ℝ)) + z.2 • ((0, 1) : CertPlane × ℝ))) := by
          rw [WithLp.toLp_add, WithLp.toLp_smul, T.map_add, T.map_smul, ← hTk]
        _ = _ := by rw [hz]
    rw [he]
    exact T.measurePreserving.comp (WithLp.volume_preserving_toLp CertPlane ℝ)

theorem cert_projection_add (u b : Space) (hu : ‖u‖ = 1)
    (hb : inner ℝ u b = 0) (t : ℝ) : projection u (b + t • u) = b := by
  simp [projection, inner_add_right, real_inner_smul_right, hb, hu]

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

theorem cert_cylinder_bound (c : Cylinder) (ρ : Space → ENNReal) (hm : Measurable ρ)
    (hl : ∀ b : Space, (∫⁻ t : ℝ, ρ (b + t • c.axis)) ≤ 1) :
    (volume.withDensity ρ) c.carrier ≤ Measure.euclideanHausdorffMeasure 2 c.base := by
  obtain ⟨L, hi, ho, hp⟩ := cert_exists_chart c.axis c.unit_axis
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

theorem cert_line_test {K : Set Space} {m : ℕ} (c : Fin m → Cylinder)
    (hc : Covers K c) (ρ : Space → ENNReal) (hm : Measurable ρ)
    (hl : ∀ u : Space, ‖u‖ = 1 → ∀ b : Space, (∫⁻ t : ℝ, ρ (b + t • u)) ≤ 1) :
    ((volume.withDensity ρ) K).toReal ≤ totalArea c := by
  let μ := volume.withDensity ρ
  have h : μ K ≤ ∑ i, Measure.euclideanHausdorffMeasure 2 (c i).base := calc
    μ K ≤ μ (⋃ i, (c i).carrier) :=
      measure_mono (fun x hx => Set.mem_iUnion.mpr (hc x hx))
    _ ≤ ∑' i, μ (c i).carrier := measure_iUnion_le _
    _ = ∑ i, μ (c i).carrier := tsum_fintype _
    _ ≤ ∑ i, Measure.euclideanHausdorffMeasure 2 (c i).base :=
      Finset.sum_le_sum (fun i _ => cert_cylinder_bound _ _ hm (hl _ (c i).unit_axis))
  have hf : (∑ i, Measure.euclideanHausdorffMeasure 2 (c i).base) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr (fun i _ => (c i).finite_area)
  unfold totalArea area
  rw [← ENNReal.toReal_sum (fun (i : Fin m) _ => (c i).finite_area)]
  exact (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top hf h) hf).2 h

#check MeasureTheory.ofReal_integral_eq_lintegral_ofReal
#check integral_Ioo_eq_integral_Ioc
#check intervalIntegral.integral_of_le
#check intervalIntegral.integral_const_mul
#check integral_id
#check Continuous.integrableOn_Icc



end Problem
