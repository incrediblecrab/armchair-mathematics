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
    nlinarith [norm_nonneg k])
  let T := E.trans G
  have hTk : T k = u := hG
  let j := fun p : CertPlane => WithLp.toLp 2 (p, (0 : ℝ))
  have hj (p : CertPlane) : ‖j p‖ = ‖p‖ := by
    have h : ‖j p‖ ^ 2 = ‖p‖ ^ 2 + ‖(0 : ℝ)‖ ^ 2 :=
      WithLp.prod_norm_sq_eq_of_L2 (j p)
    simp only [norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero] at h
    nlinarith [norm_nonneg (j p), norm_nonneg p,
      sq_nonneg (‖j p‖ - ‖p‖)]
  have hji : Isometry j := by
    apply Isometry.of_dist_eq
    intro p q
    rw [dist_eq_norm, dist_eq_norm]
    have he : j p - j q = j (p - q) := by
      dsimp [j]
      rw [← WithLp.toLp_sub]
      congr 1
      exact Prod.ext rfl (sub_self _)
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



end Problem
