import Mathlib

open Set MeasureTheory
open scoped RealInnerProductSpace

namespace Problem

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

noncomputable def simplex (d : ℕ) : Set (E d) :=
  convexHull ℝ (insert 0 (range fun i : Fin d => EuclideanSpace.single i (1 : ℝ)))

def IsConvexBody {d : ℕ} (K : Set (E d)) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty

noncomputable def project {d : ℕ} (u : E d) : E d →L[ℝ] E d :=
  (ℝ ∙ u)ᗮ.starProjection

noncomputable def projectionVolume {d : ℕ} (K : Set (E d)) (u : E d) : ℝ :=
  (Measure.euclideanHausdorffMeasure (d - 1) (project u '' K)).toReal

def projectionBody {d : ℕ} (K : Set (E d)) : Set (E d) :=
  {x | ∀ u : E d, ‖u‖ = 1 → ⟪u, x⟫ ≤ projectionVolume K u}

noncomputable def bodyVolume {d : ℕ} (K : Set (E d)) : ℝ := (volume K).toReal

noncomputable def ratio {d : ℕ} (K : Set (E d)) : ℝ :=
  bodyVolume (projectionBody K) / bodyVolume K ^ (d - 1)

def P : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ K : Set (E d), IsConvexBody K → ratio K ≤ ratio (simplex d)


open scoped Pointwise

private theorem hausdorffVolumeOnSpace {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    (s : Set V) :
    Measure.euclideanHausdorffMeasure (Module.finrank ℝ V) s = volume s := by
  let e := (stdOrthonormalBasis ℝ V).repr
  have hm : MeasurableEmbedding (⇑e) :=
    e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  rw [← e.isometry.euclideanHausdorffMeasure_image s,
    EuclideanSpace.euclideanHausdorffMeasure_eq_volume, ← e.measurePreserving.map_eq,
    hm.map_apply, Set.preimage_image_eq _ e.injective]

theorem projectionVolume_eq_baseVolume {d : ℕ} (u : E d) (hu : ‖u‖ = 1) (K : Set (E d)) :
    projectionVolume K u = (volume ((ℝ ∙ u)ᗮ.orthogonalProjectionOnto '' K)).toReal := by
  let L := ℝ ∙ u
  have hne : u ≠ 0 := by intro h; simp [h] at hu
  have hd := L.finrank_add_finrank_orthogonal
  have hone : Module.finrank ℝ L = 1 := finrank_span_singleton hne
  have hdim : Module.finrank ℝ (E d) = d := by simp [E, finrank_euclideanSpace]
  have hr : Module.finrank ℝ Lᗮ = d - 1 := by omega
  have him : project u '' K =
      Lᗮ.subtypeₗᵢ '' (Lᗮ.orthogonalProjectionOnto '' K) := by
    rw [Set.image_image]
    rfl
  unfold projectionVolume
  rw [him, Lᗮ.subtypeₗᵢ.isometry.euclideanHausdorffMeasure_image,
    ← hr, hausdorffVolumeOnSpace]

theorem split_preserves_volume {d : ℕ} (u : E d) :
    MeasurePreserving (WithLp.ofLp ∘ (ℝ ∙ u).orthogonalDecomposition)
      volume (volume.prod volume) :=
  (WithLp.volume_preserving_ofLp _ _).comp (ℝ ∙ u).orthogonalDecomposition.measurePreserving

private theorem interval_extrusion {s : Set ℝ} (hc : IsCompact s) (hv : Convex ℝ s)
    (hne : s.Nonempty) {t : ℝ} (ht : 0 ≤ t) :
    volume (s + Icc 0 t) = ENNReal.ofReal t + volume s := by
  obtain ⟨a, ha⟩ := hc.exists_isLeast hne
  obtain ⟨b, hb⟩ := hc.exists_isGreatest hne
  have hab := ha.2 hb.1
  have he : s = Icc a b := Subset.antisymm
    (fun x hx => ⟨ha.2 hx, hb.2 hx⟩) (hv.ordConnected.out ha.1 hb.1)
  rw [he, Set.Icc_add_Icc hab ht, add_zero, Real.volume_Icc, Real.volume_Icc,
    ← ENNReal.ofReal_add ht (sub_nonneg.mpr hab)]
  congr 1
  ring

theorem coordinate_extrusion {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] (K : Set (ℝ × V))
    (hK : IsCompact K) (hV : Convex ℝ K) {t : ℝ} (ht : 0 ≤ t) :
    volume (K + Icc 0 t ×ˢ ({0} : Set V)) =
      volume K + ENNReal.ofReal t * volume (Prod.snd '' K) := by
  let D := Icc 0 t ×ˢ ({0} : Set V)
  let F := fun (s : Set (ℝ × V)) (y : V) => (fun a : ℝ => (a, y)) ⁻¹' s
  let B := Prod.snd '' K
  have hB : MeasurableSet B := (hK.image continuous_snd).measurableSet
  have hD : IsCompact D := isCompact_Icc.prod isCompact_singleton
  have fibadd (y : V) : F (K + D) y = F K y + Icc 0 t := by
    ext x
    constructor
    · rintro ⟨⟨a,b⟩,hab,⟨c,z⟩,⟨hc,hz⟩,he⟩
      change z = 0 at hz
      subst z
      have hb : b = y := by simpa using congrArg Prod.snd he
      subst b
      exact ⟨a, hab, c, hc, congrArg Prod.fst he⟩
    · rintro ⟨a,ha,c,hc,he⟩
      exact ⟨(a,y), ha, (c,0), ⟨hc,rfl⟩, Prod.ext he (add_zero y)⟩
  have hf (y : V) : volume (F (K + D) y) =
      B.indicator (fun _ => ENNReal.ofReal t) y + volume (F K y) := by
    rw [fibadd]
    by_cases hy : y ∈ B
    · rw [Set.indicator_of_mem hy]
      obtain ⟨⟨x,b⟩,hx,rfl⟩ := hy
      apply interval_extrusion _ _ ⟨x,hx⟩ ht
      · have he : F K b = Prod.fst '' (K ∩ Prod.snd ⁻¹' ({b} : Set V)) := by
          ext a
          constructor
          · intro ha
            exact ⟨(a,b), ⟨ha,rfl⟩, rfl⟩
          · rintro ⟨⟨a',b'⟩,⟨ha,hb⟩,he⟩
            change b' = b at hb
            change a' = a at he
            subst b'
            subst a'
            exact ha
        rw [he]
        exact (hK.inter_right (isClosed_singleton.preimage continuous_snd)).image continuous_fst
      · intro a ha c hc l m hl hm hsum
        have h := hV (show (a,b) ∈ K from ha) (show (c,b) ∈ K from hc) hl hm hsum
        change (l • a + m • c, l • b + m • b) ∈ K at h
        change (l • a + m • c, b) ∈ K
        simpa only [← add_smul, hsum, one_smul] using h
    · have he : F K y = ∅ := Set.eq_empty_iff_forall_notMem.mpr
          (fun a ha => hy ⟨(a,y),ha,rfl⟩)
      simp [he, hy]
  change (volume.prod volume) (K + D) =
    (volume.prod volume) K + ENNReal.ofReal t * volume B
  rw [Measure.prod_apply_symm (hK.add hD).measurableSet, Measure.prod_apply_symm hK.measurableSet]
  change (∫⁻ y : V, volume (F (K + D) y)) =
    (∫⁻ y : V, volume (F K y)) + ENNReal.ofReal t * volume B
  simp_rw [hf]
  rw [lintegral_add_left (measurable_const.indicator hB), lintegral_indicator hB]
  simp [add_comm]

theorem witness_arithmetic : ((11 : ℝ) * 10^10 / (Nat.factorial 10 : ℝ))^2 >
    (21 : ℝ) * 20^20 / (Nat.factorial 20 : ℝ) := by norm_num [Nat.factorial]

#check LinearIsometry.equivRange
#check LinearIsometry.range_toSpanSingleton
#check LinearEquiv.toSpanNonzeroSingleton
#check LinearIsometryEquiv.ofSurjective
#check MeasurePreserving.prod
#check Convex.linear_image
#check WithLp.linearEquiv
#check LinearEquiv.prodCongr
#check Submodule.orthogonalProjectionOnto_apply_of_mem
#check Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal



end Problem
