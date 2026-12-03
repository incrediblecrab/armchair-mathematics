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


-- from e01/library/l00
theorem witness_arithmetic : ((11 : ℝ) * 10^10 / (Nat.factorial 10 : ℝ))^2 >
    (21 : ℝ) * 20^20 / (Nat.factorial 20 : ℝ) := by norm_num [Nat.factorial]

-- from e01/library/l01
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

theorem volume_segment_extrusion {d : ℕ} (K : Set (E d)) (hK : IsCompact K)
    (hconv : Convex ℝ K) (u : E d) (hu : ‖u‖ = 1) {t : ℝ} (ht : 0 ≤ t) :
    volume (K + ((fun r : ℝ => r • u) '' Icc 0 t)) = volume K +
      ENNReal.ofReal t * volume ((ℝ ∙ u)ᗮ.orthogonalProjectionOnto '' K) := by
  let L := ℝ ∙ u
  have hne : u ≠ 0 := by intro h; simp [h] at hu
  let e : ℝ ≃ₗᵢ[ℝ] ↥L :=
    { LinearEquiv.toSpanNonzeroSingleton ℝ (E d) u hne with
      norm_map' := by intro r; change ‖r • u‖ = ‖r‖; simp [norm_smul, hu] }
  let g : E d ≃ₗ[ℝ] (ℝ × ↥Lᗮ) :=
    (L.orthogonalDecomposition.toLinearEquiv.trans (WithLp.linearEquiv 2 ℝ (↥L × ↥Lᗮ))).trans
      (e.symm.toLinearEquiv.prodCongr (LinearEquiv.refl ℝ ↥Lᗮ))
  have mid : MeasurePreserving (id : ↥Lᗮ → ↥Lᗮ) volume volume := by
    first | exact MeasurePreserving.id _ | exact MeasurePreserving.id | exact ⟨measurable_id, Measure.map_id⟩
  have mg : MeasurePreserving (⇑g) volume volume :=
    (e.symm.measurePreserving.prod mid).comp (split_preserves_volume u)
  have cg : Continuous (⇑g) := g.toLinearMap.continuous_of_finiteDimensional
  have hvol (A : Set (E d)) (hA : IsCompact A) : volume (g '' A) = volume A := calc
    volume (g '' A) = volume (g ⁻¹' (g '' A)) :=
      (mg.measure_preimage (hA.image cg).measurableSet.nullMeasurableSet).symm
    _ = volume A := by rw [Set.preimage_image_eq _ g.injective]
  have hproj (x : E d) : (g x).2 = Lᗮ.orthogonalProjectionOnto x := by
    change (WithLp.ofLp (L.orthogonalDecomposition x)).2 = _
    rw [Submodule.orthogonalDecomposition_apply]
  have hfst (x : E d) : (g x).1 = e.symm (L.orthogonalProjectionOnto x) := by
    change e.symm ((WithLp.ofLp (L.orthogonalDecomposition x)).1) = _
    rw [Submodule.orthogonalDecomposition_apply]
  have hgseg (r : ℝ) : g (r • u) = (r,0) := by
    have h₁ : L.orthogonalProjectionOnto (r • u) = e r := by
      change L.orthogonalProjectionOnto (↑(e r)) = e r
      simp <;> exact?
    have h₂ : Lᗮ.orthogonalProjectionOnto (r • u) = 0 := by
      apply Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal
      have hh : r • u ∈ L := (e r).property
      first
      | exact L.le_orthogonal_orthogonal hh
      | simpa only [Submodule.orthogonal_orthogonal] using hh
      | simpa using hh
      | exact?
    exact Prod.ext (by rw [hfst,h₁,e.symm_apply_apply]) ((hproj _).trans h₂)
  let S := (fun r : ℝ => r • u) '' Icc 0 t
  have hS : IsCompact S := isCompact_Icc.image (continuous_id.smul continuous_const)
  have hseg : g '' S = Icc 0 t ×ˢ ({0} : Set ↥Lᗮ) := by
    ext ⟨a,y⟩
    constructor
    · rintro ⟨_,⟨r,hr,rfl⟩,he⟩
      rw [← he, hgseg]
      exact ⟨hr,rfl⟩
    · rintro ⟨ha,hy⟩
      change y = 0 at hy
      subst y
      exact ⟨a • u,⟨a,ha,rfl⟩,hgseg a⟩
  have hadd : g '' (K + S) = g '' K + g '' S := by
    ext z
    constructor
    · rintro ⟨_,⟨x,hx,y,hy,rfl⟩,rfl⟩
      exact ⟨g x,⟨x,hx,rfl⟩,g y,⟨y,hy,rfl⟩,(g.map_add x y).symm⟩
    · rintro ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩
      exact ⟨x+y,⟨x,hx,y,hy,rfl⟩,g.map_add x y⟩
  have hbase : Prod.snd '' (g '' K) = Lᗮ.orthogonalProjectionOnto '' K := by
    ext y
    constructor
    · rintro ⟨_,⟨x,hx,rfl⟩,he⟩
      exact ⟨x,hx,(hproj x).symm.trans he⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨g x,⟨x,hx,rfl⟩,hproj x⟩
  have hext := coordinate_extrusion (g '' K) (hK.image cg) (hconv.linear_image g.toLinearMap) ht
  change volume (K + S) = _
  rw [← hvol (K + S) (hK.add hS), hadd, hseg, hext, hvol K hK, hbase]

theorem bodyVolume_segment_extrusion {d : ℕ} (K : Set (E d)) (hK : IsCompact K)
    (hc : Convex ℝ K) (u : E d) (hu : ‖u‖ = 1) {t : ℝ} (ht : 0 ≤ t) :
    bodyVolume (K + ((fun r : ℝ => r • u) '' Icc 0 t)) =
      bodyVolume K + t * projectionVolume K u := by
  have hB := hK.image (ℝ ∙ u)ᗮ.orthogonalProjectionOnto.continuous
  have hkfin : volume K ≠ ⊤ := by first | exact hK.measure_lt_top.ne | finiteness
  have hbfin : volume ((ℝ ∙ u)ᗮ.orthogonalProjectionOnto '' K) ≠ ⊤ := by
    first | exact hB.measure_lt_top.ne | finiteness
  unfold bodyVolume
  rw [volume_segment_extrusion K hK hc u hu ht, projectionVolume_eq_baseVolume u hu K,
    ENNReal.toReal_add hkfin (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hbfin),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal ht]

-- from e01/library/l02
open scoped Pointwise

def coordSimplex (m : ℕ) (r : ℝ) : Set (E m) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ r}

noncomputable def posPart {m : ℕ} (v : E m) : E m :=
  WithLp.toLp 2 (fun i => max (v i) 0)

noncomputable def gamma {m : ℕ} (v : E m) : ℝ :=
  max (∑ i, max (v i) 0) (∑ i, max (-(v i)) 0)

theorem simplex_eq_coordSimplex (m : ℕ) : simplex m = coordSimplex m 1 := by
  classical
  apply Set.Subset.antisymm
  · apply convexHull_min
    · intro z hz
      rcases Set.mem_insert_iff.mp hz with rfl | ⟨i, rfl⟩
      · simp [coordSimplex]
      · constructor
        · intro j
          rw [EuclideanSpace.single_apply]
          split <;> norm_num
        · simp
    · intro x hx y hy a b ha hb hab
      change (∀ i, 0 ≤ a * x i + b * y i) ∧ ∑ i, (a * x i + b * y i) ≤ 1
      refine ⟨fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_⟩
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      exact (add_le_add (mul_le_mul_of_nonneg_left hx.2 ha)
        (mul_le_mul_of_nonneg_left hy.2 hb)).trans_eq (by simpa using hab)
  · intro x hx
    let w : Option (Fin m) → ℝ
      | none => 1 - ∑ i, x i
      | some i => x i
    let z : Option (Fin m) → E m
      | none => 0
      | some i => EuclideanSpace.single i 1
    have hw (i : Option (Fin m)) : 0 ≤ w i := by
      cases i with
      | none => exact sub_nonneg.mpr hx.2
      | some i => exact hx.1 i
    have hz (i : Option (Fin m)) : z i ∈ simplex m := by
      apply subset_convexHull ℝ _
      cases i with
      | none => exact Set.mem_insert _ _
      | some i => exact Set.mem_insert_of_mem _ ⟨i, rfl⟩
    have h := (convex_convexHull ℝ
      (insert (0 : E m) (range fun i : Fin m => EuclideanSpace.single i (1 : ℝ)))).sum_mem
      (t := Finset.univ) (w := w) (z := z) (fun i _ => hw i)
      (by simp [Fintype.sum_option, w]) (fun i _ => hz i)
    have heval {ι : Type} (s : Finset ι) (f : ι → E m) (j : Fin m) :
        (∑ i ∈ s, f i) j = ∑ i ∈ s, f i j := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        simp only [Finset.sum_insert hi]
        change f i j + (∑ k ∈ s, f k) j = _
        rw [ih]
    have he : ∑ i, w i • z i = x := by
      ext j
      rw [heval, Fintype.sum_option]
      change ((1 - ∑ i, x i) • (0 : E m)) j +
        ∑ i : Fin m, x i * (EuclideanSpace.single i (1 : ℝ)) j = x j
      simp [EuclideanSpace.single_apply, mul_ite]
    rw [he] at h
    exact h

theorem coordSimplex_eq_dilate {m : ℕ} {r : ℝ} (hr : 0 < r) :
    coordSimplex m r = (fun x : E m => r • x) '' simplex m := by
  rw [simplex_eq_coordSimplex]
  ext x
  constructor
  · intro hx
    refine ⟨r⁻¹ • x, ⟨fun i => mul_nonneg (inv_nonneg.mpr hr.le) (hx.1 i), ?_⟩, ?_⟩
    · change ∑ i, r⁻¹ * x i ≤ 1
      rw [← Finset.mul_sum]
      calc
        _ ≤ r⁻¹ * r := mul_le_mul_of_nonneg_left hx.2 (inv_nonneg.mpr hr.le)
        _ = 1 := inv_mul_cancel₀ hr.ne'
    · simp [smul_smul, hr.ne']
  · rintro ⟨y, hy, rfl⟩
    refine ⟨fun i => mul_nonneg hr.le (hy.1 i), ?_⟩
    change ∑ i, r * y i ≤ r
    rw [← Finset.mul_sum]
    simpa using mul_le_mul_of_nonneg_left hy.2 hr.le

theorem coordSimplex_overlap {m : ℕ} (v : E m) :
    coordSimplex m 1 ∩ ((fun y : E m => v + y) '' coordSimplex m 1) =
      (fun y : E m => posPart v + y) '' coordSimplex m (1 - gamma v) := by
  ext x
  have shift_mem (w : E m) (r : ℝ) :
      x ∈ (fun y : E m => w + y) '' coordSimplex m r ↔
        x - w ∈ coordSimplex m r := by
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
    · intro h
      exact ⟨x - w, h, by abel⟩
  rw [Set.mem_inter_iff, shift_mem, shift_mem]
  change (((∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1) ∧
    ((∀ i, 0 ≤ x i - v i) ∧ ∑ i, (x i - v i) ≤ 1)) ↔
    ((∀ i, 0 ≤ x i - max (v i) 0) ∧
      ∑ i, (x i - max (v i) 0) ≤ 1 - gamma v)
  have hs : ∑ i, v i = (∑ i, max (v i) 0) - ∑ i, max (-(v i)) 0 := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rcases le_total (v i) 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
      ring
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
      ring
  simp only [Finset.sum_sub_distrib, hs, gamma]
  constructor
  · rintro ⟨⟨hx, hX⟩, ⟨hz, hZ⟩⟩
    refine ⟨fun i => sub_nonneg.mpr (max_le (sub_nonneg.mp (hz i)) (hx i)), ?_⟩
    rcases le_total (∑ i, max (v i) 0) (∑ i, max (-(v i)) 0) with h | h
    · rw [max_eq_right h]
      linarith
    · rw [max_eq_left h]
      linarith
  · rintro ⟨hy, hY⟩
    have hc (i) := max_le_iff.mp (sub_nonneg.mp (hy i))
    have hP := le_max_left (∑ i, max (v i) 0) (∑ i, max (-(v i)) 0)
    have hN := le_max_right (∑ i, max (v i) 0) (∑ i, max (-(v i)) 0)
    exact ⟨⟨fun i => (hc i).2, by linarith⟩,
      ⟨fun i => sub_nonneg.mpr (hc i).1, by linarith⟩⟩

theorem bodyVolume_translate {m : ℕ} (a : E m) (s : Set (E m)) :
    bodyVolume ((fun y : E m => a + y) '' s) = bodyVolume s := by
  have he : (fun y : E m => a + y) '' s = (fun y : E m => -a + y) ⁻¹' s := by
    ext x
    change (∃ y ∈ s, a + y = x) ↔ -a + x ∈ s
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
    · intro hx
      exact ⟨_, hx, by simp⟩
  simp only [bodyVolume, he, measure_preimage_add]

theorem simplex_overlap_volume {m : ℕ} (v : E m) (hv : gamma v < 1) :
    bodyVolume (simplex m ∩ ((fun y : E m => v + y) '' simplex m)) =
      (1 - gamma v) ^ m * bodyVolume (simplex m) := by
  have h := coordSimplex_overlap v
  rw [← simplex_eq_coordSimplex, coordSimplex_eq_dilate (sub_pos.mpr hv)] at h
  rw [h, bodyVolume_translate]
  change (volume ((1 - gamma v) • simplex m)).toReal = _
  rw [Measure.addHaar_smul_of_nonneg volume (sub_nonneg.mpr hv.le), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg (sub_nonneg.mpr hv.le) _)]
  simp [E, bodyVolume]

theorem simplex_prod_overlap_volume {m : ℕ} (v w : E m)
    (hv : gamma v < 1) (hw : gamma w < 1) :
    (volume ((simplex m ×ˢ simplex m) ∩
      ((fun y : E m × E m => (v,w) + y) '' (simplex m ×ˢ simplex m)))).toReal =
      bodyVolume (simplex m) ^ 2 * (1 - gamma v) ^ m * (1 - gamma w) ^ m := by
  let s := simplex m
  have h : (s ×ˢ s) ∩ ((fun y : E m × E m => (v,w) + y) '' (s ×ˢ s)) =
      (s ∩ ((fun y : E m => v + y) '' s)) ×ˢ (s ∩ ((fun y : E m => w + y) '' s)) := by
    ext ⟨x,y⟩
    constructor
    · rintro ⟨⟨hx,hy⟩, ⟨⟨z,k⟩, ⟨hz,hk⟩, h⟩⟩
      exact ⟨⟨hx, z,hz, congrArg Prod.fst h⟩, ⟨hy,k,hk,congrArg Prod.snd h⟩⟩
    · rintro ⟨⟨hx,z,hz,hzx⟩, ⟨hy,k,hk,hky⟩⟩
      exact ⟨⟨hx,hy⟩, (z,k), ⟨hz,hk⟩, Prod.ext hzx hky⟩
  change (volume ((s ×ˢ s) ∩ _)).toReal = _
  rw [h]
  change ((volume.prod volume) _).toReal = _
  rw [Measure.prod_prod, ENNReal.toReal_mul]
  change bodyVolume (simplex m ∩ _) * bodyVolume (simplex m ∩ _) = _
  rw [simplex_overlap_volume v hv, simplex_overlap_volume w hw]
  ring

open scoped Pointwise Topology
open Filter

theorem gamma_nonneg' {m : ℕ} (u : E m) : 0 ≤ gamma u :=
  (Finset.sum_nonneg fun i _ => le_max_right (u i) 0).trans (le_max_left _ _)

theorem gamma_smul' {m : ℕ} (u : E m) {t : ℝ} (ht : 0 ≤ t) :
    gamma (t • u) = t * gamma u := by
  have hm (a : ℝ) : max (t * a) 0 = t * max a 0 := by
    rcases le_total a 0 with h | h
    · simp [max_eq_right h, max_eq_right (mul_nonpos_of_nonneg_of_nonpos ht h)]
    · simp [max_eq_left h, max_eq_left (mul_nonneg ht h)]
  change max (∑ i, max (t * u i) 0) (∑ i, max (-(t * u i)) 0) = _
  simp only [← mul_neg, hm, ← Finset.mul_sum, gamma]
  rcases le_total (∑ i, max (u i) 0) (∑ i, max (-(u i)) 0) with h | h
  · rw [max_eq_right h, max_eq_right (mul_le_mul_of_nonneg_left h ht)]
  · rw [max_eq_left h, max_eq_left (mul_le_mul_of_nonneg_left h ht)]

theorem simplex_compact' (m : ℕ) : IsCompact (simplex m) :=
  Set.Finite.isCompact_convexHull ℝ
    ((Set.finite_range (fun i : Fin m => EuclideanSpace.single i (1 : ℝ))).insert 0)

theorem simplex_convex' (m : ℕ) : Convex ℝ (simplex m) := convex_convexHull _ _

theorem simplex_sweep_sub' {m : ℕ} (u : E m) {t : ℝ} (ht : 0 ≤ t) :
    simplex m + ((fun s : ℝ => s • u) '' Icc 0 t) ⊆
      (fun y : E m => -(t • posPart (-u)) + y) '' coordSimplex m (1 + t * gamma u) := by
  rintro x ⟨z, hz, _, ⟨s, hs, rfl⟩, rfl⟩
  rw [simplex_eq_coordSimplex] at hz
  refine ⟨t • posPart (-u) + (z + s • u), ⟨?_, ?_⟩, by abel⟩
  · intro i
    change 0 ≤ t * max (-(u i)) 0 + (z i + s * u i)
    rcases le_total (u i) 0 with hi | hi
    · rw [max_eq_left (neg_nonneg.mpr hi)]
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs.2) hi, hz.1 i]
    · rw [max_eq_right (neg_nonpos.mpr hi)]
      linarith [mul_nonneg hs.1 hi, hz.1 i]
  · change ∑ i, (t * max (-(u i)) 0 + (z i + s * u i)) ≤ _
    have hid (a : ℝ) : a = max a 0 - max (-a) 0 := by
      rcases le_total a 0 with h | h
      · simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
      · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    have hsum : ∑ i, u i = (∑ i, max (u i) 0) - ∑ i, max (-(u i)) 0 := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => hid _
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hsum]
    have ha : (∑ i, max (u i) 0) ≤ gamma u := le_max_left _ _
    have hb : (∑ i, max (-(u i)) 0) ≤ gamma u := le_max_right _ _
    nlinarith [hz.2, mul_le_mul_of_nonneg_left ha hs.1,
      mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hs.2)]

theorem bodyVolume_mono_compact' {m : ℕ} {S T : Set (E m)}
    (hT : IsCompact T) (h : S ⊆ T) : bodyVolume S ≤ bodyVolume T :=
  ENNReal.toReal_mono hT.measure_lt_top.ne (measure_mono h)

theorem bodyVolume_coord' (m : ℕ) {r : ℝ} (hr : 0 < r) :
    bodyVolume (coordSimplex m r) = r ^ m * bodyVolume (simplex m) := by
  rw [coordSimplex_eq_dilate hr]
  change (volume (r • simplex m)).toReal = _
  rw [Measure.addHaar_smul_of_nonneg volume hr.le, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
  simp [E, bodyVolume]

theorem simplex_projection_upper' {m : ℕ} (u : E m) (hu : ‖u‖ = 1) :
    projectionVolume (simplex m) u ≤ (m : ℝ) * bodyVolume (simplex m) * gamma u := by
  let V := bodyVolume (simplex m)
  let a := gamma u
  have hd : HasDerivAt (fun t : ℝ => (1 + t*a)^m * V) ((m : ℝ)*V*a) 0 := by
    convert (((((hasDerivAt_id (0 : ℝ)).mul_const a).const_add 1).pow m).mul_const V) using 1 <;>
      simp [id] <;> ring
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hd.tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  have hr : 0 < 1 + t * gamma u := by
    linarith [mul_nonneg ht.le (gamma_nonneg' u)]
  have hc : IsCompact (coordSimplex m (1 + t * gamma u)) := by
    rw [coordSimplex_eq_dilate hr]
    exact (simplex_compact' m).image (continuous_const.smul continuous_id)
  have h := bodyVolume_mono_compact' (hc.image (continuous_const.add continuous_id))
    (simplex_sweep_sub' u ht.le)
  rw [bodyVolume_segment_extrusion _ (simplex_compact' m) (simplex_convex' m) u hu ht.le,
    bodyVolume_translate, bodyVolume_coord' m hr] at h
  simp only [zero_add, zero_mul, add_zero, one_pow, one_mul, smul_eq_mul]
  rw [← div_eq_inv_mul, le_div_iff₀ ht]
  dsimp only [V, a]
  linarith only [h]

theorem projection_loss_le' {d : ℕ} (K : Set (E d)) (hK : IsCompact K)
    (hc : Convex ℝ K) (u : E d) (hu : ‖u‖ = 1) {t : ℝ} (ht : 0 ≤ t) :
    bodyVolume K - bodyVolume (K ∩ ((fun y : E d => t • u + y) '' K)) ≤
      t * projectionVolume K u := by
  let T := (fun y : E d => t • u + y) '' K
  let S := (fun r : ℝ => r • u) '' Icc 0 t
  have hT : IsCompact T := hK.image (continuous_const.add continuous_id)
  have hS : IsCompact S := isCompact_Icc.image (continuous_id.smul continuous_const)
  have hsub : K ∪ T ⊆ K + S := by
    rintro x (hx | ⟨z, hz, rfl⟩)
    · exact ⟨x, hx, 0, ⟨0, ⟨le_rfl, ht⟩, zero_smul _ _⟩, add_zero _⟩
    · exact ⟨z, hz, t • u, ⟨t, ⟨ht, le_rfl⟩, rfl⟩, add_comm _ _⟩
  have h := bodyVolume_mono_compact' (hK.add hS) hsub
  change bodyVolume (K ∪ T) ≤ bodyVolume (K + ((fun r : ℝ => r • u) '' Icc 0 t)) at h
  rw [bodyVolume_segment_extrusion _ hK hc u hu ht] at h
  have he : volume (K ∪ T) + volume (K ∩ T) = volume K + volume T := by
    first | exact measure_union_add_inter K hT.measurableSet
          | exact measure_union_add_inter hT.measurableSet K
          | exact?
  have he' := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_add (hK.union hT).measure_lt_top.ne
    (hK.inter_right hT.isClosed).measure_lt_top.ne,
    ENNReal.toReal_add hK.measure_lt_top.ne hT.measure_lt_top.ne] at he'
  change bodyVolume (K ∪ T) + bodyVolume (K ∩ T) = bodyVolume K + bodyVolume T at he'
  have htvol : bodyVolume T = bodyVolume K := bodyVolume_translate _ _
  change bodyVolume K - bodyVolume (K ∩ T) ≤ _
  linarith only [he', htvol, h]

theorem projection_lower_of_overlap' {d m : ℕ} (K : Set (E d)) (hK : IsCompact K)
    (hc : Convex ℝ K) (u : E d) (hu : ‖u‖ = 1) (a b : ℝ)
    (ho : ∀ᶠ t : ℝ in 𝓝[>] 0, bodyVolume (K ∩ ((fun y : E d => t • u + y) '' K)) =
      bodyVolume K * (1-t*a)^m * (1-t*b)^m) :
    (m : ℝ) * bodyVolume K * (a+b) ≤ projectionVolume K u := by
  let V := bodyVolume K
  have ha := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub
    ((hasDerivAt_id (0 : ℝ)).mul_const a)).pow m
  have hb := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub
    ((hasDerivAt_id (0 : ℝ)).mul_const b)).pow m
  have hd : HasDerivAt (fun t : ℝ => V - V * (1-t*a)^m * (1-t*b)^m)
      ((m : ℝ) * V * (a+b)) 0 := by
    convert (hasDerivAt_const (0 : ℝ) V).sub ((ha.const_mul V).mul hb) using 1 <;>
      simp [id] <;> ring
  apply le_of_tendsto hd.tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin, ho] with t ht he
  change 0 < t at ht
  have h := projection_loss_le' K hK hc u hu ht.le
  rw [he] at h
  simp only [zero_add, zero_mul, sub_zero, one_pow, mul_one, sub_self, smul_eq_mul]
  rw [← div_eq_inv_mul, div_le_iff₀ ht]
  dsimp only [V]
  linarith only [h]

#check LinearIsometryEquiv.ofFinrankEq
#check LinearIsometryEquiv.ofEqFinrank
#check WithLp.prod_inner_apply
#check WithLp.inner_apply
#check WithLp.linearEquiv
#check WithLp.prodContinuousLinearEquiv
#check WithLp.volume_preserving_ofLp
#check MeasureTheory.volume_preserving_piFinSuccAbove
#check MeasureTheory.measurePreserving_piFinSuccAbove
#check MeasurableEquiv.measurePreserving_piFinSuccAbove
#check MeasurableEquiv.volume_preserving_piFinSuccAbove
#check integral_pow
#check intervalIntegral.integral_comp_sub_left
#check ofReal_integral_eq_lintegral_ofReal
#check integral_Icc_eq_integral_Ioc
#check intervalIntegral.integral_of_le
#check MeasureTheory.Measure.map_linearMap_addHaar_pi_eq_smul_addHaar
#check LinearEquiv.volume_image
#check LinearEquiv.addHaar_image
#check Convex.interior_nonempty_iff_affineSpan_eq_top
#check Convex.interior_nonempty_iff_measure_pos



end Problem
