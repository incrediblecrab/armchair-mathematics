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

theorem upper_slope' (n : ℕ) (V a p : ℝ)
    (h : ∀ t : ℝ, 0 < t → V + t*p ≤ (1+t*a)^n * V) :
    p ≤ (n : ℝ)*V*a := by
  have hd : HasDerivAt (fun t : ℝ => (1+t*a)^n * V) ((n : ℝ)*V*a) 0 := by
    convert (((((hasDerivAt_id (0 : ℝ)).mul_const a).const_add 1).pow n).mul_const V) using 1 <;>
      first | rfl | (try simp [id]; ring)
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hd.tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  simp only [zero_add, zero_mul, add_zero, one_pow, one_mul, smul_eq_mul]
  rw [← div_eq_inv_mul, le_div_iff₀ ht]
  linarith only [h t ht]

theorem lower_slope' (n : ℕ) (V a b p : ℝ)
    (h : ∀ᶠ t : ℝ in 𝓝[>] 0, V - V*(1-t*a)^n*(1-t*b)^n ≤ t*p) :
    (n : ℝ)*V*(a+b) ≤ p := by
  have ha := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub
    ((hasDerivAt_id (0 : ℝ)).mul_const a)).pow n
  have hb := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub
    ((hasDerivAt_id (0 : ℝ)).mul_const b)).pow n
  have hd : HasDerivAt (fun t : ℝ => V - V*(1-t*a)^n*(1-t*b)^n)
      ((n : ℝ)*V*(a+b)) 0 := by
    convert (hasDerivAt_const (0 : ℝ) V).sub ((ha.const_mul V).mul hb) using 1 <;>
      first | rfl | (try simp [id]; ring)
  apply le_of_tendsto hd.tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin, h] with t ht he
  change 0 < t at ht
  simp only [zero_add, zero_mul, sub_zero, one_pow, mul_one, sub_self, smul_eq_mul]
  rw [← div_eq_inv_mul, div_le_iff₀ ht]
  linarith only [he]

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

theorem simplex_int' (n : ℕ) : (interior (simplex n)).Nonempty := by
  let U := (⋂ i : Fin n, {x : E n | 0 < x i}) ∩ {x : E n | ∑ i, x i < 1}
  have ev (i : Fin n) : Continuous (fun x : E n => x i) := by fun_prop
  have ho : IsOpen U := (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const
    (ev i)).inter (isOpen_lt (by fun_prop) continuous_const)
  have hs : U ⊆ simplex n := by
    rw [simplex_eq_coordSimplex]
    intro x hx
    exact ⟨fun i => (show 0 < x i from Set.mem_iInter.mp hx.1 i).le, hx.2.le⟩
  let z : E n := WithLp.toLp 2 (fun _ => 1 / ((n : ℝ)+1))
  refine ⟨z, interior_mono hs ?_⟩
  rw [ho.interior_eq]
  refine ⟨Set.mem_iInter.mpr (fun i => ?_), ?_⟩
  · change 0 < 1 / ((n : ℝ)+1)
    positivity
  · change ∑ _ : Fin n, (1 / ((n : ℝ)+1)) < 1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_div]
    rw [← div_eq_mul_inv, div_lt_one (by positivity)]
    linarith

def ds' (n : ℕ) (r : ℝ) : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ r}

theorem ds'_closed (n : ℕ) (r : ℝ) : IsClosed (ds' n r) := by
  have he : ds' n r = (⋂ i : Fin n, {x : Fin n → ℝ | 0 ≤ x i}) ∩
      {x : Fin n → ℝ | ∑ i, x i ≤ r} := by ext; simp [ds']
  rw [he]
  exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_le (by fun_prop) continuous_const)

theorem ds'_vol_eq (n : ℕ) (r : ℝ) : volume (coordSimplex n r) = volume (ds' n r) :=
  (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage (ds'_closed n r).measurableSet.nullMeasurableSet

theorem ds'_scale (n : ℕ) {r : ℝ} (hr : 0 < r) :
    volume (ds' n r) = ENNReal.ofReal (r^n) * volume (ds' n 1) := by
  rw [← ds'_vol_eq, ← ds'_vol_eq, coordSimplex_eq_dilate hr, ← simplex_eq_coordSimplex]
  change volume (r • simplex n) = _
  rw [Measure.addHaar_smul_of_nonneg volume hr.le]
  simp [E, finrank_euclideanSpace]

theorem ds'_succ (n : ℕ) :
    (volume (ds' (n+1) 1)).toReal = (volume (ds' n 1)).toReal / (n+1 : ℝ) := by
  let B : Set (ℝ × (Fin n → ℝ)) := {p | 0 ≤ p.1 ∧ (∀ i, 0 ≤ p.2 i) ∧
    ∑ i, p.2 i ≤ 1 - p.1}
  have hB : MeasurableSet B := by
    have he : B = {p : ℝ × (Fin n → ℝ) | 0 ≤ p.1} ∩
        ((⋂ i : Fin n, {p : ℝ × (Fin n → ℝ) | 0 ≤ p.2 i}) ∩
        {p : ℝ × (Fin n → ℝ) | ∑ i, p.2 i ≤ 1-p.1}) := by ext; simp [B]
    rw [he]
    apply MeasurableSet.inter (isClosed_le continuous_const continuous_fst).measurableSet
    apply MeasurableSet.inter (MeasurableSet.iInter fun i =>
      (isClosed_le continuous_const ((continuous_apply i).comp continuous_snd)).measurableSet)
    exact (isClosed_le (by fun_prop) (by fun_prop)).measurableSet
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
  have he : e ⁻¹' B = ds' (n+1) 1 := by
    ext x
    change (0 ≤ x 0 ∧ (∀ i : Fin n, 0 ≤ x ((0 : Fin (n+1)).succAbove i)) ∧
      ∑ i : Fin n, x ((0 : Fin (n+1)).succAbove i) ≤ 1-x 0) ↔
      (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1
    simp only [Fin.zero_succAbove, Fin.forall_fin_succ, Fin.sum_univ_succ]
    constructor
    · rintro ⟨h₀, hi, hs⟩
      exact ⟨⟨h₀, hi⟩, by linarith⟩
    · rintro ⟨⟨h₀, hi⟩, hs⟩
      exact ⟨h₀, hi, by linarith⟩
  have hv : volume (ds' (n+1) 1) = (volume.prod volume) B := by
    rw [← he]
    exact (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).measure_preimage
      hB.nullMeasurableSet
  rw [hv, Measure.prod_apply hB]
  let I := Icc (0 : ℝ) 1
  let f := fun s : ℝ => (1-s)^n
  have hne : ∀ᵐ s : ℝ ∂volume, s ≠ 1 := by
    rw [ae_iff]
    have hs : {s : ℝ | ¬ s ≠ 1} = {1} := by ext s; simp
    rw [hs]
    simp
  have hfib : (fun s : ℝ => volume ((Prod.mk s) ⁻¹' B)) =ᵐ[volume]
      I.indicator (fun s => ENNReal.ofReal (f s) * volume (ds' n 1)) := by
    filter_upwards [hne] with s hs
    by_cases h : s ∈ I
    · rw [indicator_of_mem h]
      have hset : (Prod.mk s) ⁻¹' B = ds' n (1-s) := by
        ext x
        change (0 ≤ s ∧ _) ↔ _
        simp [h.1, ds']
      rw [hset]
      exact ds'_scale n (sub_pos.mpr (lt_of_le_of_ne h.2 hs))
    · rw [indicator_of_notMem h]
      have hset : (Prod.mk s) ⁻¹' B = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro x hx
        change 0 ≤ s ∧ (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1-s at hx
        have hn := Finset.sum_nonneg (s := Finset.univ) (fun i _ => hx.2.1 i)
        exact h ⟨hx.1, by linarith [hx.2.2]⟩
      simp [hset]
  rw [lintegral_congr_ae hfib, lintegral_indicator measurableSet_Icc]
  have hcont : Continuous f := by dsimp [f]; fun_prop
  rw [lintegral_mul_const _ (by fun_prop : Measurable fun s => ENNReal.ofReal (f s))]
  have hint : IntegrableOn f I := hcont.continuousOn.integrableOn_compact isCompact_Icc
  have hnn : 0 ≤ᵐ[volume.restrict I] f := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with x hx
    exact pow_nonneg (sub_nonneg.mpr hx.2) _
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ENNReal.toReal_mul]
  have hi : ∫ s in I, f s = 1 / (n+1 : ℝ) := by
    change ∫ s in Icc (0 : ℝ) 1, (1-s)^n = _
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    rw [intervalIntegral.integral_comp_sub_left (fun s : ℝ => s^n) 1, integral_pow]
    simp
  rw [hi, ENNReal.toReal_ofReal (by positivity)]
  ring

theorem simplex_volume' (n : ℕ) : bodyVolume (simplex n) = 1 / (n.factorial : ℝ) := by
  rw [simplex_eq_coordSimplex, bodyVolume, ds'_vol_eq]
  induction n with
  | zero =>
    have he : ds' 0 1 = Set.univ.pi (fun _ : Fin 0 => (univ : Set ℝ)) := by
      ext x
      simp [ds']
    rw [he, volume_pi, Measure.pi_pi]
    simp
  | succ n ih =>
    rw [ds'_succ, ih, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, div_div]
    rw [mul_comm (n.factorial : ℝ) ((n : ℝ)+1)]

def box' (n : ℕ) (l h : ℝ) : Set (E n) := {x | ∀ i, x i ∈ Icc l h}

theorem box_compact' (n : ℕ) (l h : ℝ) : IsCompact (box' n l h) := by
  let B := Set.univ.pi (fun _ : Fin n => Icc l h)
  let e := (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm
  have hB : IsCompact B := isCompact_univ_pi fun _ => isCompact_Icc
  have he : e '' B = box' n l h := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩ i
      exact hy i (mem_univ i)
    · intro hx
      exact ⟨WithLp.ofLp x, fun i _ => hx i, rfl⟩
  rw [← he]
  exact hB.image e.toLinearMap.continuous_of_finiteDimensional

theorem box_volume' (n : ℕ) {l h : ℝ} (hlh : l ≤ h) :
    bodyVolume (box' n l h) = (h-l)^n := by
  let B := Set.univ.pi (fun _ : Fin n => Icc l h)
  have hc : IsCompact B := isCompact_univ_pi fun _ => isCompact_Icc
  have he : box' n l h = (WithLp.ofLp : E n → Fin n → ℝ) ⁻¹' B := by
    ext x
    exact ⟨fun hx i _ => hx i, fun hx i => hx i (mem_univ i)⟩
  rw [bodyVolume, he, (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage
    hc.measurableSet.nullMeasurableSet]
  dsimp only [B]
  rw [volume_pi, Measure.pi_pi]
  simp [Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hlh)]

theorem box_convex' (n : ℕ) (l h : ℝ) : Convex ℝ (box' n l h) := by
  intro x hx y hy a b ha hb hab i
  change l ≤ a*x i + b*y i ∧ a*x i + b*y i ≤ h
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_left (hx i).1 ha,
      mul_le_mul_of_nonneg_left (hy i).1 hb, congrArg (fun z : ℝ => z*l) hab]
  · nlinarith only [mul_le_mul_of_nonneg_left (hx i).2 ha,
      mul_le_mul_of_nonneg_left (hy i).2 hb, congrArg (fun z : ℝ => z*h) hab]

noncomputable def sweep' {d : ℕ} (K : Set (E d)) (v : E d) (t : ℝ) : Set (E d) :=
  K + ((fun s : ℝ => s • v) '' Icc 0 t)

theorem sweep_compact' {d : ℕ} {K : Set (E d)} (hK : IsCompact K) (v : E d) (t : ℝ) :
    IsCompact (sweep' K v t) :=
  hK.add (isCompact_Icc.image (show Continuous (fun s : ℝ => s • v) by fun_prop))

theorem body_mono' {d : ℕ} {S T : Set (E d)} (hT : IsCompact T) (h : S ⊆ T) :
    bodyVolume S ≤ bodyVolume T :=
  ENNReal.toReal_mono hT.measure_lt_top.ne (measure_mono h)

theorem body_dilate' {n : ℕ} (S : Set (E n)) {c : ℝ} (hc : 0 ≤ c) :
    bodyVolume (c • S) = c^n * bodyVolume S := by
  rw [bodyVolume, Measure.addHaar_smul_of_nonneg volume hc, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hc _)]
  simp [E, bodyVolume]

theorem sweep_linear' {d : ℕ} (K : Set (E d)) (hK : IsCompact K) (hc : Convex ℝ K)
    (v : E d) (hv : v ≠ 0) :
    ∃ p : ℝ, ∀ t : ℝ, 0 ≤ t → bodyVolume (sweep' K v t) = bodyVolume K + t*p := by
  have hn := norm_pos_iff.mpr hv
  let u := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, hn.ne']
  have he : ‖v‖ • u = v := by simp [u, smul_smul, hn.ne']
  refine ⟨‖v‖ * projectionVolume K u, fun t ht => ?_⟩
  have hseg : (fun r : ℝ => r • v) '' Icc 0 t =
      (fun r : ℝ => r • u) '' Icc 0 (t*‖v‖) := by
    ext z
    constructor
    · rintro ⟨s,hs,rfl⟩
      refine ⟨s*‖v‖, ⟨mul_nonneg hs.1 hn.le, mul_le_mul_of_nonneg_right hs.2 hn.le⟩, ?_⟩
      change (s * ‖v‖) • u = s • v
      rw [mul_smul, he]
    · rintro ⟨s,hs,rfl⟩
      refine ⟨s/‖v‖, ⟨div_nonneg hs.1 hn.le, (div_le_iff₀ hn).mpr hs.2⟩, ?_⟩
      calc
        (s/‖v‖) • v = (s/‖v‖) • (‖v‖ • u) := congrArg ((s/‖v‖) • ·) he.symm
        _ = s • u := by rw [smul_smul, div_mul_cancel₀ _ hn.ne']
  rw [sweep', hseg, bodyVolume_segment_extrusion _ hK hc u hu (mul_nonneg ht hn.le)]
  ring

theorem sweep_loss' {d : ℕ} (K : Set (E d)) (hK : IsCompact K)
    (v : E d) {t : ℝ} (ht : 0 ≤ t) :
    bodyVolume K - bodyVolume (K ∩ ((fun y : E d => t • v + y) '' K)) ≤
      bodyVolume (sweep' K v t) - bodyVolume K := by
  let T := (fun y : E d => t • v + y) '' K
  have hT : IsCompact T := hK.image (continuous_const.add continuous_id)
  have hsub : K ∪ T ⊆ sweep' K v t := by
    rintro x (hx | ⟨z,hz,rfl⟩)
    · exact ⟨x,hx,0,⟨0,⟨le_rfl,ht⟩,zero_smul _ _⟩,add_zero _⟩
    · exact ⟨z,hz,t • v,⟨t,⟨ht,le_rfl⟩,rfl⟩,add_comm _ _⟩
  have h := body_mono' (sweep_compact' hK v t) hsub
  have he : volume (K ∪ T) + volume (K ∩ T) = volume K + volume T :=
    measure_union_add_inter K hT.measurableSet
  have he' := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_add (hK.union hT).measure_lt_top.ne
    (hK.inter_right hT.isClosed).measure_lt_top.ne,
    ENNReal.toReal_add hK.measure_lt_top.ne hT.measure_lt_top.ne] at he'
  change bodyVolume (K ∪ T) + bodyVolume (K ∩ T) = bodyVolume K + bodyVolume T at he'
  change bodyVolume K - bodyVolume (K ∩ T) ≤ _
  linarith only [he', h, show bodyVolume T = bodyVolume K from bodyVolume_translate _ _]

noncomputable def down' (n : ℕ) : E n := WithLp.toLp 2 fun _ => (-1 : ℝ)

noncomputable def q' (n : ℕ) := sweep' (box' n 0 1) (down' n) 1

theorem q_compact' (n : ℕ) : IsCompact (q' n) :=
  sweep_compact' (box_compact' n 0 1) (down' n) 1

theorem q_volume' {n : ℕ} (hn : 0 < n) : bodyVolume (q' n) = n+1 := by
  let C := box' n 0 1
  let v := down' n
  have hv : v ≠ 0 := by
    intro he
    have hh := congrArg (fun z : E n => z ⟨0, hn⟩) he
    change (-1 : ℝ) = 0 at hh
    norm_num at hh
  have hC : IsCompact C := box_compact' _ _ _
  have hV : bodyVolume C = 1 := by simpa [C] using box_volume' n (zero_le_one : (0:ℝ) ≤ 1)
  obtain ⟨p,hp⟩ := sweep_linear' C hC (box_convex' _ _ _) v hv
  have hup : p ≤ (n : ℝ)*1*1 := by
    apply upper_slope'
    intro t ht
    have hsub : sweep' C v t ⊆ box' n (-t) 1 := by
      rintro x ⟨z,hz,_,⟨s,hs,rfl⟩,rfl⟩ i
      change -t ≤ z i + s*(-1) ∧ z i + s*(-1) ≤ 1
      constructor <;> linarith [(hz i).1, (hz i).2, hs.1, hs.2]
    have h := body_mono' (box_compact' _ _ _) hsub
    rw [hp t ht.le, hV, box_volume' _ (by linarith : -t ≤ 1)] at h
    simpa using h
  have hlo : (n : ℝ)*1*(1+0) ≤ p := by
    apply lower_slope'
    have h1 : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 :=
      (show ∀ᶠ t : ℝ in 𝓝 0, t < 1 from gt_mem_nhds zero_lt_one).filter_mono
        nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, h1] with t ht ht1
    change 0 < t at ht
    have hi : C ∩ ((fun y : E n => t • v + y) '' C) ⊆ box' n 0 (1-t) := by
      rintro x ⟨hx,y,hy,rfl⟩ i
      refine ⟨(hx i).1, ?_⟩
      change t * (-1) + y i ≤ 1-t
      linarith [(hy i).2]
    have h := body_mono' (box_compact' _ _ _) hi
    rw [box_volume' _ (sub_nonneg.mpr ht1.le), sub_zero] at h
    have hl := sweep_loss' C hC v ht.le
    rw [hp t ht.le, hV] at hl
    simp only [mul_one, one_mul, mul_zero, sub_zero, one_pow]
    linarith only [h,hl]
  change bodyVolume (sweep' C v 1) = _
  rw [hp 1 zero_le_one, hV]
  linarith only [hlo,hup]

theorem simplex_sweep_sub' {m : ℕ} (u : E m) {t : ℝ} (ht : 0 ≤ t) :
    sweep' (simplex m) u t ⊆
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

theorem simplex_projection_upper' {n : ℕ} (u : E n) (hu : ‖u‖ = 1) :
    projectionVolume (simplex n) u ≤ (n : ℝ)*bodyVolume (simplex n)*gamma u := by
  apply upper_slope'
  intro t ht
  have hr : 0 < 1+t*gamma u := by linarith [mul_nonneg ht.le (gamma_nonneg' u)]
  have hc : IsCompact (coordSimplex n (1+t*gamma u)) := by
    rw [coordSimplex_eq_dilate hr]
    exact (simplex_compact' n).image (show Continuous (fun x : E n => (1+t*gamma u) • x) by fun_prop)
  calc
    _ = bodyVolume (sweep' (simplex n) u t) :=
      (bodyVolume_segment_extrusion _ (simplex_compact' n) (simplex_convex' n) u hu ht.le).symm
    _ ≤ bodyVolume ((fun y : E n => -(t • posPart (-u)) + y) '' coordSimplex n (1+t*gamma u)) :=
      body_mono' (hc.image (show Continuous (fun y : E n => -(t • posPart (-u)) + y) by fun_prop))
        (simplex_sweep_sub' u ht.le)
    _ = _ := by
      rw [bodyVolume_translate, coordSimplex_eq_dilate hr]
      exact body_dilate' _ hr.le

noncomputable def atom' {n : ℕ} : Option (Fin n) → E n
  | none => 0
  | some i => EuclideanSpace.single i 1

theorem gamma_atom_sub' {n : ℕ} (i j : Option (Fin n)) :
    gamma (atom' i - atom' j) ≤ 1 := by
  have hn (a : Option (Fin n)) (k : Fin n) : 0 ≤ atom' a k := by
    cases a with
    | none => exact le_rfl
    | some a =>
      simp only [atom', EuclideanSpace.single_apply]
      split <;> norm_num
  have hs (a : Option (Fin n)) : (∑ k, atom' a k) ≤ 1 := by
    cases a with
    | none => simp [atom']
    | some a => simp [atom']
  change max (∑ k, max (atom' i k - atom' j k) 0)
    (∑ k, max (-(atom' i k - atom' j k)) 0) ≤ 1
  apply max_le
  · exact (Finset.sum_le_sum (fun k _ =>
      max_le (sub_le_self _ (hn j k)) (hn i k))).trans (hs i)
  · apply le_trans _ (hs j)
    apply Finset.sum_le_sum
    intro k _
    exact max_le (by linarith only [hn i k]) (hn j k)

theorem mem_q_of_inner' {n : ℕ} (y : E n) (hy : ∀ v : E n, ⟪v,y⟫ ≤ gamma v) :
    y ∈ q' n := by
  let F : Option (Fin n) → ℝ := fun i => ⟪atom' i,y⟫
  have h₀ : F none = 0 := by simp [F, atom']
  have hsome (i : Fin n) : F (some i) = y i := by
    simp [F, atom', EuclideanSpace.inner_single_left]
  have hpair (i j : Option (Fin n)) : F i - F j ≤ 1 := calc
    _ = ⟪atom' i - atom' j,y⟫ := by rw [inner_sub_left]
    _ ≤ _ := hy _
    _ ≤ 1 := gamma_atom_sub' i j
  obtain ⟨a,ha⟩ := (Set.finite_range F).isCompact.exists_isLeast
    (show (range F).Nonempty from ⟨F none, none, rfl⟩)
  obtain ⟨j,rfl⟩ := ha.1
  have hmin (i : Option (Fin n)) : F j ≤ F i := ha.2 ⟨i,rfl⟩
  let s := -(F j)
  have hs : s ∈ Icc 0 1 := by
    constructor <;> dsimp only [s] <;> linarith only [hmin none,hpair none j,h₀]
  refine ⟨y - s • down' n, ?_, s • down' n, ⟨s,hs,rfl⟩, sub_add_cancel _ _⟩
  intro i
  change 0 ≤ y i - s*(-1) ∧ y i - s*(-1) ≤ 1
  dsimp only [s]
  constructor <;> linarith only [hmin (some i), hpair (some i) j, hsome i]

theorem proj_sub_scaled_q' {n : ℕ} (K : Set (E n)) {c : ℝ} (hc : 0 < c)
    (hp : ∀ u : E n, ‖u‖ = 1 → projectionVolume K u ≤ c * gamma u) :
    projectionBody K ⊆ c • q' n := by
  intro x hx
  have h (v : E n) : ⟪v,x⟫ ≤ c * gamma v := by
    by_cases hz : v = 0
    · subst v
      simp [gamma]
    have hn := norm_pos_iff.mpr hz
    let u := ‖v‖⁻¹ • v
    have hu : ‖u‖ = 1 := by simp [u, norm_smul, hn.ne']
    have hv : ‖v‖ • u = v := by simp [u, smul_smul, hn.ne']
    calc
      ⟪v,x⟫ = ‖v‖ * ⟪u,x⟫ := by rw [← real_inner_smul_left, hv]
      _ ≤ ‖v‖ * (c * gamma u) :=
        mul_le_mul_of_nonneg_left ((hx u hu).trans (hp u hu)) hn.le
      _ = c * gamma v := by rw [← hv, gamma_smul' u hn.le, hv]; ring
  refine ⟨c⁻¹ • x, mem_q_of_inner' _ (fun v => ?_), by simp [smul_smul, hc.ne']⟩
  rw [real_inner_smul_right]
  have hh := mul_le_mul_of_nonneg_left (h v) (inv_nonneg.mpr hc.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at hh

theorem projection_finite' {n : ℕ} (K : Set (E n)) : volume (projectionBody K) ≠ ⊤ := by
  let b (i : Fin n) (s : ℝ) := projectionVolume K (EuclideanSpace.single i s)
  let B := Set.univ.pi (fun i : Fin n => Icc (-(b i (-1))) (b i 1))
  have hB : IsCompact B := isCompact_univ_pi fun _ => isCompact_Icc
  have hv : volume ((WithLp.ofLp : E n → Fin n → ℝ) ⁻¹' B) = volume B :=
    (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage hB.measurableSet.nullMeasurableSet
  have hsub : projectionBody K ⊆ (WithLp.ofLp : E n → Fin n → ℝ) ⁻¹' B := by
    intro x hx i _
    have h₁ := hx (EuclideanSpace.single i 1) (by simp)
    have h₂ := hx (EuclideanSpace.single i (-1)) (by simp)
    simp only [EuclideanSpace.inner_single_left, starRingEnd_apply, star_trivial, one_mul,
      neg_one_mul] at h₁ h₂
    exact ⟨by change -projectionVolume K _ ≤ x i; linarith only [h₂],h₁⟩
  exact (lt_of_le_of_lt (measure_mono hsub) (hv.trans_lt hB.measure_lt_top)).ne

theorem simplex_projvol_bound' {n : ℕ} (hn : 0 < n) :
    bodyVolume (projectionBody (simplex n)) ≤
      ((n : ℝ) * bodyVolume (simplex n))^n * ((n : ℝ)+1) := by
  let c := (n : ℝ) * bodyVolume (simplex n)
  have hc : 0 < c := by
    dsimp only [c]
    rw [simplex_volume']
    positivity
  have hsub : projectionBody (simplex n) ⊆ c • q' n :=
    proj_sub_scaled_q' _ hc simplex_projection_upper'
  have hcompact : IsCompact (c • q' n) :=
    (q_compact' n).image (show Continuous (fun x : E n => c • x) by fun_prop)
  have h := body_mono' hcompact hsub
  rw [body_dilate' _ hc.le, q_volume' hn] at h
  exact h

noncomputable def pairFrame' (m : ℕ) : E (m+m) ≃ₗᵢ[ℝ] WithLp 2 (E m × E m) := by
  have he : Module.finrank ℝ (WithLp 2 (E m × E m)) = m+m := by
    rw [(WithLp.linearEquiv 2 ℝ (E m × E m)).finrank_eq]
    simp [Module.finrank_prod, E, finrank_euclideanSpace]
  rw [← he]
  exact (stdOrthonormalBasis ℝ (WithLp 2 (E m × E m))).repr.symm

noncomputable def split' (m : ℕ) : E (m+m) ≃ₗ[ℝ] E m × E m :=
  (pairFrame' m).toLinearEquiv.trans (WithLp.linearEquiv 2 ℝ _)

theorem split_inner' {m : ℕ} (x y : E (m+m)) :
    ⟪x,y⟫ = ⟪(split' m x).1,(split' m y).1⟫ + ⟪(split' m x).2,(split' m y).2⟫ := by
  rw [← (pairFrame' m).inner_map_map x y, WithLp.prod_inner_apply]
  rfl

theorem split_vol' {m : ℕ} (S : Set (E m × E m)) (h : IsCompact S) :
    bodyVolume (split' m ⁻¹' S) = (volume S).toReal := by
  have hp : MeasurePreserving (⇑(split' m)) volume volume :=
    (WithLp.volume_preserving_ofLp _ _).comp (pairFrame' m).measurePreserving
  exact congrArg ENNReal.toReal (hp.measure_preimage h.measurableSet.nullMeasurableSet)

noncomputable def block' (m : ℕ) : Set (E (m+m)) := split' m ⁻¹' (simplex m ×ˢ simplex m)

theorem block_body' (m : ℕ) : IsConvexBody (block' m) := by
  let e := split' m
  let S := simplex m
  have hS : IsCompact S := simplex_compact' _
  have hC : Convex ℝ S := convex_convexHull _ _
  have he : Continuous (⇑e) := e.toLinearMap.continuous_of_finiteDimensional
  change IsCompact (e ⁻¹' (S ×ˢ S)) ∧ Convex ℝ (e ⁻¹' (S ×ˢ S)) ∧ _
  refine ⟨?_, ?_, ?_⟩
  · have eq : e ⁻¹' (S ×ˢ S) = e.symm '' (S ×ˢ S) := by
      ext x
      exact ⟨fun h => ⟨e x,h,e.symm_apply_apply x⟩, by
        rintro ⟨y,hy,rfl⟩
        simpa using hy⟩
    rw [eq]
    exact (hS.prod hS).image e.symm.toLinearMap.continuous_of_finiteDimensional
  · intro x hx y hy a b ha hb hab
    change e (a • x + b • y) ∈ S ×ˢ S
    rw [map_add, map_smul, map_smul]
    exact (hC.prod hC) hx hy ha hb hab
  · obtain ⟨x,hx⟩ := simplex_int' m
    let U := e ⁻¹' (interior S ×ˢ interior S)
    have ho : IsOpen U := (isOpen_interior.prod isOpen_interior).preimage he
    have hs : U ⊆ block' m := fun z hz => ⟨interior_subset hz.1, interior_subset hz.2⟩
    refine ⟨e.symm (x,x), interior_mono hs ?_⟩
    rw [ho.interior_eq]
    change e (e.symm (x,x)) ∈ interior S ×ˢ interior S
    rw [e.apply_symm_apply]
    exact ⟨hx,hx⟩

theorem split_square_volume' {m : ℕ} (S : Set (E m)) (hS : IsCompact S) :
    bodyVolume (split' m ⁻¹' (S ×ˢ S)) = bodyVolume S ^ 2 := by
  rw [split_vol' _ (hS.prod hS)]
  change ((volume.prod volume) _).toReal = _
  rw [Measure.prod_prod, ENNReal.toReal_mul, pow_two]
  rfl

theorem block_volume' (m : ℕ) : bodyVolume (block' m) = bodyVolume (simplex m)^2 :=
  split_square_volume' _ (simplex_compact' m)

theorem block_overlap' {m : ℕ} (u : E (m+m)) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
    bodyVolume (block' m ∩ ((fun y : E (m+m) => t • u + y) '' block' m)) =
      bodyVolume (block' m) * (1-t*gamma (split' m u).1)^m *
        (1-t*gamma (split' m u).2)^m := by
  let e := split' m
  let B := simplex m ×ˢ simplex m
  have hc : IsCompact B := (simplex_compact' m).prod (simplex_compact' m)
  have small (a : ℝ) : ∀ᶠ t : ℝ in 𝓝[>] 0, t*a < 1 := by
    apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
    exact (isOpen_lt (show Continuous (fun t : ℝ => t*a) by fun_prop)
      continuous_const).mem_nhds (show (0:ℝ)*a < 1 by simp)
  filter_upwards [self_mem_nhdsWithin, small (gamma (e u).1), small (gamma (e u).2)]
    with t ht h₁ h₂
  change 0 < t at ht
  let v := t • (e u).1
  let w := t • (e u).2
  have hev : e (t • u) = (v,w) := by rw [map_smul]; rfl
  have heq : block' m ∩ ((fun y : E (m+m) => t • u + y) '' block' m) =
      e ⁻¹' (B ∩ ((fun y => (v,w) + y) '' B)) := by
    ext x
    constructor
    · rintro ⟨hx,z,hz,rfl⟩
      exact ⟨hx, e z, hz, by rw [map_add, hev]⟩
    · rintro ⟨hx,z,hz,he⟩
      refine ⟨hx,e.symm z,?_,e.injective ?_⟩
      · change e (e.symm z) ∈ B
        simpa using hz
      · rw [map_add, hev, e.apply_symm_apply]
        exact he
  rw [heq, split_vol' _ (hc.inter_right (hc.image
    (show Continuous (fun y : E m × E m => (v,w)+y) by fun_prop)).isClosed)]
  have hv : gamma v = t * gamma (e u).1 := gamma_smul' _ ht.le
  have hw : gamma w = t * gamma (e u).2 := gamma_smul' _ ht.le
  rw [simplex_prod_overlap_volume v w (hv.trans_lt h₁) (hw.trans_lt h₂), hv, hw, block_volume']

theorem block_projection_lower' {m : ℕ} (u : E (m+m)) (hu : ‖u‖ = 1) :
    (m : ℝ) * bodyVolume (block' m) * (gamma (split' m u).1 + gamma (split' m u).2)
      ≤ projectionVolume (block' m) u := by
  apply lower_slope'
  filter_upwards [self_mem_nhdsWithin, block_overlap' u] with t ht he
  change 0 < t at ht
  obtain ⟨hK,hconv,_⟩ := block_body' m
  have h := sweep_loss' (block' m) hK u ht.le
  rw [he, sweep', bodyVolume_segment_extrusion _ hK hconv u hu ht.le] at h
  linarith only [h]

theorem q_support' {n : ℕ} (v : E n) {y : E n} (hy : y ∈ q' n) : ⟪v,y⟫ ≤ gamma v := by
  rcases hy with ⟨z,hz,_,⟨s,hs,rfl⟩,rfl⟩
  have hp (i : Fin n) : (z i + s*(-1)) * v i ≤
      (1-s)*max (v i) 0 + s*max (-(v i)) 0 := by
    rcases le_total (v i) 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
      nlinarith only [mul_nonpos_of_nonneg_of_nonpos (hz i).1 h]
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
      nlinarith only [mul_le_mul_of_nonneg_right (hz i).2 h]
  change ∑ i, (z i + s*(-1)) * v i ≤ gamma v
  apply (Finset.sum_le_sum (fun i _ => hp i)).trans
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have ha : (∑ i, max (v i) 0) ≤ gamma v := le_max_left _ _
  have hb : (∑ i, max (-(v i)) 0) ≤ gamma v := le_max_right _ _
  nlinarith only [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hs.2),
    mul_le_mul_of_nonneg_left hb hs.1]

theorem block_projvol_bound' {m : ℕ} (hm : 0 < m) :
    ((m : ℝ) * bodyVolume (block' m))^(m+m) * ((m : ℝ)+1)^2 ≤
      bodyVolume (projectionBody (block' m)) := by
  let c := (m : ℝ) * bodyVolume (block' m)
  let Q := split' m ⁻¹' (q' m ×ˢ q' m)
  have hc : 0 ≤ c := mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
  have hsub : c • Q ⊆ projectionBody (block' m) := by
    rintro x ⟨y,hy,rfl⟩ u hu
    change (split' m y).1 ∈ q' m ∧ (split' m y).2 ∈ q' m at hy
    rw [real_inner_smul_right, split_inner' u y]
    exact (mul_le_mul_of_nonneg_left (add_le_add
      (q_support' (split' m u).1 hy.1) (q_support' (split' m u).2 hy.2)) hc).trans
        (block_projection_lower' u hu)
  have h : bodyVolume (c • Q) ≤ bodyVolume (projectionBody (block' m)) :=
    ENNReal.toReal_mono (projection_finite' _) (measure_mono hsub)
  rw [body_dilate' _ hc, show bodyVolume Q = bodyVolume (q' m)^2 from
    split_square_volume' _ (q_compact' m), q_volume' hm] at h
  exact h

set_option maxHeartbeats 1500000 in
theorem answer_notP : ¬ P := by
  intro h
  have hcmp := h 20 (by decide) (block' 10) (block_body' 10)
  have hlo := block_projvol_bound' (m := 10) (by decide)
  have hup := simplex_projvol_bound' (n := 20) (by decide)
  change bodyVolume (projectionBody (block' 10)) / bodyVolume (block' 10)^19 ≤
    bodyVolume (projectionBody (simplex 20)) / bodyVolume (simplex 20)^19 at hcmp
  simp only [block_volume', simplex_volume'] at hcmp hlo hup
  norm_num [Nat.factorial] at hcmp hlo hup
  linarith only [hcmp,hlo,hup]


theorem check_answer_notP : ¬ P := answer_notP
#print axioms check_answer_notP

end Problem
