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


open scoped Pointwise InnerProductSpace
noncomputable section

def edgeTet (b : AffineBasis (Fin 4) ℝ Space) : Set Space :=
  convexHull ℝ (range b)

def edgeCore (b : AffineBasis (Fin 4) ℝ Space) : Set Space :=
  {x ∈ edgeTet b | ∀ i, b.coord i x ≤ 1 / 2}

theorem edge_coord_step (f : Space →ᵃ[ℝ] ℝ) (x v w : Space) (t : ℝ) :
    f (t • (v - w) + x) = t * (f v - f w) + f x := by
  have h := f.linearMap_vsub v w
  change f.linear (v - w) = f v - f w at h
  change f ((t • (v - w)) +ᵥ x) = _
  rw [AffineMap.map_vadd, map_smul, h]
  rfl

theorem edgeTet_subset_core_union (b : AffineBasis (Fin 4) ℝ Space) :
    edgeTet b ⊆ edgeCore b ∪ ⋃ i, (fun x : Space => (2 : ℝ) • x - b i) ⁻¹' edgeTet b := by
  classical
  intro x hx
  by_cases hc : ∀ i, b.coord i x ≤ 1 / 2
  · exact Or.inl ⟨hx, hc⟩
  · push Not at hc
    obtain ⟨i, hi⟩ := hc
    refine Or.inr (mem_iUnion.mpr ⟨i, ?_⟩)
    have hn : ∀ k, 0 ≤ b.coord k x := by
      simpa [edgeTet, b.convexHull_eq_nonneg_coord] using hx
    change (2 : ℝ) • x - b i ∈ convexHull ℝ (range b)
    rw [b.convexHull_eq_nonneg_coord]
    change ∀ j, 0 ≤ b.coord j ((2 : ℝ) • x - b i)
    intro j
    have H : (2 : ℝ) • x - b i = (1 : ℝ) • (x - b i) + x := by
      rw [two_smul, one_smul]
      abel
    rw [H, edge_coord_step, AffineBasis.coord_apply]
    split_ifs with h
    · subst j
      linarith
    · linarith [hn j]

theorem edgeTet_corner_volume (b : AffineBasis (Fin 4) ℝ Space) (i : Fin 4) :
    volume ((fun x : Space => (2 : ℝ) • x - b i) ⁻¹' edgeTet b) =
      ENNReal.ofReal (1 / 8) * volume (edgeTet b) := by
  change volume ((fun x : Space => (2 : ℝ) • x) ⁻¹'
    ((fun y : Space => y + -b i) ⁻¹' edgeTet b)) = _
  rw [Measure.addHaar_preimage_smul volume (by norm_num : (2 : ℝ) ≠ 0),
    measure_preimage_add_right]
  congr 2
  norm_num [Space]

theorem edgeTet_core_mass (b : AffineBasis (Fin 4) ℝ Space) :
    (volume (edgeTet b)).toReal / 2 ≤ (volume (edgeCore b)).toReal := by
  classical
  have ht : IsCompact (edgeTet b) :=
    Set.Finite.isCompact_convexHull ℝ (Set.finite_range b)
  have hT := ht.measure_lt_top (μ := volume)
  have hc : volume (edgeCore b) ≠ ⊤ :=
    ne_top_of_le_ne_top hT.ne (measure_mono (fun _ hx => hx.1))
  let C := fun i : Fin 4 => (fun x : Space => (2 : ℝ) • x - b i) ⁻¹' edgeTet b
  have h : volume (edgeTet b) ≤ volume (edgeCore b) + ∑ i, volume (C i) :=
    (measure_mono (edgeTet_subset_core_union b)).trans
      ((measure_union_le _ _).trans (add_le_add le_rfl (measure_iUnion_fintype_le volume C)))
  simp only [C, edgeTet_corner_volume, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at h
  have hfour : 4 * (ENNReal.ofReal (1 / 8) * volume (edgeTet b)) ≠ ⊤ := by finiteness
  have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hc, hfour⟩) h
  rw [ENNReal.toReal_add hc hfour] at hr
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_ofReal] at hr
  linarith

theorem edgeTet_line_mass (b : AffineBasis (Fin 4) ℝ Space) (i j : Fin 4)
    (hij : i ≠ j) (x u : Space) (d : ℝ) (hd : 0 < d) (hu : d • u = b i - b j) :
    volume ((fun t : ℝ => t • u + x) ⁻¹' edgeTet b) +
      volume ((fun t : ℝ => t • u + x) ⁻¹' edgeCore b) ≤ ENNReal.ofReal d := by
  classical
  let F := (fun t : ℝ => t • u + x) ⁻¹' edgeTet b
  let G := (fun t : ℝ => t • u + x) ⁻¹' edgeCore b
  change volume F + volume G ≤ _
  have hsub : G ⊆ F := fun _ ht => ht.1
  by_cases he : F.Nonempty
  swap
  · have hf : F = ∅ := Set.not_nonempty_iff_eq_empty.mp he
    have hg : G = ∅ := Set.eq_empty_of_subset_empty (hf ▸ hsub)
    simp [hf, hg]
  have hstep (t : ℝ) (k : Fin 4) :
      b.coord k (t • u + x) =
        (t / d) * (b.coord k (b i) - b.coord k (b j)) + b.coord k x := by
    have h : (t / d) • (b i - b j) = t • u := by
      rw [← hu, smul_smul, div_mul_cancel₀ _ hd.ne']
    rw [← h, edge_coord_step]
  have hi (t : ℝ) : b.coord i (t • u + x) = t / d + b.coord i x := by
    simp [hstep, hij]
  have hj (t : ℝ) : b.coord j (t • u + x) = -(t / d) + b.coord j x := by
    simp [hstep, hij.symm]
  have hn {t : ℝ} (ht : t ∈ F) : ∀ k, 0 ≤ b.coord k (t • u + x) := by
    simpa [F, edgeTet, b.convexHull_eq_nonneg_coord] using ht
  obtain ⟨t₀, ht₀⟩ := he
  let z := t₀ • u + x
  have hsum : b.coord i z + b.coord j z ≤ 1 := calc
    _ = ∑ k ∈ ({i,j} : Finset (Fin 4)), b.coord k z := by simp [hij]
    _ ≤ ∑ k, b.coord k z :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => hn ht₀ k)
    _ = 1 := b.sum_coord_apply_eq_one z
  change b.coord i (t₀ • u + x) + b.coord j (t₀ • u + x) ≤ 1 at hsum
  rw [hi, hj] at hsum
  have hnon := add_nonneg (hn ht₀ i) (hn ht₀ j)
  rw [hi, hj] at hnon
  have hs₀ : 0 ≤ b.coord i x + b.coord j x := by linarith
  have hs₁ : b.coord i x + b.coord j x ≤ 1 := by linarith
  have hF : F ⊆ Icc (-(b.coord i x) * d) (b.coord j x * d) := by
    intro t ht
    have h₁ := hn ht i
    have h₂ := hn ht j
    rw [hi] at h₁
    rw [hj] at h₂
    exact ⟨(le_div_iff₀ hd).mp (by linarith), (div_le_iff₀ hd).mp (by linarith)⟩
  have hG : G ⊆ Icc ((b.coord j x - 1/2) * d) ((1/2 - b.coord i x) * d) := by
    intro t ht
    have h₁ := ht.2 i
    have h₂ := ht.2 j
    rw [hi] at h₁
    rw [hj] at h₂
    exact ⟨(le_div_iff₀ hd).mp (by linarith), (div_le_iff₀ hd).mp (by linarith)⟩
  refine (add_le_add (measure_mono hF) (measure_mono hG)).trans_eq ?_
  simp only [Real.volume_Icc]
  rw [← ENNReal.ofReal_add]
  · congr 1
    ring
  · nlinarith [mul_nonneg hs₀ hd.le]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hs₁) hd.le]

def edgeAxisIso (c : Cylinder) : ℝ ≃ₗᵢ[ℝ] ↥(ℝ ∙ c.axis) := by
  let f : ℝ →ₗᵢ[ℝ] ↥(ℝ ∙ c.axis) :=
    { toFun := fun t => ⟨t • c.axis, Submodule.mem_span_singleton.mpr ⟨t, rfl⟩⟩
      map_add' := fun a b => Subtype.ext (add_smul a b c.axis)
      map_smul' := fun a b => Subtype.ext (mul_smul a b c.axis)
      norm_map' := fun t => by
        change ‖t • c.axis‖ = ‖t‖
        rw [norm_smul, c.unit_axis, mul_one] }
  apply LinearIsometryEquiv.ofSurjective f
  rintro ⟨x, hx⟩
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hx
  exact ⟨t, Subtype.ext ht⟩

abbrev edgePlane (c : Cylinder) := (ℝ ∙ c.axis)ᗮ

theorem edge_slice_preserving (c : Cylinder) :
    MeasurePreserving (fun q : ↥(edgePlane c) × ℝ => q.2 • c.axis + (q.1 : Space))
      (volume.prod volume) volume := by
  let A := ℝ ∙ c.axis
  let g := A.orthogonalDecomposition.symm ∘ WithLp.toLp 2 ∘
    Prod.map (edgeAxisIso c) (id : Aᗮ → Aᗮ) ∘ Prod.swap
  have he : (fun q : ↥(edgePlane c) × ℝ => q.2 • c.axis + (q.1 : Space)) = g := by
    funext q
    change _ = A.orthogonalDecomposition.symm _
    rw [Submodule.orthogonalDecomposition_symm_apply]
    rfl
  rw [he]
  exact A.orthogonalDecomposition.symm.measurePreserving.comp
    ((WithLp.volume_preserving_toLp A Aᗮ).comp
      (((edgeAxisIso c).measurePreserving.prod (MeasurePreserving.id _)).comp
        Measure.measurePreserving_swap))

theorem edge_base_volume (c : Cylinder) :
    volume (((↑) : edgePlane c → Space) ⁻¹' c.base) =
        Measure.euclideanHausdorffMeasure 2 c.base := by
  have hdim := (ℝ ∙ c.axis).finrank_add_finrank_orthogonal
  have hne : c.axis ≠ 0 := by
    intro he
    simpa [he] using c.unit_axis
  rw [finrank_span_singleton hne, finrank_euclideanSpace] at hdim
  have h₂ : Module.finrank ℝ ↥(edgePlane c) = 2 := by
    change Module.finrank ℝ ↥((ℝ ∙ c.axis)ᗮ) = 2
    simp only [Fintype.card_fin] at hdim
    omega
  let s := ((↑) : edgePlane c → Space) ⁻¹' c.base
  have himg : ((↑) : edgePlane c → Space) '' s = c.base := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (c.perpendicular x hx)⟩,
        hx, rfl⟩
  have he : Isometry ((↑) : edgePlane c → Space) := fun _ _ => rfl
  change volume s = _
  rw [← InnerProductSpace.euclideanHausdorffMeasure_eq_volume, h₂, ← himg]
  simp only [Measure.euclideanHausdorffMeasure, Measure.smul_apply]
  apply congrArg
  exact (he.hausdorffMeasure_image (d := ((2 : ℕ) : ℝ)) (Or.inl (by norm_num)) s).symm

theorem edge_projection_translate (c : Cylinder) (x : Space)
    (hx : inner ℝ c.axis x = 0) (t : ℝ) :
    projection c.axis (t • c.axis + x) = x := by
  simp [projection, inner_add_right, inner_smul_right, hx, c.unit_axis]

theorem edge_carrier_eq (c : Cylinder) :
    c.carrier = projection c.axis ⁻¹' c.base := by
  ext x
  constructor
  · rintro ⟨b, hb, r, rfl⟩
    change projection c.axis (b + r • c.axis) ∈ c.base
    rwa [add_comm, edge_projection_translate c b (c.perpendicular b hb)]
  · intro hx
    refine ⟨projection c.axis x, hx, inner ℝ c.axis x, ?_⟩
    simp [projection]

theorem edge_carrier_measurable (c : Cylinder) : MeasurableSet c.carrier := by
  rw [edge_carrier_eq]
  apply c.measurable.preimage
  unfold projection
  fun_prop

theorem edge_slice_volume (c : Cylinder) {S : Set Space} (hS : MeasurableSet S) :
    volume (S ∩ c.carrier) =
      ∫⁻ y : edgePlane c in ((↑) : edgePlane c → Space) ⁻¹' c.base,
        volume ((fun t : ℝ => t • c.axis + (y : Space)) ⁻¹' S) := by
  let f := fun q : ↥(edgePlane c) × ℝ => q.2 • c.axis + (q.1 : Space)
  have hm : MeasurePreserving f (volume.prod volume) volume := edge_slice_preserving c
  have H := hS.inter (edge_carrier_measurable c)
  rw [← hm.measure_preimage H.nullMeasurableSet, Measure.prod_apply (H.preimage hm.measurable),
    ← lintegral_indicator (c.measurable.preimage measurable_subtype_coe)]
  apply lintegral_congr
  intro y
  have hy₀ : inner ℝ c.axis (y : Space) = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.property
  by_cases hy : (y : Space) ∈ c.base
  · rw [Set.indicator_of_mem (show y ∈ ((↑) : edgePlane c → Space) ⁻¹' c.base from hy)]
    congr 1
    ext t
    change (_ ∈ S ∧ t • c.axis + (y : Space) ∈ c.carrier) ↔ _
    simp [edge_carrier_eq, edge_projection_translate c _ hy₀, hy, f]
  · rw [Set.indicator_of_notMem (show y ∉ ((↑) : edgePlane c → Space) ⁻¹' c.base from hy)]
    apply measure_mono_null (t := (∅ : Set ℝ)) _ measure_empty
    intro t ht
    have Ht : t • c.axis + (y : Space) ∈ c.carrier := ht.2
    rw [edge_carrier_eq] at Ht
    exact (hy (by simpa [edge_projection_translate c _ hy₀] using Ht)).elim

theorem edge_two_set_capacity (c : Cylinder) {S T : Set Space} {d : ℝ}
    (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hline : ∀ x : Space, volume ((fun t : ℝ => t • c.axis + x) ⁻¹' S) +
      volume ((fun t : ℝ => t • c.axis + x) ⁻¹' T) ≤ ENNReal.ofReal d) :
    volume (S ∩ c.carrier) + volume (T ∩ c.carrier) ≤
      ENNReal.ofReal d * Measure.euclideanHausdorffMeasure 2 c.base := by
  rw [edge_slice_volume c hS, edge_slice_volume c hT, ← edge_base_volume,
    ← setLIntegral_const]
  exact (le_lintegral_add _ _).trans (lintegral_mono fun y => hline y)

theorem edge_cover_measure {S K : Set Space} (hS : S ⊆ K) {m : ℕ}
    (c : Fin m → Cylinder) (hc : Covers K c) :
    volume S ≤ ∑ i, volume (S ∩ (c i).carrier) := by
  apply le_trans _ (measure_iUnion_fintype_le volume _)
  apply measure_mono
  intro x hx
  obtain ⟨i, hi⟩ := hc x (hS hx)
  exact mem_iUnion.mpr ⟨i, hx, hi⟩

theorem edge_cover_weighted_bound (b : AffineBasis (Fin 4) ℝ Space) {m : ℕ}
    (c : Fin m → Cylinder) (hc : Covers (edgeTet b) c) (d : Fin m → ℝ)
    (hd : ∀ a, 0 ≤ d a)
    (hedge : ∀ a, Measure.euclideanHausdorffMeasure 2 (c a).base = 0 ∨
      ∃ i j : Fin 4, i ≠ j ∧ 0 < d a ∧ d a • (c a).axis = b i - b j) :
    3 * (volume (edgeTet b)).toReal / 2 ≤ ∑ a, d a * area (c a).base := by
  classical
  have hK : IsCompact (edgeTet b) := Set.Finite.isCompact_convexHull ℝ (Set.finite_range b)
  have hO : IsClosed (edgeCore b) := by
    change IsClosed (edgeTet b ∩ {x | ∀ i, b.coord i x ≤ 1 / 2})
    rw [Set.setOf_forall]
    exact hK.isClosed.inter (isClosed_iInter (fun i => isClosed_le
      (b.coord i).continuous_of_finiteDimensional continuous_const))
  have hone (a : Fin m) :
      volume (edgeTet b ∩ (c a).carrier) + volume (edgeCore b ∩ (c a).carrier) ≤
        ENNReal.ofReal (d a) * Measure.euclideanHausdorffMeasure 2 (c a).base := by
    rcases hedge a with h | ⟨i, j, hij, he, hu⟩
    · have hzero := (edge_base_volume (c a)).trans h
      rw [edge_slice_volume (c a) hK.measurableSet, edge_slice_volume (c a) hO.measurableSet,
        Measure.restrict_eq_zero.mpr hzero]
      simp
    · exact edge_two_set_capacity (c a) hK.measurableSet hO.measurableSet
        (fun x => edgeTet_line_mass b i j hij x _ _ he hu)
  have hsub : edgeCore b ⊆ edgeTet b := fun _ hx => hx.1
  have H : volume (edgeTet b) + volume (edgeCore b) ≤
      ∑ a, ENNReal.ofReal (d a) * Measure.euclideanHausdorffMeasure 2 (c a).base := calc
    _ ≤ _ := add_le_add (edge_cover_measure (Subset.rfl) c hc) (edge_cover_measure hsub c hc)
    _ = ∑ a, (volume (edgeTet b ∩ (c a).carrier) + volume (edgeCore b ∩ (c a).carrier)) :=
      Finset.sum_add_distrib.symm
    _ ≤ _ := Finset.sum_le_sum (fun a _ => hone a)
  have hf (a : Fin m) : ENNReal.ofReal (d a) * Measure.euclideanHausdorffMeasure 2 (c a).base
      ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (c a).finite_area
  have hr := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr (fun a _ => hf a)) H
  have hkfin := (hK.measure_lt_top (μ := volume)).ne
  rw [ENNReal.toReal_add hkfin (ne_top_of_le_ne_top hkfin (measure_mono hsub)),
    ENNReal.toReal_sum (fun a _ => hf a)] at hr
  calc
    _ ≤ (volume (edgeTet b)).toReal + (volume (edgeCore b)).toReal := by
      linarith [edgeTet_core_mass b]
    _ ≤ _ := by simpa only [area, ENNReal.toReal_mul, ENNReal.toReal_ofReal, hd] using hr

theorem edge_cover_diameter_bound (b : AffineBasis (Fin 4) ℝ Space) {m : ℕ}
    (c : Fin m → Cylinder) (hc : Covers (edgeTet b) c) (d : Fin m → ℝ) {D : ℝ}
    (hd : ∀ a, 0 ≤ d a) (hD : ∀ a, d a ≤ D)
    (hedge : ∀ a, Measure.euclideanHausdorffMeasure 2 (c a).base = 0 ∨
      ∃ i j : Fin 4, i ≠ j ∧ 0 < d a ∧ d a • (c a).axis = b i - b j) :
    3 * (volume (edgeTet b)).toReal / 2 ≤ D * totalArea c := by
  rw [totalArea, Finset.mul_sum]
  exact (edge_cover_weighted_bound b c hc d hd hedge).trans
    (Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hD a) ENNReal.toReal_nonneg)

end



end Problem
