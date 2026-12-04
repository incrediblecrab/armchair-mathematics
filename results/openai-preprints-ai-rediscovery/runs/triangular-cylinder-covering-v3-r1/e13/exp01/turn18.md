```lean
open scoped ENNReal

noncomputable abbrev MeshPlaneOf (c : Cylinder) := (ℝ ∙ c.axis)ᗮ

theorem mesh_plane_price (c : Cylinder) (s : Set (MeshPlaneOf c)) :
    Measure.euclideanHausdorffMeasure 2 (Subtype.val '' s : Set Space) = volume s := by
  have hz : c.axis ≠ 0 := by
    intro he
    simpa [he] using c.unit_axis
  have h₁ : Module.finrank ℝ (ℝ ∙ c.axis) = 1 := finrank_span_singleton hz
  have h₃ : Module.finrank ℝ Space = 3 := by simp [Space]
  have h := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ c.axis)
  have hd : Module.finrank ℝ (MeshPlaneOf c) = 2 := by
    change Module.finrank ℝ (ℝ ∙ c.axis)ᗮ = 2
    omega
  have he : (Measure.euclideanHausdorffMeasure (Module.finrank ℝ (MeshPlaneOf c)) :
      Measure (MeshPlaneOf c)) = volume := InnerProductSpace.euclideanHausdorffMeasure_eq_volume
  rw [hd] at he
  have hi : Isometry (Subtype.val : MeshPlaneOf c → Space) := fun _ _ => rfl
  rw [hi.euclideanHausdorffMeasure_image s, he]

noncomputable def meshProj (c : Cylinder) : Space →ₗ[ℝ] MeshPlaneOf c where
  toFun x := ⟨projection c.axis x, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (by
    simp [projection, inner_sub_right, real_inner_smul_right, c.unit_axis])⟩
  map_add' x y := by
    apply Subtype.ext
    change projection c.axis (x+y) = projection c.axis x + projection c.axis y
    simp only [projection, inner_add_right, add_smul]
    abel
  map_smul' r x := by
    apply Subtype.ext
    change projection c.axis (r • x) = r • projection c.axis x
    simp [projection, real_inner_smul_right, smul_sub, smul_smul, mul_comm]

theorem mesh_plane_outer (c : Cylinder) {δ : ℝ} (hδ : 0 < δ) :
    ∃ U : Set (MeshPlaneOf c), IsOpen U ∧ c.carrier ⊆ meshProj c ⁻¹' U ∧
      volume U ≠ ⊤ ∧ (volume U).toReal < area c.base + δ := by
  let s : Set (MeshPlaneOf c) := Subtype.val ⁻¹' c.base
  have he : Subtype.val '' s = c.base := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
        (c.perpendicular x hx)⟩, hx, rfl⟩
  have hm := mesh_plane_price c s
  rw [he] at hm
  let r := ENNReal.ofReal (area c.base + δ)
  have hnon : 0 ≤ area c.base := ENNReal.toReal_nonneg
  have hr : volume s < r := by
    calc
      _ = ENNReal.ofReal (area c.base) := hm.symm.trans (ENNReal.ofReal_toReal c.finite_area).symm
      _ < _ := (ENNReal.ofReal_lt_ofReal_iff (by dsimp [r]; linarith)).mpr (by linarith)
  obtain ⟨U, hs, ho, hp⟩ := s.exists_isOpen_lt_of_lt r hr
  have hf : volume U ≠ ⊤ := (hp.trans_le le_top).ne
  refine ⟨U,ho,?_,hf,?_⟩
  · intro x hx
    apply hs
    rwa [quarterGrid_carrier_eq_preimage] at hx
  · have H := (ENNReal.toReal_lt_toReal hf (show r ≠ ⊤ from ENNReal.ofReal_ne_top)).mpr hp
    simpa only [r, ENNReal.toReal_ofReal (by linarith : 0 ≤ area c.base + δ)] using H

theorem mesh_lift_piece (c : Cylinder) (W : Set (MeshPlaneOf c))
    (ho : IsOpen W) (hf : volume W ≠ ⊤) :
    ∃ d : Cylinder, d.axis = c.axis ∧ d.carrier = meshProj c ⁻¹' W ∧
      area d.base = (volume W).toReal := by
  have hp := mesh_plane_price c W
  have hemb := (MeshPlaneOf c).isClosed_of_finiteDimensional.isClosedEmbedding_subtypeVal.measurableEmbedding
  let d : Cylinder := {
    axis := c.axis
    base := Subtype.val '' W
    unit_axis := c.unit_axis
    perpendicular := by
      rintro x ⟨y,hy,rfl⟩
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.property
    measurable := hemb.measurableSet_image.mpr ho.measurableSet
    finite_area := hp ▸ hf }
  refine ⟨d,rfl,?_,congrArg ENNReal.toReal hp⟩
  rw [quarterGrid_carrier_eq_preimage]
  ext x
  change projection c.axis x ∈ Subtype.val '' W ↔ meshProj c x ∈ W
  constructor
  · rintro ⟨y,hy,he⟩
    exact (show y = meshProj c x from Subtype.ext he) ▸ hy
  · exact fun hx => ⟨meshProj c x,hx,rfl⟩

-- The only imported premise is planar: approximate a compact subset of an
-- open planar window by open convex pieces with a small total-area excess.
theorem mesh_convexify_from_planar_core
    (core : ∀ (c : Cylinder) {A U : Set (MeshPlaneOf c)}, IsCompact A → IsOpen U →
      A ⊆ U → volume U ≠ ⊤ → ∀ {δ : ℝ}, 0 < δ →
      ∃ (n : ℕ) (W : Fin n → Set (MeshPlaneOf c)), A ⊆ ⋃ j, W j ∧
        (∀ j, IsOpen (W j) ∧ Convex ℝ (W j) ∧ volume (W j) ≠ ⊤) ∧
        (∑ j, (volume (W j)).toReal) < (volume U).toReal + δ)
    {K : Set Space} (hK : IsCompact K) {m : ℕ} (c : Fin m → Cylinder)
    (hc : Covers K c) {r : ℝ} (hr : totalArea c < r) :
    ∃ (n : ℕ) (d : Fin n → Cylinder), Covers K d ∧
      (∀ j, IsOpen (d j).carrier ∧ Convex ℝ (d j).carrier ∧ ∃ i, (d j).axis = (c i).axis) ∧
      totalArea d < r := by
  classical
  let q := (r-totalArea c)/(2*((m:ℝ)+1))
  have hq : 0 < q := div_pos (sub_pos.mpr hr) (by positivity)
  have hbudget : totalArea c + (m:ℝ)*(2*q) < r := by
    have H : ((m:ℝ)+1)*(2*q) = r-totalArea c := by dsimp [q]; field_simp
    linarith only [H,hq]
  choose U ho hsub hf hp using fun i => mesh_plane_outer (c i) hq
  let O (i : Fin m) := meshProj (c i) ⁻¹' U i
  have hO (i) : IsOpen (O i) := (ho i).preimage (meshProj (c i)).continuous_of_finiteDimensional
  have hcov : K ⊆ ⋃ i, O i := by
    intro x hx
    obtain ⟨i,hi⟩ := hc x hx
    exact Set.mem_iUnion.mpr ⟨i,hsub i hi⟩
  obtain ⟨ε,hε,hball⟩ := lebesgue_number_lemma_of_metric hK hO hcov
  let S (i : Fin m) := K ∩ ⋂ y : ↥((O i)ᶜ), {x : Space | ε ≤ dist y.val x}
  have hS (i) : IsCompact (S i) := hK.inter_right (isClosed_iInter fun y =>
    isClosed_le continuous_const (continuous_const.dist continuous_id))
  have hSU (i) : S i ⊆ O i := by
    intro x hx
    by_contra hn
    have H : ε ≤ dist x x := Set.mem_iInter.mp hx.2 (⟨x,hn⟩ : ↥((O i)ᶜ))
    simp [not_le.mpr hε] at H
  have hSK : K ⊆ ⋃ i, S i := by
    intro x hx
    obtain ⟨i,hi⟩ := hball x hx
    refine Set.mem_iUnion.mpr ⟨i, hx, Set.mem_iInter.mpr fun y => ?_⟩
    exact le_of_not_gt fun h => y.property (hi (Metric.mem_ball.mpr h))
  have HH (i : Fin m) := core (c i)
    ((hS i).image (meshProj (c i)).continuous_of_finiteDimensional) (ho i)
    (Set.image_subset_iff.mpr (hSU i)) (hf i) hq
  choose n W hSW hW hsum using HH
  choose d hdax hdpre hdprice using fun i j =>
    mesh_lift_piece (c i) (W i j) (hW i j).1 (hW i j).2.2
  let T := (i : Fin m) × Fin (n i)
  let e := (Fintype.equivFin T).symm
  let D (t : T) := d t.1 t.2
  refine ⟨_, fun j => D (e j), ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hSK hx)
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (hSW i ⟨x,hi,rfl⟩)
    let t : T := ⟨i,j⟩
    refine ⟨e.symm t, ?_⟩
    rw [e.apply_symm_apply]
    change x ∈ (d i j).carrier
    rwa [hdpre]
  · intro j
    let i := (e j).1
    let k := (e j).2
    change IsOpen (d i k).carrier ∧ Convex ℝ (d i k).carrier ∧ _
    rw [hdpre]
    exact ⟨(hW i k).1.preimage (meshProj (c i)).continuous_of_finiteDimensional,
      (hW i k).2.1.linear_preimage _,i,hdax i k⟩
  · have p (i : Fin m) : (∑ j, area (d i j).base) ≤ area (c i).base + 2*q := by
      simp_rw [hdprice]
      linarith only [hsum i, hp i]
    calc
      totalArea (fun j => D (e j)) = ∑ t : T, area (D t).base := e.sum_comp _
      _ = ∑ i, ∑ j, area (d i j).base := by
        first | exact Fintype.sum_sigma _ | exact Fintype.sum_sigma' _ | exact?
      _ ≤ ∑ i, (area (c i).base + 2*q) := Finset.sum_le_sum fun i _ => p i
      _ = totalArea c + (m:ℝ)*(2*q) := by simp [totalArea, Finset.sum_add_distrib]
      _ < r := hbudget
```
