```lean
open scoped ENNReal Pointwise

theorem mesh_convex_outer
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {C : Set E} (hc : Convex ℝ C) (hb : Bornology.IsBounded C)
    {r : ℝ≥0∞} (hr : volume C < r) :
    ∃ W : Set E, C ⊆ W ∧ IsOpen W ∧ Convex ℝ W ∧ volume W < r := by
  classical
  have hnull : volume (frontier C) = 0 := hc.addHaar_frontier volume
  have hsub : closure C ⊆ C ∪ frontier C := fun x hx => by
    by_cases h : x ∈ C
    · exact Or.inl h
    · exact Or.inr ⟨hx, fun hi => h (interior_subset hi)⟩
  have hlim : volume (closure C) < r := by
    have H := (measure_mono (μ := volume) hsub).trans (measure_union_le C (frontier C))
    rw [hnull, add_zero] at H
    exact H.trans_lt hr
  obtain ⟨O, hO, ho, hp⟩ := (closure C).exists_isOpen_lt_of_lt r hlim
  have hK : IsCompact (closure C) := hb.isCompact_closure
  have hcov : closure C ⊆ ⋃ _ : Unit, O := fun x hx => Set.mem_iUnion.mpr ⟨(),hO hx⟩
  obtain ⟨ε, hε, hball⟩ := lebesgue_number_lemma_of_metric hK (fun _ : Unit => ho) hcov
  let W := closure C + Metric.ball (0 : E) ε
  have hW : W ⊆ O := by
    rintro z ⟨x,hx,y,hy,rfl⟩
    obtain ⟨i,hi⟩ := hball x hx
    apply hi
    simpa [Metric.mem_ball, dist_eq_norm] using hy
  refine ⟨W, ?_, Metric.isOpen_ball.add_left, hc.closure.add (convex_ball _ _),
    (measure_mono hW).trans_lt hp⟩
  intro x hx
  exact ⟨x, subset_closure hx, 0, Metric.mem_ball_self hε, add_zero x⟩

theorem mesh_core_separators
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A B U : Set E} (hA : IsCompact A) (hB : IsCompact B)
    (ho : IsOpen U) (hAU : A ⊆ U) :
    ∃ s : Finset (E × ℝ), ∀ x ∈ A, ∀ y ∈ B, y ∉ U →
      ∃ q ∈ s, inner ℝ q.1 x < q.2 ∧ q.2 < inner ℝ q.1 y := by
  classical
  let W (q : E × ℝ) : Set (E × E) :=
    {x : E | inner ℝ q.1 x < q.2} ×ˢ {y : E | q.2 < inner ℝ q.1 y}
  have hw (q : E × ℝ) : IsOpen (W q) := by
    apply IsOpen.prod
    · apply isOpen_lt <;> fun_prop
    · apply isOpen_lt <;> fun_prop
  have cov : A ×ˢ (B \ U) ⊆ ⋃ q, W q := by
    rintro ⟨x,y⟩ ⟨hx,hy,hy'⟩
    change x ∈ A at hx
    change y ∉ U at hy'
    have hne : y - x ≠ 0 := sub_ne_zero.mpr (fun he => hy' (he.symm ▸ hAU hx))
    have hpos : 0 < inner ℝ (y-x) (y-x) := by
      rw [real_inner_self_eq_norm_sq]
      exact sq_pos_of_pos (norm_pos_iff.mpr hne)
    rw [inner_sub_right] at hpos
    obtain ⟨t, ht, ht'⟩ := exists_between (sub_pos.mp hpos)
    exact Set.mem_iUnion.mpr ⟨(y-x,t), ht, ht'⟩
  obtain ⟨s,hs⟩ := (hA.prod (hB.inter_right ho.isClosed_compl)).elim_finite_subcover W hw cov
  refine ⟨s, ?_⟩
  intro x hx y hy hy'
  obtain ⟨q,hq⟩ := Set.mem_iUnion.mp (hs (show (x,y) ∈ A ×ˢ (B \ U) from ⟨hx,hy,hy'⟩))
  obtain ⟨hq',h⟩ := Set.mem_iUnion.mp hq
  exact ⟨q,hq',h⟩

theorem mesh_compact_core_partition
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {A B U : Set E} (hA : IsCompact A) (hB : IsCompact B)
    (hcv : Convex ℝ B) (ho : IsOpen U) (hAB : A ⊆ B) (hAU : A ⊆ U)
    (μ : Measure E) :
    ∃ (n : ℕ) (C : Fin n → Set E),
      (∀ j, Convex ℝ (C j) ∧ MeasurableSet (C j) ∧ C j ⊆ B) ∧
      A ⊆ ⋃ j, C j ∧ (⋃ j, C j) ⊆ U ∧ (∑ j, μ (C j)) ≤ μ U := by
  classical
  obtain ⟨s,hs⟩ := mesh_core_separators hA hB ho hAU
  let σ (x : E) (i : ↥s) : Bool := decide (inner ℝ i.val.1 x < i.val.2)
  let T := {k : ↥s → Bool // ∃ x ∈ A, σ x = k}
  let e := (Fintype.equivFin T).symm
  let H (i : ↥s) (b : Bool) : Set E := {x | σ x i = b}
  have HH (i : ↥s) (b : Bool) : Convex ℝ (H i b) ∧ MeasurableSet (H i b) := by
    let f : E →ₗ[ℝ] ℝ := (innerSL ℝ i.val.1).toLinearMap
    cases b
    · have he : H i false = {x | i.val.2 ≤ f x} := by
        ext x
        simp [H,σ,f,not_lt]
      rw [he]
      refine ⟨?_, ?_⟩
      · intro x hx y hy a b ha hb hab
        change i.val.2 ≤ f (a • x + b • y)
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        calc
          _ = a*i.val.2 + b*i.val.2 := by rw [← add_mul, hab, one_mul]
          _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
      · exact (isClosed_le continuous_const (innerSL ℝ i.val.1).continuous).measurableSet
    · have he : H i true = {x | f x < i.val.2} := by
        ext x
        simp [H,σ,f]
      rw [he]
      exact ⟨(convex_Iio i.val.2).linear_preimage f,
        (isOpen_lt (innerSL ℝ i.val.1).continuous continuous_const).measurableSet⟩
  let C (j : Fin (Fintype.card T)) := B ∩ ⋂ i, H i ((e j).val i)
  have hm (x : E) (j) : x ∈ C j ↔ x ∈ B ∧ σ x = (e j).val := by
    constructor
    · intro ⟨hx, h⟩
      exact ⟨hx, funext (Set.mem_iInter.mp h)⟩
    · rintro ⟨hx,h⟩
      exact ⟨hx, Set.mem_iInter.mpr fun i => congrFun h i⟩
  have hprop (j) : Convex ℝ (C j) ∧ MeasurableSet (C j) ∧ C j ⊆ B :=
    ⟨hcv.inter (convex_iInter fun i => (HH i _).1),
      hB.measurableSet.inter (MeasurableSet.iInter fun i => (HH i _).2),
      Set.inter_subset_left⟩
  have incl : (⋃ j, C j) ⊆ U := by
    intro y hy
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hy
    obtain ⟨x,hx,hx'⟩ := (e j).property
    obtain ⟨hyB,hy'⟩ := (hm y j).mp hj
    by_contra hn
    obtain ⟨q,hq,h₁,h₂⟩ := hs x hx y hyB hn
    have H' := congrFun (hx'.trans hy'.symm) (⟨q,hq⟩ : ↥s)
    simp [σ,h₁,not_lt.mpr h₂.le] at H'
  have hd : Pairwise (fun i j => Disjoint (C i) (C j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x h₁ h₂
    exact hij (e.injective (Subtype.ext (((hm x i).mp h₁).2.symm.trans ((hm x j).mp h₂).2)))
  refine ⟨_, C, hprop, ?_, incl, ?_⟩
  · intro x hx
    let t : T := ⟨σ x,x,hx,rfl⟩
    refine Set.mem_iUnion.mpr ⟨e.symm t, (hm _ _).mpr ⟨hAB hx, ?_⟩⟩
    simp [t]
  · have H' := measure_mono (μ := μ) incl
    rwa [measure_iUnion hd (fun j => (hprop j).2.1), tsum_fintype] at H'

theorem mesh_core_convex_budget
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {A U : Set E}
    (hA : IsCompact A) (ho : IsOpen U) (hAU : A ⊆ U) (hf : volume U ≠ ⊤)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (n : ℕ) (W : Fin n → Set E), A ⊆ ⋃ j, W j ∧
      (∀ j, IsOpen (W j) ∧ Convex ℝ (W j) ∧ volume (W j) ≠ ⊤) ∧
      (∑ j, (volume (W j)).toReal) < (volume U).toReal + δ := by
  classical
  obtain ⟨R,hR⟩ := hA.isBounded.subset_closedBall (0 : E)
  obtain ⟨n,C,hC,hcov,_,hsum⟩ := mesh_compact_core_partition hA
    (isCompact_closedBall (0 : E) R) (convex_closedBall _ _) ho hR hAU volume
  let q := δ / ((n:ℝ)+1)
  have hq : 0 < q := by dsimp [q]; positivity
  have hq' : (n:ℝ)*q < δ := by
    calc
      _ < ((n:ℝ)+1)*q := mul_lt_mul_of_pos_right (by linarith) hq
      _ = δ := by dsimp [q]; field_simp
  have hfc (j : Fin n) : volume (C j) ≠ ⊤ := by
    apply ne_top_of_le_ne_top hf
    exact (Finset.single_le_sum (f := fun i => volume (C i))
      (fun _ _ => bot_le) (Finset.mem_univ j)).trans hsum
  have H (j : Fin n) : ∃ W : Set E, C j ⊆ W ∧ IsOpen W ∧ Convex ℝ W ∧
      volume W < ENNReal.ofReal ((volume (C j)).toReal + q) := by
    apply mesh_convex_outer (hC j).1 (Metric.isBounded_closedBall.subset (hC j).2.2)
    calc
      volume (C j) = ENNReal.ofReal ((volume (C j)).toReal) := (ENNReal.ofReal_toReal (hfc j)).symm
      _ < _ := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
  choose W hc hw hv hp using H
  have hfw (j) : volume (W j) ≠ ⊤ := ((hp j).trans_le le_top).ne
  refine ⟨n,W,hcov.trans (Set.iUnion_mono hc),fun j => ⟨hw j,hv j,hfw j⟩,?_⟩
  have hprice (j : Fin n) : (volume (W j)).toReal ≤ (volume (C j)).toReal + q := by
    have h := (ENNReal.toReal_lt_toReal (hfw j) ENNReal.ofReal_ne_top).mpr (hp j)
    simpa [ENNReal.toReal_ofReal (show 0 ≤ (volume (C j)).toReal + q by positivity)] using h.le
  have hmon := ENNReal.toReal_mono hf hsum
  rw [ENNReal.toReal_sum (fun j _ => hfc j)] at hmon
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hprice j)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hh
  linarith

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
    simp [projection, real_inner_smul_right, smul_sub, smul_smul]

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
      _ < ENNReal.ofReal (area c.base + δ) :=
        (ENNReal.ofReal_lt_ofReal_iff (add_pos_of_nonneg_of_pos hnon hδ)).mpr (by linarith)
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

theorem mesh_convexify_borel_cover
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
  have HH (i : Fin m) := mesh_core_convex_budget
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
    change x ∈ (D (e (e.symm t))).carrier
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
      totalArea (fun j => D (e j)) = ∑ t : T, area (D t).base := by
        change (∑ j, area (D (e j)).base) = ∑ t : T, area (D t).base
        exact e.sum_comp (fun t : T => area (D t).base)
      _ = ∑ i, ∑ j, area (d i j).base := by
        first | exact Fintype.sum_sigma _ | exact Fintype.sum_sigma' _ | exact?
      _ ≤ ∑ i, (area (c i).base + 2*q) := Finset.sum_le_sum fun i _ => p i
      _ = totalArea c + (m:ℝ)*(2*q) := by simp [totalArea, Finset.sum_add_distrib]
      _ < r := hbudget

theorem mesh_P_iff_open_convex :
    P ↔ ∀ K : Set Space, IsConvexBody K → ∀ (m : ℕ) (c : Fin m → Cylinder),
      Covers K c → (∀ i, IsOpen (c i).carrier ∧ Convex ℝ (c i).carrier) →
      minShadowArea K / 2 ≤ totalArea c := by
  constructor
  · exact fun h K hK m c hc _ => h K hK m c hc
  · intro h K hK m c hc
    by_contra! hbad
    obtain ⟨n,d,hd,hreg,hcost⟩ := mesh_convexify_borel_cover hK.1 c hc hbad
    exact (not_lt_of_ge (h K hK n d hd (fun i => ⟨(hreg i).1,(hreg i).2.1⟩))) hcost

theorem mesh_borel_refinement
    {K : Set Space} (hK : IsCompact K) {m : ℕ} (c : Fin m → Cylinder)
    (hc : Covers K c) {r : ℝ} (hr : totalArea c < r) :
    ∃ (k : ℕ) (d : Fin k → Cylinder) (ε : ℝ), 0 < ε ∧
      (∀ i, ∃ l, (d i).axis = (c l).axis) ∧
      ∀ (n : ℕ) (S : Fin n → Set Space), (∀ j, (K ∩ S j).Nonempty) →
        (∀ j, ∀ x ∈ S j, ∀ y ∈ S j, dist x y < ε) →
        ∃ label : Fin n → Fin k,
          let G := fun i : Fin k =>
            convexHull ℝ (⋃ j : {j : Fin n // label j = i}, S j.val)
          (∀ i, G i ⊆ (d i).carrier) ∧ (∑ i, shadowArea (G i) (d i).axis) < r := by
  classical
  obtain ⟨k,d,hd,hreg,hcost⟩ := mesh_convexify_borel_cover hK c hc hr
  have hcov : K ⊆ ⋃ i, (d i).carrier := fun x hx => Set.mem_iUnion.mpr (hd x hx)
  obtain ⟨ε,hε,hball⟩ := lebesgue_number_lemma_of_metric hK (fun i => (hreg i).1) hcov
  refine ⟨k,d,ε,hε,fun i => (hreg i).2.2,?_⟩
  intro n S hmeet hsmall
  have hassign (j : Fin n) : ∃ i, S j ⊆ (d i).carrier := by
    obtain ⟨x, hxK, hxS⟩ := hmeet j
    obtain ⟨i, hi⟩ := hball x hxK
    exact ⟨i, fun y hy => hi (Metric.mem_ball.mpr (hsmall j y hy x hxS))⟩
  choose label hl using hassign
  let G (i : Fin k) := convexHull ℝ (⋃ j : {j : Fin n // label j = i}, S j.val)
  have hG (i : Fin k) : G i ⊆ (d i).carrier := by
    apply convexHull_min _ (hreg i).2.1
    apply Set.iUnion_subset
    intro j
    simpa only [j.property] using hl j.val
  have hprice (i : Fin k) : shadowArea (G i) (d i).axis ≤ area (d i).base := by
    apply ENNReal.toReal_mono (d i).finite_area
    apply measure_mono
    rintro _ ⟨x,hx,rfl⟩
    have H := hG i hx
    rwa [quarterGrid_carrier_eq_preimage] at H
  exact ⟨label,hG,(Finset.sum_le_sum (s := Finset.univ) (fun i _ => hprice i)).trans_lt hcost⟩
```
