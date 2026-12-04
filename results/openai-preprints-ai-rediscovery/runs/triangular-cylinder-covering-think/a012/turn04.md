```lean
open scoped Pointwise

private theorem mesh_origin_tetra :
    ∃ v : Fin 4 → Space, (0 : Space) ∈ interior (convexHull ℝ (range v)) := by
  let v : Fin 4 → Space := ![
    WithLp.toLp 2 ![-1,-1,-1], WithLp.toLp 2 ![3,-1,-1],
    WithLp.toLp 2 ![-1,3,-1], WithLp.toLp 2 ![-1,-1,3]]
  let U : Set Space := {x | -1 < x 0 ∧ -1 < x 1 ∧ -1 < x 2 ∧ x 0 + x 1 + x 2 < 1}
  have hc (i : Fin 3) : Continuous (fun x : Space => x i) := by fun_prop
  have ho : IsOpen U := by
    have h (i : Fin 3) : IsOpen {x : Space | (-1 : ℝ) < x i} :=
      isOpen_lt continuous_const (hc i)
    have h' : IsOpen {x : Space | x 0 + x 1 + x 2 < (1 : ℝ)} :=
      isOpen_lt (((hc 0).add (hc 1)).add (hc 2)) continuous_const
    exact (h 0).inter ((h 1).inter ((h 2).inter h'))
  have hs : U ⊆ convexHull ℝ (range v) := by
    intro x hx
    obtain ⟨h₀,h₁,h₂,h₃⟩ := hx
    let w : Fin 4 → ℝ := ![(1-(x 0+x 1+x 2))/4,(x 0+1)/4,(x 1+1)/4,(x 2+1)/4]
    have hw (i : Fin 4) : 0 ≤ w i := by
      fin_cases i <;> dsimp [w] <;> linarith
    have hone : ∑ i, w i = 1 := by
      norm_num [w, Fin.sum_univ_succ] <;> ring
    have hmem : (∑ i, w i • v i) ∈ convexHull ℝ (range v) := by
      apply (convex_convexHull ℝ (range v)).sum_mem
      · exact fun i _ => hw i
      · exact hone
      · exact fun i _ => subset_convexHull ℝ _ ⟨i,rfl⟩
    have he : ∑ i, w i • v i = x := by
      simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
      ext i
      fin_cases i
      · change (1-(x 0+x 1+x 2))/4*(-1) +
          ((x 0+1)/4*3 + ((x 1+1)/4*(-1) + (x 2+1)/4*(-1))) = x 0
        ring
      · change (1-(x 0+x 1+x 2))/4*(-1) +
          ((x 0+1)/4*(-1) + ((x 1+1)/4*3 + (x 2+1)/4*(-1))) = x 1
        ring
      · change (1-(x 0+x 1+x 2))/4*(-1) +
          ((x 0+1)/4*(-1) + ((x 1+1)/4*(-1) + (x 2+1)/4*3)) = x 2
        ring
    rwa [he] at hmem
  refine ⟨v, interior_maximal hs ho ?_⟩
  change (-1 : ℝ) < 0 ∧ -1 < (0 : ℝ) ∧ -1 < (0 : ℝ) ∧ (0 : ℝ)+0+0 < 1
  norm_num

private theorem mesh_uniform_tetra {r : ℝ} (hr : 0 < r) :
    ∃ w : Fin 4 → Space, ∀ x : Space,
      (∀ i, x + w i ∈ Metric.ball x r) ∧
      x ∈ interior (convexHull ℝ (range (fun i => x + w i))) := by
  classical
  obtain ⟨v,hv⟩ := mesh_origin_tetra
  let M := (∑ i, ‖v i‖) + 1
  have hM : 0 < M := by dsimp [M]; positivity
  let t := r / M
  have ht : 0 < t := div_pos hr hM
  have htr : t*M = r := div_mul_cancel₀ _ hM.ne'
  refine ⟨fun i => t • v i, ?_⟩
  intro x
  let F := fun z : Space => x + t • z
  let H := convexHull ℝ (range (fun i => F (v i)))
  constructor
  · intro i
    have hi : ‖v i‖ ≤ ∑ j, ‖v j‖ :=
      Finset.single_le_sum (fun j _ => norm_nonneg (v j)) (Finset.mem_univ i)
    have hlt : ‖v i‖ < M := by dsimp [M]; linarith
    have hh := mul_lt_mul_of_pos_left hlt ht
    simpa [Metric.mem_ball, dist_eq_norm, norm_smul, Real.norm_eq_abs,
      abs_of_pos ht, htr] using hh
  · have hpre : Convex ℝ (F ⁻¹' H) := by
      intro y hy z hz a b ha hb hab
      have h := (convex_convexHull ℝ (range (fun i => F (v i))))
        (show F y ∈ H from hy) (show F z ∈ H from hz) ha hb hab
      change F (a • y + b • z) ∈ H
      have he : F (a • y + b • z) = a • F y + b • F z := by
        rw [show b = 1-a by linarith only [hab]]
        dsimp [F]
        module
      rwa [he]
    have him : convexHull ℝ (range v) ⊆ F ⁻¹' H := by
      apply convexHull_min _ hpre
      rintro _ ⟨i,rfl⟩
      exact subset_convexHull ℝ _ ⟨i,rfl⟩
    let G := fun z : Space => t⁻¹ • (z-x)
    have hG : Continuous G := by dsimp [G]; fun_prop
    have hsub : G ⁻¹' interior (convexHull ℝ (range v)) ⊆ H := by
      intro z hz
      have hh := him (interior_subset (show G z ∈ interior _ from hz))
      change x + t • (t⁻¹ • (z-x)) ∈ H at hh
      simpa [smul_smul, ht.ne', add_comm x] using hh
    apply interior_maximal hsub (isOpen_interior.preimage hG)
    change t⁻¹ • (x-x) ∈ interior (convexHull ℝ (range v))
    simpa using hv

theorem finite_hull_outer_refinement {K U : Set Space}
    (hK : IsCompact K) (hc : Convex ℝ K) (ho : IsOpen U) (hKU : K ⊆ U) :
    ∃ F : Finset Space, K ⊆ interior (convexHull ℝ (F : Set Space)) ∧
      convexHull ℝ (F : Set Space) ⊆ U := by
  classical
  obtain ⟨r,hr,hball⟩ :
      ∃ r : ℝ, 0 < r ∧ ∀ x ∈ K, ∃ _i : Unit, Metric.ball x r ⊆ U := by
    apply lebesgue_number_lemma_of_metric hK (fun _ : Unit => ho)
    intro x hx
    exact mem_iUnion.mpr ⟨(),hKU hx⟩
  let D := K + Metric.ball (0 : Space) r
  have hD : Convex ℝ D := hc.add (convex_ball _ _)
  have hDU : D ⊆ U := by
    rintro _ ⟨x,hx,y,hy,rfl⟩
    obtain ⟨_,hh⟩ := hball x hx
    apply hh
    simpa [Metric.mem_ball, dist_eq_norm] using hy
  obtain ⟨w,hw⟩ := mesh_uniform_tetra hr
  let v (x : K) (i : Fin 4) := x.val + w i
  let O := fun x : K => interior (convexHull ℝ (range (v x)))
  have hcover : K ⊆ ⋃ x : K, O x :=
    fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,(hw x).2⟩
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover O (fun _ => isOpen_interior) hcover
  let F : Finset Space := s.biUnion fun x => Finset.univ.image (v x)
  have hsmall (x : K) (hx : x ∈ s) : range (v x) ⊆ (F : Set Space) := by
    rintro _ ⟨i,rfl⟩
    exact Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
  refine ⟨F, ?_, ?_⟩
  · intro z hz
    obtain ⟨x,hx⟩ := mem_iUnion.mp (hs hz)
    obtain ⟨hxs,hzx⟩ := mem_iUnion.mp hx
    exact interior_mono (convexHull_mono (hsmall x hxs)) hzx
  · apply Subset.trans _ hDU
    apply convexHull_min _ hD
    intro z hz
    obtain ⟨x,_,hi'⟩ := Finset.mem_biUnion.mp (show z ∈ F from hz)
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hi'
    refine ⟨x.val,x.property,w i,?_,rfl⟩
    simpa [Metric.mem_ball, dist_eq_norm] using (hw x.val).1 i

set_option maxHeartbeats 1500000 in
private theorem mesh_translate_mass (w : Space) (S : Set Space) (hS : IsCompact S) :
    Measure.euclideanHausdorffMeasure 2 ((fun z : Space => w + z) '' S) =
      Measure.euclideanHausdorffMeasure 2 S := by
  let f := fun z : Space => w + z
  let g := fun z : Space => -w + z
  have hi : Isometry f := by intro x y; simp [f]
  have hj : Isometry g := by intro x y; simp [g]
  have hg : Measurable g := hj.continuous.measurable
  have he : f '' S = g ⁻¹' S := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      simpa [f,g] using hx
    · intro hz
      exact ⟨g z,hz,by simp [f,g]⟩
  have hmS := hS.measurableSet
  have viaMap (μ : Measure Space) (hm : Measure.map g μ = μ) : μ (f '' S) = μ S := by
    rw [he, ← Measure.map_apply hg hmS, hm]
  let e : Space ≃ᵢ Space :=
    { toFun := g
      invFun := f
      left_inv := by intro z; simp [f,g]
      right_inv := by intro z; simp [f,g]
      isometry_toFun := hj }
  have hd : (0 : ℝ) ≤ 2 := by norm_num
  have hd' : (0 : ℝ) < 2 := by norm_num
  change Measure.euclideanHausdorffMeasure 2 (f '' S) = _
  try
    have invStep (μ : Measure Space) [μ.IsAddLeftInvariant] : μ (f '' S) = μ S := by
      apply viaMap
      dsimp only [g]
      first
      | exact Measure.map_add_left_eq_self μ (-w)
      | exact map_add_left_eq_self μ (-w)
      | exact Measure.IsAddLeftInvariant.map_add_left_eq_self (-w)
      | exact?
  first
  | exact invStep _
  | apply hi.euclideanHausdorffMeasure_image <;> assumption
  | apply viaMap
    exact (e.measurePreserving_euclideanHausdorffMeasure 2).map_eq
  | have hr : Measure.hausdorffMeasure 2 (f '' S) = Measure.hausdorffMeasure 2 S := by
      first
      | exact invStep _
      | apply hi.hausdorffMeasure_image <;> first | assumption | positivity
      | apply hi.hausdorffMeasure_image_eq <;> first | assumption | positivity
      | apply viaMap
        exact (e.measurePreserving_hausdorffMeasure 2).map_eq
      | apply viaMap
        have hmp : MeasurePreserving e (Measure.hausdorffMeasure 2)
            (Measure.hausdorffMeasure 2) := by
          first
          | apply e.measurePreserving_hausdorffMeasure <;> assumption
          | exact?
        exact hmp.map_eq
      | dsimp only [f]
        first | rw [measure_image_add_left] | exact?
    simpa [Measure.euclideanHausdorffMeasure, smul_apply, hr]
  | unfold Measure.euclideanHausdorffMeasure
    simp only [smul_apply]
    congr 1
    first
    | exact invStep _
    | apply hi.hausdorffMeasure_image <;> first | assumption | positivity
    | exact?

private theorem mesh_open_shadow_neighborhood {K : Set Space}
    (hK : IsCompact K) (ha : (interior K).Nonempty) :
    ∃ D : Set Space, IsOpen D ∧ K ⊆ D ∧ ∀ u : Space,
      Measure.euclideanHausdorffMeasure 2 (projection u '' K) ≠ ⊤ →
      Measure.euclideanHausdorffMeasure 2 (projection u '' D) ≠ ⊤ := by
  classical
  obtain ⟨a,ha⟩ := ha
  let O (y : Space) := (fun z : Space => z - (y-a)) ⁻¹' interior K
  have ho (y : Space) : IsOpen (O y) :=
    isOpen_interior.preimage (continuous_id.sub continuous_const)
  have hc : K ⊆ ⋃ y, O y := by
    intro y _
    refine mem_iUnion.mpr ⟨y, ?_⟩
    change y - (y-a) ∈ interior K
    rwa [show y - (y-a) = a by abel]
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover O ho hc
  refine ⟨⋃ y : ↥s, O y.val, isOpen_iUnion (fun y => ho y.val), ?_, ?_⟩
  · intro x hx
    obtain ⟨y,hy⟩ := mem_iUnion.mp (hs hx)
    obtain ⟨hys,hxy⟩ := mem_iUnion.mp hy
    exact mem_iUnion.mpr ⟨⟨y,hys⟩,hxy⟩
  · intro u hu
    let M (y : ↥s) := (fun z : Space => projection u (y.val-a) + z) '' (projection u '' K)
    have hS : IsCompact (projection u '' K) := by
      apply hK.image
      unfold projection
      fun_prop
    have hadd (p q : Space) : projection u (p+q) = projection u p + projection u q := by
      simp only [projection, inner_add_right, add_smul]
      abel
    have hsub : projection u '' (⋃ y : ↥s, O y.val) ⊆ ⋃ y : ↥s, M y := by
      rintro _ ⟨x,hx,rfl⟩
      obtain ⟨y,hy⟩ := mem_iUnion.mp hx
      refine mem_iUnion.mpr ⟨y, projection u (x-(y.val-a)),
        ⟨x-(y.val-a), interior_subset (show x-(y.val-a) ∈ interior K from hy), rfl⟩, ?_⟩
      change projection u (y.val-a) + projection u (x-(y.val-a)) = projection u x
      rw [← hadd]
      congr 1
      abel
    apply ne_top_of_le_ne_top _ ((measure_mono hsub).trans (measure_iUnion_le M))
    rw [tsum_fintype]
    apply ENNReal.sum_ne_top.mpr
    intro j _
    change Measure.euclideanHausdorffMeasure 2
      ((fun z : Space => projection u (j.val-a) + z) '' (projection u '' K)) ≠ ⊤
    rwa [mesh_translate_mass _ _ hS]

set_option maxHeartbeats 1200000 in
theorem P_of_finite_colored_translates
    (hpoly : ∀ F : Finset Space, (interior (convexHull ℝ (F : Set Space))).Nonempty →
      ∀ (m : ℕ) (u : Fin m → Space), (∀ i, ‖u i‖ = 1) →
      ∀ (ι : Type) [Fintype ι] (w : Fin 4 → Space) (b : ι → Space) (f : ι → Fin m),
      let T := fun j : ι => convexHull ℝ (range (fun k => b j + w k))
      convexHull ℝ (F : Set Space) ⊆ ⋃ j, T j →
      minShadowArea (convexHull ℝ (F : Set Space)) / 2 ≤
        ∑ i : Fin m, area (projection (u i) '' (⋃ j : ι, ⋃ (_ : f j = i), T j))) : P := by
  classical
  intro K hK m c hc
  obtain ⟨hcompact,hconv,hint⟩ := hK
  by_contra! hcheap
  let ν : Measure Space := Measure.euclideanHausdorffMeasure 2
  let η := (minShadowArea K / 2 - totalArea c) / ((m : ℝ) + 1)
  have hden : 0 < (m : ℝ) + 1 := by positivity
  have hη : 0 < η := div_pos (sub_pos.mpr hcheap) hden
  have hηeq : η * ((m : ℝ) + 1) = minShadowArea K / 2 - totalArea c :=
    div_mul_cancel₀ _ hden.ne'
  have htotal : 0 ≤ totalArea c :=
    Finset.sum_nonneg fun i _ => (show 0 ≤ area (c i).base from ENNReal.toReal_nonneg)
  have hbounded : BddBelow {a : ℝ | ∃ u : Space, ‖u‖ = 1 ∧ a = shadowArea K u} := by
    refine ⟨0, ?_⟩
    rintro a ⟨u, _, rfl⟩
    exact ENNReal.toReal_nonneg
  have hminu (u : Space) (hu : ‖u‖ = 1) : minShadowArea K ≤ shadowArea K u :=
    csInf_le hbounded ⟨u,hu,rfl⟩
  have hKfin (u : Space) (hu : ‖u‖ = 1) : ν (projection u '' K) ≠ ⊤ := by
    intro ht
    have h := hminu u hu
    change minShadowArea K ≤ (ν (projection u '' K)).toReal at h
    rw [ht, ENNReal.toReal_top] at h
    linarith only [h, htotal, hcheap]
  obtain ⟨D,hDo,hKD,hDf⟩ := mesh_open_shadow_neighborhood hcompact hint
  have hDfin (u : Space) (hu : ‖u‖ = 1) : ν (projection u '' D) ≠ ⊤ :=
    hDf u (hKfin u hu)
  have hreg (i : Fin m) :
      ∃ U : Set Space, (c i).base ⊆ U ∧ IsOpen U ∧
        ν (U ∩ projection (c i).axis '' D) ≤ ENNReal.ofReal (area (c i).base + η) := by
    let S := projection (c i).axis '' D
    let μ := ν.restrict S
    letI : IsFiniteMeasure μ := ⟨by
      simpa [μ,S] using (lt_top_iff_ne_top.mpr (hDfin (c i).axis (c i).unit_axis))⟩
    have hB := (c i).measurable
    have hnon : 0 ≤ area (c i).base + η := add_nonneg ENNReal.toReal_nonneg hη.le
    have hlt : μ (c i).base < ENNReal.ofReal (area (c i).base + η) := by
      have hle : μ (c i).base ≤ ν (c i).base := by
        change ν.restrict S (c i).base ≤ _
        rw [Measure.restrict_apply hB]
        exact measure_mono inter_subset_left
      apply lt_of_le_of_lt hle
      by_contra! hge
      have h := ENNReal.toReal_mono (c i).finite_area hge
      rw [ENNReal.toReal_ofReal hnon] at h
      change area (c i).base + η ≤ area (c i).base at h
      linarith only [h,hη]
    obtain ⟨U,hs,ho,hh⟩ := Measure.OuterRegular.outerRegular hB
      (ENNReal.ofReal (area (c i).base + η)) hlt
    refine ⟨U,hs,ho,?_⟩
    change ν (U ∩ S) ≤ _
    rw [← Measure.restrict_apply ho.measurableSet]
    exact hh.le
  choose U hBU hU hcost using hreg
  let W (i : Fin m) := (projection (c i).axis ⁻¹' U i) ∩ D
  have hWo (i : Fin m) : IsOpen (W i) := by
    have hp : Continuous (projection (c i).axis) := by unfold projection; fun_prop
    exact ((hU i).preimage hp).inter hDo
  have hcov : K ⊆ ⋃ i, W i := by
    intro z hz
    obtain ⟨i,hi⟩ := hc z hz
    rw [quarterGrid_carrier_eq_preimage] at hi
    exact mem_iUnion.mpr ⟨i,hBU i hi,hKD hz⟩
  obtain ⟨δ,hδ,hloc⟩ := lebesgue_number_lemma_of_metric hcompact hWo hcov
  choose f hf using fun x : K => hloc x.val x.property
  obtain ⟨w,hw⟩ := mesh_uniform_tetra hδ
  let T (x : K) := convexHull ℝ (range (fun k => x.val + w k))
  have hTW (x : K) : T x ⊆ W (f x) := by
    apply Subset.trans _ (hf x)
    apply convexHull_min _ (convex_ball _ _)
    rintro _ ⟨i,rfl⟩
    exact (hw x.val).1 i
  have hKcov : K ⊆ ⋃ x : K, interior (T x) :=
    fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩,(hw z).2⟩
  obtain ⟨s,hs⟩ := hcompact.elim_finite_subcover (fun x : K => interior (T x))
    (fun _ => isOpen_interior) hKcov
  let V := ⋃ j : ↥s, interior (T j.val)
  have hKV : K ⊆ V := by
    intro z hz
    obtain ⟨x,hx⟩ := mem_iUnion.mp (hs hz)
    obtain ⟨hxs,hzx⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨⟨x,hxs⟩,hzx⟩
  obtain ⟨F,hKF,hFV⟩ := finite_hull_outer_refinement hcompact hconv
    (show IsOpen V from isOpen_iUnion (fun _ => isOpen_interior)) hKV
  let H := convexHull ℝ (F : Set Space)
  have htiles : H ⊆ ⋃ j : ↥s, T j.val := by
    intro z hz
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hFV hz)
    exact mem_iUnion.mpr ⟨j,interior_subset hj⟩
  have hHD : H ⊆ D := by
    intro z hz
    obtain ⟨j,hj⟩ := mem_iUnion.mp (htiles hz)
    exact (hTW j.val hj).2
  obtain ⟨z,hz⟩ := hint
  obtain ⟨i₀,_⟩ := hc z (interior_subset hz)
  have hminKH : minShadowArea K ≤ minShadowArea H := by
    apply le_csInf
    · exact ⟨shadowArea H (c i₀).axis, (c i₀).axis, (c i₀).unit_axis, rfl⟩
    · rintro a ⟨u,hu,rfl⟩
      apply (hminu u hu).trans
      apply ENNReal.toReal_mono
      · exact ne_top_of_le_ne_top (hDfin u hu) (measure_mono (image_mono hHD))
      · exact measure_mono (image_mono (hKF.trans interior_subset))
  have htest := hpoly F ⟨z,hKF (interior_subset hz)⟩ m (fun i => (c i).axis)
    (fun i => (c i).unit_axis) (↥s) w (fun j => j.val.val) (fun j => f j.val) htiles
  have hbound := (div_le_div_of_nonneg_right hminKH (by norm_num : (0:ℝ) ≤ 2)).trans htest
  apply not_lt_of_ge hbound
  calc
    _ ≤ ∑ i : Fin m, (area (c i).base + η) := by
      apply Finset.sum_le_sum
      intro i _
      have hsub : projection (c i).axis '' (⋃ j : ↥s, ⋃ (_ : f j.val = i), T j.val) ⊆
          U i ∩ projection (c i).axis '' D := by
        rintro _ ⟨x,hx,rfl⟩
        obtain ⟨j,hj⟩ := mem_iUnion.mp hx
        obtain ⟨he,hxj⟩ := mem_iUnion.mp hj
        subst i
        have h := hTW j.val hxj
        exact ⟨h.1, ⟨x,h.2,rfl⟩⟩
      have h := (measure_mono (μ := ν) hsub).trans (hcost i)
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
        (ENNReal.toReal_ofReal (add_nonneg ENNReal.toReal_nonneg hη.le))
    _ < _ := by
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      change totalArea c + (m : ℝ) * η < minShadowArea K / 2
      nlinarith only [hηeq,hη]
```
