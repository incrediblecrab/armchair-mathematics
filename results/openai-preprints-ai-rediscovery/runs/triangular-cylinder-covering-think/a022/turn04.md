```lean
open scoped ENNReal

theorem compact_cover_stable_cores
    {K : Set Space} (hK : IsCompact K) {m : ℕ} (c : Fin m → Cylinder)
    (hc : Covers K c) (hopen : ∀ i, IsOpen (c i).carrier) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ S : Fin m → Set Space,
      (∀ i, IsCompact (S i) ∧ S i ⊆ K) ∧ K ⊆ ⋃ i, S i ∧
      ∀ i (v : Space), ‖v‖ = 1 → dist v (c i).axis < δ →
        projection v '' S i ⊆ projection v '' (c i).base := by
  classical
  have hcov : K ⊆ ⋃ i, (c i).carrier :=
    fun x hx => Set.mem_iUnion.mpr (hc x hx)
  obtain ⟨ε, hε, hball⟩ := lebesgue_number_lemma_of_metric hK hopen hcov
  let S (i : Fin m) : Set Space :=
    K ∩ ⋂ y : {y : Space // y ∉ (c i).carrier}, {x : Space | ε ≤ dist x y.val}
  have hcompact (i : Fin m) : IsCompact (S i) := by
    apply hK.inter_right
    apply isClosed_iInter
    intro y
    exact isClosed_le continuous_const (continuous_id.dist continuous_const)
  have hcover : K ⊆ ⋃ i, S i := by
    intro x hx
    obtain ⟨i, hi⟩ := hball x hx
    refine Set.mem_iUnion.mpr ⟨i, hx, Set.mem_iInter.mpr fun y => ?_⟩
    change ε ≤ dist x y.val
    by_contra! h
    exact y.property (hi (Metric.mem_ball.mpr (by simpa only [dist_comm] using h)))
  have hsafe (i : Fin m) {x y : Space} (hx : x ∈ S i) (hy : dist y x < ε) :
      y ∈ (c i).carrier := by
    by_contra hn
    have H : ε ≤ dist x y := Set.mem_iInter.mp hx.2 ⟨y, hn⟩
    rw [dist_comm] at H
    exact (not_lt_of_ge H) hy
  obtain ⟨r, hr⟩ : ∃ r : ℝ, K ⊆ Metric.ball (0 : Space) r :=
    hK.isBounded.subset_ball 0
  let R : ℝ := |r| + 1
  have hR : 0 < R := by dsimp [R]; positivity
  have hnorm {x : Space} (hx : x ∈ K) : ‖x‖ ≤ R := by
    have H : ‖x‖ < r := by simpa using Metric.mem_ball.mp (hr hx)
    dsimp [R]
    linarith [le_abs_self r]
  refine ⟨min (1/2) (ε/(2*R)), lt_min (by norm_num) (by positivity), S,
    fun i => ⟨hcompact i, fun _ hx => hx.1⟩, hcover, ?_⟩
  intro i v hv hnear
  let u := (c i).axis
  have hu : ‖u‖ = 1 := (c i).unit_axis
  have huu : inner ℝ u u = 1 := by simp [hu]
  have hnear' : dist v u < min (1/2) (ε/(2*R)) := hnear
  have hd₁ : ‖v-u‖ < 1/2 := by
    simpa only [dist_eq_norm] using (lt_min_iff.mp hnear').1
  have hd₂ : ‖u-v‖ < ε/(2*R) := by
    rw [← dist_eq_norm, dist_comm]
    exact (lt_min_iff.mp hnear').2
  have hinner : |inner ℝ u v - 1| ≤ ‖v-u‖ := by
    simpa only [inner_sub_right, huu, hu, one_mul] using
      (abs_real_inner_le_norm u (v-u))
  have hhalf : 1/2 ≤ inner ℝ u v := by
    linarith only [(abs_le.mp hinner).1, hd₁]
  have hpos : 0 < inner ℝ u v := by linarith
  rintro _ ⟨x, hx, rfl⟩
  let t := inner ℝ u x / inner ℝ u v
  let b := x - t • v
  have ht : |t| ≤ 2*R := by
    have H : |inner ℝ u x| ≤ R := by
      exact (by simpa only [hu, one_mul] using abs_real_inner_le_norm u x :
        |inner ℝ u x| ≤ ‖x‖).trans (hnorm hx.1)
    dsimp [t]
    rw [abs_div, abs_of_pos hpos]
    apply (div_le_iff₀ hpos).mpr
    nlinarith only [H, mul_nonneg hR.le (sub_nonneg.mpr hhalf)]
  have hbperp : inner ℝ u b = 0 := by
    dsimp only [b, t]
    rw [inner_sub_right, real_inner_smul_right, div_mul_cancel₀ _ hpos.ne', sub_self]
  have hmove : dist (b + t • u) x < ε := by
    have he : b + t • u - x = t • (u-v) := by
      dsimp only [b]
      rw [smul_sub]
      abel
    rw [dist_eq_norm, he, norm_smul, Real.norm_eq_abs]
    calc
      |t| * ‖u-v‖ ≤ (2*R) * ‖u-v‖ :=
        mul_le_mul_of_nonneg_right ht (norm_nonneg _)
      _ < ε := by
        linarith only [(lt_div_iff₀ (by positivity : 0 < 2*R)).mp hd₂]
  have hb : b ∈ (c i).base := by
    have H := hsafe i hx hmove
    rw [quarterGrid_carrier_eq_preimage] at H
    change projection u (b + t • u) ∈ (c i).base at H
    simpa only [projection, inner_add_right, real_inner_smul_right, huu,
      hbperp, zero_add, mul_one, add_sub_cancel_right] using H
  refine ⟨b, hb, ?_⟩
  change projection v (x - t • v) = projection v x
  simp only [projection, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    hv, one_pow, mul_one, sub_smul]
  abel

private theorem stable_projection_lipschitz {u : Space} (hu : ‖u‖ = 1) :
    LipschitzWith 1 (projection u) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  have he : projection u x - projection u y = projection u (x-y) := by
    simp only [projection, inner_sub_right, sub_smul]
    abel
  rw [he]
  let z := x-y
  change ‖projection u z‖ ≤ ‖z‖
  have hsq : ‖projection u z‖^2 = ‖z‖^2 - (inner ℝ u z)^2 := by
    rw [projection, norm_sub_sq_real, real_inner_smul_right, real_inner_comm z u,
      norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs]
    ring
  nlinarith only [hsq, norm_nonneg z, sq_nonneg (inner ℝ u z)]

private theorem stable_contraction_price {X Y : Type*}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {f : X → Y} (hf : LipschitzWith 1 f) (S : Set X) :
    Measure.euclideanHausdorffMeasure 2 (f '' S) ≤
      Measure.euclideanHausdorffMeasure 2 S := by
  have H : Measure.hausdorffMeasure 2 (f '' S) ≤ Measure.hausdorffMeasure 2 S := by
    simpa using hf.hausdorffMeasure_image_le (d := (2 : ℝ)) (by norm_num) S
  unfold Measure.euclideanHausdorffMeasure
  simp only [Measure.smul_apply]
  gcongr 1 <;> exact H

theorem compact_open_cover_reaxis
    {K : Set Space} (hK : IsCompact K) {m : ℕ} (c : Fin m → Cylinder)
    (hc : Covers K c) (hopen : ∀ i, IsOpen (c i).carrier) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v : Fin m → Space,
      (∀ i, ‖v i‖ = 1) → (∀ i, dist (v i) (c i).axis < δ) →
      ∃ d : Fin m → Cylinder, Covers K d ∧
        (∀ i, (d i).axis = v i ∧ IsCompact (d i).base ∧
          area (d i).base ≤ area (c i).base) ∧ totalArea d ≤ totalArea c := by
  classical
  obtain ⟨δ, hδ, S, hS, hcov, hstab⟩ := compact_cover_stable_cores hK c hc hopen
  refine ⟨δ, hδ, ?_⟩
  intro v hv hnear
  let B (i : Fin m) := projection (v i) '' S i
  have hcompact (i : Fin m) : IsCompact (B i) :=
    (hS i).1.image (stable_projection_lipschitz (hv i)).continuous
  have hprice (i : Fin m) : Measure.euclideanHausdorffMeasure 2 (B i) ≤
      Measure.euclideanHausdorffMeasure 2 (c i).base :=
    (measure_mono (hstab i (v i) (hv i) (hnear i))).trans
      (stable_contraction_price (stable_projection_lipschitz (hv i)) (c i).base)
  let d (i : Fin m) : Cylinder := {
    axis := v i
    base := B i
    unit_axis := hv i
    perpendicular := by
      rintro _ ⟨x, _, rfl⟩
      simp [projection, inner_sub_right, real_inner_smul_right, hv i]
    measurable := (hcompact i).isClosed.measurableSet
    finite_area := ne_top_of_le_ne_top (c i).finite_area (hprice i) }
  have hreal (i : Fin m) : area (d i).base ≤ area (c i).base :=
    ENNReal.toReal_mono (c i).finite_area (hprice i)
  refine ⟨d, ?_, fun i => ⟨rfl, hcompact i, hreal i⟩,
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => hreal i)⟩
  intro x hx
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov hx)
  exact ⟨i, projection (v i) x, Set.mem_image_of_mem _ hi, inner ℝ (v i) x,
    (sub_add_cancel _ _).symm⟩

theorem stable_cylinder_open_majorant (c : Cylinder) {r : ℝ≥0∞}
    (hr : Measure.euclideanHausdorffMeasure 2 c.base < r) :
    ∃ d : Cylinder, d.axis = c.axis ∧ c.carrier ⊆ d.carrier ∧
      IsOpen d.carrier ∧ Measure.euclideanHausdorffMeasure 2 d.base < r := by
  classical
  let L : Space →ₗ[ℝ] ℝ := (innerSL ℝ c.axis).toLinearMap
  let V : Submodule ℝ Space := L.ker
  have hsurj : Function.Surjective L := by
    intro t
    refine ⟨t • c.axis, ?_⟩
    change inner ℝ c.axis (t • c.axis) = t
    simp [real_inner_smul_right, c.unit_axis]
  have hdim : Module.finrank ℝ V = 2 := by
    have H := LinearMap.finrank_range_add_finrank_ker L
    have h₁ : Module.finrank ℝ (⊤ : Submodule ℝ ℝ) = 1 := by simp
    have h₃ : Module.finrank ℝ Space = 3 := by simp [Space]
    rw [LinearMap.range_eq_top.mpr hsurj, h₁, h₃] at H
    change Module.finrank ℝ L.ker = 2
    omega
  let ι : V → Space := Subtype.val
  let A : Set V := ι ⁻¹' c.base
  let ν : Measure V := Measure.euclideanHausdorffMeasure 2
  let p (z : Space) : V := ⟨projection c.axis z, by
    change inner ℝ c.axis (z - (inner ℝ c.axis z) • c.axis) = 0
    simp [inner_sub_right, real_inner_smul_right, c.unit_axis]⟩
  have hp : LipschitzWith 1 p := by
    intro x y
    exact stable_projection_lipschitz c.unit_axis x y
  have hι : Isometry ι := isometry_subtype_coe
  have hsub : A ⊆ p '' c.base := by
    intro y hy
    refine ⟨(y : Space), hy, Subtype.ext ?_⟩
    have hperp : inner ℝ c.axis (y : Space) = 0 := y.property
    change projection c.axis (y : Space) = (y : Space)
    simp [projection, hperp]
  have hAr : ν A < r := by
    calc
      ν A ≤ ν (p '' c.base) := measure_mono hsub
      _ ≤ Measure.euclideanHausdorffMeasure 2 c.base := stable_contraction_price hp _
      _ < r := hr
  haveI : ν.OuterRegular := by
    change (Measure.euclideanHausdorffMeasure 2 : Measure V).OuterRegular
    rw [← hdim]
    infer_instance
  obtain ⟨O, hAO, hO, hOr⟩ :
      ∃ O : Set V, A ⊆ O ∧ IsOpen O ∧ ν O < r :=
    Set.exists_isOpen_lt_of_lt A r hAr
  have hclosed : IsClosed (V : Set Space) := V.isClosed_of_finiteDimensional
  have hme : MeasurableEmbedding ι :=
    hclosed.isClosedEmbedding_subtypeVal.measurableEmbedding
  have hcost : Measure.euclideanHausdorffMeasure 2 (ι '' O) < r :=
    (stable_contraction_price hι.lipschitz O).trans_lt hOr
  let d : Cylinder := {
    axis := c.axis
    base := ι '' O
    unit_axis := c.unit_axis
    perpendicular := by
      rintro _ ⟨z, _, rfl⟩
      exact z.property
    measurable := hme.measurableSet_image.mpr hO.measurableSet
    finite_area := (hcost.trans_le le_top).ne }
  have he : d.carrier = p ⁻¹' O := by
    rw [quarterGrid_carrier_eq_preimage]
    ext x
    change ι (p x) ∈ ι '' O ↔ p x ∈ O
    constructor
    · rintro ⟨y, hy, h⟩
      exact (Subtype.ext h : y = p x) ▸ hy
    · exact Set.mem_image_of_mem ι
  refine ⟨d, rfl, ?_, he ▸ hO.preimage hp.continuous, hcost⟩
  rw [he, quarterGrid_carrier_eq_preimage]
  intro z hz
  exact hAO (show p z ∈ A from hz)

theorem compact_cover_reaxis_below
    {K : Set Space} (hK : IsCompact K) {m : ℕ} (c : Fin m → Cylinder)
    (hc : Covers K c) {r : ℝ} (hr : totalArea c < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v : Fin m → Space,
      (∀ i, ‖v i‖ = 1) → (∀ i, dist (v i) (c i).axis < δ) →
      ∃ d : Fin m → Cylinder, Covers K d ∧
        (∀ i, (d i).axis = v i ∧ IsCompact (d i).base) ∧ totalArea d < r := by
  classical
  let e := (r-totalArea c)/((m : ℝ)+1)
  have hm : 0 < (m : ℝ)+1 := by positivity
  have he : 0 < e := div_pos (sub_pos.mpr hr) hm
  have hcancel : e*((m : ℝ)+1) = r-totalArea c := div_mul_cancel₀ _ hm.ne'
  have hmajor (i : Fin m) : ∃ o : Cylinder, o.axis = (c i).axis ∧
      (c i).carrier ⊆ o.carrier ∧ IsOpen o.carrier ∧
      area o.base ≤ area (c i).base + e := by
    have hn : 0 ≤ area (c i).base := ENNReal.toReal_nonneg
    have hp : 0 ≤ area (c i).base + e := add_nonneg hn he.le
    have hlt : Measure.euclideanHausdorffMeasure 2 (c i).base <
        ENNReal.ofReal (area (c i).base + e) := by
      by_contra! h
      have H := ENNReal.toReal_mono (c i).finite_area h
      rw [ENNReal.toReal_ofReal hp] at H
      change area (c i).base + e ≤ area (c i).base at H
      linarith only [H, he]
    obtain ⟨o, ha, hi, ho, hb⟩ := stable_cylinder_open_majorant (c i) hlt
    have H := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb.le
    rw [ENNReal.toReal_ofReal hp] at H
    exact ⟨o, ha, hi, ho, H⟩
  choose o haxis hinc hopen hprice using hmajor
  have hoc : Covers K o := by
    intro x hx
    obtain ⟨i, hi⟩ := hc x hx
    exact ⟨i, hinc i hi⟩
  have htotal : totalArea o < r := by
    calc
      totalArea o ≤ ∑ i, (area (c i).base + e) :=
        Finset.sum_le_sum (s := Finset.univ) (fun i _ => hprice i)
      _ = totalArea c + (m : ℝ)*e := by
        simp [totalArea, Finset.sum_add_distrib, nsmul_eq_mul]
      _ < r := by linarith only [he, hcancel]
  obtain ⟨δ, hδ, hrep⟩ := compact_open_cover_reaxis hK o hoc hopen
  refine ⟨δ, hδ, ?_⟩
  intro v hv hnear
  obtain ⟨d, hd, hdi, hdc⟩ := hrep v hv (fun i => by
    simpa only [haxis i] using hnear i)
  exact ⟨d, hd, fun i => ⟨(hdi i).1, (hdi i).2.1⟩, hdc.trans_lt htotal⟩

theorem stable_P_iff_dense_compact_axes
    (D : (m : ℕ) → (Fin m → Space) → Prop)
    (hD : ∀ (m : ℕ) (u : Fin m → Space), (∀ i, ‖u i‖ = 1) →
      ∀ δ : ℝ, 0 < δ → ∃ v : Fin m → Space, D m v ∧
        (∀ i, ‖v i‖ = 1) ∧ ∀ i, dist (v i) (u i) < δ) :
    P ↔ ∀ K : Set Space, IsConvexBody K → ∀ (m : ℕ) (c : Fin m → Cylinder),
      D m (fun i => (c i).axis) → (∀ i, IsCompact (c i).base) →
      Covers K c → minShadowArea K / 2 ≤ totalArea c := by
  constructor
  · intro h K hK m c _ _ hc
    exact h K hK m c hc
  · intro h K hK m c hc
    by_contra! hbad
    obtain ⟨δ, hδ, hrep⟩ := compact_cover_reaxis_below hK.1 c hc hbad
    obtain ⟨v, hDv, hv, hnear⟩ :=
      hD m (fun i => (c i).axis) (fun i => (c i).unit_axis) δ hδ
    obtain ⟨d, hd, hdi, hcost⟩ := hrep v hv hnear
    have heq : (fun i => (d i).axis) = v := funext fun i => (hdi i).1
    exact (not_lt_of_ge (h K hK m d (by rwa [heq]) (fun i => (hdi i).2) hd)) hcost

def RationalRayAxis (u : Space) : Prop :=
  ∃ (q : Fin 3 → ℚ) (t : ℝ), 0 < t ∧ ∀ i, u i = t * (q i : ℝ)

private theorem stable_rational_axis_near (u : Space) (hu : ‖u‖ = 1)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ v : Space, ‖v‖ = 1 ∧ RationalRayAxis v ∧ dist v u < δ := by
  classical
  let e : ℝ := min (1/4) (δ/8)
  have he : 0 < e := lt_min (by norm_num) (by positivity)
  have he₁ : e ≤ 1/4 := min_le_left _ _
  have heδ : e ≤ δ/8 := min_le_right _ _
  have hQ (i : Fin 3) : ∃ q : ℚ, u i - e < (q : ℝ) ∧ (q : ℝ) < u i + e :=
    exists_rat_btwn (by linarith only [he])
  choose q hq₁ hq₂ using hQ
  let w : Space := WithLp.toLp 2 (fun i : Fin 3 => (q i : ℝ))
  have herr (i : Fin 3) : |(q i : ℝ) - u i| ≤ e :=
    abs_le.mpr ⟨by linarith only [hq₁ i], by linarith only [hq₂ i]⟩
  have hsum : (∑ i, ‖(w-u) i‖^2) ≤ 3*e^2 := by
    calc
      _ ≤ ∑ _i : Fin 3, e^2 := by
        apply Finset.sum_le_sum
        intro i _
        change ‖(q i : ℝ) - u i‖^2 ≤ e^2
        rw [Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (herr i) 2
      _ = _ := by simp [nsmul_eq_mul]
  have hsq : ‖w-u‖^2 = ∑ i, ‖(w-u) i‖^2 := by
    rw [EuclideanSpace.norm_eq]
    exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hw : ‖w-u‖ ≤ 2*e := by
    by_contra! hh
    have H := mul_self_lt_mul_self (show 0 ≤ 2*e by positivity) hh
    nlinarith only [H, hsq, hsum, sq_nonneg e]
  have hw0 : w ≠ 0 := by
    intro hz
    rw [hz, zero_sub, norm_neg, hu] at hw
    linarith only [hw, he₁]
  have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  let v : Space := ‖w‖⁻¹ • w
  have hvw : dist v w ≤ dist w u := by
    have H : |‖w‖ - ‖u‖| ≤ ‖w-u‖ := by
      first
      | exact abs_norm_sub_norm_le w u
      | have H₁ := norm_add_le (w-u) u
        have H₂ := norm_add_le (u-w) w
        rw [sub_add_cancel] at H₁
        rw [sub_add_cancel, norm_sub_rev u w] at H₂
        exact abs_le.mpr ⟨by linarith, by linarith⟩
    simp only [dist_eq_norm]
    calc
      ‖v-w‖ = ‖(‖w‖⁻¹ - 1) • w‖ := by rw [sub_smul, one_smul]
      _ = |(‖w‖⁻¹ - 1) * ‖w‖| := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg w)]
      _ = |‖w‖ - 1| := by
        rw [sub_mul, inv_mul_cancel₀ hwpos.ne', one_mul, abs_sub_comm]
      _ ≤ ‖w-u‖ := by simpa only [hu] using H
  refine ⟨v, ?_, ⟨q, ‖w‖⁻¹, inv_pos.mpr hwpos, fun _ => rfl⟩, ?_⟩
  · change ‖‖w‖⁻¹ • w‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hwpos),
      inv_mul_cancel₀ hwpos.ne']
  · have H := dist_triangle v w u
    have Hwu : dist w u ≤ 2*e := by simpa only [dist_eq_norm] using hw
    linarith only [H, hvw, Hwu, heδ, hδ]

theorem P_iff_rational_axes_compact_bases :
    P ↔ ∀ K : Set Space, IsConvexBody K → ∀ (m : ℕ) (c : Fin m → Cylinder),
      (∀ i, RationalRayAxis (c i).axis) → (∀ i, IsCompact (c i).base) →
      Covers K c → minShadowArea K / 2 ≤ totalArea c := by
  apply stable_P_iff_dense_compact_axes (fun _ u => ∀ i, RationalRayAxis (u i))
  intro m u hu δ hδ
  choose v hv hq hd using fun i => stable_rational_axis_near (u i) (hu i) δ hδ
  exact ⟨v, hq, hv, hd⟩
```
