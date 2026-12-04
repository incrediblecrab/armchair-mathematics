```lean
open scoped ENNReal

private theorem menu_projection_slide (v : Space) (hv : ‖v‖ = 1)
    (z : Space) (r : ℝ) :
    projection v (z + r • v) = projection v z := by
  unfold projection
  rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hv]
  simp only [one_pow, mul_one, add_smul]
  abel

private theorem menu_projection_contraction (v : Space) (hv : ‖v‖ = 1) :
    LipschitzWith 1 (projection v) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  have he : projection v x - projection v y =
      (x-y) - (inner ℝ v (x-y)) • v := by
    unfold projection
    rw [inner_sub_right, sub_smul]
    abel
  rw [he]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have H := norm_sub_sq_real (x-y) ((inner ℝ v (x-y)) • v)
  rw [real_inner_smul_right, real_inner_comm (x-y) v, norm_smul,
    Real.norm_eq_abs, hv, mul_one, sq_abs] at H
  have hc : inner ℝ v (x-y) = inner ℝ (x-y) v := by rw [real_inner_comm]
  rw [hc]
  nlinarith only [H, sq_nonneg (inner ℝ (x-y) v)]

private theorem menu_contraction_price (f : Space → Space) (hf : LipschitzWith 1 f)
    (B : Set Space) :
    Measure.euclideanHausdorffMeasure 2 (f '' B) ≤
      Measure.euclideanHausdorffMeasure 2 B := by
  have H : Measure.hausdorffMeasure (2 : ℝ) (f '' B) ≤
      Measure.hausdorffMeasure (2 : ℝ) B := by
    simpa using hf.hausdorffMeasure_image_le (by norm_num : (0 : ℝ) ≤ 2) B
  unfold Measure.euclideanHausdorffMeasure
  simp only [smul_apply]
  exact smul_le_smul_of_nonneg_left H (by positivity)

theorem open_cover_independent_axis_perturbation
    {K : Set Space} (hK : IsCompact K) {m : ℕ} (c : Fin m → Cylinder)
    (hc : Covers K c) (ho : ∀ i, IsOpen (c i).carrier) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v : Fin m → Space,
      (∀ i, ‖v i‖ = 1) → (∀ i, ‖v i - (c i).axis‖ < δ) →
      ∃ d : Fin m → Cylinder, Covers K d ∧
        ∀ i, (d i).axis = v i ∧ IsCompact (d i).base ∧
          area (d i).base ≤ area (c i).base := by
  classical
  have hcov : K ⊆ ⋃ i, (c i).carrier :=
    fun z hz => Set.mem_iUnion.mpr (hc z hz)
  obtain ⟨ε, hε, hball⟩ := lebesgue_number_lemma_of_metric hK ho hcov
  obtain ⟨R, hR⟩ : ∃ R : ℝ, K ⊆ Metric.ball (0 : Space) R :=
    hK.isBounded.subset_ball 0
  let M : ℝ := |R| + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have h2M : 0 < 2*M := by positivity
  refine ⟨min (1/2) (ε/(2*M)), lt_min (by norm_num) (div_pos hε h2M), ?_⟩
  intro v hv hnear
  let G (i : Fin m) : Set Space :=
    ⋃ p : {p : Space // p ∉ (c i).carrier}, Metric.ball (p : Space) ε
  let S (i : Fin m) : Set Space := K ∩ (G i)ᶜ
  have hcompact (i : Fin m) : IsCompact (S i) :=
    hK.inter_right (isOpen_iUnion (fun p : {p : Space // p ∉ (c i).carrier} =>
      (Metric.isOpen_ball : IsOpen (Metric.ball (p : Space) ε)))).isClosed_compl
  have hScov (z : Space) (hz : z ∈ K) : ∃ i, z ∈ S i := by
    obtain ⟨i, hi⟩ := hball z hz
    refine ⟨i, hz, ?_⟩
    intro hg
    obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hg
    exact p.property (hi (Metric.mem_ball.mpr
      (by simpa only [dist_comm] using Metric.mem_ball.mp hp)))
  have hsub (i : Fin m) : projection (v i) '' S i ⊆
      projection (v i) '' (c i).base := by
    rintro _ ⟨x, hx, rfl⟩
    let u := (c i).axis
    have hu : ‖u‖ = 1 := (c i).unit_axis
    have ha := (lt_min_iff.mp (hnear i)).1
    have hb := (lt_min_iff.mp (hnear i)).2
    have hang : (1/2 : ℝ) < inner ℝ u (v i) := by
      have hh := abs_real_inner_le_norm u (v i - u)
      rw [inner_sub_right, real_inner_self_eq_norm_sq, hu, one_pow, one_mul] at hh
      change ‖v i - u‖ < 1 / 2 at ha
      linarith only [ha, (abs_le.mp hh).1]
    have hpos : 0 < inner ℝ u (v i) := by linarith
    have hxM : ‖x‖ ≤ M := by
      have hh := Metric.mem_ball.mp (hR hx.1)
      rw [dist_zero_right] at hh
      dsimp [M]
      linarith only [hh, le_abs_self R]
    let q := inner ℝ u x / inner ℝ u (v i)
    have hq : |q| ≤ 2*M := by
      dsimp [q]
      rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
      have hh := abs_real_inner_le_norm u x
      rw [hu, one_mul] at hh
      nlinarith only [hh, hxM, mul_nonneg hM.le (sub_nonneg.mpr hang.le)]
    let b := x - q • v i
    have hperp : inner ℝ u b = 0 := by
      dsimp [b]
      rw [inner_sub_right, real_inner_smul_right]
      dsimp [q]
      rw [div_mul_cancel₀ _ hpos.ne', sub_self]
    let y := b + q • u
    have hyx : dist y x < ε := by
      have he : y - x = -(q • (v i - u)) := by
        dsimp only [y, b]
        rw [smul_sub]
        abel
      rw [dist_eq_norm, he, norm_neg, norm_smul, Real.norm_eq_abs]
      calc
        _ ≤ (2*M)*‖v i-u‖ := mul_le_mul_of_nonneg_right hq (norm_nonneg _)
        _ < ε := by simpa only [mul_comm] using (lt_div_iff₀ h2M).mp hb
    have hy : y ∈ (c i).carrier := by
      by_contra hn
      apply hx.2
      exact Set.mem_iUnion.mpr ⟨⟨y, hn⟩,
        Metric.mem_ball.mpr (by simpa only [dist_comm] using hyx)⟩
    rw [quarterGrid_carrier_eq_preimage] at hy
    change projection u (b + q • u) ∈ (c i).base at hy
    rw [menu_projection_slide u hu, projection, hperp, zero_smul, sub_zero] at hy
    refine ⟨b, hy, ?_⟩
    calc
      projection (v i) b = projection (v i) (b + q • v i) :=
        (menu_projection_slide _ (hv i) _ _).symm
      _ = projection (v i) x := congrArg (projection (v i)) (sub_add_cancel _ _)
  let B (i : Fin m) := projection (v i) '' S i
  have hBc (i : Fin m) : IsCompact (B i) :=
    (hcompact i).image (by unfold projection; fun_prop)
  have hcost (i : Fin m) : Measure.euclideanHausdorffMeasure 2 (B i) ≤
      Measure.euclideanHausdorffMeasure 2 (c i).base :=
    (measure_mono (hsub i)).trans
      (menu_contraction_price _ (menu_projection_contraction _ (hv i)) _)
  let d (i : Fin m) : Cylinder :=
    { axis := v i
      base := B i
      unit_axis := hv i
      perpendicular := by
        rintro _ ⟨x, _, rfl⟩
        simp [projection, inner_sub_right, real_inner_smul_right, hv i]
      measurable := (hBc i).isClosed.measurableSet
      finite_area := ne_top_of_le_ne_top (c i).finite_area (hcost i) }
  refine ⟨d, ?_, fun i => ⟨rfl, hBc i, ENNReal.toReal_mono (c i).finite_area (hcost i)⟩⟩
  intro x hx
  obtain ⟨i, hi⟩ := hScov x hx
  refine ⟨i, ?_⟩
  rw [quarterGrid_carrier_eq_preimage]
  exact ⟨x, hi, rfl⟩

private theorem menu_open_enlargement {K : Set Space} (hK : (interior K).Nonempty)
    (c : Cylinder)
    (hfin : Measure.euclideanHausdorffMeasure 2 (projection c.axis '' K) ≠ ⊤)
    {t : ℝ≥0∞} (ht : Measure.euclideanHausdorffMeasure 2 c.base < t) :
    ∃ d : Cylinder, c.carrier ⊆ d.carrier ∧ IsOpen d.carrier ∧
      Measure.euclideanHausdorffMeasure 2 d.base < t ∧ d.axis = c.axis := by
  classical
  let u := c.axis
  let E : Set Space := {z | inner ℝ u z = 0}
  let μ : Measure Space := Measure.euclideanHausdorffMeasure 2
  let ν := μ.restrict E
  have hEc : IsClosed E := isClosed_eq (by fun_prop) continuous_const
  obtain ⟨p,hp⟩ := hK
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
  haveI : IsLocallyFiniteMeasure ν := by
    constructor
    intro x
    refine ⟨Metric.ball x r, Metric.ball_mem_nhds x hr, ?_⟩
    let f (z : Space) := z + (projection u x - projection u p)
    have hf : LipschitzWith 1 f := by
      apply LipschitzWith.of_dist_le_mul
      intro a b
      simp [f]
    have hs : Metric.ball x r ∩ E ⊆ f '' (projection u '' K) := by
      rintro y ⟨hy,hyE⟩
      have horth : inner ℝ u y = 0 := hyE
      let z := p + (y-x)
      have hz : z ∈ K := by
        apply interior_subset
        apply hball
        rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
        simpa [z, add_sub_cancel_left] using hy
      refine ⟨projection u z, ⟨z,hz,rfl⟩, ?_⟩
      have he : f (projection u z) = projection u y := by
        simp only [f, z, projection, inner_add_right, inner_sub_right, add_smul, sub_smul]
        abel
      exact he.trans (by simp only [projection, horth, zero_smul, sub_zero])
    change μ.restrict E (Metric.ball x r) < ⊤
    rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet]
    exact ((measure_mono hs).trans (menu_contraction_price f hf _)).trans_lt
      (lt_top_iff_ne_top.mpr hfin)
  have hb : ν c.base < t := by
    change μ.restrict E c.base < t
    rw [Measure.restrict_apply c.measurable]
    exact (measure_mono Set.inter_subset_left).trans_lt ht
  obtain ⟨O,hBO,hO,hOt⟩ : ∃ O : Set Space, c.base ⊆ O ∧ IsOpen O ∧ ν O < t :=
    exists_isOpen_lt_of_lt c.base t hb
  let B := O ∩ E
  have hcost : μ B < t := by
    simpa only [ν, Measure.restrict_apply hO.measurableSet, B] using hOt
  let d : Cylinder :=
    { axis := u
      base := B
      unit_axis := c.unit_axis
      perpendicular := fun _ hz => hz.2
      measurable := hO.measurableSet.inter hEc.measurableSet
      finite_area := (hcost.trans_le le_top).ne }
  refine ⟨d, ?_, ?_, hcost, rfl⟩
  · rintro z ⟨b,hb',s,hs⟩
    exact ⟨b, ⟨hBO hb',c.perpendicular b hb'⟩,s,hs⟩
  · have he : d.carrier = projection u ⁻¹' O := by
      rw [quarterGrid_carrier_eq_preimage]
      ext z
      change (projection u z ∈ O ∧ inner ℝ u (projection u z) = 0) ↔ projection u z ∈ O
      have hu : ‖u‖ = 1 := c.unit_axis
      simp [projection, inner_sub_right, real_inner_smul_right, hu]
    rw [he]
    exact hO.preimage (by unfold projection; fun_prop)

theorem P_of_dense_axis_menu (D : Set Space)
    (hD : ∀ u : Space, ‖u‖ = 1 → ∀ δ : ℝ, 0 < δ →
      ∃ v ∈ D, ‖v‖ = 1 ∧ ‖v-u‖ < δ)
    (hmenu : ∀ K : Set Space, IsConvexBody K → ∀ (m : ℕ) (d : Fin m → Cylinder),
      Covers K d → (∀ i, (d i).axis ∈ D ∧ IsCompact (d i).base) →
      minShadowArea K / 2 ≤ totalArea d) : P := by
  classical
  intro K hK m c hc
  by_contra! hbad
  have hnn : 0 ≤ totalArea c := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hpos : 0 < minShadowArea K := by linarith
  let e := (minShadowArea K / 2 - totalArea c) / ((m : ℝ) + 1)
  have he : 0 < e := div_pos (sub_pos.mpr hbad) (by positivity)
  have heq : e * ((m : ℝ) + 1) = minShadowArea K / 2 - totalArea c :=
    div_mul_cancel₀ _ (by positivity)
  have hop (i : Fin m) : ∃ o : Cylinder, (c i).carrier ⊆ o.carrier ∧
      IsOpen o.carrier ∧ area o.base ≤ area (c i).base + e := by
    have hmin : minShadowArea K ≤ shadowArea K (c i).axis := by
      apply csInf_le
      · exact ⟨0, by rintro a ⟨u,_,rfl⟩; exact ENNReal.toReal_nonneg⟩
      · exact ⟨(c i).axis,(c i).unit_axis,rfl⟩
    have hfin : Measure.euclideanHausdorffMeasure 2 (projection (c i).axis '' K) ≠ ⊤ := by
      intro H
      simp only [shadowArea, area, H, ENNReal.toReal_top] at hmin
      exact (not_lt_of_ge hmin) hpos
    have ha : 0 ≤ area (c i).base + e := add_nonneg ENNReal.toReal_nonneg he.le
    have ht : Measure.euclideanHausdorffMeasure 2 (c i).base <
        ENNReal.ofReal (area (c i).base + e) := by
      by_contra! hn
      have H := ENNReal.toReal_mono (c i).finite_area hn
      rw [ENNReal.toReal_ofReal ha] at H
      change area (c i).base + e ≤ area (c i).base at H
      linarith
    obtain ⟨o,hs,ho,ht',_⟩ := menu_open_enlargement hK.2.2 (c i) hfin ht
    have H := ENNReal.toReal_mono ENNReal.ofReal_ne_top ht'.le
    rw [ENNReal.toReal_ofReal ha] at H
    exact ⟨o,hs,ho,H⟩
  choose o hco hoo hprice using hop
  have hcover : Covers K o := by
    intro z hz
    obtain ⟨i,hi⟩ := hc z hz
    exact ⟨i,hco i hi⟩
  obtain ⟨δ,hδ,hpert⟩ := open_cover_independent_axis_perturbation hK.1 o hcover hoo
  choose v hvD hv hnear using fun i => hD (o i).axis (o i).unit_axis δ hδ
  obtain ⟨d,hd,hds⟩ := hpert v hv hnear
  have H := hmenu K hK m d hd (fun i => ⟨(hds i).1 ▸ hvD i,(hds i).2.1⟩)
  have H' : totalArea d ≤ totalArea c + (m : ℝ)*e := by
    calc
      totalArea d ≤ ∑ i : Fin m, (area (c i).base + e) :=
        Finset.sum_le_sum fun i _ => (hds i).2.2.trans (hprice i)
      _ = _ := by simp [totalArea, Finset.sum_add_distrib, nsmul_eq_mul]
  nlinarith only [H,H',heq,he]

private theorem menu_integer_ray_near (u : Space) (hu : ‖u‖ = 1)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ (v : Space) (a : Fin 3 → ℤ) (s : ℝ), 0 < s ∧
      (∀ j, v j = s * (a j : ℝ)) ∧ ‖v‖ = 1 ∧ ‖v-u‖ < δ := by
  let η : ℝ := min δ 1 / 8
  have hη : 0 < η := div_pos (lt_min hδ zero_lt_one) (by norm_num)
  have hηδ : 8 * η ≤ δ := by dsimp [η]; linarith only [min_le_left δ (1 : ℝ)]
  have hη₁ : 8 * η ≤ 1 := by dsimp [η]; linarith only [min_le_right δ (1 : ℝ)]
  obtain ⟨N,hN⟩ := exists_nat_gt (1/η)
  have hNp : 0 < (N : ℝ) := (one_div_pos.mpr hη).trans hN
  have hlarge := (div_lt_iff₀ hη).mp hN
  let a (j : Fin 3) : ℤ := ⌊(N : ℝ) * u j⌋
  let q : Space := WithLp.toLp 2 (fun j : Fin 3 => (a j : ℝ) / (N : ℝ))
  have hcoord (j : Fin 3) : ‖(q-u) j‖ ≤ η := by
    have h₁ : (a j : ℝ) ≤ (N : ℝ) * u j := Int.floor_le _
    have h₂ : (N : ℝ) * u j < (a j : ℝ) + 1 := Int.lt_floor_add_one _
    have h₃ : (a j : ℝ) / (N : ℝ) ≤ u j := (div_le_iff₀ hNp).2 (by linarith only [h₁])
    have h₄ : u j - η ≤ (a j : ℝ) / (N : ℝ) :=
      (le_div_iff₀ hNp).2 (by nlinarith only [h₂,hlarge])
    rw [Real.norm_eq_abs]
    change |(a j : ℝ) / (N : ℝ) - u j| ≤ η
    exact abs_le.mpr ⟨by linarith only [h₄], by linarith only [h₃,hη]⟩
  have hsum : ∑ j, ‖(q-u) j‖^2 ≤ (2*η)^2 := by
    calc
      _ ≤ ∑ _j : Fin 3, η^2 :=
        Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hcoord j) 2
      _ ≤ _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_num <;> nlinarith only [sq_nonneg η]
  have hnear : ‖q-u‖ ≤ 2*η := by
    calc
      ‖q-u‖ = Real.sqrt (∑ j, ‖(q-u) j‖^2) := by rw [EuclideanSpace.norm_eq]
      _ ≤ Real.sqrt ((2*η)^2) := Real.sqrt_le_sqrt hsum
      _ = 2*η := Real.sqrt_sq (by positivity)
  have herr : |‖q‖-1| ≤ ‖q-u‖ := by
    simpa only [hu] using abs_norm_sub_norm_le q u
  have hq : 0 < ‖q‖ := by linarith only [(abs_le.mp herr).1,hnear,hη₁]
  let v : Space := ‖q‖⁻¹ • q
  have hv : ‖v‖ = 1 := by
    rw [show v = ‖q‖⁻¹ • q from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hq), inv_mul_cancel₀ hq.ne']
  have hqv : ‖q‖ • v = q := by
    dsimp only [v]
    rw [smul_smul, mul_inv_cancel₀ hq.ne', one_smul]
  have hback : ‖v-q‖ = |‖q‖-1| := by
    calc
      ‖v-q‖ = ‖(1-‖q‖) • v‖ := by rw [sub_smul, one_smul, hqv]
      _ = _ := by
        rw [norm_smul, hv, mul_one, Real.norm_eq_abs]
        exact abs_sub_comm _ _
  refine ⟨v,a,‖q‖⁻¹/(N : ℝ),div_pos (inv_pos.mpr hq) hNp,?_,hv,?_⟩
  · intro j
    change ‖q‖⁻¹ * ((a j : ℝ) / (N : ℝ)) = ‖q‖⁻¹ / (N : ℝ) * (a j : ℝ)
    ring
  · have H := dist_triangle v q u
    simp only [dist_eq_norm, hback] at H
    linarith only [H,herr,hnear,hηδ,hη]

/-- At each cutoff there are only finitely many permitted unit axes. The
cutoff is independent of the body and must range over all natural numbers. -/
theorem P_iff_bounded_integer_directions :
    P ↔ ∀ (N : ℕ) (K : Set Space), IsConvexBody K →
      ∀ (m : ℕ) (d : Fin m → Cylinder), Covers K d →
        (∀ i, IsCompact (d i).base ∧ ∃ a : Fin 3 → ℤ,
          (∀ j, (a j).natAbs ≤ N) ∧ ∃ s : ℝ, 0 < s ∧
            ∀ j, (d i).axis j = s * (a j : ℝ)) →
        minShadowArea K / 2 ≤ totalArea d := by
  classical
  constructor
  · intro h _ K hK m d hc _
    exact h K hK m d hc
  · intro h
    let D : Set Space := {v | ∃ (a : Fin 3 → ℤ) (s : ℝ),
      0 < s ∧ ∀ j, v j = s * (a j : ℝ)}
    apply P_of_dense_axis_menu D
    · intro u hu δ hδ
      obtain ⟨v,a,s,hs,hcoord,hv,hnear⟩ := menu_integer_ray_near u hu δ hδ
      exact ⟨v,⟨a,s,hs,hcoord⟩,hv,hnear⟩
    · intro K hK m d hc hd
      have hh (i : Fin m) : ∃ (a : Fin 3 → ℤ) (s : ℝ),
          0 < s ∧ ∀ j, (d i).axis j = s * (a j : ℝ) := (hd i).1
      choose a s hs hcoord using hh
      let g (i : Fin m) := Finset.univ.sup (fun j => (a i j).natAbs)
      let N := Finset.univ.sup g
      apply h N K hK m d hc
      intro i
      refine ⟨(hd i).2,a i,?_,s i,hs i,hcoord i⟩
      intro j
      exact (Finset.le_sup (f := fun k => (a i k).natAbs) (Finset.mem_univ j)).trans
        (Finset.le_sup (f := g) (Finset.mem_univ i))
```
